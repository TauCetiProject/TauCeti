/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.FieldTheory.Finite.Minpoly.Orbit
public import TauCeti.FieldTheory.IsSepClosed
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.Galois.ZHat
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.KrullTopology
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.Topology.Algebra.Group.Compact.Recurrence
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# The Weil group of a field over a finite field

Let `k` be a finite field with `q` elements and `F` a field over `k`, for instance the function
field of a curve over `k`. The **Weil group** `TauCeti.weilSubgroup k F E` of `F` in an extension
`E`, usually a separable or algebraic closure, consists of the automorphisms of `E` over `F` that
act on the constants of `E`, the elements algebraic over `k`, as an integer power of the Frobenius
`x ↦ x ^ q`.

The degree is normalized by the geometric Frobenius: an automorphism of degree `n` acts on the
constants as the `(-n)`-th power of `x ↦ x ^ q`. This is opposite to the arithmetic normalization of
the degree `TauCeti.ClassFieldTheory.weilDegree` of the Weil group of a local field. The group `ℤ`
is written multiplicatively.

## Main definitions

* `TauCeti.HasWeilDegree`: an automorphism has a given Weil degree.
* `TauCeti.weilSubgroup`: the Weil group, as a subgroup of `Gal(E/F)`.
* `TauCeti.geometricSubgroup`: the automorphisms that fix the constants, which are those of degree
  `0`.
* `TauCeti.weilSubgroup.degree`: the degree map, if `E` has infinitely many constants.

## Main results

* `TauCeti.HasWeilDegree.unique`: the degree is unique if `E` has infinitely many constants.
* `TauCeti.weilSubgroup.mem_ker_degree_iff`: the kernel of the degree map consists of the
  automorphisms that fix the constants.
* `TauCeti.weilSubgroup_normal`: the Weil group is normal in the group of all automorphisms.
* `TauCeti.weilSubgroup.degree_surjective`: the degree map is surjective if `k` is algebraically
  closed in `F` and `E / F` is normal.
* `TauCeti.dense_weilSubgroup`: the Weil group is dense for the Krull topology if `F` has finitely
  many constants and `E / F` is normal.
* `TauCeti.hasWeilDegree_iff_hasWeilDegree_pow`: an automorphism has Weil degree `n` over a finite
  extension `k'` of `k` of degree `f` if and only if it has Weil degree `f n` over `k`.
* `TauCeti.weilSubgroup_eq_weilSubgroup_of_isScalarTower`: the Weil group of `F` over a finite
  extension of `k` contained in `F` is its Weil group over `k`.
* `TauCeti.comap_restrictScalarsHom_weilSubgroup`: for an extension `M` of `F` inside `E`, the Weil
  group of `M` is the preimage of that of `F` under restriction of scalars.

The topology of the Weil group is defined in `TauCeti.FieldTheory.WeilGroup.Topology`, on a type
synonym `TauCeti.WeilGroup` of the subgroup, if `E` has infinitely many constants. It differs from
the subspace topology if moreover `F` has finitely many constants and `E / F` is normal.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and `L`-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc., 1979, Section 1.
-/

public section

namespace TauCeti

/-! ### The geometric subgroup -/

section Geometric

variable (k F E : Type*) [Field k] [Field F] [Field E] [Algebra F E] [Algebra k E]

/-- **The geometric subgroup**: the automorphisms of `E` over `F` that fix the constants of `E`, the
elements algebraic over `k`. For the function field `F` of a curve over `k` and an algebraic closure
`E` of `F`, it is the geometric Galois group. -/
def geometricSubgroup : Subgroup (E ≃ₐ[F] E) :=
  fixingSubgroup (E ≃ₐ[F] E) (algebraicClosure k E : Set E)

variable {k F E} in
/-- An automorphism belongs to the geometric subgroup if and only if it fixes the constants. -/
theorem mem_geometricSubgroup_iff {τ : E ≃ₐ[F] E} :
    τ ∈ geometricSubgroup k F E ↔ ∀ c : algebraicClosure k E, τ c = c :=
  (mem_fixingSubgroup_iff _).trans <| by simp [AlgEquiv.smul_def]

variable [Finite k]

/-- The geometric subgroup is normal in the group of all automorphisms of `E` over `F`. -/
instance geometricSubgroup_normal : (geometricSubgroup k F E).Normal := by
  refine ⟨fun τ hτ γ ↦ mem_geometricSubgroup_iff.2 fun c ↦ ?_⟩
  -- The automorphism `γ⁻¹` preserves the constants.
  have h := mem_geometricSubgroup_iff.1 hτ
    ⟨γ⁻¹ c, map_mem_algebraicClosure_of_finite γ⁻¹ c.property⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]

/-- The geometric subgroup is closed for the Krull topology. -/
theorem isClosed_geometricSubgroup : IsClosed (geometricSubgroup k F E : Set (E ≃ₐ[F] E)) := by
  refine isClosed_fixingSubgroup_of_isClosed_stabilizer fun c hc ↦ ?_
  -- A constant is integral over every base field, being `0` or a root of unity.
  have hc : IsIntegral F c := (mem_algebraicClosure_iff'.1 hc).map_of_finite (RingHom.id E)
  have h : (MulAction.stabilizer (E ≃ₐ[F] E) c : Set (E ≃ₐ[F] E)) = {τ | τ c = c} := by
    ext τ
    simp [AlgEquiv.smul_def]
  exact h ▸ hc.isLocallyConstant_apply.isClosed_fiber c

end Geometric

/-! ### The Weil degree of an automorphism -/

variable (k : Type*) [Field k] [Fintype k] {F E : Type*} [Field F] [Field E] [Algebra F E]
  [Algebra k E]

/-- An automorphism `τ` of `E` over `F` **has Weil degree** `n` over the finite field `k` if it acts
on the elements of `E` algebraic over `k` as the `n`-th power of the geometric Frobenius, that is,
as the `(-n)`-th power of `x ↦ x ^ q`, for `q` the number of elements of `k`. -/
def HasWeilDegree (τ : E ≃ₐ[F] E) (n : Multiplicative ℤ) : Prop :=
  ∀ c : algebraicClosure k E, τ c =
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E) ^ (-n.toAdd)) c

variable {k} {σ τ : E ≃ₐ[F] E} {m n : Multiplicative ℤ}

theorem hasWeilDegree_def : HasWeilDegree k τ n ↔ ∀ c : algebraicClosure k E, τ c =
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E) ^ (-n.toAdd)) c := Iff.rfl

/-- An automorphism has Weil degree `0` if and only if it fixes the constants. -/
theorem hasWeilDegree_one_iff : HasWeilDegree k τ 1 ↔ ∀ c : algebraicClosure k E, τ c = c := by
  simp [hasWeilDegree_def]

/-- The identity has Weil degree `0`. -/
theorem HasWeilDegree.one : HasWeilDegree k (1 : E ≃ₐ[F] E) 1 := fun c ↦ by simp

/-- Weil degrees add under composition. -/
theorem HasWeilDegree.mul (hσ : HasWeilDegree k σ m) (hτ : HasWeilDegree k τ n) :
    HasWeilDegree k (σ * τ) (m * n) := fun c ↦ by
  rw [AlgEquiv.mul_apply, hτ, hσ, ← AlgEquiv.mul_apply, ← zpow_add, toAdd_mul, neg_add]

/-- The inverse has the opposite Weil degree. -/
theorem HasWeilDegree.inv (hτ : HasWeilDegree k τ n) : HasWeilDegree k τ⁻¹ n⁻¹ := fun c ↦
  τ.injective <| by
    rw [hτ]
    simp

/-- Conjugation by an arbitrary automorphism preserves the Weil degree, because every automorphism
commutes with the Frobenius of the constants. -/
theorem HasWeilDegree.conj (hτ : HasWeilDegree k τ n) (γ : E ≃ₐ[F] E) :
    HasWeilDegree k (γ * τ * γ⁻¹) n := fun c ↦ by
  -- `γ` restricts to a multiplicative map `f` of the constants.
  let f : algebraicClosure k E →* algebraicClosure k E :=
    ((γ : E →* E).comp (algebraMap (algebraicClosure k E) E : _ →* E)).codRestrict _ fun c ↦
      map_mem_algebraicClosure_of_finite γ c.property
  let d : algebraicClosure k E :=
    ⟨γ⁻¹ c, map_mem_algebraicClosure_of_finite γ⁻¹ c.property⟩
  have hfγ (x : algebraicClosure k E) : (f x : E) = γ x := by simp [f]
  have hd : f d = c := Subtype.ext <| by
    rw [hfγ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hf := FiniteField.map_zpow_apply_of_forall_apply_eq_pow
    (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k (algebraicClosure k E))
    (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k (algebraicClosure k E)) f (-n.toAdd) d
  rw [hd] at hf
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hf, hfγ, ← hτ d]

/-- The Weil degree is unique if `E` has infinitely many constants. -/
theorem HasWeilDegree.unique [Infinite (algebraicClosure k E)] (hm : HasWeilDegree k τ m)
    (hn : HasWeilDegree k τ n) : m = n :=
  Multiplicative.toAdd.injective <| neg_injective <| FiniteField.eq_of_forall_zpow_apply_eq
    (f := RingHom.id (algebraicClosure k E)) (RingHom.injective _)
    (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k (algebraicClosure k E)) Fintype.one_lt_card
    fun c ↦ by rw [RingHom.id_apply]; exact Subtype.ext ((hm c).symm.trans (hn c))

variable (k F E) in
/-- **The Weil group** of a field `F` over the finite field `k`, in the extension `E` of `F`: the
automorphisms of `E` over `F` that act on the elements of `E` algebraic over `k` as an integer power
of the Frobenius `x ↦ x ^ q`. The usual case is that of the function field `F` of a curve over `k`
and a separable or algebraic closure `E` of `F`. -/
def weilSubgroup : Subgroup (E ≃ₐ[F] E) where
  carrier := {τ | ∃ n, HasWeilDegree k τ n}
  one_mem' := ⟨1, .one⟩
  mul_mem' := fun ⟨_, hm⟩ ⟨_, hn⟩ ↦ ⟨_, hm.mul hn⟩
  inv_mem' := fun ⟨_, hn⟩ ↦ ⟨_, hn.inv⟩

theorem mem_weilSubgroup_iff : τ ∈ weilSubgroup k F E ↔ ∃ n, HasWeilDegree k τ n := Iff.rfl

theorem HasWeilDegree.mem_weilSubgroup (h : HasWeilDegree k τ n) : τ ∈ weilSubgroup k F E :=
  ⟨n, h⟩

/-- **The Weil group is normal** in the group of all automorphisms of `E` over `F`. -/
instance weilSubgroup_normal : (weilSubgroup k F E).Normal :=
  ⟨fun _ ⟨n, hn⟩ γ ↦ ⟨n, hn.conj γ⟩⟩

/-- The geometric subgroup consists of the automorphisms of Weil degree `0`. -/
theorem mem_geometricSubgroup_iff_hasWeilDegree_one :
    τ ∈ geometricSubgroup k F E ↔ HasWeilDegree k τ 1 := by
  rw [mem_geometricSubgroup_iff, hasWeilDegree_one_iff]

variable (k F E) in
/-- The geometric subgroup is contained in the Weil group. -/
theorem geometricSubgroup_le_weilSubgroup :
    geometricSubgroup k F E ≤ weilSubgroup k F E := fun _ h ↦
  (mem_geometricSubgroup_iff_hasWeilDegree_one.1 h).mem_weilSubgroup

/-! ### Existence of degrees and density -/

section Restriction

variable [Algebra k F] [IsScalarTower k F E]

/-- An automorphism has Weil degree `n` if and only if its restriction to the constants is the
`(-n)`-th power of `x ↦ x ^ q`. -/
theorem hasWeilDegree_iff_restrictRestrictAlgEquivMapHom :
    HasWeilDegree k τ n ↔
      IntermediateField.restrictRestrictAlgEquivMapHom k (algebraicClosure k E) F E τ =
        FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E) ^ (-n.toAdd) := by
  rw [hasWeilDegree_def, AlgEquiv.ext_iff]
  refine forall_congr' fun c ↦ ?_
  rw [← (algebraMap (algebraicClosure k E) E).injective.eq_iff,
    IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply]
  simp only [IntermediateField.algebraMap_apply]

/-- **Every integer is a Weil degree** if `k` is algebraically closed in `F` and `E / F` is
normal. -/
theorem exists_hasWeilDegree [Normal F E] (hk : IsIntegrallyClosedIn k F)
    (n : Multiplicative ℤ) : ∃ τ : E ≃ₐ[F] E, HasWeilDegree k τ n := by
  simp_rw [hasWeilDegree_iff_restrictRestrictAlgEquivMapHom]
  exact restrictRestrictAlgEquivMapHom_surjective_of_isIntegrallyClosedIn hk _

/-- **Each open neighbourhood of `1` in `Gal(E/F)` contains an automorphism of nonzero Weil degree**
if `F` has finitely many constants and `E / F` is normal. -/
theorem exists_mem_hasWeilDegree_ne_one_of_isOpen [Normal F E]
    [FiniteDimensional k (algebraicClosure k F)] {U : Set (E ≃ₐ[F] E)} (hU : IsOpen U)
    (h1 : 1 ∈ U) : ∃ τ ∈ U, ∃ n ≠ 1, HasWeilDegree k τ n := by
  set r := IntermediateField.restrictRestrictAlgEquivMapHom k (algebraicClosure k E) F E
  -- The image of `U` is a neighbourhood of `1`, so it contains a positive power of the Frobenius.
  obtain ⟨N, hN⟩ := exists_forall_exists_pow_mem_of_mem_nhds_one
    ((IntermediateField.isOpenMap_restrictRestrictAlgEquivMapHom_algebraicClosure _ hU).mem_nhds
      ⟨1, h1, map_one r⟩)
  obtain ⟨m, hm, τ, hτ, h⟩ := hN (FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E))
  refine ⟨τ, hτ, .ofAdd (-m), ?_, hasWeilDegree_iff_restrictRestrictAlgEquivMapHom.2 (h.trans ?_)⟩
  · simpa using Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hm).1
  · simp

variable (k F E) in
/-- **The Weil group is dense** for the Krull topology if `F` has finitely many constants and
`E / F` is normal. -/
theorem dense_weilSubgroup [Normal F E] [FiniteDimensional k (algebraicClosure k F)] :
    Dense (weilSubgroup k F E : Set (E ≃ₐ[F] E)) := by
  have h := (Subgroup.dense_iff_topologicalClosure_eq_top.2 <|
    FiniteField.topologicalClosure_zpowers_frobeniusAlgEquivOfAlgebraic k
      (algebraicClosure k E)).preimage
    (IntermediateField.isOpenMap_restrictRestrictAlgEquivMapHom_algebraicClosure (K := F))
  refine h.mono fun τ hτ ↦ ?_
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hτ
  exact ⟨.ofAdd (-n), hasWeilDegree_iff_restrictRestrictAlgEquivMapHom.2 (by simpa using hn.symm)⟩

end Restriction

/-! ### The degree map -/

namespace weilSubgroup

variable [Infinite (algebraicClosure k E)]

variable (k F E) in
/-- **The degree map** of the Weil group, normalized so that elements acting on the constants as the
geometric Frobenius, the inverse of `x ↦ x ^ q`, have degree `1`. -/
noncomputable def degree : weilSubgroup k F E →* Multiplicative ℤ where
  toFun τ := (mem_weilSubgroup_iff.1 τ.property).choose
  map_one' := (mem_weilSubgroup_iff.1 (one_mem _)).choose_spec.unique .one
  map_mul' σ τ := (mem_weilSubgroup_iff.1 (σ * τ).property).choose_spec.unique <|
    (mem_weilSubgroup_iff.1 σ.property).choose_spec.mul
      (mem_weilSubgroup_iff.1 τ.property).choose_spec

/-- An element of the Weil group has its degree as Weil degree. -/
theorem hasWeilDegree_degree (τ : weilSubgroup k F E) :
    HasWeilDegree k (τ : E ≃ₐ[F] E) (degree k F E τ) :=
  (mem_weilSubgroup_iff.1 τ.property).choose_spec

theorem degree_eq_iff {τ : weilSubgroup k F E} :
    degree k F E τ = n ↔ HasWeilDegree k (τ : E ≃ₐ[F] E) n :=
  ⟨fun h ↦ h ▸ hasWeilDegree_degree τ, (hasWeilDegree_degree τ).unique⟩

/-- The kernel of the degree map consists of the automorphisms fixing the constants. -/
theorem mem_ker_degree_iff {τ : weilSubgroup k F E} :
    τ ∈ (degree k F E).ker ↔ ∀ c : algebraicClosure k E, (τ : E ≃ₐ[F] E) c = c := by
  rw [MonoidHom.mem_ker, degree_eq_iff, hasWeilDegree_one_iff]

variable (k F E) in
/-- The kernel of the degree map is the geometric subgroup. -/
theorem ker_degree :
    (degree k F E).ker = (geometricSubgroup k F E).subgroupOf (weilSubgroup k F E) :=
  Subgroup.ext fun _ ↦ mem_ker_degree_iff.trans mem_geometricSubgroup_iff.symm

/-- The degree map is surjective if `k` is algebraically closed in `F` and `E / F` is normal. -/
theorem degree_surjective [Algebra k F] [IsScalarTower k F E] [Normal F E]
    (hk : IsIntegrallyClosedIn k F) : Function.Surjective (degree k F E) := fun n ↦
  let ⟨τ, hτ⟩ := exists_hasWeilDegree hk n
  ⟨⟨τ, hτ.mem_weilSubgroup⟩, degree_eq_iff.2 hτ⟩

end weilSubgroup

/-! ### Change of the finite field and of the base field -/

section ChangeOfField

variable {k' M : Type*} [Field k'] [Fintype k'] [Algebra k k'] [Algebra k' E]

/-- **Change of the finite field in the Weil degree.** An automorphism has Weil degree `n` over `k'`
if and only if it has Weil degree `f n` over `k`, for `f` the degree of `k'` over `k`. The two
finite fields may be embedded in `E` independently of each other. -/
theorem hasWeilDegree_iff_hasWeilDegree_pow :
    HasWeilDegree k' τ n ↔ HasWeilDegree k τ (n ^ Module.finrank k k') := by
  -- The constants over `k'` are the constants over `k`.
  let f : algebraicClosure k' E →* algebraicClosure k E :=
    (algebraMap (algebraicClosure k' E) E : algebraicClosure k' E →* E).codRestrict _ fun c ↦ by
      simpa using map_mem_algebraicClosure_of_finite (RingHom.id E) c.property
  have hf (c : algebraicClosure k' E) : (f c : E) = c := by
    simp only [f, MonoidHom.codRestrict_apply, MonoidHom.coe_ofClass,
      IntermediateField.algebraMap_apply]
  have hf' : Function.Surjective f := fun c ↦
    ⟨⟨c, by simpa using map_mem_algebraicClosure_of_finite (RingHom.id E) c.property⟩,
      Subtype.ext (hf _)⟩
  -- On the constants, the Frobenius of `k'` is the `f`-th power of the Frobenius of `k`.
  have hψ (x : algebraicClosure k E) :
      (FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E) ^
        Module.finrank k k') x = x ^ Fintype.card k' := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Module.card_eq_pow_finrank (K := k) (V := k')]
  have key (c : algebraicClosure k' E) :
      ((FiniteField.frobeniusAlgEquivOfAlgebraic k' (algebraicClosure k' E) ^ (-n.toAdd)) c : E) =
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E) ^
          (-(n ^ Module.finrank k k').toAdd)) (f c) := by
    rw [← hf, FiniteField.map_zpow_apply_of_forall_apply_eq_pow
      (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k' (algebraicClosure k' E)) hψ f (-n.toAdd) c,
      ← zpow_natCast, ← zpow_mul, toAdd_pow, nsmul_eq_mul, mul_neg]
  simp only [hasWeilDegree_def]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := hf' c
    rw [hf, h c, key]
  · rw [key, ← h (f c), hf]

omit [Fintype k'] in
/-- **Weil degrees are divisible by the degree of a fixed finite subfield.** If an automorphism
has Weil degree `n` over `k` and fixes the image of `k'`, then the degree of `k'` over `k` divides
`n`. -/
theorem HasWeilDegree.finrank_dvd [Finite k'] (h : HasWeilDegree k τ n)
    (hτ : ∀ x : k', τ (algebraMap k' E x) = algebraMap k' E x) :
    (Module.finrank k k' : ℤ) ∣ n.toAdd := by
  let g : k' →* algebraicClosure k E :=
    (algebraMap k' E : k' →* E).codRestrict _ fun x ↦ by
      simpa using map_mem_algebraicClosure_of_finite (algebraMap k' E)
        (mem_algebraicClosure_iff'.2 (Algebra.IsIntegral.isIntegral (R := k) x))
  have hg (x : k') : (g x : E) = algebraMap k' E x := by
    simp only [g, MonoidHom.codRestrict_apply, MonoidHom.coe_ofClass]
  -- The Frobenius of `k'` over `k` has order `f`, and its `(-n)`-th power is trivial.
  have h1 : FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (-n.toAdd) = 1 :=
    AlgEquiv.ext fun x ↦ (algebraMap k' E).injective <| by
      rw [← hg, FiniteField.map_zpow_apply_of_forall_apply_eq_pow
        (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k k')
        (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k (algebraicClosure k E)) g (-n.toAdd) x,
        ← hasWeilDegree_def.1 h, hg, hτ, AlgEquiv.one_apply]
  rw [← orderOf_dvd_iff_zpow_eq_one, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at h1
  exact dvd_neg.1 h1

variable (k k' F E) in
/-- **The Weil group does not depend on the finite field**, among the finite fields contained in the
base field: if `k'` is a finite extension of `k` contained in `F`, then the Weil groups of `F` over
`k'` and over `k` are equal. -/
theorem weilSubgroup_eq_weilSubgroup_of_isScalarTower [Algebra k' F] [IsScalarTower k' F E] :
    weilSubgroup k' F E = weilSubgroup k F E := by
  ext τ
  simp only [mem_weilSubgroup_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨_, hasWeilDegree_iff_hasWeilDegree_pow.1 hn⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := HasWeilDegree.finrank_dvd (k := k) (k' := k') hm fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k' F E, AlgEquiv.commutes]
  have hm' : Multiplicative.ofAdd n ^ Module.finrank k k' = m :=
    Multiplicative.toAdd.injective (by simp [hn, mul_comm])
  exact ⟨.ofAdd n, (hasWeilDegree_iff_hasWeilDegree_pow (k := k)).2 (hm' ▸ hm)⟩

variable [Field M] [Algebra F M] [Algebra M E] [IsScalarTower F M E]

/-- Restriction of scalars does not change the Weil degree. -/
@[simp]
theorem hasWeilDegree_restrictScalars_iff {τ : E ≃ₐ[M] E} :
    HasWeilDegree k (τ.restrictScalars F) n ↔ HasWeilDegree k τ n := by
  simp [hasWeilDegree_def]

variable (k F M E) in
/-- The Weil group of `M` over `k` is the preimage of the Weil group of `F` under restriction of
scalars. -/
theorem comap_restrictScalarsHom_weilSubgroup :
    (weilSubgroup k F E).comap (AlgEquiv.restrictScalarsHom F) = weilSubgroup k M E := by
  ext τ
  simp [mem_weilSubgroup_iff]

end ChangeOfField

end TauCeti
