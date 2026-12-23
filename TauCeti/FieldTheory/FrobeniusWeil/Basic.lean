/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.FieldTheory.FrobeniusWeil.PartialFrobenius
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.GroupTheory.NoncommPiCoprod

/-!
# The Frobenius–Weil group

Let `k` be a finite field with `q` elements, `(F i)` a finite family of fields over `k`, `κ` a field
over `k`, and `Q` the fraction field of `(⨂[k] i, F i) ⊗[k] κ`. For the function fields `F i` of
curves `X i` over `k` and an algebraic closure `κ` of `k`, the field `Q` is the function field of
the product of the curves over `κ`. The partial Frobenius maps are endomorphisms of `Q`, and they
become commuting automorphisms of the perfection of `Q`.

The **Frobenius–Weil group** `TauCeti.frobeniusWeilGroup k F κ Q Ω` consists of the automorphisms
over `κ` of an algebraic closure `Ω` of `Q` whose restriction to the perfection of `Q` is a product
of integer powers of the partial Frobenius maps. The exponents are the **degree** of the
automorphism. If every `F i` is infinite, then the degree is unique, and it is a surjective
homomorphism to `ℤ ^ ι` whose kernel is the geometric Galois group `Gal(Ω / Q)`:
`1 → Gal(Ω / Q) → FWeil → ℤ ^ ι → 1`.

The perfection of `Q` is `perfectClosure Q Ω`, the largest purely inseparable extension of `Q` in
`Ω`. The definitions only need `Ω` to be perfect. The group `ℤ ^ ι` is written multiplicatively, as
`ι → Multiplicative ℤ`.

## Main definitions

* `TauCeti.partialFrobeniusEquiv`: the partial Frobenius at `i`, as an automorphism of the
  perfection.
* `TauCeti.partialFrobeniusPow`: the homomorphism from `ℤ ^ ι` to the automorphisms of the
  perfection.
* `TauCeti.HasPartialFrobeniusDegree`: an automorphism of `Ω` has a given partial Frobenius degree.
* `TauCeti.frobeniusWeilGroup`: the Frobenius–Weil group.
* `TauCeti.frobeniusWeilGroup.degree`: the degree map to `ℤ ^ ι`.
* `TauCeti.frobeniusWeilGroup.ofGeometric`: the inclusion of the geometric Galois group.
* `TauCeti.frobeniusWeilGroup.groupExtension`: the extension of `ℤ ^ ι` by the geometric Galois
  group.

## Main results

* `TauCeti.hasPartialFrobeniusDegree_iff`: an automorphism has degree `n` if and only if it acts on
  every factor `F i` as the `n i`-th power of the `q`-power Frobenius.
* `TauCeti.HasPartialFrobeniusDegree.unique`: the degree is unique if every `F i` is infinite.
* `TauCeti.exists_hasPartialFrobeniusDegree`: every tuple of integers is a degree if `Ω` is
  algebraically closed.
* `TauCeti.frobeniusWeilGroup.range_ofGeometric`: the kernel of the degree map is the geometric
  Galois group.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, Section 8, Remark 8.18.
* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
-/

public section

open scoped TensorProduct
open PiTensorProduct

namespace TauCeti

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (k : Type*) [Field k] [Fintype k] {ι : Type*} [DecidableEq ι] [Finite ι]
  (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
  (κ Q Ω : Type*) [Field κ] [Algebra k κ] [Field Q] [Algebra ((⨂[k] i, F i) ⊗[k] κ) Q]
  [IsFractionRing ((⨂[k] i, F i) ⊗[k] κ) Q]
  [Algebra κ Q] [IsScalarTower κ ((⨂[k] i, F i) ⊗[k] κ) Q]
  [Field Ω] [Algebra Q Ω] [Algebra κ Ω] [IsScalarTower κ Q Ω]

/-! ### The partial Frobenius automorphisms of the perfection -/

section Perfect

variable [PerfectField Ω]

omit [Algebra κ Ω] [IsScalarTower κ Q Ω] in
/-- The extension of `partialFrobenius k F κ Q i` to the perfection, as a ring isomorphism. -/
private theorem exists_ringEquiv_algebraMap (i : ι) :
    ∃ e : perfectClosure Q Ω ≃+* perfectClosure Q Ω, ∀ y,
      e (algebraMap Q _ y) = algebraMap Q _ (partialFrobenius k F κ Q i y) := by
  have := expChar_of_injective_algebraMap (algebraMap Q Ω).injective (ringExpChar Q)
  have := expChar_of_injective_algebraMap (algebraMap Q (perfectClosure Q Ω)).injective
    (ringExpChar Q)
  have := isPRadical_partialFrobenius k F κ Q i (ringExpChar Q)
  have := IsPRadical.trans (partialFrobenius k F κ Q i : Q →+* Q)
    (algebraMap Q (perfectClosure Q Ω)) (ringExpChar Q)
  exact ⟨IsPerfectClosure.equiv (algebraMap Q (perfectClosure Q Ω))
    ((algebraMap Q (perfectClosure Q Ω)).comp (partialFrobenius k F κ Q i : Q →+* Q))
    (ringExpChar Q), IsPerfectClosure.equiv_comp_apply _ _ _⟩

/-- **The partial Frobenius automorphism at `i`** of the perfection `perfectClosure Q Ω` of `Q`
in a perfect extension `Ω`: the unique extension of the endomorphism `partialFrobenius k F κ Q i`
of `Q`. -/
noncomputable def partialFrobeniusEquiv (i : ι) : perfectClosure Q Ω ≃ₐ[κ] perfectClosure Q Ω :=
  .ofCommutes (exists_ringEquiv_algebraMap k F κ Q Ω i).choose fun c ↦ by
    rw [IsScalarTower.algebraMap_apply κ Q (perfectClosure Q Ω),
      (exists_ringEquiv_algebraMap k F κ Q Ω i).choose_spec, AlgHom.commutes]

/-- On `Q`, the partial Frobenius automorphism is the partial Frobenius endomorphism. -/
@[simp]
theorem partialFrobeniusEquiv_algebraMap (i : ι) (y : Q) :
    partialFrobeniusEquiv k F κ Q Ω i (algebraMap Q (perfectClosure Q Ω) y) =
      algebraMap Q (perfectClosure Q Ω) (partialFrobenius k F κ Q i y) := by
  rw [partialFrobeniusEquiv, AlgEquiv.ofCommutes_apply,
    (exists_ringEquiv_algebraMap k F κ Q Ω i).choose_spec]

/-- The partial Frobenius automorphisms of the perfection commute. -/
theorem commute_partialFrobeniusEquiv (i j : ι) :
    Commute (partialFrobeniusEquiv k F κ Q Ω i) (partialFrobeniusEquiv k F κ Q Ω j) := by
  refine AlgEquiv.ext fun x ↦ DFunLike.congr_fun (IsPurelyInseparable.injective_comp_algebraMap
    Q (perfectClosure Q Ω) (perfectClosure Q Ω) (a₁ := _) (a₂ := _) (RingHom.ext fun y ↦ ?_) :
      ((partialFrobeniusEquiv k F κ Q Ω i * partialFrobeniusEquiv k F κ Q Ω j :
        perfectClosure Q Ω ≃ₐ[κ] perfectClosure Q Ω) : perfectClosure Q Ω →+* _) =
      ((partialFrobeniusEquiv k F κ Q Ω j * partialFrobeniusEquiv k F κ Q Ω i :
        perfectClosure Q Ω ≃ₐ[κ] perfectClosure Q Ω) : perfectClosure Q Ω →+* _)) x
  simpa using congr_arg (algebraMap Q (perfectClosure Q Ω))
    (DFunLike.congr_fun (commute_partialFrobenius k F κ Q i j).eq y)

/-- **Products of integer powers of the partial Frobenius maps**: the homomorphism from `ℤ ^ ι`,
written multiplicatively, to the automorphisms over `κ` of the perfection of `Q` that sends `n` to
the product over `i` of the `n i`-th powers of the partial Frobenius automorphisms. -/
noncomputable def partialFrobeniusPow :
    (ι → Multiplicative ℤ) →* (perfectClosure Q Ω ≃ₐ[κ] perfectClosure Q Ω) :=
  let _ := Fintype.ofFinite ι
  zpowersPiHom (partialFrobeniusEquiv k F κ Q Ω) (commute_partialFrobeniusEquiv k F κ Q Ω)

/-- A tuple concentrated at `i` gives a power of the partial Frobenius at `i`. -/
@[simp]
theorem partialFrobeniusPow_mulSingle (i : ι) (n : Multiplicative ℤ) :
    partialFrobeniusPow k F κ Q Ω (Pi.mulSingle i n) =
      partialFrobeniusEquiv k F κ Q Ω i ^ n.toAdd := by
  let _ := Fintype.ofFinite ι
  have h : (Pi.mulSingle i n : ι → Multiplicative ℤ) =
      Pi.mulSingle i (Multiplicative.ofAdd 1) ^ n.toAdd := by
    rw [← Pi.mulSingle_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rw [h, map_zpow, partialFrobeniusPow, zpowersPiHom_mulSingle]

section Frobenius

variable [Algebra k Ω] [Algebra (⨂[k] i, F i) Q]
  [IsScalarTower (⨂[k] i, F i) ((⨂[k] i, F i) ⊗[k] κ) Q]

/-- The product of the `n i`-th powers of the partial Frobenius maps acts on the `i`-th factor as
the `n i`-th power of the `q`-power Frobenius automorphism of `Ω`. -/
theorem coe_partialFrobeniusPow_coordinateEmbedding (n : ι → Multiplicative ℤ) (i : ι) (x : F i) :
    (partialFrobeniusPow k F κ Q Ω n (algebraMap Q _ (coordinateEmbedding k F Q i x)) : Ω) =
      (FiniteField.frobeniusAlgEquiv k Ω (ringExpChar Ω) ^ (n i).toAdd)
        (algebraMap Q Ω (coordinateEmbedding k F Q i x)) := by
  have : ExpChar (perfectClosure Q Ω) (ringExpChar Ω) :=
    (algebraMap (perfectClosure Q Ω) Ω).expChar (FaithfulSMul.algebraMap_injective _ Ω) _
  let _ : Algebra k (perfectClosure Q Ω) :=
    ((algebraMap κ (perfectClosure Q Ω)).comp (algebraMap k κ)).toAlgebra
  set φ := FiniteField.frobeniusAlgEquiv k (perfectClosure Q Ω) (ringExpChar Ω)
  have hφ (y) : φ y = y ^ Fintype.card k := FiniteField.frobeniusAlgEquiv_apply ..
  rw [IsScalarTower.algebraMap_apply Q (perfectClosure Q Ω) Ω,
    ← FiniteField.map_zpow_apply_of_forall_apply_eq_pow hφ
      (FiniteField.frobeniusAlgEquiv_apply k Ω _) (algebraMap (perfectClosure Q Ω) Ω)]
  refine congr_arg _ ?_
  set c := algebraMap Q (perfectClosure Q Ω) (coordinateEmbedding k F Q i x)
  -- The pairs `(σ, m)` for which `σ` acts on `c` as `φ ^ m` form a subgroup.
  let T : Subgroup ((perfectClosure Q Ω ≃ₐ[κ] perfectClosure Q Ω) × Multiplicative ℤ) :=
    { carrier := {p | p.1 c = (φ ^ p.2.toAdd) c}
      one_mem' := by simp
      mul_mem' {p p'} hp hp' := by
        simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply, toAdd_mul]
          at hp hp' ⊢
        rw [hp', FiniteField.map_zpow_apply_of_forall_apply_eq_pow hφ hφ, hp, add_comm, zpow_add,
          AlgEquiv.mul_apply]
      inv_mem' {p} hp := by
        simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv, toAdd_inv] at hp ⊢
        apply p.1.injective
        rw [FiniteField.map_zpow_apply_of_forall_apply_eq_pow hφ hφ, hp, ← AlgEquiv.mul_apply,
          ← AlgEquiv.mul_apply, mul_inv_cancel, ← zpow_add]
        simp }
  have hT (p) : p ∈ T ↔ p.1 c = (φ ^ p.2.toAdd) c := Iff.rfl
  suffices h : (partialFrobeniusPow k F κ Q Ω n, n i) ∈ T from (hT _).1 h
  induction n using Pi.mulSingle_induction with
  | one => rw [map_one, Pi.one_apply]; exact T.one_mem
  | mul f g hf hg => rw [map_mul, Pi.mul_apply, ← Prod.mk_mul_mk]; exact T.mul_mem hf hg
  | mulSingle j m =>
    have h : (partialFrobeniusEquiv k F κ Q Ω j,
        (Pi.mulSingle j (Multiplicative.ofAdd 1) : ι → Multiplicative ℤ) i) ∈ T := by
      rw [hT]
      rcases eq_or_ne i j with rfl | h
      · simp [c, hφ]
      · simp [c, h]
    convert T.zpow_mem h m.toAdd using 1
    rcases eq_or_ne i j with rfl | h
    · simp [← ofAdd_zsmul]
    · simp [h]

end Frobenius

/-! ### The Frobenius–Weil group -/

variable {κ Ω}

/-- An automorphism `σ` of `Ω` over `κ` **has partial Frobenius degree** `n` if it acts on the
perfection of `Q` as the product over `i` of the `n i`-th powers of the partial Frobenius maps. -/
def HasPartialFrobeniusDegree (σ : Ω ≃ₐ[κ] Ω) (n : ι → Multiplicative ℤ) : Prop :=
  ∀ x : perfectClosure Q Ω, σ x = partialFrobeniusPow k F κ Q Ω n x

variable {k F Q} {σ τ : Ω ≃ₐ[κ] Ω} {m n : ι → Multiplicative ℤ}

theorem hasPartialFrobeniusDegree_def : HasPartialFrobeniusDegree k F Q σ n ↔
    ∀ x : perfectClosure Q Ω, σ x = partialFrobeniusPow k F κ Q Ω n x := Iff.rfl

/-- The identity has degree `0`. -/
theorem HasPartialFrobeniusDegree.one : HasPartialFrobeniusDegree k F Q (1 : Ω ≃ₐ[κ] Ω) 1 :=
  fun x ↦ by simp

/-- Degrees add under composition. -/
theorem HasPartialFrobeniusDegree.mul (hσ : HasPartialFrobeniusDegree k F Q σ m)
    (hτ : HasPartialFrobeniusDegree k F Q τ n) : HasPartialFrobeniusDegree k F Q (σ * τ) (m * n) :=
  fun x ↦ by rw [AlgEquiv.mul_apply, hτ, hσ, map_mul, AlgEquiv.mul_apply]

/-- The inverse has the opposite degree. -/
theorem HasPartialFrobeniusDegree.inv (hσ : HasPartialFrobeniusDegree k F Q σ n) :
    HasPartialFrobeniusDegree k F Q σ⁻¹ n⁻¹ := fun x ↦ σ.injective <| by
  rw [hσ, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, mul_inv_cancel,
    map_one, AlgEquiv.one_apply, AlgEquiv.one_apply]

/-- The degree of an automorphism is determined by its restriction to `Q`. -/
private theorem hasPartialFrobeniusDegree_iff_algebraMap : HasPartialFrobeniusDegree k F Q σ n ↔
    ∀ y : Q, σ (algebraMap Q Ω y) =
      (partialFrobeniusPow k F κ Q Ω n (algebraMap Q (perfectClosure Q Ω) y) : Ω) := by
  refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, IntermediateField.coe_algebraMap_apply]
  · let f : perfectClosure Q Ω →+* Ω := (σ : Ω →+* Ω).comp (algebraMap _ Ω)
    let g : perfectClosure Q Ω →+* Ω := (algebraMap (perfectClosure Q Ω) Ω).comp
      (partialFrobeniusPow k F κ Q Ω n : perfectClosure Q Ω →+* perfectClosure Q Ω)
    suffices f = g from DFunLike.congr_fun this
    refine IsPurelyInseparable.injective_comp_algebraMap Q _ Ω (RingHom.ext fun y ↦ ?_)
    simpa [f, g, ← IsScalarTower.algebraMap_apply] using h y

section Coordinates

variable [Algebra k Ω] [Algebra (⨂[k] i, F i) Q]
  [IsScalarTower (⨂[k] i, F i) ((⨂[k] i, F i) ⊗[k] κ) Q]

/-- **Partial Frobenius degrees in coordinates**: an automorphism over `κ` has degree `n` if and
only if, for every `i`, it acts on the `i`-th factor as the `n i`-th power of the `q`-power
Frobenius automorphism of `Ω`. -/
theorem hasPartialFrobeniusDegree_iff : HasPartialFrobeniusDegree k F Q σ n ↔
    ∀ i (x : F i), σ (algebraMap Q Ω (coordinateEmbedding k F Q i x)) =
      (FiniteField.frobeniusAlgEquiv k Ω (ringExpChar Ω) ^ (n i).toAdd)
        (algebraMap Q Ω (coordinateEmbedding k F Q i x)) := by
  simp only [← coe_partialFrobeniusPow_coordinateEmbedding k F κ,
    hasPartialFrobeniusDegree_iff_algebraMap]
  refine ⟨fun h i x ↦ h _, fun h ↦ DFunLike.congr_fun (?_ : (σ : Ω →+* Ω).comp (algebraMap Q Ω) =
    ((algebraMap (perfectClosure Q Ω) Ω).comp
      (partialFrobeniusPow k F κ Q Ω n : perfectClosure Q Ω →+* perfectClosure Q Ω)).comp
        (algebraMap Q (perfectClosure Q Ω)))⟩
  refine ringHom_ext_coordinateEmbedding (k := k) (F := F) (κ := κ) (fun c ↦ ?_) h
  simp [← IsScalarTower.algebraMap_apply]

omit [Algebra k Ω] in
/-- **The total Frobenius** has degree `1` in every coordinate: an automorphism over `κ` has degree
`(1, …, 1)` if and only if it is the `q`-power map on every factor. -/
theorem hasPartialFrobeniusDegree_ofAdd_one_iff :
    HasPartialFrobeniusDegree k F Q σ (fun _ ↦ .ofAdd 1) ↔
      ∀ i (x : F i), σ (algebraMap Q Ω (coordinateEmbedding k F Q i x)) =
        algebraMap Q Ω (coordinateEmbedding k F Q i x) ^ Fintype.card k := by
  let _ : Algebra k Ω := Algebra.compHom Ω (algebraMap k κ)
  simp [hasPartialFrobeniusDegree_iff]

end Coordinates

/-- **The partial Frobenius degree is unique** when every factor is infinite. -/
theorem HasPartialFrobeniusDegree.unique [∀ i, Infinite (F i)]
    (hm : HasPartialFrobeniusDegree k F Q σ m) (hn : HasPartialFrobeniusDegree k F Q σ n) :
    m = n := by
  let _ : Algebra k Ω := Algebra.compHom Ω (algebraMap k κ)
  let _ : Algebra (⨂[k] i, F i) Q :=
    Algebra.compHom Q (algebraMap (⨂[k] i, F i) ((⨂[k] i, F i) ⊗[k] κ))
  have : IsScalarTower (⨂[k] i, F i) ((⨂[k] i, F i) ⊗[k] κ) Q :=
    .of_algebraMap_eq (R := ⨂[k] i, F i) (S := (⨂[k] i, F i) ⊗[k] κ) (A := Q) fun _ ↦ rfl
  refine funext fun i ↦ Multiplicative.toAdd.injective <| FiniteField.eq_of_forall_zpow_apply_eq
    ((algebraMap Q Ω).comp (coordinateEmbedding k F Q i)).injective
    (FiniteField.frobeniusAlgEquiv_apply k Ω (ringExpChar Ω)) Fintype.one_lt_card fun x ↦ ?_
  exact (hasPartialFrobeniusDegree_iff.1 hm i x).symm.trans (hasPartialFrobeniusDegree_iff.1 hn i x)

variable (k F κ Q Ω) in
/-- **The Frobenius–Weil group** of the function field `Q` of a product `∏ i, X i` over `κ`: the
automorphisms over `κ` of the extension `Ω` of `Q` whose restriction to the perfection of `Q` is a
product of integer powers of the partial Frobenius maps. The usual case is that of an algebraic
closure `κ` of `k` and an algebraic closure `Ω` of `Q`. -/
def frobeniusWeilGroup : Subgroup (Ω ≃ₐ[κ] Ω) where
  carrier := {σ | ∃ n, HasPartialFrobeniusDegree k F Q σ n}
  one_mem' := ⟨1, .one⟩
  mul_mem' := fun ⟨_, hm⟩ ⟨_, hn⟩ ↦ ⟨_, hm.mul hn⟩
  inv_mem' := fun ⟨_, hn⟩ ↦ ⟨_, hn.inv⟩

theorem mem_frobeniusWeilGroup_iff :
    σ ∈ frobeniusWeilGroup k F κ Q Ω ↔ ∃ n, HasPartialFrobeniusDegree k F Q σ n := Iff.rfl

theorem HasPartialFrobeniusDegree.mem_frobeniusWeilGroup
    (h : HasPartialFrobeniusDegree k F Q σ n) : σ ∈ frobeniusWeilGroup k F κ Q Ω := ⟨n, h⟩

/-- An automorphism of `Ω` over `κ` has degree `0` if and only if it fixes `Q`. -/
theorem hasPartialFrobeniusDegree_one_iff :
    HasPartialFrobeniusDegree k F Q σ 1 ↔ ∀ y : Q, σ (algebraMap Q Ω y) = algebraMap Q Ω y := by
  simp only [hasPartialFrobeniusDegree_iff_algebraMap, map_one, AlgEquiv.one_apply,
    IntermediateField.coe_algebraMap_apply]

namespace frobeniusWeilGroup

section Degree

variable [∀ i, Infinite (F i)]

variable (k F κ Q Ω) in
/-- **The degree map** of the Frobenius–Weil group: the homomorphism to `ℤ ^ ι` that records the
exponents of the partial Frobenius maps. -/
noncomputable def degree : frobeniusWeilGroup k F κ Q Ω →* (ι → Multiplicative ℤ) where
  toFun σ := (mem_frobeniusWeilGroup_iff.1 σ.property).choose
  map_one' := (mem_frobeniusWeilGroup_iff.1 (one_mem _)).choose_spec.unique .one
  map_mul' σ τ := (mem_frobeniusWeilGroup_iff.1 (σ * τ).property).choose_spec.unique <|
    (mem_frobeniusWeilGroup_iff.1 σ.property).choose_spec.mul
      (mem_frobeniusWeilGroup_iff.1 τ.property).choose_spec

/-- An element of the Frobenius–Weil group has its degree as partial Frobenius degree. -/
theorem hasPartialFrobeniusDegree_degree (σ : frobeniusWeilGroup k F κ Q Ω) :
    HasPartialFrobeniusDegree k F Q (σ : Ω ≃ₐ[κ] Ω) (degree k F κ Q Ω σ) :=
  (mem_frobeniusWeilGroup_iff.1 σ.property).choose_spec

theorem degree_eq_iff {σ : frobeniusWeilGroup k F κ Q Ω} :
    degree k F κ Q Ω σ = n ↔ HasPartialFrobeniusDegree k F Q (σ : Ω ≃ₐ[κ] Ω) n :=
  ⟨fun h ↦ h ▸ hasPartialFrobeniusDegree_degree σ, (hasPartialFrobeniusDegree_degree σ).unique⟩

end Degree

variable (k F κ Q Ω) in
/-- **The inclusion of the geometric Galois group**: an automorphism of `Ω` over `Q` belongs to the
Frobenius–Weil group. For an algebraic closure `κ` of `k`, the field `Q` contains all constants, so
that the automorphism group of an algebraic closure `Ω` over `Q` is the geometric Galois group. -/
def ofGeometric : (Ω ≃ₐ[Q] Ω) →* frobeniusWeilGroup k F κ Q Ω where
  toFun σ := ⟨σ.restrictScalars κ, HasPartialFrobeniusDegree.mem_frobeniusWeilGroup
    (hasPartialFrobeniusDegree_one_iff.2 fun y ↦ σ.commutes y)⟩
  map_one' := Subtype.ext (map_one (AlgEquiv.restrictScalarsHom κ (S := Q) (A := Ω)))
  map_mul' σ τ := Subtype.ext (map_mul (AlgEquiv.restrictScalarsHom κ (S := Q)) σ τ)

@[simp]
theorem coe_ofGeometric (σ : Ω ≃ₐ[Q] Ω) :
    (ofGeometric k F κ Q Ω σ : Ω ≃ₐ[κ] Ω) = σ.restrictScalars κ := (rfl)

variable (k F κ Q Ω) in
theorem ofGeometric_injective : Function.Injective (ofGeometric k F κ Q Ω) :=
  fun _ _ h ↦ AlgEquiv.restrictScalars_injective κ (congr_arg Subtype.val h)

variable [∀ i, Infinite (F i)]

/-- Elements of the geometric Galois group have degree zero in every coordinate. -/
@[simp]
theorem degree_ofGeometric (σ : Ω ≃ₐ[Q] Ω) : degree k F κ Q Ω (ofGeometric k F κ Q Ω σ) = 1 :=
  degree_eq_iff.2 <| hasPartialFrobeniusDegree_one_iff.2 fun y ↦ σ.commutes y

variable (k F κ Q Ω) in
/-- The kernel of the degree map is the geometric Galois group. -/
theorem range_ofGeometric : (ofGeometric k F κ Q Ω).range = (degree k F κ Q Ω).ker := by
  refine le_antisymm ?_ fun σ hσ ↦ ?_
  · rintro _ ⟨σ, rfl⟩
    exact degree_ofGeometric σ
  · have h := hasPartialFrobeniusDegree_one_iff.1 (degree_eq_iff.1 hσ)
    exact ⟨.ofCommutes ((σ : Ω ≃ₐ[κ] Ω) : Ω ≃+* Ω) h, Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)⟩

end frobeniusWeilGroup

end Perfect

section AlgClosed

variable {k F κ Q Ω} [IsAlgClosed Ω]

/-- **Every tuple of integers is a partial Frobenius degree** when `Ω` is algebraically closed. -/
theorem exists_hasPartialFrobeniusDegree (n : ι → Multiplicative ℤ) :
    ∃ σ : Ω ≃ₐ[κ] Ω, HasPartialFrobeniusDegree k F Q σ n :=
  (partialFrobeniusPow k F κ Q Ω n).exists_algEquiv_apply_algebraMap

namespace frobeniusWeilGroup

variable [∀ i, Infinite (F i)]

variable (k F κ Q Ω) in
/-- The degree map is surjective when `Ω` is algebraically closed. -/
theorem degree_surjective : Function.Surjective (degree k F κ Q Ω) := fun n ↦
  let ⟨σ, hσ⟩ := exists_hasPartialFrobeniusDegree (k := k) (F := F) (κ := κ) (Q := Q) (Ω := Ω) n
  ⟨⟨σ, hσ.mem_frobeniusWeilGroup⟩, degree_eq_iff.2 hσ⟩

variable (k F κ Q Ω) in
/-- **The Frobenius–Weil extension** `1 → Gal(Ω / Q) → FWeil → ℤ ^ ι → 1`. -/
noncomputable def groupExtension :
    GroupExtension (Ω ≃ₐ[Q] Ω) (frobeniusWeilGroup k F κ Q Ω) (ι → Multiplicative ℤ) where
  inl := ofGeometric k F κ Q Ω
  rightHom := degree k F κ Q Ω
  inl_injective := ofGeometric_injective k F κ Q Ω
  range_inl_eq_ker_rightHom := range_ofGeometric k F κ Q Ω
  rightHom_surjective := degree_surjective k F κ Q Ω

/-- The inclusion of the Frobenius–Weil extension is that of the geometric Galois group. -/
@[simp]
theorem groupExtension_inl : (groupExtension k F κ Q Ω).inl = ofGeometric k F κ Q Ω := (rfl)

/-- The projection of the Frobenius–Weil extension is the degree map. -/
@[simp]
theorem groupExtension_rightHom : (groupExtension k F κ Q Ω).rightHom = degree k F κ Q Ω := (rfl)

end frobeniusWeilGroup

end AlgClosed

end TauCeti
