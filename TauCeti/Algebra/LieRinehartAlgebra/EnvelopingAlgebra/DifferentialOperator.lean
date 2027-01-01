/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.Module
public import TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.PBW
public import TauCeti.RingTheory.Derivation.DifferentialOperator.AssociatedGraded
public import TauCeti.RingTheory.Derivation.DifferentialOperator.FiniteOrder
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.GradedFunLike
import TauCeti.RingTheory.Derivation.DifferentialOperator.FiniteExpansion
import TauCeti.RingTheory.Derivation.Projective

/-!
# The enveloping algebra of the derivations and differential operators

Let `A` be a commutative `R`-algebra. A representation of a Lie–Rinehart algebra `(A, L)` on an
`A`-module `M` is an action of the enveloping algebra `V(A, L)`, and an element which is a sum of
products of at most `m` elements of `L` acts by a differential operator of order at most `m`. For
`L = Der_R(A)` and `M = A` this compares `V(A, Der_R(A))` with the algebra `D_{A/R}` of Grothendieck
differential operators of finite order on `A`.

This file proves that the comparison is an isomorphism of filtered algebras when `A` is a
`ℚ`-algebra and `Ω[A⁄R]` is finite and projective, for instance when `A` is smooth over `R`. So
every differential operator is then a sum of composites of multiplications and derivations. With the
theorem of Poincaré--Birkhoff--Witt and Rinehart this gives an isomorphism of graded `A`-algebras

`Sym_A(Der_R(A)) ≃ gr D_{A/R}`,

which sends the product of `n` derivations to the symbol of degree `n` of their composite.

The assumption that `A` is a `ℚ`-algebra cannot be dropped. On `𝔽_p[x]` the operator
`xⁿ ↦ (n choose p) xⁿ⁻ᵖ` has order `p` and is not a sum of composites of multiplications and
derivations, and on `ℤ[x]` the same holds for half the second derivative. The comparison in orders
at most `m` needs only that `m!` is invertible in `A`.

## Main definitions and results

* `TauCeti.LieRinehartAlgebra.Representation.toAlgHom_mem_orderFiltration`: the step of index `p` of
  the filtration of `V(A, L)` acts by differential operators of order at most `p`.
* `TauCeti.LieRinehartAlgebra.map_filtration_toAlgHom_self_of_isUnit` and
  `TauCeti.LieRinehartAlgebra.Representation.toAlgHom_mem_orderFiltration_iff_of_isUnit`: the
  comparison in orders at most `m`, for `m!` invertible in `A`.
* `TauCeti.LieRinehartAlgebra.envelopingAlgebraEquivDifferentialOperators`: the isomorphism
  `V(A, Der_R(A)) ≃ D_{A/R}`.
* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.AssociatedGraded.toOrderFiltrationAssociatedGraded`:
  the map `gr V(A, L) → gr D_{A/R}`.
* `TauCeti.orderFiltration.symmetricAlgebraEquivAssociatedGraded`: the isomorphism
  `Sym_A(Der_R(A)) ≃ gr D_{A/R}`, which matches degrees by
  `TauCeti.orderFiltration.symmetricAlgebraToAssociatedGraded_mem_gradedPiece_iff`.

## The argument

Since `Ω[A⁄R]` is finite and projective, there are finitely many `fᵢ` in `A` and derivations `Xᵢ`
with `δ g = ∑ᵢ Xᵢ(g) δ(fᵢ)` for every derivation `δ`. For an operator `P` of order at most `m` the
*Euler identity* says that `m P - ∑ᵢ [P, fᵢ] ∘ Xᵢ` has order at most `m - 1`
(`TauCeti.nsmul_sub_sum_smulCommutator_comp_mem_differentialOperators`). As `[P, fᵢ]` has order at
most `m - 1` too, induction on `m` shows that `P` comes from the enveloping algebra. The same
identity holds in the enveloping algebra
(`TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.nsmul_sub_sum_mem_filtration`). If `v` in the step of
index `m` acts by an operator of order at most `m - 1`, then the commutators `[v, fᵢ]`, which lie in
the step of index `m - 1`, act by operators of order at most `m - 2`. By induction they lie in the
step of index `m - 2`, and the identity shows that `v` lies in the step of index `m - 1`.

## References

* G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc. 108
  (1963), 195–222.
* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8 and §16.11.
-/

public section

noncomputable section

open scoped Nat

namespace TauCeti.LieRinehartAlgebra

open EnvelopingAlgebra

/-! ### Representations act by differential operators -/

namespace Representation

variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The commutator of the action of `v` with the multiplication by `a` is the action of the
commutator of `v` and `a`. -/
theorem smulCommutator_toAlgHom (ρ : Representation R A L M) (a : A)
    (v : EnvelopingAlgebra R A L) :
    smulCommutator R a (ρ.toAlgHom v) =
      ρ.toAlgHom (v * ιAlg R A L a - ιAlg R A L a * v) := by
  ext m
  simp

/-- An element of the step of index `p` of the filtration of `V(A, L)` acts on every representation
by a differential operator of order at most `p`. -/
theorem toAlgHom_mem_orderFiltration (ρ : Representation R A L M) {p : ℤ}
    {v : EnvelopingAlgebra R A L} (hv : v ∈ filtration R A L p) :
    ρ.toAlgHom v ∈ orderFiltration R A M M p := by
  obtain hp | hp := lt_or_ge p 0
  · rw [filtration_eq_bot hp, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _
  lift p to ℕ using hp
  induction p generalizing v with
  | zero =>
    obtain ⟨a, rfl⟩ : v ∈ LinearMap.range (ιAlg R A L).toLinearMap := by simpa using hv
    simpa using Algebra.lsmul_mem_differentialOperators_zero (R := R) (M := M) a
  | succ m ih =>
    refine (mem_orderFiltration_iff_smulCommutator (by positivity)).2 fun a ↦ ?_
    rw [smulCommutator_toAlgHom, Nat.cast_succ, add_sub_cancel_right]
    refine ih ?_
    simpa using mul_sub_mul_mem_filtration hv (ιAlg_mem_filtration_zero a)

/-- Every element of `V(A, L)` acts on every representation by a differential operator of finite
order. -/
theorem toAlgHom_mem_differentialOperatorsSubalgebra (ρ : Representation R A L M)
    (v : EnvelopingAlgebra R A L) : ρ.toAlgHom v ∈ differentialOperatorsSubalgebra R A M := by
  obtain ⟨m, hm⟩ := exists_mem_filtration v
  rw [mem_differentialOperatorsSubalgebra]
  exact ⟨m, by simpa using ρ.toAlgHom_mem_orderFiltration hm⟩

end Representation

/-! ### The Euler identity in the enveloping algebra -/

section Euler

variable {R A L ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [Module A L] [LieRingModule L A] [Fintype ι] {f : ι → A} {x : ι → L}

/-- The Euler identity for a product of elements of `L`. -/
private theorem length_nsmul_sub_sum_mem_filtration (hx : ∀ y : L, ∑ i, ⁅y, f i⁆ • x i = y)
    (l : List L) :
    l.length • (l.map (ιLie R A L)).prod - ∑ i, ((l.map (ιLie R A L)).prod * ιAlg R A L (f i) -
      ιAlg R A L (f i) * (l.map (ιLie R A L)).prod) * ιLie R A L (x i) ∈
        filtration R A L (l.length - 1) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    set w := (l.map (ιLie R A L)).prod with hw
    have hy : ιLie R A L y = ∑ i, ιAlg R A L ⁅y, f i⁆ * ιLie R A L (x i) := by
      simp [ιAlg_mul_ιLie, ← map_sum, hx]
    -- The derivation `⁅·, fᵢ⁆` applied to the product `y * w`.
    have h (i : ι) : (ιLie R A L y * w * ιAlg R A L (f i) - ιAlg R A L (f i) * (ιLie R A L y * w)) *
        ιLie R A L (x i) =
          ιLie R A L y * ((w * ιAlg R A L (f i) - ιAlg R A L (f i) * w) * ιLie R A L (x i)) +
            (ιAlg R A L ⁅y, f i⁆ * ιLie R A L (x i) * w -
              ιAlg R A L ⁅y, f i⁆ * (ιLie R A L (x i) * w - w * ιLie R A L (x i))) := by
      rw [← ιLie_mul_ιAlg_sub]
      noncomm_ring
    have key : (l.length + 1) • (ιLie R A L y * w) -
        ∑ i, (ιLie R A L y * w * ιAlg R A L (f i) - ιAlg R A L (f i) * (ιLie R A L y * w)) *
          ιLie R A L (x i) =
        ιLie R A L y * (l.length • w -
          ∑ i, (w * ιAlg R A L (f i) - ιAlg R A L (f i) * w) * ιLie R A L (x i)) +
        ∑ i, ιAlg R A L ⁅y, f i⁆ * (ιLie R A L (x i) * w - w * ιLie R A L (x i)) := by
      simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hy,
        ← Finset.mul_sum, mul_sub, mul_smul_comm, succ_nsmul]
      abel
    rw [List.map_cons, List.prod_cons, List.length_cons, ← hw, key]
    refine add_mem ?_ (sum_mem fun i _ ↦ ιAlg_mul_mem_filtration _ ?_)
    · simpa using ιLie_mul_mem_filtration y ih
    · simpa using mul_sub_mul_mem_filtration (ιLie_mem_filtration_one (x i))
        (prod_map_ιLie_mem_filtration (R := R) (A := A) (l := l) le_rfl)

/-- **The Euler identity in the enveloping algebra.** Let `fᵢ` be finitely many elements of `A` and
`xᵢ` elements of `L` with `y = ∑ᵢ ⁅y, fᵢ⁆ xᵢ` for every `y : L`. If `v` lies in the step of index
`m` of the filtration of `V(A, L)`, then `m v - ∑ᵢ ⁅v, fᵢ⁆ xᵢ` lies in the step of index `m - 1`.
This is the counterpart of
`TauCeti.nsmul_sub_sum_smulCommutator_comp_mem_differentialOperators`. -/
theorem EnvelopingAlgebra.nsmul_sub_sum_mem_filtration (hx : ∀ y : L, ∑ i, ⁅y, f i⁆ • x i = y)
    {m : ℕ} {v : EnvelopingAlgebra R A L} (hv : v ∈ filtration R A L m) :
    m • v - ∑ i, (v * ιAlg R A L (f i) - ιAlg R A L (f i) * v) * ιLie R A L (x i) ∈
      filtration R A L (m - 1) := by
  induction hv using filtration_induction with
  | zero => simp
  | add v w _ _ ihv ihw =>
    convert add_mem ihv ihw using 1
    simp only [nsmul_add, add_mul, mul_add, add_sub_add_comm, Finset.sum_add_distrib]
  | mul_prod a l hl =>
    set w := (l.map (ιLie R A L)).prod
    have hwl : w ∈ filtration R A L l.length := prod_map_ιLie_mem_filtration le_rfl
    have h (i : ι) : (ιAlg R A L a * w * ιAlg R A L (f i) - ιAlg R A L (f i) * (ιAlg R A L a * w)) *
        ιLie R A L (x i) =
          ιAlg R A L a * ((w * ιAlg R A L (f i) - ιAlg R A L (f i) * w) * ιLie R A L (x i)) := by
      rw [← mul_assoc (ιAlg R A L (f i)), ← map_mul, mul_comm (f i), map_mul]
      noncomm_ring
    have hsplit : m • w - ∑ i, (w * ιAlg R A L (f i) - ιAlg R A L (f i) * w) * ιLie R A L (x i) =
        (m - l.length) • w + (l.length • w -
          ∑ i, (w * ιAlg R A L (f i) - ιAlg R A L (f i) * w) * ιLie R A L (x i)) := by
      rw [← add_sub_assoc, ← add_nsmul, Nat.sub_add_cancel (by exact_mod_cast hl)]
    rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.mul_sum, ← mul_smul_comm, ← mul_sub, hsplit]
    refine ιAlg_mul_mem_filtration a (add_mem ?_ (filtration_mono R A L (by omega)
      (length_nsmul_sub_sum_mem_filtration hx l)))
    -- A product of fewer than `m` elements of `L` already lies in the step of index `m - 1`.
    obtain hlm | hlm := (Nat.cast_le.1 hl).eq_or_lt
    · simp [hlm]
    · exact nsmul_mem (filtration_mono R A L (by omega) hwl) _

/-- Let `fᵢ` be finitely many elements of `A` and `xᵢ` elements of `L` with `y = ∑ᵢ ⁅y, fᵢ⁆ xᵢ` for
every `y : L`. Let `v` lie in the step of index `m` of the filtration of `V(A, L)`, where `m!` is
invertible in `A`. If `v` acts on a faithful `A`-module by a differential operator of order at most
`p`, then `v` lies in the step of index `p`. For negative `p` this says that the representation is
injective on the step of index `m`. -/
theorem Representation.mem_filtration_of_toAlgHom_mem_orderFiltration {M : Type*} [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] [FaithfulSMul A M] (ρ : Representation R A L M)
    (hx : ∀ y : L, ∑ i, ⁅y, f i⁆ • x i = y) {m : ℕ} (hm : IsUnit (m ! : A))
    {v : EnvelopingAlgebra R A L} (hv : v ∈ filtration R A L m) {p : ℤ}
    (h : ρ.toAlgHom v ∈ orderFiltration R A M M p) : v ∈ filtration R A L p := by
  induction m generalizing v p with
  | zero =>
    obtain hp | hp := le_or_gt 0 p
    · exact filtration_mono R A L (by simpa using hp) hv
    obtain ⟨a, rfl⟩ : v ∈ LinearMap.range (ιAlg R A L).toLinearMap := by simpa using hv
    rw [orderFiltration_eq_bot hp, Submodule.mem_bot] at h
    obtain rfl : a = 0 := eq_of_smul_eq_smul (α := M) fun u ↦ by
      simpa using LinearMap.congr_fun h u
    simp
  | succ m ih =>
    obtain hp | hp := le_or_gt ((m + 1 : ℕ) : ℤ) p
    · exact filtration_mono R A L hp hv
    rw [Nat.factorial_succ, Nat.cast_mul, IsUnit.mul_iff] at hm
    -- By the Euler identity `v` lies one step lower, since the commutators `⁅v, fᵢ⁆` do.
    refine ih hm.2 ((nsmul_mem_filtration_iff hm.1).1 ?_) h
    rw [← sub_add_cancel ((m + 1) • v) (∑ i, (v * ιAlg R A L (f i) - ιAlg R A L (f i) * v) *
      ιLie R A L (x i))]
    refine add_mem (by simpa using nsmul_sub_sum_mem_filtration hx hv) (sum_mem fun i _ ↦ ?_)
    have hi : v * ιAlg R A L (f i) - ιAlg R A L (f i) * v ∈ filtration R A L (p - 1) := by
      refine ih hm.2 (by simpa using mul_sub_mul_mem_filtration hv (ιAlg_mem_filtration_zero _)) ?_
      rw [← ρ.smulCommutator_toAlgHom]
      exact smulCommutator_mem_orderFiltration _ h
    exact filtration_mono R A L (by omega)
      (SetLike.mul_mem_graded hi (ιLie_mem_filtration_one (x i)))

end Euler

/-! ### Differential operators in terms of derivations -/

section Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- In the representation of the derivations of `A` on `A`, a derivation acts as itself. -/
@[simp]
theorem Representation.self_toLieHom_derivation (δ : Derivation R A A) :
    (Representation.self R A (Derivation R A A)).toLieHom δ = (δ : A →ₗ[R] A) :=
  LinearMap.ext fun a ↦ by simp

/-- Let `fᵢ` be finitely many elements of `A` and `Xᵢ` derivations of `A` with
`δ g = ∑ᵢ Xᵢ(g) δ(fᵢ)` for every derivation `δ` of `A`, and let `m!` be invertible in `A`. Then
every differential operator on `A` of order at most `m` is the action of an element of the step of
index `m` of the filtration of the enveloping algebra `V(A, Der_R(A))`: it is a sum of composites of
a multiplication and at most `m` derivations. -/
theorem differentialOperators_le_map_filtration {ι : Type*} [Fintype ι] {f : ι → A}
    {X : ι → Derivation R A A}
    (hX : ∀ (δ : Derivation R A A) (g : A), δ g = ∑ i, X i g • δ (f i)) {m : ℕ}
    (hm : IsUnit (m ! : A)) :
    differentialOperators R A A A m ≤ (filtration R A (Derivation R A A) m).map
      (Representation.self R A (Derivation R A A)).toAlgHom.toLinearMap := by
  set ρ := Representation.self R A (Derivation R A A)
  induction m with
  | zero =>
    intro P hP
    refine ⟨ιAlg R A _ (P 1), ιAlg_mem_filtration_zero _, LinearMap.ext fun a ↦ ?_⟩
    have h := mem_differentialOperators_zero_iff.1 hP a 1
    simp only [smul_eq_mul, mul_one] at h
    simp [h, mul_comm]
  | succ m ih =>
    intro P hP
    rw [Nat.factorial_succ, Nat.cast_mul, IsUnit.mul_iff] at hm
    replace ih := ih hm.2
    -- The Euler identity writes `(m + 1) P` as the action of some `v`; divide by `m + 1`.
    obtain ⟨w, hw, hwP⟩ := ih (nsmul_sub_sum_smulCommutator_comp_mem_differentialOperators hX
      (nabla := fun i ↦ (X i : A →ₗ[R] A)) (fun i g ↦ by ext; simp [mul_comm]) hP)
    choose u hu huP using fun i ↦ ih (smulCommutator_mem_differentialOperators hP (f i))
    obtain ⟨b, hb⟩ := hm.1.exists_left_inv
    refine ⟨ιAlg R A _ b * (w + ∑ i, u i * ιLie R A _ (X i)), ιAlg_mul_mem_filtration b
      (add_mem (filtration_mono R A _ (by simp) hw) (sum_mem fun i _ ↦ by
        simpa using SetLike.mul_mem_graded (hu i) (ιLie_mem_filtration_one (X i)))), ?_⟩
    have hsum : ρ.toAlgHom (w + ∑ i, u i * ιLie R A _ (X i)) = (m + 1) • P := by
      rw [map_add, map_sum, ← AlgHom.toLinearMap_apply, hwP, sub_add_eq_add_sub, sub_eq_iff_eq_add]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_mul, Representation.toAlgHom_ιLie, Representation.self_toLieHom_derivation,
        Module.End.mul_eq_comp, ← huP i, AlgHom.toLinearMap_apply]
    rw [AlgHom.toLinearMap_apply, map_mul, hsum]
    rw [Representation.toAlgHom_ιAlg, ← Nat.cast_smul_eq_nsmul A]
    ext a
    simpa [mul_assoc] using congrArg (· * P a) hb

variable [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]

variable (R) in
/-- Suppose that `Ω[A⁄R]` is finite and projective, for instance that `A` is smooth over `R`, and
that `m!` is invertible in `A`. Then the differential operators on `A` of order at most `m` are
the actions of the elements of the step of index `m` of the filtration of the enveloping algebra
`V(A, Der_R(A))`. -/
theorem map_filtration_toAlgHom_self_of_isUnit {m : ℕ} (hm : IsUnit (m ! : A)) :
    (filtration R A (Derivation R A A) m).map
      (Representation.self R A (Derivation R A A)).toAlgHom.toLinearMap =
        differentialOperators R A A A m := by
  obtain ⟨n, f, X, h⟩ := KaehlerDifferential.exists_forall_D_eq_sum_smul R A
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv ↦ ?_)
    (differentialOperators_le_map_filtration
      (fun δ ↦ δ.apply_eq_sum_smul_of_forall_D_eq_sum_smul h) hm)
  simpa using Representation.toAlgHom_mem_orderFiltration (.self R A (Derivation R A A)) hv

/-- Suppose that `Ω[A⁄R]` is finite and projective and that `m!` is invertible in `A`. An element of
the step of index `m` of the filtration of `V(A, Der_R(A))` lies in the step of index `p` exactly
when it acts on a faithful `A`-module by a differential operator of order at most `p`. -/
theorem Representation.toAlgHom_mem_orderFiltration_iff_of_isUnit {M : Type*} [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] [FaithfulSMul A M]
    (ρ : Representation R A (Derivation R A A) M)
    {m : ℕ} (hm : IsUnit (m ! : A)) {v : EnvelopingAlgebra R A (Derivation R A A)}
    (hv : v ∈ filtration R A (Derivation R A A) m) {p : ℤ} :
    ρ.toAlgHom v ∈ orderFiltration R A M M p ↔ v ∈ filtration R A (Derivation R A A) p := by
  obtain ⟨n, f, X, h⟩ := KaehlerDifferential.exists_forall_D_eq_sum_smul R A
  exact ⟨ρ.mem_filtration_of_toAlgHom_mem_orderFiltration
    (fun δ ↦ δ.sum_lie_smul_eq_of_forall_D_eq_sum_smul h) hm hv, ρ.toAlgHom_mem_orderFiltration⟩

variable [Algebra ℚ A]

/-- If `A` is a `ℚ`-algebra and `Ω[A⁄R]` is finite and projective, an element of `V(A, Der_R(A))`
lies in the step of index `p` of the filtration exactly when it acts on a faithful `A`-module by a
differential operator of order at most `p`. -/
@[simp]
theorem Representation.toAlgHom_mem_orderFiltration_iff {M : Type*} [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] [FaithfulSMul A M]
    (ρ : Representation R A (Derivation R A A) M)
    {v : EnvelopingAlgebra R A (Derivation R A A)} {p : ℤ} :
    ρ.toAlgHom v ∈ orderFiltration R A M M p ↔ v ∈ filtration R A (Derivation R A A) p := by
  obtain ⟨m, hm⟩ := exists_mem_filtration v
  exact ρ.toAlgHom_mem_orderFiltration_iff_of_isUnit
    (isUnit_natCast_of_ne_zero ℚ m.factorial_ne_zero) hm

/-- If `A` is a `ℚ`-algebra and `Ω[A⁄R]` is finite and projective, the enveloping algebra
`V(A, Der_R(A))` acts faithfully on every faithful `A`-module with a representation. -/
theorem Representation.toAlgHom_injective {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [FaithfulSMul A M] (ρ : Representation R A (Derivation R A A) M) :
    Function.Injective ρ.toAlgHom :=
  (injective_iff_map_eq_zero _).2 fun v hv ↦ by
    have h : v ∈ filtration R A (Derivation R A A) (-1) :=
      ρ.toAlgHom_mem_orderFiltration_iff.1 (hv ▸ zero_mem _)
    simpa [filtration_eq_bot] using h

variable (R A) in
/-- If `A` is a `ℚ`-algebra and `Ω[A⁄R]` is finite and projective, the differential operators on `A`
of order at most `p` are the actions of the elements of the step of index `p` of the filtration of
`V(A, Der_R(A))`. -/
theorem map_filtration_toAlgHom_self (p : ℤ) :
    (filtration R A (Derivation R A A) p).map
      (Representation.self R A (Derivation R A A)).toAlgHom.toLinearMap =
        orderFiltration R A A A p := by
  obtain hp | hp := lt_or_ge p 0
  · rw [filtration_eq_bot hp, orderFiltration_eq_bot hp, Submodule.map_bot]
  · lift p to ℕ using hp
    rw [orderFiltration_natCast]
    exact map_filtration_toAlgHom_self_of_isUnit R
      (isUnit_natCast_of_ne_zero ℚ (A := A) p.factorial_ne_zero)

variable (R A) in
/-- If `A` is a `ℚ`-algebra and `Ω[A⁄R]` is finite and projective, the actions on `A` of the
elements of `V(A, Der_R(A))` are all the differential operators of finite order. -/
theorem range_toAlgHom_self :
    (Representation.self R A (Derivation R A A)).toAlgHom.range =
      differentialOperatorsSubalgebra R A A := by
  refine le_antisymm ?_ fun P hP ↦ ?_
  · rintro _ ⟨v, rfl⟩
    exact Representation.toAlgHom_mem_differentialOperatorsSubalgebra _ v
  · rw [mem_differentialOperatorsSubalgebra] at hP
    obtain ⟨m, hm⟩ := hP
    have hP : P ∈ orderFiltration R A A A m := by simpa using hm
    rw [← map_filtration_toAlgHom_self] at hP
    obtain ⟨v, -, hv⟩ := hP
    exact ⟨v, hv⟩

variable (R A) in
/-- **Differential operators are generated by derivations.** If `A` is a `ℚ`-algebra and `Ω[A⁄R]` is
finite and projective, for instance for `A` smooth over `R`, the enveloping algebra of the
Lie–Rinehart algebra `Der_R(A)` is the algebra of the differential operators of finite order on `A`,
through its action on `A`. By
`TauCeti.LieRinehartAlgebra.Representation.toAlgHom_mem_orderFiltration_iff` the isomorphism
identifies the filtration of the enveloping algebra with the one by the order. -/
def envelopingAlgebraEquivDifferentialOperators :
    EnvelopingAlgebra R A (Derivation R A A) ≃ₐ[R] differentialOperatorsSubalgebra R A A :=
  (AlgEquiv.ofInjective _ (Representation.self R A (Derivation R A A)).toAlgHom_injective).trans
    (Subalgebra.equivOfEq _ _ (range_toAlgHom_self R A))

@[simp]
theorem coe_envelopingAlgebraEquivDifferentialOperators_apply
    (v : EnvelopingAlgebra R A (Derivation R A A)) :
    (envelopingAlgebraEquivDifferentialOperators R A v : Module.End R A) =
      (Representation.self R A (Derivation R A A)).toAlgHom v :=
  (rfl)

@[simp]
theorem toAlgHom_self_envelopingAlgebraEquivDifferentialOperators_symm
    (P : differentialOperatorsSubalgebra R A A) :
    (Representation.self R A (Derivation R A A)).toAlgHom
      ((envelopingAlgebraEquivDifferentialOperators R A).symm P) = P := by
  rw [← coe_envelopingAlgebraEquivDifferentialOperators_apply, AlgEquiv.apply_symm_apply]

/-- The inverse isomorphism sends a derivation to its image in the enveloping algebra. -/
@[simp]
theorem envelopingAlgebraEquivDifferentialOperators_symm_derivation (δ : Derivation R A A)
    (hδ : (δ : A →ₗ[R] A) ∈ differentialOperatorsSubalgebra R A A) :
    (envelopingAlgebraEquivDifferentialOperators R A).symm ⟨δ, hδ⟩ = ιLie R A _ δ :=
  (AlgEquiv.symm_apply_eq _).2 <| Subtype.ext <| by simp

/-- The inverse isomorphism sends the multiplication by `a : A` to the image of `a` in the
enveloping algebra. -/
@[simp]
theorem envelopingAlgebraEquivDifferentialOperators_symm_lsmul (a : A)
    (ha : Algebra.lsmul R R A a ∈ differentialOperatorsSubalgebra R A A) :
    (envelopingAlgebraEquivDifferentialOperators R A).symm ⟨_, ha⟩ = ιAlg R A _ a :=
  (AlgEquiv.symm_apply_eq _).2 <| Subtype.ext <| by simp

/-- The inverse isomorphism preserves and reflects the order. -/
@[simp]
theorem envelopingAlgebraEquivDifferentialOperators_symm_mem_filtration_iff
    {P : differentialOperatorsSubalgebra R A A} {p : ℤ} :
    (envelopingAlgebraEquivDifferentialOperators R A).symm P ∈
      filtration R A (Derivation R A A) p ↔ (P : Module.End R A) ∈ orderFiltration R A A A p := by
  rw [← (Representation.self R A (Derivation R A A)).toAlgHom_mem_orderFiltration_iff,
    toAlgHom_self_envelopingAlgebraEquivDifferentialOperators_symm]

end Derivation

/-! ### Symbols -/

namespace EnvelopingAlgebra.AssociatedGraded

section Map

variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieModule R L A]

/-- The map of associated graded `A`-algebras `gr V(A, L) → gr D_{A/R}` induced by the action of
`V(A, L)` on `A` by differential operators. -/
def toOrderFiltrationAssociatedGraded :
    AssociatedGraded R A L →ₐ[A] orderFiltration.AssociatedGraded R A where
  __ := (isAlmostCommutative_filtration R A L).map (isAlmostCommutative_orderFiltration R A)
    (Representation.self R A L).toAlgHom fun _ _ ↦ Representation.toAlgHom_mem_orderFiltration _
  commutes' := IsAlmostCommutative.map_algebraMap _ _ _ _ (τ := id) (by simp)

/-- As a function, the induced map is the one of `TauCeti.IsAlmostCommutative.map`. -/
theorem coe_toOrderFiltrationAssociatedGraded :
    ⇑(toOrderFiltrationAssociatedGraded R A L) =
      (isAlmostCommutative_filtration R A L).map (isAlmostCommutative_orderFiltration R A)
        (Representation.self R A L).toAlgHom
        fun _ _ ↦ Representation.toAlgHom_mem_orderFiltration _ :=
  (rfl)

variable {R A L}

/-- The induced map sends the symbol of `v` to the symbol of the operator by which `v` acts. -/
@[simp]
theorem toOrderFiltrationAssociatedGraded_symbol {p : ℤ} (v : filtration R A L p) :
    toOrderFiltrationAssociatedGraded R A L (symbol R A L p v) =
      orderFiltration.symbol R A p ⟨(Representation.self R A L).toAlgHom v,
        (Representation.self R A L).toAlgHom_mem_orderFiltration v.property⟩ := by
  rw [coe_toOrderFiltrationAssociatedGraded, IsAlmostCommutative.map_symbol]

/-- The induced map preserves degrees. -/
theorem toOrderFiltrationAssociatedGraded_mem_gradedPiece {p : ℤ} {u : AssociatedGraded R A L}
    (hu : u ∈ gradedPiece R A L p) :
    toOrderFiltrationAssociatedGraded R A L u ∈ orderFiltration.gradedPiece R A p := by
  rw [coe_toOrderFiltrationAssociatedGraded]
  exact IsAlmostCommutative.map_mem_gradedPiece _ _ _ _ hu

end Map

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The canonical map from the symmetric algebra of the derivations to the symbols of differential
operators factors through the one to the associated graded algebra of the enveloping algebra. -/
@[simp]
theorem toOrderFiltrationAssociatedGraded_pbwAssociatedGradedMap
    (s : SymmetricAlgebra A (Derivation R A A)) :
    toOrderFiltrationAssociatedGraded R A (Derivation R A A) (pbwAssociatedGradedMap R A _ s) =
      orderFiltration.symmetricAlgebraToAssociatedGraded R A s := by
  rw [← AlgHom.comp_apply]
  congr 1
  ext δ
  simp

variable (R A) [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]] [Algebra ℚ A]

/-- If `A` is a `ℚ`-algebra and `Ω[A⁄R]` is finite and projective, the map
`gr V(A, Der_R(A)) → gr D_{A/R}` is bijective. -/
theorem toOrderFiltrationAssociatedGraded_bijective :
    Function.Bijective (toOrderFiltrationAssociatedGraded R A (Derivation R A A)) := by
  rw [coe_toOrderFiltrationAssociatedGraded]
  refine ⟨(IsAlmostCommutative.map_injective_iff _ _ _ _).2 fun p v _ hv ↦ by simpa using hv,
    IsAlmostCommutative.map_surjective _ _ _ _ fun p ↦ ?_⟩
  rw [map_filtration_toAlgHom_self]
  exact le_sup_left

variable {R A} in
/-- If `A` is a `ℚ`-algebra and `Ω[A⁄R]` is finite and projective, the map
`gr V(A, Der_R(A)) → gr D_{A/R}` reflects degrees. -/
@[simp]
theorem toOrderFiltrationAssociatedGraded_mem_gradedPiece_iff {p : ℤ}
    {u : AssociatedGraded R A (Derivation R A A)} :
    toOrderFiltrationAssociatedGraded R A (Derivation R A A) u ∈ orderFiltration.gradedPiece R A p ↔
      u ∈ gradedPiece R A (Derivation R A A) p :=
  Graded.map_mem_iff_of_injective_of_map_mem (gradedPiece R A _) (orderFiltration.gradedPiece R A) _
    (toOrderFiltrationAssociatedGraded_bijective R A).injective fun _ _ ↦
      toOrderFiltrationAssociatedGraded_mem_gradedPiece

end EnvelopingAlgebra.AssociatedGraded

end TauCeti.LieRinehartAlgebra

namespace TauCeti.orderFiltration

open TauCeti.LieRinehartAlgebra TauCeti.LieRinehartAlgebra.EnvelopingAlgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]] [Algebra ℚ A]

/-- If `A` is a `ℚ`-algebra and `Ω[A⁄R]` is finite and projective, the canonical map
`Sym_A(Der_R(A)) → gr D_{A/R}` is bijective. -/
theorem symmetricAlgebraToAssociatedGraded_bijective :
    Function.Bijective (symmetricAlgebraToAssociatedGraded R A) := by
  have h : symmetricAlgebraToAssociatedGraded R A =
      (EnvelopingAlgebra.AssociatedGraded.toOrderFiltrationAssociatedGraded R A _).comp
        (pbwAssociatedGradedEquiv R A (Derivation R A A)).toAlgHom :=
    AlgHom.ext fun s ↦ by simp
  rw [h]
  exact (EnvelopingAlgebra.AssociatedGraded.toOrderFiltrationAssociatedGraded_bijective R A).comp
    (pbwAssociatedGradedEquiv R A (Derivation R A A)).bijective

/-- **The symbols of differential operators are the polynomials in the derivations.** If `A` is a
`ℚ`-algebra and `Ω[A⁄R]` is finite and projective, for instance for `A` smooth over `R`, the
associated graded algebra of the differential operators on `A` is the symmetric algebra of the
`A`-module `Der_R(A)`. The product of `n` derivations corresponds to the symbol of degree `n` of
their composite (`TauCeti.orderFiltration.symmetricAlgebraToAssociatedGraded_prod_map_ι`). -/
def symmetricAlgebraEquivAssociatedGraded :
    SymmetricAlgebra A (Derivation R A A) ≃ₐ[A] orderFiltration.AssociatedGraded R A :=
  AlgEquiv.ofBijective (symmetricAlgebraToAssociatedGraded R A)
    (symmetricAlgebraToAssociatedGraded_bijective R A)

@[simp]
theorem symmetricAlgebraEquivAssociatedGraded_apply (s : SymmetricAlgebra A (Derivation R A A)) :
    symmetricAlgebraEquivAssociatedGraded R A s = symmetricAlgebraToAssociatedGraded R A s :=
  (rfl)

@[simp]
theorem symmetricAlgebraEquivAssociatedGraded_symm_symmetricAlgebraToAssociatedGraded
    (s : SymmetricAlgebra A (Derivation R A A)) :
    (symmetricAlgebraEquivAssociatedGraded R A).symm (symmetricAlgebraToAssociatedGraded R A s) =
      s := by
  rw [← symmetricAlgebraEquivAssociatedGraded_apply, AlgEquiv.symm_apply_apply]

@[simp]
theorem symmetricAlgebraToAssociatedGraded_symmetricAlgebraEquivAssociatedGraded_symm
    (u : orderFiltration.AssociatedGraded R A) :
    symmetricAlgebraToAssociatedGraded R A ((symmetricAlgebraEquivAssociatedGraded R A).symm u) =
      u := by
  rw [← symmetricAlgebraEquivAssociatedGraded_apply, AlgEquiv.apply_symm_apply]

/-- The inverse isomorphism sends the symbol of a derivation to that derivation. -/
@[simp]
theorem symmetricAlgebraEquivAssociatedGraded_symm_symbol_derivation (δ : Derivation R A A) :
    (symmetricAlgebraEquivAssociatedGraded R A).symm
      (orderFiltration.symbol R A 1 ⟨δ, by simpa using δ.mem_differentialOperators_one⟩) =
        SymmetricAlgebra.ι A _ δ := by
  rw [← symmetricAlgebraToAssociatedGraded_ι,
    symmetricAlgebraEquivAssociatedGraded_symm_symmetricAlgebraToAssociatedGraded]

variable {R A} in
/-- An element of `Sym_A(Der_R(A))` is a form of degree `n` exactly when its image in `gr D_{A/R}`
is homogeneous of degree `n`, if `A` is a `ℚ`-algebra and `Ω[A⁄R]` is finite and projective. -/
@[simp]
theorem symmetricAlgebraToAssociatedGraded_mem_gradedPiece_iff {n : ℕ}
    {s : SymmetricAlgebra A (Derivation R A A)} :
    symmetricAlgebraToAssociatedGraded R A s ∈ orderFiltration.gradedPiece R A n ↔
      s ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Derivation R A A) n := by
  rw [← EnvelopingAlgebra.AssociatedGraded.toOrderFiltrationAssociatedGraded_pbwAssociatedGradedMap]
  simp only [
    EnvelopingAlgebra.AssociatedGraded.toOrderFiltrationAssociatedGraded_mem_gradedPiece_iff,
    pbwAssociatedGradedMap_mem_gradedPiece_iff]

variable {R A} in
/-- The inverse isomorphism preserves and reflects degrees. -/
@[simp]
theorem symmetricAlgebraEquivAssociatedGraded_symm_mem_homogeneousSubmodule_iff {n : ℕ}
    {u : orderFiltration.AssociatedGraded R A} :
    (symmetricAlgebraEquivAssociatedGraded R A).symm u ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Derivation R A A) n ↔
        u ∈ orderFiltration.gradedPiece R A n := by
  rw [← symmetricAlgebraToAssociatedGraded_mem_gradedPiece_iff,
    symmetricAlgebraToAssociatedGraded_symmetricAlgebraEquivAssociatedGraded_symm]

end TauCeti.orderFiltration
