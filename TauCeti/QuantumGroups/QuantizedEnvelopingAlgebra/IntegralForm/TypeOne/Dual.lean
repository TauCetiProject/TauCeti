/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Module.Dual.Grading
public import TauCeti.Algebra.HopfAlgebra.Module.LeftDual
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.TensorProduct
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Torus

/-!
# The trivial module and duals of type-1 modules

Let `U_k` be the specialized integral form over a field `k` for which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D k`). The trivial module, with `U_k` acting through the counit, is
type-1 and concentrated in weight `0`. The dual of a type-1 module `M` with finitely many weights,
with `U_k` acting through the antipode, is type-1, and its weight space of weight `μ` consists of
the functionals vanishing on `M_λ` for every `λ ≠ -μ`. In particular this applies when `M` is
finite-dimensional. If the antipode `S` is bijective, the same holds for the dual on which `U_k`
acts through `S⁻¹`.

Together with the closure under tensor products, this makes the category `Rep_q(G)` of
finite-dimensional type-1 modules (`TypeOneModuleCat D k`) a monoidal subcategory of the category of
finite-dimensional `U_k`-modules, and the dual of an object of `Rep_q(G)` is again type-1.

The antipode sends `[Kᵢ; 0 choose r]` to `[Kᵢ⁻¹; 0 choose r]`, taken in the parameter `vᵢ = v^dᵢ`.
For `dᵢ ≠ 1` this is in general not one of the listed generators of `U_A`, so the weight laws do not
give its action directly. It is in the torus of `U_A`, and it acts on `M_μ` by
`[-⟨μ, hᵢ⟩ choose r]` at `qᵢ`.

The square of the antipode fixes the torus and multiplies `Eᵢ^(r)` and `Fᵢ^(r)` by units. So the
weight laws do not change when the action is twisted by `S²`. The action through `S` on the dual is
the twist by `S²` of the action through `S⁻¹`, and this gives the statement for `S⁻¹`.

## Main results

* `satisfiesWeightLaws_trivial`,
  `isTypeOne_trivial`: the trivial module is type-1.
* `SatisfiesWeightLaws.antipode_specializedSimpleToralBinomial_smul`:
  the action of the antipode of `[Kᵢ; 0 choose r]` on weight vectors.
* `SatisfiesWeightLaws.dual`: the dual of a type-1 module with
  finitely many weights is type-1.
* `IsTypeOne.dual`: the dual of a finite-dimensional type-1
  module is type-1.
* `SatisfiesWeightLaws.map_of_antipode_antipode`: the weight laws pass to the images under a linear
  map that is linear over `U_k` up to `S²`.
* `SatisfiesWeightLaws.leftDual`, `IsTypeOne.leftDual`: the same statements as for the dual, for the
  action through the inverse of the antipode.

The property `FiniteHopfModuleCat.isTypeOne`, which defines `Rep_q(G)`, contains the unit object and
is closed under tensor products, as an instance of `ObjectProperty.IsMonoidal`.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open CategoryTheory LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

open BialgebraModule

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k]

local notation "𝒰" => IntegralFormBaseChange D k

/-! ### The trivial module -/

/-- **The trivial module is type-1**, concentrated in weight `0`. -/
theorem satisfiesWeightLaws_trivial :
    SatisfiesWeightLaws D (Trivial k 𝒰)
      (InternalGrading.concentrated k (Trivial k 𝒰) (0 : X)).piece where
  k_smul {μ m} hm y := by
    rcases (InternalGrading.mem_concentrated_piece k _).mp hm with rfl | rfl
    · exact (trivialEquiv k 𝒰).injective (by simp)
    · simp
  toralBinomial_smul {μ m} hm y c n := by
    rcases (InternalGrading.mem_concentrated_piece k _).mp hm with rfl | rfl
    · exact (trivialEquiv k 𝒰).injective (by simp)
    · simp
  simpleToralBinomial_smul {μ m} hm i n := by
    rcases (InternalGrading.mem_concentrated_piece k _).mp hm with rfl | rfl
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · refine (trivialEquiv k 𝒰).injective ?_
        rw [map_zero, LinearMap.zero_apply, ← Nat.cast_zero, signedLaurentQuantumBinomial_natCast,
          laurentQuantumBinomial_eq_zero_of_lt (Nat.pos_of_ne_zero hn)]
        simp [counit_specializedSimpleToralBinomial D k i hn]
    · simp
  dividedE_smul_mem {μ m} hm i r := by
    rcases eq_or_ne r 0 with rfl | hr
    · simpa using hm
    · refine (InternalGrading.mem_concentrated_piece k _).mpr (.inr ?_)
      exact (trivialEquiv k 𝒰).injective (by simp [counit_specializedDividedE D k i hr])
  dividedF_smul_mem {μ m} hm i r := by
    rcases eq_or_ne r 0 with rfl | hr
    · simpa using hm
    · refine (InternalGrading.mem_concentrated_piece k _).mpr (.inr ?_)
      exact (trivialEquiv k 𝒰).injective (by simp [counit_specializedDividedF D k i hr])

variable (D k) in
/-- The trivial module is type-1. -/
theorem isTypeOne_trivial : IsTypeOne D k (Trivial k 𝒰) :=
  satisfiesWeightLaws_trivial.isTypeOne

/-! ### The dual -/

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]

omit [DecidableEq X] in
/-- The antipode of `[Kᵢ; 0 choose r]` acts on a vector of weight `μ` by `[-⟨μ, hᵢ⟩ choose r]` at
`qᵢ`. -/
theorem SatisfiesWeightLaws.antipode_specializedSimpleToralBinomial_smul {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) {μ : X} {m : M} (hm : m ∈ w μ) (i : ι) (r : ℕ) :
    HopfAlgebra.antipode k (specializedSimpleToralBinomial D k i r) • m =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (-D.pairing μ (D.coroot i)) r) • m := by
  rw [antipode_specializedSimpleToralBinomial,
    h.toralBinomial_pow_smul hm (D.symmetrizer_pos i), map_neg, add_zero]

/-- **Duals of type-1 modules with finitely many weights are type-1**: the dual weight space of
weight `μ` consists of the functionals vanishing on `M_λ` for every `λ ≠ -μ`. The hypothesis holds
if `M` has finitely many weights (`InternalGrading.finite_dualPiece_ne_bot`). -/
theorem SatisfiesWeightLaws.dual {G : InternalGrading k M X} (h : SatisfiesWeightLaws D M G.piece)
    (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite) :
    SatisfiesWeightLaws D (Dual k 𝒰 M)
      ((G.dual hG).map (dualEquiv k 𝒰 M).symm).piece where
  k_smul hφ y := smul_eq_smul_of_mem_map_dual_piece
    (fun m hm => by
      rw [antipode_specializedK, h.k_smul hm, map_neg, map_neg, LinearMap.neg_apply, neg_neg])
    (fun μ _ m hm => by
      rw [antipode_specializedK, h.k_smul hm]
      exact Submodule.smul_mem _ _ hm) hφ
  toralBinomial_smul hφ y c n := smul_eq_smul_of_mem_map_dual_piece
    (fun m hm => by
      rw [antipode_specializedToralBinomial, h.toralBinomial_smul hm, map_neg, map_neg,
        LinearMap.neg_apply, neg_neg])
    (fun μ _ m hm => by
      rw [antipode_specializedToralBinomial, h.toralBinomial_smul hm]
      exact Submodule.smul_mem _ _ hm) hφ
  simpleToralBinomial_smul hφ i n := smul_eq_smul_of_mem_map_dual_piece
    (fun m hm => by
      rw [h.antipode_specializedSimpleToralBinomial_smul hm, map_neg, LinearMap.neg_apply, neg_neg])
    (fun μ _ m hm => by
      rw [h.antipode_specializedSimpleToralBinomial_smul hm]
      exact Submodule.smul_mem _ _ hm) hφ
  dividedE_smul_mem hφ i r := smul_mem_map_dual_piece (fun μ m hm => by
    rw [antipode_specializedDividedE, ← algebraMap_smul k (_ : ℤ[T;T⁻¹]) (_ : 𝒰),
      smul_assoc, mul_smul, h.k_smul (h.dividedE_smul_mem hm i r)]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h.dividedE_smul_mem hm i r))) hφ
  dividedF_smul_mem hφ i r := by
    rw [sub_eq_add_neg]
    refine smul_mem_map_dual_piece (fun μ m hm => ?_) hφ
    rw [antipode_specializedDividedF, ← algebraMap_smul k (_ : ℤ[T;T⁻¹]) (_ : 𝒰),
      smul_assoc, mul_smul, h.k_smul hm, ← sub_eq_add_neg]
    exact Submodule.smul_mem _ _ (h.dividedF_smul_mem (Submodule.smul_mem _ _ hm) i r)

/-- **The dual of a finite-dimensional type-1 module is type-1.** -/
theorem IsTypeOne.dual [Module.Finite k M] (hM : IsTypeOne D k M) :
    IsTypeOne D k (Dual k 𝒰 M) := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.1 hM
  exact (hG.dual (G.finite_dualPiece_ne_bot G.finite_piece_ne_bot)).isTypeOne

/-! ### The dual with the action through the inverse of the antipode -/

section LeftDual

variable {M' : Type*} [AddCommGroup M'] [Module k M'] [Module (IntegralFormBaseChange D k) M']
  [IsScalarTower k (IntegralFormBaseChange D k) M']

omit [DecidableEq X] [IsScalarTower k (IntegralFormBaseChange D k) M] in
/-- If `S²(u) = vⁿ u` and `e` is linear over `U_k` up to `S²`, then `u • e m` is a multiple of
`e (u • m)`. -/
private theorem smul_mem_map_of_antipode_antipode {e : M →ₗ[k] M'}
    (he : ∀ (u : 𝒰) (m : M), e (u • m) = HopfAlgebra.antipode k (HopfAlgebra.antipode k u) • e m)
    {u : 𝒰} {n : ℤ}
    (hu : HopfAlgebra.antipode k (HopfAlgebra.antipode k u) = (T n : ℤ[T;T⁻¹]) • u)
    {N : Submodule k M} {m : M} (hm : u • m ∈ N) : u • e m ∈ N.map e := by
  have h := he u m
  rw [hu, ← algebraMap_smul k (T n : ℤ[T;T⁻¹]) u, smul_assoc] at h
  have h' : u • e m = algebraMap ℤ[T;T⁻¹] k (T (-n)) • e (u • m) := by
    rw [h, smul_smul, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one, one_smul]
  rw [h']
  exact (N.map e).smul_mem _ (Submodule.mem_map_of_mem hm)

omit [DecidableEq X] in
/-- The weight laws pass to the images under a `k`-linear map `e` with `e (u • m) = S²(u) • e m` for
all `u` in `U_k`. -/
theorem SatisfiesWeightLaws.map_of_antipode_antipode {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) (e : M →ₗ[k] M')
    (he : ∀ (u : 𝒰) (m : M),
      e (u • m) = HopfAlgebra.antipode k (HopfAlgebra.antipode k u) • e m) :
    SatisfiesWeightLaws D M' fun μ => (w μ).map e where
  k_smul := by
    rintro μ _ ⟨m, hm, rfl⟩ y
    have h' := he (specializedK D k y) m
    rw [antipode_specializedK, antipode_specializedK, neg_neg, h.k_smul hm, e.map_smul] at h'
    exact h'.symm
  toralBinomial_smul := by
    rintro μ _ ⟨m, hm, rfl⟩ y c n
    have h' := he (specializedToralBinomial D k y c n) m
    rw [antipode_specializedToralBinomial, antipode_specializedToralBinomial, neg_neg,
      h.toralBinomial_smul hm, e.map_smul] at h'
    exact h'.symm
  simpleToralBinomial_smul := by
    rintro μ _ ⟨m, hm, rfl⟩ i n
    have h' := he (specializedSimpleToralBinomial D k i n) m
    rw [antipode_specializedSimpleToralBinomial, antipode_specializedToralBinomialPow, neg_neg,
      specializedToralBinomialPow_symmetrizer_coroot, h.simpleToralBinomial_smul hm,
      e.map_smul] at h'
    exact h'.symm
  dividedE_smul_mem := by
    rintro μ _ ⟨m, hm, rfl⟩ i r
    exact smul_mem_map_of_antipode_antipode he (antipode_antipode_specializedDividedE D k i r)
      (h.dividedE_smul_mem hm i r)
  dividedF_smul_mem := by
    rintro μ _ ⟨m, hm, rfl⟩ i r
    exact smul_mem_map_of_antipode_antipode he (antipode_antipode_specializedDividedF D k i r)
      (h.dividedF_smul_mem hm i r)

/-- **The dual of a type-1 module with finitely many weights is type-1 for the action through
`S⁻¹`.** The weight spaces are those of `SatisfiesWeightLaws.dual`: the dual weight space of weight
`μ` consists of the functionals vanishing on `M_λ` for every `λ ≠ -μ`. -/
theorem SatisfiesWeightLaws.leftDual {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite)
    (hS : Function.Bijective (HopfAlgebra.antipode k : 𝒰 →ₗ[k] 𝒰)) :
    SatisfiesWeightLaws D (LeftDual k 𝒰 M hS)
      ((G.dual hG).map (leftDualEquiv k 𝒰 M hS).symm).piece := by
  have hw : ((G.dual hG).map (leftDualEquiv k 𝒰 M hS).symm).piece = fun μ =>
      (((G.dual hG).map (dualEquiv k 𝒰 M).symm).piece μ).map
        ((dualEquiv k 𝒰 M).trans (leftDualEquiv k 𝒰 M hS).symm).toLinearMap := by
    funext μ
    ext φ
    rw [Submodule.mem_map_equiv, InternalGrading.mem_dual_map_symm_piece_iff,
      InternalGrading.mem_dual_map_symm_piece_iff]
    simp
  rw [hw]
  refine (h.dual hG).map_of_antipode_antipode _ fun u φ => LeftDual.ext fun m => ?_
  simp

/-- **The dual of a finite-dimensional type-1 module is type-1 for the action through `S⁻¹`.** -/
theorem IsTypeOne.leftDual [Module.Finite k M] (hM : IsTypeOne D k M)
    (hS : Function.Bijective (HopfAlgebra.antipode k : 𝒰 →ₗ[k] 𝒰)) :
    IsTypeOne D k (LeftDual k 𝒰 M hS) := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.1 hM
  exact (hG.leftDual (G.finite_dualPiece_ne_bot G.finite_piece_ne_bot) hS).isTypeOne

end LeftDual

/-! ### The category `Rep_q(G)` -/

section Category

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] {D : CartanDatum ι X Y} {k : Type u} [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k]

/-- The trivial module is type-1, and tensor products of type-1 modules are type-1. So `Rep_q(G)` is
a monoidal category, with the tensor product of finite-dimensional `U_k`-modules. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).IsMonoidal where
  prop_unit := isTypeOne_trivial D k

end Category

end QuantizedEnvelopingAlgebra

end TauCeti
