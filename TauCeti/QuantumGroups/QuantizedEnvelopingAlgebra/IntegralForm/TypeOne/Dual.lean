/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Module.Dual.Basic
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.Convolution
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Vandermonde

/-!
# The trivial module and duals of type-1 modules

Let `U_k` be the specialized integral form over a field `k` for which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D k`). The trivial module, with `U_k` acting through the counit, is
type-1 and concentrated in weight `0`. The dual of a type-1 module `M` with finitely many weights,
with `U_k` acting through the antipode, is type-1, and its weight space of weight `μ` consists of
the functionals vanishing on `M_λ` for every `λ ≠ -μ`. In particular this applies when `M` is
finite-dimensional.

Together with the closure under tensor products, this makes the category `Rep_q(G)` of
finite-dimensional type-1 modules (`TypeOneModuleCat D k`) a monoidal subcategory of the category of
finite-dimensional `U_k`-modules, and the dual of an object of `Rep_q(G)` is again type-1.

The antipode sends `[Kᵢ; 0 choose r]` to `[Kᵢ⁻¹; 0 choose r]`, which is not one of the generators
of `U_A`. Its action on weight vectors is found from the antipode axiom by induction on `r`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.satisfiesWeightLaws_trivial`,
  `TauCeti.QuantizedEnvelopingAlgebra.isTypeOne_trivial`: the trivial module is type-1.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.dual`: the dual of a type-1 module with
  finitely many weights is type-1.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.dual`: the dual of a finite-dimensional type-1
  module is type-1.

The property `FiniteHopfModuleCat.isTypeOne`, which defines `Rep_q(G)`, contains the unit object and
is closed under tensor products, as an instance of `ObjectProperty.IsMonoidal`.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open CategoryTheory Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

open BialgebraModule

section Antipode

variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [AddCommMonoid M]
  [Module R M] [Module H M] [IsScalarTower R H M]

/-- The antipode axiom for the action on a module: `∑ S(a₁) a₂ m = ε(a) m`, where the first factors
of the coproduct are themselves products `f g`. -/
private theorem sum_antipode_mul_smul {κ : Type*} {s : Finset κ} {a : H} {f g f' : κ → H}
    (ha : Coalgebra.comul (R := R) a = ∑ i ∈ s, (f i * g i) ⊗ₜ[R] f' i) (m : M) :
    ∑ i ∈ s, HopfAlgebra.antipode R (g i) • HopfAlgebra.antipode R (f i) • f' i • m =
      Coalgebra.counit (R := R) a • m := by
  have h := congrArg (· • m) (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) a)
  simpa only [ha, map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    HopfAlgebra.antipode_mul_antidistrib, Finset.sum_smul, mul_smul, algebraMap_smul] using h

end Antipode

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k]

local notation "𝒰" => IntegralFormBaseChange D k

/-! ### The trivial module -/

omit [DecidableEq X] in
/-- The `k`-structure on the trivial module is the restriction of the `U_k`-structure. This is the
general instance for `BialgebraModule.Trivial`, stated for `U_k` because instance search does not
find it, as for `instIsScalarTowerTensorBaseChange`. -/
instance instIsScalarTowerTrivialBaseChange : IsScalarTower k 𝒰 (Trivial k 𝒰) :=
  instIsScalarTowerTrivial k 𝒰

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
        have h : signedLaurentQuantumBinomial 0 n = 0 :=
          (signedLaurentQuantumBinomial_natCast 0 n).trans
            (laurentQuantumBinomial_eq_zero_of_lt (Nat.pos_of_ne_zero hn))
        simp [counit_specializedSimpleToralBinomial D k i hn, h]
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
/-- The `k`-structure on the dual is the restriction of the `U_k`-structure. This is the general
instance for `BialgebraModule.Dual`, stated for `U_k` for the same reason. -/
instance instIsScalarTowerDualBaseChange : IsScalarTower k 𝒰 (Dual k 𝒰 M) :=
  instIsScalarTowerDual k 𝒰 M

omit [DecidableEq ι] [DecidableEq X] [IsIntegralFormTensorSeparated D k] in
/-- The scalar by which `K_(-(r - a) hᵢ) K_(-a hᵢ)` acts on a vector of weight `μ`. -/
private theorem laurentEval_T_pairing (μ : X) (i : ι) (r a : ℕ) :
    laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (T (-D.pairing μ (D.coroot i) * (r - a : ℕ) - D.pairing μ (D.coroot i) * a)) =
      laurentParameter k ^ D.pairing μ (-((r - a) • D.simpleTorus i)) *
        laurentParameter k ^ D.pairing μ (-(a • D.simpleTorus i)) := by
  rw [laurentEval_T, ← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val,
    val_laurentParameterUnit, ← zpow_add₀ (laurentParameter_ne_zero k)]
  congr 1
  simp only [map_neg, map_nsmul, nsmul_eq_mul, D.simpleTorus_def]
  ring

omit [DecidableEq X] in
/-- A summand of the antipode axiom for `[Kᵢ; 0 choose r]` on a vector of weight `μ`. -/
private theorem antipode_summand_smul {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) {μ : X} {m : M} (hm : m ∈ w μ) (i : ι) (r a : ℕ) :
    HopfAlgebra.antipode k (specializedK D k ((r - a) • D.simpleTorus i)) •
        HopfAlgebra.antipode k (specializedSimpleToralBinomial D k i a) •
          (specializedK D k (-(a • D.simpleTorus i)) *
            specializedSimpleToralBinomial D k i (r - a)) • m =
      (laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
          (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i)) (r - a)) *
        laurentParameter k ^ D.pairing μ (-(a • D.simpleTorus i))) •
          specializedK D k (-((r - a) • D.simpleTorus i)) •
            HopfAlgebra.antipode k (specializedSimpleToralBinomial D k i a) • m := by
  rw [antipode_specializedK, mul_smul (specializedK D k _), h.simpleToralBinomial_smul hm,
    smul_comm (specializedK D k (-(a • D.simpleTorus i))), h.k_smul hm, smul_smul (M := k),
    smul_comm (HopfAlgebra.antipode k _), smul_comm (specializedK D k _)]

omit [DecidableEq X] in
/-- The antipode of `[Kᵢ; 0 choose r]` acts on a vector of weight `μ` by `[-⟨μ, hᵢ⟩ choose r]`.
The antipode axiom determines these scalars recursively, and the signed quantum Vandermonde identity
shows that the Gaussian binomials satisfy the same recursion. -/
private theorem antipode_simpleToralBinomial_smul {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) {μ : X} {m : M} (hm : m ∈ w μ) (i : ι) (r : ℕ) :
    HopfAlgebra.antipode k (specializedSimpleToralBinomial D k i r) • m =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (-D.pairing μ (D.coroot i)) r) • m := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  set l := D.pairing μ (D.coroot i)
  set ev := laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
  have hzero : signedLaurentQuantumBinomial 0 r = 0 :=
    (signedLaurentQuantumBinomial_natCast 0 r).trans
      (laurentQuantumBinomial_eq_zero_of_lt (Nat.pos_of_ne_zero hr))
  -- The antipode axiom, applied to `m`.
  have hS := sum_antipode_mul_smul (comul_specializedSimpleToralBinomial D k i r) m
  rw [counit_specializedSimpleToralBinomial D k i hr, zero_smul] at hS
  have hV := signedLaurentQuantumBinomial_add_eq_sum_range (-l) l r
  rw [neg_add_cancel, hzero] at hV
  replace hV := congrArg (fun p => ev p • m) hV
  simp only [map_zero, zero_smul, map_sum, Finset.sum_smul] at hV
  rw [Finset.sum_range_succ] at hS hV
  have hlt : ∀ a ∈ range r,
      HopfAlgebra.antipode k (specializedK D k ((r - a) • D.simpleTorus i)) •
        HopfAlgebra.antipode k (specializedSimpleToralBinomial D k i a) •
          (specializedK D k (-(a • D.simpleTorus i)) *
            specializedSimpleToralBinomial D k i (r - a)) • m =
      ev (T (-l * (r - a : ℕ) - l * a) * signedLaurentQuantumBinomial (-l) a *
        signedLaurentQuantumBinomial l (r - a)) • m := fun a ha => by
    rw [antipode_summand_smul h hm, ih a (Finset.mem_range.mp ha), smul_comm (specializedK D k _),
      h.k_smul hm, smul_smul, smul_smul, map_mul, map_mul, laurentEval_T_pairing]
    congr 1
    ring
  rw [Finset.sum_congr rfl hlt] at hS
  have hlast := add_left_cancel (hS.trans hV)
  rw [antipode_summand_smul h hm, map_mul, map_mul, laurentEval_T_pairing] at hlast
  simp only [Nat.sub_self, zero_smul, neg_zero, specializedK_zero, one_smul, map_zero, zpow_zero,
    signedLaurentQuantumBinomial_zero_right, map_one, mul_one, one_mul, mul_smul] at hlast
  exact smul_right_injective M (zpow_ne_zero _ (laurentParameter_ne_zero k)) hlast

/-- If the antipode of `a` acts on every weight space `M_μ` by a scalar, then `a` acts on the dual
weight space of weight `ν` by the scalar for `μ = -ν`. -/
private theorem dual_smul_eq {G : InternalGrading k M X} {hG : {μ | G.dualPiece μ ≠ ⊥}.Finite}
    {ν : X} {a : 𝒰} {c : k} (c' : X → k) (hc : c' (-ν) = c)
    (hac : ∀ μ, ∀ m ∈ G.piece μ, HopfAlgebra.antipode k a • m = c' μ • m)
    {φ : Dual k 𝒰 M} (hφ : φ ∈ ((G.dual hG).map (dualEquiv k 𝒰 M).symm).piece ν) :
    a • φ = c • φ := by
  rw [InternalGrading.map_piece] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  rw [SetLike.mem_coe, InternalGrading.dual_piece, InternalGrading.mem_dualPiece_iff] at hψ
  refine (dualEquiv k 𝒰 M).injective (G.linearMap_ext fun μ m hm => ?_)
  rw [dualEquiv_smul_apply, hac μ m hm, map_smul, map_smul, LinearMap.smul_apply]
  by_cases hμ : μ = -ν
  · rw [hμ, hc]
  · have : dualEquiv k 𝒰 M ((dualEquiv k 𝒰 M).symm.toLinearMap ψ) m = 0 := by
      simpa using hψ μ m hm hμ
    rw [this, smul_zero, smul_zero]

/-- If the antipode of `a` shifts the weights of `M` by `δ`, then `a` shifts those of the dual by
`δ`. -/
private theorem dual_smul_mem {G : InternalGrading k M X} {hG : {μ | G.dualPiece μ ≠ ⊥}.Finite}
    {ν δ : X} {a : 𝒰}
    (ha : ∀ μ, ∀ m ∈ G.piece μ, HopfAlgebra.antipode k a • m ∈ G.piece (μ + δ))
    {φ : Dual k 𝒰 M} (hφ : φ ∈ ((G.dual hG).map (dualEquiv k 𝒰 M).symm).piece ν) :
    a • φ ∈ ((G.dual hG).map (dualEquiv k 𝒰 M).symm).piece (ν + δ) := by
  rw [InternalGrading.map_piece] at hφ ⊢
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  rw [SetLike.mem_coe, InternalGrading.dual_piece, InternalGrading.mem_dualPiece_iff] at hψ
  refine ⟨dualEquiv k 𝒰 M (a • (dualEquiv k 𝒰 M).symm ψ), ?_, by simp⟩
  rw [SetLike.mem_coe, InternalGrading.dual_piece, InternalGrading.mem_dualPiece_iff]
  intro μ m hm hμ
  rw [dualEquiv_smul_apply, LinearEquiv.apply_symm_apply]
  exact hψ (μ + δ) _ (ha μ m hm) fun h => hμ (by rw [neg_add, ← h]; abel)

/-- **Duals of type-1 modules with finitely many weights are type-1**: the dual weight space of
weight `μ` consists of the functionals vanishing on `M_λ` for every `λ ≠ -μ`. The hypothesis holds
if `M` has finitely many weights (`InternalGrading.finite_dualPiece_ne_bot`). -/
theorem SatisfiesWeightLaws.dual {G : InternalGrading k M X} (h : SatisfiesWeightLaws D M G.piece)
    (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite) :
    SatisfiesWeightLaws D (Dual k 𝒰 M)
      ((G.dual hG).map (dualEquiv k 𝒰 M).symm).piece where
  k_smul hφ y := dual_smul_eq (fun μ => laurentParameter k ^ D.pairing μ (-y)) (by simp)
    (fun μ m hm => by rw [antipode_specializedK, h.k_smul hm]) hφ
  toralBinomial_smul hφ y c n := dual_smul_eq
    (fun μ => algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial (D.pairing μ (-y) + c) n))
    (by simp) (fun μ m hm => by
      rw [antipode_specializedToralBinomial, h.toralBinomial_smul hm]) hφ
  simpleToralBinomial_smul hφ i n := dual_smul_eq
    (fun μ => laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
      (signedLaurentQuantumBinomial (-D.pairing μ (D.coroot i)) n))
    (by simp) (fun μ m hm => antipode_simpleToralBinomial_smul h hm i n) hφ
  dividedE_smul_mem hφ i r := dual_smul_mem (fun μ m hm => by
    rw [antipode_specializedDividedE, ← algebraMap_smul k (_ : ℤ[T;T⁻¹]) (_ : 𝒰),
      smul_assoc, mul_smul, h.k_smul (h.dividedE_smul_mem hm i r)]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h.dividedE_smul_mem hm i r))) hφ
  dividedF_smul_mem hφ i r := by
    rw [sub_eq_add_neg]
    refine dual_smul_mem (fun μ m hm => ?_) hφ
    rw [antipode_specializedDividedF, ← algebraMap_smul k (_ : ℤ[T;T⁻¹]) (_ : 𝒰),
      smul_assoc, mul_smul, h.k_smul hm, ← sub_eq_add_neg]
    exact Submodule.smul_mem _ _ (h.dividedF_smul_mem (Submodule.smul_mem _ _ hm) i r)

/-- **The dual of a finite-dimensional type-1 module is type-1.** -/
theorem IsTypeOne.dual [Module.Finite k M] (hM : IsTypeOne D k M) :
    IsTypeOne D k (Dual k 𝒰 M) := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.1 hM
  exact (hG.dual (G.finite_dualPiece_ne_bot G.finite_piece_ne_bot)).isTypeOne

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
