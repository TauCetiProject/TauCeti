/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Contraction.Dilation
public import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
public import TauCeti.Analysis.Normed.Operator.Compact.EssentialCommutant
public import TauCeti.NoncommutativeGeometry.FredholmModule.IndexPairing
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.NoncommutativeGeometry.FredholmModule.Degenerate
import TauCeti.NoncommutativeGeometry.FredholmModule.DirectSum
import Mathlib.Tactic.NoncommRing

/-!
# Normalization of Fredholm modules

The operator `F` of a Fredholm module `(H, π, F)` only satisfies `F² = 1` modulo operators that
become compact after multiplication by `π(a)`. The odd index pairing, through the projection
`(1 + F) / 2`, and the Chern character are built from modules with `F² = 1` exactly, and every
Fredholm module can be brought to that form in two steps.

1. **The sine replacement.** For a self-adjoint `F` the operator `sin (π F / 2)`, defined by the
   continuous functional calculus, is a self-adjoint contraction. It still has compact commutators
   with the representation, because the essential commutant of `π(A)` is closed under the
   functional calculus, and its defect `sin (π F / 2)² - 1 = -cos (π F / 2)²` is a continuous
   function of `F` times `F² - 1`, since `cos (π x / 2)` vanishes at `x = ±1`. The function
   `sin (π x / 2)` fixes the essential values `±1`: a merely rescaled contraction such as `F / ‖F‖`
   would in general not have a compact defect.
2. **The doubling.** For a self-adjoint contraction `F`, put `S = √(1 - F²)`. On `H ⊕ H` the
   operator
   `F' = [[F, S], [S, -F]]`
   is a self-adjoint involution, `F'² = 1`, because `S` commutes with `F` and `F² + S² = 1`. With
   the representation `π ⊕ 0` the pair is again a Fredholm module: the commutator of `F'` with
   `π(a) ⊕ 0` has the blocks `[F, π(a)]`, `-π(a) S` and `S π(a)`, and `S π(a)` is compact because
   `(S π(a))* (S π(a)) = π(a*) (1 - F²) π(a)` is. In the even case the grading is `γ ⊕ -γ`.

Composing the two gives `FredholmModule.normalize` and `EvenFredholmModule.normalize`, Fredholm
modules over the same algebra on `H ⊕ H` whose operator squares to `1`.

**The index pairings survive normalization.** The sine replacement is the relatively compact
perturbation of `M` by `sin (π F / 2) - F`, because `sin (π x / 2) - x` vanishes at `x = ±1` and
is therefore a continuous function of `x` times `x² - 1`. The doubling is the relatively compact
perturbation of the direct sum of `M` with the degenerate module `(H, 0, -F)` by its off-diagonal
blocks. Index pairings are invariant under relatively compact perturbations, additive on direct
sums and zero on degenerate modules, so the even index pairing of `M.normalize` with an idempotent
`e` is the index of the original compression `π(e) F π(e) : π(e) H⁺ → π(e) H⁻`, which is Fredholm
without any normalization. The odd index pairing is the index of a compression by `(1 + F) / 2`,
which is Fredholm when `F² = 1`; then the sine replacement does nothing, the doubling is the direct
sum above, and normalization again preserves the pairing.

The operator `F'` is `ContinuousLinearMap.doublingOperator F`, a self-adjoint involution when `F`
is a self-adjoint contraction (`ContinuousLinearMap.doublingOperator_mul_self`).

## Main definitions

* `TauCeti.FredholmModule.sineReplacement`: the module with operator `sin (π F / 2)`.
* `TauCeti.FredholmModule.doubleRep`: the representation `π ⊕ 0` on `H ⊕ H`.
* `TauCeti.FredholmModule.double`: the doubled module on `H ⊕ H` of a module whose operator is a
  contraction.
* `TauCeti.FredholmModule.normalize`: the doubled sine replacement, with `F² = 1`.
* `TauCeti.EvenFredholmModule.sineReplacement`, `TauCeti.EvenFredholmModule.double`,
  `TauCeti.EvenFredholmModule.normalize`: the even versions, with grading `γ ⊕ -γ` on `H ⊕ H`.

## Main results

* `TauCeti.FredholmModule.isCompactOperator_cfc_commutator`: `[f(F), π(a)]` is compact for every
  real function `f`.
* `TauCeti.FredholmModule.isCompactOperator_sqrt_mul_rep`: `√(1 - F²) π(a)` is compact.
* `TauCeti.FredholmModule.normalize_operator_mul_self`: the normalized module has `F² = 1`.
* `TauCeti.FredholmModule.sineReplacement_eq_perturb`,
  `TauCeti.EvenFredholmModule.sineReplacement_eq_perturb`: the sine replacement is the relatively
  compact perturbation of the module by `sin (π F / 2) - F`.
* `TauCeti.FredholmModule.sineReplacement_eq_self`: if `F² = 1`, the sine replacement does nothing.
* `TauCeti.EvenFredholmModule.indexPairing_normalize`: normalization preserves the even index
  pairing with every idempotent.
* `TauCeti.FredholmModule.oddIndexPairing_normalize`: normalization preserves the odd index pairing
  of a module with `F² = 1`.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter IV, §1.
* N. Higson, J. Roe, *Analytic K-Homology*, Oxford Mathematical Monographs (2000), §8.3
  (Lemma 8.3.8 for the doubling).
-/

public section

noncomputable section

open ContinuousLinearMap Real

namespace TauCeti

variable {A : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section NonUnital

variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]

/-! ### Odd Fredholm modules -/

namespace FredholmModule

variable (M : FredholmModule A H)

/-- The operator of a Fredholm module lies in the essential commutant of its representation. -/
theorem operator_mem_essentialCommutant :
    M.operator ∈ essentialCommutant (Set.range M.rep) :=
  mem_essentialCommutant.2 <| by
    rintro _ ⟨a, rfl⟩
    exact M.isCompactOperator_commutator a

/-- **Functions of `F` have compact commutators.** For every real function `f`, the commutator
`[f(F), π(a)]` of the continuous functional calculus of `F` with the representation is
compact. -/
theorem isCompactOperator_cfc_commutator (f : ℝ → ℝ) (a : A) :
    IsCompactOperator ⇑(cfc f M.operator * M.rep a - M.rep a * cfc f M.operator) :=
  mem_essentialCommutant.1 (cfc_mem_essentialCommutant
    (by rintro _ ⟨b, rfl⟩; exact ⟨star b, map_star M.rep b⟩) f M.operator_mem_essentialCommutant)
    _ ⟨a, rfl⟩

/-- For a continuous `g`, the operator `g(F) (F² - 1)` is the functional calculus of
`x ↦ g(x) (x² - 1)`. -/
private theorem cfc_mul_mul_self_sub_one {g : ℝ → ℝ} (hg : Continuous g) :
    cfc (fun x => g x * (x * x - 1)) M.operator =
      cfc g M.operator * (M.operator * M.operator - 1) := by
  have hF := M.isSelfAdjoint_operator
  rw [cfc_mul g (fun x : ℝ => x * x - 1) M.operator hg.continuousOn,
    cfc_sub (fun x : ℝ => x * x) (fun _ => 1) M.operator,
    cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) M.operator, cfc_id' ℝ M.operator,
    cfc_const_one ℝ M.operator]

/-- The defect of the sine replacement: `sin (π F / 2)² - 1 = g(F) (F² - 1)` for a continuous
function `g`. -/
private theorem cfc_sin_mul_cfc_sin_sub_one :
    ∃ G : H →L[ℂ] H, cfc (fun x : ℝ => sin (π * x / 2)) M.operator *
      cfc (fun x : ℝ => sin (π * x / 2)) M.operator - 1 = G * (M.operator * M.operator - 1) := by
  have hF := M.isSelfAdjoint_operator
  set g : ℝ → ℝ := fun x => (π / 2) ^ 2 * sinc (π * (1 - x) / 2) * sinc (π * (1 + x) / 2)
  have hg : Continuous g := by
    have := continuous_sinc
    fun_prop
  have hs : Continuous fun x : ℝ => sin (π * x / 2) := by fun_prop
  refine ⟨cfc g M.operator, ?_⟩
  have e₁ : cfc (fun x : ℝ => sin (π * x / 2) * sin (π * x / 2) - 1) M.operator =
      cfc (fun x : ℝ => sin (π * x / 2)) M.operator *
        cfc (fun x : ℝ => sin (π * x / 2)) M.operator - 1 := by
    rw [cfc_sub (fun x : ℝ => sin (π * x / 2) * sin (π * x / 2)) (fun _ => 1) M.operator,
      cfc_mul _ _ M.operator hs.continuousOn hs.continuousOn, cfc_const_one ℝ M.operator]
  rw [← e₁, ← M.cfc_mul_mul_self_sub_one hg]
  exact cfc_congr fun x _ => mul_self_sin_pi_mul_div_two_sub_one x

/-- **The sine replacement** of a Fredholm module: the operator `F` is replaced by the
self-adjoint contraction `sin (π F / 2)` (`norm_sineReplacement_operator_le_one`), with the same
representation. -/
def sineReplacement : FredholmModule A H where
  rep := M.rep
  operator := cfc (fun x : ℝ => sin (π * x / 2)) M.operator
  isSelfAdjoint_operator := cfc_predicate _ _
  isCompactOperator_commutator := M.isCompactOperator_cfc_commutator _
  isCompactOperator_mul_self_sub_one_mul a := by
    obtain ⟨G, hG⟩ := M.cfc_sin_mul_cfc_sin_sub_one
    rw [hG, mul_assoc]
    exact (M.isCompactOperator_mul_self_sub_one_mul a).mul_left G

@[simp]
theorem sineReplacement_rep : M.sineReplacement.rep = M.rep :=
  (rfl)

@[simp]
theorem sineReplacement_operator :
    M.sineReplacement.operator = cfc (fun x : ℝ => sin (π * x / 2)) M.operator :=
  (rfl)

/-- The operator of the sine replacement is a contraction. -/
theorem norm_sineReplacement_operator_le_one : ‖M.sineReplacement.operator‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun x _ => by simpa using abs_sin_le_one (π * x / 2)

/-- **The sine replacement is a relatively compact perturbation.** `(sin (π F / 2) - F) π(a)` is
compact for every `a`, because `sin (π x / 2) - x` is a continuous function of `x` times
`x² - 1`. -/
theorem isCompactOperator_sineReplacement_operator_sub_operator_mul (a : A) :
    IsCompactOperator ⇑((M.sineReplacement.operator - M.operator) * M.rep a) := by
  have hF := M.isSelfAdjoint_operator
  -- `sin (π x / 2) - x` vanishes at `x = ±1`, so it is `g x (x² - 1)` for its continuous double
  -- divided difference `g` at `1` and `-1`.
  have hd : Differentiable ℝ fun x : ℝ => sin (π * x / 2) - x := by fun_prop
  have hg := continuous_dslope_dslope hd.continuous (hd 1) (hd (-1)) (by norm_num : (1 : ℝ) ≠ -1)
  have e : (fun x => dslope (dslope (fun x : ℝ => sin (π * x / 2) - x) 1) (-1) x * (x * x - 1)) =
      fun x : ℝ => sin (π * x / 2) - x := by
    funext x
    have h := sub_mul_sub_smul_dslope_dslope_of_zero (f := fun x : ℝ => sin (π * x / 2) - x)
      (by simp) (by simp [neg_div]) (by norm_num : (1 : ℝ) ≠ -1) x
    simp only [smul_eq_mul] at h
    linear_combination h
  have h : M.sineReplacement.operator - M.operator =
      cfc (dslope (dslope (fun x : ℝ => sin (π * x / 2) - x) 1) (-1)) M.operator *
        (M.operator * M.operator - 1) := by
    rw [← M.cfc_mul_mul_self_sub_one hg, e, cfc_sub (fun x : ℝ => sin (π * x / 2)) (fun x => x),
      cfc_id' ℝ M.operator, sineReplacement_operator]
  rw [h, mul_assoc]
  exact (M.isCompactOperator_mul_self_sub_one_mul a).mul_left _

/-- **The sine replacement as a perturbation.** The sine replacement of `M` is its relatively
compact perturbation (`FredholmModule.perturb`) by the self-adjoint operator `sin (π F / 2) - F`. -/
theorem sineReplacement_eq_perturb :
    M.sineReplacement = M.perturb (M.sineReplacement.operator - M.operator)
      (M.sineReplacement.isSelfAdjoint_operator.sub M.isSelfAdjoint_operator)
      M.isCompactOperator_sineReplacement_operator_sub_operator_mul := by
  ext1 <;> simp

/-- If `F² = 1`, the sine replacement does nothing: the spectrum of `F` lies in `{-1, 1}`, where
`sin (π x / 2) = x`. -/
theorem sineReplacement_eq_self (hF : M.operator * M.operator = 1) : M.sineReplacement = M := by
  have hsa := M.isSelfAdjoint_operator
  have hσ : (spectrum ℝ M.operator).EqOn (fun x : ℝ => x * x) fun _ => 1 :=
    eqOn_of_cfc_eq_cfc (by
      rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) M.operator, cfc_id' ℝ M.operator, hF,
        cfc_const_one ℝ M.operator])
  ext1
  · rw [sineReplacement_rep]
  · rw [sineReplacement_operator]
    refine (cfc_congr fun x hx => ?_).trans (cfc_id' ℝ M.operator)
    rcases mul_self_eq_one_iff.1 (hσ hx) with rfl | rfl
    · simp
    · simp [neg_div]

/-- **The off-diagonal blocks of the doubling are compact after multiplication by `π(a)`.**
`√(1 - F²) π(a)` is compact (with
`CFC.sqrt` returning `0` when `1 - F²` is not positive). -/
theorem isCompactOperator_sqrt_mul_rep (a : A) :
    IsCompactOperator ⇑(CFC.sqrt (1 - M.operator * M.operator) * M.rep a) := by
  -- When `1 - F²` is positive, `(√(1 - F²) π(a))* √(1 - F²) π(a) = π(a*) (1 - F²) π(a)` is compact.
  by_cases hnn : 0 ≤ 1 - M.operator * M.operator
  swap
  · rw [CFC.sqrt_of_not_nonneg hnn, zero_mul]
    exact isCompactOperator_zero
  set S := CFC.sqrt (1 - M.operator * M.operator)
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hSS : S * S = 1 - M.operator * M.operator := CFC.sqrt_mul_sqrt_self _ hnn
  refine IsCompactOperator.of_adjoint_comp_self ?_
  rw [← star_eq_adjoint, ← mul_def]
  have h : star (S * M.rep a) * (S * M.rep a) =
      -(M.rep (star a) * ((M.operator * M.operator - 1) * M.rep a)) := by
    rw [star_mul, hS.star_eq, ← map_star, ← sub_sub_cancel 1 (M.operator * M.operator), ← hSS]
    noncomm_ring
  rw [h, FunLike.coe_neg]
  exact ((M.isCompactOperator_mul_self_sub_one_mul a).mul_left _).neg

/-- Mirror image of `isCompactOperator_sqrt_mul_rep`: `π(a) √(1 - F²)` is compact. -/
theorem isCompactOperator_rep_mul_sqrt (a : A) :
    IsCompactOperator ⇑(M.rep a * CFC.sqrt (1 - M.operator * M.operator)) := by
  have hS : IsSelfAdjoint (CFC.sqrt (1 - M.operator * M.operator)) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  simpa only [star_mul, hS.star_eq, map_star, star_star] using
    (M.isCompactOperator_sqrt_mul_rep (star a)).star

/-- The commutator of the doubling operator with `π(a) ⊕ 0` is compact: it is the block operator
`[[[F, π(a)], -π(a) S], [S π(a), 0]]` with `S = √(1 - F²)`. -/
private theorem isCompactOperator_doublingOperator_commutator (a : A) :
    IsCompactOperator ⇑(doublingOperator M.operator * (M.rep a).withLpProdMap 2 (0 : H →L[ℂ] H) -
      (M.rep a).withLpProdMap 2 (0 : H →L[ℂ] H) * doublingOperator M.operator) := by
  have h : doublingOperator M.operator * (M.rep a).withLpProdMap 2 0 -
      (M.rep a).withLpProdMap 2 0 * doublingOperator M.operator =
        WithLp.blockL2 (M.operator * M.rep a - M.rep a * M.operator)
          (-(M.rep a * CFC.sqrt (1 - M.operator * M.operator)))
          (CFC.sqrt (1 - M.operator * M.operator) * M.rep a) 0 := by
    rw [doublingOperator_def, ← WithLp.blockL2_zero_zero, WithLp.blockL2_mul_blockL2,
      WithLp.blockL2_mul_blockL2, WithLp.blockL2_sub_blockL2]
    simp [← mul_def]
  rw [h]
  exact WithLp.isCompactOperator_blockL2 (M.isCompactOperator_commutator a)
    (M.isCompactOperator_rep_mul_sqrt a).neg (M.isCompactOperator_sqrt_mul_rep a)
    isCompactOperator_zero

/-- The representation `π ⊕ 0` of `A` on `H ⊕ H`, the representation of the doubled module
`FredholmModule.double`. -/
def doubleRep : A →⋆ₙₐ[ℂ] WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (withLpProdMapStarAlgHom.toNonUnitalStarAlgHom.comp
    ((NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)).prod 0)).comp M.rep

@[simp]
theorem doubleRep_apply (a : A) : M.doubleRep a = (M.rep a).withLpProdMap 2 0 := by
  simp [doubleRep]

section Double

variable {M}

/-- **The doubling** of a Fredholm module whose operator `F` is a contraction: the Fredholm module
on `H ⊕ H` with representation `π ⊕ 0` and operator
`[[F, √(1 - F²)], [√(1 - F²), -F]]`, which squares to `1`
(`ContinuousLinearMap.doublingOperator_mul_self`). -/
def double (M : FredholmModule A H) (hF₁ : ‖M.operator‖ ≤ 1) :
    FredholmModule A (WithLp 2 (H × H)) where
  rep := M.doubleRep
  operator := doublingOperator M.operator
  isSelfAdjoint_operator := isSelfAdjoint_doublingOperator M.isSelfAdjoint_operator
  isCompactOperator_commutator a := by
    rw [doubleRep_apply]
    exact M.isCompactOperator_doublingOperator_commutator a
  isCompactOperator_mul_self_sub_one_mul a := by
    rw [doublingOperator_mul_self M.isSelfAdjoint_operator hF₁, sub_self, zero_mul]
    exact isCompactOperator_zero

@[simp]
theorem double_rep_apply (hF₁ : ‖M.operator‖ ≤ 1) (a : A) :
    (M.double hF₁).rep a = (M.rep a).withLpProdMap 2 0 :=
  M.doubleRep_apply a

@[simp]
theorem double_operator (hF₁ : ‖M.operator‖ ≤ 1) :
    (M.double hF₁).operator = doublingOperator M.operator :=
  (rfl)

end Double

/-- The degenerate module `(H, 0, -F)` with zero representation. The doubling of `M` is a
relatively compact perturbation of `M ⊕ (H, 0, -F)`, which drops its off-diagonal blocks. -/
private def negZero : FredholmModule A H where
  rep := (0 : (H →L[ℂ] H) →⋆ₙₐ[ℂ] H →L[ℂ] H).comp M.rep
  operator := -M.operator
  isSelfAdjoint_operator := M.isSelfAdjoint_operator.neg
  isCompactOperator_commutator _ := by
    rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.zero_apply, mul_zero, zero_mul,
      sub_zero]
    exact isCompactOperator_zero
  isCompactOperator_mul_self_sub_one_mul _ := by
    rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.zero_apply, mul_zero]
    exact isCompactOperator_zero

private theorem negZero_rep_apply (a : A) : M.negZero.rep a = 0 :=
  (rfl)

private theorem negZero_operator : M.negZero.operator = -M.operator :=
  (rfl)

/-- The doubling of `M` minus the direct sum `M ⊕ (H, 0, -F)` is the off-diagonal block operator
`[[0, √(1 - F²)], [√(1 - F²), 0]]`, which is compact after multiplication by `π(a) ⊕ 0`. -/
private theorem isCompactOperator_doublingOperator_sub_prod_negZero_operator_mul (a : A) :
    IsCompactOperator ⇑((doublingOperator M.operator - (M.prod M.negZero).operator) *
      (M.prod M.negZero).rep a) := by
  have h : (doublingOperator M.operator - (M.prod M.negZero).operator) * (M.prod M.negZero).rep a =
      WithLp.blockL2 0 0 (CFC.sqrt (1 - M.operator * M.operator) * M.rep a) 0 := by
    simp only [prod_operator, prod_rep_apply, negZero_operator, negZero_rep_apply,
      doublingOperator_def, ← WithLp.blockL2_zero_zero, WithLp.blockL2_sub_blockL2,
      WithLp.blockL2_mul_blockL2]
    simp [← mul_def]
  rw [h]
  exact WithLp.isCompactOperator_blockL2 isCompactOperator_zero isCompactOperator_zero
    (M.isCompactOperator_sqrt_mul_rep a) isCompactOperator_zero

/-- **The doubling as a perturbation.** The doubling of `M` is the relatively compact perturbation
(`FredholmModule.perturb`) of the direct sum `M ⊕ (H, 0, -F)` by the off-diagonal blocks
`[[0, √(1 - F²)], [√(1 - F²), 0]]` of its operator. -/
private theorem double_eq_perturb (hF₁ : ‖M.operator‖ ≤ 1) :
    M.double hF₁ = (M.prod M.negZero).perturb
      (doublingOperator M.operator - (M.prod M.negZero).operator)
      ((isSelfAdjoint_doublingOperator M.isSelfAdjoint_operator).sub
        (M.prod M.negZero).isSelfAdjoint_operator)
      M.isCompactOperator_doublingOperator_sub_prod_negZero_operator_mul := by
  ext1
  · ext1 a
    simp [negZero_rep_apply]
  · simp

/-- If `F² = 1`, the off-diagonal blocks `√(1 - F²)` of the doubling vanish, and the doubling of
`M` is the direct sum `M ⊕ (H, 0, -F)`. -/
private theorem double_eq_prod_negZero (hF : M.operator * M.operator = 1)
    (hF₁ : ‖M.operator‖ ≤ 1) : M.double hF₁ = M.prod M.negZero := by
  have hK : doublingOperator M.operator - (M.prod M.negZero).operator = 0 := by
    simp [negZero_operator, doublingOperator_def, hF, ← WithLp.blockL2_zero_zero]
  rw [M.double_eq_perturb hF₁]
  ext1 <;> simp only [perturb_rep, perturb_operator, hK, add_zero]

/-- **The normalization** of a Fredholm module: the doubling of its sine replacement, a Fredholm
module on `H ⊕ H` with representation `π ⊕ 0` whose operator squares to `1`
(`normalize_operator_mul_self`). -/
def normalize : FredholmModule A (WithLp 2 (H × H)) :=
  M.sineReplacement.double M.norm_sineReplacement_operator_le_one

theorem normalize_def :
    M.normalize = M.sineReplacement.double M.norm_sineReplacement_operator_le_one :=
  (rfl)

@[simp]
theorem normalize_rep_apply (a : A) : M.normalize.rep a = (M.rep a).withLpProdMap 2 0 :=
  M.sineReplacement.double_rep_apply _ a

@[simp]
theorem normalize_operator :
    M.normalize.operator = doublingOperator (cfc (fun x : ℝ => sin (π * x / 2)) M.operator) :=
  (rfl)

/-- The operator of the normalized module is an involution: `F² = 1`. -/
theorem normalize_operator_mul_self : M.normalize.operator * M.normalize.operator = 1 :=
  doublingOperator_mul_self M.sineReplacement.isSelfAdjoint_operator
    M.norm_sineReplacement_operator_le_one

end FredholmModule

/-! ### Even Fredholm modules -/

namespace EvenFredholmModule

variable (M : EvenFredholmModule A H)

/-- **The sine replacement**, even version: the grading anticommutes with `sin (π F / 2)`, since
the sine is odd. -/
def sineReplacement : EvenFredholmModule A H where
  toFredholmModule := M.toFredholmModule.sineReplacement
  grading := M.grading
  isSelfAdjoint_grading := M.isSelfAdjoint_grading
  grading_mul_grading := M.grading_mul_grading
  commute_grading_rep := M.commute_grading_rep
  grading_mul_operator := Unitary.mul_cfc_eq_neg_cfc_mul
    (by rw [Unitary.mem_iff, M.star_grading, M.grading_mul_grading, and_self])
    M.isSelfAdjoint_operator M.grading_mul_operator fun x => by rw [mul_neg, neg_div, sin_neg]

@[simp]
theorem sineReplacement_toFredholmModule :
    M.sineReplacement.toFredholmModule = M.toFredholmModule.sineReplacement :=
  (rfl)

@[simp]
theorem sineReplacement_grading : M.sineReplacement.grading = M.grading :=
  (rfl)

/-- **The doubling**, even version: the grading of the doubled module is `γ ⊕ -γ`, which
anticommutes with `[[F, √(1 - F²)], [√(1 - F²), -F]]` because `γ` anticommutes with `F` and
commutes with `F²`. -/
def double (hF₁ : ‖M.operator‖ ≤ 1) : EvenFredholmModule A (WithLp 2 (H × H)) where
  toFredholmModule := M.toFredholmModule.double hF₁
  grading := M.grading.withLpProdMap 2 (-M.grading)
  isSelfAdjoint_grading := (isSelfAdjoint_withLpProdMap_iff _ _).2
    ⟨M.isSelfAdjoint_grading, M.isSelfAdjoint_grading.neg⟩
  grading_mul_grading := by
    rw [← withLpProdMap_mul, neg_mul_neg, M.grading_mul_grading, withLpProdMap_one]
  commute_grading_rep a := by
    rw [Commute, SemiconjBy, FredholmModule.double_rep_apply, ← withLpProdMap_mul,
      ← withLpProdMap_mul, (M.commute_grading_rep a).eq, mul_zero, zero_mul]
  grading_mul_operator := by
    -- `γ` anticommutes with `F`, so it commutes with `F²` and hence with `√(1 - F²)`.
    have hγF : SemiconjBy M.grading M.operator (-M.operator) := by
      rw [SemiconjBy, neg_mul]
      exact M.grading_mul_operator
    have hγF₂ : Commute M.grading (M.operator * M.operator) := by
      have h := hγF.mul_right hγF
      rwa [neg_mul_neg] at h
    have hγS : M.grading * CFC.sqrt (1 - M.operator * M.operator) =
        CFC.sqrt (1 - M.operator * M.operator) * M.grading :=
      hγF₂.symm.cfcSqrt_one_sub.eq.symm
    rw [FredholmModule.double_operator, doublingOperator_def, ← WithLp.blockL2_zero_zero,
      WithLp.blockL2_mul_blockL2, WithLp.blockL2_mul_blockL2, WithLp.neg_blockL2]
    simp [← mul_def, M.grading_mul_operator, hγS]

@[simp]
theorem double_toFredholmModule (hF₁ : ‖M.operator‖ ≤ 1) :
    (M.double hF₁).toFredholmModule = M.toFredholmModule.double hF₁ :=
  (rfl)

@[simp]
theorem double_grading (hF₁ : ‖M.operator‖ ≤ 1) :
    (M.double hF₁).grading = M.grading.withLpProdMap 2 (-M.grading) :=
  (rfl)

/-- **The normalization**, even version: the doubling of the sine replacement, with grading
`γ ⊕ -γ` and an operator that squares to `1`. -/
def normalize : EvenFredholmModule A (WithLp 2 (H × H)) :=
  M.sineReplacement.double M.toFredholmModule.norm_sineReplacement_operator_le_one

@[simp]
theorem normalize_toFredholmModule :
    M.normalize.toFredholmModule = M.toFredholmModule.normalize :=
  (rfl)

@[simp]
theorem normalize_grading :
    M.normalize.grading = M.grading.withLpProdMap 2 (-M.grading) :=
  (rfl)

theorem normalize_def :
    M.normalize = M.sineReplacement.double
      (by simpa using M.toFredholmModule.norm_sineReplacement_operator_le_one) :=
  (rfl)

/-! ### The even index pairing of the normalized module -/

/-- The grading anticommutes with `sin (π F / 2) - F`, since it anticommutes with both terms. -/
theorem grading_mul_sineReplacement_operator_sub_operator :
    M.grading * (M.toFredholmModule.sineReplacement.operator - M.operator) =
      -((M.toFredholmModule.sineReplacement.operator - M.operator) * M.grading) := by
  have h := M.sineReplacement.grading_mul_operator
  rw [sineReplacement_grading, sineReplacement_toFredholmModule] at h
  rw [mul_sub, sub_mul, h, M.grading_mul_operator]
  abel

/-- **The sine replacement as a perturbation**, even version: the sine replacement of `M` is its
relatively compact perturbation (`EvenFredholmModule.perturb`) by `sin (π F / 2) - F`. -/
theorem sineReplacement_eq_perturb :
    M.sineReplacement = M.perturb (M.toFredholmModule.sineReplacement.operator - M.operator)
      (M.toFredholmModule.sineReplacement.isSelfAdjoint_operator.sub M.isSelfAdjoint_operator)
      M.isCompactOperator_sineReplacement_operator_sub_operator_mul
      M.grading_mul_sineReplacement_operator_sub_operator := by
  ext1 <;> simp

/-- **The sine replacement preserves the even index pairing** with every idempotent. -/
theorem indexPairing_sineReplacement {e : A} (he : IsIdempotentElem e) :
    M.sineReplacement.indexPairing e = M.indexPairing e := by
  rw [sineReplacement_eq_perturb, indexPairing_perturb _ _ _ _ _ he]

/-- The degenerate even module `(H, 0, -F, -γ)` with zero representation. -/
private def negZero : EvenFredholmModule A H where
  toFredholmModule := M.toFredholmModule.negZero
  grading := -M.grading
  isSelfAdjoint_grading := M.isSelfAdjoint_grading.neg
  grading_mul_grading := by rw [neg_mul_neg, M.grading_mul_grading]
  commute_grading_rep _ := by
    rw [FredholmModule.negZero_rep_apply]
    exact Commute.zero_right _
  grading_mul_operator := by
    rw [FredholmModule.negZero_operator, neg_mul_neg, neg_mul_neg, M.grading_mul_operator]

private theorem negZero_toFredholmModule :
    M.negZero.toFredholmModule = M.toFredholmModule.negZero :=
  (rfl)

private theorem negZero_grading : M.negZero.grading = -M.grading :=
  (rfl)

/-- The grading `γ ⊕ -γ` of the doubling anticommutes with its off-diagonal blocks, since it
anticommutes with the operators of both the doubling and `M ⊕ (H, 0, -F, -γ)`. -/
private theorem grading_mul_doublingOperator_sub_prod_negZero_operator (hF₁ : ‖M.operator‖ ≤ 1) :
    (M.prod M.negZero).grading * (doublingOperator M.operator - (M.prod M.negZero).operator) =
      -((doublingOperator M.operator - (M.prod M.negZero).operator) *
        (M.prod M.negZero).grading) := by
  have h := (M.double hF₁).grading_mul_operator
  have hγ : (M.double hF₁).grading = (M.prod M.negZero).grading := by simp [negZero_grading]
  rw [hγ, double_toFredholmModule, FredholmModule.double_operator] at h
  rw [mul_sub, sub_mul, h, (M.prod M.negZero).grading_mul_operator]
  abel

/-- The off-diagonal blocks of the doubling are compact after multiplication by `π(a) ⊕ 0`, even
version. -/
private theorem isCompactOperator_doublingOperator_sub_prod_negZero_operator_mul (a : A) :
    IsCompactOperator ⇑((doublingOperator M.operator - (M.prod M.negZero).operator) *
      (M.prod M.negZero).rep a) := by
  rw [prod_toFredholmModule, negZero_toFredholmModule]
  exact M.toFredholmModule.isCompactOperator_doublingOperator_sub_prod_negZero_operator_mul a

/-- **The doubling as a perturbation**, even version: the doubling of `M` is the relatively
compact perturbation (`EvenFredholmModule.perturb`) of `M ⊕ (H, 0, -F, -γ)` by the off-diagonal
blocks of its operator. -/
private theorem double_eq_perturb (hF₁ : ‖M.operator‖ ≤ 1) :
    M.double hF₁ = (M.prod M.negZero).perturb
      (doublingOperator M.operator - (M.prod M.negZero).operator)
      ((isSelfAdjoint_doublingOperator M.isSelfAdjoint_operator).sub
        (M.prod M.negZero).isSelfAdjoint_operator)
      M.isCompactOperator_doublingOperator_sub_prod_negZero_operator_mul
      (M.grading_mul_doublingOperator_sub_prod_negZero_operator hF₁) := by
  ext1 <;>
    simp [negZero_toFredholmModule, negZero_grading, M.toFredholmModule.double_eq_perturb hF₁]

/-- **The doubling preserves the even index pairing.** For an even Fredholm module whose operator
is a contraction, the index pairing of the doubled module with an idempotent is that of the
module. -/
theorem indexPairing_double (hF₁ : ‖M.operator‖ ≤ 1) {e : A} (he : IsIdempotentElem e) :
    (M.double hF₁).indexPairing e = M.indexPairing e := by
  -- The doubling is a relatively compact perturbation of `M ⊕ (H, 0, -F, -γ)`, and the
  -- degenerate summand pairs to zero.
  have h₀ : M.negZero.indexPairing e = 0 := by
    refine M.negZero.indexPairing_eq_zero_of_commute he ?_ ?_ <;>
      rw [negZero_toFredholmModule, FredholmModule.negZero_rep_apply]
    exacts [Commute.zero_right _, mul_zero _]
  rw [M.double_eq_perturb hF₁, indexPairing_perturb _ _ _ _ _ he, indexPairing_prod _ _ he, h₀,
    add_zero]

/-- **Normalization preserves the even index pairing.** The index pairing of the normalized
module `M.normalize`, on `H ⊕ H` with `F² = 1`, with an idempotent `e` is the index of the
original compression `π(e) F π(e) : π(e) H⁺ → π(e) H⁻`. -/
theorem indexPairing_normalize {e : A} (he : IsIdempotentElem e) :
    M.normalize.indexPairing e = M.indexPairing e := by
  rw [normalize_def, indexPairing_double _ _ he, indexPairing_sineReplacement _ he]

end EvenFredholmModule

end NonUnital

/-! ### The odd index pairing of the normalized module -/

namespace FredholmModule

variable [Semiring A] [Module ℂ A] [Star A] (M : FredholmModule A H)

/-- **The doubling preserves the odd index pairing** of a Fredholm module whose operator already
squares to `1`: the doubling is then the direct sum of `M` with a degenerate module. -/
theorem oddIndexPairing_double (hF : M.operator * M.operator = 1) (hF₁ : ‖M.operator‖ ≤ 1)
    (u : Aˣ) : (M.double hF₁).oddIndexPairing u = M.oddIndexPairing u := by
  have hF' : M.negZero.operator * M.negZero.operator = 1 := by
    rw [negZero_operator, neg_mul_neg, hF]
  have h₀ : M.negZero.oddIndexPairing u = 0 := by
    refine M.negZero.oddIndexPairing_eq_zero_of_commute hF' ?_ ?_ <;>
      rw [negZero_rep_apply] <;> exact Commute.zero_right _
  rw [M.double_eq_prod_negZero hF hF₁, oddIndexPairing_prod _ _ hF hF', h₀, add_zero]

/-- **Normalization preserves the odd index pairing** of a Fredholm module whose operator already
squares to `1`, where the compression `P (π(u) + 1 - π(1)) P` defining it is Fredholm. -/
theorem oddIndexPairing_normalize (hF : M.operator * M.operator = 1) (u : Aˣ) :
    M.normalize.oddIndexPairing u = M.oddIndexPairing u := by
  have hF' : M.sineReplacement.operator * M.sineReplacement.operator = 1 := by
    rw [M.sineReplacement_eq_self hF, hF]
  rw [normalize_def, oddIndexPairing_double _ hF', M.sineReplacement_eq_self hF]

end FredholmModule

end TauCeti
