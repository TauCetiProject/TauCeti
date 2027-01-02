/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.VectorFunctional
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The GNS commutant Radon–Nikodym theorem

Let `f` and `g` be positive linear functionals on a possibly nonunital C⋆-algebra `A` such that
`g` is dominated by a scalar multiple of `f`: `g a ≤ C * f a` for all `0 ≤ a`. Then the map
`[a]_f ↦ [a]_g` between GNS classes is bounded by `√C` and extends uniquely to a bounded
intertwiner `V : f.GNS →L[ℂ] g.GNS`. The positive operator `T = V† ∘L V` on `f.GNS`, defined here
as `PositiveLinearMap.gnsRadonNikodym f g`, lies in the commutant of the GNS representation of `f`,
satisfies `0 ≤ T ≤ C • 1` and `‖T‖ ≤ C`, and represents `g` by
`⟪[a]_f, T [b]_f⟫ = g (a⋆ b)`. It is uniquely determined by this inner-product identity.

Conversely, positive operators `T` in the commutant of `π_f(A)` induce positive vector functionals
`PositiveContinuousLinearMap.gnsVectorPositiveFunctional f hT hTpos`
(`TauCeti.Analysis.CStarAlgebra.GNS.VectorFunctional`), and the two constructions are inverse to
each other (`PositiveContinuousLinearMap.gnsVectorFunctional_gnsRadonNikodym`,
`PositiveContinuousLinearMap.gnsRadonNikodym_gnsVectorPositiveFunctional`). This establishes the
order bijection between dominated positive functionals and positive operators in the GNS commutant.

## Main definitions

* `PositiveLinearMap.gnsDominationMap`: the bounded intertwiner `f.GNS →L[ℂ] g.GNS` extending
  `[a]_f ↦ [a]_g` when `g` is dominated by a scalar multiple of `f`.
* `PositiveLinearMap.gnsRadonNikodym`: the Radon–Nikodym operator `T : f.GNS →L[ℂ] f.GNS` of a
  positive functional `g` relative to `f`.

## Main statements

* `PositiveLinearMap.gnsDominationMap_apply_toGNS`, `eq_gnsDominationMap_of_apply_toGNS`,
  `denseRange_gnsDominationMap`, `opNorm_gnsDominationMap_le`, `gnsDominationMap_intertwines`:
  evaluation, uniqueness, dense range, norm bound, and intertwining for `gnsDominationMap`.
* `PositiveLinearMap.gnsRadonNikodym_def`: `f.gnsRadonNikodym g = V† ∘L V`.
* `PositiveLinearMap.inner_gnsRadonNikodym_toGNS`: `⟪[a]_f, T [b]_f⟫ = g (a⋆ b)`.
* `PositiveLinearMap.gnsRadonNikodym_mem_centralizer`: `T` lies in the commutant of the GNS
  representation of `f`.
* `PositiveLinearMap.existsUnique_gnsRadonNikodym`: existence and uniqueness of the positive
  commutant operator representing a dominated positive functional.
* `PositiveLinearMap.gnsRadonNikodym_le_gnsRadonNikodym_iff`: order equivalence between dominated
  positive functionals and their GNS Radon–Nikodym operators.
* `PositiveContinuousLinearMap.gnsVectorFunctional_gnsRadonNikodym` and
  `PositiveContinuousLinearMap.gnsRadonNikodym_gnsVectorPositiveFunctional`: inverse laws.
* `PositiveContinuousLinearMap.eq_nnNorm_gnsRadonNikodym_smul`: if the Radon–Nikodym operator of `g`
  is a scalar, then `g` is a multiple of the dominating functional.

## References

* O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*,
  second edition, Theorem 2.3.19.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

namespace PositiveLinearMap

section NonUnital

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The bounded intertwiner `f.GNS →L[ℂ] g.GNS` extending `[a]_f ↦ [a]_g` whenever `g` is
dominated by a scalar multiple of `f`. -/
def gnsDominationMap (f g : A →ₚ[ℂ] ℂ) : f.GNS →L[ℂ] g.GNS :=
  g.toGNS.toLinearMap.extendOfNorm f.toGNS.toLinearMap

/-- Domination `g ≤ C • f` yields the GNS class-norm bound `‖[a]_g‖ ≤ √(max C 0) * ‖[a]_f‖`. -/
private theorem norm_toGNS_le_of_dominated {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a : A) :
    ‖g.toGNS a‖ ≤ Real.sqrt (max C 0) * ‖f.toGNS a‖ := by
  have hf_re : 0 ≤ (f (star a * a)).re :=
    (Complex.le_def.mp (f.map_nonneg (star_mul_self_nonneg a))).1
  have h1 := (Complex.le_def.mp (hfg (star a * a) (star_mul_self_nonneg a))).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
  calc ‖g.toGNS a‖ = Real.sqrt (g (star a * a)).re := by simp [toGNS_apply, preGNS_norm_def]
    _ ≤ Real.sqrt (max C 0 * (f (star a * a)).re) :=
        Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hf_re))
    _ = Real.sqrt (max C 0) * ‖f.toGNS a‖ := by
        rw [Real.sqrt_mul (le_max_right C 0)]; simp [toGNS_apply, preGNS_norm_def]

/-- Under domination `g ≤ C • f`, the domination map sends `[a]_f` to `[a]_g`. -/
theorem gnsDominationMap_apply_toGNS {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a : A) :
    f.gnsDominationMap g (f.toGNS a) = g.toGNS a :=
  LinearMap.extendOfNorm_eq f.denseRange_toGNS
    ⟨Real.sqrt (max C 0), norm_toGNS_le_of_dominated hfg⟩ a

/-- **Uniqueness of `gnsDominationMap`:** any bounded linear map from `f.GNS` to `g.GNS` sending
`[a]_f` to `[a]_g` for all `a : A` equals `f.gnsDominationMap g`. -/
theorem eq_gnsDominationMap_of_apply_toGNS {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) {V : f.GNS →L[ℂ] g.GNS}
    (hV : ∀ a, V (f.toGNS a) = g.toGNS a) : V = f.gnsDominationMap g := by
  ext v
  refine f.denseRange_toGNS.induction_on v (isClosed_eq V.continuous (by fun_prop)) fun a => ?_
  rw [hV a, gnsDominationMap_apply_toGNS hfg a]

/-- Under domination `g ≤ C • f`, the domination map has dense range in `g.GNS`. -/
theorem denseRange_gnsDominationMap {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    DenseRange (f.gnsDominationMap g) :=
  Dense.mono (by rintro _ ⟨a, rfl⟩; exact ⟨f.toGNS a, gnsDominationMap_apply_toGNS hfg a⟩)
    g.denseRange_toGNS

/-- Under domination `g ≤ C • f` with `0 ≤ C`, the domination map has norm at most `√C`. -/
theorem opNorm_gnsDominationMap_le {f g : A →ₚ[ℂ] ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    ‖f.gnsDominationMap g‖ ≤ Real.sqrt C :=
  LinearMap.opNorm_extendOfNorm_le f.denseRange_toGNS (Real.sqrt_nonneg C) fun a => by
    simpa [max_eq_left hC] using norm_toGNS_le_of_dominated hfg a

/-- The domination map intertwines the GNS representations of `f` and `g`. -/
theorem gnsDominationMap_intertwines {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a : A) :
    (f.gnsDominationMap g).comp (f.gnsNonUnitalStarAlgHom a) =
      (g.gnsNonUnitalStarAlgHom a).comp (f.gnsDominationMap g) := by
  ext v
  refine f.denseRange_toGNS.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    f.gnsNonUnitalStarAlgHom_apply_toGNS, gnsDominationMap_apply_toGNS hfg,
    g.gnsNonUnitalStarAlgHom_apply_toGNS]

/-- The **GNS Radon–Nikodym operator** of a positive functional `g` relative to `f`: the positive
operator `V† ∘L V` on `f.GNS`, where `V : f.GNS →L[ℂ] g.GNS` extends `[a]_f ↦ [a]_g`. When `g` is
dominated by `C • f`, it is the unique operator in the commutant of `f.gnsNonUnitalStarAlgHom`
satisfying `⟪[a]_f, T [b]_f⟫ = g (a⋆ b)`. -/
def gnsRadonNikodym (f g : A →ₚ[ℂ] ℂ) : f.GNS →L[ℂ] f.GNS :=
  (f.gnsDominationMap g).adjoint.comp (f.gnsDominationMap g)

/-- Defining factorization of the GNS Radon–Nikodym operator as `V† ∘L V`. -/
theorem gnsRadonNikodym_def (f g : A →ₚ[ℂ] ℂ) :
    f.gnsRadonNikodym g = (f.gnsDominationMap g).adjoint.comp (f.gnsDominationMap g) :=
  (rfl)

/-- The GNS Radon–Nikodym operator is positive. -/
theorem isPositive_gnsRadonNikodym (f g : A →ₚ[ℂ] ℂ) : (f.gnsRadonNikodym g).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (f.gnsDominationMap g)

/-- The GNS Radon–Nikodym operator is self-adjoint. -/
theorem isSelfAdjoint_gnsRadonNikodym (f g : A →ₚ[ℂ] ℂ) : IsSelfAdjoint (f.gnsRadonNikodym g) :=
  (f.isPositive_gnsRadonNikodym g).isSelfAdjoint

/-- **Representing identity of the GNS Radon–Nikodym operator.** If `g` is dominated by a scalar
multiple of `f`, then `⟪[a]_f, T [b]_f⟫ = g (a⋆ b)` for all `a, b : A`. -/
theorem inner_gnsRadonNikodym_toGNS {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a b : A) :
    ⟪f.toGNS a, f.gnsRadonNikodym g (f.toGNS b)⟫_ℂ = g (star a * b) := by
  rw [gnsRadonNikodym, ContinuousLinearMap.coe_comp, Function.comp_apply, adjoint_inner_right,
    gnsDominationMap_apply_toGNS hfg, gnsDominationMap_apply_toGNS hfg, inner_toGNS]

/-- If `g ≤ C • f` with `0 ≤ C`, then the GNS Radon–Nikodym operator has norm at most `C`. -/
theorem opNorm_gnsRadonNikodym_le {f g : A →ₚ[ℂ] ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) : ‖f.gnsRadonNikodym g‖ ≤ C := by
  rw [gnsRadonNikodym, norm_adjoint_comp_self]
  have h := opNorm_gnsDominationMap_le hC hfg
  exact (mul_le_mul h h (norm_nonneg (f.gnsDominationMap g))
    (Real.sqrt_nonneg C)).trans_eq (Real.mul_self_sqrt hC)

/-- If `g ≤ C • f` with `0 ≤ C`, then `C • 1 - T` is positive. -/
theorem isPositive_smul_one_sub_gnsRadonNikodym {f g : A →ₚ[ℂ] ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    ((C : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) - f.gnsRadonNikodym g).IsPositive := by
  rw [Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← ContinuousLinearMap.le_def]
  refine (IsSelfAdjoint.le_algebraMap_norm_self (f.gnsRadonNikodym g)
    (f.isSelfAdjoint_gnsRadonNikodym g)).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_right (opNorm_gnsRadonNikodym_le hC hfg)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)

/-- **Commutant membership.** If `g` is dominated by a scalar multiple of `f`, then its GNS
Radon–Nikodym operator commutes with the GNS representation of `f`. -/
theorem gnsRadonNikodym_mem_centralizer {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    f.gnsRadonNikodym g ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) := by
  rintro _ ⟨a, rfl⟩
  have h1 : f.gnsNonUnitalStarAlgHom a ∘L (f.gnsDominationMap g).adjoint =
      (f.gnsDominationMap g).adjoint ∘L g.gnsNonUnitalStarAlgHom a := by
    simpa only [adjoint_comp, ← star_eq_adjoint, ← map_star, star_star] using
      congrArg ContinuousLinearMap.adjoint (gnsDominationMap_intertwines hfg (star a))
  ext v; simp only [mul_apply_eq_comp, gnsRadonNikodym, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  have h1' := DFunLike.congr_fun h1 (f.gnsDominationMap g v)
  have h2' := DFunLike.congr_fun (gnsDominationMap_intertwines hfg a) v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h1' h2'
  rw [h1', ← h2']

/-- **Uniqueness of the GNS Radon–Nikodym operator.** Any bounded operator on `f.GNS` satisfying
`⟪[a]_f, T [b]_f⟫ = g (a⋆ b)` for all `a, b : A` equals `f.gnsRadonNikodym g`. -/
theorem eq_gnsRadonNikodym_of_inner_eq {f g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) {T : f.GNS →L[ℂ] f.GNS}
    (hT : ∀ a b, ⟪f.toGNS a, T (f.toGNS b)⟫_ℂ = g (star a * b)) :
    T = f.gnsRadonNikodym g :=
  f.eq_of_inner_toGNS_eq fun a b => by rw [hT a b, inner_gnsRadonNikodym_toGNS hfg a b]

/-- **GNS commutant Radon–Nikodym theorem.** If `g` is a positive linear functional dominated by
`C • f` with `0 ≤ C`, there is a unique bounded operator `T` in the commutant of the GNS
representation of `f` such that `T` is positive, `‖T‖ ≤ C`, and `⟪[a]_f, T [b]_f⟫ = g (a⋆ b)` for
all `a, b : A`. -/
theorem existsUnique_gnsRadonNikodym {f g : A →ₚ[ℂ] ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) :
    ∃! T : f.GNS →L[ℂ] f.GNS,
      T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) ∧ T.IsPositive ∧ ‖T‖ ≤ C ∧
        ∀ a b, ⟪f.toGNS a, T (f.toGNS b)⟫_ℂ = g (star a * b) :=
  ⟨f.gnsRadonNikodym g,
    ⟨gnsRadonNikodym_mem_centralizer hfg, f.isPositive_gnsRadonNikodym g,
      opNorm_gnsRadonNikodym_le hC hfg, inner_gnsRadonNikodym_toGNS hfg⟩,
    fun _ ⟨_, _, _, hinner⟩ => eq_gnsRadonNikodym_of_inner_eq hfg hinner⟩

/-- **Order correspondence for GNS Radon–Nikodym operators.** For two positive functionals
dominated by `f`, `f.gnsRadonNikodym g₁ ≤ f.gnsRadonNikodym g₂` in the Loewner order if and only
if `g₁ a ≤ g₂ a` for all nonnegative `a`. -/
theorem gnsRadonNikodym_le_gnsRadonNikodym_iff {f g₁ g₂ : A →ₚ[ℂ] ℂ} {C₁ C₂ : ℝ}
    (h₁ : ∀ a, 0 ≤ a → g₁ a ≤ (C₁ : ℂ) * f a)
    (h₂ : ∀ a, 0 ≤ a → g₂ a ≤ (C₂ : ℂ) * f a) :
    f.gnsRadonNikodym g₁ ≤ f.gnsRadonNikodym g₂ ↔ ∀ a, 0 ≤ a → g₁ a ≤ g₂ a := by
  refine ⟨fun hle a ha => ?_, fun hle => ?_⟩
  · rw [StarOrderedRing.nonneg_iff] at ha
    refine AddSubmonoid.closure_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add, map_add]; exact add_le_add hx hy) ha
    rintro _ ⟨x, rfl⟩
    rw [← inner_gnsRadonNikodym_toGNS h₁ x x, ← inner_gnsRadonNikodym_toGNS h₂ x x, ← sub_nonneg,
      ← inner_sub_right, ← sub_apply]
    exact (ContinuousLinearMap.le_def.mp hle).inner_nonneg_right (f.toGNS x)
  · have hsymm : (f.gnsRadonNikodym g₂ - f.gnsRadonNikodym g₁).toLinearMap.IsSymmetric :=
      ((f.isSelfAdjoint_gnsRadonNikodym g₂).sub
        (f.isSelfAdjoint_gnsRadonNikodym g₁)).isSymmetric
    refine ContinuousLinearMap.le_def.mpr ⟨hsymm, fun v => ?_⟩
    refine f.denseRange_toGNS.induction_on v
      (isClosed_le continuous_const
        (Complex.continuous_re.comp ((map_continuous _).inner continuous_id))) fun a => ?_
    have hsymm_apply :
        ⟪(f.gnsRadonNikodym g₂ - f.gnsRadonNikodym g₁) (f.toGNS a), f.toGNS a⟫_ℂ =
          ⟪f.toGNS a, (f.gnsRadonNikodym g₂ - f.gnsRadonNikodym g₁) (f.toGNS a)⟫_ℂ :=
      hsymm (f.toGNS a) (f.toGNS a)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hsymm_apply, sub_apply,
      inner_sub_right, inner_gnsRadonNikodym_toGNS h₂ a a, inner_gnsRadonNikodym_toGNS h₁ a a]
    exact (Complex.le_def.mp (sub_nonneg.mpr (hle (star a * a) (star_mul_self_nonneg a)))).1

end NonUnital

section Unital

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- For a unital C⋆-algebra, evaluating the vector functional of the GNS Radon–Nikodym operator on
`a` recovers `g a`. -/
theorem inner_gnsVector_gnsRadonNikodym {f g : B →ₚ[ℂ] ℂ} {C : ℝ}
    (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a) (a : B) :
    ⟪f.gnsVector, f.gnsRadonNikodym g (f.gnsStarAlgHom a f.gnsVector)⟫_ℂ = g a := by
  simpa [gnsVector_def, toGNS_apply] using inner_gnsRadonNikodym_toGNS hfg 1 a

end Unital

end PositiveLinearMap

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The vector functional of the GNS Radon–Nikodym operator of `g` recovers `g`. -/
theorem gnsVectorFunctional_gnsRadonNikodym {τ : A →P[ℂ] ℂ} {g : A →ₚ[ℂ] ℂ} {C : ℝ}
    (hg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * τ a) (a : A) :
    τ.gnsVectorFunctional (τ.gnsRadonNikodym g) a = g a := by
  -- The two linear functionals agree on the elements `star b * b`, which span `A`.
  suffices (τ.gnsVectorFunctional (τ.gnsRadonNikodym g)).toLinearMap = g.toLinearMap from
    LinearMap.congr_fun this a
  refine LinearMap.ext_on CStarAlgebra.span_nonneg fun x hx => ?_
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
  exact (τ.gnsVectorFunctional_star_mul (PositiveLinearMap.gnsRadonNikodym_mem_centralizer hg)
    b b).trans (PositiveLinearMap.inner_gnsRadonNikodym_toGNS hg b b)

/-- A dominated positive functional whose GNS Radon–Nikodym operator is a scalar is a multiple of
the dominating functional. The factor is the norm of the operator. -/
theorem eq_nnNorm_gnsRadonNikodym_smul {τ g : A →P[ℂ] ℂ} {C : ℝ}
    (hg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * τ a)
    (hT : τ.gnsRadonNikodym g.toPositiveLinearMap ∈
      Set.range (algebraMap ℂ (τ.GNS →L[ℂ] τ.GNS))) :
    g = ‖τ.gnsRadonNikodym g.toPositiveLinearMap‖₊ • τ := by
  have hT' := TauCeti.eq_algebraMap_norm_of_nonneg
    (nonneg_iff_isPositive.2 (τ.isPositive_gnsRadonNikodym g.toPositiveLinearMap)) hT
  refine PositiveContinuousLinearMap.ext fun a => ?_
  have hga := gnsVectorFunctional_gnsRadonNikodym (g := g.toPositiveLinearMap) hg a
  rw [hT', Algebra.algebraMap_eq_smul_one, gnsVectorFunctional_smul, smul_apply,
    gnsVectorFunctional_one] at hga
  simpa [NNReal.smul_def] using hga.symm

/-- The GNS Radon–Nikodym operator of the positive vector functional of a positive commutant
operator `T` recovers `T`. -/
@[simp]
theorem gnsRadonNikodym_gnsVectorPositiveFunctional (τ : A →P[ℂ] ℂ) {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    τ.gnsRadonNikodym (τ.gnsVectorPositiveFunctional hT hTpos) = T :=
  (PositiveLinearMap.eq_gnsRadonNikodym_of_inner_eq (C := ‖T‖)
    (fun _ ha => by
      simpa only [coe_toPositiveLinearMap, gnsVectorPositiveFunctional_apply] using
        τ.gnsVectorFunctional_le_opNorm_mul hT hTpos.isSelfAdjoint ha)
    fun a b => by
      simpa only [coe_toPositiveLinearMap, gnsVectorPositiveFunctional_apply] using
        (τ.gnsVectorFunctional_star_mul hT a b).symm).symm

end PositiveContinuousLinearMap
