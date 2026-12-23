/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Pure
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.GNS.RadonNikodym

/-!
# Pure states and the commutant of the GNS representation

Let `τ` be a positive functional on a possibly nonunital C⋆-algebra `A`. A positive operator `T` in
the commutant of the GNS representation of `τ` gives the positive functional determined by
`star a * b ↦ ⟪[a], T [b]⟫`, and every positive functional dominated by `τ` arises in this way. So
the commutant consists of the scalars exactly when every positive functional dominated by `τ` is a
multiple of `τ`. For a state this says that the state is pure, that is, an extreme point of the
state space.

## Main results

* `PositiveContinuousLinearMap.exists_apply_star_mul_eq_inner`: a positive operator `T` in the GNS
  commutant defines a positive functional with values `⟪[a], T [b]⟫` at `star a * b`.
* `PositiveContinuousLinearMap.centralizer_range_gnsNonUnitalStarAlgHom_eq_range_algebraMap_iff`:
  the GNS commutant is scalar exactly when every positive functional dominated by `τ` is a multiple
  of `τ`.
* `PositiveContinuousLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_centralizer`: a positive
  functional is a pure state exactly when it has norm one and its GNS commutant is scalar.
* `TauCeti.mem_extremePoints_stateSpace_iff_centralizer`: the same criterion for an element of the
  state space.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.4.8.
* G. J. Murphy, *C⋆-Algebras and Operator Theory*, §5.1.
-/

public section

open ContinuousLinearMap WeakDual
open scoped ComplexOrder InnerProductSpace NNReal

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {τ : A →P[ℂ] ℂ}

/-- The commutant of a star-closed set of operators is scalar as soon as its positive elements
are. -/
private theorem centralizer_eq_range_algebraMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {s : Set (H →L[ℂ] H)} (hs : ∀ x ∈ s, star x ∈ s)
    (h : ∀ T ∈ s.centralizer, T.IsPositive → T ∈ Set.range (algebraMap ℂ (H →L[ℂ] H))) :
    s.centralizer = Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  have hmem {T : H →L[ℂ] H} : T ∈ StarSubalgebra.centralizer ℂ s ↔ T ∈ s.centralizer :=
    (StarSubalgebra.mem_centralizer_iff ℂ).trans
      ⟨fun hT S hS => (hT S hS).1, fun hT S hS => ⟨hT S hS, hT _ (hs S hS)⟩⟩
  have hle : StarSubalgebra.centralizer ℂ s ≤ ⊥ :=
    StarSubalgebra.le_of_forall_nonneg_mem (A := H →L[ℂ] H) fun T hT hT₀ =>
      StarSubalgebra.mem_bot.2 (h T (hmem.1 hT) (nonneg_iff_isPositive.1 hT₀))
  refine Set.Subset.antisymm (fun T hT => StarSubalgebra.mem_bot.1 (hle (hmem.2 hT))) ?_
  rintro _ ⟨z, rfl⟩ S -
  exact (Algebra.commutes z S).symm

/-- The inner product of two GNS classes is the star pairing of the functional. -/
private theorem inner_toGNS (a b : A) : ⟪τ.toGNS a, τ.toGNS b⟫_ℂ = τ (star a * b) := by
  simp [PositiveLinearMap.toGNS_apply, PositiveLinearMap.preGNS_inner_def]

/-- A positive operator `T` in the commutant of the GNS representation of `τ` defines a positive
functional whose value at `star a * b` is the matrix coefficient `⟪[a], T [b]⟫`. -/
theorem exists_apply_star_mul_eq_inner {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    ∃ g : A →P[ℂ] ℂ, ∀ a b, g (star a * b) = ⟪τ.toGNS a, T (τ.toGNS b)⟫_ℂ := by
  let L : A →L[ℂ] ℂ := ((innerSL ℂ τ.gnsNonUnitalVector).comp T).comp τ.toGNS
  have hL (a b : A) : L (star a * b) = ⟪τ.toGNS a, T (τ.toGNS b)⟫_ℂ := by
    have hcomm := DFunLike.congr_fun (hT _ ⟨star a, rfl⟩) (τ.toGNS b)
    simp only [mul_apply_eq_comp, τ.gnsNonUnitalStarAlgHom_apply_toGNS] at hcomm
    simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply]
    rw [← hcomm, map_star, star_eq_adjoint, adjoint_inner_right,
      gnsNonUnitalStarAlgHom_apply_gnsNonUnitalVector, ← PositiveLinearMap.toGNS_apply]
  refine ⟨.mk₀ L fun a ha => ?_, fun a b => by rw [mk₀_apply, hL]⟩
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ha
  rw [hL]
  exact hTpos.inner_nonneg_right _

/-- If every positive functional dominated by `τ` is a multiple of `τ`, then every positive
operator in the GNS commutant of `τ` is a scalar. -/
private theorem mem_range_algebraMap_of_isPositive
    (h : ∀ g : A →P[ℂ] ℂ, (∀ a, 0 ≤ a → g a ≤ τ a) → ∃ c : ℝ≥0, g = c • τ)
    {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    T ∈ Set.range (algebraMap ℂ (τ.GNS →L[ℂ] τ.GNS)) := by
  obtain ⟨g, hg⟩ := exists_apply_star_mul_eq_inner hT hTpos
  -- `g` is dominated by `‖T‖ • τ`, so its multiple by `d = (‖T‖ + 1)⁻¹` is dominated by `τ`.
  let d : ℝ≥0 := (‖T‖₊ + 1)⁻¹
  have hd₀ : d ≠ 0 := inv_ne_zero (by positivity)
  have hd : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd₀
  have hle (a : A) (ha : 0 ≤ a) : (d • g) a ≤ τ a := by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ha
    have hτb : τ (star b * b) = ((‖τ.toGNS b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, τ.norm_toGNS_sq, coe_toPositiveLinearMap]
    have hre : ⟪τ.toGNS b, T (τ.toGNS b)⟫_ℂ = ((⟪τ.toGNS b, T (τ.toGNS b)⟫_ℂ).re : ℂ) :=
      Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hTpos.inner_nonneg_right (τ.toGNS b))
    rw [smul_apply, hg, hτb, NNReal.smul_def, Complex.real_smul, hre,
      ← Complex.ofReal_mul, Complex.real_le_real]
    have hTb : (⟪τ.toGNS b, T (τ.toGNS b)⟫_ℂ).re ≤ ‖T‖ * ‖τ.toGNS b‖ ^ 2 :=
      calc (⟪τ.toGNS b, T (τ.toGNS b)⟫_ℂ).re ≤ ‖τ.toGNS b‖ * ‖T (τ.toGNS b)‖ :=
            re_inner_le_norm (𝕜 := ℂ) _ _
        _ ≤ ‖τ.toGNS b‖ * (‖T‖ * ‖τ.toGNS b‖) := by gcongr; exact T.le_opNorm _
        _ = ‖T‖ * ‖τ.toGNS b‖ ^ 2 := by ring
    have hd' : (d : ℝ) = (‖T‖ + 1)⁻¹ := by simp [d]
    rw [hd', inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖τ.toGNS b‖]
  obtain ⟨c, hc⟩ := h _ hle
  refine ⟨((d : ℝ) : ℂ)⁻¹ * (c : ℝ), τ.eq_of_inner_toGNS_eq fun a b => ?_⟩
  have hab : ((d : ℝ) : ℂ) * g (star a * b) = ((c : ℝ) : ℂ) * τ (star a * b) := by
    simpa [NNReal.smul_def] using DFunLike.congr_fun hc (star a * b)
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right, ← hg,
    inner_toGNS, mul_assoc, ← hab, inv_mul_cancel_left₀ hd]

/-- **The GNS commutant and dominated functionals.** The commutant of the GNS representation of a
positive functional `τ` consists of the scalars exactly when every positive functional dominated by
`τ` is a multiple of `τ`. -/
theorem centralizer_range_gnsNonUnitalStarAlgHom_eq_range_algebraMap_iff :
    Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom) =
        Set.range (algebraMap ℂ (τ.GNS →L[ℂ] τ.GNS)) ↔
      ∀ g : A →P[ℂ] ℂ, (∀ a, 0 ≤ a → g a ≤ τ a) → ∃ c : ℝ≥0, g = c • τ := by
  refine ⟨fun h g hg => ?_, fun h => centralizer_eq_range_algebraMap ?_ fun _ =>
    mem_range_algebraMap_of_isPositive h⟩
  · -- The Radon–Nikodym operator of `g` is a scalar `z`, so `g = z τ`, and `z τ = ‖z‖ τ` on
    -- nonnegative elements.
    have hg' (a : A) (ha : 0 ≤ a) : g.toPositiveLinearMap a ≤ ((1 : ℝ) : ℂ) * τ a := by
      simpa using hg a ha
    obtain ⟨z, hz⟩ := h ▸ PositiveLinearMap.gnsRadonNikodym_mem_centralizer hg'
    refine ⟨‖z‖₊, ?_⟩
    suffices StrongDual.toWeakDual (g : A →L[ℂ] ℂ) =
        StrongDual.toWeakDual ((‖z‖₊ • τ : A →P[ℂ] ℂ) : A →L[ℂ] ℂ) from
      PositiveContinuousLinearMap.ext fun a => by simpa using DFunLike.congr_fun this a
    refine ext_nonneg fun a ha => ?_
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ha
    have hgb : g (star b * b) = z * τ (star b * b) := by
      have := PositiveLinearMap.inner_gnsRadonNikodym_toGNS hg' b b
      rw [← hz, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right,
        inner_toGNS] at this
      simpa using this.symm
    have hnorm := congrArg (fun w : ℂ => (‖w‖ : ℂ)) hgb
    simp only [norm_mul, Complex.ofReal_mul] at hnorm
    rw [Complex.norm_of_nonneg' (g.map_nonneg ha),
      Complex.norm_of_nonneg' (τ.map_nonneg ha)] at hnorm
    simpa [NNReal.smul_def] using hnorm
  · rintro _ ⟨a, rfl⟩
    exact ⟨star a, map_star _ a⟩

/-- **Pure states and the GNS commutant** (Blackadar II.6.4.8). A positive functional is a pure
state exactly when it has norm one and the commutant of its GNS representation consists of the
scalars. -/
theorem toWeakDual_mem_extremePoints_stateSpace_iff_centralizer :
    StrongDual.toWeakDual (τ : A →L[ℂ] ℂ) ∈ (TauCeti.stateSpace A).extremePoints ℝ ↔
      ‖(τ : A →L[ℂ] ℂ)‖ = 1 ∧
        Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom) =
          Set.range (algebraMap ℂ (τ.GNS →L[ℂ] τ.GNS)) := by
  rw [toWeakDual_mem_extremePoints_stateSpace_iff,
    centralizer_range_gnsNonUnitalStarAlgHom_eq_range_algebraMap_iff]

end PositiveContinuousLinearMap

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Pure states and the GNS commutant** (Blackadar II.6.4.8). A state is an extreme point of the
state space exactly when the commutant of its GNS representation consists of the scalars. -/
theorem mem_extremePoints_stateSpace_iff_centralizer (φ : stateSpace A) :
    (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ ↔
      Set.centralizer (Set.range (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom) =
        Set.range (algebraMap ℂ ((StateSpace.toPositiveLinearMap φ).GNS →L[ℂ]
          (StateSpace.toPositiveLinearMap φ).GNS)) := by
  have h := PositiveContinuousLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_centralizer
    (τ := .ofClass (StateSpace.toPositiveLinearMap φ))
  rw [StateSpace.toContinuousLinearMap_ofClass_toPositiveLinearMap, toWeakDual_toStrongDual,
    norm_toStrongDual_of_mem_stateSpace φ.property, eq_self, true_and] at h
  have heq : (PositiveContinuousLinearMap.ofClass (StateSpace.toPositiveLinearMap φ) :
      A →P[ℂ] ℂ).toPositiveLinearMap = StateSpace.toPositiveLinearMap φ :=
    PositiveLinearMap.ext fun a => by simp
  rwa [heq] at h

end TauCeti
