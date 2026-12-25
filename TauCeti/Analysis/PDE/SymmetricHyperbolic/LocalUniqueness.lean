/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.WeightedEnergy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.LocalExtr.Touching
import TauCeti.Analysis.PDE.SymmetricHyperbolic.DifferenceBound
import TauCeti.Analysis.PDE.SymmetricHyperbolic.DominatingCone

/-!
# Local uniqueness on lenses for quasilinear symmetric hyperbolic systems

Let `U₁` and `U₂` be classical solutions of a quasilinear symmetric hyperbolic system near the
closure of the lens `{φ > 0}` of a lens function `φ` on `[t₁, t₂] × ℝⁿ`, periodic under the discrete
group `Λ` of periods of `φ`. The function `φ` is *spacelike* for `U₁` when the symbol
`σ(U₁(q); dφ(q))` is negative semidefinite at almost every point `q` of the lens. In that case, if
`U₁` and `U₂` agree on the base `{φ(t₁, ·) > 0}` of the lens, they agree on the whole lens
(`TauCeti.QuasilinearSystem.eqOn_lens`). Only the characteristic cones of `U₁` enter.

The proof applies the weighted energy estimate with the weight `φ₊` to `W = U₁ - U₂`, which solves
the system linearised at `U₁` (`TauCeti.QuasilinearSystem.linearize`) up to an error of size `|W|`.
The linearised system has coefficients only where `U₁` is defined; since the energy estimate asks
for nothing away from the closure of the lens, no cutoff is needed.

## Main declarations

* `TauCeti.QuasilinearSystem.linearize`: the linear system with the principal coefficients of a
  quasilinear system frozen along a field.
* `TauCeti.QuasilinearSystem.IsSpacelike`: spacelike functions. The condition is preserved by
  multiplication by a positive constant, by maxima and by minima, and holds for the periodised
  moving cones whose speed and velocity dominate the system on the lens
  (`TauCeti.QuasilinearSystem.isSpacelike_periodizedMovingCone`).
* `TauCeti.QuasilinearSystem.eqOn_lens`: local uniqueness on a lens.
* `TauCeti.QuasilinearSystem.eqOn_lens_periodizedMovingCone`: local uniqueness on a periodised
  moving cone.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1, the energy method, whose localised form is used
  here.
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

namespace TauCeti

namespace QuasilinearSystem

variable {n N : ℕ} (Q : QuasilinearSystem n N)

/-! ### The linearised system -/

/-- The linear system `A⁰(U) ∂ₜ + Σⱼ Aʲ(U) ∂ⱼ` obtained from a quasilinear system by freezing its
principal coefficients along a field `U`. -/
def linearize (U : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    SymmetricHyperbolic.LinearSystem n N where
  A0 t x := Q.timeCoefficient (U (t, x))
  A j t x := Q.spaceCoefficient j (U (t, x))
  B _ _ := 0

variable (U : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (t : ℝ)
  (x : EuclideanSpace ℝ (Fin n))

/-- The time coefficient of the linearised system. -/
@[simp]
theorem linearize_A0 : (Q.linearize U).A0 t x = Q.timeCoefficient (U (t, x)) := (rfl)

/-- The space coefficients of the linearised system. -/
@[simp]
theorem linearize_A (j : Fin n) :
    (Q.linearize U).A j t x = Q.spaceCoefficient j (U (t, x)) := (rfl)

/-- The linearised system has no zeroth-order term. -/
@[simp]
theorem linearize_B : (Q.linearize U).B t x = 0 := (rfl)

/-- The symbol of the linearised system is the symbol of the quasilinear system along the field. -/
@[simp]
theorem symbol_linearize (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (Q.linearize U).symbol t x ζ = Q.symbol (U (t, x)) ζ := by
  simp [SymmetricHyperbolic.LinearSystem.symbol_def, symbol_apply]

variable {U t x}

/-- The linearised system applied to a differentiable field is the principal part of the
quasilinear system along `U`, at the derivative of the field. -/
theorem apply_linearize {W : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hW : DifferentiableAt ℝ W (t, x)) :
    (Q.linearize U).apply (fun s y ↦ (W (s, y)).ofLp) t x =
      (Q.principalPart (U (t, x)) (fderiv ℝ W (t, x))).ofLp := by
  have hd : HasFDerivAt (Function.uncurry fun s y ↦ (W (s, y)).ofLp)
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N ↦ ℝ).toContinuousLinearMap.comp
        (fderiv ℝ W (t, x))) (t, x) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N ↦ ℝ).toContinuousLinearMap.hasFDerivAt.comp
      (t, x) hW.hasFDerivAt
  rw [SymmetricHyperbolic.LinearSystem.apply_eq_fderiv_uncurry _ hd.differentiableAt, hd.fderiv,
    ofLp_principalPart]
  simp [PiLp.coe_continuousLinearEquiv]

/-! ### Spacelike functions -/

/-- A function `φ` on the slab `[t₁, t₂] × ℝⁿ` is *spacelike* for a field `U` when the symbol
`σ(U(q); dφ(q))` is negative semidefinite at almost every point `q` of the lens `{φ > 0}`. At the
points where `φ` is not differentiable `dφ` is read as `0`, and the condition holds trivially; for a
Lipschitz function these points form a null set. -/
def IsSpacelike (U : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (t₁ t₂ : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ᵐ q, q ∈ lens t₁ t₂ φ → (-Q.symbol (U q) (fderiv ℝ φ q)).PosSemidef

/-- The definition of a spacelike function. -/
theorem isSpacelike_iff (U : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (t₁ t₂ : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    Q.IsSpacelike U t₁ t₂ φ ↔
      ∀ᵐ q, q ∈ lens t₁ t₂ φ → (-Q.symbol (U q) (fderiv ℝ φ q)).PosSemidef := Iff.rfl

variable {Q} {t₁ t₂ : ℝ} {φ ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}

/-- Where the derivative of `f` vanishes or agrees with that of a function satisfying the spacelike
condition, `f` satisfies it. -/
private theorem posSemidef_neg_symbol_of_eventually_le {u : EuclideanSpace ℝ (Fin N)}
    {f g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hg : (-Q.symbol u (fderiv ℝ g q)).PosSemidef) (hgd : DifferentiableAt ℝ g q)
    (h : f ≤ᶠ[𝓝 q] g ∨ g ≤ᶠ[𝓝 q] f) (hq : f q = g q) :
    (-Q.symbol u (fderiv ℝ f q)).PosSemidef := by
  by_cases hf : DifferentiableAt ℝ f q
  · rcases h with h | h
    · rwa [hf.hasFDerivAt.eq_of_eventuallyLE hgd.hasFDerivAt h hq]
    · rwa [← hgd.hasFDerivAt.eq_of_eventuallyLE hf.hasFDerivAt h hq.symm]
  · simpa [fderiv_zero_of_not_differentiableAt hf, symbol_apply] using PosSemidef.zero

namespace IsSpacelike

/-- A positive multiple of a spacelike function is spacelike. -/
theorem const_mul (h : Q.IsSpacelike U t₁ t₂ φ) {c : ℝ} (hc : 0 < c) :
    Q.IsSpacelike U t₁ t₂ fun q ↦ c * φ q := by
  filter_upwards [(Q.isSpacelike_iff U t₁ t₂ φ).1 h] with q hq hqL
  have hfd : fderiv ℝ (fun q ↦ c * φ q) q = c • fderiv ℝ φ q :=
    congrFun (fderiv_const_smul_field (f := φ) c) q
  rw [hfd, symbol_smul, ← smul_neg]
  exact (hq ⟨hqL.1, pos_of_mul_pos_right hqL.2 hc.le⟩).smul hc.le

/-- The maximum of two spacelike lens functions, whose lens is the union of their lenses, is
spacelike. -/
protected theorem max (h : Q.IsSpacelike U t₁ t₂ φ) (h' : Q.IsSpacelike U t₁ t₂ ψ)
    (hφ : IsLensFunction Λ t₁ t₂ φ) (hψ : IsLensFunction Λ t₁ t₂ ψ) :
    Q.IsSpacelike U t₁ t₂ fun q ↦ max (φ q) (ψ q) := by
  filter_upwards [(Q.isSpacelike_iff U t₁ t₂ φ).1 h, (Q.isSpacelike_iff U t₁ t₂ ψ).1 h',
    hφ.ae_differentiableAt, hψ.ae_differentiableAt] with q hq hq' hd hd' hqL
  rcases le_total (ψ q) (φ q) with hle | hle
  · exact posSemidef_neg_symbol_of_eventually_le (hq ⟨hqL.1, by simpa [hle] using hqL.2⟩)
      (hd hqL.1) (.inr (.of_forall fun _ ↦ le_max_left _ _)) (max_eq_left hle)
  · exact posSemidef_neg_symbol_of_eventually_le (hq' ⟨hqL.1, by simpa [hle] using hqL.2⟩)
      (hd' hqL.1) (.inr (.of_forall fun _ ↦ le_max_right _ _)) (max_eq_right hle)

/-- The minimum of two spacelike lens functions, whose lens is the intersection of their lenses, is
spacelike. -/
protected theorem min (h : Q.IsSpacelike U t₁ t₂ φ) (h' : Q.IsSpacelike U t₁ t₂ ψ)
    (hφ : IsLensFunction Λ t₁ t₂ φ) (hψ : IsLensFunction Λ t₁ t₂ ψ) :
    Q.IsSpacelike U t₁ t₂ fun q ↦ min (φ q) (ψ q) := by
  filter_upwards [(Q.isSpacelike_iff U t₁ t₂ φ).1 h, (Q.isSpacelike_iff U t₁ t₂ ψ).1 h',
    hφ.ae_differentiableAt, hψ.ae_differentiableAt] with q hq hq' hd hd' hqL
  have hpos := lt_min_iff.1 hqL.2
  rcases le_total (φ q) (ψ q) with hle | hle
  · exact posSemidef_neg_symbol_of_eventually_le (hq ⟨hqL.1, hpos.1⟩)
      (hd hqL.1) (.inl (.of_forall fun _ ↦ min_le_left _ _)) (min_eq_left hle)
  · exact posSemidef_neg_symbol_of_eventually_le (hq' ⟨hqL.1, hpos.2⟩)
      (hd' hqL.1) (.inl (.of_forall fun _ ↦ min_le_right _ _)) (min_eq_right hle)

/-- The positive part of a spacelike lens function is a characteristic-monotone weight for the
linearised system. -/
theorem isCharacteristicMonotone_linearize (h : Q.IsSpacelike U t₁ t₂ φ)
    (hφ : IsLensFunction Λ t₁ t₂ φ) :
    (Q.linearize U).IsCharacteristicMonotone t₁ t₂ fun q ↦ max (φ q) 0 := by
  rw [SymmetricHyperbolic.LinearSystem.isCharacteristicMonotone_iff]
  filter_upwards [(Q.isSpacelike_iff U t₁ t₂ φ).1 h, hφ.ae_differentiableAt] with q hq hd hqL
  rw [lens_max_zero] at hqL
  rw [symbol_linearize]
  exact posSemidef_neg_symbol_of_eventually_le (hq hqL) (hd hqL.1)
    (.inr (.of_forall fun _ ↦ le_max_left _ _)) (max_eq_left hqL.2.le)

end IsSpacelike

/-- A periodised moving cone of speed `M` and velocity `w` is spacelike for every field at whose
values on the lens the round cone `(M, w)` dominates the system. -/
theorem isSpacelike_periodizedMovingCone {M R t₀ : ℝ} {w x₀ : EuclideanSpace ℝ (Fin n)}
    (hU : ∀ q ∈ lens t₁ t₂ (periodizedMovingCone Λ t₀ x₀ w R M), Q.Dominates (U q) M w) :
    Q.IsSpacelike U t₁ t₂ (periodizedMovingCone Λ t₀ x₀ w R M) :=
  .of_forall fun q hq ↦
    (hU q hq).posSemidef_neg_symbol_fderiv_periodizedMovingCone Λ t₀ x₀ R q

/-! ### Local uniqueness -/

/-- The system linearised at a field `U` has admissible coefficients for the weight `φ₊`, if `U` is
`C¹` near the closure of the lens of `φ`, with admissible states there, and periodic on the lens,
and if the time coefficient is bounded below at the states of `U` on the lens. -/
theorem isSymmetricHyperbolicOnLens_linearize {c : ℝ} (hc : 0 < c)
    (hU : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 U (Icc t₁ t₂ ×ˢ univ) q)
    (hUQ : MapsTo U (closure (lens t₁ t₂ φ)) Q.domain)
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, U (q.1, q.2 + ℓ) = U q)
    (hcU : ∀ q ∈ lens t₁ t₂ φ, ∀ ξ : Fin N → ℝ,
      c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ Q.timeCoefficient (U q) *ᵥ ξ) :
    (Q.linearize U).IsSymmetricHyperbolicOnLens Λ t₁ t₂ (fun q ↦ max (φ q) 0) c := by
  have hcoef {G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
      (hG : ContDiffOn ℝ ∞ G Q.domain) (p) (hp : p ∈ closure (lens t₁ t₂ φ)) :
      ContDiffWithinAt ℝ 1 (fun r ↦ G (U r)) (Icc t₁ t₂ ×ˢ univ) p :=
    ((hG.contDiffAt (Q.isOpen_domain.mem_nhds (hUQ hp))).of_le
      (by simp)).comp_contDiffWithinAt p (hU p hp)
  exact
    { lowerBound_pos := hc
      isSymm_A0 := fun p hp ↦ by
        rw [lens_max_zero] at hp
        exact isHermitian_iff_isSymm.1
          (Q.posDef_timeCoefficient _ (hUQ (subset_closure hp))).isHermitian
      isSymm_A := fun j p hp ↦ by
        rw [lens_max_zero] at hp
        exact isHermitian_iff_isSymm.1
          (Q.isHermitian_spaceCoefficient j _ (hUQ (subset_closure hp)))
      lowerBound_le := fun p hp ↦ by
        rw [lens_max_zero] at hp
        exact hcU p hp
      contDiffWithinAt_A0 := by
        rw [lens_max_zero]
        exact hcoef Q.contDiffOn_timeCoefficient
      contDiffWithinAt_A := fun j ↦ by
        rw [lens_max_zero]
        exact hcoef (Q.contDiffOn_spaceCoefficient j)
      continuousWithinAt_B := fun _ _ ↦ by
        simpa only [linearize_B] using continuousWithinAt_const
      periodic_A0 := fun ℓ hℓ p hp ↦ by
        rw [lens_max_zero] at hp
        rw [linearize_A0, linearize_A0, hper ℓ hℓ p hp]
      periodic_A := fun j ℓ hℓ p hp ↦ by
        rw [lens_max_zero] at hp
        rw [linearize_A, linearize_A, hper ℓ hℓ p hp]
      periodic_B := fun _ _ _ _ ↦ by rw [linearize_B, linearize_B] }

variable {O : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}

/-- A relatively open subset of the slab containing the closure of a lens is a neighbourhood within
the slab of each point of that closure. -/
private theorem mem_nhdsWithin_of_closure_lens_subset
    (hO : ∃ V, IsOpen V ∧ O = V ∩ Icc t₁ t₂ ×ˢ univ) (hLO : closure (lens t₁ t₂ φ) ⊆ O)
    (p) (hp : p ∈ closure (lens t₁ t₂ φ)) : O ∈ 𝓝[Icc t₁ t₂ ×ˢ univ] p := by
  obtain ⟨V, hV, rfl⟩ := hO
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (hLO hp).1)) self_mem_nhdsWithin

/-- The difference of two classical solutions solves the system linearised at the first one, up to
an error bounded by the difference. -/
private theorem exists_norm_apply_linearize_sub_le (hφ : IsLensFunction Λ t₁ t₂ φ) (h : t₁ < t₂)
    (hnhds : ∀ p ∈ closure (lens t₁ t₂ φ), O ∈ 𝓝[Icc t₁ t₂ ×ˢ univ] p)
    (hLO : closure (lens t₁ t₂ φ) ⊆ O)
    (h₁ : Q.IsClassicalSolution O U₁) (h₂ : Q.IsClassicalSolution O U₂)
    (hC₁ : ∀ p ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 U₁ (Icc t₁ t₂ ×ˢ univ) p)
    (hC₂ : ∀ p ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 U₂ (Icc t₁ t₂ ×ˢ univ) p)
    (hper₂ : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, U₂ (q.1, q.2 + ℓ) = U₂ q)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKQ : K ⊆ Q.domain)
    (hm₁ : MapsTo U₁ (lens t₁ t₂ φ) K) (hm₂ : MapsTo U₂ (lens t₁ t₂ φ) K) :
    ∃ C, ∀ p ∈ lens t₁ t₂ φ, p.1 ∈ Ioo t₁ t₂ →
      ‖WithLp.toLp 2 ((Q.linearize U₁).apply (fun t x ↦ (U₁ (t, x) - U₂ (t, x)).ofLp) p.1 p.2)‖ ≤
        C * ‖WithLp.toLp 2 (U₁ (p.1, p.2) - U₂ (p.1, p.2)).ofLp‖ := by
  obtain ⟨L, -, hL⟩ := hφ.exists_norm_fderivWithin_le h hC₂ hper₂
  obtain ⟨C, -, hdiff⟩ := Q.exists_norm_principalPart_sub_le hK hKQ L
  refine ⟨C, fun p hp hpt ↦ ?_⟩
  have hslab : Icc t₁ t₂ ×ˢ univ ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds hpt.1 hpt.2) univ_mem
  have hpL := subset_closure hp
  have hOp : O ∈ 𝓝 p := by simpa only [nhdsWithin_eq_nhds.2 hslab] using hnhds p hpL
  have hd : DifferentiableAt ℝ (fun r ↦ U₁ r - U₂ r) p :=
    (((hC₁ p hpL).sub (hC₂ p hpL)).contDiffAt hslab).differentiableAt one_ne_zero
  have hb := hdiff h₁ h₂ p (hLO hpL) (hm₁ hp) (hm₂ hp)
    (by simpa only [fderivWithin_of_mem_nhds hOp, fderivWithin_of_mem_nhds hslab] using hL p hp)
  rw [fderivWithin_of_mem_nhds hOp] at hb
  rw [Q.apply_linearize (U := U₁) (t := p.1) (x := p.2) hd]
  exact hb

/-- **Local uniqueness on a lens.** Let `φ` be a lens function on `[t₁, t₂] × ℝⁿ` for a discrete
group `Λ` of periods. Let `U₁` and `U₂` be classical solutions of a quasilinear symmetric hyperbolic
system on a relatively open subset `O` of the slab containing the closure of the lens `{φ > 0}`,
both `Λ`-periodic on the lens, and let `φ` be spacelike for `U₁`. If `U₁ = U₂` on the base
`{φ(t₁, ·) > 0}` of the lens, then `U₁ = U₂` on the lens. -/
theorem eqOn_lens [DiscreteTopology Λ] (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hO : ∃ V, IsOpen V ∧ O = V ∩ Icc t₁ t₂ ×ˢ univ) (hLO : closure (lens t₁ t₂ φ) ⊆ O)
    (h₁ : Q.IsClassicalSolution O U₁) (h₂ : Q.IsClassicalSolution O U₂)
    (hper₁ : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, U₁ (q.1, q.2 + ℓ) = U₁ q)
    (hper₂ : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, U₂ (q.1, q.2 + ℓ) = U₂ q)
    (hsp : Q.IsSpacelike U₁ t₁ t₂ φ) (hbase : ∀ x, 0 < φ (t₁, x) → U₁ (t₁, x) = U₂ (t₁, x)) :
    EqOn U₁ U₂ (lens t₁ t₂ φ) := by
  intro q hq
  rcases le_or_gt t₂ t₁ with h | h
  · have hq1 : q.1 = t₁ := le_antisymm (hq.1.2.trans h) hq.1.1
    obtain ⟨t, x⟩ := q
    obtain rfl : t = t₁ := hq1
    exact hbase x hq.2
  -- Both solutions are `C¹` within the slab at the points of the closure of the lens.
  have hnhds := mem_nhdsWithin_of_closure_lens_subset hO hLO
  have hC₁ (p) (hp : p ∈ closure (lens t₁ t₂ φ)) :=
    (h₁.contDiffOn_state p (hLO hp)).mono_of_mem_nhdsWithin (hnhds p hp)
  have hC₂ (p) (hp : p ∈ closure (lens t₁ t₂ φ)) :=
    (h₂.contDiffOn_state p (hLO hp)).mono_of_mem_nhdsWithin (hnhds p hp)
  -- On the lens the solutions take values in a compact set of admissible states.
  obtain ⟨K₁, hK₁U, hK₁, hm₁⟩ :=
    hφ.exists_isCompact_mapsTo (h₁.contDiffOn_state.continuousOn.mono hLO) hper₁
  obtain ⟨K₂, hK₂U, hK₂, hm₂⟩ :=
    hφ.exists_isCompact_mapsTo (h₂.contDiffOn_state.continuousOn.mono hLO) hper₂
  have hK₁Q : K₁ ⊆ Q.domain := hK₁U.trans (h₁.mapsTo_state.mono_left hLO).image_subset
  have hK₂Q : K₂ ⊆ Q.domain := hK₂U.trans (h₂.mapsTo_state.mono_left hLO).image_subset
  obtain ⟨c, hc, hcK⟩ := Q.exists_forall_mul_dotProduct_self_le_of_isCompact hK₁ hK₁Q
  obtain ⟨C, hdiff⟩ := exists_norm_apply_linearize_sub_le hφ h hnhds hLO h₁ h₂ hC₁ hC₂ hper₂
    (hK₁.union hK₂) (union_subset hK₁Q hK₂Q) (hm₁.mono_right subset_union_left)
    (hm₂.mono_right subset_union_right)
  have hS := isSymmetricHyperbolicOnLens_linearize hc hC₁ (h₁.mapsTo_state.mono_left hLO) hper₁
    fun p hp ↦ hcK _ (hm₁ hp)
  -- The difference solves the linearised system up to an error bounded by the difference.
  have hW0 := hS.eq_zero_of_eq_zero_base (W := fun t x ↦ (U₁ (t, x) - U₂ (t, x)).ofLp)
    hφ.max_zero (fun _ _ _ ↦ le_max_right _ _) (hsp.isCharacteristicMonotone_linearize hφ)
    (by
      rw [lens_max_zero]
      exact fun p hp ↦ PiLp.contDiff_ofLp.comp_contDiffWithinAt ((hC₁ p hp).sub (hC₂ p hp)))
    (by
      rw [lens_max_zero]
      intro ℓ hℓ p hp
      rw [hper₁ ℓ hℓ p hp, hper₂ ℓ hℓ p hp])
    (by rw [lens_max_zero]; exact hdiff)
    (fun x hx ↦ by rw [hbase x (by simpa using hx), sub_self, WithLp.ofLp_zero])
    q (by rwa [lens_max_zero])
  exact sub_eq_zero.1 (WithLp.ofLp_injective 2 hW0)

/-- **Local uniqueness on a periodised moving cone.** Two classical solutions near the closure of
the lens of the periodised moving cone of speed `M` and velocity `w`, periodic there, agree on it if
they agree on its base, as soon as the round cone `(M, w)` dominates the system at the values of the
first solution on the lens. -/
theorem eqOn_lens_periodizedMovingCone [DiscreteTopology Λ] {M R t₀ : ℝ}
    {w x₀ : EuclideanSpace ℝ (Fin n)} (hO : ∃ V, IsOpen V ∧ O = V ∩ Icc t₁ t₂ ×ˢ univ)
    (hLO : closure (lens t₁ t₂ (periodizedMovingCone Λ t₀ x₀ w R M)) ⊆ O)
    (h₁ : Q.IsClassicalSolution O U₁) (h₂ : Q.IsClassicalSolution O U₂)
    (hper₁ : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ (periodizedMovingCone Λ t₀ x₀ w R M),
      U₁ (q.1, q.2 + ℓ) = U₁ q)
    (hper₂ : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ (periodizedMovingCone Λ t₀ x₀ w R M),
      U₂ (q.1, q.2 + ℓ) = U₂ q)
    (hdom : ∀ q ∈ lens t₁ t₂ (periodizedMovingCone Λ t₀ x₀ w R M), Q.Dominates (U₁ q) M w)
    (hbase : ∀ x, 0 < periodizedMovingCone Λ t₀ x₀ w R M (t₁, x) → U₁ (t₁, x) = U₂ (t₁, x)) :
    EqOn U₁ U₂ (lens t₁ t₂ (periodizedMovingCone Λ t₀ x₀ w R M)) :=
  eqOn_lens (isLensFunction_periodizedMovingCone Λ t₀ x₀ w R M t₁ t₂) hO hLO h₁ h₂ hper₁ hper₂
    (isSpacelike_periodizedMovingCone hdom) hbase

end QuasilinearSystem

end TauCeti
