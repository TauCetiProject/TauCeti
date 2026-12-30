/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Galilean
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The barotropic compressible Euler equations

For a barotropic pressure law `p(ρ)` the Euler equations of a density `ρ` and a velocity `v` on
the Galilean spacetime `ℝ × ℝⁿ` are, with `B = ∂ₜ + v · ∇` the material derivative,

    Bρ = −ρ div v,        ⟪Bv, w⟫ = −ρ⁻¹ ∂_w (p(ρ))  for every `w`.

A classical solution on a set `D` of spacetime is a `C¹` field `U = (ρ, v)` on `D` with admissible
densities satisfying these equations on `D`, all derivatives being taken within `D`.

The barotropic solutions are the solutions of constant entropy of the full system: `(ρ, v)` is a
solution for `p` exactly when `(ρ, v, s₀)` is a solution of the full system for the law
`P(ρ, s) = p(ρ)`. Conversely, let a field `(ρ, v, s)` have `s = s₀` on `D` and densities in an
open interval `J` such that every `(ρ, s₀)`, `ρ ∈ J`, is admissible for an equation of state `P`.
Then it is a solution of the full system for `P` exactly when `(ρ, v)` is a barotropic solution for
the slice `ρ ↦ P(ρ, s₀)` on `J`. The conservative form, Galilean invariance and the explicit
solutions follow from those of the full system.

## Main declarations

* `TauCeti.CompressibleEuler.withZeroEntropy`: the inclusion `(ρ, v) ↦ (ρ, v, 0)` of the barotropic
  states in the states of the full system.
* `TauCeti.CompressibleEuler.dropEntropy`: the projection `(ρ, v, s) ↦ (ρ, v)`, its left inverse.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.IsSolution`: classical solutions of the
  barotropic system.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.isSolution_toEquationOfState_iff` and
  `TauCeti.CompressibleEuler.EquationOfState.isSolution_entropySlice_iff`: barotropic solutions
  are the solutions of constant entropy of the full system.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.isSolution_iff_conservative`: for `C¹`
  fields with admissible densities, the equivalence with the conservation laws
  `∂ₜ ρ + div (ρ v) = 0` and `∂ₜ (ρ vʷ) + div (ρ vʷ v) + ∂_w (p(ρ)) = 0`, with `vʷ = ⟪v, w⟫`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.isSolution_galilean_iff`: Galilean
  invariance.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.isSolution_const` and
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.isSolution_expandingFlow`: constant states
  and the expanding flow.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*,
equations (1.4) and (1.10), and Leonardo Abbrescia and Jared Speck,
*The emergence of the singular boundary from the crease in 3D compressible Euler flow*,
equations (1.1)–(1.2).
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ} {D D' : Set (ℝ × EuclideanSpace ℝ (Fin n))}

/-- The inclusion `(ρ, v) ↦ (ρ, v, 0)` of the barotropic states in the states of the full
system. -/
noncomputable def withZeroEntropy (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).prod
    ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).prod 0)

/-- The formula for the inclusion of the barotropic states. -/
@[simp]
theorem withZeroEntropy_apply (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    withZeroEntropy n Y = (Y.1, Y.2, 0) := (rfl)

/-- The projection `(ρ, v, s) ↦ (ρ, v)` of the states of the full system to the barotropic states,
which drops the entropy. -/
noncomputable def dropEntropy (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n) × ℝ)))

/-- The formula for the projection to the barotropic states. -/
@[simp]
theorem dropEntropy_apply (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    dropEntropy n Y = (Y.1, Y.2.1) := (rfl)

/-- Dropping the entropy is a left inverse of the inclusion of the barotropic states. -/
theorem leftInverse_dropEntropy_withZeroEntropy :
    Function.LeftInverse (dropEntropy n) (withZeroEntropy n) := fun Y ↦ by
  rw [withZeroEntropy_apply, dropEntropy_apply]

/-- The inclusion of the barotropic states is injective. -/
theorem withZeroEntropy_injective : Function.Injective (withZeroEntropy n) :=
  leftInverse_dropEntropy_withZeroEntropy.injective

/-- The derivative of the field `(ρ, v, s₀)` of constant entropy is that of `(ρ, v)`, with zero
entropy component. -/
theorem fderivWithin_prodMk_const_eq_withZeroEntropy_comp
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) (s₀ : ℝ) :
    fderivWithin ℝ (fun r ↦ ((U r).1, (U r).2, s₀)) D q =
      (withZeroEntropy n).comp (fderivWithin ℝ U D q) :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [fderivWithin_prodMk_const_apply hq hU, ContinuousLinearMap.comp_apply,
      withZeroEntropy_apply]

namespace BarotropicEquationOfState

/-- A classical solution of the barotropic compressible Euler system on a spacetime set `D` for
the barotropic law `e`. The field `U = (ρ, v)` is `C¹` on `D` with admissible densities, and with
`B = ∂ₜ + v · ∇` the material derivative, `Bρ = −ρ div v` and `⟪Bv, w⟫ = −ρ⁻¹ ∂_w (p(ρ))` for
every spatial vector `w`. All derivatives are taken within `D`; the material derivative of `U` at
`q` is its derivative within `D` applied to `(1, v(q))`. -/
structure IsSolution (e : BarotropicEquationOfState) (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)) : Prop where
  /-- At each point of `D` its tangent cone spans spacetime, so derivatives within `D` are
  unique. -/
  uniqueDiffOn : UniqueDiffOn ℝ D
  /-- The density and velocity are continuously differentiable on `D`. -/
  contDiffOn : ContDiffOn ℝ 1 U D
  /-- The densities of the field are admissible. -/
  mem_domain : ∀ q ∈ D, (U q).1 ∈ e.domain
  /-- Conservation of mass in material form, `Bρ = −ρ div v`. -/
  mass : ∀ q ∈ D, (fderivWithin ℝ U D q (1, (U q).2)).1 =
    -(U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2 i
  /-- Conservation of momentum in material form, `⟪Bv, w⟫ = −ρ⁻¹ ∂_w (p(ρ))`. -/
  momentum : ∀ q ∈ D, ∀ w : EuclideanSpace ℝ (Fin n),
    ⟪(fderivWithin ℝ U D q (1, (U q).2)).2, w⟫ =
      -((U q).1)⁻¹ * fderivWithin ℝ (fun r ↦ e.pressure (U r).1) D q (0, w)

variable {e : BarotropicEquationOfState}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}

/-- **Barotropic solutions are full solutions of constant entropy.** For a barotropic law `p` and
a constant `s₀`, the field `(ρ, v, s₀)` is a classical solution of the full Euler system for the
law `P(ρ, s) = p(ρ)` exactly when `(ρ, v)` is a classical solution of the barotropic system. -/
theorem isSolution_toEquationOfState_iff (s₀ : ℝ) :
    e.toEquationOfState.IsSolution D (fun q ↦ ((U q).1, (U q).2, s₀)) ↔ e.IsSolution D U := by
  constructor
  · intro h
    have hU : ContDiffOn ℝ 1 U D := h.contDiffOn.fst.prodMk h.contDiffOn.snd.fst
    have hd (q) (hq : q ∈ D) := fderivWithin_prodMk_const_apply (h.uniqueDiffOn q hq)
      (hU.differentiableOn one_ne_zero q hq) s₀
    refine ⟨h.uniqueDiffOn, hU, fun q hq ↦ by simpa using h.mem_domain q hq,
      fun q hq ↦ ?_, fun q hq w ↦ ?_⟩
    · simpa only [hd q hq] using h.mass q hq
    · simpa only [hd q hq, toEquationOfState_pressure] using h.momentum q hq w
  · intro h
    have hd (q) (hq : q ∈ D) := fderivWithin_prodMk_const_apply (h.uniqueDiffOn q hq)
      (h.contDiffOn.differentiableOn one_ne_zero q hq) s₀
    refine ⟨h.uniqueDiffOn, h.contDiffOn.fst.prodMk (h.contDiffOn.snd.prodMk contDiffOn_const),
      fun q hq ↦ by simpa using h.mem_domain q hq, fun q hq ↦ ?_, fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
    · simpa only [hd q hq] using h.mass q hq
    · simpa only [hd q hq, toEquationOfState_pressure] using h.momentum q hq w
    · simp only [hd q hq]

/-- The density of a classical barotropic solution is positive. -/
theorem IsSolution.density_pos (h : e.IsSolution D U) {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ D) : 0 < (U q).1 :=
  e.domain_subset (h.mem_domain q hq)

/-- The pressure along a classical barotropic solution is `C¹`. -/
theorem IsSolution.contDiffOn_pressure (h : e.IsSolution D U) :
    ContDiffOn ℝ 1 (fun r ↦ e.pressure (U r).1) D :=
  (e.contDiffOn_pressure.of_le (by simp)).comp h.contDiffOn.fst h.mem_domain

/-- A classical barotropic solution restricts to one on every subset of unique
differentiability. -/
theorem IsSolution.mono (h : e.IsSolution D U) (hD' : UniqueDiffOn ℝ D') (hsub : D' ⊆ D) :
    e.IsSolution D' U :=
  (isSolution_toEquationOfState_iff 0).1 (((isSolution_toEquationOfState_iff 0).2 h).mono hD' hsub)

/-- Two fields agreeing on `D` are classical barotropic solutions on `D` together. -/
theorem isSolution_congr {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    (hEq : EqOn U' U D) : e.IsSolution D U' ↔ e.IsSolution D U := by
  rw [← isSolution_toEquationOfState_iff 0, ← isSolution_toEquationOfState_iff (U := U) 0]
  exact EquationOfState.isSolution_congr fun q hq ↦ by simp only [hEq hq]

/-- A field agreeing on `D` with a classical barotropic solution on `D` is one. -/
theorem IsSolution.congr {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    (h : e.IsSolution D U) (hEq : EqOn U' U D) : e.IsSolution D U' :=
  (isSolution_congr hEq).2 h

/-- The translate `q ↦ U (q - a)` of a classical barotropic solution on `D` by a spacetime vector
`a` is one on `a +ᵥ D`. Spatial translates by the elements of a period lattice are the case
`a = (0, λ)`. -/
theorem IsSolution.comp_sub (h : e.IsSolution D U) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsSolution (a +ᵥ D) (fun q ↦ U (q - a)) :=
  (isSolution_toEquationOfState_iff 0).1
    (((isSolution_toEquationOfState_iff 0).2 h).comp_sub a)

/-- A constant state with admissible density is a classical barotropic solution on every set of
unique differentiability. -/
theorem isSolution_const (hD : UniqueDiffOn ℝ D) {ρ : ℝ} (v : EuclideanSpace ℝ (Fin n))
    (hρ : ρ ∈ e.domain) : e.IsSolution D (fun _ ↦ (ρ, v)) :=
  (isSolution_toEquationOfState_iff 0).1
    (EquationOfState.isSolution_const hD v (by simpa using hρ))

/-- **The expanding flow.** For every barotropic law, the field `ρ = ρ₀ (1 + t)⁻ⁿ`,
`v = x / (1 + t)` is a classical solution on every set of unique differentiability on which the
densities are admissible. -/
theorem isSolution_expandingFlow (hD : UniqueDiffOn ℝ D) {ρ₀ : ℝ}
    (hmem : ∀ q ∈ D, ρ₀ / (1 + q.1) ^ n ∈ e.domain) :
    e.IsSolution D (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2)) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨hD, contDiffOn_empty, by simp, by simp, by simp⟩
  rcases eq_or_ne n 0 with rfl | hn
  · -- In dimension zero the field is constant.
    exact (isSolution_const hD 0 (by simpa using hmem q₀ hq₀)).congr
      fun q _ ↦ Prod.ext (by simp) (Subsingleton.elim _ _)
  -- The admissible densities are positive, so `1 + t ≠ 0`.
  have ht (q) (hq : q ∈ D) : 1 + q.1 ≠ 0 := fun h ↦ by
    simpa [h, hn] using e.domain_subset (hmem q hq)
  exact (isSolution_toEquationOfState_iff 0).1
    (EquationOfState.isSolution_expandingFlow hD ht fun q hq ↦ by simpa using hmem q hq)

/-- **Conservative form of the barotropic Euler system.** A `C¹` field `(ρ, v)` with admissible
densities on a set of unique differentiability is a classical solution exactly when it satisfies
the conservation laws of mass and momentum: `∂ₜ ρ + div (ρ v) = 0` and
`∂ₜ (ρ vʷ) + div (ρ vʷ v) + ∂_w (p(ρ)) = 0` for every spatial vector `w`, where `vʷ = ⟪v, w⟫`. -/
theorem isSolution_iff_conservative (hD : UniqueDiffOn ℝ D) (hU : ContDiffOn ℝ 1 U D)
    (hmem : ∀ q ∈ D, (U q).1 ∈ e.domain) :
    e.IsSolution D U ↔ ∀ q ∈ D,
      fderivWithin ℝ (fun r ↦ (U r).1) D q (1, 0) +
          ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2 j) D q
            (0, EuclideanSpace.single j 1) = 0 ∧
        ∀ w : EuclideanSpace ℝ (Fin n),
          fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2, w⟫) D q (1, 0) +
            ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2, w⟫ * (U r).2 j) D q
              (0, EuclideanSpace.single j 1) +
            fderivWithin ℝ (fun r ↦ e.pressure (U r).1) D q (0, w) = 0 := by
  rw [← isSolution_toEquationOfState_iff 0, EquationOfState.isSolution_iff_conservative hD
    (hU.fst.prodMk (hU.snd.prodMk contDiffOn_const)) fun q hq ↦ by simpa using hmem q hq]
  simp

/-- **Galilean invariance of the barotropic Euler system.** For the Galilean transformation
`φ (t, x) = (t + a₀, R x + t w + a')`, the field `(ρ ∘ φ⁻¹, (R v + w) ∘ φ⁻¹)` is a classical
barotropic solution on `φ(D)` exactly when `(ρ, v)` is one on `D`. -/
theorem isSolution_galilean_iff
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsSolution (galileanEquiv R w a '' D) (fun q ↦
      ((U ((galileanEquiv R w a).symm q)).1, R (U ((galileanEquiv R w a).symm q)).2 + w)) ↔
      e.IsSolution D U := by
  rw [← isSolution_toEquationOfState_iff 0, ← isSolution_toEquationOfState_iff (U := U) 0]
  exact EquationOfState.isSolution_galilean_iff (U := fun q ↦ ((U q).1, (U q).2, 0)) R w a

/-- The Galilean transform of a classical barotropic solution on `D` is a classical barotropic
solution on the image of `D`. -/
theorem IsSolution.galilean (h : e.IsSolution D U)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsSolution (galileanEquiv R w a '' D) (fun q ↦
      ((U ((galileanEquiv R w a).symm q)).1, R (U ((galileanEquiv R w a).symm q)).2 + w)) :=
  (isSolution_galilean_iff R w a).2 h

end BarotropicEquationOfState

namespace EquationOfState

variable {e : EquationOfState}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- **The constant-entropy reduction.** Let `(ρ, v, s)` have constant entropy `s = s₀` on `D`, and
let `J` be an open interval containing the densities of the field on `D`, with every `(ρ, s₀)`,
`ρ ∈ J`, admissible for the equation of state `P`. Then `(ρ, v)` is a classical solution of the
barotropic system for the law `ρ ↦ P(ρ, s₀)` on `J` exactly when `(ρ, v, s)` is a classical
solution of the full system for `P`. -/
theorem isSolution_entropySlice_iff {s₀ : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hord : J.OrdConnected)
    (hsub : J ×ˢ {s₀} ⊆ e.domain) (hs : ∀ q ∈ D, (U q).2.2 = s₀) (hρ : ∀ q ∈ D, (U q).1 ∈ J) :
    (e.entropySlice s₀ J hJ hord hsub).IsSolution D (fun q ↦ ((U q).1, (U q).2.1)) ↔
      e.IsSolution D U := by
  have hEq : EqOn (fun q ↦ ((U q).1, (U q).2.1, s₀)) U D := fun q hq ↦ by simp only [← hs q hq]
  rw [← BarotropicEquationOfState.isSolution_toEquationOfState_iff s₀, isSolution_congr hEq]
  have hP (q) (hq : q ∈ D) : (e.entropySlice s₀ J hJ hord hsub).toEquationOfState.pressure
      ((U q).1, (U q).2.2) = e.pressure ((U q).1, (U q).2.2) := by
    simp [hs q hq, hρ q hq]
  exact ⟨fun h ↦ h.of_pressure_eq (fun q hq ↦ hsub ⟨hρ q hq, hs q hq⟩) fun q hq ↦ (hP q hq).symm,
    fun h ↦ h.of_pressure_eq (fun q hq ↦ by simpa using hρ q hq) hP⟩

end EquationOfState

end TauCeti.CompressibleEuler
