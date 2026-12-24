/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.OptimalControl.Basic
import TauCeti.Analysis.ODE.Caratheodory.Adjoint
import TauCeti.MeasureTheory.Integral.CompactControl

/-!
# The costate of a control problem

Along an admissible pair `(α, y)` from `(t, x)`, the *costate* is the curve of covectors
`p : ℝ → (ℝⁿ →L[ℝ] ℝ)`, continuous on `[t, T]`, that solves the adjoint equation

`p s = Dg(y T) + ∫ r in s..T, (p r ∘ ∂ₓf(y r, α r) + ∂ₓL(y r, α r))`

for `s ∈ [t, T]`, that is `p' = -p ∘ ∂ₓf(y, α) - ∂ₓL(y, α)` with `p T = Dg(y T)`. It is the
multiplier of Pontryagin's maximum principle, which asserts that an optimal control minimizes
`u ↦ p s (f(y s, u)) + L(y s, u)` at almost every time.

When `U` is compact and the state derivatives `(x, u) ↦ ∂ₓf(x, u)` and `(x, u) ↦ ∂ₓL(x, u)` are
continuous on `ℝⁿ × U`, the coefficients of the adjoint equation are bounded along the pair,
since `(y r, α r)` stays in a compact subset of `ℝⁿ × U`. So the equation is a linear equation
with integrable coefficients, and the costate exists, is unique and satisfies
`p' = -p ∘ ∂ₓf(y, α) - ∂ₓL(y, α)` at almost every time
(`TauCeti.Analysis.ODE.Caratheodory.Adjoint`). No derivative of `f`, `L` or `g` needs to exist
for these statements: only the continuity of the functions `fderiv` is used.

The duality identity relates the costate to the variational equation `ξ' = ∂ₓf(y, α) ξ` started
at a time `s`: `p s (ξ s) = Dg(y T) (ξ T) + ∫ r in s..T, ∂ₓL(y r, α r) (ξ r)`. The right side is the
first-order change of the cost when the trajectory is perturbed by `ξ` from time `s` on, so this
identity turns the first-order change of the cost under a needle variation into
`p s (f(y s, u) - f(y s, α s)) + L(y s, u) - L(y s, α s)`.

## Main definitions

* `TauCeti.ControlProblem.IsCostate`: a costate along `(α, y)` from the initial time `t`.

## Main results

* `TauCeti.ControlProblem.IsAdmissiblePair.exists_isCostate`: a costate exists.
* `TauCeti.ControlProblem.IsCostate.eqOn`: two costates agree on `[t, T]`.
* `TauCeti.ControlProblem.IsCostate.absolutelyContinuousOnInterval` and
  `TauCeti.ControlProblem.IsCostate.ae_hasDerivAt`: a costate is absolutely continuous on `[t, T]`
  and has derivative `-p r ∘ ∂ₓf(y r, α r) - ∂ₓL(y r, α r)` at almost every time.
* `TauCeti.ControlProblem.IsCostate.of_absolutelyContinuousOnInterval`: conversely, an absolutely
  continuous curve with `p T = Dg(y T)` and this derivative almost everywhere is a costate.
* `TauCeti.ControlProblem.IsCostate.apply_eq_add_integral`: the duality identity with the
  variational equation.

## References

* L. C. Evans, *An Introduction to Mathematical Optimal Control Theory*, Version 0.2, lecture
  notes, University of California, Berkeley, §4.3 (the costate equation (ADJ), Theorem 4.3) and
  Appendix,
  Lemma A.3 and §A.4.
* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §4.2.
-/

public section

open MeasureTheory Set Function

namespace TauCeti.ControlProblem

variable {n m : ℕ} (P : ControlProblem n m)

/-- A costate along a control `α` and a trajectory `y` from the initial time `t`: a curve of
covectors `p`, continuous on `[t, T]`, solving the adjoint equation
`p s = Dg(y T) + ∫ r in s..T, (p r ∘ ∂ₓf(y r, α r) + ∂ₓL(y r, α r))` for every `s ∈ [t, T]`. -/
structure IsCostate (t : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : Prop where
  continuousOn : ContinuousOn p (Icc t P.T)
  eq_integral : ∀ s ∈ Icc t P.T, p s = fderiv ℝ P.g (y P.T) +
    ∫ r in s..P.T, (p r ∘L fderiv ℝ (fun z ↦ P.f z (α r)) (y r) +
      fderiv ℝ (fun z ↦ P.L z (α r)) (y r))

variable {P} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin m)}
  {y : ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

namespace IsAdmissiblePair

/-- If `U` is compact and `(x, u) ↦ ∂ₓf(x, u)` is continuous on `ℝⁿ × U`, the state derivative
`r ↦ ∂ₓf(y r, α r)` of the dynamics along an admissible pair is integrable on `[t, T]`. -/
theorem integrableOn_fderiv_f (hU : IsCompact P.U)
    (hfx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.f z u) z) (univ ×ˢ P.U))
    (h : P.IsAdmissiblePair t x α y) :
    IntegrableOn (fun r ↦ fderiv ℝ (fun z ↦ P.f z (α r)) (y r)) (Icc t P.T) :=
  integrableOn_Icc_apply_apply hU hfx h.measurable h.mem h.continuousOn

/-- If `U` is compact and `(x, u) ↦ ∂ₓL(x, u)` is continuous on `ℝⁿ × U`, the state derivative
`r ↦ ∂ₓL(y r, α r)` of the running cost along an admissible pair is integrable on `[t, T]`. -/
theorem integrableOn_fderiv_L (hU : IsCompact P.U)
    (hLx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.L z u) z) (univ ×ˢ P.U))
    (h : P.IsAdmissiblePair t x α y) :
    IntegrableOn (fun r ↦ fderiv ℝ (fun z ↦ P.L z (α r)) (y r)) (Icc t P.T) :=
  integrableOn_Icc_apply_apply hU hLx h.measurable h.mem h.continuousOn

/-- **Existence of the costate.** If `U` is compact and the state derivatives
`(x, u) ↦ ∂ₓf(x, u)` and `(x, u) ↦ ∂ₓL(x, u)` are continuous on `ℝⁿ × U`, every admissible pair
from `(t, x)` has a costate. -/
theorem exists_isCostate (hU : IsCompact P.U)
    (hfx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.f z u) z) (univ ×ˢ P.U))
    (hLx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.L z u) z) (univ ×ˢ P.U))
    (h : P.IsAdmissiblePair t x α y) : ∃ p, P.IsCostate t α y p := by
  obtain ⟨p, hpc, hp⟩ := exists_continuousOn_forall_mem_Icc_eq_add_integral_comp_add
    (h.integrableOn_fderiv_f hU hfx) (h.integrableOn_fderiv_L hU hLx) (fderiv ℝ P.g (y P.T))
  exact ⟨p, hpc, hp⟩

end IsAdmissiblePair

namespace IsCostate

/-- A costate from the initial time `t` is a costate from every later initial time `s`. -/
theorem restrict (hp : P.IsCostate t α y p) {s : ℝ} (hts : t ≤ s) : P.IsCostate s α y p where
  continuousOn := hp.continuousOn.mono (Icc_subset_Icc_left hts)
  eq_integral r hr := hp.eq_integral r (Icc_subset_Icc_left hts hr)

/-- A costate takes the value `Dg(y T)` at the terminal time. -/
theorem apply_terminal (hp : P.IsCostate t α y p) (ht : t ≤ P.T) :
    p P.T = fderiv ℝ P.g (y P.T) := by
  simpa using hp.eq_integral P.T ⟨ht, le_rfl⟩

/-- **Uniqueness of the costate.** If `U` is compact and the state derivatives
`(x, u) ↦ ∂ₓf(x, u)` and `(x, u) ↦ ∂ₓL(x, u)` are continuous on `ℝⁿ × U`, two costates along an
admissible pair from `(t, x)` agree on `[t, T]`. -/
theorem eqOn (hU : IsCompact P.U)
    (hfx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.f z u) z) (univ ×ˢ P.U))
    (hLx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.L z u) z) (univ ×ˢ P.U))
    (h : P.IsAdmissiblePair t x α y) {p' : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hp : P.IsCostate t α y p) (hp' : P.IsCostate t α y p') : EqOn p p' (Icc t P.T) :=
  eqOn_of_forall_mem_Icc_eq_add_integral_comp_add (h.integrableOn_fderiv_f hU hfx)
    (h.integrableOn_fderiv_L hU hLx) hp.continuousOn hp'.continuousOn hp.eq_integral
    hp'.eq_integral

/-- A costate along an admissible pair is absolutely continuous on `[t, T]`, if `t ≤ T`, `U` is
compact and the state derivatives `(x, u) ↦ ∂ₓf(x, u)` and `(x, u) ↦ ∂ₓL(x, u)` are continuous on
`ℝⁿ × U`. -/
theorem absolutelyContinuousOnInterval (hU : IsCompact P.U)
    (hfx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.f z u) z) (univ ×ˢ P.U))
    (hLx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.L z u) z) (univ ×ˢ P.U))
    (h : P.IsAdmissiblePair t x α y) (hp : P.IsCostate t α y p) (ht : t ≤ P.T) :
    AbsolutelyContinuousOnInterval p t P.T :=
  absolutelyContinuousOnInterval_of_forall_mem_Icc_eq_add_integral_comp_add ht
    (h.integrableOn_fderiv_f hU hfx) (h.integrableOn_fderiv_L hU hLx) hp.continuousOn
    hp.eq_integral

/-- A costate along an admissible pair satisfies the adjoint equation
`p' = -p ∘ ∂ₓf(y, α) - ∂ₓL(y, α)` at almost every time `r ∈ (t, T)`, if `U` is compact and the
state derivatives `(x, u) ↦ ∂ₓf(x, u)` and `(x, u) ↦ ∂ₓL(x, u)` are continuous on `ℝⁿ × U`. -/
theorem ae_hasDerivAt (hU : IsCompact P.U)
    (hfx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.f z u) z) (univ ×ˢ P.U))
    (hLx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.L z u) z) (univ ×ˢ P.U))
    (h : P.IsAdmissiblePair t x α y) (hp : P.IsCostate t α y p) :
    ∀ᵐ r, r ∈ Ioo t P.T → HasDerivAt p (-(p r ∘L fderiv ℝ (fun z ↦ P.f z (α r)) (y r)) -
      fderiv ℝ (fun z ↦ P.L z (α r)) (y r)) r :=
  ae_hasDerivAt_of_forall_mem_Icc_eq_add_integral_comp_add (h.integrableOn_fderiv_f hU hfx)
    (h.integrableOn_fderiv_L hU hLx) hp.continuousOn hp.eq_integral

/-- **Costates from the differential form of the adjoint equation.** Let `t ≤ T`, `U` be compact
and the state derivatives `(x, u) ↦ ∂ₓf(x, u)` and `(x, u) ↦ ∂ₓL(x, u)` be continuous on
`ℝⁿ × U`. Along an admissible pair from `(t, x)`, a curve of covectors `p`, absolutely continuous
on `[t, T]`, with `p T = Dg(y T)` and `p' = -p ∘ ∂ₓf(y, α) - ∂ₓL(y, α)` at almost every time
`r ∈ (t, T)` is a costate. -/
theorem of_absolutelyContinuousOnInterval (hU : IsCompact P.U)
    (hfx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.f z u) z) (univ ×ˢ P.U))
    (hLx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.L z u) z) (univ ×ˢ P.U))
    (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T) (hp : AbsolutelyContinuousOnInterval p t P.T)
    (hpT : p P.T = fderiv ℝ P.g (y P.T))
    (hd : ∀ᵐ r, r ∈ Ioo t P.T → HasDerivAt p (-(p r ∘L fderiv ℝ (fun z ↦ P.f z (α r)) (y r)) -
      fderiv ℝ (fun z ↦ P.L z (α r)) (y r)) r) :
    P.IsCostate t α y p where
  continuousOn := by simpa [uIcc_of_le ht] using hp.continuousOn
  eq_integral := forall_mem_Icc_eq_add_integral_comp_add_of_absolutelyContinuousOnInterval ht
    (h.integrableOn_fderiv_f hU hfx) (h.integrableOn_fderiv_L hU hLx) hp hpT hd

/-- **The duality identity.** Let `U` be compact and the state derivatives `(x, u) ↦ ∂ₓf(x, u)`
and `(x, u) ↦ ∂ₓL(x, u)` continuous on `ℝⁿ × U`, and let `p` be a costate along an admissible
pair `(α, y)` from `(t, x)`. If `s ∈ [t, T]` and `ξ`, continuous on `[s, T]`, solves the variational
equation `ξ τ = ξ₀ + ∫ r in s..τ, ∂ₓf(y r, α r) (ξ r)` on `[s, T]`, then
`p s ξ₀ = Dg(y T) (ξ T) + ∫ r in s..T, ∂ₓL(y r, α r) (ξ r)`. -/
theorem apply_eq_add_integral (hU : IsCompact P.U)
    (hfx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.f z u) z) (univ ×ˢ P.U))
    (hLx : ContinuousOn (uncurry fun z u ↦ fderiv ℝ (fun z ↦ P.L z u) z) (univ ×ˢ P.U))
    (h : P.IsAdmissiblePair t x α y) (hp : P.IsCostate t α y p) {s : ℝ} (hs : s ∈ Icc t P.T)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {ξ₀ : EuclideanSpace ℝ (Fin n)}
    (hξc : ContinuousOn ξ (Icc s P.T))
    (hξ : ∀ τ ∈ Icc s P.T, ξ τ = ξ₀ + ∫ r in s..τ, fderiv ℝ (fun z ↦ P.f z (α r)) (y r) (ξ r)) :
    p s ξ₀ = fderiv ℝ P.g (y P.T) (ξ P.T) +
      ∫ r in s..P.T, fderiv ℝ (fun z ↦ P.L z (α r)) (y r) (ξ r) := by
  have hsub : Icc s P.T ⊆ Icc t P.T := Icc_subset_Icc_left hs.1
  have hps := hp.restrict hs.1
  exact apply_eq_apply_add_integral_of_forall_mem_Icc_eq_add_integral_comp_add hs.2
    ((h.integrableOn_fderiv_f hU hfx).mono_set hsub)
    ((h.integrableOn_fderiv_L hU hLx).mono_set hsub) hps.continuousOn hps.eq_integral hξc hξ

end IsCostate

end TauCeti.ControlProblem
