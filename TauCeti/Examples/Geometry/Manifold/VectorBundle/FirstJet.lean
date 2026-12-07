/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Checks for first jets on the trivial real line

The first jet `j¹s(x)` of a section of the trivial bundle `ℝ × ℝ → ℝ`
(`TauCeti.FirstJetBundle.jet`) is the pair of the value `s x` and the derivative `s'(x)`, the
latter as the linear map `v ↦ v • s'(x)` (`ContinuousLinearMap.toSpanSingleton ℝ (s'(x))`).
These checks compute it for two parabolas.

* **A first jet remembers more than the value.** For `f(t) = t²`, the first jet at `t = 1` is
  `(1, 2)`, whose derivative coordinate is nonzero although the value of `f` there is that of
  the constant section `1`, with jet `(1, 0)`.
* **A first jet forgets the second derivative.** For `g(t) = t² + (t - 1)²`, the first jet at
  `t = 1` is also `(1, 2)`, so `j¹f(1) = j¹g(1)`. But `f''(1) = 2` and `g''(1) = 4`, so the
  second jets `j²f(1)` and `j²g(1)` in the jet bundle `TauCeti.JetBundle` of order `2` differ:
  equality of first jets must not identify second jets.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.16–12.17.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.FirstJetExample

/-- The derivative of `t ↦ t² + (t - 1)²` is `t ↦ 4 t - 2`. -/
theorem hasDerivAt_sq_add_sub_one_sq (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 + (t - 1) ^ 2) (4 * t - 2) t := by
  refine ((hasDerivAt_pow 2 t).add (((hasDerivAt_id' t).sub_const 1).pow 2)).congr_deriv ?_
  norm_num
  ring

/-- The first jet of `t ↦ t²` at `1` is `(1, 2)`. -/
theorem jet_sq_one :
    FirstJetBundle.jet 𝓘(ℝ) ℝ (V := Bundle.Trivial ℝ ℝ) (fun t ↦ (t ^ 2 : ℝ)) 1 =
      ((1, ContinuousLinearMap.toSpanSingleton ℝ 2) :
        FirstJetBundle 𝓘(ℝ) ℝ (Bundle.Trivial ℝ ℝ) 1) := by
  refine Prod.ext (by simp) ?_
  rw [FirstJetBundle.jet_trivial_snd, (hasDerivAt_pow 2 (1 : ℝ)).hasFDerivAt.fderiv]
  ext
  norm_num

/-- The first jet of `t ↦ t² + (t - 1)²` at `1` is `(1, 2)`. -/
theorem jet_sq_add_sub_one_sq_one :
    FirstJetBundle.jet 𝓘(ℝ) ℝ (V := Bundle.Trivial ℝ ℝ)
        (fun t ↦ (t ^ 2 + (t - 1) ^ 2 : ℝ)) 1 =
      ((1, ContinuousLinearMap.toSpanSingleton ℝ 2) :
        FirstJetBundle 𝓘(ℝ) ℝ (Bundle.Trivial ℝ ℝ) 1) := by
  refine Prod.ext (by simp) ?_
  rw [FirstJetBundle.jet_trivial_snd, (hasDerivAt_sq_add_sub_one_sq 1).hasFDerivAt.fderiv]
  ext
  norm_num

/-- The second derivative of `t ↦ t²` at `1` is `2`. -/
theorem iteratedDeriv_two_sq_one : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 1 = 2 := by
  simp

/-- The second derivative of `t ↦ t² + (t - 1)²` at `1` is `4`. -/
theorem iteratedDeriv_two_sq_add_sub_one_sq_one :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 + (t - 1) ^ 2) 1 = 4 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext fun t ↦ (hasDerivAt_sq_add_sub_one_sq t).deriv]
  simp

end TauCeti.FirstJetExample

open TauCeti TauCeti.FirstJetExample

/-! ### A first jet remembers more than the value -/

-- The first jet of `t²` at `1` is `(1, 2)`: value `1`, derivative `2`.
example :
    (FirstJetBundle.jet 𝓘(ℝ) ℝ (V := Bundle.Trivial ℝ ℝ) (fun t ↦ (t ^ 2 : ℝ)) 1).1 = 1 ∧
    (FirstJetBundle.jet 𝓘(ℝ) ℝ (V := Bundle.Trivial ℝ ℝ) (fun t ↦ (t ^ 2 : ℝ)) 1).2 1 = 2 := by
  simp [jet_sq_one]

-- The constant section `1` has the same value at `1`, but a different first jet `(1, 0)`.
example : FirstJetBundle.jet 𝓘(ℝ) ℝ (V := Bundle.Trivial ℝ ℝ) (fun t ↦ (t ^ 2 : ℝ)) 1 ≠
    FirstJetBundle.jet 𝓘(ℝ) ℝ (V := Bundle.Trivial ℝ ℝ) (fun _ ↦ (1 : ℝ)) 1 := by
  intro h
  rw [jet_sq_one, FirstJetBundle.jet_trivial_const] at h
  simpa using congr($(congr(Prod.snd $h)) 1)

/-! ### A first jet forgets the second derivative -/

-- The parabolas `t²` and `t² + (t - 1)²` have the same first jet `(1, 2)` at `1`.
example : FirstJetBundle.jet 𝓘(ℝ) ℝ (V := Bundle.Trivial ℝ ℝ) (fun t ↦ (t ^ 2 : ℝ)) 1 =
    FirstJetBundle.jet 𝓘(ℝ) ℝ (V := Bundle.Trivial ℝ ℝ)
      (fun t ↦ (t ^ 2 + (t - 1) ^ 2 : ℝ)) 1 := by
  rw [jet_sq_one, jet_sq_add_sub_one_sq_one]

-- Their second derivatives at `1` are `2` and `4`.
example : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 1 = 2 ∧
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 + (t - 1) ^ 2) 1 = 4 :=
  ⟨iteratedDeriv_two_sq_one, iteratedDeriv_two_sq_add_sub_one_sq_one⟩

-- Hence their second jets differ.
example : JetBundle.jet 𝓘(ℝ) ℝ 2 (V := Bundle.Trivial ℝ ℝ) (fun t ↦ (t ^ 2 : ℝ)) 1 ≠
    JetBundle.jet 𝓘(ℝ) ℝ 2 (V := Bundle.Trivial ℝ ℝ)
      (fun t ↦ (t ^ 2 + (t - 1) ^ 2 : ℝ)) 1 := by
  intro h
  have h₂ := congr($(congr(SymmetricJet.toJets ℝ ℝ ℝ 2 $h)) 2 (fun _ ↦ 1))
  rw [JetBundle.toJets_jet_trivial (by fun_prop), JetBundle.toJets_jet_trivial (by fun_prop)] at h₂
  simp only [Fin.isValue, Fin.val_two] at h₂
  rw [← iteratedDeriv_eq_iteratedFDeriv, ← iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_two_sq_one, iteratedDeriv_two_sq_add_sub_one_sq_one] at h₂
  norm_num at h₂
