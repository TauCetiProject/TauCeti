/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DeterminantSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FrameChange
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.TorusWeight
import TauCeti.Geometry.Manifold.ContMDiff.LineMap

/-!
# The twisted determinant signs of the normal operator of a torus

Let `Λ` be a full lattice in `ℂ`, `C = ℂ ⧸ Λ` the torus, and `D = ∂bar + ν + μ conj` a normal
Cauchy–Riemann operator on the trivial line over `C`, with smooth coefficients `ν μ : C → ℂ`. In
Taubes's count of pseudoholomorphic curves an embedded square-zero torus enters with a label
`(σ, i)` read from the determinant signs of `D` twisted by the four real flat sign lines of `C`,
that is by the sign characters `χ : Λ → ℤ/2`: `σ` is the sign of the untwisted operator and `i` the
number of negative signs among the three nontrivial twists (`TauCeti.twistIndex`). This file
defines these signs and reads `(σ, i)` off them at regular data.

**The twisted operators.** A real linear form `c` lifts the sign character `χ` when
`exp (2π i c ω) = (-1) ^ χ ω` for every `ω ∈ Λ`. Every sign character of a full lattice has such
a lift (`TauCeti.exists_cexp_eq_neg_one_uzpow`): half the dual basis of a basis of `Λ`, weighted by
the values of `χ`. In the phase frame `e_c (z) = exp (2π i c z)` (`TauCeti.phaseKernelEquiv`) the
operator `D` twisted by `χ` is the operator on `C` with coefficients `ν + π i (c 1 + i c i)` and
`μ e_(-2c)`. With the lift `TauCeti.signCharacterLift χ` chosen once for every `χ`, and `0` for the
trivial character, the **twisted determinant sign** `TauCeti.torusTwistSign` is the determinant
sign (`Module.Ray.detLineSign`) of the canonical orientation of the realization of this operator
(`TauCeti.torusCanonicalDetLineOrientation`). For the trivial character it is the sign of `D`
itself (`TauCeti.torusTwistSign_zero`). Two lifts of `χ` give operators that differ by the change
of trivialization by a smooth periodic phase
(`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv_torusLinearPhase`).

**Regular data.** The sign vanishes exactly when the twisted operator is degenerate, that is when
`∂bar v + ν v + μ conj v = 0` has a nonzero `C¹` solution on `ℂ` twisted by `χ`
(`TauCeti.torusTwistSign_eq_zero_iff`). This holds for every lift
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff_of_signTwisted`): by the
Riemann–Roch theorem the realization has index `0`
(`TauCeti.index_torusCauchyRiemannSobolevL_eq_zero`), so it is bijective exactly when it is
injective, and its kernel is the space of twisted `C¹` solutions
(`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`). So at regular data, where the four
twisted operators are nondegenerate, the signs are `±1`, and `(σ, i)` is read off them.

**Independence of the choices.** The sign does not depend on the lift used to define it: for every
lift `c` of `χ` it is the determinant sign of the operator in the phase frame `e_c`
(`TauCeti.torusTwistSign_eq_detLineSign`), since two phase frames differ by a change of
trivialization (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_signTwisted`). Nor does
it depend on the finite bundle atlas of the trivial line on which the Sobolev spaces are built
(`TauCeti.torusTwistSign_eq_of_atlas`,
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas`), nor on the trivialization of
the line: a change of trivialization by a smooth nowhere vanishing `e` changes the coefficients to
`ν + ∂bar e / e` and `μ conj e / e`, and the same change of trivialization relates the twisted
operators, so the twisted signs are unchanged (`TauCeti.torusTwistSign_eq_of_frame`). So the
signs, and with them the label `(σ, i)`, are invariants of the twisted normal operators, at a
fixed exponent `p`.

**Deformations.** If the coefficients move along a segment `ν + t (ν' - ν)`, `μ + t (μ' - μ)`,
`0 ≤ t ≤ 1`, along which the operator twisted by `χ` stays nondegenerate, the twisted sign of `χ`
does not change (`TauCeti.torusTwistSign_eq_of_forall_eq_bot`): in the phase frame of the lift of
`χ` the twisted operators form a segment of normal operators, along which the determinant sign is
constant (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective`). So the
label `(σ, i)` of a torus can only change where one of its twisted operators degenerates.

**Complex-linear operators.** When `μ = 0` the operator is complex linear, and so is each of its
twists. The canonical orientation of a complex-linear operator is its complex orientation, so its
determinant sign is never `-1`
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one`). Hence a torus with
complex-linear normal operator has twist index `0`
(`TauCeti.twistIndex_torusTwistSign_eq_zero`), hence twist label `0`
(`TauCeti.twistLabel_torusTwistSign_eq_zero`), and when its untwisted operator is nondegenerate its
label is `(+, 0)` (`TauCeti.torusTwistSign_zero_eq_one_iff`), with local series `1 / (1 - t)`
(`TauCeti.torusWeightSeries_torusTwistSign_of_complexLinear`) and weight `1` in every multiplicity
(`TauCeti.torusWeight_torusTwistSign_of_complexLinear`).

## Main definitions

* `TauCeti.torusTwistSign`: the determinant sign of the normal operator of a torus twisted by a
  sign character.

## Main results

* `TauCeti.torusTwistSign_eq_zero_iff`: the twisted sign vanishes exactly when the twisted
  operator has a nonzero twisted solution.
* `TauCeti.torusTwistSign_eq_detLineSign`, `TauCeti.torusTwistSign_eq_of_atlas`,
  `TauCeti.torusTwistSign_eq_of_frame`: the twisted signs do not depend on the lift of the sign
  character, on the atlas, nor on the trivialization.
* `TauCeti.torusTwistSign_eq_of_forall_eq_neg`: negating the antilinear coefficient `μ` does not
  change the twisted signs.
* `TauCeti.torusTwistSign_eq_of_forall_eq_bot`: a twisted sign is constant along a segment of
  coefficients whose twisted operators are nondegenerate.
* `TauCeti.twistIndex_torusTwistSign_eq_zero`, `TauCeti.twistLabel_torusTwistSign_eq_zero`: a
  complex-linear normal operator has twist index `0` and twist label `0`.
* `TauCeti.torusWeightSeries_torusTwistSign_of_complexLinear`,
  `TauCeti.torusWeight_torusTwistSign_of_complexLinear`: a complex-linear normal operator with
  positive untwisted sign has label `(+, 0)` and weight `1` in every multiplicity.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005,
  Section 5.2 (the labels of tori and their series).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Complex
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

/-! ### The determinant sign at regular data -/

section Sobolev

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {ν μ : ℂ ⧸ Λ → ℂ}
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [IsZLattice ℝ Λ.toIntSubmodule]

/-- **The determinant sign vanishes exactly at degenerate operators.** Let `c` lift the sign
character `χ`, and let `ν`, `μ` be the coefficients on `ℂ ⧸ Λ` of `∂bar + ν₀ + μ₀ conj` in the
phase frame `e_c`: `ν = ν₀ + π i (c 1 + i c i)` and `μ = μ₀ e_(-2c)` on `ℂ`. For `1 < p < ∞` the
determinant sign of the realization `W^{1,p} → Lᵖ` is `0` exactly when
`∂bar v + ν₀ v + μ₀ conj v = 0` has a nonzero `C¹` solution twisted by `χ`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff_of_signTwisted
    (c : ℂ →L[ℝ] ℝ) {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign = 0 ↔
      signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν₀ μ₀ ≠ ⊥ := by
  rw [Module.Ray.detLineSign_eq_zero_iff, not_iff_comm, ne_eq, not_not]
  -- Both sides say that the kernel of the realization is zero, since its index is `0`.
  have hker : (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥ ↔
      signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν₀ μ₀ = ⊥ := by
    rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
    exact (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hν hμ c hc hν₀ hμ₀ hp).toEquiv
      |>.subsingleton_congr
  rw [← hker]
  exact ⟨bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot A hν hμ hp hp_top,
    fun h ↦ LinearMap.ker_eq_bot.2 h.injective⟩

/-- **The periodic case.** The determinant sign of the realization of `∂bar + ν + μ conj` on
`ℂ ⧸ Λ`, `1 < p < ∞`, is `0` exactly when the operator has a nonzero `C¹` `Λ`-periodic solution
on `ℂ`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign = 0 ↔
      signTwisted ℝ Λ.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ≠ ⊥ :=
  detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff_of_signTwisted A hν hμ 0
    (fun g ↦ by simp) (fun z ↦ by simp) (fun z ↦ by simp [linearPhase_apply]) hp hp_top

/-! ### The twisted determinant signs -/

/-- The **determinant sign of the normal operator of a torus twisted by a sign character** `χ`.
For smooth coefficients `ν μ : ℂ ⧸ Λ → ℂ`, a full lattice `Λ` and `1 < p < ∞`, the operator
`∂bar + ν + μ conj` twisted by `χ` reads, in the phase frame of the lift
`c = TauCeti.signCharacterLift χ`, as the operator on `ℂ ⧸ Λ` with coefficients
`ν + π i (c 1 + i c i)` and `μ e_(-2c)`; this is the determinant sign
(`Module.Ray.detLineSign`) of the canonical orientation of its realization
(`TauCeti.torusCanonicalDetLineOrientation`). It is `0` exactly when the twisted operator is
degenerate (`TauCeti.torusTwistSign_eq_zero_iff`). The pair `(σ, i)` is read off these signs as
`σ = torusTwistSign A hν hμ hp hp_top 0` and
`i = TauCeti.twistIndex (torusTwistSign A hν hμ hp hp_top)`. It is defined through the chosen lift
`TauCeti.signCharacterLift χ`, but every lift gives the same sign
(`TauCeti.torusTwistSign_eq_detLineSign`), and so does every atlas
(`TauCeti.torusTwistSign_eq_of_atlas`). -/
def torusTwistSign (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2) : SignType :=
  (torusCanonicalDetLineOrientation A
    (ν := fun x ↦ ν x + π * I * (signCharacterLift χ 1 + I * signCharacterLift χ I))
    (μ := fun x ↦ μ x * torusLinearPhase Λ (-2 • signCharacterLift χ)
      (cexp_neg_two_smul_signCharacterLift χ) x)
    (hν.add contMDiff_const)
    (contDiff_mul.comp_contMDiff
      (hμ.prodMk_space (contMDiff_torusLinearPhase (cexp_neg_two_smul_signCharacterLift χ))))
    hp hp_top).detLineSign

theorem torusTwistSign_def (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ =
      (torusCanonicalDetLineOrientation A
        (ν := fun x ↦ ν x + π * I * (signCharacterLift χ 1 + I * signCharacterLift χ I))
        (μ := fun x ↦ μ x * torusLinearPhase Λ (-2 • signCharacterLift χ)
          (cexp_neg_two_smul_signCharacterLift χ) x)
        (hν.add contMDiff_const)
        (contDiff_mul.comp_contMDiff
          (hμ.prodMk_space (contMDiff_torusLinearPhase (cexp_neg_two_smul_signCharacterLift χ))))
        hp hp_top).detLineSign :=
  (rfl)

/-- The twisted sign at the trivial character is the determinant sign of the operator itself. -/
@[simp]
theorem torusTwistSign_zero (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A hν hμ hp hp_top 0 =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  rw [torusTwistSign_def]
  refine detLineSign_torusCanonicalDetLineOrientation_congr hν hμ ?_ ?_ hp hp_top <;>
    funext x
  · simp
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp [linearPhase_apply]

/-- **The twisted sign vanishes exactly at degenerate twists.** The determinant sign of the normal
operator `∂bar + ν + μ conj` of `ℂ ⧸ Λ` twisted by `χ` is `0` exactly when
`∂bar v + ν v + μ conj v = 0` has a nonzero `C¹` solution on `ℂ` twisted by `χ`. -/
theorem torusTwistSign_eq_zero_iff (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ = 0 ↔
      signTwisted ℝ Λ.subtype χ ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ≠ ⊥ :=
  detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff_of_signTwisted A _ _
    (signCharacterLift χ) (cexp_signCharacterLift χ) (fun z ↦ rfl)
    (fun z ↦ by rw [torusLinearPhase_mk]) hp hp_top

/-- **The twisted sign does not depend on the lift.** Let `c` be any real linear form lifting the
sign character `χ`, and let `ν'`, `μ'` be the coefficients on `ℂ ⧸ Λ` of `∂bar + ν + μ conj` in the
phase frame `e_c`: `ν' = ν + π i (c 1 + i c i)` and `μ' = μ e_(-2c)` on `ℂ`. Then the twisted sign
of `χ` is the determinant sign of the realization of `∂bar + ν' + μ' conj`. -/
theorem torusTwistSign_eq_detLineSign (hp : 1 < p) (hp_top : p ≠ ⊤) (c : ℂ →L[ℝ] ℝ)
    {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
    (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hν'c : ∀ z : ℂ, ν' z = ν z + π * I * (c 1 + I * c I))
    (hμ'c : ∀ z : ℂ, μ' z = μ z * linearPhase (-2 • c) z) :
    torusTwistSign A hν hμ hp hp_top χ =
      (torusCanonicalDetLineOrientation A hν' hμ' hp hp_top).detLineSign := by
  rw [torusTwistSign_def]
  -- The phase frames of `c` and of the chosen lift differ by a change of trivialization.
  exact detLineSign_torusCanonicalDetLineOrientation_eq_of_signTwisted _ _ hc
    (cexp_signCharacterLift χ) hν'c hμ'c (fun _ ↦ rfl) (fun z ↦ by rw [torusLinearPhase_mk]) hp
    hp_top

/-- **The twisted signs do not depend on the atlas.** The twisted determinant signs of the normal
operator of a torus are the same for any two finite bundle atlases `A` and `A'` of the trivial
line. -/
theorem torusTwistSign_eq_of_atlas (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A' hν hμ hp hp_top = torusTwistSign A hν hμ hp hp_top := by
  funext χ
  rw [torusTwistSign_def, torusTwistSign_def]
  exact detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas A A' hp hp_top

/-- **The twisted signs do not depend on the trivialization.** Let `e` be smooth and nowhere
vanishing, and let `ν' = ν + ∂bar e / e` and `μ' = μ conj e / e` be the coefficients of the normal
operator `∂bar + ν + μ conj` in the trivialization changed by `e`
(`TauCeti.torusCauchyRiemannOperator_mul`). Then the two operators have the same twisted
determinant signs: in the phase frame of a sign character the two twisted operators differ by the
same change of trivialization by `e`
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_frame`). -/
theorem torusTwistSign_eq_of_frame {ν' μ' e : ℂ ⧸ Λ → ℂ}
    (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)
    (hν' : ∀ x, ν' x = ν x +
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * (starRingEnd ℂ) (e x) / e x) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A hν's hμ's hp hp_top = torusTwistSign A hν hμ hp hp_top := by
  funext χ
  rw [torusTwistSign_def, torusTwistSign_def]
  exact detLineSign_torusCanonicalDetLineOrientation_eq_of_frame _ _ he he₀
    (fun x ↦ by rw [hν']; ring) (fun x ↦ by rw [hμ']; ring) hp hp_top

/-- **Negating the antilinear coefficient does not change the twisted signs.** The normal
operators `∂bar + ν + μ conj` and `∂bar + ν - μ conj` have the same twisted determinant signs. The
second is the first read in the trivialization changed by the constant `i`, since
`conj i / i = -1` (`TauCeti.torusTwistSign_eq_of_frame`). -/
theorem torusTwistSign_eq_of_forall_eq_neg {μ' : ℂ ⧸ Λ → ℂ}
    (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hμ' : ∀ x, μ' x = -μ x) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    torusTwistSign A hν hμ's hp hp_top = torusTwistSign A hν hμ hp hp_top :=
  torusTwistSign_eq_of_frame A hν hμ hν hμ's contMDiff_const (fun _ ↦ I_ne_zero)
    (fun x ↦ by
      have h0 : (SmoothAlmostComplexStructure.ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction
          (fun _ ↦ I) x (1 : ℂ) = 0 :=
        (DFunLike.congr_fun (SmoothAlmostComplexStructure.dbarFunction_const
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ (ℂ ⧸ Λ)) I x) (1 : ℂ)).trans
          (zero_apply _)
      rw [h0, zero_div, add_zero])
    (fun x ↦ by rw [hμ', conj_I, mul_neg, neg_div, mul_div_cancel_right₀ _ I_ne_zero]) hp hp_top

/-- **The twisted signs are constant along nondegenerate segments.** Let `χ` be a sign character
of `Λ`, and suppose that for every `0 ≤ t ≤ 1` the normal operator with coefficients
`ν + t (ν' - ν)` and `μ + t (μ' - μ)`, twisted by `χ`, is nondegenerate: it has no nonzero `C¹`
solution on `ℂ` twisted by `χ`. Then the normal operators with coefficients `ν`, `μ` and `ν'`, `μ'`
have the same twisted sign at `χ`. In the phase frame of the lift of `χ` the twisted operators
form a segment of normal operators, so this is
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective`. So a twisted sign of
a torus, and with it the label `(σ, i)`, can only change where a twisted operator degenerates. -/
theorem torusTwistSign_eq_of_forall_eq_bot {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, signTwisted ℝ Λ.subtype χ ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z + t * (ν' z - ν z))
        (fun z : ℂ ↦ μ z + t * (μ' z - μ z)) = ⊥) :
    torusTwistSign A hν hμ hp hp_top χ = torusTwistSign A hν' hμ' hp hp_top χ := by
  have hd := cexp_neg_two_smul_signCharacterLift χ
  have he := contMDiff_torusLinearPhase hd
  -- The coefficients in the phase frame of the lift of `χ`.
  have hφν {ν₁ : ℂ ⧸ Λ → ℂ} (hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₁) :
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦
        ν₁ x + π * I * (signCharacterLift χ 1 + I * signCharacterLift χ I) :=
    hν₁.add contMDiff_const
  have hφμ {μ₁ : ℂ ⧸ Λ → ℂ} (hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₁) :
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ μ₁ x * torusLinearPhase Λ _ hd x :=
    contDiff_mul.comp_contMDiff (hμ₁.prodMk_space he)
  -- The twisted signs are the signs of the operators in that phase frame.
  rw [torusTwistSign_def, torusTwistSign_def]
  refine detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective (hφν hν') (hφμ hμ')
    hp hp_top fun t ht ↦ ?_
  have hνt := hν.add_mul_sub hν' t
  have hμt := hμ.add_mul_sub hμ' t
  have hφνt := (hφν hν).add_mul_sub (hφν hν') t
  have hφμt := (hφμ hμ).add_mul_sub (hφμ hμ') t
  rw [← torusCauchyRiemannSobolevL_add_smul_sub A (hφν hν) (hφμ hμ) p (hφν hν') (hφμ hμ') t hφνt
    hφμt]
  -- The operator at `t` in the phase frame is the operator at `t` twisted by `χ`, which is
  -- nondegenerate.
  have hsign := torusTwistSign_eq_detLineSign A hνt hμt hp hp_top (signCharacterLift χ)
    (cexp_signCharacterLift χ) hφνt hφμt (fun z ↦ by ring)
    (fun z ↦ by rw [torusLinearPhase_mk]; ring)
  have hne : torusTwistSign A hνt hμt hp hp_top χ ≠ 0 := fun h0 ↦
    (torusTwistSign_eq_zero_iff A hνt hμt hp hp_top χ).1 h0 (h t ht)
  rw [hsign] at hne
  by_contra hnb
  exact hne ((Module.Ray.detLineSign_eq_zero_iff _).2 hnb)

/-- **Complex-linear operators have no negative twisted sign.** If `μ = 0`, every twist of the
normal operator is complex linear, so its determinant sign is never `-1`. -/
theorem torusTwistSign_ne_neg_one (h : ∀ x, μ x = 0) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (χ : Λ →+ ZMod 2) : torusTwistSign A hν hμ hp hp_top χ ≠ -1 :=
  detLineSign_torusCanonicalDetLineOrientation_ne_neg_one (fun x ↦ by simp [h]) hp hp_top

/-- **A complex-linear normal operator has twist index `0`.** If `μ = 0`, no twist of the normal
operator of `ℂ ⧸ Λ` has determinant sign `-1`, so the index `i` of the label `(σ, i)` is `0`. -/
theorem twistIndex_torusTwistSign_eq_zero (h : ∀ x, μ x = 0) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    twistIndex (torusTwistSign A hν hμ hp hp_top) = 0 := by
  rw [twistIndex_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun χ ↦ torusTwistSign_ne_neg_one A hν hμ h hp hp_top χ χ.property.2⟩

/-- **The label of a complex-linear normal operator.** If `μ = 0`, the untwisted sign `σ` is `1`
exactly when `∂bar v + ν v = 0` has no nonzero `C¹` `Λ`-periodic solution on `ℂ`. With
`TauCeti.twistIndex_torusTwistSign_eq_zero`, a torus with nondegenerate complex-linear normal
operator has label `(+, 0)`. -/
theorem torusTwistSign_zero_eq_one_iff (h : ∀ x, μ x = 0) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A hν hμ hp hp_top 0 = 1 ↔
      signTwisted ℝ Λ.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) = ⊥ := by
  have h₀ := torusTwistSign_eq_zero_iff A hν hμ hp hp_top 0
  have h₁ := torusTwistSign_ne_neg_one A hν hμ h hp hp_top 0
  generalize torusTwistSign A hν hμ hp hp_top 0 = s at h₀ h₁ ⊢
  cases s <;> simp_all

/-- **A complex-linear normal operator has twist label `0`.** If `μ = 0`, no twist of the normal
operator of `ℂ ⧸ Λ` has determinant sign `-1`, so the label `i ∈ Fin 4` read off its twisted signs
is `0`. -/
theorem twistLabel_torusTwistSign_eq_zero [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hrank : Module.finrank ℤ Λ = 2) (h : ∀ x, μ x = 0) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    twistLabel hrank (torusTwistSign A hν hμ hp hp_top) = 0 :=
  Fin.ext <| by rw [val_twistLabel, twistIndex_torusTwistSign_eq_zero A hν hμ h hp hp_top,
    Fin.val_zero]

/-- **A complex-linear torus with positive untwisted sign has label `(+, 0)`.** If `μ = 0` and the
untwisted sign of the normal operator of `ℂ ⧸ Λ` is `1`, the local series read off its twisted
determinant signs is `f_(+,0) = 1 / (1 - t)`. -/
theorem torusWeightSeries_torusTwistSign_of_complexLinear [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hrank : Module.finrank ℤ Λ = 2) (h : ∀ x, μ x = 0) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (h₀ : torusTwistSign A hν hμ hp hp_top 0 = 1) :
    torusWeightSeries (decide (torusTwistSign A hν hμ hp hp_top 0 = 1))
        (twistLabel hrank (torusTwistSign A hν hμ hp hp_top)) =
      torusWeightSeries true 0 := by
  simp [twistLabel_torusTwistSign_eq_zero A hν hμ hrank h hp hp_top, h₀]

/-- **A complex-linear torus with positive untwisted sign has weight `1` in every multiplicity.**
If `μ = 0` and the untwisted sign of the normal operator of `ℂ ⧸ Λ` is `1`, its local weight in
multiplicity `m` is `1`. -/
theorem torusWeight_torusTwistSign_of_complexLinear [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hrank : Module.finrank ℤ Λ = 2) (h : ∀ x, μ x = 0) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (h₀ : torusTwistSign A hν hμ hp hp_top 0 = 1) (m : ℕ) :
    torusWeight (decide (torusTwistSign A hν hμ hp hp_top 0 = 1))
        (twistLabel hrank (torusTwistSign A hν hμ hp hp_top)) m = 1 := by
  simp [twistLabel_torusTwistSign_eq_zero A hν hμ hrank h hp hp_top, h₀]

end Sobolev

end TauCeti
