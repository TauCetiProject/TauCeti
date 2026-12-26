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
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas`), nor on the exponent
`1 < p < ∞` (`TauCeti.torusTwistSign_eq_of_exponent`), nor on the trivialization of the line: a
change of trivialization by a smooth nowhere vanishing `e` changes the coefficients to
`ν + ∂bar e / e` and `μ conj e / e`, and the same change of trivialization relates the twisted
operators, so the twisted signs are unchanged (`TauCeti.torusTwistSign_eq_of_frame`). So the
signs, and with them the label `(σ, i)`, are invariants of the twisted normal operators.

**Deformations.** If the coefficients move along a segment `ν + t (ν' - ν)`, `μ + t (μ' - μ)`,
`0 ≤ t ≤ 1`, along which the operator twisted by `χ` stays nondegenerate, the twisted sign of `χ`
does not change (`TauCeti.torusTwistSign_eq_of_forall_eq_bot`): in the phase frame of the lift of
`χ` the twisted operators form a segment of normal operators, along which the determinant sign is
constant (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective`). So the
label `(σ, i)` of a torus can only change where one of its twisted operators degenerates.

**Crossings.** If instead the operator twisted by `χ` degenerates at exactly one `t₀ ∈ (0, 1)`, and
the segment of its realizations in the phase frame crosses the degenerate operators regularly there,
the twisted sign of `χ` changes by `(-1) ^ k`, where `k` is the dimension of the space of twisted
solutions at `t₀` (`TauCeti.torusTwistSign_eq_neg_one_pow_mul_of_crossing`; the sign of a regular
crossing is `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing`).
In particular, when the other three twisted operators stay nondegenerate and the degeneration is
transverse, with kernel in the line spanned by `w₀` and the direction of the segment moving `w₀`
off the range, the four signs change exactly by reversing the sign at `χ`
(`TauCeti.torusTwistSign_eq_update_neg_of_crossing`). For `χ = 0` this reverses `σ` and keeps `i`
(`TauCeti.twistIndex_update_zero`); for `χ ≠ 0` it keeps `σ`. A reversal of one sign,
`Function.update t χ (-t χ)`, is the form in which the bifurcation theorems of
`TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.TwistSign` take the signs of the tori involved
as hypotheses; identifying the normal operators of those tori with the ends of such a segment is
not done here.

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
  `TauCeti.torusTwistSign_eq_of_exponent`, `TauCeti.torusTwistSign_eq_of_frame`: the twisted signs
  do not depend on the lift of the sign character, on the atlas, on the exponent, nor on the
  trivialization.
* `TauCeti.torusTwistSign_eq_of_forall_eq_neg`: negating the antilinear coefficient `μ` does not
  change the twisted signs.
* `TauCeti.torusTwistSign_eq_of_forall_eq_bot`: a twisted sign is constant along a segment of
  coefficients whose twisted operators are nondegenerate.
* `TauCeti.torusTwistSign_eq_neg_one_pow_mul_of_crossing`: a twisted sign changes by `(-1) ^ k`
  across a regular crossing with a kernel of dimension `k`.
* `TauCeti.torusTwistSign_eq_update_neg_of_crossing`: across a transverse degeneration of one
  twisted operator, the signs change by reversing the sign of that twist.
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

/-- **The twisted signs do not depend on the exponent.** The twisted determinant signs read from the
realizations `W^{1,p} → Lᵖ` and `W^{1,p'} → L^{p'}` agree for `1 < p, p' < ∞`. -/
theorem torusTwistSign_eq_of_exponent {p' : ℝ≥0∞} [Fact (1 ≤ p')] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hp' : 1 < p') (hp'_top : p' ≠ ⊤) :
    torusTwistSign A hν hμ hp hp_top = torusTwistSign A hν hμ hp' hp'_top := by
  funext χ
  rw [torusTwistSign_def, torusTwistSign_def]
  exact detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent (A := A) (p := p) (p' := p')
    hp hp_top hp' hp'_top

/-- The twisted signs only depend on the coefficients, not on the proofs of their smoothness. -/
theorem torusTwistSign_congr {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
    (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hνν' : ν = ν') (hμμ' : μ = μ') (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    torusTwistSign A hν hμ hp hp_top = torusTwistSign A hν' hμ' hp hp_top := by
  subst hνν' hμμ'
  rfl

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
      rw [SmoothAlmostComplexStructure.dbarFunction_const_apply _ I x (1 : ℂ), zero_div, add_zero])
    (fun x ↦ by rw [hμ', conj_I, mul_neg, neg_div, mul_div_cancel_right₀ _ I_ne_zero]) hp hp_top

/-- In the phase frame `e_c` of a lift `c` of `χ`, the realization of the operator twisted by `χ`
at a point of a segment of coefficients is bijective when that twisted operator is
nondegenerate. -/
private theorem bijective_torusCauchyRiemannSobolevL_add_mul_sub_of_signTwisted
    {ν' μ' : ℂ ⧸ Λ → ℂ} (hp : 1 < p)
    (hp_top : p ≠ ⊤) (c : ℂ →L[ℝ] ℝ) {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {νc μc νc' μc' : ℂ ⧸ Λ → ℂ} (hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc)
    (hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc) (hνc' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc')
    (hμc' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc')
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z)
    (hνc'_eq : ∀ z : ℂ, νc' z = ν' z + π * I * (c 1 + I * c I))
    (hμc'_eq : ∀ z : ℂ, μc' z = μ' z * linearPhase (-2 • c) z) (t : ℝ)
    (h : signTwisted ℝ Λ.subtype χ ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z + t * (ν' z - ν z))
        (fun z : ℂ ↦ μ z + t * (μ' z - μ z)) = ⊥) :
    Function.Bijective (torusCauchyRiemannSobolevL A (hνc.add_mul_sub hνc' (t : ℂ))
      (hμc.add_mul_sub hμc' (t : ℂ)) p) := by
  -- The operator at `t` in the phase frame is the operator at `t` twisted by `χ`.
  have hne := mt (detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff_of_signTwisted A
    (hνc.add_mul_sub hνc' (t : ℂ)) (hμc.add_mul_sub hμc' (t : ℂ)) c hc
    (ν₀ := fun z : ℂ ↦ ν z + t * (ν' z - ν z)) (μ₀ := fun z : ℂ ↦ μ z + t * (μ' z - μ z))
    (fun z ↦ by simp only [hνc_eq, hνc'_eq]; ring)
    (fun z ↦ by simp only [hμc_eq, hμc'_eq]; ring) hp hp_top).1 (not_not.2 h)
  by_contra hnb
  exact hne ((Module.Ray.detLineSign_eq_zero_iff _).2 hnb)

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
  rw [← torusCauchyRiemannSobolevL_add_smul_sub A (hφν hν) (hφμ hμ) p (hφν hν') (hφμ hμ') t
    ((hφν hν).add_mul_sub (hφν hν') t) ((hφμ hμ).add_mul_sub (hφμ hμ') t)]
  -- The operator at `t` in the phase frame is the operator at `t` twisted by `χ`, which is
  -- nondegenerate.
  exact bijective_torusCauchyRiemannSobolevL_add_mul_sub_of_signTwisted A hp hp_top _
    (cexp_signCharacterLift χ) (hφν hν) (hφμ hμ) (hφν hν') (hφμ hμ') (fun z ↦ rfl)
    (fun z ↦ by rw [torusLinearPhase_mk]) (fun z ↦ rfl) (fun z ↦ by rw [torusLinearPhase_mk]) t
    (h t ht)

/-- **The twisted signs across a regular crossing.** Let `χ` be a sign character of `Λ` and `c` a
lift of `χ`. For coefficients `ν`, `μ`, let `νc = ν + π i (c 1 + i c i)` and `μc = μ e_(-2c)` be the
coefficients of the operator twisted by `χ` in the phase frame `e_c`, and the same for `ν'`, `μ'`.
Write `D` and `D'` for the realizations of the twisted operators with coefficients `νc`, `μc` and
`νc'`, `μc'`, and `D_t` for the realization with coefficients `νc + t (νc' - νc)` and
`μc + t (μc' - μc)`: the operator with coefficients `ν + t (ν' - ν)`, `μ + t (μ' - μ)` twisted by
`χ`, with `D_t = D + t (D' - D)`. Suppose that for every `t ∈ [0, 1]` other than one
`t₀ ∈ (0, 1)` this twisted operator is nondegenerate, and that at `t₀` the segment crosses
regularly: the crossing map `ker D_(t₀) → Lᵖ ⧸ range D_(t₀)`, `v ↦ [(D' - D) v]`, is bijective.
Then the twisted signs at `χ` of the operators with coefficients `ν'`, `μ'` and `ν`, `μ` differ by
`(-1) ^ k`, where `k` is the dimension of `ker D_(t₀)`, the space of twisted solutions at `t₀`. -/
theorem torusTwistSign_eq_neg_one_pow_mul_of_crossing {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hp : 1 < p)
    (hp_top : p ≠ ⊤) (c : ℂ →L[ℝ] ℝ) {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {νc μc νc' μc' : ℂ ⧸ Λ → ℂ} (hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc)
    (hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc) (hνc' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc')
    (hμc' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc')
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z)
    (hνc'_eq : ∀ z : ℂ, νc' z = ν' z + π * I * (c 1 + I * c I))
    (hμc'_eq : ∀ z : ℂ, μc' z = μ' z * linearPhase (-2 • c) z) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → signTwisted ℝ Λ.subtype χ ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z + t * (ν' z - ν z))
        (fun z : ℂ ↦ μ z + t * (μ' z - μ z)) = ⊥)
    (hΓ : Function.Bijective (ContinuousLinearMap.parameterToCoker
      (Λ := LinearMap.ker (torusCauchyRiemannSobolevL A (hνc.add_mul_sub hνc' (t₀ : ℂ))
        (hμc.add_mul_sub hμc' (t₀ : ℂ)) p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0))
      (torusCauchyRiemannSobolevL A (hνc.add_mul_sub hνc' (t₀ : ℂ))
        (hμc.add_mul_sub hμc' (t₀ : ℂ)) p)
      ((torusCauchyRiemannSobolevL A hνc' hμc' p - torusCauchyRiemannSobolevL A hνc hμc p) ∘L
        (LinearMap.ker (torusCauchyRiemannSobolevL A (hνc.add_mul_sub hνc' (t₀ : ℂ))
        (hμc.add_mul_sub hμc' (t₀ : ℂ)) p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)).subtypeL))) :
    torusTwistSign A hν' hμ' hp hp_top χ =
      (-1) ^ Module.finrank ℝ (LinearMap.ker (torusCauchyRiemannSobolevL A
        (hνc.add_mul_sub hνc' (t₀ : ℂ)) (hμc.add_mul_sub hμc' (t₀ : ℂ)) p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)) *
        torusTwistSign A hν hμ hp hp_top χ := by
  rw [torusTwistSign_eq_detLineSign A hν hμ hp hp_top c hc hνc hμc hνc_eq hμc_eq,
    torusTwistSign_eq_detLineSign A hν' hμ' hp hp_top c hc hνc' hμc' hνc'_eq hμc'_eq]
  exact detLineSign_torusCanonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing hνc' hμc' hp
    hp_top ht₀ (fun t ht hne ↦ bijective_torusCauchyRiemannSobolevL_add_mul_sub_of_signTwisted A hp
      hp_top c hc hνc hμc hνc' hμc' hνc_eq hμc_eq hνc'_eq hμc'_eq t (h t ht hne)) hΓ

/-- **The twisted signs across a crossing with a one-dimensional kernel.** Let `χ` be a sign
character of `Λ` and `c` a lift of `χ`, and let `D`, `D'` and `D_t` be the realizations of the
operators twisted by `χ` in the phase frame `e_c`, as in
`TauCeti.torusTwistSign_eq_neg_one_pow_mul_of_crossing`. Suppose that along the segment of
coefficients `ν + t (ν' - ν)`, `μ + t (μ' - μ)`, `0 ≤ t ≤ 1`, every twisted operator is
nondegenerate, except the one twisted by `χ` at one `t₀ ∈ (0, 1)`, and that there the degeneration
is transverse: `ker D_(t₀)` lies in the line spanned by `w₀`, and `(D' - D) w₀` is not in the range
of `D_(t₀)`. Then the twisted signs of the operator with coefficients `ν'`, `μ'` are those of the
operator with coefficients `ν`, `μ`, with the sign at `χ` reversed. This is the form of the signs
that the bifurcation theorems
`TauCeti.configurationCount_insert_insert_of_eq_torusWeight_update_zero` (for `χ = 0`) and
`TauCeti.configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign` (for `χ ≠ 0`)
take as hypotheses. -/
theorem torusTwistSign_eq_update_neg_of_crossing [DecidableEq (Λ →+ ZMod 2)] {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hp : 1 < p)
    (hp_top : p ≠ ⊤) (c : ℂ →L[ℝ] ℝ) {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {νc μc νc' μc' : ℂ ⧸ Λ → ℂ} (hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc)
    (hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc) (hνc' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc')
    (hμc' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc')
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z)
    (hνc'_eq : ∀ z : ℂ, νc' z = ν' z + π * I * (c 1 + I * c I))
    (hμc'_eq : ∀ z : ℂ, μc' z = μ' z * linearPhase (-2 • c) z) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (h : ∀ χ' t, t ∈ Icc (0 : ℝ) 1 → (χ' ≠ χ ∨ t ≠ t₀) → signTwisted ℝ Λ.subtype χ' ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z + t * (ν' z - ν z))
        (fun z : ℂ ↦ μ z + t * (μ' z - μ z)) = ⊥)
    {w₀ : SobolevSection A volume p 1}
    (hker : ∀ v ∈ LinearMap.ker (torusCauchyRiemannSobolevL A (hνc.add_mul_sub hνc' (t₀ : ℂ))
        (hμc.add_mul_sub hμc' (t₀ : ℂ)) p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0),
      ∃ y : ℝ, v = y • w₀)
    (hw₀ : (torusCauchyRiemannSobolevL A hνc' hμc' p - torusCauchyRiemannSobolevL A hνc hμc p) w₀ ∉
      LinearMap.range (torusCauchyRiemannSobolevL A (hνc.add_mul_sub hνc' (t₀ : ℂ))
        (hμc.add_mul_sub hμc' (t₀ : ℂ)) p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)) :
    torusTwistSign A hν' hμ' hp hp_top =
      Function.update (torusTwistSign A hν hμ hp hp_top) χ
        (-torusTwistSign A hν hμ hp hp_top χ) := by
  funext χ'
  rcases eq_or_ne χ' χ with rfl | hχ'
  · -- The operator at `t₀` is Fredholm of index `0`, so the transverse degeneration is a regular
    -- crossing with a one-dimensional kernel.
    have hF := isFredholm_torusCauchyRiemannSobolevL A (hνc.add_mul_sub hνc' (t₀ : ℂ))
      (hμc.add_mul_sub hμc' (t₀ : ℂ)) p hp hp_top
    have hind := index_torusCauchyRiemannSobolevL_eq_zero A (hνc.add_mul_sub hνc' (t₀ : ℂ))
      (hμc.add_mul_sub hμc' (t₀ : ℂ)) hp hp_top
    have hk := hF.finrank_ker_eq_one_of_forall_eq_smul hind hker
      fun hs ↦ hw₀ (LinearMap.mem_range.2 (hs _))
    rw [Function.update_self, torusTwistSign_eq_neg_one_pow_mul_of_crossing A hν hμ hν' hμ' hp
      hp_top c hc hνc hμc hνc' hμc' hνc_eq hμc_eq hνc'_eq hμc'_eq ht₀
      (fun t ht hne ↦ h χ' t ht (.inr hne))
      (ContinuousLinearMap.parameterToCoker_bijective_of_forall_eq_smul hF hind hker hw₀), hk,
      pow_one, neg_one_mul]
  · rw [Function.update_of_ne hχ']
    exact (torusTwistSign_eq_of_forall_eq_bot A hν hμ hν' hμ' hp hp_top χ'
      fun t ht ↦ h χ' t ht (.inl hχ')).symm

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
