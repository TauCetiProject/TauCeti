/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

/-!
# Functions with vanishing theta descents

Let `E` be a CM field with a CM type and Weil data, containing a primitive fourth and a primitive
seventh root of unity, `S`, `T` hermitian spaces with adelic unitary groups `G(s)`, `G(s′)`, `a`,
`b` automorphic characters of `U(1)`, `θ` a bounded form on the space of data of `Hom(S, T)`
invariant under the rational vectors, for instance a theta functional, and `ν` a measure on
`G(s′)`, meant to be the quotient measure of `[T] = Γ_T \ G(s′)`. The *descent* of a function `Y`
on `G(s′)` with datum `f` is the theta lift from `T` to `S`,

  `g ↦ ∫ θ(ω_{a,b}(g, h) f) Y(h) dν(h)`.

For a set `A` of finite places, `Y` has **vanishing descents above `A`** if its descents are zero
for all data that are vacua above `A`, that is, with `P^A f = f` for the vacuum projection `P^A`
(`TauCeti.WeilData.projOn`).

## Main definitions

* `TauCeti.WeilData.DescentsVanish`: the function `Y` has vanishing descents above `A`.

## Main results

* `TauCeti.WeilData.DescentsVanish.mono`: vanishing descents above `A` vanish above every larger
  set of places.
* `TauCeti.WeilData.DescentsVanish.comp_mul_right`: for the quotient measure of `Γ_T \ G(s′)`
  and `Y` left invariant under `Γ_T`, vanishing descents above `A` pass to the right translate
  `h ↦ Y(h h₀)` by a point `h₀` that is integral at the places of `A`.
* `TauCeti.WeilData.descentsVanish_congr_source_character`: the condition does not depend on the
  character `b` of `S`.
* `TauCeti.WeilData.descentsVanish_compl_iff_forall_lift_eq_zero`: for `Y` of rapid decay and `A`
  disjoint from its conjugate, `Y` has vanishing descents above the complement of `A ∪ conj A`
  exactly when its descents vanish for the data `v_P ⊗ (Ψ·vac)`, with `v_P` the Fock vector of a
  polynomial `P` and `Ψ` a Schwartz–Bruhat function above `A`. For a definite space `T` every
  automorphic function has rapid decay
  (`TauCeti.FramedHermitianSpace.IsAutomorphicFunction.hasRapidDecay_of_definite`).

## Attribution

Ported from `New.SiegelWeil.DescentsVanish`, `New.SiegelWeil.DescentsVanish.comp_mul_right` and
`New.SiegelWeil.DescentsVanish.of_schrodingerOp` in `src/Lib/Weil/Periods/DescentVanishing.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `b` is trivial, `θ` and the measure are
fixed, and `of_schrodingerOp` is one direction of `descentsVanish_compl_iff_forall_lift_eq_zero`
for a definite space `T`; here a function of rapid decay on any `T` is allowed.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E s')] (ν : Measure (adelicUnitaryGroup E s'))

/-- A function `Y` on `G(s′)` has **vanishing descents above a set `A` of finite places** if its
theta lift `g ↦ ∫ θ(ω_{a,b}(g, h) f) Y(h) dν(h)` to `G(s)` is zero for every datum `f` of
`Hom(S, T)` that is a vacuum above `A`, that is, with `P^A f = f`. The measure `ν` is meant to be
the quotient measure of `Γ_T \ G(s′)`. -/
def DescentsVanish (A : Set (HeightOneSpectrum (𝓞 E))) (Y : adelicUnitaryGroup E s' → ℂ) : Prop :=
  ∀ f : W.spaceOfData (pairSigns s' s), W.projOn (pairSigns s' s) A f = f →
    (W.pairThetaKernel a b h₄ h₇ hθ).swap.lift ν f Y = 0

variable {a b h₄ h₇ ν} {A : Set (HeightOneSpectrum (𝓞 E))} {Y : adelicUnitaryGroup E s' → ℂ}

/-- The defining property of vanishing descents. -/
theorem descentsVanish_iff :
    W.DescentsVanish a b h₄ h₇ hθ ν A Y ↔
      ∀ f : W.spaceOfData (pairSigns s' s), W.projOn (pairSigns s' s) A f = f →
        (W.pairThetaKernel a b h₄ h₇ hθ).swap.lift ν f Y = 0 :=
  Iff.rfl

/-- The zero function has vanishing descents above every set of places. -/
@[simp]
theorem descentsVanish_zero : W.DescentsVanish a b h₄ h₇ hθ ν A 0 := fun f _ ↦ by
  ext g
  simp

variable {W hθ} in
/-- Vanishing descents above `A` vanish above every larger set of places: a vacuum above the
larger set is a vacuum above `A`. -/
theorem DescentsVanish.mono (hY : W.DescentsVanish a b h₄ h₇ hθ ν A Y)
    {A' : Set (HeightOneSpectrum (𝓞 E))} (hA : A ⊆ A') :
    W.DescentsVanish a b h₄ h₇ hθ ν A' Y := fun f hf ↦
  hY f (by rw [← hf, ← projOn_union, Set.union_eq_self_of_subset_left hA])

/-- **Right translation by a point integral above `A`.** Over `Γ_T \ G(s′)`, for the cutoff
measure of a right invariant measure `μ`, let `Y` be measurable and left invariant under `Γ_T`,
with vanishing descents above `A`. If the finite part of `h₀ ∈ G(s′)` is integral at the places of
`A`, then `h ↦ Y(h h₀)` has vanishing descents above `A`: its descent with datum `f` is the descent
of `Y` with datum `ω(1, h₀⁻¹) f`, which is again a vacuum above `A`. -/
theorem DescentsVanish.comp_mul_right [OpensMeasurableSpace (adelicUnitaryGroup E s')]
    [MeasurableMul₂ (adelicUnitaryGroup E s')] {μ : Measure (adelicUnitaryGroup E s')} [SFinite μ]
    [μ.IsMulRightInvariant] [SMulInvariantMeasure T.rationalPoints (adelicUnitaryGroup E s') μ]
    [HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E s')]
    (hY : W.DescentsVanish a b h₄ h₇ hθ (T.rationalPoints.cutoffMeasure μ) A Y)
    (hYm : Measurable Y) (hY_inv : ∀ γ ∈ T.rationalPoints, ∀ h, Y (γ * h) = Y h)
    {h₀ : adelicUnitaryGroup E s'}
    (hh₀ : adelicUnitaryGroup.finitePart E s' h₀ ∈ finiteAdelicUnitaryGroup.integralOn E n' A) :
    W.DescentsVanish a b h₄ h₇ hθ (T.rationalPoints.cutoffMeasure μ) A fun h ↦ Y (h * h₀) := by
  intro f hf
  ext g
  set Θ := (W.pairThetaKernel a b h₄ h₇ hθ).swap
  -- The datum `ω(1, h₀⁻¹) f` is a vacuum above `A`, and `ω(1, h₀)` moves it back to `f`.
  have hf' : W.projOn (pairSigns s' s) A (Θ.ω (h₀⁻¹, 1) f) = Θ.ω (h₀⁻¹, 1) f := by
    simp only [Θ, FramedHermitianSpace.ThetaKernel.swap_omega_apply, pairThetaKernel_omega]
    rw [← W.pairWeilRep_projOn a b h₄ h₇ (by simp [one_mem]) (by simpa using inv_mem hh₀), hf]
  have hω : Θ.ω (h₀, 1) (Θ.ω (h₀⁻¹, 1) f) = f := by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_inv_cancel, mul_one,
      ← Prod.one_eq_mk, map_one, one_apply_eq_self]
  have h_lift := Θ.lift_omega_comp_mul_right hYm hY_inv (Θ.ω (h₀⁻¹, 1) f) h₀ 1 g (μ := μ)
  rw [hω, mul_one] at h_lift
  rw [h_lift, hY _ hf', Pi.zero_apply]

/-- **The character of `S` does not matter**: whether the descents of `Y` vanish does not depend on
`b`, which multiplies the descent at `g` by the nonzero number `b(det g)⁻¹`. -/
theorem descentsVanish_congr_source_character (b' : normOneAutomorphicCharacters E) :
    W.DescentsVanish a b h₄ h₇ hθ ν A Y ↔ W.DescentsVanish a b' h₄ h₇ hθ ν A Y := by
  suffices h : ∀ b b' : normOneAutomorphicCharacters E, W.DescentsVanish a b h₄ h₇ hθ ν A Y →
      W.DescentsVanish a b' h₄ h₇ hθ ν A Y from ⟨h b b', h b' b⟩
  intro b b' hY f hf
  ext g
  have hω (h : adelicUnitaryGroup E s') : W.pairWeilRep s s' a b' h₄ h₇ (g, h) f =
      (((b⁻¹ * b').val (adelicUnitaryGroup.det E s g))⁻¹ : ℂ) •
        W.pairWeilRep s s' a b h₄ h₇ (g, h) f := by
    simpa using W.pairWeilRep_twist a b h₄ h₇ 1 (b⁻¹ * b') (g, h) f
  have h := congrFun (hY f hf) g
  simp only [FramedHermitianSpace.ThetaKernel.lift_def,
    FramedHermitianSpace.ThetaKernel.swap_omega_apply, FramedHermitianSpace.ThetaKernel.swap_theta,
    pairThetaKernel_omega, pairThetaKernel_theta, Pi.zero_apply] at h ⊢
  simp only [hω, map_smul, smul_eq_mul, mul_assoc, integral_const_mul, h, mul_zero]

/-- **A test on named data.** Let `A` be disjoint from its conjugate and `Y` of rapid decay, for a
finite measure `ν`. Then `Y` has vanishing descents above the complement of `A ∪ conj A` exactly
when its descents vanish for the data `v_P ⊗ (Ψ·vac)`, for all polynomials `P` in the real
coordinates of `Hom(S, T)`, with Fock vector `v_P`, and all Schwartz–Bruhat functions `Ψ` above
`A`. -/
theorem descentsVanish_compl_iff_forall_lift_eq_zero [DecidableEq (InfinitePlace E)]
    [OpensMeasurableSpace (adelicUnitaryGroup E s')] [IsFiniteMeasure ν]
    (hA : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    (hY : T.HasRapidDecay Y) (hYm : AEStronglyMeasurable Y ν) :
    W.DescentsVanish a b h₄ h₇ hθ ν (A ∪ conjPlace ⁻¹' A)ᶜ Y ↔
      ∀ (P : MvPolynomial (InfinitePlace E × (n' × n)) ℂ)
        (Ψ : LinearMap.range (W.schrodingerCombination (n := n' × n) A)),
        (W.pairThetaKernel a b h₄ h₇ hθ).swap.lift ν
          (W.realIntegrated (pairSigns s' s)
            (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns s' s)) P)
            (W.schrodingerOp (pairSigns s' s) hA Ψ (W.dataVacuum (pairSigns s' s)))) Y = 0 := by
  set B := A ∪ conjPlace ⁻¹' A with hBdef
  have hB : conjPlace ⁻¹' B = B := Function.Involutive.preimage_union_preimage conjPlace_conjPlace A
  have hBc : Bᶜ ∪ conjPlace ⁻¹' Bᶜ = Bᶜ := by rw [Set.preimage_compl, hB, Set.union_self]
  refine ⟨fun h P Ψ ↦ h _ ?_, fun h f hf ↦ ?_⟩
  · -- The named data are vacua off `A ∪ conj A`.
    rw [projOn_realIntegrated, W.projOn_schrodingerOp_of_disjoint hA
      (by rw [hBc]; exact disjoint_compl_left), projOn_dataVacuum]
  · -- The descent at `g` is a bounded form of the datum, so it is enough to test the data
    -- `v_P ⊗ ϱ_f(y) vac` with `y` supported on `A ∪ conj A`, and these are named.
    obtain ⟨L, hL⟩ :=
      (W.pairThetaKernel a b h₄ h₇ hθ).swap.exists_continuousLinearMap_lift ν hY hYm
    ext g
    rw [hL, Pi.zero_apply]
    refine W.map_eq_zero_of_map_realIntegrated_polyVector_eq_zero hf fun P y hy ↦ ?_
    have hyB : projectPlaces B y = y := by
      simpa [hBc ▸ hy] using projectPlaces_add_projectPlaces_compl B y
    have hbox : IsSchwartzBruhatAbove A
        ((integralBox (K := E) (ι := n' × n) A : Set (n' × n → 𝔸ᶠ[E])).indicator
          fun _ ↦ (1 : ℂ)) := by
      simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox A
    have hname := W.schrodingerOp_schrodingerAct_indicator hA y
      (W.mem_range_schrodingerCombination hA (W.isSchwartzBruhatAbove_schrodingerAct hbox y))
      (W.dataVacuum (pairSigns s' s))
    rw [projOn_dataVacuum, ← hBdef, hyB] at hname
    rw [finHeisenbergOp_apply, ← hname, map_smul, map_smul, ← hL, h, Pi.zero_apply, smul_zero]

end WeilData

end TauCeti
