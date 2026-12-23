/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair.PlaceAverage
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.InfiniteConv
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Equivariance

/-!
# Lifts by data of external products averaged over place kernels

Let `a`, `b` be automorphic characters of `U(1)` of weights `γ`, `γ′`, and `Θ` the theta kernel of
the pair `(S, T)` (`TauCeti.WeilData.pairThetaKernel`). For a conjugation-free modulus `𝔪` and a
function `Ψ` of residues modulo `𝔪`, the real points act on the datum modulo `𝔪` of a Fock vector
through the real Weil action on the vector. With the averages of
`TauCeti.integrable_and_integral_prod_smul_realPairWeil_mk_one_piTensor`, the general statements
of `TauCeti.FramedHermitianSpace.ThetaKernel` on averages over the real points
(`lift_integral_smul_omega_ofInfinite_of_mem_formsOfType`, `mem_formsOfType_of_coe_eq_lift`)
become statements on the data of external products `⊗_w v_w` and kernels `∏_w k_w(x_w)`:

* the lift of a form of type `e(x) = ∏_w k_w(x_w)` and of rapid decay by the datum of `⊗_w v_w`
  equals its lift by the datum of the local averages `⊗_w ∫ k_w(g⁻¹) ω_w(g, 1) v_w dg`;
* if at every place `∫ k_w(g) ω_w(1, g) u_w dg = u_w`, a bounded automorphic function equal to the
  lift by the datum of `⊗_w u_w` of a function of rapid decay is a form of type `∏_w k_w(z_w)`.

These are the place-by-place steps of the proof that products of joint harmonics are edges
(`ShortGRH/WeilRepresentationsOnBanachSpacesOfData` §7.2): there `k_w` are the discrete series
kernels at the infinite places, and the local averages are given by the local theta
correspondence.

## Main results

* `TauCeti.WeilData.lift_modDatum_piTensor_integral_eq`: averaging over the source kernel does not
  change the lift.
* `TauCeti.WeilData.mem_formsOfType_of_coe_eq_lift_modDatum_piTensor`: lifts by external products
  fixed by a target kernel are forms of that type.

## Attribution

Adapted from `New.lift_piTensor_integratedRep` and the first part of
`New.isHalfEdge_of_oscillatorPair` in `src/Lib/Weil/Lift.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There the kernels are discrete series kernels and the real points act through abstract oscillator
pairs; here the kernels are any products of continuous local functions, and the action is that of
the theta kernel of a pair on data modulo `𝔪`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open Fock ReproducingModel FramedHermitianSpace adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s}
  {T : FramedHermitianSpace E s'} {a b : normOneAutomorphicCharacters E} {ζ₄ ζ₇ : E}
  {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
  {γ γ' : InfinitePlace E → ℤ}
  (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
    IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
  (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
    IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)

/-- The datum modulo `𝔪` of a Fock vector is a bounded linear function of the vector. -/
private theorem exists_modDatum_eq_clm :
    ∃ L : FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ]
        W.spaceOfData (pairSigns s' s),
      ∀ v, W.modDatum (ε := pairSigns s' s) h𝔪 Ψ v = L v :=
  ⟨(W.realIntegrated (pairSigns s' s)).flip _, fun v ↦ W.modDatum_def h𝔪 Ψ v⟩

section Source

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  [MeasurableMul₂ (adelicUnitaryGroup E s)] [Countable S.rationalPoints]
  {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ] [μ.IsMulRightInvariant]
  [SMulInvariantMeasure S.rationalPoints (adelicUnitaryGroup E s) μ]
  [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
  [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableInv (infiniteAdelicUnitaryGroup E s)]
  {ν : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite ν] [ν.IsInvInvariant]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μs : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μs w)]

include ha hb in
/-- **Averaging the Fock vector over the source kernel does not change the lift**: let `a`, `b`
have weights `γ`, `γ′`, let `ν` be carried to `∏_w μ_w` by `Φ.placeEquiv s`, and let
`e(x) = ∏_w k_w(x_w)` be integrable with continuous `k_w`. For a form `y` of type `e` and of rapid
decay, the lift of `y` by the datum modulo `𝔪` of `⊗_w v_w` equals its lift by the datum of
`⊗_w ∫ k_w(g⁻¹) ω_w(g, 1) v_w dμ_w(g)`. -/
theorem lift_modDatum_piTensor_integral_eq
    (hν : MeasurePreserving (Φ.placeEquiv s) ν (Measure.pi μs))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
    (hk : ∀ w, Continuous (k w)) (he : Integrable (fun x ↦ ∏ w, k w (Φ.unitaryAt w s x)) ν)
    {y : S.BoundedAutomorphicFunction}
    (hy : y ∈ S.formsOfType ν fun x ↦ ∏ w, k w (Φ.unitaryAt w s x)) (hyd : S.HasRapidDecay y)
    {v : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hint : ∀ w, Integrable
      (fun g ↦ k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w)) (μs w)) :
    (W.pairThetaKernel a b h₄ h₇ hθ).lift (S.rationalPoints.cutoffMeasure μ)
        (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ fun w ↦
          ∫ g, k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w) ∂μs w)) y =
      (W.pairThetaKernel a b h₄ h₇ hθ).lift (S.rationalPoints.cutoffMeasure μ)
        (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ v)) y := by
  obtain ⟨L, hL⟩ := W.exists_modDatum_eq_clm h𝔪 Ψ
  obtain ⟨hI, hJ⟩ := integrable_and_integral_prod_smul_realPairWeil_mk_one_piTensor (γ := γ)
    (γ' := γ') hν (k := fun w g ↦ k w g⁻¹) (fun w ↦ (hk w).comp continuous_inv) hint
  -- The integrand of the average against `e` is the image under `L` of that of `hI`.
  have hpt (z : infiniteAdelicUnitaryGroup E s) :
      (∏ w, k w (Φ.unitaryAt w s z⁻¹)) •
          (W.pairThetaKernel a b h₄ h₇ hθ).ω (ofInfinite E s z, 1)
            (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ v)) =
        L ((∏ w, k w (Φ.unitaryAt w s z)⁻¹) •
          realPairWeil Φ s s' γ γ' (z, 1) (piTensor _ _ v)) := by
    rw [pairThetaKernel_omega, ← map_one (ofInfinite E s'),
      W.pairWeilRep_ofInfinite_modDatum h𝔪 ha hb, hL, map_smul]
    simp only [map_inv]
  have hφ := L.integrable_comp hI
  simp only [← hpt] at hφ
  have h := (W.pairThetaKernel a b h₄ h₇ hθ).lift_integral_smul_omega_ofInfinite_of_mem_formsOfType
    (μ := μ) he hy hyd hφ
  rw [← h, hL]
  congr 1
  simp only [hpt]
  rw [L.integral_comp_comm hI, hJ]

end Source

section Target

variable [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
  (ν : Measure (adelicUnitaryGroup E s)) [IsFiniteMeasure ν]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s')]
  [BorelSpace (infiniteAdelicUnitaryGroup E s')]
  {ν' : Measure (infiniteAdelicUnitaryGroup E s')}
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  {μt : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μt w)]

include ha hb in
/-- **Lifts by external products fixed by a target kernel are forms of that type**: let `a`, `b`
have weights `γ`, `γ′`, let `ν′` be carried to `∏_w μ′_w` by `Φ.placeEquiv s′`, and let
`k_w` be continuous with `∫ k_w(g) ω_w(1, g) u_w dμ′_w(g) = u_w` at every place. Then a bounded
automorphic function on `T` equal to the lift of a function of rapid decay by the datum modulo `𝔪`
of `⊗_w u_w` is a form of type `e′(z) = ∏_w k_w(z_w)`. -/
theorem mem_formsOfType_of_coe_eq_lift_modDatum_piTensor
    (hν' : MeasurePreserving (Φ.placeEquiv s') ν' (Measure.pi μt))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)) → ℂ}
    (hk : ∀ w, Continuous (k w)) {u : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hint : ∀ w, Integrable
      (fun g ↦ k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (u w)) (μt w))
    (hfix : ∀ w,
      ∫ g, k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (u w) ∂μt w = u w)
    {y : adelicUnitaryGroup E s → ℂ} (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν)
    {F : T.BoundedAutomorphicFunction}
    (hF : (F : adelicUnitaryGroup E s' → ℂ) = (W.pairThetaKernel a b h₄ h₇ hθ).lift ν
      (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ u)) y) :
    F ∈ T.formsOfType ν' fun z ↦ ∏ w, k w (Φ.unitaryAt w s' z) := by
  obtain ⟨L, hL⟩ := W.exists_modDatum_eq_clm h𝔪 Ψ
  obtain ⟨hI, hJ⟩ := integrable_and_integral_prod_smul_realPairWeil_one_mk_piTensor (Φ := Φ)
    (s := s) (γ := γ) (γ' := γ') hν' hk hint
  refine (W.pairThetaKernel a b h₄ h₇ hθ).mem_formsOfType_of_coe_eq_lift ν hy hym ?_ hF
  have hpt (z : infiniteAdelicUnitaryGroup E s') :
      (∏ w, k w (Φ.unitaryAt w s' z)) •
          (W.pairThetaKernel a b h₄ h₇ hθ).ω (1, ofInfinite E s' z)
            (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ u)) =
        L ((∏ w, k w (Φ.unitaryAt w s' z)) •
          realPairWeil Φ s s' γ γ' (1, z) (piTensor _ _ u)) := by
    rw [pairThetaKernel_omega, ← map_one (ofInfinite E s),
      W.pairWeilRep_ofInfinite_modDatum h𝔪 ha hb, hL, map_smul]
  simp only [hpt]
  rw [L.integral_comp_comm hI, hJ, hL]
  exact congrArg L (congrArg _ (funext hfix))

end Target

end TauCeti.WeilData
