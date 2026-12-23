/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair.PlaceAverage
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.InfiniteConv
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Equivariance
public import TauCeti.RingTheory.MvPolynomial.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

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
  lift by the datum of `⊗_w u_w` of a function of rapid decay is a form of type `∏_w k_w(z_w)`;
* if at every place the average `p_w v_w` of `v_w` is `∫ α_w(g) ω_w(1, g) p_w φ_w dg`, the lift by
  the datum of `⊗_w v_w` is the right convolution with `∏_w α_w(z_w)` of the lift by the datum of
  `⊗_w φ_w`; summing over the monomials, the lift by the datum of any polynomial vector `v_Q` is
  the right convolution of the lift by the datum of `v_{∏_w φ_w}` with one integrable function,
  for all characters of the given weights, all moduli and all forms, as soon as every monomial
  at every place is reached by such a local `α_w`.

These are the place-by-place steps of the proof that products of joint harmonics are edges
(`ShortGRH/WeilRepresentationsOnBanachSpacesOfData` §7.2): there `k_w` are the discrete series
kernels at the infinite places, and the local averages are given by the local theta
correspondence.

## Main results

* `TauCeti.WeilData.exists_openSubgroup_pairWeilRep_ofFinite_modDatum`: data modulo `𝔪` are fixed
  by open subgroups of the finite points of both groups.
* `TauCeti.WeilData.integral_prod_smul_omega_mk_one_modDatum_piTensor`,
  `TauCeti.WeilData.integral_prod_smul_omega_one_mk_modDatum_piTensor`: averages of data of
  external products over place kernels on either group.
* `TauCeti.WeilData.lift_modDatum_piTensor_integral_eq`: averaging over the source kernel does not
  change the lift.
* `TauCeti.WeilData.mem_formsOfType_of_coe_eq_lift_modDatum_piTensor`: lifts by external products
  fixed by a target kernel are forms of that type.
* `TauCeti.WeilData.lift_modDatum_piTensor_eq_infiniteConv`: lifts by external products related by
  local functions are right convolutions of each other.
* `TauCeti.WeilData.exists_integrable_forall_lift_modDatum_polyVector_eq_infiniteConv`: lifts by
  polynomial vectors are right convolutions of the lift by a product of local polynomials.

## Attribution

Adapted from `New.lift_piTensor_integratedRep`, `New.integral_mul_lift_eq_lift_piTensor`,
`New.exists_lift_eq_realConv_of_oscillatorPair` and the first part of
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

/-- **Levels of data modulo `𝔪`**: there are open subgroups of the finite points of both groups
whose action by `ω_{a,b}` fixes the datum modulo `𝔪` of every Fock vector. -/
theorem exists_openSubgroup_pairWeilRep_ofFinite_modDatum :
    ∃ (K : OpenSubgroup (finiteAdelicUnitaryGroup E n))
      (K' : OpenSubgroup (finiteAdelicUnitaryGroup E n')), ∀ k ∈ K, ∀ k' ∈ K', ∀ v,
        W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
          (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ v) = W.modDatum h𝔪 Ψ v := by
  -- The datum modulo `𝔪` is the real insertion of `v` into a datum of the finite part.
  obtain ⟨K, K', hK⟩ := W.exists_openSubgroup_pairWeilRep_ofFinite_eq_self (a := a) (b := b) h₄ h₇
    (W.schrodingerOp_mem_finitePart _ _ (W.dataVacuum_mem_finitePart (pairSigns s' s)) :
      W.schrodingerOp (pairSigns s' s) h𝔪.indicatorOne_support_mul_star_eq_zero
        (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero
          𝔪.finitePart_ne_bot Ψ) (W.dataVacuum (pairSigns s' s)) ∈ W.finitePart _)
  refine ⟨K, K', fun k hk k' hk' v ↦ ?_⟩
  rw [modDatum_def, pairWeilRep_ofFinite_realIntegrated, hK k hk k' hk']

section SourceAverage

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {ν : Measure (infiniteAdelicUnitaryGroup E s)}
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μs : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μs w)]

include ha hb in
/-- **Averages over the first group of data of external products**: for `ν` carried to `∏_w μ_w`
by `Φ.placeEquiv s` and continuous `k_w`, the average `∫ (∏_w k_w(x_w)) ω(x, 1) dν(x)` of the datum
modulo `𝔪` of `⊗_w v_w` is the datum of `⊗_w ∫ k_w(g) ω_w(g, 1) v_w dμ_w(g)`. -/
theorem integral_prod_smul_omega_mk_one_modDatum_piTensor
    (hν : MeasurePreserving (Φ.placeEquiv s) ν (Measure.pi μs))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
    (hk : ∀ w, Continuous (k w)) {v : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hint : ∀ w, Integrable
      (fun g ↦ k w g • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w)) (μs w)) :
    ∫ x, (∏ w, k w (Φ.unitaryAt w s x)) •
        (W.pairThetaKernel a b h₄ h₇ hθ).ω (ofInfinite E s x, 1)
          (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ v)) ∂ν =
      W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ fun w ↦
        ∫ g, k w g • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w) ∂μs w) := by
  obtain ⟨L, hL⟩ := W.exists_modDatum_eq_clm h𝔪 Ψ
  obtain ⟨hI, hJ⟩ := integrable_and_integral_prod_smul_realPairWeil_mk_one_piTensor (Φ := Φ)
    (s' := s') (γ := γ) (γ' := γ') hν hk hint
  have hpt (x : infiniteAdelicUnitaryGroup E s) :
      (∏ w, k w (Φ.unitaryAt w s x)) •
          (W.pairThetaKernel a b h₄ h₇ hθ).ω (ofInfinite E s x, 1)
            (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ v)) =
        L ((∏ w, k w (Φ.unitaryAt w s x)) •
          realPairWeil Φ s s' γ γ' (x, 1) (piTensor _ _ v)) := by
    rw [pairThetaKernel_omega, ← map_one (ofInfinite E s'),
      W.pairWeilRep_ofInfinite_modDatum h𝔪 ha hb, hL, map_smul]
  simp only [hpt]
  rw [L.integral_comp_comm hI, hJ, hL]

end SourceAverage

section TargetAverage

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s')]
  [BorelSpace (infiniteAdelicUnitaryGroup E s')] {ν' : Measure (infiniteAdelicUnitaryGroup E s')}
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  {μt : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μt w)]

include ha hb in
/-- **Averages over the second group of data of external products**: for `ν′` carried to
`∏_w μ′_w` by `Φ.placeEquiv s′` and continuous `k_w`, the average
`∫ (∏_w k_w(z_w)) ω(1, z) dν′(z)` of the datum modulo `𝔪` of `⊗_w u_w` is the datum of
`⊗_w ∫ k_w(g) ω_w(1, g) u_w dμ′_w(g)`. -/
theorem integral_prod_smul_omega_one_mk_modDatum_piTensor
    (hν' : MeasurePreserving (Φ.placeEquiv s') ν' (Measure.pi μt))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)) → ℂ}
    (hk : ∀ w, Continuous (k w)) {u : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hint : ∀ w, Integrable
      (fun g ↦ k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (u w)) (μt w)) :
    ∫ z, (∏ w, k w (Φ.unitaryAt w s' z)) •
        (W.pairThetaKernel a b h₄ h₇ hθ).ω (1, ofInfinite E s' z)
          (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ u)) ∂ν' =
      W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ fun w ↦
        ∫ g, k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (u w) ∂μt w) := by
  obtain ⟨L, hL⟩ := W.exists_modDatum_eq_clm h𝔪 Ψ
  obtain ⟨hI, hJ⟩ := integrable_and_integral_prod_smul_realPairWeil_one_mk_piTensor (Φ := Φ)
    (s := s) (γ := γ) (γ' := γ') hν' hk hint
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

end TargetAverage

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
  refine (W.pairThetaKernel a b h₄ h₇ hθ).mem_formsOfType_of_coe_eq_lift ν hy hym ?_ hF
  rw [W.integral_prod_smul_omega_one_mk_modDatum_piTensor hθ h𝔪 Ψ ha hb hν' hk hint]
  exact congrArg _ (congrArg _ (funext hfix))

end Target

section Convolution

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
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s')]
  [BorelSpace (infiniteAdelicUnitaryGroup E s')]
  {ν' : Measure (infiniteAdelicUnitaryGroup E s')}
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  {μt : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μt w)]

include ha hb in
/-- **Lifts by external products related by local bumps are real convolutions of each other**:
with the hypotheses of `lift_modDatum_piTensor_integral_eq` on the source kernel
`e(x) = ∏_w k_w(x_w)` and the form `y`, write `p_w u = ∫ k_w(g⁻¹) ω_w(g, 1) u dg`. If at every
place `p_w v_w = ∫ α_w(g) ω_w(1, g) p_w φ_w dg` for continuous `α_w`, then the lift of `y` by the
datum of `⊗_w v_w` is the right convolution with `∏_w α_w(z_w)` of its lift by the datum of
`⊗_w φ_w`. -/
theorem lift_modDatum_piTensor_eq_infiniteConv
    (hν : MeasurePreserving (Φ.placeEquiv s) ν (Measure.pi μs))
    (hν' : MeasurePreserving (Φ.placeEquiv s') ν' (Measure.pi μt))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
    (hk : ∀ w, Continuous (k w)) (he : Integrable (fun x ↦ ∏ w, k w (Φ.unitaryAt w s x)) ν)
    {y : S.BoundedAutomorphicFunction}
    (hy : y ∈ S.formsOfType ν fun x ↦ ∏ w, k w (Φ.unitaryAt w s x)) (hyd : S.HasRapidDecay y)
    {v φ : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hv : ∀ w, Integrable
      (fun g ↦ k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w)) (μs w))
    (hφ : ∀ w, Integrable
      (fun g ↦ k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (φ w)) (μs w))
    {α : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)) → ℂ}
    (hα : ∀ w, Continuous (α w))
    (hαi : ∀ w, Integrable (fun g ↦ α w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1)
      (∫ g, k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (φ w) ∂μs w)) (μt w))
    (hbump : ∀ w,
      ∫ g, k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w) ∂μs w =
        ∫ g, α w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1)
          (∫ g, k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (φ w) ∂μs w) ∂μt w) :
    (W.pairThetaKernel a b h₄ h₇ hθ).lift (S.rationalPoints.cutoffMeasure μ)
        (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ v)) y =
      infiniteConv ν' (fun z ↦ ∏ w, α w (Φ.unitaryAt w s' z))
        ((W.pairThetaKernel a b h₄ h₇ hθ).lift (S.rationalPoints.cutoffMeasure μ)
          (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ φ)) y) := by
  obtain ⟨L, hL⟩ := W.exists_modDatum_eq_clm h𝔪 Ψ
  obtain ⟨hI, hJ⟩ := integrable_and_integral_prod_smul_realPairWeil_one_mk_piTensor (Φ := Φ)
    (s := s) (γ := γ) (γ' := γ') hν' hα hαi
  set p : InfinitePlace E → FockSpace (pairSigns s' s) → FockSpace (pairSigns s' s) := fun w u ↦
    ∫ g, k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) u ∂μs w
  have hpt (z : infiniteAdelicUnitaryGroup E s') :
      (∏ w, α w (Φ.unitaryAt w s' z)) •
          (W.pairThetaKernel a b h₄ h₇ hθ).ω (1, ofInfinite E s' z)
            (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ fun w ↦ p w (φ w))) =
        L ((∏ w, α w (Φ.unitaryAt w s' z)) •
          realPairWeil Φ s s' γ γ' (1, z) (piTensor _ _ fun w ↦ p w (φ w))) := by
    rw [pairThetaKernel_omega, ← map_one (ofInfinite E s),
      W.pairWeilRep_ofInfinite_modDatum h𝔪 ha hb, hL, map_smul]
  have hint := (L.integrable_comp hI).congr (.of_forall fun z ↦ (hpt z).symm)
  rw [← W.lift_modDatum_piTensor_integral_eq hθ h𝔪 Ψ ha hb hν hk he hy hyd hv,
    ← W.lift_modDatum_piTensor_integral_eq hθ h𝔪 Ψ ha hb hν hk he hy hyd hφ,
    (W.pairThetaKernel a b h₄ h₇ hθ).infiniteConv_lift _ hyd
      y.continuous.aestronglyMeasurable hint]
  congr 1
  simp only [hpt]
  rw [L.integral_comp_comm hI, hJ, hL]
  exact congrArg L (congrArg _ (funext hbump))

include ha hb in
/-- The integrand of the convolution in `lift_modDatum_piTensor_eq_infiniteConv` is integrable:
`z ↦ (∏_w α_w(z_w)) L_{⊗φ} y (g (z, 1))` is integrable for every `g`. -/
theorem integrable_mul_lift_modDatum_piTensor
    (hν : MeasurePreserving (Φ.placeEquiv s) ν (Measure.pi μs))
    (hν' : MeasurePreserving (Φ.placeEquiv s') ν' (Measure.pi μt))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
    (hk : ∀ w, Continuous (k w)) (he : Integrable (fun x ↦ ∏ w, k w (Φ.unitaryAt w s x)) ν)
    {y : S.BoundedAutomorphicFunction}
    (hy : y ∈ S.formsOfType ν fun x ↦ ∏ w, k w (Φ.unitaryAt w s x)) (hyd : S.HasRapidDecay y)
    {φ : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hφ : ∀ w, Integrable
      (fun g ↦ k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (φ w)) (μs w))
    {α : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)) → ℂ}
    (hα : ∀ w, Continuous (α w))
    (hαi : ∀ w, Integrable (fun g ↦ α w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1)
      (∫ g, k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (φ w) ∂μs w)) (μt w))
    (g : adelicUnitaryGroup E s') :
    Integrable (fun z ↦ (∏ w, α w (Φ.unitaryAt w s' z)) *
      (W.pairThetaKernel a b h₄ h₇ hθ).lift (S.rationalPoints.cutoffMeasure μ)
        (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ φ)) y (g * ofInfinite E s' z)) ν' := by
  obtain ⟨L, hL⟩ := W.exists_modDatum_eq_clm h𝔪 Ψ
  obtain ⟨hI, -⟩ := integrable_and_integral_prod_smul_realPairWeil_one_mk_piTensor (Φ := Φ)
    (s := s) (γ := γ) (γ' := γ') hν' hα hαi
  obtain ⟨M, hM⟩ := (W.pairThetaKernel a b h₄ h₇ hθ).exists_continuousLinearMap_lift
    (S.rationalPoints.cutoffMeasure μ) hyd y.continuous.aestronglyMeasurable
  refine ((M g).integrable_comp (L.integrable_comp hI)).congr (.of_forall fun z ↦ ?_)
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [← W.lift_modDatum_piTensor_integral_eq hθ h𝔪 Ψ ha hb hν hk he hy hyd hφ,
    ThetaKernel.lift_mul_right, hM, pairThetaKernel_omega, ← map_one (ofInfinite E s),
    W.pairWeilRep_ofInfinite_modDatum h𝔪 ha hb, hL]

end Convolution

section Polynomial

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
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s')]
  [BorelSpace (infiniteAdelicUnitaryGroup E s')]
  {ν' : Measure (infiniteAdelicUnitaryGroup E s')}
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  {μt : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μt w)]

open _root_.MvPolynomial in
/-- **Lifts by polynomial vectors are real convolutions of the lift by a product of local
polynomials**: with the hypotheses of `lift_modDatum_piTensor_integral_eq` on the source kernel
`∏_w k_w(x_w)`, write `p_w u = ∫ k_w(g⁻¹) ω_w(g, 1) u dg`, and let `φ_w` be polynomials at the
infinite places such that for every monomial `X^c` and every place `w` there is a continuous
integrable `α` with `p_w v_{X^c} = ∫ α(g) ω_w(1, g) p_w v_{φ_w} dg`. Then for every polynomial `Q`
there is one integrable `α` on `G_∞(s′)` such that, for all characters of weights `γ`, `γ′`, all
conjugation-free `𝔪`, all `Ψ` and all forms `y` of type `∏_w k_w(x_w)` and of rapid decay, the
lift of `y` by the datum of `v_Q` is the right convolution with `α` of its lift by the datum of
`v_{∏_w φ_w}`. -/
theorem exists_integrable_forall_lift_modDatum_polyVector_eq_infiniteConv
    (hν : MeasurePreserving (Φ.placeEquiv s) ν (Measure.pi μs))
    (hν' : MeasurePreserving (Φ.placeEquiv s') ν' (Measure.pi μt))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
    (hk : ∀ w, Continuous (k w)) (he : Integrable (fun x ↦ ∏ w, k w (Φ.unitaryAt w s x)) ν)
    (hpk : ∀ w u, Integrable
      (fun g ↦ k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) u) (μs w))
    (φ : InfinitePlace E → MvPolynomial (n' × n) ℂ)
    (hbump : ∀ (c : n' × n →₀ ℕ) (w : InfinitePlace E),
      ∃ α : unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)) → ℂ,
        Continuous α ∧ Integrable α (μt w) ∧
        Integrable (fun g ↦ α g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1)
          (∫ g, k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g)
            (polyVector _ (φ w)) ∂μs w)) (μt w) ∧
        ∫ g, k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g)
            (polyVector _ (monomial c 1)) ∂μs w =
          ∫ g, α g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1)
            (∫ g, k w g⁻¹ • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g)
              (polyVector _ (φ w)) ∂μs w) ∂μt w)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ α : infiniteAdelicUnitaryGroup E s' → ℂ, Integrable α ν' ∧
      ∀ {a b : normOneAutomorphicCharacters E}
        (_ : ∀ u : normOneIdeles (maximalRealSubfield E) E,
          IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
            (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
        (_ : ∀ u : normOneIdeles (maximalRealSubfield E) E,
          IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
            (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
        {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
        (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
        {y : S.BoundedAutomorphicFunction},
        y ∈ S.formsOfType ν (fun x ↦ ∏ w, k w (Φ.unitaryAt w s x)) → S.HasRapidDecay y →
        (W.pairThetaKernel a b h₄ h₇ hθ).lift (S.rationalPoints.cutoffMeasure μ)
            (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (polyVector _ Q)) y =
          infiniteConv ν' α ((W.pairThetaKernel a b h₄ h₇ hθ).lift
            (S.rationalPoints.cutoffMeasure μ) (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ
              (polyVector _ (∏ w, rename (fun i ↦ (w, i)) (φ w)))) y) := by
  classical
  choose α hαc hαI hαi hαeq using hbump
  set A : (InfinitePlace E × n' × n →₀ ℕ) → infiniteAdelicUnitaryGroup E s' → ℂ :=
    fun c z ↦ ∏ w, α (c.curry w) w (Φ.unitaryAt w s' z)
  have hA (c : InfinitePlace E × n' × n →₀ ℕ) : Integrable (A c) ν' :=
    ((hν'.integrable_comp_emb (Φ.placeEquiv s').toHomeomorph.measurableEmbedding).2
      (Integrable.fintype_prod_dep (f := fun w ↦ α (c.curry w) w) fun w ↦ hαI _ w)).congr
      (.of_forall fun z ↦ by simp [A])
  refine ⟨fun z ↦ ∑ c ∈ Q.support, Q.coeff c * A c z,
    integrable_finsetSum _ fun c _ ↦ (hA c).const_mul _, ?_⟩
  intro a b ha hb 𝔪 h𝔪 Ψ y hy hyd
  rw [← piTensor_polyVector]
  obtain ⟨L, hL⟩ := W.exists_modDatum_eq_clm h𝔪 Ψ
  obtain ⟨M, hM⟩ := (W.pairThetaKernel a b h₄ h₇ hθ).exists_continuousLinearMap_lift
    (S.rationalPoints.cutoffMeasure μ) hyd y.continuous.aestronglyMeasurable
  set F := (W.pairThetaKernel a b h₄ h₇ hθ).lift (S.rationalPoints.cutoffMeasure μ)
    (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (piTensor _ _ fun w ↦ polyVector _ (φ w))) y
  have hconv (c : InfinitePlace E × n' × n →₀ ℕ) :
      (W.pairThetaKernel a b h₄ h₇ hθ).lift (S.rationalPoints.cutoffMeasure μ)
          (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (polyVector _ (monomial c 1))) y =
        infiniteConv ν' (A c) F := by
    rw [monomial_eq_prod_rename_curry, ← piTensor_polyVector]
    exact W.lift_modDatum_piTensor_eq_infiniteConv hθ h𝔪 Ψ ha hb hν hν' hk he hy hyd
      (fun w ↦ hpk w _) (fun w ↦ hpk w _) (fun w ↦ hαc _ w) (fun w ↦ hαi _ w) (fun w ↦ hαeq _ w)
  have hint (c : InfinitePlace E × n' × n →₀ ℕ) (g : adelicUnitaryGroup E s') :
      Integrable (fun z ↦ A c z * F (g * ofInfinite E s' z)) ν' := by
    exact W.integrable_mul_lift_modDatum_piTensor hθ h𝔪 Ψ ha hb hν hν' hk he hy hyd
      (fun w ↦ hpk w _) (fun w ↦ hαc _ w) (fun w ↦ hαi _ w) g
  funext g
  have hQ : polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) Q =
      ∑ c ∈ Q.support, Q.coeff c • polyVector _ (monomial c 1) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← smul_monomial_one, map_smul]
  rw [hM, hQ, hL, map_sum, map_sum, infiniteConv_apply]
  simp only [map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun c _ ↦ (hint c g).const_mul _]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_const_mul, ← hL, ← hM, hconv c, infiniteConv_apply]

end Polynomial

end TauCeti.WeilData
