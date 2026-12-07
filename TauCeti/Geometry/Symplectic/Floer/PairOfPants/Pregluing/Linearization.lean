/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Index
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# The linearized operator along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let
`v` be a Floer cylinder breaking off its end `q` at a one-periodic orbit `x`, read in the positive
end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`): `U = u ∘ φ'_q` converges to `x` as `s → ∞`
and `v` converges to `x` as `s → -∞`, both in `C¹` at an exponential rate. Gluing the broken
configuration `(u, v)` starts from the pre-glued pair of pants `w_R = preglueEnd q x u v R`
(`TauCeti.Floer.preglueEnd`), which is `u` up to the height `R - 1` of the end `q` and the
translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that corrects `w_R` to a solution
needs a right inverse of the linearized operator `D_{w_R} : W^{1,2}_0(S) → L²(S)` of the
cylindrical weight (`TauCeti.SymplecticForm.floerConformalSobolevOperator`) whose norm does not
depend on `R`.

This file proves that if `D_u` and the linearized operator `D_v : W^{1,2}(ℝ × S¹) → L²` of the
end datum along `v` (`TauCeti.SymplecticForm.floerSobolevOperator`) have bounded right inverses,
as they do for regular `u` and `v`, then so does `D_{w_R}` for every large `R`, with a bound
independent of `R`
(`SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`).
It also proves that the Fredholm index is additive: if `D_u` and `D_v` are Fredholm, then so is
`D_{w_R}` for every large `R`, and `ind D_{w_R} = ind D_u + ind D_v`
(`SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd`). When
`D_u` and `D_v` have bounded right inverses and finite-dimensional kernels, `D_{w_R}` is onto and
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`
(`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd`, in the
namespace `TauCeti.SymplecticForm`). These are the linear gluing estimate
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing` and the additivity of
the index under gluing at an end,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`, applied to the
coefficient fields of these operators. Their common hypotheses, that the coefficient field of
`D_{w_R}` is glued from those of `D_u` and of `D_v`, are checked in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient`
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`, in the namespace
`TauCeti.SymplecticForm`). There the cylinder piece is the coefficient field of `D_v` followed by
the rotation `a' + b' J_t(v)` of the end chart (`TauCeti.Floer.endModelRotation`). The rotated
operator has the right inverse of `D_v` preceded by multiplication by the inverse rotation
`a' - b' J_t(v)` (`TauCeti.Floer.endModelRotation_comp_endModelRotation_neg`). Since the rotation
is invertible on both sides (`TauCeti.Floer.endModelRotation_neg_comp_endModelRotation`), the
rotated operator is Fredholm of the same index as `D_v` when `D_v` is Fredholm
(`TauCeti.isFredholm_jetOperator_comp_comp`, `TauCeti.index_jetOperator_comp_comp`).

## Main results

* `SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`:
  for every large `R` the linearized operator along the pre-glued pair of pants has a right
  inverse of norm at most a constant independent of `R`.
* `SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd`: for
  every large `R` the linearized operator along the pre-glued pair of pants is Fredholm, with
  index `ind D_u + ind D_v`.
* `eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd`, in the
  namespace `TauCeti.SymplecticForm`: for regular `u` and `v` and every large `R`, the kernel
  along the pre-glued pair of pants has dimension `dim ker D_u + dim ker D_v`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators and the kernels of
  glued operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The rotated cylinder field is essentially bounded.** Along a `C¹` map `v` along which the
coefficient field `D_v` on jets of the end datum is bounded, the rotation `a' + b' J_t(v)` of the
end chart, its inverse `a' - b' J_t(v)` and the coefficient field of `D_v` are essentially
bounded on the cylinder. -/
theorem memLp_endModelRotation_and_floerJetCoeff (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} {q : Puncture} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv) :
    MemLp (fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ∞
        StripSobolev.stripMeasure ∧
      MemLp (fun ζ ↦ endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) ∞
        StripSobolev.stripMeasure ∧
      MemLp (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v) ∞ StripSobolev.stripMeasure :=
  memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q
    (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    hJq hv hvB

/-- **Uniformly bounded right inverses along the pre-glued pair of pants.** Let `u` be a map of the
pair of pants `S = ℂ ∖ {0, 1}`, `C¹` on `S`, which beyond the height `T₀ ≥ 2` of its end `q` solves
the Floer equation for structures `J_q(t)` and the pair-of-pants perturbation of period-one `C²`
Hamiltonians `H_q`, and let `v` be a `C¹` Floer cylinder of the end datum `H'_q(t) dt`, of period
one in `t`, with essentially bounded coefficients. Suppose that `U = u ∘ φ'_q` converges to an orbit
`x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the linearized
operators `D_u : W^{1,2}_0(S) → L²(S)` of the cylindrical weight and
`D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses, then there is a constant `C₁` such that
for every large gluing parameter `R` the linearized operator along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` has a right inverse of norm at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  -- The linear gluing estimate, with the right inverse of `D_v` after the inverse rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_endGluing q
    hM hN hMG hNG (Q₁ := Qu) (by rwa [floerConformalSobolevOperator_def] at hQu)
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
      (by rwa [floerSobolevOperator_def] at hQv)) B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hM'B hcore hend
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

/-- **The index along the pre-glued pair of pants is additive.** Let `u` be a map of the pair of
pants `S = ℂ ∖ {0, 1}`, `C¹` on `S`, which beyond the height `T₀ ≥ 2` of its end `q` solves the
Floer equation for structures `J_q(t)` and the pair-of-pants perturbation of period-one `C²`
Hamiltonians `H_q`, and let `v` be a `C¹` Floer cylinder of the end datum `H'_q(t) dt`, of period
one in `t`, with essentially bounded coefficients. Suppose that `U = u ∘ φ'_q` converges to an orbit
`x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the linearized
operators `D_u : W^{1,2}_0(S) → L²(S)` of the cylindrical weight and
`D_v : W^{1,2}(ℝ × S¹) → L²` are Fredholm, then for every large gluing parameter `R` the
linearized operator `D_{w_R}` along the pre-glued pair of pants `w_R = preglueEnd q x u v R` is
Fredholm, and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    (hDu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd q x u v R)).index =
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index +
            (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).index := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  -- The rotation `a' + b' J_t(v)` is invertible, so rotating `D_v` keeps it Fredholm of the same
  -- index.
  have hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) = ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ
  have hG'G : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      (endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ).comp
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) = ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The index additivity of the linear gluing at the end `q`.
  obtain ⟨δ, hδ, R₀, hglue⟩ := exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq q
    hM hN hMG hNG hDu (isFredholm_jetOperator_comp_comp hRot hRot' hFv hGG' hG'G hDv) B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B hcore hend
  rw [index_jetOperator_comp_comp hRot hRot' hFv hGG' hG'G] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

/-- **The kernel along the pre-glued pair of pants.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, suppose moreover
that the kernels of `D_u` and `D_v` are finite-dimensional, as they are along regular Floer pairs
of pants and cylinders between nondegenerate orbits. Then for every large gluing parameter `R` the
kernel of the linearized operator `D_{w_R}` along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` is finite-dimensional, and
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R)).ker ∧
        Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd q x u v R)).ker =
          Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
              cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator 2
              (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
                (fun p ↦ positiveEndHamiltonian H q p.2) v).ker := by
  -- A right inverse makes each piece onto, hence Fredholm of index the dimension of its kernel.
  have hsu := surjective_of_comp_eq_id hQu
  have hsv := surjective_of_comp_eq_id hQv
  obtain ⟨C₁, hQ⟩ := exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd
    ω hH q hHs hJq hJqp hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx'
    hdvx' hM hQu hQv
  filter_upwards [eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd
    ω hH q hHs hJq hJqp hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx'
    hdvx' hM
    (IsFredholm.of_surjective hsu) (IsFredholm.of_surjective hsv), hQ]
    with R ⟨hFw, hind⟩ ⟨Q, hQR, _⟩
  -- The index of the onto operator along `w_R` is the dimension of its kernel.
  have := hFw.finite_ker
  refine ⟨this, ?_⟩
  rw [index_of_surjective _ (surjective_of_comp_eq_id hQR), index_of_surjective _ hsu,
    index_of_surjective _ hsv] at hind
  exact_mod_cast hind

end TauCeti.SymplecticForm
