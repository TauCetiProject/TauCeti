/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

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

Both are proved once, for any family of data and maps whose coefficient fields are glued from
those of `D_u` and of the rotated operator of the linearized operator along a cylinder of an
`s`-dependent Hamiltonian
(`SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`,
`SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_of_glued`). The
pre-glued pair of pants with fixed data is one instance; a pair of pants glued to a continuation
cylinder is another (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing`).

**On `W^{1,p}`.** The Newton iteration itself runs on `W^{1,p}_0(S)`, `p > 2`, of the cylindrical
metric `ρ (ds² + dt²)`, where `D_{w_R}` is realized into `Lᵖ(S, ρ ds dt)`
(`TauCeti.SymplecticForm.floerConformalW1pOperator`). The same conclusion holds there, for every
`2 ≤ p < ∞`: if `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded
right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`
(`SymplecticForm.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`).
This is the hypothesis of the gluing theorems of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing`. The proof applies the linear
gluing estimate on `W^{1,p}`,
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`, to the same
coefficient fields. Its ends are compared through the `W^{1,p}` jet coefficient of the transfer,
which is `(r √ρ)^(2/p - 1)` times the jet coefficient of the transfer
(`TauCeti.ConformalBandChart.areaTransferCoeff_def`). This factor is at most `1`, since
`r √ρ ≥ 2π`, and far out on the end it tends to a positive constant `k`, the power of the limit
`2π` or `2π √2` of `r √ρ`
(`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf`,
`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf`). So the
comparison on `W^{1,2}` gives the comparison on `W^{1,p}` with the rotated cylinder operator
multiplied by `k`, which has the right inverse of `D_v` preceded by `k⁻¹ (a' - b' J_t(v))`
(`SymplecticForm.exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued`).

## Main results

* `SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`
  and `SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_of_glued`:
  uniformly bounded right inverses and additivity of the index for glued coefficient fields.
* `SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`:
  for every large `R` the linearized operator along the pre-glued pair of pants has a right
  inverse of norm at most a constant independent of `R`.
* `SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd`: for
  every large `R` the linearized operator along the pre-glued pair of pants is Fredholm, with
  index `ind D_u + ind D_v`.
* `eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd`, in the
  namespace `TauCeti.SymplecticForm`: for regular `u` and `v` and every large `R`, the kernel
  along the pre-glued pair of pants has dimension `dim ker D_u + dim ker D_v`.
* `SymplecticForm.exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued` and
  `SymplecticForm.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`:
  the same uniformly bounded right inverses on `W^{1,p}`, `2 ≤ p < ∞`.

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

/-- **Uniformly bounded right inverses from a glued coefficient field.** Let `v` be a `C¹` map of
the cylinder along which the coefficient field `D_v` on jets of the Floer data
`(J_t, 0, H_{(s, t)})` is bounded, for a jointly `C²` Hamiltonian `H_{(s, t)}`, and let `N` be its
rotation `(a' + b' J_t(v)) D_v` by the end chart. Suppose that the coefficient field of the
linearized operator `D_u : W^{1,2}_0(S) → L²(S)` of the cylindrical weight is essentially bounded,
that it and `N` converge to the same limit along the end `q` and at `s = -∞`, and that for a family
of data `(J, K'_s(R), K'_t(R))` and of maps `w_R` the coefficient field of `D_{w_R}` is glued from
those of `D_u` and `N` at the end `q`, as
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate` proves along the
pre-glued pair of pants. If `D_u` and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses, then
there is a constant `C₁` such that for every large `R` the operator `D_{w_R}` has a right inverse of
norm at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued
    (ω : SymplecticForm V) (q : Puncture) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  -- The linear gluing estimate, with the right inverse of `D_v` after the inverse rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_endGluing q
    hM (hRot.clm_comp ∞ hFv) hMG hNG (Q₁ := Qu) (by rwa [floerConformalSobolevOperator_def] at hQu)
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
      (by rwa [floerSobolevOperator_def] at hQv)) B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hM'B hcore hend
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

/-- **The index is additive for a glued coefficient field.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`, with `D_u` and
`D_v` Fredholm instead of having bounded right inverses, for every large `R` the operator
`D_{w_R}` is Fredholm, and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_of_glued
    (ω : SymplecticForm V) (q : Puncture) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    (hDu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
            (w R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
              (w R)).index =
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index +
            (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v).index := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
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
    hM (hRot.clm_comp ∞ hFv) hMG hNG hDu
    (isFredholm_jetOperator_comp_comp hRot hRot' hFv hGG' hG'G hDv) B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B hcore hend
  rw [index_jetOperator_comp_comp hRot hRot' hFv hGG' hG'G] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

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
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued ω q hJq
    (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    hv hvB hM hMG hNG (Ks' := fun _ ↦ Ks) (Kt' := fun _ ↦ Kt) (w := preglueEnd q x u v) hglued
    hQu hQv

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
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact eventually_isFredholm_and_index_floerConformalSobolevOperator_of_glued ω q hJq
    (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    hv hvB hM hMG hNG (Ks' := fun _ ↦ Ks) (Kt' := fun _ ↦ Kt) (w := preglueEnd q x u v) hglued
    hDu hDv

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

/-! ### Uniformly bounded right inverses on `W^{1,p}` -/

/-- The bookkeeping of the end comparison on `W^{1,p}`: if `|a| ≤ 1`, `‖X - Y‖ ≤ δ / 2`,
`|a - b| ≤ δ / (2 (B + 1))` and `‖Y‖ ≤ B`, then `‖a • X - b • Y‖ ≤ δ`. -/
private theorem norm_smul_sub_smul_le_of_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a b δ B : ℝ} {X Y : E} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (ha : |a| ≤ 1)
    (hXY : ‖X - Y‖ ≤ δ / 2) (hab : |a - b| ≤ δ / (2 * (B + 1))) (hY : ‖Y‖ ≤ B) :
    ‖a • X - b • Y‖ ≤ δ := by
  have h₁ : |a| * ‖X - Y‖ ≤ δ / 2 := (mul_le_of_le_one_left (norm_nonneg _) ha).trans hXY
  have h₂ : |a - b| * ‖Y‖ ≤ δ / 2 := by
    calc |a - b| * ‖Y‖ ≤ δ / (2 * (B + 1)) * B :=
          mul_le_mul hab hY (norm_nonneg _) (by positivity)
      _ ≤ δ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  calc ‖a • X - b • Y‖ = ‖a • (X - Y) + (a - b) • Y‖ := by congr 1; module
    _ ≤ |a| * ‖X - Y‖ + |a - b| * ‖Y‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
    _ ≤ δ := by linarith

/-- For `2 ≤ p < ∞`, the factor `(r √ρ)^(2/p - 1)` by which the `W^{1,p}` jet coefficient of the
transfer along an end chart differs from that of the transfer is at most `1` in absolute value,
since `r √ρ ≥ 2π ≥ 1` and `2/p - 1 ≤ 0`. -/
private theorem abs_rpow_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_one
    (q : Puncture) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) (ζ : ℝ × ℝ) :
    |((positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) ^ (2 / p.toReal - 1)| ≤ 1 := by
  have he : 2 / p.toReal - 1 ≤ 0 := by
    have : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    rw [sub_nonpos, div_le_one (by linarith)]
    exact this
  have h1 := (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi).trans
    (two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 he

/-- Far out on the end `q`, every power `(r √ρ)^e` of the weighted conformal scale of the end chart
is uniformly close to a positive constant `k`, the power of its limit. -/
private theorem exists_pos_forall_exists_forall_le_abs_rpow_sub_le (q : Puncture) (e : ℝ) :
    ∃ k > 0, ∀ ε > 0, ∃ S, ∀ ζ : ℝ × ℝ, S ≤ ζ.1 →
      |((positiveEndBandChart q).scale ζ *
        √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) ^ e - k| ≤ ε := by
  obtain ⟨c, hc, hca⟩ : ∃ c, 0 < c ∧ Tendsto (fun ζ ↦ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) (comap Prod.fst atTop) (𝓝 c) := by
    by_cases hq : q = .inf
    · subst hq
      exact ⟨_, by positivity, tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf⟩
    · exact ⟨_, by positivity,
        tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf hq⟩
  refine ⟨c ^ e, Real.rpow_pos_of_pos hc e, fun ε hε ↦ ?_⟩
  have h := (hca.rpow_const (p := e) (Or.inl hc.ne')).eventually
    (Metric.closedBall_mem_nhds _ hε)
  rw [eventually_comap, eventually_atTop] at h
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun ζ hζ ↦ by simpa [Real.dist_eq] using hS ζ.1 hζ ζ rfl⟩

/-- Along a cylinder `v` along which the coefficient field `D_v` of the end datum is bounded by
`Bv`, the rotated field `(a' + b' J_t(v)) D_v` is bounded by `(1 + Bv) Bv`. -/
private theorem norm_endModelRotation_comp_floerJetCoeff_le (ω : SymplecticForm V) (q : Puncture)
    {Jq : ℝ → V → AlmostComplexStructure V} {Hv : ℝ × ℝ → V → ℝ} {v : ℝ × ℝ → V} {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) (s t : ℝ) :
    ‖(endModelRotation q (fun t' ↦ Jq t' (v (s, t'))) (s, t)).comp
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v (s, t))‖ ≤ (1 + Bv) * Bv := by
  have hJb : ‖(Jq t (v (s, t))).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
    (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v (s, t) ▸
      hvB (s, t))
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans (hvB 0)
  exact (opNorm_comp_le _ _).trans (mul_le_mul ((norm_endModelRotation_le _ _ _).trans
    (by simpa using hJb)) (hvB _) (norm_nonneg _) (by positivity))

/-- **The end of `D_u` read through the `W^{1,p}` transfer.** If the coefficient field of `D_u`,
read through the transfer along the end chart of `q`, tends to `G` uniformly on `[0, 1]`, with `G`
bounded there by `B`, then read through the `W^{1,p}` transfer it tends to `k G`, for the limit `k`
of the factor `(r √ρ)^(2/p - 1)` between the two jet coefficients. -/
private theorem tendstoUniformlyOn_floerConformalJetCoeff_comp_areaTransferCoeff
    (ω : SymplecticForm V) (q : Puncture) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    {B : ℝ} (hB : 0 ≤ B) (hGB : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t‖ ≤ B) {k : ℝ}
    (hk : ∀ ε > 0, ∃ S, ∀ ζ : ℝ × ℝ, S ≤ ζ.1 →
      |((positiveEndBandChart q).scale ζ *
        √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) ^ (2 / p.toReal - 1) - k| ≤ ε) :
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
      (positiveEndChart q (s, t))).comp
        ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t)))
      (k • G) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at hMG ⊢
  intro ε hε
  obtain ⟨S, hS⟩ := hk (ε / 2 / (2 * (B + 1))) (by positivity)
  filter_upwards [hMG (ε / 2 / 2) (by positivity), eventually_ge_atTop S] with s hs hsS t ht
  have hst := hs t ht
  rw [dist_comm, dist_eq_norm] at hst
  rw [dist_comm, dist_eq_norm, ConformalBandChart.areaTransferCoeff_def, comp_smul, Pi.smul_apply]
  exact (norm_smul_sub_smul_le_of_le (by positivity) hB
    (abs_rpow_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_one q hp hpt _) hst.le
    (hS _ hsS) (hGB t ht)).trans_lt (half_lt_self hε)

/-- **The rotated cylinder operator multiplied by a constant has a right inverse.** If
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` has a bounded right inverse, then so does the operator with the
coefficient field `k (a' + b' J_t(v)) D_v`, `k ≠ 0`: the right inverse of `D_v` preceded by
multiplication by `k⁻¹ (a' - b' J_t(v))`. -/
private theorem exists_comp_jetOperator_smul_endModelRotation_comp_eq_id (ω : SymplecticForm V)
    (q : Puncture) {p : ℝ≥0∞} [Fact (1 ≤ p)] {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) {k : ℝ} (hk : k ≠ 0)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ Q : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      ((jetOperator p StripSobolev.stripMeasure fun ζ ↦
        ((k • fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp (CylinderSobolev.W1p V p).subtypeL).comp Q =
        ContinuousLinearMap.id ℝ _ := by
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  have hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      ((k • fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ζ).comp
        ((k⁻¹ • fun ζ ↦ endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) ζ) =
          ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, smul_comp, comp_smul, smul_smul, mul_inv_cancel₀ hk,
        one_smul, endModelRotation_comp_endModelRotation_neg]
  exact ⟨_, jetOperator_comp_comp_operatorMultiplication_eq_id (hRot.const_smul k)
    (hRot'.const_smul k⁻¹) hFv hGG' (by rwa [floerSobolevOperator_def] at hQv)⟩

/-- **Uniformly bounded right inverses on `W^{1,p}` from a glued coefficient field.** Let
`2 ≤ p < ∞`. Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`, with right
inverses of `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric and of
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` instead of their `W^{1,2}` realizations, there is a constant `C₁` such
that for every large `R` the operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` has a right
inverse of norm at most `C₁`. The coefficient fields are compared through the `W^{1,2}` transfer,
as along the pre-glued pair of pants; the `W^{1,p}` transfer differs from it by the factor
`(r √ρ)^(2/p - 1)`, which tends to a positive constant far out on the end. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued
    (ω : SymplecticForm V) (q : Puncture) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {Qu : Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous (U := thricePuncturedSphereReal)
    (ρ := cylindricalWeight)
  -- The `W^{1,p}` jet coefficient of the transfer is `a^e` times that of the `W^{1,2}` transfer,
  -- for the weighted conformal scale `a = r √ρ` and `e = 2 / p - 1`; `|a^e| ≤ 1`, and far out on
  -- the end `a^e` is close to a constant `k > 0`.
  obtain ⟨k, hk, hS⟩ := exists_pos_forall_exists_forall_le_abs_rpow_sub_le q (2 / p.toReal - 1)
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans (hvB 0)
  have hBN : 0 ≤ (1 + Bv) * Bv := by positivity
  -- The rotated cylinder field is bounded by `(1 + Bv) Bv`, and so is its limit `G` on `[0, 1]`.
  have hNb := norm_endModelRotation_comp_floerJetCoeff_le ω q hvB
  have hGb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖G t‖ ≤ (1 + Bv) * Bv :=
    le_of_tendsto ((continuous_norm.tendsto _).comp (hNG.tendsto_at ht))
      (.of_forall fun s ↦ hNb s t)
  -- `k` times the rotated cylinder field tends to `k G`, as does the end of `D_u` read through the
  -- `W^{1,p}` transfer, and it has a right inverse.
  have hNG' : TendstoUniformlyOn (Function.curry fun ζ ↦
      ((k • fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) (k • G) atBot (Icc 0 1) := by
    convert hNG.const_smul k using 1
    funext s t
    simp only [Function.curry_apply, Pi.smul_apply, smul_comp]
  obtain ⟨Q₂, hQ₂⟩ :=
    exists_comp_jetOperator_smul_endModelRotation_comp_eq_id ω q hJq hHv hv hvB hk.ne' hQv
  -- The linear gluing estimate on `W^{1,p}`.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p
    q hp hpt (hM.mono_ac_top hac) ((hRot.const_smul k).clm_comp ∞ hFv)
    (tendstoUniformlyOn_floerConformalJetCoeff_comp_areaTransferCoeff ω q hp hpt hMG hBN hGb hS)
    hNG' (by rwa [floerConformalW1pOperator_def] at hQu) hQ₂ B
  obtain ⟨S, hS'⟩ := hS (δ / (2 * ((1 + Bv) * Bv + 1))) (by positivity)
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued (δ / 2) (half_pos hδ), eventually_ge_atTop R₀, eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hR hRS
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ (hM'.mono_ac_top hac) (hac.ae_le hM'B)
    (hac.ae_le (hcore.mono fun z hz hzR ↦ (hz hzR).trans (half_le_self hδ.le)))
    (hend.mono fun ζ hζ hRζ ↦ by
      rw [ConformalBandChart.areaTransferCoeff_def, comp_smul, Pi.smul_apply, smul_comp]
      exact norm_smul_sub_smul_le_of_le hδ.le hBN
        (abs_rpow_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_one q hp hpt ζ)
        (hζ hRζ) (hS' ζ (hRS.trans hRζ)) (hNb _ _))
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

/-- **Uniformly bounded right inverses on `W^{1,p}` along the pre-glued pair of pants.** Let
`2 ≤ p < ∞`. Let `u` be a map of the pair of pants `S = ℂ ∖ {0, 1}`, `C¹` on `S`, which beyond the
height `T₀ ≥ 2` of its end `q` solves the Floer equation for structures `J_q(t)` and the
pair-of-pants perturbation of period-one `C²` Hamiltonians `H_q`, and let `v` be a `C¹` Floer
cylinder of the end datum `H'_q(t) dt`, of period one in `t`, with essentially bounded
coefficients. Suppose that `U = u ∘ φ'_q` converges to an orbit `x` in `C¹` at the exponential rate
`κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the linearized operators
`D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then there is a constant `C₁` such that
for every large gluing parameter `R` the linearized operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` has a right inverse of norm at most `C₁`. These are the right inverses
that the Newton iteration of gluing takes as its hypothesis for `p > 2`. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd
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
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued ω q hp hpt hJq
    (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    hv hvB hM hMG hNG (Ks' := fun _ ↦ Ks) (Kt' := fun _ ↦ Kt) (w := preglueEnd q x u v) hglued
    hQu hQv

end TauCeti.SymplecticForm
