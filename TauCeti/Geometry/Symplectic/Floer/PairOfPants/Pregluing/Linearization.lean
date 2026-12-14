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
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# The linearized operator along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let
`v` be a Floer cylinder breaking off its end `q` at a one-periodic orbit `x`, read in the positive
end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`): `U = u ∘ φ'_q` converges to `x` as `s → ∞`
and `v` converges to `x` as `s → -∞`, both in `C¹` at an exponential rate. Gluing the broken
configuration `(u, v)` starts from the pre-glued pair of pants `w_R = preglueEnd q x u v R`
(`TauCeti.Floer.preglueEnd`), which is `u` up to the height `R - 1` of the end `q` and the
translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that corrects `w_R` to a solution
works on `W^{1,p}` for `p > 2`, and needs a right inverse of the linearized operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) whose norm does not depend on `R`.

This file first develops the `L²` theory of the linearized operator
`D_{w_R} : W^{1,2}_0(S) → L²(S)` of the cylindrical weight
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`): its right inverses, index and kernel.
It proves that if `D_u` and the linearized operator `D_v : W^{1,2}(ℝ × S¹) → L²` of the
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
(`TauCeti.Floer.isFredholm_and_index_jetOperator_endModelRotation_comp`).

The right inverses on `W^{1,2}`, the additivity of the index and the dimension of the kernel are
proved once, for any family of data and maps whose coefficient fields are glued from those of
`D_u` and of the rotated operator of the linearized operator along a cylinder of an `s`-dependent
Hamiltonian
(`SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`,
`SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_of_glued`,
`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_of_glued`, in the
namespace `TauCeti.SymplecticForm`). The
pre-glued pair of pants with fixed data is one instance; a pair of pants glued to a continuation
cylinder is another (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing`).

The file then proves the uniformly bounded right inverses that the Newton iteration uses, on
`W^{1,p}` for `2 ≤ p < ∞`: if the realizations `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the
cylindrical metric and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then so does
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` for every large `R`, with a bound independent of `R`
(`SymplecticForm.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`). These
are the right inverses that the conditional gluing theorem
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add` takes as
its hypothesis. The proof applies the linear gluing estimate on `W^{1,p}`,
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`, to the same glued
coefficient fields. That estimate compares the ends through the jet coefficient of the `W^{1,p}`
transfer (`TauCeti.ConformalBandChart.areaTransferCoeff`), which is `(r √ρ) ^ (2 / p - 1)` times the
jet coefficient of the `W^{1,2}` transfer, for the conformal factor `r √ρ` of the cylindrical metric
read in the end chart. Far out on the end `r √ρ` tends to a constant
(`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf`,
`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf`), so the
comparison on `W^{1,2}` gives the one on `W^{1,p}` with the cylinder piece multiplied by the
limit of `(r √ρ) ^ (2 / p - 1)`. These right inverses are likewise proved for any family with
glued coefficient fields
(`SymplecticForm.exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued`).

## Main results

* `SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`,
  `SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_of_glued` and
  `eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_of_glued`, in the
  namespace `TauCeti.SymplecticForm`: uniformly bounded right inverses, additivity of the index
  and of the dimension of the kernel for glued coefficient fields.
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
  `SymplecticForm.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`: the
  uniformly bounded right inverses on `W^{1,p}`, `2 ≤ p < ∞`.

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
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation `a' + b' J_t(v)` is invertible, so rotating `D_v` keeps it Fredholm of the same
  -- index.
  obtain ⟨hDv', hindv⟩ :=
    isFredholm_and_index_jetOperator_endModelRotation_comp q hRot hRot' hFv hDv
  -- The index additivity of the linear gluing at the end `q`.
  obtain ⟨δ, hδ, R₀, hglue⟩ := exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq q
    hM (hRot.clm_comp ∞ hFv) hMG hNG hDu hDv' B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B hcore hend
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

/-- **The kernel dimension is additive for a glued coefficient field.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`, suppose moreover
that the kernels of `D_u` and `D_v` are finite-dimensional, as they are along regular pieces. Then
for every large `R` the kernel of `D_{w_R}` is finite-dimensional, and
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_of_glued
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
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
            (w R)).ker ∧
        Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R)
              (Kt' R) (w R)).ker =
          Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
              cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator 2
              (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker := by
  -- A right inverse makes each piece onto, hence Fredholm of index the dimension of its kernel.
  have hsu := surjective_of_comp_eq_id hQu
  have hsv := surjective_of_comp_eq_id hQv
  obtain ⟨C₁, hQ⟩ := exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued
    ω q hJq hHv hv hvB hM hMG hNG hglued hQu hQv
  filter_upwards [eventually_isFredholm_and_index_floerConformalSobolevOperator_of_glued ω q hJq
    hHv hv hvB hM hMG hNG hglued (IsFredholm.of_surjective hsu) (IsFredholm.of_surjective hsv),
    hQ] with R ⟨hFw, hind⟩ ⟨Q, hQR, _⟩
  -- The index of the onto operator along `w_R` is the dimension of its kernel.
  have := hFw.finite_ker
  refine ⟨this, ?_⟩
  rw [index_of_surjective _ (surjective_of_comp_eq_id hQR), index_of_surjective _ hsu,
    index_of_surjective _ hsv] at hind
  exact_mod_cast hind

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
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_of_glued ω q hJq
    (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    hv hvB hM hMG hNG (Ks' := fun _ ↦ Ks) (Kt' := fun _ ↦ Kt) (w := preglueEnd q x u v) hglued
    hQu hQv

/-! ### Uniformly bounded right inverses on `W^{1,p}` -/

/-- Far out on the end `q`, the factor `(r √ρ) ^ (2 / p - 1)` by which the `W^{1,p}` jet coefficient
of the transfer along the end chart differs from that of the `W^{1,2}` transfer tends to a positive
limit `l`, uniformly in the angular coordinate. -/
private theorem exists_pos_forall_abs_positiveEndBandChart_scale_mul_sqrt_rpow_sub_lt
    (q : Puncture) (r : ℝ) :
    ∃ l > 0, ∀ ε > 0, ∃ S, ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → |((positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) ^ r - l| < ε := by
  obtain ⟨c, hc, hlim⟩ : ∃ c > 0, Tendsto (fun ζ ↦ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) (comap Prod.fst atTop) (𝓝 c) := by
    by_cases hq : q = Puncture.inf
    · subst hq
      exact ⟨_, by positivity, tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf⟩
    · exact ⟨_, by positivity,
        tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf hq⟩
  refine ⟨c ^ r, Real.rpow_pos_of_pos hc r, fun ε hε ↦ ?_⟩
  have h := Metric.tendsto_nhds.1 (hlim.rpow_const (p := r) (Or.inl hc.ne')) ε hε
  rw [eventually_comap, eventually_atTop] at h
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun ζ hζ ↦ by simpa only [Real.dist_eq] using hS ζ.1 hζ ζ rfl⟩

omit [FiniteDimensional ℝ V] in
/-- **From the `W^{1,2}` to the `W^{1,p}` transfer, at a point of the end.** Let `p ≥ 2`. The jet
coefficient of the `W^{1,p}` transfer along the end chart is `a = (r √ρ) ^ (2 / p - 1)` times that
of the `W^{1,2}` transfer, and `0 ≤ a ≤ 1`. So if a coefficient field read through the `W^{1,2}`
transfer at `ζ` is within `δ / 2` of a map `Y` of norm at most `K`, and `a` is within
`δ / (2 (K + 1))` of `l`, then read through the `W^{1,p}` transfer it is within `δ` of `l Y`. -/
private theorem norm_comp_areaTransferCoeff_sub_smul_le (q : Puncture) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hpt : p ≠ ∞) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (M : V × V × V →L[ℝ] W) {Y : V × V × V →L[ℝ] W} {l K δ : ℝ} {ζ : ℝ × ℝ} (hK : ‖Y‖ ≤ K)
    (hδ : 0 < δ)
    (hMY : ‖M.comp ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) - Y‖ ≤
      δ / 2)
    (hl : |((positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) ^ (2 / p.toReal - 1) - l| <
        δ / (2 * (K + 1))) :
    ‖M.comp ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
      l • Y‖ ≤ δ := by
  set a := ((positiveEndBandChart q).scale ζ *
    √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) ^ (2 / p.toReal - 1)
  set X := M.comp ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  -- The factor `a` lies in `[0, 1]`, since `r √ρ ≥ 2π ≥ 1` and `2 / p - 1 ≤ 0`.
  have he : 2 / p.toReal - 1 ≤ 0 := by
    have h2 : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    rw [sub_nonpos, div_le_one (by linarith)]
    exact h2
  have ha0 : 0 ≤ a := Real.rpow_nonneg (mul_nonneg ((positiveEndBandChart q).scale_pos ζ).le
    (Real.sqrt_nonneg _)) _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    ((by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi).trans
      (two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)) he
  have hsplit : M.comp ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight
      (fun _ ↦ 1) ζ) - l • Y = a • (X - Y) + (a - l) • Y := by
    rw [ConformalBandChart.areaTransferCoeff_def, ContinuousLinearMap.comp_smul]
    module
  rw [hsplit]
  calc ‖a • (X - Y) + (a - l) • Y‖ ≤ a * ‖X - Y‖ + |a - l| * ‖Y‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
        rw [abs_of_nonneg ha0]
    _ ≤ 1 * (δ / 2) + δ / (2 * (K + 1)) * K := by gcongr
    _ ≤ δ := by
        have : δ / (2 * (K + 1)) * K ≤ δ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        linarith

omit [FiniteDimensional ℝ V] in
/-- **Ends read through the `W^{1,p}` transfer.** If a coefficient field `M` on `S`, read along the
end chart through the jet coefficient of the `W^{1,2}` transfer, converges to a bounded limit `G(t)`
as `s → ∞`, uniformly for `t ∈ [0, 1]`, and the factor `(r √ρ) ^ (2 / p - 1)` tends to `l`, then
read through the jet coefficient of the `W^{1,p}` transfer it converges to `l G(t)`. -/
private theorem tendstoUniformlyOn_comp_areaTransferCoeff (q : Puncture) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hpt : p ≠ ∞) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W} {K l : ℝ}
    (hGK : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t‖ ≤ K)
    (hl : ∀ ε > 0, ∃ S, ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → |((positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) ^ (2 / p.toReal - 1) - l| < ε)
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t)))
        (fun t ↦ l • G t) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at hMG ⊢
  intro ε hε
  have hK : 0 ≤ K := (norm_nonneg _).trans (hGK 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨S, hS⟩ := hl (ε / 2 / (2 * (K + 1))) (by positivity)
  filter_upwards [hMG (ε / 4) (by positivity), eventually_ge_atTop S] with s hs hsS t ht
  have h := hs t ht
  rw [dist_comm, dist_eq_norm] at h ⊢
  exact (norm_comp_areaTransferCoeff_sub_smul_le q hp hpt _ (hGK t ht) (half_pos hε)
    (by linarith) (hS (s, t) hsS)).trans_lt (half_lt_self hε)

/-- **Uniformly bounded right inverses on `W^{1,p}` from a glued coefficient field.** Let
`2 ≤ p < ∞`. Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`, with the linearized
operators `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` having bounded right inverses instead of their `W^{1,2}` realizations,
there is a constant `C₁` such that for every large `R` the operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` has a right inverse of norm at most `C₁`.

The coefficient fields are compared through the jet coefficient of the `W^{1,2}` transfer, as
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate` provides them.
The `W^{1,p}` jet coefficient of the transfer is that one times `(r √ρ) ^ (2 / p - 1)`, which tends
to a positive constant `l` along the end, so the cylinder piece on `W^{1,p}` is `l` times the
rotated operator of `D_v`. -/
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
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans (hvB 0)
  have hNB := norm_endModelRotation_comp_floerJetCoeff_le ω (q := q) hvB
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous (U := thricePuncturedSphereReal)
    (ρ := cylindricalWeight)
  -- The factor `(r √ρ) ^ (2 / p - 1)` between the two transfers tends to `l > 0` along the end.
  obtain ⟨l, hl, hal⟩ :=
    exists_pos_forall_abs_positiveEndBandChart_scale_mul_sqrt_rpow_sub_lt q (2 / p.toReal - 1)
  -- The limit `G` is bounded on `[0, 1]`, as a uniform limit of the bounded rotated field.
  have hGB : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t‖ ≤ (1 + Bv) * Bv + 1 := fun t ht ↦ by
    obtain ⟨s, hs⟩ := (Metric.tendstoUniformlyOn_iff.1 hNG 1 one_pos).exists
    have h := hs t ht
    rw [dist_eq_norm] at h
    exact ((norm_le_norm_sub_add _ _).trans (add_le_add h.le (hNB (s, t)))).trans_eq
      (add_comm _ _)
  -- The pieces on `W^{1,p}`: the cylinder field is `l` times the rotated field.
  have hMG' := tendstoUniformlyOn_comp_areaTransferCoeff q hp hpt hGB hal hMG
  have hNG' : TendstoUniformlyOn (Function.curry fun ζ ↦
      (l • endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) (fun t ↦ l • G t) atBot (Icc 0 1) :=
    ((uniformContinuous_const_smul l).comp_tendstoUniformlyOn hNG).congr
      (.of_forall fun s t _ ↦ by simp [ContinuousLinearMap.smul_comp])
  have hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      (l • endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (l⁻¹ • endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) = ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        mul_inv_cancel₀ hl.ne', one_smul, endModelRotation_comp_endModelRotation_neg]
  -- The linear gluing estimate on `W^{1,p}`, with the right inverse of `D_v` after the inverse of
  -- the rescaled rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ :=
    Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p q hp hpt
      (hM.mono_ac_top hac) ((hRot.const_smul l).clm_comp ∞ hFv) hMG' hNG'
      (Q₁ := Qu) (by rwa [floerConformalW1pOperator_def] at hQu)
      (jetOperator_comp_comp_operatorMultiplication_eq_id (hRot.const_smul l)
        (hRot'.const_smul l⁻¹) hFv hGG' (by rwa [floerSobolevOperator_def] at hQv)) B
  -- The glued fields of the `W^{1,2}` comparison, within `δ / 2`, are glued on `W^{1,p}`.
  obtain ⟨S, hS⟩ := hal (δ / (2 * ((1 + Bv) * Bv + 1))) (by positivity)
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued (δ / 2) (half_pos hδ), eventually_ge_atTop R₀, eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hR hRS
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ (hM'.mono_ac_top hac) (hac.ae_le hM'B)
    (hac.ae_le (hcore.mono fun z h hz ↦ (h hz).trans (by linarith)))
    (hend.mono fun ζ h hζ ↦ by
      rw [Pi.smul_apply, ContinuousLinearMap.smul_comp]
      exact norm_comp_areaTransferCoeff_sub_smul_le q hp hpt _ (hNB _) hδ (h hζ)
        (hS ζ (hRS.trans hζ)))
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

/-- **Uniformly bounded right inverses on `W^{1,p}` along the pre-glued pair of pants.** Let
`2 ≤ p < ∞`. Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, with the
linearized operators `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` having bounded right inverses, there is a constant `C₁` such that for
every large gluing parameter `R` the linearized operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` has a right inverse of norm at most `C₁`. For `p > 2` these are the
right inverses that the Newton iteration of gluing takes as its hypothesis
(`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`). -/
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
