/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral
public import TauCeti.Analysis.Distribution.Flat.Simplex.Pushforward
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Distribution.Rectifiable.CubicalGrid
import TauCeti.Analysis.Distribution.Flat.Simplex.Boundary

/-!
# Integer rectifiability of top-dimensional Lipschitz simplex currents

For a Lipschitz map in equal Euclidean dimensions, the signed area formula identifies
the simplex current with a frame current in the fixed oriented orthonormal basis.
The integer weight counts the positive regular preimages minus the negative regular
preimages. This is the equal-dimensional case of the pushforward construction of
Federer and Fleming, *Normal and integral currents*.
-/

public noncomputable section

open MeasureTheory Filter Set TopologicalSpace TauCeti TestFunction Module ContinuousLinearMap
open scoped ENNReal NNReal Distributions BoundedContinuousFunction

namespace Distribution

variable {p : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin p))}
  {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {K : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin p)

private theorem integrableOn_det_fderiv_smul_of_bound (hf : LipschitzWith K f)
    {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    IntegrableOn (fun x ↦ (fderiv ℝ f x).det • g (f x)) (fullSimplex p) := by
  have hC : IntegrableOn (fun _ : E ↦ (K : ℝ) ^ p * |B|) (fullSimplex p) :=
    integrableOn_const (isCompact_fullSimplex p).measure_ne_top
  refine Integrable.mono hC (((measurable_det_fderiv ℝ f).smul
    (hg.comp hf.continuous.measurable)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  simp only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg K.coe_nonneg _) (abs_nonneg _))]
  have hdet : |(fderiv ℝ f x).det| ≤ (K : ℝ) ^ p := by
    rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det]
    exact (fderiv ℝ f x).normDet_le_norm_pow.trans
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) p)
  exact mul_le_mul hdet ((hB _).trans (le_abs_self _)) (abs_nonneg _) (by positivity)

/-- For a Lipschitz map in equal Euclidean dimensions, the signed fibre multiplicity of the
parameter simplex, counting positive regular preimages minus negative regular preimages, is
measurable and integrable. -/
theorem measurable_integrable_signedSimplexMultiplicity (hf : LipschitzWith K f) :
    let s := fullSimplex p
    let P := s ∩ {x | DifferentiableAt ℝ f x ∧ 0 < (fderiv ℝ f x).det}
    let N := s ∩ {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).det < 0}
    let θ : E → ℤ := fun y ↦ ((P ∩ f ⁻¹' {y}).ncard : ℤ) - (N ∩ f ⁻¹' {y}).ncard
    Measurable θ ∧ Integrable (fun y ↦ (θ y : ℝ)) := by
  intro s P N θ
  have hs := (isCompact_fullSimplex p).measurableSet
  have hJ := measurable_det_fderiv ℝ f
  have hD := measurableSet_of_differentiableAt ℝ f
  have hP : MeasurableSet P := hs.inter (hD.inter (measurableSet_lt measurable_const hJ))
  have hN : MeasurableSet N := hs.inter (hD.inter (measurableSet_lt hJ measurable_const))
  have hdP (x : E) (hx : x ∈ P) := hx.2.1
  have hdN (x : E) (hx : x ∈ N) := hx.2.1
  have hpos (x : E) (hx : x ∈ P) := hx.2.2
  have hneg (x : E) (hx : x ∈ N) := hx.2.2
  have hnP (x : E) (hx : x ∈ P) := ne_of_gt (hpos x hx)
  have hnN (x : E) (hx : x ∈ N) := ne_of_lt (hneg x hx)
  have hθm : Measurable θ :=
    (measurable_from_top.comp (measurable_ncard_inter_preimage_singleton hP hdP hnP)).sub
      (measurable_from_top.comp (measurable_ncard_inter_preimage_singleton hN hdN hnN))
  have hfin := hf.ae_finite_inter_preimage_singleton hs.nullMeasurableSet
    (isCompact_fullSimplex p).measure_lt_top
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hfin
  have hfinP : ∀ᵐ y, (P ∩ f ⁻¹' {y}).Finite :=
    hfin.mono fun _ hy ↦ hy.subset (inter_subset_inter_left _ inter_subset_left)
  have hfinN : ∀ᵐ y, (N ∩ f ⁻¹' {y}).Finite :=
    hfin.mono fun _ hy ↦ hy.subset (inter_subset_inter_left _ inter_subset_left)
  have hi : IntegrableOn (fun x ↦ (fderiv ℝ f x).det • (1 : ℝ)) s :=
    integrableOn_det_fderiv_smul_of_bound hf measurable_const (B := 1) (fun _ ↦ by norm_num)
  have hPs : P ⊆ s := inter_subset_left
  have hNs : N ⊆ s := inter_subset_left
  have hiP : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • (1 : ℝ)) P :=
    (hi.mono_set hPs).congr_fun (fun x hx ↦ by rw [abs_of_pos (hpos x hx)]) hP
  have hiN : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • (1 : ℝ)) N :=
    (hi.mono_set hNs).neg.congr_fun
      (fun x hx ↦ by simp only [abs_of_neg (hneg x hx), neg_smul, Pi.neg_apply]) hN
  have hPint := integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul hP
    hf.continuous.measurable hdP hnP hfinP stronglyMeasurable_const hiP
  have hNint := integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul hN
    hf.continuous.measurable hdN hnN hfinN stronglyMeasurable_const hiN
  have hθ : Integrable (fun y ↦ (θ y : ℝ)) := by
    convert hPint.sub hNint using 1
    funext y
    simp [θ, smul_eq_mul]
  exact ⟨hθm, hθ⟩

/-- **Signed multiplicity of a top-dimensional Lipschitz simplex.** For a Lipschitz map in equal
Euclidean dimensions, the pushforward of the oriented parameter simplex is the frame current, in the
standard oriented orthonormal basis, of the signed fibre multiplicity: the number of positive
regular preimages in the simplex minus the number of negative regular preimages. -/
theorem lipschitzPushforward_simplexCurrent_top_eq_frameCurrent (hf : LipschitzWith K f) :
    let s := fullSimplex p
    let P := s ∩ {x | DifferentiableAt ℝ f x ∧ 0 < (fderiv ℝ f x).det}
    let N := s ∩ {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).det < 0}
    let θ : E → ℤ := fun y ↦ ((P ∩ f ⁻¹' {y}).ncard : ℤ) - (N ∩ f ⁻¹' {y}).ncard
    (lipschitzPushforward (simplexCurrent p ⊤) f : 𝓓(Ω, E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      frameCurrent (fun y ↦ (θ y : ℝ)) (fun _ ↦ EuclideanSpace.basisFun (Fin p) ℝ) := by
  intro s P N θ
  have hs := (isCompact_fullSimplex p).measurableSet
  have hμp := EuclideanSpace.euclideanHausdorffMeasure_eq_volume p
  have hfin := hf.ae_finite_inter_preimage_singleton hs.nullMeasurableSet
    (isCompact_fullSimplex p).measure_lt_top
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hfin
  have hθ : Integrable (fun y ↦ (θ y : ℝ)) := (measurable_integrable_signedSimplexMultiplicity hf).2
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  have hθ' : LocallyIntegrableOn (fun y ↦ (θ y : ℝ)) Ω μHE[p] := by
    rw [hμp]
    exact hθ.locallyIntegrable.locallyIntegrableOn _
  ext ω
  let g : E → ℝ := fun y ↦ ω y b
  have hg : Continuous g := ω.continuous.eval continuous_const
  let ωb : E →ᵇ (E [⋀^Fin p]→L[ℝ] ℝ) := ω
  have hB (x : E) : ‖g x‖ ≤ ‖ωb‖ :=
    ((ω x).le_opNorm_mul_prod_of_le (b := fun _ ↦ (1 : ℝ))
      (fun i ↦ (b.orthonormal.norm_eq_one i).le)).trans (by
        rw [Finset.prod_const_one, mul_one]
        exact ωb.norm_coe_le_norm x)
  rw [lipschitzPushforward_simplexCurrent_apply hf, frameCurrent_apply hθ' measurable_const
    (fun _ _ ↦ b.orthonormal), hμp]
  have heq (x : E) : ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin p) ℝ) =
      (fderiv ℝ f x).det • g (f x) :=
    ContinuousAlternatingMap.compContinuousLinearMap_apply_basis (ω (f x)) b.toBasis (fderiv ℝ f x)
  simp_rw [heq]
  simpa only [θ, g, Int.cast_sub, Int.cast_natCast, smul_eq_mul] using
    setIntegral_det_fderiv_smul_comp_eq_integral_ncard_sub_ncard_smul hf.continuous.measurable hs
      hfin hg.stronglyMeasurable (integrableOn_det_fderiv_smul_of_bound hf hg.measurable hB)

/-- A top-dimensional Lipschitz simplex in Euclidean space defines an integer-rectifiable
current by pushing forward the current of the oriented parameter simplex. -/
theorem isIntegerRectifiable_lipschitzPushforward_simplexCurrent_top
    (hf : LipschitzOnWith K f (fullSimplex p)) :
    IsIntegerRectifiable (lipschitzPushforward (simplexCurrent p ⊤) f :
      𝓓(Ω, E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  rw [lipschitzPushforward_congr (hfg.mono (dsupport_simplexCurrent_subset _))]
  obtain ⟨hθm, hθ⟩ := measurable_integrable_signedSimplexMultiplicity hg
  rw [lipschitzPushforward_simplexCurrent_top_eq_frameCurrent hg]
  refine isIntegerRectifiable_frameCurrent_of_sub_mem_span
    (EuclideanSpace.basisFun (Fin p) ℝ).orthonormal 0 hθm
      ((EuclideanSpace.euclideanHausdorffMeasure_eq_volume p).symm ▸
        hθ.locallyIntegrable.locallyIntegrableOn _) (fun x _ ↦ ?_)
  rw [← OrthonormalBasis.coe_toBasis, Basis.span_eq]
  exact Submodule.mem_top

/-- The pushforward of a zero-dimensional simplex is an integer-rectifiable point current. -/
theorem isIntegerRectifiable_lipschitzPushforward_simplexCurrent_zero {n : ℕ}
    {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (u : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin n)) :
    IsIntegerRectifiable
      (lipschitzPushforward (simplexCurrent 0 ⊤) u :
        𝓓(Ω', EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  let I : Fin 0 ↪ Fin n := Function.Embedding.ofIsEmpty
  have hu : LipschitzWith 0 u := fun x y ↦ by
    rw [Subsingleton.elim y x, edist_self]
    simp
  have heq : (lipschitzPushforward (simplexCurrent 0 ⊤) u :
      𝓓(Ω', EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      coordBoxCurrent I (u 0) 0 Ω' := by
    ext ω
    rw [lipschitzPushforward_simplexCurrent_apply hu, coordBoxCurrent_apply_finZero,
      fullSimplex_zero_eq_univ, Measure.restrict_univ, volume_euclideanSpace_eq_dirac,
      integral_dirac]
    exact congrArg (ω (u 0)) (Subsingleton.elim _ _)
  rw [heq]
  exact isIntegerRectifiable_coordBoxCurrent _ _ _ _

/-- On a Euclidean line a Lipschitz edge and its two signed point faces are locally integral. -/
theorem isLocallyIntegral_lipschitzPushforward_simplexCurrent_one
    {Ω' : Opens (EuclideanSpace ℝ (Fin 1))}
    {u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (fullSimplex 1)) :
    IsLocallyIntegral
      (lipschitzPushforward (simplexCurrent 1 ⊤) u :
        𝓓(Ω', EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  rw [isLocallyIntegral_succ_iff]
  refine ⟨isIntegerRectifiable_lipschitzPushforward_simplexCurrent_top hu, ?_⟩
  rw [lipschitzPushforward_simplexCurrent_comp_extDerivCLM hu]
  simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    pow_zero, Fin.succAbove_zero, one_smul, Nat.mod_succ, pow_one]
  convert (isIntegerRectifiable_lipschitzPushforward_simplexCurrent_zero _).add
    (isIntegerRectifiable_lipschitzPushforward_simplexCurrent_zero
      (u ∘ simplexMapAmbient (1 : Fin 2).succAbove)).neg using 2
  exact neg_one_smul ℝ (M := 𝓓(Ω', EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ) _

/-- A Lipschitz edge in a Euclidean line has compact integral pushforward when its image is
contained in the target open set. -/
theorem isCompactlySupportedIntegralCurrent_lipschitzPushforward_simplexCurrent_one
    {Ω' : Opens (EuclideanSpace ℝ (Fin 1))}
    {u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (fullSimplex 1)) (huΩ : MapsTo u (fullSimplex 1) Ω') :
    IsCompactlySupportedIntegralCurrent
      (lipschitzPushforward (simplexCurrent 1 ⊤) u :
        𝓓(Ω', EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  obtain ⟨g, hg, hgu⟩ := hu.extend_finite_dimension
  rw [lipschitzPushforward_congr (hgu.mono (dsupport_simplexCurrent_subset _))]
  have hsub := (dsupport_lipschitzPushforward_subset (Ω' := Ω')
    (isNormal_simplexCurrent 1 ⊤) (isCompact_dsupport_simplexCurrent 1)
    (by simp) hg.lipschitzOnWith univ_mem).trans
      (image_mono (dsupport_simplexCurrent_subset _))
  refine (isLocallyIntegral_lipschitzPushforward_simplexCurrent_one
    (Ω' := Ω') hg.lipschitzOnWith).isCompactlySupportedIntegralCurrent ?_ ?_
  · exact IsCompact.of_isClosed_subset
      ((isCompact_fullSimplex 1).image_of_continuousOn hg.continuous.continuousOn)
      isClosed_dsupport hsub
  · exact hsub.trans (image_subset_iff.2 (huΩ.congr hgu))

end Distribution
