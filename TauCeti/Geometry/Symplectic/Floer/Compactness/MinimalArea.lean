/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.UnparametrizedMap
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.RiemannSurface.MappingDegree
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Manifold
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.OnePoint
import TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductCurve
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.SoftRescaling

/-!
# Compactness of pseudoholomorphic spheres of minimal area

Let `ω` be a closed two-form on a closed manifold `M`, and let `J p` be almost complex structures
tamed by `ω`, depending on a parameter `p`. A sequence of `J (p n)`-holomorphic spheres
`uₙ : OnePoint ℂ → M` of bounded area need not have a convergent subsequence, even after Möbius
reparametrizations: energy can concentrate at points, where spheres bubble off. Each bubble is a
nonconstant sphere and takes away a definite amount of area. So if the area `a` of the `uₙ` is the
least area of a nonconstant sphere, there is no room for a bubble.

This file proves that statement
(`TauCeti.SmoothTwoForm.exists_strictMono_tendsto_comp_smul_of_forall_le_sphereIntegral`): if
`p n → p₀`, the areas of the `uₙ` tend to `a > 0` and every nonconstant `J p₀`-holomorphic sphere
has area at least `a`, then there are Möbius transformations `gₙ ∈ PSL(2, ℂ)` for which a
subsequence of `uₙ ∘ gₙ` converges uniformly to a `J p₀`-holomorphic sphere of area `a`.

## The proof

Read the spheres on the plane `ℝ × ℝ`, with energy densities `ρₙ`.

* **Normalization.** Let `δ` be the threshold below which the energy on a disc bounds the density at
  its centre, uniformly over the compact set of the parameters `p n` and `p₀`, and let
  `0 < m < min δ a`. The affine maps of the plane are Möbius transformations, so one can
  reparametrize `uₙ` so that the unit disc about `0` has energy exactly `m` and every unit disc has
  energy at most `m` (`TauCeti.exists_setIntegral_ball_eq_and_forall_le`). The area does not change
  (`TauCeti.SmoothTwoForm.sphereIntegral_comp_smul`).
* **Convergence on the plane.** Now `ρₙ ≤ 1` everywhere, so a subsequence converges locally
  uniformly, with its derivatives, to a `J p₀`-holomorphic plane. By Fatou's lemma it has energy at
  most `a`, so it extends to a sphere `v`; its energy on the unit disc is `m > 0`, so `v` is not
  constant and has area at least `a`. Hence the area of `v` is `a`.
* **Convergence at infinity.** Since no area is lost in the limit, the energy of the `uₙ` outside a
  large disc is eventually less than `δ`. After the inversion `z ↦ z⁻¹` this bounds the densities
  near `0`, so a further subsequence converges uniformly near `∞` too.

The manifold `M` is embedded in a Euclidean space to express uniform convergence; the statement does
not depend on the embedding.

## Main results

* `TauCeti.SmoothTwoForm.sphereIntegral_comp_smul`: a Möbius reparametrization of a sphere preserves
  its area.
* `TauCeti.SmoothTwoForm.exists_strictMono_tendsto_comp_smul_of_forall_le_sphereIntegral`: the
  compactness theorem.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §1.5 (compactness and the absence of cusp-curves).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Sections 4.2 and 4.6–4.7 (bubbling and the concentration of energy) and
  9.3 (its application to the class `[S² × pt]`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Manifold MatrixGroups TauCeti.ComplexManifold
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti.SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M}

/-! ### Pseudoholomorphic planes of a family of structures -/

section Plane

variable {J : P → SmoothAlmostComplexStructure I M} {U C : Set P} {e : M → F} {c : ℝ}

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ P] in
/-- A family of structures which is `C²` in the charts of `M` is so as a family over the parameters
and the plane which does not depend on the point of the plane. -/
private theorem contDiffOn_almostComplexInChartAt_uncurry_fst
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target)) (α : M) :
    ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α
        (uncurry fun p (_ : ℝ × ℝ) ↦ (J p).almostComplexStructureAt))
      ((U ×ˢ univ) ×ˢ (extChartAt I α).target) := by
  have hf : ContDiff ℝ 2 fun q : (P × (ℝ × ℝ)) × E ↦ (q.1.1, q.2) := by fun_prop
  have hmaps : MapsTo (fun q : (P × (ℝ × ℝ)) × E ↦ (q.1.1, q.2))
      ((U ×ˢ univ) ×ˢ (extChartAt I α).target) (U ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.1, hq.2⟩
  refine ((hJ α).comp hf.contDiffOn hmaps).congr fun q _ ↦ ?_
  rw [Floer.almostComplexInChartAt_uncurry]
  exact Floer.almostComplexInChartAt_almostComplexStructureAt (fun _ : ℝ × ℝ ↦ J q.1.1) α _

/-- **Small energy bounds the energy density, uniformly over a compact family.** For structures
`J p` tamed by `ω` for `p` in a compact set `C`, there is a threshold `δ > 0` such that a
`J p`-holomorphic plane `w` of energy less than `δ` on the disc `B_r(z)` has `r² ρ(z) ≤ 1` for its
energy density `ρ`. This is the estimate for small discs applied to the plane rescaled at `z`. -/
private theorem IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_one
    (hω : ω.IsNondegenerate) (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ x, (hω.symplecticFormAt x).Tames ((J p).almostComplexStructureAt x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v ((J p).almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ ⦃p⦄, p ∈ C → ∀ ⦃w : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w →
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J p).almostComplexStructureAt (w y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y).toLinearMap) →
      ∀ ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r →
        ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y < δ →
        r ^ 2 * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w z ≤ 1 := by
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_sq_add_setIntegral_lt
    (J := fun p (_ : ℝ × ℝ) ↦ (J p).almostComplexStructureAt) (Ks := fun _ _ _ ↦ 0)
    (Kt := fun _ _ _ ↦ 0) (W := U ×ˢ univ) (C := C) (D := closedBall 0 1) (B := 0) he he_inj
    (hU.prod isOpen_univ) hC (isCompact_closedBall _ _) (prod_mono hCU (subset_univ _))
    (contDiffOn_almostComplexInChartAt_uncurry_fst hJ)
    (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
    (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
    (fun p hp _ _ ↦ hJt p hp) hc (fun p hp _ _ ↦ hJc p hp)
    (fun _ _ _ _ x ↦ ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e x)
    (fun _ _ _ _ x ↦ ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e x) one_pos
  -- The rescaled plane has the energy of `B_r(z)` on the disc of a fixed small radius `s`.
  set s := min (1 / 2) (δ / 2)
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ δ / 2 := min_le_right _ _
  refine ⟨δ / 2, by positivity, fun p hp w hw hhol z r hr hE ↦ ?_⟩
  have hrs : 0 < r / s := by positivity
  have hEv := ω.setIntegral_floerEnergyDensity_rescale_ball (c := z) (u := w)
    (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) hrs 0 s
  simp only [mul_zero, smul_zero, add_zero, div_mul_cancel₀ _ hs.ne'] at hEv
  have h1 := h (u := fun y ↦ w (z + (r / s) • y)) (z₀ := 0) (s := s) hp isOpen_ball
    ball_subset_closedBall
    ((hw.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun y : ℝ × ℝ ↦
      z + (r / s) • y).contMDiff).contMDiffOn.of_le (by norm_cast))
    (fun y _ ↦ (ω.isComplexLinearMap_perturbedMFDeriv_zero_rescale_iff hrs.ne').2 (hhol _)) hs.le
    (closedBall_subset_ball (by linarith)) (by rw [hEv]; nlinarith)
  rw [floerEnergyDensity_zero_rescale, smul_zero, add_zero, ← mul_assoc, ← mul_pow,
    mul_div_cancel₀ _ hs.ne'] at h1
  exact h1.le

/-- **Compactness of planes with bounded energy density.** Let `wₙ` be `J (p n)`-holomorphic planes
on an open set `Ω`, with `p n → p₀`, whose energy densities are bounded by a common constant on
`Ω`. Along a subsequence they converge on `Ω`, locally uniformly through `e` and pointwise, to a
`C¹` map `v`, which is `J p₀`-holomorphic, and their energy densities converge to that of `v`. -/
private theorem IsNondegenerate.exists_strictMono_tendsto_of_floerEnergyDensity_le
    (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ x, (hω.symplecticFormAt x).Tames ((J p).almostComplexStructureAt x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v ((J p).almostComplexStructureAt x v))
    {p : ℕ → P} {p₀ : P} (hpC : ∀ n, p n ∈ C) (hp₀ : p₀ ∈ C) (hp₀U : p₀ ∈ U)
    (hp : Tendsto p atTop (𝓝 p₀)) {w : ℕ → ℝ × ℝ → M}
    (hw : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n))
    (hhol : ∀ n y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J (p n)).almostComplexStructureAt (w n y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w n) y).toLinearMap)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {A : ℝ}
    (hA : ∀ n, ∀ y ∈ Ω, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w n) y ≤ A) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop Ω ∧
      (∀ y ∈ Ω, Tendsto (fun n ↦ w (φ n) y) atTop (𝓝 (v y))) ∧
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J p₀).almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
      ∀ y ∈ Ω, Tendsto (fun n ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w (φ n)) y)
        atTop (𝓝 (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)) := by
  have hz (x : M) := ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e x
  obtain ⟨φ, hφ, v, hv, -, hconv, hpt⟩ := hω.exists_strictMono_tendstoLocallyUniformlyOn_comp
    (K := univ) (u := w) (Ks := fun _ _ _ ↦ 0) (Kt := fun _ _ _ ↦ 0) (B := 0) isCompact_univ
    (fun x _ ↦ he x) he_inj.injOn hΩ (fun n z ↦ (J (p n)).almostComplexStructureAt (w n z)) hc
    (fun n z _ ↦ (hw n z).mdifferentiableAt (by simp)) (fun _ ↦ mapsTo_univ _ _)
    (fun n z _ ↦ hJc _ (hpC n) _) (fun _ _ _ ↦ hz _) (fun _ _ _ ↦ hz _)
    (fun n z _ ↦ hhol n z) fun L _ hL ↦ ⟨A, fun n z hz ↦ hA n z (hL hz)⟩
  have hpφ := hp.comp hφ.tendsto_atTop
  have hec : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  obtain ⟨hvC1, hdconv, hvh⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_parametric
      (J := fun p (_ : ℝ × ℝ) ↦ (J p).almostComplexStructureAt) (Ks := fun _ _ _ ↦ 0)
      (Kt := fun _ _ _ ↦ 0) (W := U ×ˢ univ) (hU.prod isOpen_univ) hΩ isCompact_univ
      (fun α _ ↦ (contDiffOn_almostComplexInChartAt_uncurry_fst hJ α).of_le one_le_two)
      (fun α _ ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
      (fun α _ ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α) hec.continuousOn
      he_inj.injOn hpφ (fun _ _ ↦ ⟨hp₀U, mem_univ _⟩) (fun n _ _ ↦ hJt _ (hpC _))
      (fun _ _ ↦ hJt _ hp₀) (fun n ↦ (hw (φ n)).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
      (fun n z _ ↦ hhol (φ n) z) (fun L _ hL ↦ ⟨A, fun n z hz ↦ hA (φ n) z (hL hz)⟩) hv
      (mapsTo_univ _ _) hconv hpt
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric (ω := ω)
    (Ks := fun (_ : P) (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ))
    (Kt := fun (_ : P) (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) (W := univ) isCompact_univ
    (fun α _ ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero (n := 1) α).continuousOn)
    (fun α _ ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero (n := 1) α).continuousOn)
    hec.continuousOn he_inj.injOn hΩ hpφ (fun _ _ ↦ univ_mem)
    (fun n ↦ (hw (φ n)).contMDiffOn.mdifferentiableOn (by simp)) (fun _ ↦ mapsTo_univ _ _) hvC1
    (mapsTo_univ _ _) hconv hdconv
  exact ⟨φ, v, hφ, hvC1, hconv, hpt, hvh, fun y hy ↦ hdens.tendsto_at hy⟩

end Plane

/-! ### Limits of energy densities on the plane -/

section Density

variable {f : ℕ → ℝ × ℝ → ℝ} {ρ : ℝ × ℝ → ℝ} {a : ℝ}

/-- Nonnegative densities on the plane, at most `1`, whose energies tend to `a` and which converge
pointwise to `ρ`: the limit `ρ` is integrable, its energy is at most `a`, and the energies on every
disc converge. -/
private theorem integrable_and_integral_le_of_tendsto_of_le_one (hf : ∀ n, Integrable (f n))
    (hf0 : ∀ n y, 0 ≤ f n y) (hf1 : ∀ n y, f n y ≤ 1)
    (hfa : Tendsto (fun n ↦ ∫ y, f n y) atTop (𝓝 a))
    (hlim : ∀ y, Tendsto (fun n ↦ f n y) atTop (𝓝 (ρ y))) :
    Integrable ρ ∧ ∫ y, ρ y ≤ a ∧
      ∀ R, Tendsto (fun n ↦ ∫ y in ball 0 R, f n y) atTop (𝓝 (∫ y in ball 0 R, ρ y)) := by
  -- The energy of the limit is at most `a`, by Fatou's lemma.
  have hfatou (ε : ℝ) (hε : 0 < ε) : IntegrableOn ρ univ ∧ ∫ y in univ, ρ y ≤ a + ε :=
    TauCeti.integrableOn_and_setIntegral_le_of_tendsto (U := fun _ ↦ univ)
      (.of_forall fun _ ↦ MeasurableSet.univ) (.of_forall fun n ↦ (hf n).integrableOn)
      (.of_forall fun n ↦ ae_of_all _ (hf0 n))
      (((hfa.eventually (gt_mem_nhds (by linarith : a < a + ε))).mono fun n hn ↦ by
        rw [setIntegral_univ]; exact hn.le).frequently)
      (ae_of_all _ fun y ↦ ⟨.of_forall fun _ ↦ mem_univ _, hlim y⟩)
  refine ⟨integrableOn_univ.1 (hfatou 1 one_pos).1, le_of_forall_pos_le_add fun ε hε ↦ by
    simpa only [setIntegral_univ] using (hfatou ε hε).2, fun R ↦ ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ (hf n).aestronglyMeasurable.restrict) (integrableOn_const measure_ball_lt_top.ne)
    (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hf0 n y)]; exact hf1 n y)
    (ae_of_all _ hlim)

/-- If densities have energies tending to `a`, converge in energy on every disc to `ρ`, and `ρ` has
energy `a`, then no energy escapes to infinity: outside a large disc the energy is eventually as
small as desired. -/
private theorem exists_pos_eventually_setIntegral_compl_ball_lt (hf : ∀ n, Integrable (f n))
    (hfa : Tendsto (fun n ↦ ∫ y, f n y) atTop (𝓝 a)) (hρ : Integrable ρ) (hρa : ∫ y, ρ y = a)
    (hball : ∀ R, Tendsto (fun n ↦ ∫ y in ball 0 R, f n y) atTop (𝓝 (∫ y in ball 0 R, ρ y)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ n in atTop, ∫ y in (ball 0 R)ᶜ, f n y < ε := by
  -- A large disc carries energy more than `a - ε / 2` in the limit, hence eventually.
  have hmono := tendsto_setIntegral_of_monotone (μ := volume) (f := ρ)
    (s := fun n : ℕ ↦ ball (0 : ℝ × ℝ) n) (fun _ ↦ measurableSet_ball)
    (fun m n hmn ↦ ball_subset_ball (by exact_mod_cast hmn)) hρ.integrableOn
  rw [iUnion_ball_nat, setIntegral_univ, hρa] at hmono
  obtain ⟨k, hk, hk0⟩ := ((hmono.eventually (lt_mem_nhds (by linarith : a - ε / 2 < a))).and
    (eventually_gt_atTop 0)).exists
  refine ⟨k, by exact_mod_cast hk0, ?_⟩
  filter_upwards [(hball k).eventually (lt_mem_nhds hk),
    hfa.eventually (gt_mem_nhds (by linarith : a < a + ε / 2))] with n h1 h2
  linarith [integral_add_compl (measurableSet_ball (x := (0 : ℝ × ℝ)) (ε := k)) (hf n)]

end Density

/-! ### Pseudoholomorphic spheres read on the plane -/

section Sphere

/-- The plane of a map `u` of the Riemann sphere: `u` on the affine line, read in the real
coordinates `Complex.equivRealProdCLM`. -/
private def onPlane (u : OnePoint ℂ → M) (y : ℝ × ℝ) : M :=
  u (equivRealProdCLM.symm y : ℂ)

/-- The energy density of the plane of a map of the Riemann sphere. -/
private def planeDensity (ω : SmoothTwoForm I M) (u : OnePoint ℂ → M) : ℝ × ℝ → ℝ :=
  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (onPlane u)

variable {J₀ : SmoothAlmostComplexStructure I M} {u : OnePoint ℂ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [IsManifold I (⊤ : ℕ∞) M] in
private theorem contMDiff_onPlane (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (onPlane u) :=
  contMDiff_of_onePoint_of_forall_eq hu fun z ↦ by
    simp only [onPlane, ContinuousLinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem isComplexLinearMap_onPlane
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ u) (y : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (onPlane u y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (onPlane u) y).toLinearMap := by
  rw [perturbedMFDeriv_zero]
  exact isComplexLinearMap_mfderiv_of_stdComplexLineImag_eq
    (hhol.mfderiv_coe_equivRealProdCLM_symm_stdComplexLineImag y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem planeDensity_nonneg (hJ₀ : ω.Tames J₀)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ u) (y : ℝ × ℝ) : 0 ≤ ω.planeDensity u y :=
  floerEnergyDensity_nonneg hJ₀.isNondegenerate
    (hJ₀.isNondegenerate.tames_iff.1 hJ₀ _)
    (isComplexLinearMap_onPlane hhol y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem integrable_planeDensity (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u) :
    Integrable (ω.planeDensity u) := by
  have h := integrable_eval₂_mfderiv_of_forall_eq (form := ω) hu (w := onPlane u) fun z ↦ by
    simp only [onPlane, ContinuousLinearEquiv.symm_apply_apply]
  exact h.congr (ae_of_all _ fun y ↦ (ω.floerEnergyDensity_zero _ y).symm)

private theorem integral_planeDensity [T2Space M] (hω : ω.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u) :
    ∫ y, ω.planeDensity u y = sphereIntegral ω.val (u ∞)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  rw [sphereIntegral_eq_integral_eval₂_of_forall_eq hω hu (w := onPlane u) fun z ↦ by
    simp only [onPlane, ContinuousLinearEquiv.symm_apply_apply]]
  exact integral_congr_ae (ae_of_all _ fun y ↦ ω.floerEnergyDensity_zero _ y)

/-- **A Möbius reparametrization preserves the area of a sphere.** For a closed two-form `ω` and a
smooth map `u` of the Riemann sphere, the integral of `ω` over the class of `u ∘ (g • ·)` is that
over the class of `u`, for `g ∈ PSL(2, ℂ)`: the map `g • ·` has degree one. -/
theorem sphereIntegral_comp_smul [T2Space M] (hω : ω.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u) (g : PSL(2, ℂ)) :
    sphereIntegral ω.val ((u ∘ (g • ·)) ∞) (HomotopyGroup.map
        ⟨u ∘ (g • ·), (hu.comp (contMDiff_const_smul g)).continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      sphereIntegral ω.val (u ∞)
        (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  have h := Matrix.ProjectiveSpecialLinearGroup.degree_reindex_complexManifoldOrientation_comp_smul
    ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
    (contMDiff_id (I := 𝓘(ℝ, ℂ)) (M := OnePoint ℂ)) g
  rw [id_comp, degree_id] at h
  rw [sphereIntegral_comp_eq_degree_mul hω hu (contMDiff_const_smul g), h, Int.cast_one, one_mul]

omit [TopologicalSpace M] [CompactSpace M] in
/-- The affine maps of the plane are Möbius transformations. -/
private theorem exists_psl_forall_onPlane_comp_smul {r : ℝ} (hr : r ≠ 0) (c : ℝ × ℝ) :
    ∃ g : PSL(2, ℂ), ∀ (u : OnePoint ℂ → M) (y : ℝ × ℝ),
      onPlane (u ∘ (g • ·)) y = onPlane u (c + r • y) := by
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul
    (Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![(r : ℂ), equivRealProdCLM.symm c; 0, 1] (by simpa using hr))
  refine ⟨g, fun u y ↦ ?_⟩
  simp only [onPlane, comp_apply, hg]
  congr 1
  rw [OnePoint.smul_some_eq_ite]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, add_comm]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The normalization of a sphere.** A pseudoholomorphic sphere of area more than `m > 0` has a
Möbius reparametrization whose plane carries energy exactly `m` on the unit disc about the origin
and at most `m` on every unit disc. -/
private theorem exists_psl_setIntegral_planeDensity_eq (hJ₀ : ω.Tames J₀)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ u) {m : ℝ} (hm : 0 < m) (hmu : m < ∫ y, ω.planeDensity u y) :
    ∃ g : PSL(2, ℂ), ∫ y in ball 0 1, ω.planeDensity (u ∘ (g • ·)) y = m ∧
      ∀ x, ∫ y in ball x 1, ω.planeDensity (u ∘ (g • ·)) y ≤ m := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨r, hr, c, hc, hle⟩ := exists_setIntegral_ball_eq_and_forall_le (μ := volume)
    (fun x s ↦ Measure.addHaar_sphere _ x s) (integrable_planeDensity hu)
    (planeDensity_nonneg hJ₀ hhol) hm hmu
  obtain ⟨g, hg⟩ := exists_psl_forall_onPlane_comp_smul (M := M) hr.ne' c
  have hball (x : ℝ × ℝ) : ∫ y in ball x 1, ω.planeDensity (u ∘ (g • ·)) y =
      ∫ y in ball (c + r • x) r, ω.planeDensity u y := by
    have h := ω.setIntegral_floerEnergyDensity_rescale_ball (c := c) (u := onPlane u)
      (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) hr x 1
    simp only [mul_zero, mul_one] at h
    rw [planeDensity, show onPlane (u ∘ (g • ·)) = fun y ↦ onPlane u (c + r • y) from
      funext (hg u)]
    exact h
  exact ⟨g, by rw [hball, smul_zero, add_zero, hc], fun x ↦ (hball x).trans_le (hle _)⟩

omit [TopologicalSpace M] [CompactSpace M] in
/-- There is a Möbius transformation acting on the plane as the inversion `z ↦ z⁻¹` and exchanging
`0` and `∞`. -/
private theorem exists_psl_inversion : ∃ g : PSL(2, ℂ), g • ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
    ∀ (u : OnePoint ℂ → M) (y : ℝ × ℝ), y ≠ 0 →
      onPlane (u ∘ (g • ·)) y = onPlane u (realChart (fun ζ ↦ ζ⁻¹) y) := by
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (by simp))
  refine ⟨g, by simp [hg], fun u y hy ↦ ?_⟩
  have hy' : equivRealProdCLM.symm y ≠ 0 := by simpa using hy
  simp only [onPlane, comp_apply, hg, realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  rw [OnePoint.smul_some_eq_ite]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, hy']

/-- **The sphere in the limit and the energy near infinity.** Let `uₙ` be spheres whose planes have
nonnegative energy densities at most `1`, energy `m > 0` on the unit disc and total energies
tending to `a > 0`, and let these densities converge to that of a `J₀`-holomorphic plane `w` of
class `C¹`. If every nonconstant `J₀`-sphere has area at least `a`, then `w` is the plane of a
`J₀`-holomorphic sphere of area `a`. So no energy is lost: outside a large disc the `uₙ` eventually
have as little energy as desired. -/
private theorem exists_sphere_of_tendsto_planeDensity [T2Space M] (hω : ω.IsClosed)
    (hJ₀ : ω.Tames J₀) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hJ₀.isNondegenerate.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) {a m : ℝ}
    (hmin : ∀ (v : OnePoint ℂ → M) (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ v →
        (¬ ∀ z z', v z = v z') → a ≤ sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧)) (hm : 0 < m)
    {u : ℕ → OnePoint ℂ → M} (hu : ∀ n, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (u n))
    (hu0 : ∀ n y, 0 ≤ ω.planeDensity (u n) y) (hu1 : ∀ n y, ω.planeDensity (u n) y ≤ 1)
    (hum : ∀ n, ∫ y in ball 0 1, ω.planeDensity (u n) y = m)
    (hua : Tendsto (fun n ↦ ∫ y, ω.planeDensity (u n) y) atTop (𝓝 a)) {w : ℝ × ℝ → M}
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
    (hwh : ∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (w y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y).toLinearMap)
    (hlim : ∀ y, Tendsto (fun n ↦ ω.planeDensity (u n) y) atTop
      (𝓝 (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y))) :
    ∃ v : OnePoint ℂ → M, onPlane v = w ∧ (∃ hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v,
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ v ∧
      sphereIntegral ω.val (v ∞)
        (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) = a) ∧
      ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop, ∫ y in (ball 0 R)ᶜ, ω.planeDensity (u n) y < ε := by
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w
  have hui (n : ℕ) := integrable_planeDensity (ω := ω) (hu n)
  obtain ⟨hρi, hρa, hball⟩ := integrable_and_integral_le_of_tendsto_of_le_one hui hu0 hu1 hua hlim
  have hρ0 (y : ℝ × ℝ) : 0 ≤ ρ y := ge_of_tendsto' (hlim y) fun n ↦ hu0 n y
  have hρm : ∫ y in ball 0 1, ρ y = m :=
    tendsto_nhds_unique (hball 1) (by simp only [hum, tendsto_const_nhds])
  -- The limit is the plane of a sphere, whose area is that of the plane.
  obtain ⟨v, hvw, -, hv, hvh⟩ :=
    hJ₀.isNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint J₀
      (hJ₀.isNondegenerate.tames_iff.1 hJ₀) he he_inj hc hJc hw (fun y ↦ by
        have h := (isComplexLinearMap_stdComplexLine_iff _).1 (hwh y)
        rw [perturbedMFDeriv_zero] at h
        simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
        exact h) (hρi.congr (ae_of_all _ fun y ↦ ω.floerEnergyDensity_zero w y))
  have hvw' : onPlane v = w := funext fun y ↦ by
    rw [onPlane, hvw, ContinuousLinearEquiv.apply_symm_apply]
  have hvρ : ω.planeDensity v = ρ := by rw [planeDensity, hvw']
  have hvS := integral_planeDensity hω hv
  rw [hvρ] at hvS
  -- It carries energy `m > 0` on the unit disc, so it is not constant, and its area is `a`.
  have hmS : m ≤ ∫ y, ρ y := hρm ▸ setIntegral_le_integral hρi (ae_of_all _ hρ0)
  have haS : a ≤ ∫ y, ρ y := hvS ▸ hmin v hv hvh fun hconst ↦ by
    have h0 := (hJ₀.sphereIntegral_eq_zero_iff hω hv hvh).2 hconst
    linarith
  have hS := le_antisymm hρa haS
  exact ⟨v, hvw', ⟨hv, hvh, hvS.symm.trans hS⟩, fun ε hε ↦
    exists_pos_eventually_setIntegral_compl_ball_lt hui hua hρi hS hball hε⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Bounded densities near infinity.** Let `g` be a Möbius transformation acting on the plane as
the inversion, and let `uₙ` be pseudoholomorphic spheres whose energies outside a disc `B_R(0)` are
eventually below the threshold `δ` of the small-energy estimate. Then the energy densities of the
`uₙ ∘ (g • ·)`, the `uₙ` read near infinity, are eventually bounded on a disc about the origin. -/
private theorem exists_pos_eventually_planeDensity_comp_inversion_le
    {J' : ℕ → SmoothAlmostComplexStructure I M} (hJ' : ∀ n, ω.Tames (J' n))
    {u : ℕ → OnePoint ℂ → M} (hu : ∀ n, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (u n))
    (hhol : ∀ n, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (J' n) (u n))
    {g : PSL(2, ℂ)} (hg : ∀ (u : OnePoint ℂ → M) (y : ℝ × ℝ), y ≠ 0 →
      onPlane (u ∘ (g • ·)) y = onPlane u (realChart (fun ζ ↦ ζ⁻¹) y)) {δ : ℝ}
    (hδ : ∀ n ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r →
      ∫ y in ball z r, ω.planeDensity (u n ∘ (g • ·)) y < δ →
        r ^ 2 * ω.planeDensity (u n ∘ (g • ·)) z ≤ 1) {R : ℝ} (hR : 0 < R)
    (hR' : ∀ᶠ n in atTop, ∫ y in (ball 0 R)ᶜ, ω.planeDensity (u n) y < δ) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball 0 r, ω.planeDensity (u n ∘ (g • ·)) y ≤ (r ^ 2)⁻¹ := by
  -- The disc of radius `2 r` is the inversion of a set outside `B_R(0)`.
  set r := (8 * R)⁻¹
  have hr : 0 < r := by positivity
  refine ⟨r, hr, hR'.mono fun n hn y hy ↦ ?_⟩
  have hsub : ball (0 : ℝ × ℝ) (2 * r) ⊆ equivRealProdCLM.symm ⁻¹' ball 0 (2 * R)⁻¹ := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    rw [mem_preimage, mem_ball_zero_iff]
    have h : (2 * R)⁻¹ = 4 * r := by simp only [r]; field_simp; norm_num
    linarith [norm_equivRealProdCLM_symm_le_two_mul x]
  have hfar : equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) (2 * R))ᶜ ⊆ (ball 0 R)ᶜ := by
    intro x hx hxR
    rw [mem_ball_zero_iff] at hxR
    refine hx (mem_closedBall_zero_iff.2 ?_)
    linarith [norm_equivRealProdCLM_symm_le_two_mul x]
  have hui := integrable_planeDensity (ω := ω) (hu n)
  have hug := (hu n).comp (contMDiff_const_smul g)
  have hle := (hJ' n).isNondegenerate.integrableOn_and_setIntegral_le_of_eq_comp_inv (J₀ := J' n)
    (u := onPlane (u n)) (w := onPlane (u n ∘ (g • ·))) (T := 2 * R)
    ((hJ' n).isNondegenerate.tames_iff.1 (hJ' n)) isOpen_ball hsub
    (fun z _ ↦ (contMDiff_onPlane (hu n) z).mdifferentiableAt (by simp))
    (fun z _ ↦ isComplexLinearMap_onPlane (hhol n) z)
    ((hui.congr (ae_of_all _ (ω.floerEnergyDensity_zero _))).integrableOn)
    fun y _ hy ↦ hg (u n) y hy
  simp only [← floerEnergyDensity_zero] at hle
  have hsmall : ∫ x in ball y r, ω.planeDensity (u n ∘ (g • ·)) x < δ :=
    calc _ ≤ ∫ x in ball 0 (2 * r), ω.planeDensity (u n ∘ (g • ·)) x :=
          setIntegral_mono_set (integrable_planeDensity hug).integrableOn
            (ae_of_all _ (planeDensity_nonneg (hJ' n) ((hhol n).comp_smul g)))
            (ball_subset_ball' (by linarith [mem_ball.1 hy])).eventuallySubset
      _ ≤ _ := hle.2
      _ ≤ ∫ x in (ball 0 R)ᶜ, ω.planeDensity (u n) x :=
          setIntegral_mono_set hui.integrableOn
            (ae_of_all _ (planeDensity_nonneg (hJ' n) (hhol n))) hfar.eventuallySubset
      _ < δ := hn
  rw [← mul_le_mul_iff_right₀ (pow_pos hr 2), mul_inv_cancel₀ (by positivity)]
  exact hδ n hr hsmall

omit [TopologicalSpace M] [CompactSpace M] [NormedSpace ℝ F] in
/-- Locally uniform convergence of the planes of the maps `uₙ ∘ (g • ·)` is locally uniform
convergence of the `uₙ` near the images under `g` of the points of the plane. -/
private theorem tendsto_uniformity_of_tendstoLocallyUniformlyOn_onPlane {e : M → F}
    {u : ℕ → OnePoint ℂ → M} {v : OnePoint ℂ → M} {g : PSL(2, ℂ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h : TendstoLocallyUniformlyOn (fun n ↦ e ∘ onPlane (u n ∘ (g • ·)))
      (e ∘ onPlane (v ∘ (g • ·))) atTop Ω) {y : ℝ × ℝ} (hy : y ∈ Ω) :
    Tendsto (fun q : ℕ × OnePoint ℂ ↦ ((e ∘ v) q.2, (e ∘ u q.1) q.2))
      (atTop ×ˢ 𝓝 (g • ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ))) (uniformity F) := by
  have hnhds : 𝓝 (g • ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) =
      map (fun y ↦ g • ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) (𝓝 y) := by
    have h := (Homeomorph.smul g).map_nhds_eq ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)
    have h' := equivRealProdCLM.symm.toHomeomorph.map_nhds_eq y
    rw [ContinuousLinearEquiv.coe_toHomeomorph] at h'
    rw [OnePoint.nhds_coe_eq, ← h', map_map, map_map] at h
    exact h.symm
  rw [hnhds, ← map_id (f := (atTop : Filter ℕ)), prod_map_map_eq, tendsto_map'_iff]
  exact hΩ.tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h y hy

/-- **No bubbling at infinity.** Let `uₙ` be `J (p n)`-holomorphic spheres, with `p n → p₀`, whose
planes converge pointwise to that of a continuous map `v` of the Riemann sphere, and whose energies
outside some disc are eventually below the threshold `δ` of the small-energy estimate. Then a
subsequence converges to `v` uniformly near `∞`. -/
private theorem exists_strictMono_tendsto_uniformity_nhds_infty [T2Space M]
    {J : P → SmoothAlmostComplexStructure I M} {U C : Set P} {e : M → F} {c : ℝ}
    (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target)) (hJt : ∀ p ∈ C, ω.Tames (J p))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v ((J p).almostComplexStructureAt x v)) {δ : ℝ}
    (hδ : ∀ ⦃p⦄, p ∈ C → ∀ ⦃w : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w →
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J p).almostComplexStructureAt (w y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y).toLinearMap) →
      ∀ ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r →
        ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y < δ →
        r ^ 2 * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w z ≤ 1)
    {p : ℕ → P} {p₀ : P} (hpC : ∀ n, p n ∈ C) (hp₀ : p₀ ∈ C) (hp₀U : p₀ ∈ U)
    (hp : Tendsto p atTop (𝓝 p₀)) {u : ℕ → OnePoint ℂ → M}
    (hu : ∀ n, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (u n))
    (hhol : ∀ n, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (J (p n)) (u n))
    {v : OnePoint ℂ → M} (hv : Continuous v)
    (hpt : ∀ y, Tendsto (fun n ↦ onPlane (u n) y) atTop (𝓝 (onPlane v y))) {R : ℝ} (hR : 0 < R)
    (hR' : ∀ᶠ n in atTop, ∫ y in (ball 0 R)ᶜ, ω.planeDensity (u n) y < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun q : ℕ × OnePoint ℂ ↦ ((e ∘ v) q.2, (e ∘ u (φ q.1)) q.2))
        (atTop ×ˢ 𝓝 ∞) (uniformity F) := by
  -- Near infinity the densities are bounded, so the spheres converge there after an inversion.
  obtain ⟨g, hgi, hg⟩ := exists_psl_inversion (M := M)
  have hug (n : ℕ) := (hu n).comp (contMDiff_const_smul g)
  have hhg (n : ℕ) := (hhol n).comp_smul g
  obtain ⟨r, hr, hbd⟩ := exists_pos_eventually_planeDensity_comp_inversion_le
    (fun n ↦ hJt _ (hpC n)) hu hhol hg (fun n _ _ h0 h ↦ hδ (hpC n) (contMDiff_onPlane (hug n))
      (isComplexLinearMap_onPlane (hhg n)) h0 h) hR hR'
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbd
  obtain ⟨φ, w, hφ, hw, hconv, hwpt, -, -⟩ :=
    hω.exists_strictMono_tendsto_of_floerEnergyDensity_le hU hJ
      (fun q hq ↦ hω.tames_iff.1 (hJt q hq)) he he_inj hc hJc (fun n ↦ hpC (n + N)) hp₀ hp₀U
      (hp.comp (tendsto_add_atTop_nat N)) (fun n ↦ contMDiff_onPlane (hug (n + N)))
      (fun n ↦ isComplexLinearMap_onPlane (hhg (n + N))) isOpen_ball
      fun n ↦ hN (n + N) (Nat.le_add_left _ _)
  have h0 : (0 : ℝ × ℝ) ∈ ball 0 r := mem_ball_self hr
  have hsub : Tendsto (fun n ↦ φ n + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  -- The limit is `v` read near infinity: off the origin pointwise, there by continuity.
  have hne {y : ℝ × ℝ} (hy : y ∈ ball 0 r) (hy0 : y ≠ 0) : w y = onPlane (v ∘ (g • ·)) y := by
    refine tendsto_nhds_unique (hwpt y hy) ?_
    simp only [hg _ y hy0]
    exact (hpt _).comp hsub
  have hvg : Continuous (onPlane (v ∘ (g • ·))) :=
    hv.comp ((continuous_const_smul g).comp
      (OnePoint.continuous_coe.comp equivRealProdCLM.symm.continuous))
  have heq0 : w 0 = onPlane (v ∘ (g • ·)) 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hw.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)).tendsto.mono_left
        nhdsWithin_le_nhds) (hvg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ) (isOpen_ball.mem_nhds h0) |>.mp
        (eventually_mem_nhdsWithin.mono fun y hy0 hy ↦ hne hy hy0))
  have heq : EqOn (e ∘ w) (e ∘ onPlane (v ∘ (g • ·))) (ball 0 r) := fun y hy ↦ by
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [comp_apply, heq0, comp_apply]
    · rw [comp_apply, hne hy hy0, comp_apply]
  have h := tendsto_uniformity_of_tendstoLocallyUniformlyOn_onPlane isOpen_ball
    (hconv.congr_right heq) h0
  rw [map_zero, hgi] at h
  exact ⟨fun n ↦ φ n + N, fun _ _ h ↦ Nat.add_lt_add_right (hφ h) N, h⟩

/-- **Compactness of normalized spheres of minimal area.** Let `uₙ` be `J (p n)`-holomorphic
spheres, with `p n → p₀`, of areas tending to `a`, the least area of a nonconstant `J p₀`-sphere,
whose planes carry energy `m > 0` on the unit disc and at most `m` on every unit disc, with `m`
below the threshold `δ` of the small-energy estimate. Then a subsequence converges uniformly,
through an embedding `e` of `M` in a normed space, to a `J p₀`-holomorphic sphere of area `a`. -/
private theorem exists_strictMono_tendstoLocallyUniformly_of_normalized [T2Space M]
    {J : P → SmoothAlmostComplexStructure I M} {U C : Set P} {e : M → F} {c : ℝ}
    (hω : ω.IsClosed) (hωn : ω.IsNondegenerate) (hU : IsOpen U)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target)) (hJt : ∀ p ∈ C, ω.Tames (J p))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hωn.symplecticFormAt x v ((J p).almostComplexStructureAt x v)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ ⦃p⦄, p ∈ C → ∀ ⦃w : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w →
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J p).almostComplexStructureAt (w y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y).toLinearMap) →
      ∀ ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r →
        ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y < δ →
        r ^ 2 * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w z ≤ 1)
    {p : ℕ → P} {p₀ : P} (hpC : ∀ n, p n ∈ C) (hp₀ : p₀ ∈ C) (hp₀U : p₀ ∈ U)
    (hp : Tendsto p atTop (𝓝 p₀)) {a m : ℝ}
    (hmin : ∀ (v : OnePoint ℂ → M) (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (J p₀) v → (¬ ∀ z z', v z = v z') → a ≤ sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧))
    (hm : 0 < m) (hmδ : m < δ) {u : ℕ → OnePoint ℂ → M}
    (hu : ∀ n, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (u n))
    (hhol : ∀ n, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (J (p n)) (u n))
    (hum : ∀ n, ∫ y in ball 0 1, ω.planeDensity (u n) y = m)
    (hum' : ∀ n x, ∫ y in ball x 1, ω.planeDensity (u n) y ≤ m)
    (hua : Tendsto (fun n ↦ ∫ y, ω.planeDensity (u n) y) atTop (𝓝 a)) :
    ∃ (φ : ℕ → ℕ) (v : OnePoint ℂ → M), StrictMono φ ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
      ∃ hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v,
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (J p₀) v ∧
        sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) = a := by
  have hu0 (n : ℕ) := planeDensity_nonneg (hJt _ (hpC n)) (hhol n)
  have hu1 (n : ℕ) (y : ℝ × ℝ) : ω.planeDensity (u n) y ≤ 1 := by
    have h := hδ (hpC n) (contMDiff_onPlane (hu n)) (isComplexLinearMap_onPlane (hhol n)) one_pos
      ((hum' n y).trans_lt hmδ)
    rwa [one_pow, one_mul] at h
  -- The densities are at most `1`, so a subsequence converges on the plane, to a sphere `v`.
  obtain ⟨φ₁, w, hφ₁, hw, hconv, hwpt, hwh, hdens⟩ :=
    hωn.exists_strictMono_tendsto_of_floerEnergyDensity_le hU hJ
      (fun q hq ↦ hωn.tames_iff.1 (hJt q hq)) he he_inj hc hJc hpC hp₀ hp₀U hp
      (fun n ↦ contMDiff_onPlane (hu n)) (fun n ↦ isComplexLinearMap_onPlane (hhol n))
      isOpen_univ fun n y _ ↦ hu1 n y
  obtain ⟨v, rfl, ⟨hv, hvh, hva⟩, htail⟩ := exists_sphere_of_tendsto_planeDensity hω (hJt _ hp₀)
    he he_inj hc (hJc _ hp₀) hmin hm (fun n ↦ hu (φ₁ n)) (fun n ↦ hu0 (φ₁ n))
    (fun n ↦ hu1 (φ₁ n)) (fun n ↦ hum (φ₁ n)) (hua.comp hφ₁.tendsto_atTop)
    (contMDiffOn_univ.1 hw) (fun y ↦ hwh y (mem_univ y)) fun y ↦ hdens y (mem_univ y)
  -- No energy escapes to infinity, so a further subsequence converges there too.
  obtain ⟨R, hR, hR'⟩ := htail δ hδ0
  obtain ⟨φ₂, hφ₂, hinf⟩ := exists_strictMono_tendsto_uniformity_nhds_infty hωn hU hJ hJt he
    he_inj hc hJc hδ (fun n ↦ hpC (φ₁ n)) hp₀ hp₀U (hp.comp hφ₁.tendsto_atTop)
    (fun n ↦ hu (φ₁ n)) (fun n ↦ hhol (φ₁ n)) hv.continuous (fun y ↦ hwpt y (mem_univ y)) hR hR'
  refine ⟨φ₁ ∘ φ₂, v, hφ₁.comp hφ₂, tendstoLocallyUniformly_iff_forall_tendsto.2 fun x ↦ ?_,
    hv, hvh, hva⟩
  induction x using OnePoint.rec with
  | infty => exact hinf
  | coe z =>
    have h := tendsto_uniformity_of_tendstoLocallyUniformlyOn_onPlane (g := 1) (u := u ∘ φ₁)
      (v := v) (e := e) isOpen_univ (by simpa only [one_smul, comp_def] using hconv)
      (mem_univ (equivRealProdCLM z))
    rw [one_smul, ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.comp (hφ₂.tendsto_atTop.prodMap tendsto_id)

/-- **Compactness of pseudoholomorphic spheres of minimal area.** Let `J p` be almost complex
structures on a closed manifold `M`, depending on a parameter `p` in a finite-dimensional space,
`C²` jointly in `p` and the point of `M` near `p₀`, and tamed by the closed two-form `ω`. Let `uₙ`
be `J (p n)`-holomorphic spheres, with `p n → p₀`, of areas tending to `a > 0`, and suppose that
every nonconstant `J p₀`-holomorphic sphere has area at least `a`. Then there are Möbius
transformations `gₙ` for which a subsequence of the spheres `uₙ ∘ (gₙ • ·)` converges uniformly on
the Riemann sphere, to a `J p₀`-holomorphic sphere of area `a`. -/
theorem exists_strictMono_tendsto_comp_smul_of_forall_le_sphereIntegral [T2Space M]
    (hω : ω.IsClosed) {J : P → SmoothAlmostComplexStructure I M} {U : Set P} (hU : IsOpen U)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target)) {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀))
    (hp₀ : p₀ ∈ U) (hJt : ∀ n, ω.Tames (J (p n))) (hJt₀ : ω.Tames (J p₀)) {a : ℝ} (ha : 0 < a)
    (hmin : ∀ (v : OnePoint ℂ → M) (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (J p₀) v → (¬ ∀ z z', v z = v z') → a ≤ sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧))
    {u : ℕ → C(OnePoint ℂ, M)} (hu : ∀ n, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (u n))
    (hhol : ∀ n, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (J (p n)) (u n))
    (hua : Tendsto (fun n ↦ sphereIntegral ω.val (u n ∞)
      (HomotopyGroup.map (u n) rfl ⟦riemannSphereSquare⟧)) atTop (𝓝 a)) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → PSL(2, ℂ)) (v : C(OnePoint ℂ, M)), StrictMono φ ∧
      Tendsto (fun n ↦ (u (φ n)).comp ⟨(g n • ·), continuous_const_smul (g n)⟩) atTop (𝓝 v) ∧
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (J p₀) v ∧
      sphereIntegral ω.val (v ∞) (HomotopyGroup.map v rfl ⟦riemannSphereSquare⟧) = a := by
  have hωn := hJt₀.isNondegenerate
  -- Drop the first parameters, so that the others lie in a compact subset of `U`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually (hU.mem_nhds hp₀))
  have hpN := hp.comp (tendsto_add_atTop_nat N)
  have hC := hpN.isCompact_insert_range
  set C := insert p₀ (range (p ∘ (· + N)))
  have hCU : C ⊆ U := insert_subset hp₀ (range_subset_iff.2 fun n ↦ hN _ (Nat.le_add_left _ _))
  have hCt : ∀ q ∈ C, ω.Tames (J q) := by
    rintro q (rfl | ⟨n, rfl⟩)
    exacts [hJt₀, hJt _]
  have hCt' (q : P) (hq : q ∈ C) := hωn.tames_iff.1 (hCt q hq)
  -- Embed `M` in a Euclidean space; there the structures are uniformly tame over `C`.
  obtain ⟨k, ⟨e⟩⟩ := SmoothEmbedding.exists_nonempty_euclidean_of_compact (I := I) (M := M)
  have he (x : M) : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) e x :=
    (e.contMDiff x).mdifferentiableAt (by simp)
  obtain ⟨c, hc, hJc⟩ := hωn.exists_pos_forall_mul_norm_mvfderiv_sq_le (K := univ)
    (J := fun p ↦ (J p).almostComplexStructureAt) hC isCompact_univ
    (fun α _ ↦ ((hJ α).continuousOn.mono (prod_mono_left hCU)).congr fun q _ ↦
      Floer.almostComplexInChartAt_almostComplexStructureAt J α q)
    (fun q hq x _ ↦ hCt' q hq x) (e.contMDiff.of_le (by simp))
  have hJc' (q : P) (hq : q ∈ C) (x : M) := hJc q hq x (mem_univ x)
  obtain ⟨δ, hδ0, hδ⟩ := hωn.exists_pos_forall_sq_mul_floerEnergyDensity_le_one hU hC hCU hJ hCt'
    he e.isEmbedding.injective hc hJc'
  -- Reparametrize so that the unit disc about `0` carries the most energy of all unit discs.
  have hm : 0 < min δ a / 2 := by positivity
  have hua' : Tendsto (fun n ↦ ∫ y, ω.planeDensity (u n) y) atTop (𝓝 a) :=
    hua.congr fun n ↦ (integral_planeDensity hω (hu n)).symm
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hua'.eventually
    (lt_mem_nhds (by linarith [min_le_right δ a] : min δ a / 2 < a)))
  choose g hg hg' using fun n ↦ exists_psl_setIntegral_planeDensity_eq (hJt (n + N' + N))
    (hu _) (hhol _) hm (hN' (n + N' + N) (by omega))
  have hsub : Tendsto (fun n ↦ n + N' + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp (tendsto_add_atTop_nat N')
  have hug (n : ℕ) := (hu (n + N' + N)).comp (contMDiff_const_smul (g n))
  obtain ⟨φ, v, hφ, hconv, hv, hvh, hva⟩ :=
    exists_strictMono_tendstoLocallyUniformly_of_normalized hω hωn hU hJ hCt he
      e.isEmbedding.injective hc hJc' hδ0 hδ (p := fun n ↦ p (n + N' + N))
      (fun n ↦ mem_insert_of_mem _ ⟨n + N', rfl⟩) (mem_insert _ _) hp₀
      (hp.comp hsub) hmin hm (by linarith [min_le_left δ a]) hug
      (fun n ↦ (hhol _).comp_smul (g n)) hg hg' ((hua'.comp hsub).congr fun n ↦ by
        rw [integral_planeDensity hω (hug n), sphereIntegral_comp_smul hω (hu _),
          comp_apply, integral_planeDensity hω (hu _)])
  refine ⟨fun n ↦ φ n + N' + N, g ∘ φ, ⟨v, hv.continuous⟩,
    fun _ _ h ↦ by have := hφ h; dsimp only; omega, ?_, hv, hvh, hva⟩
  rw [(ContinuousMap.isEmbedding_postcomp ⟨e, e.contMDiff.continuous⟩
    e.isEmbedding).tendsto_nhds_iff]
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hconv

end Sphere

end TauCeti.SmoothTwoForm
