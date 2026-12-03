/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Closed
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Compactness of the capping family on the whole capped plane

The pair-of-pants product is unital on the right because gluing the negative PSS plane of `H_1`
into the input at `1` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts compare
with continuation maps. The comparison runs along the capping family: the perturbations
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_1) H 1 L`, for neck lengths `L > 4`, on
the capped plane `S₀ = ℂ ∖ {0}`, where `1` is an ordinary point. Its solutions have one input end,
at `0`, and one output end, at `∞`. Gromov–Floer compactness for this family is known on one
compact window of `S₀` at a time
(`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves it on the whole capped plane,
in a closed manifold `M`: a sequence of solutions for neck lengths in a compact window
`C ⊆ (4, ∞)`, of change of capped action at most `A`, has a subsequence whose neck lengths converge
in `C` and which converges on all of `S₀` off a finite set `Z` of bubbling points, with
`#Z * δ ≤ A + B_1 + (B_0 + B_1 + B_∞)` for bounds `|H_r| ≤ B_r` and a threshold `δ > 0` that
depends only on the data. The bubbling set may contain the point `1`, where the plane is inserted.

The capped plane `S₀` is the union of two windows, the pair of pants `S` and the disc
`|w - 1| < 1/4` about the capped puncture.

* **On `S`.** Once the Hamiltonian of the capped end is set to `0`, the family is cylindrical on
  the three ends of `S`, with data independent of the neck length: beyond the height `L` of each
  end it is `H_0(t) dt` on the end at `0`, `0` on the capped end at `1` and `H_∞(t) dt` on the end
  at `∞` (`TauCeti.Floer.plumbedPerturbation_single_inf_eq_smul_endAngularForm`). Since the neck
  lengths of `C` are bounded, this holds beyond one height for the whole window, and the
  whole-domain compactness theorem for families that are cylindrical on the ends,
  `exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical` in
  the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, applies. The components of `K_L` are `C³`
  jointly in the neck length, the point of `S₀` and the target point
  (`TauCeti.Floer.contMDiffAt_uncurry_plumbedPerturbation_single_inf_apply`), so their Hamiltonian
  vector fields are `C²` in every chart and bounded over compact parts of `C × S₀`.
* **On the disc.** The closed disc lies in a compact window of `S₀`, where the compactness
  theorem of the family on compact windows applies.

The energy over every measurable part of `S₀` is at most the change of capped action plus the
curvature allowance
(`IsNondegenerate.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le` in the namespace
`TauCeti.SmoothTwoForm`), and the diagonal argument over the two windows
(`TauCeti.exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le`) runs
for the energy densities of the solutions on `S₀`. On the disc, the bounds on compact sets off the
bubbling points are bounds near each of their points
(`TauCeti.forall_exists_mem_nhds_eventually_forall_le_of_isCompact`).

The structures `J_L` are taken cylindrical beyond some height `T₀` on each end of `S`, with end
structures independent of `L`. On the capped end this forces `J_L` to be constant near `1`, as the
structures of the family are near the pole of the inserted plane. For smooth solutions the limit
is a `C¹` solution for the limit neck length off `Z`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Regularity`). The bubbles at
the points of `Z`, the Floer cylinders breaking off along the two ends and the long-neck end
`L → ∞` are not treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_capping_ne_zero`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: compactness off finitely many bubbling points on the
  whole capped plane `ℂ ∖ {0}` for the capping family in a closed manifold.
* `integrableOn_and_setIntegral_floerEnergyDensity_capping_le`, in the same namespace: the energy
  of a solution of the capping family over every measurable part of the capped plane is at most its
  change of capped action plus the curvature allowance.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

/-- **The two windows of the capped plane.** The capped plane `S₀ = ℂ ∖ {0}` is the union of the
pair of pants `S = ℂ ∖ {0, 1}` and the open disc `|w - 1| < 1/4` about the capped puncture, and
the closed disc `|w - 1| ≤ 1/4` is a compact part of `S₀`. -/
private theorem thricePuncturedSphereReal_union_ball_one :
    thricePuncturedSphereReal ∪ equivRealProdCLM.symm ⁻¹' ball 1 (1 / 4) =
      {z | equivRealProdCLM.symm z ≠ 0} ∧
    IsOpen (equivRealProdCLM.symm ⁻¹' ball (1 : ℂ) (1 / 4)) ∧
    thricePuncturedSphereReal ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧
    IsCompact (equivRealProdCLM.symm ⁻¹' closedBall (1 : ℂ) (1 / 4)) ∧
    equivRealProdCLM.symm ⁻¹' closedBall (1 : ℂ) (1 / 4) ⊆
      {z | equivRealProdCLM.symm z ≠ 0} := by
  have hD : equivRealProdCLM.symm ⁻¹' closedBall (1 : ℂ) (1 / 4) ⊆
      {z | equivRealProdCLM.symm z ≠ 0} := fun z hz h ↦ by
    rw [mem_preimage, mem_closedBall, h, dist_zero_left, norm_one] at hz
    norm_num at hz
  refine ⟨?_, isOpen_ball.preimage equivRealProdCLM.symm.continuous,
    fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).1,
    equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _), hD⟩
  ext z
  refine ⟨fun hz ↦ hz.elim (fun hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).1)
    fun hz ↦ hD (preimage_mono ball_subset_closedBall hz), fun hz ↦ ?_⟩
  by_cases h1 : equivRealProdCLM.symm z = 1
  · exact Or.inr (by rw [mem_preimage, h1]; exact mem_ball_self (by norm_num))
  · exact Or.inl (mem_thricePuncturedSphereReal_iff.2 ⟨hz, h1⟩)

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ} {e : M → F}

omit [I.Boundaryless] in
/-- Over a compact set of neck lengths `L > 4` and points of the capped plane `S₀ = ℂ ∖ {0}`, the
pushforwards through `e` of the Hamiltonian vector fields of the components of the capping family
are bounded. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_capping_le
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {D : Set (ℝ × (ℝ × ℝ))} (hD : IsCompact D)
    (hD₀ : D ⊆ Ioi 4 ×ˢ {z | equivRealProdCLM.symm z ≠ 0}) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦ plumbedPerturbation
        (Pi.single inf (Hb one)) Hb one q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦ plumbedPerturbation
        (Pi.single inf (Hb one)) Hb one q.1 (equivRealProdCLM.symm q.2) y Complex.I) x)‖ ≤ B := by
  have hB (w : ℂ) := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD he
    (f := fun (p : ℝ × (ℝ × ℝ)) y ↦
      plumbedPerturbation (Pi.single inf (Hb one)) Hb one p.1 (equivRealProdCLM.symm p.2) y w)
    fun p hp x ↦ (contMDiffAt_uncurry_plumbedPerturbation_single_inf_apply (q := one) (by simp)
      hHb hHbs w (hD₀ hp).1 (eq_endCenter_one_or_of_ne_zero (hD₀ hp).2) x).of_le (by norm_num)
  obtain ⟨Bs, hBs⟩ := hB 1
  obtain ⟨Bt, hBt⟩ := hB Complex.I
  exact ⟨max Bs Bt, fun q hq x ↦ ⟨(hBs q hq x).trans (le_max_left _ _),
    (hBt q hq x).trans (le_max_right _ _)⟩⟩

/-- **On the pair of pants.** With the Hamiltonian of the capped end set to `0`, the capping
family is cylindrical on the three ends of `S = ℂ ∖ {0, 1}` beyond a height that serves every neck
length of a compact window, so the whole-domain compactness theorem for families that are
cylindrical on the ends applies on `S`. -/
private theorem exists_pos_forall_subseq_off_finset_thricePuncturedSphereReal_capping
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ L ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J L z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, L k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) w ≤ A) ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- Each component of the perturbations is `C³` jointly in the neck length, the domain point and
  -- the target point, so its Hamiltonian vector field is `C²` in every chart.
  have hK (w : ℂ) (p : ℝ × (ℝ × ℝ)) (hp : p ∈ Ioi 4 ×ˢ thricePuncturedSphereReal) (x : M) :=
    contMDiffAt_uncurry_plumbedPerturbation_single_inf_apply (n := (2 : ℕ∞) + 1) (q := one)
      (by simp) hHb hHbs w hp.1 (Or.inr (mem_thricePuncturedSphereReal_iff.1 hp.2)) x
  have hWS : IsOpen (W ∩ Ioi 4 ×ˢ thricePuncturedSphereReal) :=
    hW.inter (isOpen_Ioi.prod isOpen_thricePuncturedSphereReal)
  -- Beyond the height `max T₀ b`, for a bound `b` of the neck lengths of `C`, the family is
  -- `H_0(t) dt`, `0` and `H_∞(t) dt` on the ends at `0`, `1` and `∞`.
  obtain ⟨b, hb⟩ := hC.bddAbove
  exact hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical
    (H := update Hb one 0) (K := fun L ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L)
    (J := J) hWS hC (subset_inter hCW (prod_mono hC₄ subset_rfl))
    (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (hK 1) α).mono
      (prod_mono inter_subset_right subset_rfl))
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (hK Complex.I) α).mono
      (prod_mono inter_subset_right subset_rfl))
    hJt hJc (fun D hD hDS ↦ (exists_forall_norm_mvfderiv_hamiltonianVectorField_capping_le hω hHb
      hHbs (hC.prod hD)
      (Set.prod_mono hC₄ fun _ hz ↦ (mem_thricePuncturedSphereReal_iff.1 (hDS hz)).1) he).imp
        fun _ h L hL z hz ↦ h (L, z) ⟨hL, hz⟩)
    (T₀ := max T₀ b)
    (fun L hL q w x hw ↦ plumbedPerturbation_single_inf_eq_smul_endAngularForm (by simp)
      ((by norm_num : (2 : ℝ) < 4).trans (hC₄ hL)) q ((hb hL).trans ((le_max_right _ _).trans hw))
      x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hHb one)
    (forall_update_zero (P := fun f ↦ ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry f))
      contMDiff_const hHbs one)
    (fun L hL q s t x hs ↦ hJe L hL q s t x ((le_max_left _ _).trans hs)) he he_inj

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy over the parts of the capped plane.** For a solution `u` of the capping family of
neck length `L > 4` whose change of capped action is at most `A`, under the hypotheses of the
capping-family energy bound
(`IsNondegenerate.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le` in the namespace
`TauCeti.SmoothTwoForm`), the energy density is integrable over every measurable part `Ω` of the
capped plane, with integral at most `A + Bb 1 + ∑ r, Bb r`. -/
theorem integrableOn_and_setIntegral_floerEnergyDensity_capping_le
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) {L : ℝ} (hL : 4 < L)
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z ≠ 0})
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, equivRealProdCLM.symm z ≠ 0 → (hω.symplecticFormAt (u z)).Tames (J z))
    (hfl : ∀ z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {x₀ x_inf : ℝ → M} (hx₀ : ∀ t, Tendsto (fun s ↦ u (endChart zero (s, t))) atTop (𝓝 (x₀ t)))
    (hx_inf : ∀ t, Tendsto (fun s ↦ u (endChart zero (s, t))) atBot (𝓝 (x_inf t)))
    (hE : IntegrableOn (ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) (u ∘ endChart zero)) (univ ×ˢ Icc 0 1))
    (hAr : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u ∘ endChart zero) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) z ((u ∘ endChart zero) z)) (univ ×ˢ Icc 0 1))
    {A : ℝ} (hA : (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u ∘ endChart zero) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ t)) - (∫ t in 0..1, Hb inf t (x_inf t)) ≤ A)
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) (hΩS : Ω ⊆ {z | equivRealProdCLM.symm z ≠ 0}) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x Complex.I) u) Ω ∧
    ∫ z in Ω, ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x Complex.I) u z ≤ A + Bb one + ∑ r, Bb r := by
  have hS₀ : IsOpen {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 0} :=
    isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  refine ⟨ω.integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf hHb hHbs hL hΩ hΩS
    (fun z hz ↦ (hu.contMDiffAt (hS₀.mem_nhds (hΩS hz))).mdifferentiableAt one_ne_zero) hE, ?_⟩
  have h := hω.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le hHb hHbs hL hBb hu
    hJ hfl hx₀ hx_inf hE hAr hR hΩ hΩS
  linarith

/-- **Solutions of the capping family in a closed manifold converge off finitely many bubbling
points on the whole capped plane.** Let `ω` be a nondegenerate two-form on a closed manifold `M`,
let `Hb` be period-one `C³` Hamiltonians with `|Hb r| ≤ Bb r`, and let `K_L` be the datum obtained
by plumbing the negative plane with Hamiltonian `Hb 1` into the input end at `1` of the pair of
pants with Hamiltonians `Hb`, along a neck of length `L`. Let `J_L(z, x)` be structures on the
tangent spaces of `M`, tamed by `ω` for `L` in a compact window `C ⊆ (4, ∞)` of neck lengths and
`z` in the capped plane `S₀ = ℂ ∖ {0}` (in real coordinates), which read in the chart at every
point of `M` are `C²` jointly in `(L, z, y)` on `W × (chart target)` for an open `W ⊇ C × S₀`, and
which beyond `T₀` are structures `J_q(t, x)` independent of `L` in the end coordinates of each end
`q` of `S = ℂ ∖ {0, 1}`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding, and over every compact `D ⊆ S₀` let the structures `J_L`, `L ∈ C`, be uniformly
tame with respect to `e`. There is a threshold `δ > 0` with the following property. Let `uₖ` be
`C³` maps from `S₀` to `M` solving the Floer equation `(du - X_{K_{Lₖ}})^{0,1} = 0` there for the
structures `J_{Lₖ}(z, u)`, with `Lₖ ∈ C`. Read `uₖ` in the coordinates `(s, t)` of the end at `0`,
and suppose that its loops converge pointwise to `x₀ₖ` as `s → ∞` and to `x_infₖ` as `s → -∞`,
that its energy, area and curvature densities in these coordinates are integrable over the strip
`ℝ × [0, 1]`, and that the change of capped action
`∫ (uₖ ∘ φ_0)^*ω + ∫₀¹ Hb 0 (t, x₀ₖ(t)) dt - ∫₀¹ Hb ∞ (t, x_infₖ(t)) dt` is at most `A`. Then
there are a subsequence `φ`, a limit `L₀ ∈ C` of the neck lengths `L_{φ n}`, a finite set
`Z ⊆ S₀` with `#Z * δ ≤ A + Bb 1 + ∑ r, Bb r` and a map `v : S₀ \ Z → M`, continuous, such that
along `φ` every disc about a point of `Z` eventually carries energy at least `δ`, the energy
densities are eventually bounded near every point of `S₀ \ Z`, and the solutions converge to `v` on
`S₀ \ Z`, locally uniformly after applying `e` and pointwise in `M`. The point `1`, where the plane
is inserted, is treated like any other point of `S₀`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_capping_ne_zero
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) → ∃ κ > 0, ∀ L ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J L z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₀ x_inf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, L k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atTop (𝓝 (x₀ k t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atBot (𝓝 (x_inf k t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (cappedCylinderComponent Hb (L k) 1)
        (cappedCylinderComponent Hb (L k) Complex.I) (u k ∘ endChart zero)) (univ ×ˢ Icc 0 1)) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, IntegrableOn (fun z ↦ ω.hamiltonianCurvature (cappedCylinderComponent Hb (L k) 1)
        (cappedCylinderComponent Hb (L k) Complex.I) z ((u k ∘ endChart zero) z))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ k t)) - (∫ t in 0..1, Hb inf t (x_inf k t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧
        Z.card * δ ≤ A + Bb one + ∑ r, Bb r ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) w ≤ A') ∧
        ContinuousOn v ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        ∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨hU, hD, hSS₀, hD₀, hD₀₀⟩ := thricePuncturedSphereReal_union_ball_one
  have hS₀ : IsOpen {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 0} :=
    isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  -- The thresholds of the two windows: the pair of pants and the disc about the capped puncture.
  obtain ⟨δ₁, hδ₁, hS⟩ :=
    exists_pos_forall_subseq_off_finset_thricePuncturedSphereReal_capping hω hHb hHbs hW hC hC₄
      ((prod_mono subset_rfl hSS₀).trans hCW) hJ (fun L hL z hz ↦ hJt L hL z (hSS₀ hz))
      (fun D hD hDS ↦ hJc D hD fun z hz ↦ hSS₀ (hDS hz)) hJe he he_inj
  obtain ⟨κ, hκ, hκD⟩ := hJc _ hD₀ hD₀₀
  obtain ⟨B', hB'⟩ :=
    exists_forall_norm_mvfderiv_hamiltonianVectorField_capping_le hω hHb hHbs (hC.prod hD₀)
      (Set.prod_mono hC₄ fun _ hz ↦ hD₀₀ hz) he
  obtain ⟨δ₂, hδ₂, hdisc⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping hHb hHbs
      hBb hW hC hC₄ hD₀ hD₀₀ ((prod_mono subset_rfl hD₀₀).trans hCW) hJ hJt
      (fun x ↦ (he x).mdifferentiableAt one_ne_zero) he_inj hκ hκD
      (fun L hL z hz x ↦ (hB' (L, z) ⟨hL, hz⟩ x).1) fun L hL z hz x ↦ (hB' (L, z) ⟨hL, hz⟩ x).2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun L u x₀ x_inf A hLC hu hfl hx₀ hx_inf hE hAr hR hA ↦ ?_⟩
  -- The Floer energy over every measurable part of `S₀` is integrable and at most
  -- `A + Bb 1 + ∑ r, Bb r`.
  have hEk (k : ℕ) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
      (hΩS : Ω ⊆ {z | equivRealProdCLM.symm z ≠ 0}) :=
    integrableOn_and_setIntegral_floerEnergyDensity_capping_le hω hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC k)) hBb ((hu k).of_le (by norm_num))
      (fun z hz ↦ hJt _ (hLC k) z hz _) (hfl k) (hx₀ k) (hx_inf k) (hE k) (hAr k) (hR k) (hA k)
      hΩ hΩS
  -- First make the neck lengths converge, then run the diagonal argument over the two windows.
  obtain ⟨L₀, hL₀, ψ, hψ, hLψ⟩ := hC.tendsto_subseq hLC
  obtain ⟨φ, hφ, h⟩ :=
    exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le
      (Bool.forall_bool.2 ⟨hD, isOpen_thricePuncturedSphereReal⟩) (union_eq_iUnion ▸ hU)
      (u := fun k ↦ u (ψ k)) he.continuous he_inj (fun k ↦ (hu _).continuousOn)
      (g := fun k ↦ ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (ψ k))
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (ψ k))
          (equivRealProdCLM.symm z) x Complex.I) (u (ψ k))) (lt_min hδ₁ hδ₂)
      (fun k z hz ↦ floerEnergyDensity_nonneg hω (hJt _ (hLC _) z hz _) (hfl _ z hz))
      (fun k ↦ (hEk _ hS₀.measurableSet subset_rfl).1)
      (fun k ↦ (hEk _ hS₀.measurableSet subset_rfl).2)
      fun b ψ' _ ↦ by
        cases b
        · -- On the disc about the capped puncture, bounds on compact sets are local bounds.
          obtain ⟨φ, hφ, -, -, -, Z, -, -, hconc, hbd, v, -, hconv, -⟩ :=
            hdisc hD (preimage_mono ball_subset_closedBall) (fun k ↦ hLC (ψ (ψ' k)))
              (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hx₀ _) (fun k ↦ hx_inf _) (fun k ↦ hE _)
              (fun k ↦ hAr _) (fun k ↦ hR _) fun k ↦ hA _
          exact ⟨φ, hφ, Z, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦
            (min_le_right _ _).trans hn, forall_exists_mem_nhds_eventually_forall_le_of_isCompact
              (hD.sdiff Z.finite_toSet.isClosed) fun K hK hKZ ↦
                (hbd K hK hKZ).imp fun _ hA ↦ .of_forall hA, _, hconv⟩
        · -- On the pair of pants.
          obtain ⟨φ, hφ, -, -, -, Z, v, -, -, hconc, hbd, -, hconv, -⟩ :=
            hS (L := fun k ↦ L (ψ (ψ' k))) (u := fun k ↦ u (ψ (ψ' k))) (fun k ↦ hLC _)
              (fun k ↦ (hu _).mono hSS₀) (fun k z hz ↦ hfl _ z (hSS₀ hz))
              (fun k ↦ (hEk _ isOpen_thricePuncturedSphereReal.measurableSet hSS₀).1)
              fun k ↦ (hEk _ isOpen_thricePuncturedSphereReal.measurableSet hSS₀).2
          exact ⟨φ, hφ, Z, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦
            (min_le_left _ _).trans hn, hbd, _, hconv⟩
  exact ⟨ψ ∘ φ, hψ.comp hφ, L₀, hL₀, hLψ.comp hφ.tendsto_atTop, h⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
