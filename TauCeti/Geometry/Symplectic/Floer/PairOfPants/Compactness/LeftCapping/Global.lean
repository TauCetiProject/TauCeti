/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Closed
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Compactness of the input-exchange family capped at `0` on the whole capped domain

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts compare
with continuation maps. The comparison runs along the input-exchange family capped at `0`: the
perturbations `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `c ∈ [0, 1]`, at a fixed
neck length `L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, where `0` is an ordinary point. Its
solutions have one input end, at `1`, and one output end, the end at `∞` recentred at `c`.
Gromov–Floer compactness for this family is known on one compact window of `S₁` at a time
(`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedExchange` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves it on the whole capped domain,
in a closed manifold `M`: a sequence of solutions for parameters in a compact window
`C ⊆ [0, 1]`, of topological energy at most `A`, has a subsequence whose parameters converge in
`C` and which converges on all of `S₁` off a finite set `Z` of bubbling points, with
`#Z * δ ≤ A + (B₀ + (B₀ + B₁ + B_∞))` for a threshold `δ > 0` that depends only on the data. The
bubbling set may contain the point `0`, where the plane is inserted.

The domain `S₁` is the union of two windows, the pair of pants `S` and the disc `|w| < 1/4`
about the capped puncture.

* **On `S`.** The family is cylindrical on the three ends of `S`, with data independent of `c`,
  once the Hamiltonian of the capped end is set to `0`: beyond the height `L` of an input end it
  is `H_1(t) dt` on the end at `1` and `0` on the end at `0`
  (`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm`), and beyond the height `2`
  of the output end its translate `w ↦ K_c(w + c)` is `H_∞(t) dt`
  (`TauCeti.Floer.cappedExchangePerturbation_add_eq_smul_endAngularForm`). The whole-domain
  compactness theorem for families with a recentred output end,
  `exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_recentered` in
  the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, applies with the centre `a(c) = c`. The
  components of `K_c` are `C³` jointly in the parameter, the point of `S₁` and the target point
  (`TauCeti.Floer.contMDiffAt_uncurry_cappedExchangePerturbation_apply`), so their Hamiltonian
  vector fields are `C²` in every chart and bounded over compact parts of `C × S₁`.
* **On the disc.** The disc lies in a compact window of `S₁`, where the compactness theorem of the
  family on compact windows applies.

The energy over every part of `S₁` is at most the topological energy plus
`B₀ + (B₀ + B₁ + B_∞)`
(`IsNondegenerate.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le`), and the
diagonal argument over the two windows
(`TauCeti.exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le`) runs
for the energy densities of the solutions on `S₁`, whose integrals over `S₁` are those over `S`
since the point `0` is a null set. On the disc, the bounds on compact sets off the bubbling points
are bounds near each of their points
(`TauCeti.forall_exists_mem_nhds_eventually_forall_le_of_isCompact`).

The structures `J_c` are taken cylindrical beyond some height `T₀` on each end of `S`: in the end
chart of an input end and in the end chart recentred at `c` of the output end, with end structures
independent of `c`. On the capped end this forces `J_c` to be constant near `0`, as the
structures of the family are near the pole of the inserted plane. The bubbles at the points of
`Z`, the regularity of the limit and the Floer cylinders breaking off along the two ends are not
treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedExchange_ne_one`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`: compactness off finitely many bubbling points
  on the whole capped domain `ℂ ∖ {1}` for the input-exchange family capped at `0` in a closed
  manifold.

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

/-- **The two windows of the capped domain.** The capped domain `S₁ = ℂ ∖ {1}` is the union of
the pair of pants `S = ℂ ∖ {0, 1}` and the open disc `|w| < 1/4` about the capped puncture, the
closed disc `|w| ≤ 1/4` is a compact part of `S₁`, and `S₁` lies in `S` up to a null set. -/
private theorem thricePuncturedSphereReal_union_ball_and_ae_le :
    thricePuncturedSphereReal ∪ equivRealProdCLM.symm ⁻¹' ball 0 (1 / 4) =
      {z | equivRealProdCLM.symm z ≠ 1} ∧
    IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (1 / 4)) ∧
    thricePuncturedSphereReal ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
    IsCompact (equivRealProdCLM.symm ⁻¹' closedBall (0 : ℂ) (1 / 4)) ∧
    equivRealProdCLM.symm ⁻¹' closedBall (0 : ℂ) (1 / 4) ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
    {z | equivRealProdCLM.symm z ≠ 1} ≤ᵐ[volume] thricePuncturedSphereReal := by
  have hD : equivRealProdCLM.symm ⁻¹' closedBall (0 : ℂ) (1 / 4) ⊆
      {z | equivRealProdCLM.symm z ≠ 1} := fun z hz h ↦ by
    rw [mem_preimage, mem_closedBall_zero_iff, h, norm_one] at hz
    norm_num at hz
  refine ⟨?_, isOpen_ball.preimage equivRealProdCLM.symm.continuous,
    fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).2,
    equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _), hD,
    by filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz _ using hz⟩
  ext z
  refine ⟨fun hz ↦ hz.elim (fun hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).2)
    fun hz ↦ hD (preimage_mono ball_subset_closedBall hz), fun hz ↦ ?_⟩
  by_cases h0 : equivRealProdCLM.symm z = 0
  · exact Or.inr (by rw [mem_preimage, mem_ball_zero_iff, h0, norm_zero]; norm_num)
  · exact Or.inl (mem_thricePuncturedSphereReal_iff.2 ⟨h0, hz⟩)

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L : ℝ} {e : M → F}

omit [I.Boundaryless] in
/-- Over a compact set of pairs `(c, z)` of a parameter and a point of the capped domain, the
pushforwards through `e` of the Hamiltonian vector fields of the components of the family are
bounded. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedExchange_le
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (hL : 4 < L)
    {D : Set (ℝ × (ℝ × ℝ))} (hD : IsCompact D) (hD₁ : ∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ L', ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ cappedExchangePerturbation H L q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ L' ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ cappedExchangePerturbation H L q.1 (equivRealProdCLM.symm q.2) y Complex.I)
          x)‖ ≤ L' := by
  have hL' (w : ℂ) := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD he
    (f := fun (p : ℝ × (ℝ × ℝ)) y ↦
      cappedExchangePerturbation H L p.1 (equivRealProdCLM.symm p.2) y w)
    fun p hp x ↦
      (contMDiffAt_uncurry_cappedExchangePerturbation_apply hH hHs hL w (hD₁ _ hp) x).of_le
        (by norm_num)
  obtain ⟨Ls, hLs⟩ := hL' 1
  obtain ⟨Lt, hLt⟩ := hL' Complex.I
  exact ⟨max Ls Lt, fun q hq x ↦ ⟨(hLs q hq x).trans (le_max_left _ _),
    (hLt q hq x).trans (le_max_right _ _)⟩⟩

/-- **On the pair of pants.** With the Hamiltonian of the capped end set to `0`, the family is
cylindrical on the three ends of `S = ℂ ∖ {0, 1}`, its output end recentred at the parameter, so
the whole-domain compactness theorem for families with a recentred output end applies on `S`. -/
private theorem exists_pos_forall_subseq_off_finset_thricePuncturedSphereReal_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ c ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k)) thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) w ≤ A) ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hS₁ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : equivRealProdCLM.symm z ≠ 1 :=
    (mem_thricePuncturedSphereReal_iff.1 hz).2
  have hWS : IsOpen (W ∩ univ ×ˢ thricePuncturedSphereReal) :=
    hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)
  have hWS₁ : W ∩ univ ×ˢ thricePuncturedSphereReal ⊆ univ ×ˢ {z | equivRealProdCLM.symm z ≠ 1} :=
    fun p hp ↦ ⟨mem_univ _, hS₁ _ hp.2.2⟩
  -- Beyond the height `max T₀ L` the family is `H_1(t) dt` and `0` on the input ends, and its
  -- translate by `c` is `H_∞(t) dt` on the output end.
  exact hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_recentered
    (H := update H zero 0) (K := fun c ↦ cappedExchangePerturbation H L c) (J := J) hWS hC
    (subset_inter hCW (prod_mono (subset_univ _) subset_rfl))
    (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
    (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation (n := 2) hω hH
      hHs hL 1 α).mono (prod_mono hWS₁ subset_rfl))
    (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation (n := 2) hω hH
      hHs hL Complex.I α).mono (prod_mono hWS₁ subset_rfl))
    hJt hJc (fun D hD hDS ↦ (exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedExchange_le
      hω hH hHs hL (hC.prod hD) (fun q hq ↦ hS₁ q.2 (hDS hq.2)) he).imp
        fun _ h c hc z hz x ↦ h (c, z) ⟨hc, hz⟩ x) (a := id) continuousOn_id
    (T₀ := max T₀ L)
    (fun c hc q hq w x hw ↦ cappedExchangePerturbation_eq_smul_endAngularForm (by linarith)
      (hC₀₁ hc).1 (hC₀₁ hc).2 hq ((le_max_right _ _).trans hw) x)
    (fun c hc w x hw ↦ by
      rw [update_of_ne (by decide)]
      exact cappedExchangePerturbation_add_eq_smul_endAngularForm (by linarith) (hC₀₁ hc).1
        (hC₀₁ hc).2 (by linarith [le_max_right T₀ L]) x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH zero)
    (forall_update_zero (P := fun f ↦ ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry f))
      contMDiff_const hHs zero)
    (fun c hc q hq s t x hs ↦ hJe c hc q hq s t x ((le_max_left _ _).trans hs))
    (fun c hc s t x hs ↦ hJe' c hc s t x ((le_max_left _ _).trans hs)) he he_inj

/-- **Solutions of the input-exchange family capped at `0` in a closed manifold converge off
finitely many bubbling points on the whole capped domain.** Let `ω` be a nondegenerate two-form on
a closed manifold `M`, let `H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`, fix a neck
length `L > 4`, and let `K_c` be the perturbations of the input-exchange family capped at `0`. Let
`J_c(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` for `c` in a compact window
`C ⊆ [0, 1]` of parameters and `z` in the capped domain `S₁ = ℂ ∖ {1}` (in real coordinates),
which read in the chart at every point of `M` are `C²` jointly in `(c, z, y)` on
`W × (chart target)` for an open `W ⊇ C × S₁`, and which beyond `T₀` are structures `J_q(t, x)`
independent of `c` in the end coordinates of each input end `q` of `S = ℂ ∖ {0, 1}` and of the
output end recentred at `c`. Let `e : M → F` be an injective `C¹` map into a normed space, such as
the Whitney embedding, and over every compact `D ⊆ S₁` let the structures `J_c`, `c ∈ C`, be
uniformly tame with respect to `e`. There is a threshold `δ > 0` with the following property. Let
`uₖ` be `C³` maps from `S₁` to `M` solving the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0` there
for the structures `J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose loops along the input end at `1` and along
the output end recentred at `cₖ` converge pointwise to loops `x₁ₖ` and `x_∞ₖ`, whose symplectic
area densities are integrable over `S`, and whose topological energy
`∫_S uₖ^*ω + ∫₀¹ H_1(t, x₁ₖ(t)) dt - ∫₀¹ H_∞(t, x_∞ₖ(t)) dt` is at most `A`; their Floer energy
densities are then integrable over `S`. Then there are a
subsequence `φ`, a limit `c₀ ∈ C` of the parameters `c_{φ n}`, a finite set `Z ⊆ S₁` with
`#Z * δ ≤ A + (B_0 + (B_0 + B_1 + B_∞))` and a map `v : S₁ \ Z → M`, continuous, such that along
`φ` every disc about a point of `Z` eventually carries energy at least `δ`, the energy densities
are eventually bounded near every point of `S₁ \ Z`, and the solutions converge to `v` on
`S₁ \ Z`, locally uniformly after applying `e` and pointwise in `M`. The point `0`, where the
plane is inserted, is treated like any other point of `S₁`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedExchange_ne_one
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ c ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        Z.card * δ ≤ A + (B zero + ∑ q, B q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) w ≤ A') ∧
        ContinuousOn v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        ∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨hU, hD, hSS₁, hD₀, hD₀₁, hS₁le⟩ := thricePuncturedSphereReal_union_ball_and_ae_le
  -- The thresholds of the two windows: the pair of pants and the disc about the capped puncture.
  obtain ⟨δ₁, hδ₁, hS⟩ :=
    exists_pos_forall_subseq_off_finset_thricePuncturedSphereReal_cappedExchange hω hH hHs hL
      hW hC hC₀₁ ((prod_mono subset_rfl hSS₁).trans hCW) hJ (fun c hc z hz ↦ hJt c hc z (hSS₁ hz))
      (fun D hD hDS ↦ hJc D hD fun z hz ↦ hSS₁ (hDS hz)) hJe hJe' he he_inj
  obtain ⟨κ, hκ, hκD⟩ := hJc _ hD₀ hD₀₁
  obtain ⟨L', hL'⟩ := exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedExchange_le hω hH hHs
    hL (hC.prod hD₀) (fun _ hq ↦ hD₀₁ hq.2) he
  obtain ⟨δ₂, hδ₂, hdisc⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedExchange
      hH hHs hB hL hW hC hC₀₁ hD₀ hD₀₁ ((prod_mono subset_rfl hD₀₁).trans hCW)
      hJ hJt (fun x ↦ (he x).mdifferentiableAt one_ne_zero) he_inj hκ hκD
      (fun c hc z hz x ↦ (hL' (c, z) ⟨hc, hz⟩ x).1)
      fun c hc z hz x ↦ (hL' (c, z) ⟨hc, hz⟩ x).2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c u x₁ xinf A hcC hu hfl hx₁ hxinf harea htop ↦ ?_⟩
  -- The energy densities are integrable over `S`, since the end loops converge.
  have hint (k : ℕ) :=
    hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation_of_tendsto_endLoop hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB hL (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
      (((hu k).of_le (by norm_num)).mono hSS₁) (hx₁ k) (hxinf k) (harea k)
      (fun z hz ↦ hJt _ (hcC k) z (hSS₁ hz) _) (fun z hz ↦ hfl k z (hSS₁ hz))
  -- The Floer energy over every part of `S₁` is at most `A + (B_0 + (B_0 + B_1 + B_∞))`.
  have hE (k : ℕ) := hω.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB hL (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
    (((hu k).of_le (by norm_num)).mono hSS₁) (hx₁ k) (hxinf k) (hint k) (harea k)
    (fun z hz ↦ hJt _ (hcC k) z (hSS₁ hz) _) (fun z hz ↦ hfl k z (hSS₁ hz)) (htop k)
  -- First make the parameters converge, then run the diagonal argument over the two windows.
  obtain ⟨c₀, hc₀, ψ, hψ, hcψ⟩ := hC.tendsto_subseq hcC
  obtain ⟨φ, hφ, h⟩ :=
    exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le
      (Bool.forall_bool.2 ⟨hD, isOpen_thricePuncturedSphereReal⟩) (union_eq_iUnion ▸ hU)
      (u := fun k ↦ u (ψ k)) he.continuous he_inj (fun k ↦ (hu _).continuousOn)
      (g := fun k ↦ ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L (c (ψ k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L (c (ψ k)) (equivRealProdCLM.symm z) x
          Complex.I) (u (ψ k))) (lt_min hδ₁ hδ₂)
      (fun k z hz ↦ floerEnergyDensity_nonneg hω (hJt _ (hcC _) z hz _) (hfl _ z hz))
      (fun k ↦ (hint _).mono_set_ae hS₁le) (fun k ↦ hE _ _) fun b ψ' _ ↦ by
        cases b
        · -- On the disc about the capped puncture, bounds on compact sets are local bounds.
          obtain ⟨φ, hφ, -, -, -, Z, -, -, hconc, hbd, v, -, hconv, -⟩ :=
            hdisc hD (preimage_mono ball_subset_closedBall) (fun k ↦ hcC (ψ (ψ' k)))
              (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hx₁ _) (fun k ↦ hxinf _) (fun k ↦ harea _)
              fun k ↦ htop _
          exact ⟨φ, hφ, Z, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦
            (min_le_right _ _).trans hn, forall_exists_mem_nhds_eventually_forall_le_of_isCompact
              (hD.sdiff Z.finite_toSet.isClosed) fun K hK hKZ ↦
                (hbd K hK hKZ).imp fun _ hA ↦ .of_forall hA, _, hconv⟩
        · -- On the pair of pants.
          obtain ⟨φ, hφ, -, -, -, Z, v, -, -, hconc, hbd, -, hconv, -⟩ :=
            hS (c := fun k ↦ c (ψ (ψ' k))) (u := fun k ↦ u (ψ (ψ' k))) (fun k ↦ hcC _)
              (fun k ↦ (hu _).mono hSS₁) (fun k z hz ↦ hfl _ z (hSS₁ hz)) (fun k ↦ hint _)
              fun k ↦ hE _ _
          exact ⟨φ, hφ, Z, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦
            (min_le_left _ _).trans hn, hbd, _, hconv⟩
  exact ⟨ψ ∘ φ, hψ.comp hφ, c₀, hc₀, hcψ.comp hφ.tendsto_atTop, h⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
