/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Attachment
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree

/-!
# A level of a bubble tree is attached to its parent at its bubbling point, under small neck energy

Let `uₙ` be Floer solutions in a closed manifold `M`, for fixed data `K = K_s ds + K_t dt` and
`J(z, x)`, and let `w ↦ uₙ(sₙ + εₙ w)` be rescalings of them. A level of a bubble tree at a point
`w₀` of the rescaled plane (`TauCeti.SmoothTwoForm.IsBubbleLevel`) has composed centres
`cₙ = sₙ + εₙ s'ₙ`, composed scales `κₙ = εₙ ε'ₙ`, bubbling points `Z` and a sphere `v`, to which
the maps `z ↦ uₙ(cₙ + κₙ z)` converge off `Z`. Take a second level, of the rescalings at these
composed centres and scales, at any point `z`, with sphere `v''` and limit `q''` at infinity. When
`z ∈ Z` is a bubbling point of the parent, this is the configuration of a child level of the bubble
tree (`TauCeti.SmoothTwoForm.IsBubbleTree`), though the theorem asks for neither the tree nor
`z ∈ Z`. The bubble tree records the spheres and the masses of the levels, but not how they fit
together. This file proves that they do: under the soft rescaling hypotheses on the neck between
the two levels, the child is attached to its parent at the bubbling point, `v z = q''`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel`).

The neck between the two levels is the annulus `R κₙ ε''ₙ ≤ |w - σₙ| ≤ r κₙ` of the domain of the
solutions, about the composed centres `σₙ = cₙ + κₙ s''ₙ` of the child, which the parent reads as
`R ε''ₙ ≤ |z - s''ₙ| ≤ r`. The hypotheses are those of
`IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested`, in the namespace
`TauCeti.SmoothTwoForm`, for these centres and scales: the annulus
`κₙ ε''ₙ / 4 ≤ |w - σₙ| ≤ 2 ρ κₙ` carries energy less than a threshold `δ` depending only on the
data, and the collars at its two ends carry little energy, the inner collars for large `R` and the
outer ones for small `r`. The rest is read off the two levels: the parent converges to `v` off
`Z`, the child converges to `v''` near infinity, `v''` tends to `q''` there, the centres `s''ₙ` of
the child tend to `z`, and the ratio `ε''ₙ` of the two scales tends to `0⁺`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel`: a child level of
  a bubble tree is attached to its parent at its bubbling point, under the soft-rescaling
  hypotheses of small energy on the neck between them.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (bubbles connect) and the proof of
  Theorem 5.3.1 (the bubble tree of a sequence of pseudoholomorphic spheres).
* T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*, J. Geom. Anal. **3**
  (1993), 63–98.
-/

public section

noncomputable section

open Complex Filter Function Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- **A child level of a bubble tree is attached to its parent at its bubbling point, under small
neck energy.** Under the
hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer`, there is `δ > 0`
with the following property. Let `uₙ` be eventually `C³` solutions of the Floer equation on open
sets `Ωₙ ⊆ D`, let `w ↦ uₙ(sₙ + εₙ w)` be rescalings with `εₙ > 0` converging, let a level at `w₀`
of these rescalings have composed centres `cₙ = sₙ + εₙ s'ₙ`, composed scales `κₙ = εₙ ε'ₙ`,
bubbling points `Z` and sphere `v`, and let a level at a point `z` of the rescalings at `cₙ` by
`κₙ`, such as a bubbling point `z ∈ Z` of a bubble tree, have centres `s''ₙ`, scales `ε''ₙ` and
sphere `v''` with limit `q''` at infinity, so that its composed centres are `σₙ = cₙ + κₙ s''ₙ` and
its composed scales `κₙ ε''ₙ`. Suppose
that, read in the complex coordinate `w`, the annulus `κₙ ε''ₙ / 4 ≤ |w - σₙ| ≤ 2 ρ κₙ`, `ρ > 0`,
eventually lies in `Ωₙ` and carries energy less than `δ`, that for every `η > 0` and all large `R`
the inner collars `R κₙ ε''ₙ / 2 ≤ |w - σₙ| ≤ 3 R κₙ ε''ₙ / 2` eventually carry energy less than
`η`, and that for every `η > 0` and all small `r > 0` the outer collars
`r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2` eventually carry energy less than `η`. Then `v z = q''`. -/
theorem IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃ε₀ : ℝ⦄
      ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄
      ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄ ⦃z : ℝ × ℝ⦄ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄
      ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' ρ : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
        Z'' v'' q'' m'' a'' →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) → 0 < ρ →
      (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | ε n * ε' n * ε'' n / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | ε n * ε' n * ε'' n / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∫ w in {w : ℂ | R * (ε n * ε' n * ε'' n) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (R * (ε n * ε' n * ε'' n)) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop, ∫ w in {w : ℂ | r * (ε n * ε' n) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (r * (ε n * ε' n)) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      v z = q'' := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested he he_inj hV hD hDV hJ hXs hXt hJt
      hc hJc hBs hBt
  refine ⟨δ, hδ, fun u Ω s ε ε₀ w₀ ε' s' Z v q m' a z ε'' s'' Z'' v'' q'' m'' a'' ρ hpar hch hε hε₀
    hρ hΩ hΩD hu hfl hAΩ hE hin hout ↦ ?_⟩
  -- The composed scales `κₙ = εₙ ε'ₙ` of the parent tend to `0⁺`.
  have hκ := hpar.tendsto_mul_scale hε hε₀
  have hκ0 : ∀ᶠ n in atTop, 0 < ε n * ε' n := hκ self_mem_nhdsWithin
  -- Near `z`, the points of the plane other than `z` are not bubbling points of the parent.
  have hZ : ∀ᶠ y in 𝓝[≠] z, y ∉ (Z : Set (ℝ × ℝ)) := by
    have h₁ : ∀ᶠ y in 𝓝 z, y ∉ ((Z.erase z : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
      (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with y hy (hyz : y ≠ z) hyZ
    exact hy (by simp [hyZ, hyz])
  have hequiv : Tendsto equivRealProdCLM (𝓝[≠] (equivRealProdCLM.symm z)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (equivRealProdCLM.continuous.tendsto (equivRealProdCLM.symm z)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ equivRealProdCLM.symm z)
      rw [mem_compl_iff, mem_singleton_iff]
      exact fun hyz ↦ hy (by rw [← hyz, ContinuousLinearEquiv.symm_apply_apply])
  -- Near infinity, the points of the plane are not bubbling points of the child.
  have hZ'' : ∀ᶠ w in cocompact ℂ, equivRealProdCLM w ∉ (Z'' : Set (ℝ × ℝ)) :=
    equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact
      Z''.finite_toSet.isCompact.compl_mem_cocompact
  refine h (s := fun n ↦ equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n))
    (c' := fun n ↦ equivRealProdCLM.symm (s n + ε n • s' n))
    (ε := fun n ↦ ε n * ε' n * ε'' n) (κ := fun n ↦ ε n * ε' n)
    (z₀ := equivRealProdCLM.symm z) (f := fun w ↦ v (equivRealProdCLM w))
    (g := fun w ↦ v'' (equivRealProdCLM w)) ?_ hκ0 hρ hΩ hΩD hu hfl hAΩ hE hin hout ?_ ?_ ?_ ?_
    ?_
  · -- The ratio of the two composed scales is the scale `ε''ₙ` of the child.
    refine hch.tendsto_scale.congr' (hκ0.mono fun n hn ↦ ?_)
    exact (mul_div_cancel_left₀ _ hn.ne').symm
  · -- Read in the parent, the centres of the child are its centres `s''ₙ`, which tend to `z`.
    refine ((equivRealProdCLM.symm.continuous.tendsto z).comp hch.tendsto_center).congr'
      (hκ0.mono fun n hn ↦ ?_)
    beta_reduce
    rw [comp_apply, ← map_sub, add_sub_cancel_left, map_smul, inv_smul_smul₀ hn.ne']
  · -- Off `Z`, the parent converges to `v`.
    filter_upwards [hequiv.eventually hZ] with y hy
    refine (hpar.tendstoLocallyUniformlyOn.tendsto_at hy).congr fun n ↦ ?_
    simp only [comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  · simpa [Function.comp_def] using ((hpar.contMDiff.continuous.comp
      equivRealProdCLM.continuous).tendsto
      (equivRealProdCLM.symm z)).mono_left nhdsWithin_le_nhds
  · -- Near infinity, the child converges to `v''`.
    filter_upwards [hZ''] with w hw
    refine (hch.tendstoLocallyUniformlyOn.tendsto_at hw).congr fun n ↦ ?_
    simp only [comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  · exact hch.tendsto_cocompact.comp
      equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact

end TauCeti.SmoothTwoForm
