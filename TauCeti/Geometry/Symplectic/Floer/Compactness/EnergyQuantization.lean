/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Hofer
import TauCeti.Data.Finset.Max
import TauCeti.Geometry.Manifold.ExtChartAt.CompactCover
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Geometry.Symplectic.Floer.Compactness.MeanValue
import TauCeti.Geometry.Symplectic.Floer.Manifold.Limit
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Family
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Energy quantization for Floer solutions on a manifold

Let `ω` be a nondegenerate two-form on a Hausdorff boundaryless manifold `M` modelled on a
finite-dimensional real normed space `E`, such as a closed symplectic manifold. Let `K_s, K_t` be
families of Hamiltonians and `J(p, z, x)` a family of `ω`-tame almost complex structures on the
tangent spaces of `M`, depending on a parameter `p` in a real inner product space `P`, a domain
point `z ∈ ℝ × ℝ` and a target point `x ∈ M`, with `(K_s, K_t)` jointly `C³` and `J` jointly `C²`
on an open neighbourhood `W` of a compact window `C × D × K`.

This file establishes uniform energy quantization at blow-up points on `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.`
`exists_pos_forall_eventually_le_setIntegral_ball_of_tendsto_floerEnergyDensity`): there is `δ > 0`
such that whenever `e(u_k)(z_k) → ∞` along `z_k → z₀ ∈ Ω`, every disc `ball z₀ ε ∩ Ω` eventually
carries Floer energy at least `δ`. The proof combines Hofer's lemma, the Euclidean embedding
derivative bound from `TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity`, and a
finite chart localization of the parametric mean-value inequality from
`TauCeti.Geometry.Symplectic.Floer.Compactness.MeanValue`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Section 4.6 (bubbling off finitely many points) and Section 8.1
  (inhomogeneous equations).
* H. Hofer and C. Viterbo, *The Weinstein conjecture in the presence of holomorphic spheres*,
  Comm. Pure Appl. Math. **45** (1992), 583–622 (Hofer's lemma).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Real Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- **Localized intrinsic mean-value inequality relative to an embedding.** Given a smooth embedding
`emb : W_emb → ℝ^N` covering `K` with total extension `eM`, produces a Lebesgue number `η > 0` and
uniform MVI constants `(δ_mvi, M₁, M₂, M₃)` on discs whose embedded image has diameter `< η`. -/
private theorem exists_localized_mvi [I.Boundaryless] [T2Space M]
    {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × ((ℝ × ℝ) × M))}
    {C : Set P} {D : Set (ℝ × ℝ)} {K : Set M} (hW : IsOpen W)
    (hKs : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ) 3
      (fun q : P × ((ℝ × ℝ) × M) ↦ Ks q.1 q.2.1 q.2.2) W)
    (hKt : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ) 3
      (fun q : P × ((ℝ × ℝ) × M) ↦ Kt q.1 q.2.1 q.2.2) W)
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (J q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W)
    (hC : IsCompact C) (hD : IsCompact D) (hK : IsCompact K) (hCDKW : C ×ˢ (D ×ˢ K) ⊆ W)
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ K, (hω.symplecticFormAt x).Tames (J p z x))
    {W_emb : TopologicalSpace.Opens M} {N : ℕ}
    (emb : SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : ℕ∞) W_emb
      (EuclideanSpace ℝ (Fin N)))
    {eM : M → EuclideanSpace ℝ (Fin N)} (hKW : K ⊆ (W_emb : Set M))
    (heM_eq : ∀ x (hx : x ∈ (W_emb : Set M)), eM x = emb ⟨x, hx⟩)
    (heM_cmd : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : ℕ∞) eM W_emb)
    {n : ℕ} {α : Fin n → M} {u_cov : Fin n → Set M} {b : Fin n → Set E}
    (hcov : ∀ i, IsOpen (u_cov i) ∧ u_cov i ⊆ (W_emb : Set M) ∧
      u_cov i ⊆ (extChartAt I (α i)).source ∧ IsCompact (b i) ∧
      b i ⊆ (extChartAt I (α i)).target ∧ (extChartAt I (α i)).symm '' b i ⊆ (W_emb : Set M) ∧
      C ×ˢ (D ×ˢ ((extChartAt I (α i)).symm '' b i)) ⊆ W ∧ extChartAt I (α i) '' u_cov i ⊆ b i)
    (hsK_cov : K ⊆ ⋃ i, u_cov i) :
    ∃ η > 0, ∃ δ_mvi > 0, ∃ M₁ > 0, ∃ M₂ > 0, ∃ M₃ ≥ 0,
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃c : ℝ × ℝ⦄ ⦃r : ℝ⦄,
        IsOpen Ω → Ω ⊆ D → p ∈ C → 0 ≤ r → closedBall c r ⊆ Ω →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω → MapsTo u Ω K →
        (∀ z ∈ closedBall c r, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
          (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap) →
        (∀ z ∈ closedBall c r, dist (eM (u z)) (eM (u c)) < η) →
        M₁ * (π * r ^ 2) + M₂ * ∫ z in ball c r, ω.floerEnergyDensity (Ks p) (Kt p) u z <
          δ_mvi →
        π * r ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u c ≤
          M₃ * (π * r ^ 2 + ∫ z in ball c r, ω.floerEnergyDensity (Ks p) (Kt p) u z) := by
  classical
  -- Step 1: Obtain uniform MVI constants on each cover chart `i : Fin n` and aggregate them.
  obtain ⟨A, hA, B, hB, hmvi⟩ := Finset.exists_pos_nonneg_forall_of_fin_mono (R := ℝ) (n := n)
    (P := fun i (q : Set (ℝ × ℝ) × P × (ℝ × ℝ → M) × (ℝ × ℝ) × ℝ) ↦
      MapsTo q.2.2.1 (closedBall q.2.2.2.1 q.2.2.2.2) (u_cov i))
    (Q := fun A B (q : Set (ℝ × ℝ) × P × (ℝ × ℝ → M) × (ℝ × ℝ) × ℝ) ↦
      IsOpen q.1 → q.1 ⊆ D → q.2.1 ∈ C → 0 ≤ q.2.2.2.2 → closedBall q.2.2.2.1 q.2.2.2.2 ⊆ q.1 →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 q.2.2.1 q.1 → MapsTo q.2.2.1 q.1 K →
      (∀ z ∈ closedBall q.2.2.2.1 q.2.2.2.2,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J q.2.1 z (q.2.2.1 z))
          (ω.perturbedMFDeriv (Ks q.2.1) (Kt q.2.1) q.2.2.1 z).toLinearMap) →
      A * (π * q.2.2.2.2 ^ 2 +
        ∫ z in ball q.2.2.2.1 q.2.2.2.2, ω.floerEnergyDensity (Ks q.2.1) (Kt q.2.1) q.2.2.1 z) < 1 →
      π * q.2.2.2.2 ^ 2 * ω.floerEnergyDensity (Ks q.2.1) (Kt q.2.1) q.2.2.1 q.2.2.2.1 ≤
        B * (π * q.2.2.2.2 ^ 2 +
          ∫ z in ball q.2.2.2.1 q.2.2.2.2, ω.floerEnergyDensity (Ks q.2.1) (Kt q.2.1) q.2.2.1 z))
    (fun A A' B B' ⟨Ω, p, u, c, r'⟩ hA hB hQ hΩ hΩD hp hr' hcr hu huK hfl hsmall ↦ by
      have hint_nn : 0 ≤ ∫ z in ball c r', ω.floerEnergyDensity (Ks p) (Kt p) u z :=
        setIntegral_nonneg measurableSet_ball fun z hz ↦
          floerEnergyDensity_nonneg hω
            (hJt p hp z (hΩD (hcr (ball_subset_closedBall hz))) (u z)
              (huK (hcr (ball_subset_closedBall hz))))
            (hfl z (ball_subset_closedBall hz))
      have hsum_nn : 0 ≤ π * r' ^ 2 +
          ∫ z in ball c r', ω.floerEnergyDensity (Ks p) (Kt p) u z := by positivity
      exact (hQ hΩ hΩD hp hr' hcr hu huK hfl
        ((mul_le_mul_of_nonneg_right hA hsum_nn).trans_lt hsmall)).trans
        (mul_le_mul_of_nonneg_right hB hsum_nn))
    (fun i ↦ by
      obtain ⟨_, _, hu_src, hb_comp, hb_tgt, _, _, hu_im⟩ := hcov i
      let Kα : Set E := b i ∩ (extChartAt I (α i)).symm ⁻¹' K
      obtain ⟨hKα_comp, hKα_tgt, -, hKα_tame⟩ :=
        hω.isCompact_inter_preimage_extChartAt_symm_tames (α i) hb_comp hb_tgt hK.isClosed hCDKW
          hJt
      have hKα_W : C ×ˢ (D ×ˢ ((extChartAt I (α i)).symm '' Kα)) ⊆ W := by
        rintro ⟨p, z, _⟩ ⟨hp, hz, y, hy, rfl⟩
        exact hCDKW ⟨hp, hz, hy.2⟩
      obtain ⟨δ_i, hδi, M₁_i, hM₁i, M₂_i, -, M₃_i, hM₃i, hmvi_i⟩ :=
        hω.exists_pos_forall_pi_mul_sq_mul_floerEnergyDensity_le_inChart (α i) hW hKs hKt hJ hC hD
          hKα_comp hKα_tgt hKα_W hKα_tame
      refine ⟨max M₁_i M₂_i / δ_i, by positivity, M₃_i, hM₃i,
        fun ⟨Ω, p, u, c, r'⟩ huV hΩ hΩD hp hr' hcr hu huK hfl hsmall ↦ ?_⟩
      have hπr_nn : 0 ≤ π * r' ^ 2 := by positivity
      have hint_nn : 0 ≤ ∫ z in ball c r', ω.floerEnergyDensity (Ks p) (Kt p) u z :=
        setIntegral_nonneg measurableSet_ball fun z hz ↦
          floerEnergyDensity_nonneg hω
            (hJt p hp z (hΩD (hcr (ball_subset_closedBall hz))) (u z)
              (huK (hcr (ball_subset_closedBall hz))))
            (hfl z (ball_subset_closedBall hz))
      have hsmall_i : M₁_i * (π * r' ^ 2) +
          M₂_i * ∫ z in ball c r', ω.floerEnergyDensity (Ks p) (Kt p) u z < δ_i := by
        have h1 : M₁_i * (π * r' ^ 2) +
            M₂_i * ∫ z in ball c r', ω.floerEnergyDensity (Ks p) (Kt p) u z ≤
            max M₁_i M₂_i * (π * r' ^ 2 +
              ∫ z in ball c r', ω.floerEnergyDensity (Ks p) (Kt p) u z) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hπr_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hint_nn)
        have h2 : max M₁_i M₂_i * (π * r' ^ 2 +
            ∫ z in ball c r', ω.floerEnergyDensity (Ks p) (Kt p) u z) < δ_i := by
          have hmul := mul_lt_mul_of_pos_right hsmall hδi
          rwa [one_mul, mul_assoc, mul_comm _ δ_i, ← mul_assoc,
            div_mul_cancel₀ _ hδi.ne'] at hmul
        exact h1.trans_lt h2
      refine hmvi_i hΩ hΩD hp hr' hcr hu hfl (fun z hz ↦ ?_) hsmall_i
      have hzi := huV hz
      exact ⟨hu_src hzi, mem_inter_preimage_extChartAt_symm (hu_src hzi)
        (hu_im (mem_image_of_mem _ hzi)) (huK (hcr hz))⟩)
  -- Step 2: Apply the Lebesgue number lemma on the compact subtype `K` via the embedding `eM`.
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have heM_cont : Continuous fun x : K ↦ eM x.val :=
    (heM_cmd.continuousOn.mono hKW).comp_continuous continuous_subtypeVal fun x ↦ x.property
  have heM_inj : Injective fun x : K ↦ eM x.val := fun x y hxy ↦ Subtype.ext <| by
    have h1 : emb ⟨x.val, hKW x.property⟩ = emb ⟨y.val, hKW y.property⟩ := by
      simpa only [heM_eq x.val (hKW x.property), heM_eq y.val (hKW y.property)] using hxy
    exact congrArg (Subtype.val : W_emb → M) (emb.isEmbedding.injective h1)
  obtain ⟨η, hη, hLeb⟩ := exists_pos_forall_exists_forall_dist_lt_mem heM_cont heM_inj
    (fun i ↦ (hcov i).1.preimage continuous_subtypeVal)
    (fun x _ ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.1 (hsK_cov x.property)
      exact mem_iUnion.2 ⟨i, hxi⟩)
  refine ⟨η, hη, 1, one_pos, A, hA, A, hA, B, hB,
    fun Ω p u c r' hΩ hΩD hp hr' hcr hu huK hfl hdist hsmall ↦ ?_⟩
  obtain ⟨i, hballu⟩ := hLeb ⟨u c, huK (hcr (mem_closedBall_self hr'))⟩
  have huV : MapsTo u (closedBall c r') (u_cov i) :=
    fun z hz ↦ hballu ⟨u z, huK (hcr hz)⟩ (hdist z hz)
  exact hmvi ⟨Ω, p, u, c, r'⟩ ⟨i, huV⟩ hΩ hΩD hp hr' hcr hu huK hfl (by rw [mul_add]; exact hsmall)

/-- **Energy quantization at blow-up points on a manifold.** Let `ω` be a nondegenerate two-form
on a Hausdorff boundaryless manifold `M` modelled on a finite-dimensional space `E`. Let `K_s, K_t`
be jointly `C³` and `J` jointly `C²` on an open set `W ⊆ P × ((ℝ × ℝ) × M)` containing `C × D × K`
for compact `C ⊆ P`, `D ⊆ ℝ × ℝ` and `K ⊆ M`, with `J(p, z, x)` tamed by `ω` on `C × D × K`.
There is a quantum `δ > 0` such that whenever `C³` Floer solutions `u_k` on an open `Ω ⊆ D` for
parameters `p_k ∈ C`, with values in `K`, have energy densities `e(u_k)(z_k) → ∞` along points
`z_k → z₀ ∈ Ω`, every disc `ball z₀ ε ∩ Ω` eventually carries Floer energy at least `δ`. -/
theorem exists_pos_forall_eventually_le_setIntegral_ball_of_tendsto_floerEnergyDensity
    [I.Boundaryless] [T2Space M] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × ((ℝ × ℝ) × M))}
    {C : Set P} {D : Set (ℝ × ℝ)} {K : Set M} (hW : IsOpen W)
    (hKs : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ) 3
      (fun q : P × ((ℝ × ℝ) × M) ↦ Ks q.1 q.2.1 q.2.2) W)
    (hKt : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ) 3
      (fun q : P × ((ℝ × ℝ) × M) ↦ Kt q.1 q.2.1 q.2.2) W)
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (J q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W)
    (hC : IsCompact C) (hD : IsCompact D) (hK : IsCompact K) (hCDKW : C ×ˢ (D ×ˢ K) ⊆ W)
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ K, (hω.symplecticFormAt x).Tames (J p z x)) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃z : ℕ → ℝ × ℝ⦄ ⦃z₀ : ℝ × ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) Ω) →
      (∀ k, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) y (u k y))
        (ω.perturbedMFDeriv (Ks (p k)) (Kt (p k)) (u k) y).toLinearMap) →
      (∀ k, MapsTo (u k) Ω K) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k)) Ω) →
      z₀ ∈ Ω → Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun k ↦ ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k) (z k)) atTop atTop →
      ∀ ε > 0, ∀ᶠ k in atTop,
        δ ≤ ∫ y in ball z₀ ε ∩ Ω, ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k) y := by
  have hXsM := hω.contMDiffOn_hamiltonianVectorField_prod (n := 2) (by simp) hW hKs
  have hXtM := hω.contMDiffOn_hamiltonianVectorField_prod (n := 2) (by simp) hW hKt
  obtain ⟨W_emb, N, emb, eM, n, α, u_cov, b, hKW, heM_eq, heM_cmd, hcov, hsK_cov,
      A_e, hAe, B_e, hBe, hbd_e⟩ :=
    hω.exists_opens_smoothEmbedding_chart_cover_norm_fderiv_sq_le hW hJ.continuousOn
      hXsM.continuousOn hXtM.continuousOn hC hD hK hCDKW hJt
  obtain ⟨η, hη, δ_mvi, hδmvi, M₁, -, M₂, hM₂, M₃, hM₃, hmvi⟩ :=
    hω.exists_localized_mvi hW hKs hKt hJ hC hD hK hCDKW hJt emb hKW heM_eq heM_cmd hcov hsK_cov
  set c₀ := η / (4 * √A_e)
  have hc₀ : 0 < c₀ := by positivity
  set δ := min (δ_mvi / (2 * M₂)) ((π * c₀ ^ 2) / (2 * (M₃ + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun Ω p u z z₀ hΩ hΩD hpC hu hfl huK hint hz₀ hz hblow ε hε ↦ ?_⟩
  -- Step 1: Continuity and nonnegativity of `e_k`, then apply Hofer's lemma to `√(e_k)`.
  set e : ℕ → ℝ × ℝ → ℝ := fun k ↦ ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k)
  have he_nn (k : ℕ) {y : ℝ × ℝ} (hy : y ∈ Ω) : 0 ≤ e k y :=
    floerEnergyDensity_nonneg hω (hJt (p k) (hpC k) y (hΩD hy) (u k y) (huK k hy)) (hfl k y hy)
  have he_cont (k : ℕ) : ContinuousOn (e k) Ω :=
    ω.continuousOn_floerEnergyDensity_of_isOpen_prod hW hXsM.continuousOn hXtM.continuousOn hΩ
      Subset.rfl ((hu k).of_le (by norm_num)) fun y hy ↦ hCDKW ⟨hpC k, hΩD hy, huK k hy⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_ball.inter hΩ).mem_nhds ⟨mem_ball_self hε, hz₀⟩)
  obtain ⟨c, ρ, -, hc, -, hρl, hhof⟩ := exists_tendsto_hofer hr
    (fun k ↦ (he_cont k).mono (hrsub.trans inter_subset_right) |>.sqrt)
    (fun _ _ _ ↦ Real.sqrt_nonneg _) hz (Real.tendsto_sqrt_atTop.comp hblow)
  -- Step 2: Choose scales `s_k = c₀ / √(e_k(c_k)) → 0` so `eM ∘ u_k` stays within `< η` on
  -- `closedBall (c k) (s k)` and area terms become negligible.
  set lam : ℕ → ℝ := fun k ↦ √(e k (c k))
  have hlam : Tendsto lam atTop atTop :=
    tendsto_atTop_mono' atTop (hhof.mono fun k hk ↦ hk.1) (Real.tendsto_sqrt_atTop.comp hblow)
  set s : ℕ → ℝ := fun k ↦ c₀ / lam k
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlam
  have hsc_in : ∀ᶠ k in atTop, closedBall (c k) (s k) ⊆ ball z₀ ε ∩ Ω := by
    have hsum : Tendsto (fun k ↦ s k + dist (c k) z₀) atTop (𝓝 0) := by
      simpa using hs0.add (tendsto_iff_dist_tendsto_zero.1 hc)
    filter_upwards [hsum.eventually (gt_mem_nhds hr)] with k hk
    exact (closedBall_subset_closedBall' hk.le).trans hrsub
  have hs_le_ρ : ∀ᶠ k in atTop, s k ≤ ρ k := by
    filter_upwards [hlam.eventually_gt_atTop 0, hρl.eventually_ge_atTop c₀] with k hlk hrl
    exact (div_le_iff₀ hlk).2 (by linarith)
  have hB_small : ∀ᶠ k in atTop, √B_e * c₀ / lam k < η / 2 :=
    (tendsto_const_nhds.div_atTop hlam).eventually (gt_mem_nhds (half_pos hη))
  have hM₁_small : ∀ᶠ k in atTop, M₁ * (π * s k ^ 2) < δ_mvi / 2 := by
    have hlim : Tendsto (fun k ↦ M₁ * (π * s k ^ 2)) atTop (𝓝 0) := by
      simpa using (hs0.pow 2).const_mul π |>.const_mul M₁
    exact hlim.eventually (gt_mem_nhds (half_pos hδmvi))
  have hM₃_small : ∀ᶠ k in atTop, M₃ * (π * s k ^ 2) < (π * c₀ ^ 2) / 2 := by
    have hlim : Tendsto (fun k ↦ M₃ * (π * s k ^ 2)) atTop (𝓝 0) := by
      simpa using (hs0.pow 2).const_mul π |>.const_mul M₃
    exact hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hhof, hlam.eventually_gt_atTop 0, hsc_in, hs_le_ρ, hB_small, hM₁_small,
    hM₃_small] with k hk hlk hsc hsr hBs hM₁s hM₃s
  have hsk_nn : 0 ≤ s k := by positivity
  -- Step 3: Use the mean-value theorem on `eM ∘ u_k` to keep `closedBall (c k) (s k)` within `< η`.
  have hdist : ∀ y ∈ closedBall (c k) (s k), dist (eM (u k y)) (eM (u k (c k))) < η := by
    intro y hy
    have heM_diff : ∀ w ∈ closedBall (c k) (s k), DifferentiableAt ℝ (eM ∘ u k) w := fun w hw ↦ by
      have hwΩ : w ∈ Ω := (hsc hw).2
      have hcd : ContDiffOn ℝ 3 (eM ∘ u k) Ω := contMDiffOn_iff_contDiffOn.1 <|
        (heM_cmd.of_le (by simp)).comp (hu k) ((huK k).mono_right hKW)
      exact (hcd.differentiableOn (by norm_num) w hwΩ).differentiableAt (hΩ.mem_nhds hwΩ)
    have hfd_le : ∀ w ∈ closedBall (c k) (s k),
        ‖fderiv ℝ (eM ∘ u k) w‖ ≤ 2 * √A_e * lam k + √B_e := by
      intro w hw
      have hwΩ : w ∈ Ω := (hsc hw).2
      have h1 : ‖fderiv ℝ (eM ∘ u k) w‖ ^ 2 ≤ A_e * e k w + B_e :=
        hbd_e (hpC k) (hΩD hwΩ) (huK k hwΩ)
          (((hu k).mdifferentiableOn (by norm_num)).mdifferentiableAt (hΩ.mem_nhds hwΩ))
          (hfl k w hwΩ)
      have h2 : √(e k w) ≤ 2 * lam k := hk.2 w ((mem_closedBall'.1 hw).trans hsr)
      have h3 : e k w ≤ 4 * lam k ^ 2 := by
        have := Real.sq_sqrt (he_nn k hwΩ)
        nlinarith [Real.sqrt_nonneg (e k w)]
      have h4 : ‖fderiv ℝ (eM ∘ u k) w‖ ^ 2 ≤ (2 * √A_e * lam k + √B_e) ^ 2 := by
        have hAeq : (√A_e) ^ 2 = A_e := Real.sq_sqrt hAe.le
        have hBeq : (√B_e) ^ 2 = B_e := Real.sq_sqrt hBe
        have hcross : 0 ≤ √A_e * lam k * √B_e := by positivity
        nlinarith
      have hrhs_nn : 0 ≤ 2 * √A_e * lam k + √B_e := by positivity
      nlinarith [norm_nonneg (fderiv ℝ (eM ∘ u k) w)]
    have hmv := (convex_closedBall (c k) (s k)).norm_image_sub_le_of_norm_fderiv_le heM_diff hfd_le
      (mem_closedBall_self hsk_nn) hy
    rw [← dist_eq_norm] at hmv
    have hdy : ‖y - c k‖ ≤ s k := by simpa [dist_eq_norm] using mem_closedBall.1 hy
    have hprod : (2 * √A_e * lam k + √B_e) * s k = η / 2 + √B_e * c₀ / lam k := by
      have hsq : √A_e ≠ 0 := (Real.sqrt_pos.2 hAe).ne'
      simp only [s, c₀]
      field_simp [hlk.ne', hsq]
      ring
    have hle : dist (eM (u k y)) (eM (u k (c k))) ≤ (2 * √A_e * lam k + √B_e) * s k :=
      hmv.trans (mul_le_mul_of_nonneg_left hdy (by positivity))
    linarith
  -- Step 4: Contradict energy `< δ` via the localized mean-value inequality.
  by_contra hlt
  push Not at hlt
  have hint_ball : ∫ y in ball (c k) (s k), e k y ≤ ∫ y in ball z₀ ε ∩ Ω, e k y :=
    setIntegral_mono_set ((hint k).mono_set inter_subset_right)
      (ae_restrict_of_forall_mem (measurableSet_ball.inter hΩ.measurableSet)
        fun y hy ↦ he_nn k hy.2)
      (ball_subset_closedBall.trans hsc).eventuallySubset
  have hsmall : M₁ * (π * s k ^ 2) + M₂ * ∫ y in ball (c k) (s k), e k y < δ_mvi := by
    have hδ1 : δ ≤ δ_mvi / (2 * M₂) := min_le_left _ _
    have hM₂δ : M₂ * δ ≤ δ_mvi / 2 := by rw [le_div_iff₀ (by positivity)] at hδ1; linarith
    nlinarith
  have hmvi_k := hmvi hΩ hΩD (hpC k) hsk_nn (hsc.trans inter_subset_right) (hu k) (huK k)
    (fun y hy ↦ hfl k y (hsc hy).2) hdist hsmall
  have hlhs : π * s k ^ 2 * e k (c k) = π * c₀ ^ 2 := by
    have hsq : lam k ^ 2 = e k (c k) := Real.sq_sqrt (he_nn k (hsc (mem_closedBall_self hsk_nn)).2)
    rw [← hsq]; simp only [s]; field_simp [hlk.ne']
  have hδ2 : δ ≤ (π * c₀ ^ 2) / (2 * (M₃ + 1)) := min_le_right _ _
  have hM₃δ : M₃ * δ ≤ (π * c₀ ^ 2) / 2 := by rw [le_div_iff₀ (by positivity)] at hδ2; nlinarith
  nlinarith

end TauCeti.SmoothTwoForm.IsNondegenerate
