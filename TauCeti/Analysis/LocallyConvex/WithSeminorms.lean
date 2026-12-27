/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Composition of seminorm-bounded maps, seminorm continuity, and absolutely summable series

Semilinear maps bounded with respect to families of seminorms are closed under composition.
This supplies composite bounds without requiring topologies on the modules or directedness of
the seminorm families. On a compact set, finitely many continuous seminorms weighted by
continuous functions are dominated by one continuous seminorm
(`Seminorm.exists_continuous_sum_mul_le`).

If every `𝕜`-seminorm on a topological additive group whose composites with a family of maps are
continuous is itself continuous, then the same holds for every `σ`-semilinear map into a
polynormable `𝕜₂`-space, for a seminormed ring `𝕜` and an isometric `σ : 𝕜 →+* 𝕜₂`
(`TauCeti.continuous_of_continuous_comp_seminorm`).

In a complete space whose topology is given by a family of seminorms, a series converges as soon
as it is absolutely summable for every seminorm of the family
(`WithSeminorms.summable_of_summable_seminorm`). This is the locally convex analogue of
`Summable.of_norm`; the bound on a seminorm of the sum is `TauCeti.map_tsum_le`, in
`TauCeti.Analysis.Normed.Group.Seminorm`.

For an arbitrary family of seminorms, a sequence is Cauchy if and only if it is Cauchy for every
seminorm of the family (`WithSeminorms.cauchySeq_iff`). For a countable family the uniformity is
countably generated, so the space is complete if and only if every sequence that is Cauchy for
each seminorm converges (`WithSeminorms.completeSpace_iff`). Likewise, convergence is convergence
to `0` of every seminorm of the difference (`WithSeminorms.tendsto_nhds_iff_tendsto_zero`), so a
family of points is continuous as soon as its seminorm differences are dominated by those of a
continuous family (`WithSeminorms.continuous_of_seminorm_sub_le`). Similarly, a family in a
seminormed group is continuous as soon as the norms of its differences are dominated by a
continuous seminorm of the differences of a continuous family
(`TauCeti.continuous_of_norm_sub_le_seminorm`).

For finite covers of seminorm balls, componentwise `ε`-nets yield a joint `2 * ε`-net for a
finite supremum (`Seminorm.exists_finite_cover_finset_sup_ball`), and relative precompactness of
one seminorm ball with respect to another yields finite `ε`-nets on balls of arbitrary radius
(`Seminorm.exists_finite_cover_ball_of_precompact`).
-/

public section

open Filter Topology Uniformity

namespace Seminorm

variable {𝕜 𝕜₂ 𝕜₃ E F G ι ι' ι'' : Type*}
variable [SeminormedRing 𝕜] [SeminormedRing 𝕜₂] [SeminormedRing 𝕜₃]
variable [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜₂ F]
  [AddCommGroup G] [Module 𝕜₃ G]
variable {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜 →+* 𝕜₃}
  [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₃] [RingHomIsometric σ₁₃]
  [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]

/-- The composite of seminorm-bounded semilinear maps is seminorm-bounded. -/
theorem IsBounded.comp {p : ι → Seminorm 𝕜 E} {q : ι' → Seminorm 𝕜₂ F}
    {r : ι'' → Seminorm 𝕜₃ G} {f : E →ₛₗ[σ₁₂] F} {g : F →ₛₗ[σ₂₃] G}
    (hg : IsBounded q r g) (hf : IsBounded p q f) : IsBounded p r (g.comp f) := by
  intro i
  obtain ⟨s, C, hs⟩ := hg i
  obtain ⟨D, t, ht⟩ := isBounded_sup hf s
  refine ⟨t, C * D, ?_⟩
  rw [comp_comp]
  calc
    _ ≤ (C • s.sup q).comp f := comp_mono f hs
    _ = C • (s.sup q).comp f := smul_comp _ _ _
    _ ≤ C • (D • t.sup p) := IsOrderedSMul.smul_le_smul_left _ _ ht C
    _ = _ := (mul_smul C D (t.sup p)).symm

/-- On a compact set `K`, finitely many continuous seminorms `p i`, weighted by functions `w i`
continuous on `K`, are dominated by a single continuous seminorm `q`:
`∑ i, p i a * w i x ≤ q a` for every vector `a` and every `x ∈ K`. -/
theorem exists_continuous_sum_mul_le {𝕜 E X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [TopologicalSpace X] [Fintype ι] {p : ι → Seminorm 𝕜 E}
    (hp : ∀ i, Continuous (p i)) {w : ι → X → ℝ} {K : Set X} (hK : IsCompact K)
    (hw : ∀ i, ContinuousOn (w i) K) :
    ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ a, ∀ x ∈ K, ∑ i, p i a * w i x ≤ q a := by
  choose B hB using fun i ↦ hK.exists_bound_of_continuousOn (hw i)
  refine ⟨∑ i, (B i).toNNReal • p i,
    continuous_finsetSum fun i _ ↦ (hp i).const_smul (B i).toNNReal, fun a x hx ↦ ?_⟩
  rw [sum_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [smul_apply, NNReal.smul_def, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ((hB i x hx).trans (Real.le_coe_toNNReal _))) (apply_nonneg (p i) a)

/-- If a set `A` admits a finite `ε`-net for each seminorm `p i` with `i ∈ s`, then `A` admits
a finite `2 * ε`-net for the finite supremum `s.sup p`. -/
theorem exists_finite_cover_finset_sup_ball {𝕜 E ι : Type*} [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {p : ι → Seminorm 𝕜 E} {s : Finset ι} {A : Set E} {ε : ℝ}
    (hε : 0 < ε)
    (hnet : ∀ i ∈ s, ∃ F : Set E, F.Finite ∧ A ⊆ ⋃ y ∈ F, (p i).ball y ε) :
    ∃ F : Set E, F.Finite ∧ A ⊆ ⋃ y ∈ F, (s.sup p).ball y (2 * ε) := by
  classical
  choose Fᵢ hFᵢ hcovᵢ using fun i : s ↦ hnet i.val i.property
  have hxi (x : E) (hx : x ∈ A) (i : s) : ∃ y ∈ Fᵢ i, p i.val (x - y) < ε := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcovᵢ i hx)
    exact ⟨y, hy, (mem_ball _).1 hxy⟩
  choose! g hg hgx using hxi
  have himg : g '' A ⊆ Set.univ.pi Fᵢ := by
    rintro _ ⟨x, hx, rfl⟩ i _
    exact hg x hx i
  obtain ⟨F, hFA, hF, hFimg⟩ :=
    ((Set.Finite.pi hFᵢ).subset himg).exists_subset_finite_image_eq Set.Subset.rfl
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  have hmem : g x ∈ g '' F := hFimg.symm ▸ Set.mem_image_of_mem g hx
  obtain ⟨z, hzF, hgz⟩ := hmem
  refine Set.mem_iUnion₂.2 ⟨z, hzF, (mem_ball _).2 ?_⟩
  refine finset_sup_apply_lt (by positivity) fun i hi ↦ ?_
  have hz := hgx z (hFA hzF) ⟨i, hi⟩
  rw [congr_fun hgz ⟨i, hi⟩] at hz
  calc p i (x - z)
      = p i ((x - g x ⟨i, hi⟩) + (g x ⟨i, hi⟩ - z)) := by congr 1; abel
    _ ≤ p i (x - g x ⟨i, hi⟩) + p i (g x ⟨i, hi⟩ - z) := map_add_le_add _ _ _
    _ = p i (x - g x ⟨i, hi⟩) + p i (z - g x ⟨i, hi⟩) := by
        rw [map_sub_rev (p i) (g x ⟨i, hi⟩) z]
    _ < ε + ε := add_lt_add (hgx x hx ⟨i, hi⟩) hz
    _ = 2 * ε := by ring

open scoped Pointwise in
/-- If a ball `q.ball 0 r` (`r > 0`) is covered by finitely many translates of `c • p.ball 0 s`
for every nonzero scalar `c`, then every ball `q.ball 0 R` admits a finite `ε`-net for `p`
for every `ε > 0`. -/
theorem exists_finite_cover_ball_of_precompact {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {p q : Seminorm 𝕜 E} {r s R : ℝ} (hr : 0 < r)
    (hpre : ∀ c : 𝕜, c ≠ 0 → ∃ F : Set E, F.Finite ∧
      q.ball 0 r ⊆ ⋃ y ∈ F, y +ᵥ (c • p.ball 0 s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set E, F.Finite ∧ q.ball 0 R ⊆ ⋃ y ∈ F, p.ball y ε := by
  have hs : 0 < s := by
    obtain ⟨F, _, hcov⟩ := hpre 1 one_ne_zero
    obtain ⟨y, _, hy⟩ := Set.mem_iUnion₂.1 (hcov (q.mem_ball_self hr))
    rw [one_smul, p.vadd_ball, vadd_eq_add, add_zero, mem_ball] at hy
    exact (apply_nonneg p _).trans_lt hy
  obtain ⟨a, ha0, har⟩ := NormedField.exists_norm_lt 𝕜 (div_pos hr (lt_max_of_lt_right one_pos))
  have ha : a ≠ 0 := norm_pos_iff.1 ha0
  obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt 𝕜 (div_pos (mul_pos ha0 hε) hs)
  have hc_ne : c ≠ 0 := norm_pos_iff.1 hc0
  obtain ⟨F₀, hF₀, hcov⟩ := hpre c hc_ne
  refine ⟨(a⁻¹ • ·) '' F₀, hF₀.image _, ?_⟩
  have hR : R ≤ r / ‖a‖ :=
    (le_max_left R 1).trans (le_of_lt ((lt_div_iff₀' ha0).2
      ((lt_div_iff₀ (lt_max_of_lt_right one_pos)).1 har)))
  have hcs : ‖c‖ * s / ‖a‖ ≤ ε :=
    (div_le_iff₀ ha0).2 (((lt_div_iff₀ hs).1 hc).le.trans_eq (mul_comm _ _))
  calc q.ball 0 R
      ⊆ q.ball 0 (r / ‖a‖) := ball_mono hR
    _ = (a • ·) ⁻¹' q.ball 0 r := by rw [q.smul_ball_preimage 0 r a ha, smul_zero]
    _ ⊆ (a • ·) ⁻¹' (⋃ y ∈ F₀, y +ᵥ (c • p.ball 0 s)) := Set.preimage_mono hcov
    _ = ⋃ y ∈ F₀, (a • ·) ⁻¹' p.ball y (‖c‖ * s) := by
        simp only [smul_ball_zero hc_ne, p.vadd_ball, vadd_eq_add, add_zero, Set.preimage_iUnion]
    _ = ⋃ y ∈ F₀, p.ball (a⁻¹ • y) (‖c‖ * s / ‖a‖) := by
        simp only [p.smul_ball_preimage _ _ a ha]
    _ = ⋃ z ∈ (a⁻¹ • ·) '' F₀, p.ball z (‖c‖ * s / ‖a‖) := by rw [Set.biUnion_image]
    _ ⊆ ⋃ z ∈ (a⁻¹ • ·) '' F₀, p.ball z ε := Set.iUnion₂_mono fun _ _ ↦ ball_mono hcs

end Seminorm

namespace WithSeminorms

/-- Restricting scalars of every seminorm leaves the topology generated by the family unchanged. -/
theorem restrictScalars (𝕜 : Type*) {𝕜' E ι : Type*} [NormedField 𝕜] [NormedField 𝕜']
    [SMul 𝕜 𝕜'] [NormSMulClass 𝕜 𝕜']
    [AddCommGroup E] [Module 𝕜' E] [Module 𝕜 E] [IsScalarTower 𝕜 𝕜' E]
    [TopologicalSpace E] {p : SeminormFamily 𝕜' E ι} (hp : WithSeminorms p) :
    WithSeminorms (fun i ↦ (p i).restrictScalars 𝕜) := by
  let _ := hp.isTopologicalAddGroup
  apply (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).2
  simpa only [Seminorm.coe_restrictScalars] using p.withSeminorms_iff_nhds_eq_iInf.1 hp

/-- In a space whose topology is induced by a family of seminorms, `u` tends to `y₀` if and only
if every seminorm of `u - y₀` tends to `0`. -/
theorem tendsto_nhds_iff_tendsto_zero {𝕜 E ι F : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p)
    {u : F → E} {f : Filter F} {y₀ : E} :
    Tendsto u f (𝓝 y₀) ↔ ∀ i, Tendsto (fun x ↦ p i (u x - y₀)) f (𝓝 0) := by
  simp only [hp.tendsto_nhds, Metric.tendsto_nhds, Real.dist_0_eq_abs,
    abs_of_nonneg (apply_nonneg _ _)]

/-- **Continuity by seminorm domination.** A family `f : X → E` into a space whose topology is
given by the seminorms `p` is continuous if every `p i (f t - f t₀)` is at most a constant times
finitely many seminorms `q j (g t - g t₀)` of a continuous family `g` in a space whose topology is
given by the seminorms `q`. -/
theorem continuous_of_seminorm_sub_le {𝕜 𝕜' E F ι ι' X : Type*} [NormedField 𝕜] [NormedField 𝕜']
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F] [Module 𝕜' F]
    [TopologicalSpace F] [TopologicalSpace X] {p : SeminormFamily 𝕜 E ι}
    {q : SeminormFamily 𝕜' F ι'} (hp : WithSeminorms p) (hq : WithSeminorms q) {f : X → E}
    {g : X → F} (hg : Continuous g)
    (h : ∀ i, ∃ (s : Finset ι') (C : ℝ), ∀ t t₀, p i (f t - f t₀) ≤ C * ∑ j ∈ s, q j (g t - g t₀)) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ hp.tendsto_nhds_iff_tendsto_zero.2 fun i ↦ ?_
  obtain ⟨s, C, hC⟩ := h i
  have hg' := hq.tendsto_nhds_iff_tendsto_zero.1 (hg.tendsto t₀)
  exact squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun t ↦ hC t t₀)
    (by simpa using (tendsto_finsetSum s fun j _ ↦ hg' j).const_mul C)

variable {𝕜 E ι β : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] {p : SeminormFamily 𝕜 E ι}

/-- In a uniform additive group whose topology is induced by a family of seminorms, a sequence
is Cauchy if and only if it is Cauchy for every seminorm of the family. -/
theorem cauchySeq_iff {F : Type*} [SemilatticeSup F] [Nonempty F] (hp : WithSeminorms p)
    {u : F → E} :
    CauchySeq u ↔ ∀ i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, p i (u m - u n) < ε := by
  rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff, hp.tendsto_nhds]
  refine forall₃_congr fun i ε _ ↦ ?_
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, sub_zero]
  rw [eventually_atTop_prod_self']
  exact exists_congr fun N ↦ forall₂_congr fun m _ ↦ forall₂_congr fun n _ ↦ by
    rw [map_sub_rev]

/-- **Completeness criterion for countably many seminorms.** A uniform additive group whose
topology is induced by a countable family of seminorms is complete if and only if every sequence
which is Cauchy for every seminorm of the family converges. -/
theorem completeSpace_iff [Countable ι] (hp : WithSeminorms p) :
    CompleteSpace E ↔ ∀ u : ℕ → E,
      (∀ i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, p i (u m - u n) < ε) →
        ∃ x, Tendsto u atTop (𝓝 x) := by
  have : (𝓝 (0 : E)).IsCountablyGenerated := by
    rw [p.withSeminorms_iff_nhds_eq_iInf.mp hp]
    infer_instance
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  simp_rw [← hp.cauchySeq_iff]
  exact ⟨fun _ u hu ↦ cauchySeq_tendsto_of_complete hu,
    UniformSpace.complete_of_cauchySeq_tendsto⟩

variable [CompleteSpace E]

/-- In a complete space whose topology is given by the seminorm family `p`, a series that is
absolutely summable for every seminorm `p i` is summable. -/
theorem summable_of_summable_seminorm (hp : WithSeminorms p) {f : β → E}
    (hf : ∀ i, Summable fun b ↦ p i (f b)) : Summable f := by
  classical
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_sum_vanishing]
  intro U hU
  obtain ⟨⟨S, r⟩, hr, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.1 hU
  -- One tail estimate for the finite sum of the seminorms in `S` controls all of them.
  have hg : Summable fun b ↦ ∑ i ∈ S, p i (f b) := summable_sum fun i _ ↦ hf i
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hg r hr
  refine ⟨s, fun t ht ↦ hsub ?_⟩
  rw [Seminorm.mem_ball_zero]
  refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
  calc p i (∑ b ∈ t, f b) ≤ ∑ b ∈ t, p i (f b) :=
        Finset.le_sum_of_subadditive (p i) (map_zero _).le (map_add_le_add _) t f
    _ ≤ ∑ b ∈ t, ∑ j ∈ S, p j (f b) := Finset.sum_le_sum fun b _ ↦
        Finset.single_le_sum (f := fun j ↦ p j (f b)) (fun j _ ↦ apply_nonneg _ _) hi
    _ ≤ ‖∑ b ∈ t, ∑ j ∈ S, p j (f b)‖ := Real.le_norm_self _
    _ < r := hs t ht

end WithSeminorms

namespace TauCeti

/-- If every `𝕜`-seminorm on a topological additive group `L` whose composites with a family of
maps `f i : E i → L` are continuous is itself continuous, then the same holds for every
`σ`-semilinear map `L →ₛₗ[σ] F` into a polynormable `𝕜₂`-space `F`, where `𝕜` is any seminormed
ring and `σ : 𝕜 →+* 𝕜₂` is isometric. -/
theorem continuous_of_continuous_comp_seminorm {𝕜 𝕜₂ ι L F : Type*} [SeminormedRing 𝕜]
    [NormedField 𝕜₂] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]
    {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [PolynormableSpace 𝕜₂ F]
    {f : ∀ i, E i → L}
    (hsem : ∀ q : Seminorm 𝕜 L, (∀ i, Continuous (q ∘ f i)) → Continuous q)
    (ψ : L →ₛₗ[σ] F) (hψ : ∀ i, Continuous (ψ ∘ f i)) : Continuous ψ := by
  have hF := PolynormableSpace.withSeminorms 𝕜₂ F
  have : IsTopologicalAddGroup F := hF.isTopologicalAddGroup
  refine continuous_of_continuousAt_zero ψ ?_
  simp_rw [ContinuousAt, map_zero, hF.tendsto_nhds, sub_zero]
  intro q ε hε
  -- Each continuous seminorm of `F` pulls back along `ψ` to a seminorm that `hsem` makes
  -- continuous.
  have hq := hsem (q.val.comp ψ) fun i ↦ q.property.comp (hψ i)
  exact hq.continuousAt.eventually (gt_mem_nhds (by simpa using hε))

/-- **Continuity by domination by a continuous seminorm.** A family `f : X → E` in a seminormed
group is continuous if every `‖f t - f t₀‖` is at most `ρ (a t - a t₀)`, for a continuous seminorm
`ρ` on an additive group `S` with continuous subtraction and a continuous family `a : X → S`. -/
theorem continuous_of_norm_sub_le_seminorm {𝕜 S E X : Type*} [SeminormedRing 𝕜] [AddGroup S]
    [SMul 𝕜 S] [TopologicalSpace S] [ContinuousSub S] [SeminormedAddCommGroup E]
    [TopologicalSpace X] {a : X → S} (ha : Continuous a) {ρ : Seminorm 𝕜 S} (hρ : Continuous ρ)
    {f : X → E} (h : ∀ t t₀, ‖f t - f t₀‖ ≤ ρ (a t - a t₀)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (h · t₀) ?_
  simpa [Function.comp_def] using
    (hρ.comp (ha.sub (continuous_const (y := a t₀)))).tendsto t₀

end TauCeti
