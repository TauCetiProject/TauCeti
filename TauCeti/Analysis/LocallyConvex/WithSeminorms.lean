/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Composition of seminorm-bounded maps, seminorm continuity, and absolutely summable series

Semilinear maps bounded with respect to families of seminorms are closed under composition.
This supplies composite bounds without requiring topologies on the modules or directedness of
the seminorm families. On a compact set, finitely many continuous seminorms weighted by
continuous functions are dominated by one continuous seminorm
(`Seminorm.exists_continuous_sum_mul_le`). A family of semilinear maps depending continuously on a
parameter, jointly with the vector, satisfies uniform seminorm bounds over compact sets of
parameters (`Seminorm.exists_continuous_forall_comp_le`). The closed balls of a lower semicontinuous
seminorm are closed (`Seminorm.isClosed_closedBall`).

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

A family of maps whose composites with the seminorms of a generating family are bounded by
continuous seminorms, up to powers of a weight, satisfies such bounds for every continuous seminorm
(`WithSeminorms.exists_seminorm_le_pow_mul`).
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

/-- The closed balls of a lower semicontinuous seminorm are closed. -/
protected theorem isClosed_closedBall {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E] {p : Seminorm 𝕜 E}
    (hp : LowerSemicontinuous p) (x : E) (r : ℝ) : IsClosed (p.closedBall x r) :=
  (hp.isClosed_preimage r).preimage (continuous_sub_right x)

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

/-- **Uniform seminorm bounds over a compact parameter set.** Let `T x : E → F` be semilinear maps
such that `(x, v) ↦ T x v` is continuous for `x` in a compact set `K`. For every continuous seminorm
`p` on `F` there is a continuous seminorm `q` on `E` with `p (T x v) ≤ q v` for all `x ∈ K` and all
`v`: the supremum of the seminorms `v ↦ p (T x v)` over `x ∈ K`. -/
theorem exists_continuous_forall_comp_le {𝕜 𝕜₂ E F X : Type*} [NormedField 𝕜]
    [SeminormedRing 𝕜₂] {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F]
    [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {T : X → E →ₛₗ[σ₁₂] F}
    (hT : ContinuousOn (fun z : X × E ↦ T z.1 z.2) (K ×ˢ Set.univ)) {p : Seminorm 𝕜₂ F}
    (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ x ∈ K, ∀ v, p (T x v) ≤ q v := by
  have hc : ContinuousOn (fun z : X × E ↦ p (T z.1 z.2)) (K ×ˢ Set.univ) := hp.comp_continuousOn hT
  have hb : BddAbove (Set.range fun x : K ↦ p.comp (T x)) :=
    Seminorm.bddAbove_range_iff.2 fun v ↦ by
      have := (hK.image_of_continuousOn (f := fun x ↦ p (T x v))
        (hc.comp (Continuous.prodMk_left v).continuousOn fun x hx ↦ ⟨hx, trivial⟩)).bddAbove
      rwa [Set.image_eq_range] at this
  refine ⟨⨆ x : K, p.comp (T x), ?_, fun x hx v ↦ ?_⟩
  · -- The supremum over the compact space `K` of a jointly continuous function is continuous.
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    refine (isCompact_univ.continuous_sSup (f := fun v (x : K) ↦ p (T x v))
      (hc.comp_continuous (f := fun z : E × K ↦ ((z.2 : X), z.1)) (by fun_prop)
        fun z ↦ ⟨z.2.property, trivial⟩)).congr fun v ↦ ?_
    simp only [Set.image_univ, sSup_range, Seminorm.iSup_apply hb, Seminorm.comp_apply]
  · rw [Seminorm.iSup_apply hb]
    exact le_ciSup (f := fun x : K ↦ p.comp (T x) v) (Seminorm.bddAbove_range_iff.1 hb v) ⟨x, hx⟩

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

/-- A bilinear map is jointly continuous if each output seminorm is bounded by a constant
times a product of finite sums of the defining seminorms of the two inputs. -/
theorem continuous_bilinear_of_seminorm_le {𝕜 E F G ι κ σ : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ} {r : SeminormFamily 𝕜 G σ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (hr : WithSeminorms r)
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (h : ∀ i, ∃ (s : Finset ι) (t : Finset κ) (C : ℝ), ∀ x y,
      r i (B x y) ≤ C * (∑ j ∈ s, p j x) * ∑ k ∈ t, q k y) :
    Continuous fun z : E × F ↦ B z.1 z.2 := by
  have := hp.isTopologicalAddGroup
  have := hq.isTopologicalAddGroup
  refine continuous_iff_continuousAt.2 fun z ↦ hr.tendsto_nhds_iff_tendsto_zero.2 fun i ↦ ?_
  obtain ⟨s, t, C, bound⟩ := h i
  let P (x : E) := ∑ j ∈ s, p j x
  let Q (y : F) := ∑ k ∈ t, q k y
  have hP : Continuous P := continuous_finsetSum s fun j _ ↦ hp.continuous_seminorm j
  have hQ : Continuous Q := continuous_finsetSum t fun k _ ↦ hq.continuous_seminorm k
  -- Split the difference at the old first argument and the new second argument.
  let M (w : E × F) := C * P (w.1 - z.1) * Q w.2 + C * P z.1 * Q (w.2 - z.2)
  have hM : Continuous M :=
    ((continuous_const.mul (hP.comp (continuous_fst.sub continuous_const))).mul
      (hQ.comp continuous_snd)).add
        (continuous_const.mul (hQ.comp (continuous_snd.sub continuous_const)))
  refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun w ↦ ?_) (hM.tendsto' z 0 (by simp [M, P, Q]))
  rw [← sub_add_sub_cancel _ (B z.1 w.2) _, ← LinearMap.map_sub₂, ← map_sub]
  exact (map_add_le_add _ _ _).trans (add_le_add (bound _ _) (bound _ _))

/-- **Bounds with polynomial weights need only be checked for a generating family of seminorms.**
Let the seminorms `p i` define the topology of `E`, let `T s : F → E` be a family of maps and
`A s ≥ 1` weights. If every `p i (T s v)` is at most `C * A s ^ n * q v` for a continuous seminorm
`q`, a constant `C` and an exponent `n`, then every continuous seminorm `r` on `E` satisfies such a
bound, where the constant is absorbed in the seminorm. -/
theorem exists_seminorm_le_pow_mul {𝕜 𝕜₂ E F S ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedRing 𝕜₂] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F]
    [Module 𝕜₂ F] [TopologicalSpace F] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p)
    {T : S → F → E} {A : S → ℝ} (hA : ∀ s, 1 ≤ A s)
    (h : ∀ i, ∃ q : Seminorm 𝕜₂ F, Continuous q ∧ ∃ (C : ℝ) (n : ℕ), ∀ s v,
      p i (T s v) ≤ C * A s ^ n * q v) {r : Seminorm 𝕜 E} (hr : Continuous r) :
    ∃ q : Seminorm 𝕜₂ F, Continuous q ∧ ∃ n : ℕ, ∀ s v, r (T s v) ≤ A s ^ n * q v := by
  obtain ⟨t, D, -, hrt⟩ := Seminorm.bound_sum_of_continuous hp r hr
  choose q hq C n h using h
  refine ⟨∑ i ∈ t, (D * (C i).toNNReal) • q i,
    Seminorm.continuous_finsetSum fun i _ ↦ (hq i).const_smul (D * (C i).toNNReal), t.sup n,
    fun s v ↦ ?_⟩
  have hA₀ : 0 ≤ A s := zero_le_one.trans (hA s)
  simp only [Seminorm.le_def, smul_apply, sum_apply, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_mul] at hrt ⊢
  calc r (T s v) ≤ D * ∑ i ∈ t, p i (T s v) := hrt _
    _ ≤ D * ∑ i ∈ t, (C i).toNNReal * A s ^ t.sup n * q i v := by
        gcongr with i hi
        refine (h i s v).trans ?_
        gcongr
        · exact Real.le_coe_toNNReal _
        · exact hA s
        · exact Finset.le_sup hi
    _ = A s ^ t.sup n * ∑ i ∈ t, D * (C i).toNNReal * q i v := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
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
