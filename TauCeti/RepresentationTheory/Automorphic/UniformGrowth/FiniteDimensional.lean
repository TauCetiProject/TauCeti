/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.RepresentationTheory.Automorphic.CuspForm
public import TauCeti.RepresentationTheory.Automorphic.FixedType
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Stage
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Cuspidal
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Module.FiniteDimension.Equicontinuous
import TauCeti.Analysis.Normed.Module.Seminorm.WeightedSup
import TauCeti.MeasureTheory.Group.Height
import TauCeti.RepresentationTheory.Automorphic.ConvolutionIdentity
import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet

/-!
# A finiteness criterion for spaces of automorphic forms

Let `G` be a real reductive group with maximal compact subgroup `K`, given by a reductive Cartan
datum, let `D` be a topological group and let `Γ` be a subgroup of `G × D`. In the application `G`
and `D` are the archimedean and the finite-adelic points of a reductive group over a number field,
and `Γ` is the group of rational points. Let `H` be a height on `G × D` with compact sublevel sets.

An automorphic form is `O(H ^ N)` for some `N`, which depends on the form. This file shows that a
bound for the exponent implies finiteness: if the automorphic forms of an open level `J`, killed by
an ideal `𝔞` of finite codimension in the centre of the enveloping algebra, are all `O(H ^ N)` with
one exponent `N`, then those of a given finite-dimensional type under `K` form a finite-dimensional
space. The same holds for the cusp forms with respect to any family of subgroups. For cusp forms
the exponent can be bounded by reduction theory. The quotient of `G × D` by `Γ` need not be compact.

## Outline of the proof

Consider the space `S` of the functions of uniform growth with exponent `N' > N` that satisfy the
given conditions. It is closed in a Fréchet space. Let `p(f) = sup_x ‖f x‖ / H x ^ N'`.

1. One test function `α` on `G` satisfies `f = f * α` for all `f ∈ S`
   (`exists_lieTestFunction_forall_mem_integral_mul_eq`). So `p` dominates the seminorms of all
   derivatives.
2. By the theorem of Banach and Steinhaus (`Seminorm.continuous_weightedSup`) the constants in the
   estimates `f = O(H ^ N)` are bounded: `‖f x‖ ≤ c p(f) H x ^ N` with `c` independent of `f`.
3. Hence `‖f x‖ / H x ^ N' ≤ p(f) / 2` outside a compact set `Ω = {x | H x ≤ R}`, and `p(f)` is at
   most a multiple of the maximum of `‖f‖` on `Ω`.
4. So the functions in `S` bounded by `1` on `Ω` are bounded on compact sets and, by step 1,
   equicontinuous (`equicontinuous_of_integral_mul_eq`). Thus `S` is finite-dimensional by the
   theorem of Arzelà–Ascoli (`finiteDimensional_of_equicontinuousOn`).

## Main results

* `TauCeti.UniformGrowthStage.finiteDimensional_of_isClosed`: the criterion for a closed subspace of
  the functions of uniform growth.
* `TauCeti.UniformGrowthStage.toSmooth_mem_cuspForms`: the cuspidal `K`-finite functions in a
  stage that are killed by an ideal of finite codimension are cusp forms.
* `TauCeti.adelicSmoothFunctions.finiteDimensional_of_le_cuspForms`: the criterion for a uniformly
  `K`-finite space of cusp forms.
* `TauCeti.adelicSmoothFunctions.finiteDimensional_automorphicFormsOfType_inf_cuspForms`: the
  criterion for the cusp forms of a fixed level, ideal and type.

## References

* Harish-Chandra, *Automorphic forms on semisimple Lie groups*, Lecture Notes in Mathematics 62,
  Springer, 1968, Chapter I.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ContDiff Manifold TensorProduct

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.UniformGrowthStage

open adelicSmoothFunctions TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : OpenSubgroup D} {N N' : ℝ}

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ L)

variable (I H Γ J N) in
/-- The value at the point `x`, as a linear functional on a stage. -/
private def evalₗ (x : G × D) : UniformGrowthStage I H Γ J.toSubgroup N →ₗ[ℂ] ℂ :=
  LinearMap.proj x ∘ₗ (adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ toSmooth I H Γ J.toSubgroup N

private theorem evalₗ_apply (x : G × D) (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    evalₗ I H Γ J N x f = (toSmooth I H Γ J.toSubgroup N f).val x := by
  simp [evalₗ]

private theorem continuous_evalₗ (x : G × D) : Continuous (evalₗ I H Γ J N x) :=
  (continuous_toSmooth_apply x).congr fun f ↦ (evalₗ_apply x f).symm

/-- On the functions `f` with `f = f * α`, for a fixed test function `α`, the seminorm
`sup_x ‖f x‖ / H x ^ N` dominates the seminorms of all derivatives. -/
private theorem exists_seminorm_le_mul_seminorm_one [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (α : LieTestFunction I G)
    (u : UniversalEnvelopingAlgebra ℂ L) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : UniformGrowthStage I H Γ J.toSubgroup N,
      (∀ x t, ∫ y, α y * (toSmooth I H Γ J.toSubgroup N f).val (x * y, t) ∂μ =
        (toSmooth I H Γ J.toSubgroup N f).val (x, t)) → seminorm u f ≤ c * seminorm 1 f := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  obtain ⟨β, hβ⟩ := exists_lieTestFunction_forall_representation_eq_integral (D := D) μ u α
  obtain ⟨c, hc, h⟩ := H.exists_forall_norm_integral_mul_le_of_hasCompactSupport (ν := μ)
    β.continuous β.hasCompactSupport (Continuous.prodMk_left (1 : D)) N
  refine ⟨c, hc, fun f hf ↦ (seminorm_le_iff u f).2 fun ⟨x, t⟩ ↦ ?_⟩
  rw [hβ _ _ fun x t ↦ (hf x t).symm]
  simpa using h (toSmooth I H Γ J.toSubgroup N f).val (seminorm 1 f)
    (fun x ↦ by simpa using norm_representation_le 1 f x) (x, t)

/-- **Growth estimates with a smaller exponent are uniform.** Let `S` be a closed subspace of the
functions of exponent `N'` on which the seminorm of `1` dominates all the others. If every function
in `S` is `O(H ^ N)`, then the constants are bounded by a multiple of the seminorm of `1`. This is
the theorem of Banach and Steinhaus for the Fréchet space `S`. -/
private theorem exists_forall_norm_le_mul_seminorm [I.Boundaryless]
    {S : Submodule ℂ (UniformGrowthStage I H Γ J.toSubgroup N')}
    (hS : IsClosed (S : Set (UniformGrowthStage I H Γ J.toSubgroup N')))
    (hu : ∀ u : UniversalEnvelopingAlgebra ℂ L, ∃ c : ℝ, 0 ≤ c ∧ ∀ f ∈ S,
      seminorm u f ≤ c * seminorm 1 f)
    (hN : ∀ f ∈ S, ∃ c : ℝ, ∀ x, ‖(toSmooth I H Γ J.toSubgroup N' f).val x‖ ≤ c * H x ^ N) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f ∈ S, ∀ x,
      ‖(toSmooth I H Γ J.toSubgroup N' f).val x‖ ≤ c * seminorm 1 f * H x ^ N := by
  have := completeSpace (H := H) (Γ := Γ) (N := N') (I := I) J.isOpen
  have : CompleteSpace S := hS.completeSpace_coe
  have : IsUniformAddGroup S := inferInstanceAs (IsUniformAddGroup S.toAddSubgroup)
  have : FirstCountableTopology S := Topology.IsInducing.subtypeVal.firstCountableTopology
  have := IsUniformAddGroup.uniformity_countably_generated (α := S)
  let ev (x : G × D) : S →ₗ[ℂ] ℂ := evalₗ I H Γ J N' x ∘ₗ S.subtype
  have hev (x) (f : S) : ev x f = (toSmooth I H Γ J.toSubgroup N' f).val x := by
    simp [ev, evalₗ_apply]
  have hN' (f : S) : ∃ c, ∀ x, ‖ev x f‖ ≤ c * H x ^ N := by simpa only [hev] using hN f f.property
  have hq := Seminorm.continuous_weightedSup ev (fun x ↦ H x ^ N)
    (fun x ↦ Real.rpow_pos_of_pos (H.pos x) N) fun x ↦
      (continuous_evalₗ x).comp continuous_subtypeVal
  obtain ⟨s, C, -, hsC⟩ := Seminorm.bound_of_continuous
    (Topology.IsInducing.subtypeVal.withSeminorms (f := S.subtype)
      (withSeminorms I H Γ J.toSubgroup N')) _ hq
  choose c hc0 hc using hu
  refine ⟨C * ∑ u ∈ s, c u, mul_nonneg C.coe_nonneg (Finset.sum_nonneg fun u _ ↦ hc0 u),
    fun f hf x ↦ ?_⟩
  rw [← hev x ⟨f, hf⟩]
  refine (Seminorm.norm_le_weightedSup _ _ (fun x ↦ Real.rpow_pos_of_pos (H.pos x) N) hN' ⟨f, hf⟩
    x).trans (mul_le_mul_of_nonneg_right ((hsC ⟨f, hf⟩).trans ?_) (Real.rpow_nonneg (H.nonneg x) N))
  rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun u _ ↦
    mul_nonneg (hc0 u) (apply_nonneg _ _)) fun u hu ↦ ?_) C.coe_nonneg
  rw [SeminormFamily.comp_apply, Seminorm.comp_apply, seminormFamily_apply]
  exact (hc u f hf).trans (Finset.single_le_sum (f := fun u ↦ c u * seminorm 1 f)
    (fun u _ ↦ mul_nonneg (hc0 u) (apply_nonneg _ _)) hu)

/-- **The seminorm is controlled by a compact set.** Let the sublevel sets of the height be compact,
and let `N < N'`. On the functions `f` with `‖f x‖ ≤ c p(f) H x ^ N`, where `p` is the seminorm
`sup_x ‖f x‖ / H x ^ N'`, the value `p(f)` is at most a multiple of the maximum of `‖f‖` on a
compact set, since outside a large sublevel set `‖f x‖ / H x ^ N'` is at most `p(f) / 2`. -/
private theorem exists_isCompact_seminorm_le (hH : ∀ R : ℝ, IsCompact {x | H x ≤ R}) (hN : N < N')
    (c : ℝ) : ∃ (Ω : Set (G × D)) (A : ℝ), IsCompact Ω ∧ 0 ≤ A ∧
      ∀ f : UniformGrowthStage I H Γ J.toSubgroup N',
        (∀ x, ‖(toSmooth I H Γ J.toSubgroup N' f).val x‖ ≤ c * seminorm 1 f * H x ^ N) →
          ∀ m : ℝ, 0 ≤ m → (∀ x ∈ Ω, ‖(toSmooth I H Γ J.toSubgroup N' f).val x‖ ≤ m) →
            seminorm 1 f ≤ A * m := by
  obtain ⟨R, hR⟩ :=
    ((tendsto_rpow_atTop (sub_pos.2 hN)).eventually_ge_atTop (2 * c)).exists_forall_of_atTop
  obtain ⟨A, hA⟩ := (hH R).bddAbove_image (f := fun x ↦ H x ^ (-N'))
    (H.continuous.rpow_const fun x ↦ .inl (H.pos x).ne').continuousOn
  refine ⟨_, max A 0, hH R, le_max_right _ _, fun f hf m hm hfm ↦ ?_⟩
  suffices h : seminorm 1 f ≤ max (max A 0 * m) (seminorm 1 f / 2) by
    rcases le_max_iff.1 h with h | h
    · exact h
    · linarith [show 0 ≤ max A 0 * m by positivity]
  refine (seminorm_le_iff 1 f).2 fun x ↦ ?_
  rw [map_one, one_apply_eq_self]
  have hx := H.pos x
  rcases le_or_gt (H x) R with h | h
  · calc _ ≤ m := hfm x h
      _ = H x ^ (-N') * m * H x ^ N' := by
        rw [mul_right_comm, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := by
        gcongr
        refine le_max_of_le_left (mul_le_mul_of_nonneg_right ?_ hm)
        exact (hA (mem_image_of_mem _ h)).trans (le_max_left _ _)
  · calc _ ≤ c * seminorm 1 f * H x ^ N := hf x
      _ = (2 * c) * (seminorm 1 f / 2 * H x ^ N) := by ring
      _ ≤ H x ^ (N' - N) * (seminorm 1 f / 2 * H x ^ N) := by
        gcongr
        exact hR _ h.le
      _ = seminorm 1 f / 2 * H x ^ N' := by
        rw [mul_left_comm, ← Real.rpow_add hx, sub_add_cancel]
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _

/-- A function in a stage that is killed by an ideal of finite codimension, cuspidal and `K`-finite
is a cusp form. -/
theorem toSmooth_mem_cuspForms [IsTopologicalGroup G] [IsTopologicalGroup D] {ι : Type*}
    {U : ι → Subgroup (G × D)} [∀ i, LocallyCompactSpace (U i)]
    [∀ i, SecondCountableTopology (U i)] [∀ i, T2Space (U i)]
    [∀ i, DiscreteTopology (Γ.subgroupOf (U i))] [∀ i, CompactSpace (U i ⧸ Γ.subgroupOf (U i))]
    {K : Subgroup G} {𝔞 : Ideal Z} [Module.Finite ℂ (Z ⧸ 𝔞)] {f : UniformGrowthStage I H Γ J.toSubgroup N}
    (hf : f ∈ smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞)
    (hfU : f ∈ cuspidal I H Γ J.toSubgroup N U)
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp K.subtype)) (toSmooth I H Γ J.toSubgroup N f)) :
    toSmooth I H Γ J.toSubgroup N f ∈ cuspForms I Γ K U H.one_le := by
  rw [← coe_toLeftInvariant, coe_mem_cuspForms_iff, coe_toLeftInvariant]
  exact ⟨(isAutomorphicForm_iff_isGFinite (toSmooth_mem_smoothAutomorphicForms hf)).2 hfK,
    toLeftInvariant_mem_cuspidalFunctions_iff.2 hfU⟩

variable [I.Boundaryless] [IsTopologicalGroup D] (C : Lie.ReductiveCartanDatum I G)

include C in
/-- **The finiteness criterion.** Let the sublevel sets of the height `H` be compact, and let `S` be
a closed subspace of the functions of uniform growth with level `J` and exponent `N'` which is
uniformly finite under the maximal compact subgroup of `G` and killed by an ideal of finite
codimension in the centre of the enveloping algebra. If every function in `S` is `O(H ^ N)` for one
exponent `N < N'`, then `S` is finite-dimensional. -/
theorem finiteDimensional_of_isClosed (hH : ∀ R : ℝ, IsCompact {x | H x ≤ R}) (hN : N < N')
    {S : Submodule ℂ (UniformGrowthStage I H Γ J.toSubgroup N')}
    (hS : IsClosed (S : Set (UniformGrowthStage I H Γ J.toSubgroup N')))
    (hSK : Representation.IsUniformlyGFiniteOn ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) (S.map (toSmooth I H Γ J.toSubgroup N')))
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞))
    (hS𝔞 : S ≤ smoothAutomorphicStage I H Γ J.toSubgroup N' 𝔞)
    (hSN : ∀ f ∈ S, (toSmooth I H Γ J.toSubgroup N' f).val =O[⊤] fun x ↦ H x ^ N) :
    FiniteDimensional ℂ S := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  borelize G
  let μ : Measure G := Measure.haar
  obtain ⟨α, -, hα⟩ := exists_lieTestFunction_forall_mem_integral_mul_eq C μ hSK h𝔞 <| by
    rintro _ ⟨f, hf, rfl⟩
    exact mem_smoothAutomorphicStage_iff_centralAction.1 (hS𝔞 hf)
  replace hα f (hf : f ∈ S) := hα _ (Submodule.mem_map_of_mem hf)
  obtain ⟨c, -, hcS⟩ := exists_forall_norm_le_mul_seminorm (N := N) hS
    (fun u ↦ (exists_seminorm_le_mul_seminorm_one μ α u).imp fun c hc ↦
      ⟨hc.1, fun f hf ↦ hc.2 f (hα f hf)⟩) fun f hf ↦ by
        simpa only [Asymptotics.isBigO_top, Real.norm_of_nonneg (Real.rpow_nonneg (H.nonneg _) N)]
          using hSN f hf
  obtain ⟨Ω, A, hΩ, hA, h⟩ := exists_isCompact_seminorm_le (I := I) (Γ := Γ) (J := J) hH hN c
  let T : S →ₗ[ℂ] G × D → ℂ := LinearMap.pi (evalₗ I H Γ J N') ∘ₗ S.subtype
  have hT (f : S) : T f = (toSmooth I H Γ J.toSubgroup N' f).val :=
    funext fun x ↦ by simp [T, evalₗ_apply]
  refine finiteDimensional_of_equicontinuousOn hΩ T
    (fun f ↦ hT f ▸ (adelicSmoothFunctions.continuous _).continuousOn) (fun f hf ↦ ?_) ?_
  · have h0 := h f (hcS f f.property) 0 le_rfl fun x hx ↦ by simpa [hT] using hf x hx
    refine Subtype.ext (ext (Subtype.ext (funext fun x ↦ ?_)))
    have hx := hcS f f.property x
    rw [le_antisymm (h0.trans_eq (mul_zero A)) (apply_nonneg _ _), mul_zero, zero_mul] at hx
    simpa using hx
  · simp only [hT]
    refine (equicontinuous_of_integral_mul_eq (J := J) (μ := μ) (α := α)
      (F := fun f : {f // ∀ x ∈ Ω, ‖T f x‖ ≤ 1} ↦ toSmooth I H Γ J.toSubgroup N' f.val)
      (fun f ↦ (mem_uniformGrowthStage.1 (toSmooth_mem _)).1) (fun f ↦ hα _ f.val.property)
      fun K hK ↦ ?_).equicontinuousOn Ω
    obtain ⟨b, hb⟩ := hK.bddAbove_image (f := fun x ↦ H x ^ N')
      (H.continuous.rpow_const fun x ↦ .inl (H.pos x).ne').continuousOn
    refine ⟨A * b, fun f x hx ↦ ?_⟩
    have h1 := h f.val (hcS _ f.val.property) 1 zero_le_one <| by simpa only [hT] using f.property
    have h2 := norm_representation_le 1 f.val.val x
    rw [map_one, one_apply_eq_self] at h2
    refine h2.trans (mul_le_mul (h1.trans_eq (mul_one A)) (hb (mem_image_of_mem _ hx))
      (Real.rpow_nonneg (H.nonneg x) _) hA)

end TauCeti.UniformGrowthStage

namespace TauCeti.adelicSmoothFunctions

open UniformGrowthStage TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : OpenSubgroup D} {N : ℝ}
  (C : Lie.ReductiveCartanDatum I G)

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ L)

variable [IsTopologicalGroup G] {ι : Type*} {U : ι → Subgroup (G × D)}
  [∀ i, LocallyCompactSpace (U i)] [∀ i, SecondCountableTopology (U i)] [∀ i, T2Space (U i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (U i))] [∀ i, CompactSpace (U i ⧸ Γ.subgroupOf (U i))]

include C in
/-- **Finiteness for cusp forms that grow with one exponent.** Let the sublevel sets of the height
`H` be compact. Suppose that the cusp forms of the open level `J` killed by the ideal `𝔞` of finite
codimension are `O(H ^ N)`, with one exponent `N` for all of them. Then every uniformly `K`-finite
space `P` of such cusp forms is finite-dimensional. The cusp forms are those for a family `U` of
subgroups; for the empty family they are all the automorphic forms. -/
theorem finiteDimensional_of_le_cuspForms (hH : ∀ R : ℝ, IsCompact {x | H x ≤ R})
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞))
    (hN : ∀ f ∈ cuspForms I Γ C.fixedSubgroup U H.one_le, f.val ∈ level I G J.toSubgroup →
      (∀ z ∈ 𝔞, centralAction ℂ L _ z f = 0) → f.val =O[⊤] fun x ↦ H x ^ N)
    {P : Submodule ℂ (adelicSmoothFunctions I G D)}
    (hP : P ≤ cuspForms I Γ C.fixedSubgroup U H.one_le)
    (hPJ : ∀ f ∈ P, f.val ∈ level I G J.toSubgroup)
    (hPK : Representation.IsUniformlyGFiniteOn ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) P)
    (hP𝔞 : ∀ f ∈ P, ∀ z ∈ 𝔞, centralAction ℂ L _ z f = 0) : FiniteDimensional ℂ P := by
  obtain ⟨n, s, hs⟩ := Representation.isUniformlyGFiniteOn_iff_exists_fin.1 hPK
  choose c hc using hs
  let ev := evalₗ I H Γ J (N + 1)
  -- The closed space `S` of the functions in the stage of exponent `N + 1` that satisfy the same
  -- conditions as the functions in `P`, with the same coefficients for the translations by `K`.
  let S : Submodule ℂ (UniformGrowthStage I H Γ J.toSubgroup (N + 1)) :=
    smoothAutomorphicStage I H Γ J.toSubgroup (N + 1) 𝔞 ⊓ cuspidal I H Γ J.toSubgroup (N + 1) U ⊓
      ⨅ k : C.fixedSubgroup, ⨅ x : G × D, (ev (x.1 * k, x.2) - ∑ i, c k i • ev (x.1 * s i, x.2)).ker
  have hSK (f) (hf : f ∈ S) (k : C.fixedSubgroup) :
      rightTranslate I G D (k, 1) (toSmooth _ _ _ _ _ f) =
        ∑ i, c k i • rightTranslate I G D (s i, 1) (toSmooth _ _ _ _ _ f) := by
    have h := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hf.2 k)
    refine Subtype.ext (funext fun x ↦ ?_)
    simpa [ev, evalₗ_apply, sub_eq_zero, Prod.mul_def] using h x
  have hSU : Representation.IsUniformlyGFiniteOn ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype))
        (S.map (toSmooth I H Γ J.toSubgroup (N + 1))) := by
    refine Representation.isUniformlyGFiniteOn_iff_exists_fin.2 ⟨n, s, fun k ↦ ⟨c k, ?_⟩⟩
    rintro _ ⟨f, hf, rfl⟩
    exact hSK f hf k
  have hSmem {f} (hf : f ∈ S) : toSmooth I H Γ J.toSubgroup (N + 1) f ∈
      cuspForms I Γ C.fixedSubgroup U H.one_le :=
    toSmooth_mem_cuspForms hf.1.1 hf.1.2 (hSU.isGFinite (Submodule.mem_map_of_mem hf))
  have hSc : IsClosed (S : Set (UniformGrowthStage I H Γ J.toSubgroup (N + 1))) := by
    simp only [S, Submodule.coe_inf, Submodule.coe_iInf]
    refine (isClosed_smoothAutomorphicStage.inter (isClosed_cuspidal ..)).inter <|
      isClosed_iInter fun k ↦ isClosed_iInter fun x ↦ isClosed_singleton.preimage ?_
    exact ((continuous_evalₗ (x.1 * k, x.2)).sub (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_evalₗ (x.1 * s i, x.2)).const_smul (c k i))).congr fun f ↦ by simp [ev]
  have : FiniteDimensional ℂ S := finiteDimensional_of_isClosed C hH (lt_add_one N) hSc hSU h𝔞
    (inf_le_left.trans inf_le_left) fun f hf ↦ hN _ (hSmem hf)
      (mem_uniformGrowthStage.1 (toSmooth_mem f)).1
        (mem_smoothAutomorphicStage_iff_centralAction.1 hf.1.1)
  refine Submodule.finiteDimensional_of_le (S₂ := S.map (toSmooth I H Γ J.toSubgroup (N + 1)))
    fun f hf ↦ ?_
  have hfc := (mem_cuspForms.1 (hP hf)).1
  have hfg : f ∈ uniformGrowthStage I H Γ J.toSubgroup (N + 1) :=
    uniformGrowthStage_mono H.one_le le_rfl le_rfl (le_add_of_nonneg_right zero_le_one) <|
      mem_uniformGrowthStage.2 ⟨hPJ f hf, hfc.left, mem_uniformGrowth_of_isBigO C
        hfc.compactFinite hfc.centerFinite (hN f (hP hf) (hPJ f hf) (hP𝔞 f hf))⟩
  refine ⟨mk f hfg, ⟨⟨?_, ?_⟩, ?_⟩, toSmooth_mk f hfg⟩
  · exact mem_smoothAutomorphicStage_iff_centralAction.2 (by simpa using hP𝔞 f hf)
  · have hfP := hP hf
    rw [← toSmooth_mk f hfg, ← coe_toLeftInvariant, coe_mem_cuspForms_iff] at hfP
    exact toLeftInvariant_mem_cuspidalFunctions_iff.1 hfP.2
  · refine (Submodule.mem_iInf _).2 fun k ↦ (Submodule.mem_iInf _).2 fun x ↦ ?_
    simpa [ev, evalₗ_apply, sub_eq_zero, Prod.mul_def] using congr($(hc k f hf).val x)

include C in
/-- **Finiteness of the space of cusp forms of a fixed type**, if the cusp forms of the given level
and ideal are `O(H ^ N)` with one exponent `N`, for a height `H` with compact sublevel sets. -/
theorem finiteDimensional_automorphicFormsOfType_inf_cuspForms
    (hH : ∀ R : ℝ, IsCompact {x | H x ≤ R}) {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞))
    (hN : ∀ f ∈ cuspForms I Γ C.fixedSubgroup U H.one_le, f.val ∈ level I G J.toSubgroup →
      (∀ z ∈ 𝔞, centralAction ℂ L _ z f = 0) → f.val =O[⊤] fun x ↦ H x ^ N)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ C.fixedSubgroup W) :
    FiniteDimensional ℂ ↥(automorphicFormsOfType I Γ C.fixedSubgroup H.one_le J.toSubgroup 𝔞 σ ⊓
      cuspForms I Γ C.fixedSubgroup U H.one_le) := by
  have hP := fun f (hf : f ∈ automorphicFormsOfType I Γ C.fixedSubgroup H.one_le J.toSubgroup 𝔞 σ ⊓
    cuspForms I Γ C.fixedSubgroup U H.one_le) ↦ mem_automorphicFormsOfType.1 hf.1
  exact finiteDimensional_of_le_cuspForms C hH h𝔞 hN inf_le_right (fun f hf ↦ (hP f hf).2.1)
    (Representation.isUniformlyGFiniteOn_isotypicComponent.mono fun f hf ↦ (hP f hf).2.2.2)
    fun f hf ↦ (hP f hf).2.2.1

end TauCeti.adelicSmoothFunctions
