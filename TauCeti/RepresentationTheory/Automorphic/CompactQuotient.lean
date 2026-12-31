/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CentralTranslation
public import TauCeti.RepresentationTheory.Automorphic.FixedType
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
import TauCeti.Analysis.Normed.Module.FiniteDimension.Equicontinuous
import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
import TauCeti.RepresentationTheory.Automorphic.ConvolutionIdentity
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Finiteness of automorphic forms when the quotient is compact

Let `G` be a real reductive group with maximal compact subgroup `K`, given by a reductive Cartan
datum, let `D` be a locally compact group and let `Γ` be a subgroup of `G × D`. In the application
`G` and `D` are the archimedean and the finite-adelic points of a reductive group over a number
field, and `Γ` is the group of rational points. Let `A` be a connected subgroup of the centre of
`G`, such as the split component of the centre. This file proves Harish-Chandra's finiteness theorem
when the quotient of `G × D` by `Γ` and `A` is compact: the automorphic forms of a given level,
killed by a given ideal of finite codimension in the centre of the enveloping algebra and of a given
type under `K`, form a finite-dimensional space.

By the compactness criterion of Borel and Harish-Chandra and of Mostow and Tamagawa, the hypothesis
is satisfied by the reductive groups that are anisotropic modulo their centre. For the other groups
the theorem is deeper: one first treats cusp forms, for which reduction theory replaces the
compactness of the quotient, and then uses constant terms.

## Outline of the proof

Let `P` be the space in question.

1. One test function `α` on `G` satisfies `f = f * α` for all `f ∈ P`
   (`exists_lieTestFunction_forall_mem_integral_mul_eq`).
2. There are `s₁, …, sₙ ∈ A` such that translation by any element of `A` is, on `P`, a linear
   combination of the translations by the `sᵢ`
   (`isUniformlyGFiniteOn_of_le_center_of_isPreconnected`). Let `T f` be the function with
   components `x ↦ f (x sᵢ)`. Left translation by an element of `Γ A` changes the norm of `T f` by
   a factor bounded independently of `f`.
3. Let `Ω` be a compact set whose interior meets every orbit of `Γ A`. By step 2, bounds for `T f`
   on `Ω` give bounds on every compact set. By step 1 and the continuity of left translation in
   `L¹(G)`, the functions `T f` bounded by `1` on `Ω` are equicontinuous.
4. So `P` is finite-dimensional by the theorem of Arzelà–Ascoli
   (`finiteDimensional_of_equicontinuousOn`).

The forms are not required to transform under `A` by a character, and `Γ` need not be discrete.

## Main results

* `TauCeti.adelicSmoothFunctions.finiteDimensional_of_isUniformlyGFiniteOn_of_compactSpace`:
  finiteness for a space of smooth functions uniformly finite under `K` and `A`.
* `TauCeti.adelicSmoothFunctions.finiteDimensional_automorphicFormsOfType_of_compactSpace`:
  finiteness for automorphic forms of a fixed type.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3 (i), p. 195.
* Harish-Chandra, *Automorphic forms on semisimple Lie groups*, Lecture Notes in Mathematics 62,
  Springer, 1968, Chapter I.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold Pointwise TensorProduct

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ L)

section Family

variable {P : Submodule ℂ (adelicSmoothFunctions I G D)} {Γ : Subgroup (G × D)} {J : OpenSubgroup D}
  {A : Subgroup G} {n : ℕ} {s : Fin n → A}

/-- The values of the right translates of `f` by `s i`, for `i < n`, as a function to `Fin n → ℂ`.
-/
private def translates (P : Submodule ℂ (adelicSmoothFunctions I G D)) (s : Fin n → A) :
    P →ₗ[ℂ] G × D → Fin n → ℂ where
  toFun f x i := f.val.val (x.1 * s i, x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LieGroup I ∞ G] [FiniteDimensional ℝ E] in
private theorem translates_apply (f : P) (x : G × D) (i : Fin n) :
    translates P s f x i = f.val.val (x.1 * s i, x.2) := rfl

omit [LieGroup I ∞ G] [FiniteDimensional ℝ E] in
/-- Suppose that the right translates by elements of a central subgroup `A` of the functions in `P`
are combinations of the translates by `s i`. Then left translation by an element of `Γ A` changes
the family of these translates by a bounded factor. -/
private theorem exists_norm_translates_mul_le (hA : A ≤ Subgroup.center G)
    (hP : P ≤ leftInvariant I Γ)
    (hs : ∀ a : A, ∃ c : Fin n → ℂ, ∀ f ∈ P, ∀ x : G × D,
      f.val (x.1 * a, x.2) = ∑ i, c i * f.val (x.1 * s i, x.2))
    {δ : G × D} (hδ : δ ∈ Γ ⊔ A.prod ⊥) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : P) (x : G × D),
      ‖translates P s f (δ * x)‖ ≤ M * ‖translates P s f x‖ := by
  have : (A.prod (⊥ : Subgroup D)).Normal :=
    Subgroup.normal_of_le_center ((Subgroup.prod_mono hA bot_le).trans_eq Subgroup.center_prod.symm)
  obtain ⟨γ, hγ, ⟨a, d⟩, had, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hδ
  obtain ⟨ha, rfl⟩ : a ∈ A ∧ d = 1 := by simpa [Subgroup.mem_prod] using had
  choose c hc using fun i ↦ hs (⟨a, ha⟩ * s i)
  refine ⟨∑ i, ∑ j, ‖c i j‖, by positivity, fun f x ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have h : translates P s f (γ * (a, 1) * x) i = ∑ j, c i j * translates P s f x j := by
    have hγf := mem_leftInvariant_iff.1 (hP f.property) γ hγ (a * x.1 * s i, x.2)
    have hax : a * x.1 * s i = x.1 * (a * s i) := by
      rw [(Subgroup.mem_center_iff.1 (hA ha) x.1).symm, mul_assoc]
    simp only [translates_apply]
    refine Eq.trans ?_ ((hγf.trans ?_).trans (hc i f f.property x))
    · simp [Prod.mul_def, mul_assoc]
    · simp [hax]
  rw [h, Finset.sum_mul]
  refine (norm_sum_le_of_le (f := fun j ↦ c i j * translates P s f x j)
    (n := fun j ↦ ‖c i j‖ * ‖translates P s f x‖) _ fun j _ ↦ ?_).trans ?_
  · rw [norm_mul]
    gcongr
    exact norm_le_pi_norm _ j
  · rw [← Finset.sum_mul]
    exact Finset.single_le_sum (f := fun i ↦ (∑ j, ‖c i j‖) * ‖translates P s f x‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)

omit [LieGroup I ∞ G] [FiniteDimensional ℝ E] in
/-- Suppose that the translates of `Ω` by `Γ A` cover `G × D` with their interiors, and that left
translation by an element of `Γ A` changes the translates of `f` by a factor bounded independently
of `f`. Then bounds on `Ω` give bounds on every compact set. -/
private theorem exists_forall_norm_translates_le [ContinuousConstSMul (G × D) (G × D)]
    {N : Subgroup (G × D)} {Ω : Set (G × D)} (hΩ : ∀ x, ∃ δ : N, δ • x ∈ interior Ω)
    (hN : ∀ δ ∈ N, ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : P) (x : G × D),
      ‖translates P s f (δ * x)‖ ≤ M * ‖translates P s f x‖) {S : Set (G × D)} (hS : IsCompact S) :
    ∃ M : ℝ, ∀ f : P, (∀ x ∈ Ω, ‖translates P s f x‖ ≤ 1) → ∀ x ∈ S, ‖translates P s f x‖ ≤ M := by
  refine hS.induction_on (p := fun S ↦ ∃ M : ℝ, ∀ f : P, (∀ x ∈ Ω, ‖translates P s f x‖ ≤ 1) →
      ∀ x ∈ S, ‖translates P s f x‖ ≤ M)
    ⟨0, by simp⟩ (fun S S' h h' ↦ h'.imp fun M hM f hf x hx ↦ hM f hf x (h hx)) ?_ fun x _ ↦ ?_
  · rintro S S' ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨max M M', fun f hf x hx ↦ hx.elim (fun h ↦ ?_) fun h ↦ ?_⟩
    · exact (hM f hf x h).trans (le_max_left _ _)
    · exact (hM' f hf x h).trans (le_max_right _ _)
  · obtain ⟨δ, hxδ⟩ := hΩ x
    obtain ⟨M, hM₀, hM⟩ := hN _ (inv_mem δ.property)
    refine ⟨((δ : G × D) • ·) ⁻¹' interior Ω, mem_nhdsWithin_of_mem_nhds ?_, M, fun f hf y hy ↦ ?_⟩
    · exact (isOpen_interior.preimage (continuous_const_smul (δ : G × D))).mem_nhds hxδ
    · simpa using (hM f ((δ : G × D) * y)).trans
        (mul_le_of_le_one_right hM₀ (hf _ (interior_subset hy)))

/-- Suppose that the functions in a family `T` are reproduced by a test function `α` on `G`, are
invariant under an open subgroup in the second variable, and are uniformly bounded on every compact
set. Then they are equicontinuous. -/
private theorem equicontinuousAt_of_integral_mul_eq [IsTopologicalGroup D] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {α : LieTestFunction I G}
    {ι : Type*} (T : ι → G × D → ℂ) (hc : ∀ i, Continuous (T i))
    (hα : ∀ i x t, ∫ y, α y * T i (x * y, t) ∂μ = T i (x, t))
    (hJ : ∀ i x t, ∀ u ∈ J, T i (x, t * u) = T i (x, t))
    (hT : ∀ S : Set (G × D), IsCompact S → ∃ M : ℝ, ∀ i, ∀ x ∈ S, ‖T i x‖ ≤ M) (p : G × D) :
    EquicontinuousAt T p := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨a, t⟩ := p
  -- The functions `α (x⁻¹ y)`, for `x` in a compact neighbourhood `U` of `a`, are supported in one
  -- compact set.
  obtain ⟨U, hU, haU⟩ := exists_compact_mem_nhds a
  obtain ⟨M, hM⟩ := hT ((U * tsupport α) ×ˢ {t})
    ((hU.mul α.hasCompactSupport).prod isCompact_singleton)
  have hsupp {x y : G} (hx : x ∈ U) (hy : y ∉ U * tsupport α) : α (x⁻¹ * y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨x, hx, _, h, by simp⟩
  have hαx (x : G) : ⇑(α.leftTranslate x) = fun y ↦ α (x⁻¹ * y) := funext fun y ↦ by simp
  have hcx (x : G) : Continuous fun y ↦ α (x⁻¹ * y) := hαx x ▸ (α.leftTranslate x).continuous
  have hsx (x : G) : HasCompactSupport fun y ↦ α (x⁻¹ * y) :=
    hαx x ▸ (α.leftTranslate x).hasCompactSupport
  have hint (x : G) : Integrable (fun y ↦ α (x⁻¹ * y)) μ :=
    (hcx x).integrable_of_hasCompactSupport (hsx x)
  have hint' (i : ι) (x : G) : Integrable (fun y ↦ α (x⁻¹ * y) * T i (y, t)) μ :=
    ((hcx x).mul ((hc i).comp (Continuous.prodMk_left t))).integrable_of_hasCompactSupport
      (hsx x).mul_right
  have hα' (i : ι) (x : G) : T i (x, t) = ∫ y, α (x⁻¹ * y) * T i (y, t) ∂μ := by
    rw [← hα i x t, ← integral_mul_left_eq_self _ x⁻¹]
    simp
  -- The translates of `α` depend continuously on `x` in `L¹`.
  have hL : Tendsto (fun x ↦ (∫ y, ‖α (x⁻¹ * y) - α (a⁻¹ * y)‖ ∂μ) * max M 0) (𝓝 a) (𝓝 0) := by
    have h := (hint a).tendsto_integral_norm_comp_inv_mul_sub.comp
      (show Tendsto (fun x ↦ x * a⁻¹) (𝓝 a) (𝓝 1) by
        simpa using (continuous_mul_const a⁻¹).tendsto a)
    simpa [Function.comp_def, mul_assoc] using h.mul_const (max M 0)
  refine Metric.equicontinuousAt_iff_right.2 fun ε hε ↦ ?_
  have hJt : ∀ᶠ t' in 𝓝 t, t⁻¹ * t' ∈ J :=
    (continuous_const_mul t⁻¹).continuousAt.eventually_mem (J.isOpen.mem_nhds (by simp))
  filter_upwards [((hL.eventually_lt_const hε).and haU).prod_nhds hJt]
    with ⟨x, t'⟩ ⟨⟨hx, hxU⟩, ht'⟩ i
  rw [show T i (x, t') = T i (x, t) by simpa using hJ i x t _ ht', dist_comm, dist_eq_norm, hα' i x,
    hα' i a, ← integral_sub (hint' i x) (hint' i a)]
  refine (norm_integral_le_of_norm_le (((hint x).sub (hint a)).norm.mul_const (max M 0))
    (.of_forall fun y ↦ ?_)).trans_lt (by simpa only [Pi.sub_apply, integral_mul_const] using hx)
  rw [← sub_mul, norm_mul]
  by_cases hy : y ∈ U * tsupport α
  · exact mul_le_mul_of_nonneg_left ((hM i (y, t) ⟨hy, rfl⟩).trans (le_max_left _ _))
      (norm_nonneg _)
  · simp [hsupp hxU hy, hsupp (mem_of_mem_nhds haU) hy]

end Family

variable [IsTopologicalGroup D] [LocallyCompactSpace D] (C : Lie.ReductiveCartanDatum I G)

include C in
/-- **Finiteness for a compact quotient.** Let `P` be a space of smooth functions on `G × D` that
are invariant on the left under `Γ` and on the right under an open subgroup `J` of `D`, uniformly
finite under the maximal compact subgroup of `G`, and killed by an ideal of finite codimension in
the centre of the enveloping algebra. Let `A` be a central subgroup of `G` under which `P` is
uniformly finite, and suppose that the quotient of `G × D` by `Γ` and `A` is compact. Then `P` is
finite-dimensional. -/
theorem finiteDimensional_of_isUniformlyGFiniteOn_of_compactSpace {Γ : Subgroup (G × D)}
    {J : OpenSubgroup D} {A : Subgroup G} (hA : A ≤ Subgroup.center G)
    [CompactSpace (MulAction.orbitRel.Quotient ↥(Γ ⊔ A.prod ⊥) (G × D))]
    {P : Submodule ℂ (adelicSmoothFunctions I G D)} (hP : P ≤ leftInvariantLevel I Γ J.toSubgroup)
    (hPK : Representation.IsUniformlyGFiniteOn ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) P)
    (hPA : Representation.IsUniformlyGFiniteOn ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp A.subtype)) P)
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞))
    (hP𝔞 : ∀ f ∈ P, ∀ z ∈ 𝔞, centralAction ℂ L _ z f = 0) : FiniteDimensional ℂ P := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  borelize G
  let μ : Measure G := Measure.haar
  obtain ⟨α, -, hα⟩ := exists_lieTestFunction_forall_mem_integral_mul_eq C μ hPK h𝔞 hP𝔞
  obtain ⟨n, s, hs⟩ := Representation.isUniformlyGFiniteOn_iff_exists_fin.1 hPA
  replace hs (a : A) : ∃ c : Fin n → ℂ, ∀ f ∈ P, ∀ x : G × D,
      f.val (x.1 * a, x.2) = ∑ i, c i * f.val (x.1 * s i, x.2) :=
    (hs a).imp fun c hc f hf x ↦ by simpa using congr($(hc f hf).val x)
  let T := translates P s
  have hT (δ) (hδ : δ ∈ Γ ⊔ A.prod ⊥) := exists_norm_translates_mul_le hA
    (fun f hf ↦ (mem_leftInvariantLevel_iff.1 (hP hf)).1) hs hδ
  -- A compact set whose interior meets every orbit of `Γ A`.
  have : ContinuousConstSMul ↥(Γ ⊔ A.prod (⊥ : Subgroup D)) (G × D) :=
    ⟨fun δ ↦ continuous_const_smul (δ : G × D)⟩
  obtain ⟨Ω₀, hΩ₀, hcov₀⟩ :=
    (MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact (G := ↥(Γ ⊔ A.prod ⊥))).1 ‹_›
  obtain ⟨Ω, hΩ, hΩ₀Ω⟩ := exists_compact_superset hΩ₀
  have hcov x := (hcov₀ x).imp fun δ h ↦ hΩ₀Ω h
  have hcont (f : P) : Continuous f.val.val := adelicSmoothFunctions.continuous f.val
  refine finiteDimensional_of_equicontinuousOn hΩ T (fun f ↦ ?_) (fun f hf ↦ ?_) fun p _ ↦ ?_
  · exact (continuous_pi fun i ↦ (hcont f).comp (by fun_prop)).continuousOn
  · -- A function whose translates vanish on `Ω` vanishes everywhere.
    refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    obtain ⟨δ, hx⟩ := hcov x
    obtain ⟨M, -, hM⟩ := hT _ (inv_mem δ.property)
    have h0 : T f x = 0 := norm_le_zero_iff.1 <| by
      simpa [show translates P s f (δ * x) = 0 from hf _ (interior_subset hx)] using hM f (δ * x)
    obtain ⟨c, hc⟩ := hs 1
    have h := hc f f.property x
    simp only [← translates_apply] at h
    simpa [T] using h.trans (by simp [show translates P s f x = 0 from h0])
  · let S := {f // ∀ x ∈ Ω, ‖T f x‖ ≤ 1}
    have h := equicontinuousAt_of_integral_mul_eq (J := J) (μ := μ) (α := α)
      (fun (j : S × Fin n) x ↦ T j.1 x j.2) (fun j ↦ (hcont j.1).comp (by fun_prop))
      (fun j x t ↦ ?_) (fun j x t u hu ↦ ?_) (fun K hK ↦ ?_) p
    · refine EquicontinuousAt.equicontinuousWithinAt (Metric.equicontinuousAt_iff_right.2
        fun ε hε ↦ (Metric.equicontinuousAt_iff_right.1 h ε hε).mono fun x hx f ↦ ?_) Ω
      exact (dist_pi_lt_iff hε).2 fun i ↦ hx (f, i)
    · have hcomm y : x * y * s j.2 = x * s j.2 * y := by
        rw [mul_assoc, mul_assoc, Subgroup.mem_center_iff.1 (hA (s j.2).property) y]
      simpa only [T, translates_apply, hcomm] using hα _ j.1.val.property (x * s j.2) t
    · simpa [T, translates_apply] using
        apply_mul_mul_of_mem (hP j.1.val.property) (one_mem Γ) (x * s j.2) t hu
    · obtain ⟨M, hM⟩ := exists_forall_norm_translates_le hcov hT hK
      exact ⟨M, fun j x hx ↦ (norm_le_pi_norm _ j.2).trans (hM _ j.1.property x hx)⟩

include C in
/-- **Finiteness of the space of automorphic forms of a fixed type, for a compact quotient.** Let
`K` be the maximal compact subgroup of the real reductive group `G`, and let `A` be a connected
central subgroup of `G`. Suppose that the quotient of `G × D` by `Γ` and `A` is compact. Then the
automorphic forms of level `J`, killed by an ideal of finite codimension in the centre of the
enveloping algebra, and of a given finite-dimensional type under `K` form a finite-dimensional
space. No condition on the behaviour of the forms under `A` is needed. -/
theorem finiteDimensional_automorphicFormsOfType_of_compactSpace {Γ : Subgroup (G × D)}
    {K : Subgroup G} (hK : C.fixedSubgroup = K) {A : Subgroup G} (hA : A ≤ Subgroup.center G)
    (hAc : IsPreconnected (A : Set G))
    [CompactSpace (MulAction.orbitRel.Quotient ↥(Γ ⊔ A.prod ⊥) (G × D))]
    {height : G × D → ℝ} (h : ∀ x, 1 ≤ height x) (J : OpenSubgroup D)
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ K W) :
    FiniteDimensional ℂ (automorphicFormsOfType I Γ K h J.toSubgroup 𝔞 σ) := by
  subst hK
  have hP := fun f (hf : f ∈ automorphicFormsOfType I Γ C.fixedSubgroup h J.toSubgroup 𝔞 σ) ↦
    mem_automorphicFormsOfType.1 hf
  exact finiteDimensional_of_isUniformlyGFiniteOn_of_compactSpace C hA
    (fun f hf ↦ mem_leftInvariantLevel_iff.2 ⟨(hP f hf).1.left, (hP f hf).2.1⟩)
    (Representation.isUniformlyGFiniteOn_isotypicComponent.mono fun f hf ↦ (hP f hf).2.2.2)
    (isUniformlyGFiniteOn_of_le_center_of_isPreconnected h𝔞 hA hAc fun f hf ↦ (hP f hf).2.2.1) h𝔞
    fun f hf ↦ (hP f hf).2.2.1

end TauCeti.adelicSmoothFunctions
