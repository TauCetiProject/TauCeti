/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CentralTranslation
public import TauCeti.RepresentationTheory.Automorphic.FixedType
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.Geometry.Lie.TestFunction.Basic
import TauCeti.Analysis.Normed.Module.FiniteDimension.Equicontinuous
import TauCeti.RepresentationTheory.Automorphic.ConvolutionIdentity
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Finiteness of automorphic forms when the quotient is compact

Let `G` be a real reductive group with maximal compact subgroup `K`, given by a reductive Cartan
datum, let `D` be a topological group and let `Γ` be a subgroup of `G × D`. In the application
`G` and `D` are the archimedean and the finite-adelic points of a reductive group over a number
field, and `Γ` is the group of rational points. Let `A` be a connected subgroup of the centre of
`G`, such as the split component of the centre. This file proves Harish-Chandra's finiteness theorem
when the quotient of `G × D` by `Γ` and `A` is compact: the automorphic forms of a given open level,
killed by a given ideal of finite codimension in the centre of the enveloping algebra and of a given
finite-dimensional type under `K`, form a finite-dimensional space.

By the compactness criterion of Borel and Harish-Chandra and of Mostow and Tamagawa, the hypothesis
is satisfied by the reductive groups that are anisotropic modulo their centre. For the other groups
the theorem is deeper: one first treats cusp forms, for which reduction theory replaces the
compactness of the quotient, and then uses constant terms.

## Outline of the proof

Let `P` be the space in question, for an open level `J`.

1. One test function `α` on `G` satisfies `f = f * α` for all `f ∈ P`
   (`exists_lieTestFunction_forall_mem_integral_mul_eq`).
2. There are `s₁, …, sₙ ∈ A` such that translation by any element of `A` is, on `P`, a linear
   combination of the translations by the `sᵢ`
   (`isUniformlyGFiniteOn_of_le_center_of_isPreconnected`). Let `T f` be the function with
   components `x ↦ f (x sᵢ)`. Left translation by an element of `Γ A` changes the norm of `T f` by
   a factor bounded independently of `f`.
3. Let `Ω` be a compact set that meets every orbit of `Γ A` up to right translation by `J`. By
   step 2, bounds for `T f` on `Ω` give bounds on every compact set. By step 1 and the continuity
   of left translation in `L¹(G)`, the functions `T f` bounded by `1` on `Ω` are equicontinuous
   (`equicontinuous_of_integral_mul_eq`).
4. So `P` is finite-dimensional by the theorem of Arzelà–Ascoli
   (`finiteDimensional_of_equicontinuousOn`).

The forms are not required to transform under `A` by a character, and `Γ` need not be discrete.

## Main results

* `TauCeti.adelicSmoothFunctions.finiteDimensional_of_integral_mul_eq_of_compactSpace`: steps 2 to 4
  for a space of smooth functions of one open level that is left invariant under `Γ`, uniformly
  finite under `A` and reproduced by one test function.
* `TauCeti.adelicSmoothFunctions.finiteDimensional_of_isUniformlyGFiniteOn_of_compactSpace`:
  finiteness for a space of smooth functions of one open level that is left invariant under `Γ`,
  uniformly finite under `K` and `A`, and killed by an ideal of finite codimension.
* `TauCeti.adelicSmoothFunctions.finiteDimensional_automorphicFormsOfType_of_compactSpace`:
  finiteness for automorphic forms of a fixed open level, ideal and finite-dimensional type.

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

omit [FiniteDimensional ℝ E] in
private theorem continuous_translates [ContinuousConstSMul D D] (f : P) :
    Continuous (translates P s f) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine continuous_pi fun i ↦ ?_
  simp only [translates_apply]
  exact (adelicSmoothFunctions.continuous f.val).comp (by fun_prop)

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
private theorem exists_forall_norm_translates_le [SeparatelyContinuousMul (G × D)]
    {N : Subgroup (G × D)} {Ω : Set (G × D)} (hΩ : ∀ x, ∃ δ ∈ N, δ * x ∈ interior Ω)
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
  · obtain ⟨δ, hδ, hxδ⟩ := hΩ x
    obtain ⟨M, hM₀, hM⟩ := hN _ (inv_mem hδ)
    refine ⟨(δ * ·) ⁻¹' interior Ω, mem_nhdsWithin_of_mem_nhds ?_, M, fun f hf y hy ↦ ?_⟩
    · exact (isOpen_interior.preimage (continuous_const_mul δ)).mem_nhds hxδ
    · simpa using (hM f (δ * y)).trans
        (mul_le_of_le_one_right hM₀ (hf _ (interior_subset (mem_preimage.1 hy))))

omit [LieGroup I ∞ G] [FiniteDimensional ℝ E] in
variable (J) in
/-- If the quotient of `G × D` by a subgroup `N` is compact, then some compact set `Ω` meets every
orbit up to right translation by the open subgroup `J` of `D`. The group `D` need not be locally
compact: `Ω` consists of finitely many slices over compact subsets of `G`. -/
private theorem exists_isCompact_forall_exists_mul_mem_interior [IsTopologicalGroup G]
    [LocallyCompactSpace G] [IsTopologicalGroup D] (N : Subgroup (G × D))
    [CompactSpace (MulAction.orbitRel.Quotient N (G × D))] :
    ∃ Ω : Set (G × D), IsCompact Ω ∧
      ∀ x, ∃ δ ∈ N, δ * x ∈ interior {y | ∃ u ∈ J, (y.1, y.2 * u) ∈ Ω} := by
  have : ContinuousConstSMul N (G × D) := ⟨fun δ ↦ continuous_const_smul (δ : G × D)⟩
  choose C hC hCx using fun x : G ↦ exists_compact_mem_nhds x
  let V (p : G × D) : Set (G × D) := interior (C p.1) ×ˢ ((p.2⁻¹ * ·) ⁻¹' (J : Set D))
  have hV p : IsOpen (V p) :=
    isOpen_interior.prod (J.isOpen.preimage (continuous_const_mul _))
  let q := Quotient.mk (MulAction.orbitRel N (G × D))
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ q '' V p)
    (fun p ↦ MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (hV p)) fun y _ ↦ by
      obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
      exact mem_iUnion.2 ⟨p, p, ⟨mem_interior_iff_mem_nhds.2 (hCx _), by simp⟩, rfl⟩
  refine ⟨⋃ p ∈ F, C p.1 ×ˢ {p.2}, F.isCompact_biUnion fun p _ ↦ (hC _).prod isCompact_singleton,
    fun x ↦ ?_⟩
  obtain ⟨p, hp, y, hy, hyx⟩ := mem_iUnion₂.1 (hF (mem_univ (q x)))
  obtain ⟨δ, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hyx)
  refine ⟨δ, δ.property, mem_interior.2 ⟨V p, fun z hz ↦ ?_, hV p, hy⟩⟩
  exact ⟨(p.2⁻¹ * z.2)⁻¹, J.inv_mem hz.2, mem_biUnion hp ⟨interior_subset hz.1, by simp⟩⟩

end Family

variable [IsTopologicalGroup D] (C : Lie.ReductiveCartanDatum I G)

/-- **Finiteness for a compact quotient and functions reproduced by a test function.** Let `P` be a
space of smooth functions on `G × D` that are invariant on the left under `Γ` and on the right under
an open subgroup `J` of `D`, and suppose that one test function `α` on `G` satisfies
`∫ α(y) f(x y, t) dμ(y) = f(x, t)` for all `f ∈ P`. Let `A` be a central subgroup of `G` under which
`P` is uniformly finite, and suppose that the quotient of `G × D` by `Γ` and `A` is compact. Then
`P` is finite-dimensional. -/
theorem finiteDimensional_of_integral_mul_eq_of_compactSpace {Γ : Subgroup (G × D)}
    {J : OpenSubgroup D} {A : Subgroup G} (hA : A ≤ Subgroup.center G)
    [CompactSpace (MulAction.orbitRel.Quotient ↥(Γ ⊔ A.prod ⊥) (G × D))]
    {P : Submodule ℂ (adelicSmoothFunctions I G D)} (hP : P ≤ leftInvariantLevel I Γ J.toSubgroup)
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {α : LieTestFunction I G}
    (hα : ∀ f ∈ P, ∀ x t, ∫ y, α y * f.val (x * y, t) ∂μ = f.val (x, t))
    (hPA : Representation.IsUniformlyGFiniteOn ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp A.subtype)) P) : FiniteDimensional ℂ P := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨n, s, hs⟩ := Representation.isUniformlyGFiniteOn_iff_exists_fin.1 hPA
  replace hs (a : A) : ∃ c : Fin n → ℂ, ∀ f ∈ P, ∀ x : G × D,
      f.val (x.1 * a, x.2) = ∑ i, c i * f.val (x.1 * s i, x.2) :=
    (hs a).imp fun c hc f hf x ↦ by simpa using congr($(hc f hf).val x)
  have hT (δ) (hδ : δ ∈ Γ ⊔ A.prod ⊥) := exists_norm_translates_mul_le hA
    (fun f hf ↦ (mem_leftInvariantLevel_iff.1 (hP hf)).1) hs hδ
  -- A compact set that meets every orbit of `Γ A` up to translation by `J`.
  obtain ⟨Ω, hΩ, hcov⟩ := exists_isCompact_forall_exists_mul_mem_interior J (Γ ⊔ A.prod ⊥)
  have hΩJ (f : P) {c : ℝ} (hf : ∀ x ∈ Ω, ‖translates P s f x‖ ≤ c) :
      ∀ x ∈ {y : G × D | ∃ u ∈ J, (y.1, y.2 * u) ∈ Ω}, ‖translates P s f x‖ ≤ c := by
    rintro x ⟨u, hu, hx⟩
    have h : translates P s f (x.1, x.2 * u) = translates P s f x := funext fun i ↦
      mem_rightTranslationStabilizer.1
        ((mem_level_iff.1 (mem_leftInvariantLevel_iff.1 (hP f.property)).2).2 _ hu) x.2
    exact h ▸ hf _ hx
  refine finiteDimensional_of_equicontinuousOn hΩ (translates P s)
    (fun f ↦ (continuous_translates f).continuousOn) (fun f hf ↦ ?_) fun p _ ↦ ?_
  · -- A function whose translates vanish on `Ω` vanishes everywhere.
    refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    obtain ⟨δ, hδ, hx⟩ := hcov x
    obtain ⟨M, -, hM⟩ := hT _ (inv_mem hδ)
    have h0 : translates P s f x = 0 := norm_le_zero_iff.1 <| by
      simpa [norm_le_zero_iff.1 (hΩJ f (fun y hy ↦ (norm_eq_zero.2 (hf y hy)).le) _
        (interior_subset hx))] using hM f (δ * x)
    obtain ⟨c, hc⟩ := hs 1
    have h := hc f f.property x
    simp only [← translates_apply] at h
    simpa using h.trans (by simp [h0])
  · -- The components of the functions `translates P s f` are right translates of functions in `P`.
    let F (j : {f // ∀ x ∈ Ω, ‖translates P s f x‖ ≤ 1} × Fin n) : adelicSmoothFunctions I G D :=
      rightTranslate I G D (s j.2, 1) j.1.val.val
    have hF j x : (F j).val x = translates P s j.1 x j.2 := by simp [F, translates_apply]
    have h : Equicontinuous fun j ↦ (F j).val := by
      refine equicontinuous_of_integral_mul_eq (J := J) (μ := μ) (α := α) (fun j ↦ ?_)
        (fun j x t ↦ ?_) fun K hK ↦ ?_
      · simpa [F] using rightTranslate_mem_level
          (mem_leftInvariantLevel_iff.1 (hP j.1.val.property)).2 ((s j.2 : G), 1)
      · have hcomm y : x * y * s j.2 = x * s j.2 * y := by
          rw [mul_assoc, mul_assoc, Subgroup.mem_center_iff.1 (hA (s j.2).property) y]
        simpa [F, hcomm] using hα _ j.1.val.property (x * s j.2) t
      · obtain ⟨M, hM⟩ := exists_forall_norm_translates_le hcov hT hK
        exact ⟨M, fun j x hx ↦ hF j x ▸
          (norm_le_pi_norm _ j.2).trans (hM _ (hΩJ _ j.1.property) x hx)⟩
    refine EquicontinuousAt.equicontinuousWithinAt (Metric.equicontinuousAt_iff_right.2
      fun ε hε ↦ (Metric.equicontinuousAt_iff_right.1 (h p) ε hε).mono fun x hx f ↦ ?_) Ω
    exact (dist_pi_lt_iff hε).2 fun i ↦ by simpa only [hF] using hx (f, i)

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
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  borelize G
  obtain ⟨α, -, hα⟩ :=
    exists_lieTestFunction_forall_mem_integral_mul_eq C Measure.haar hPK h𝔞 hP𝔞
  exact finiteDimensional_of_integral_mul_eq_of_compactSpace hA hP hα hPA

include C in
/-- **Finiteness of the space of automorphic forms of a fixed type, for a compact quotient.** Let
`K` be the maximal compact subgroup of the real reductive group `G`, and let `A` be a connected
central subgroup of `G`. Suppose that the quotient of `G × D` by `Γ` and `A` is compact. Then the
automorphic forms of an open level `J`, killed by an ideal of finite codimension in the centre of
the enveloping algebra, and of a given finite-dimensional type under `K` form a finite-dimensional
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
