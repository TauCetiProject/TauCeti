/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Compact
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Restriction
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# Top local homology of a compact set with local coefficients is detected at points

Let `M` be a Hausdorff space modelled on a real normed space `E` of finite dimension `n`, that is,
a topological `n`-manifold without boundary, let `L` be a local coefficient system of modules on
`M`, which need not be constant, and let `A ⊆ M` be compact. This file proves Hatcher's
Lemma 3.27(a) with coefficients in `L`:

* a class of `Hₙ(M, M ∖ A; L)` is determined by its restrictions to the local homology groups
  `Hₙ(M, M ∖ {x}; L)` at the points `x ∈ A`
  (`TauCeti.LocalCoefficientSystem.eq_zero_of_forall_twistedHomologyComplRestriction_eq_zero`,
  `TauCeti.LocalCoefficientSystem.twistedLocalHomology_ext_of_isCompact`);
* a family of local classes `αₓ ∈ Hₙ(M, M ∖ {x}; L)`, `x ∈ A`, that is locally the family of
  restrictions of a single class is the family of restrictions of exactly one class of
  `Hₙ(M, M ∖ A; L)`
  (`TauCeti.LocalCoefficientSystem.exists_twistedHomologyComplRestriction_eq_of_isCompact`,
  `TauCeti.LocalCoefficientSystem.existsUnique_twistedHomologyComplRestriction_eq_of_isCompact`).

For constant module coefficients these are
`TauCeti.eq_zero_of_forall_localHomologyRestriction_eq_zero` and
`TauCeti.existsUnique_localHomologyRestriction_eq_of_isCompact`. With coefficients in the
orientation local system of a manifold that need not be orientable, they construct the twisted
fundamental class from its local images and characterize it by them. As for the vanishing above
the dimension (`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCompact`),
the coefficient modules lie in the universe of `M`.

## The proofs

On a chart ball `U` about a point `x`, straight lines to the centre identify `L` with the constant
system at its fibre `L_x` (`TauCeti.LocalCoefficientSystem.pullbackIsoConstantOfHomotopy`). For a
compact `B ⊆ U` this identifies `Hₙ(M, M ∖ B; L)` with local homology with coefficients in `L_x`
(`TopPair.twistedHomologyComplIsoOfRestrictIso`, `TopPair.twistedHomologyConstantIso`),
compatibly with the restrictions to the points of `B`
(`twistedHomologyComplRestriction_comp_twistedHomologyComplIsoOfRestrictIso_hom`,
`twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom`), so detection at points
along `B` is the constant-coefficient statement. A compact set is a finite union of compact
pieces, each in a chart ball (`TauCeti.mayerVietoris_induction_isCompact`). Detection passes from
compact `S` and `T` to `S ∪ T` by the Mayer–Vietoris sequence of the pairs `(M, M ∖ S)` and
`(M, M ∖ T)` (`TauCeti.LocalCoefficientSystem.twistedLocalHomology_hom_ext_of_union`), because
`Hₙ₊₁(M, M ∖ (S ∩ T); L)` vanishes. Existence runs along the same sequence: classes along compact
`S` and `T` restricting to the given family agree on `S ∩ T` by detection, so they glue
(`TauCeti.LocalCoefficientSystem.exists_twistedHomologyComplRestriction_union_eq`).

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, Lemma 3.27 and its proof, and Section 3.H
  (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module Set Topology

universe u

namespace TauCeti.LocalCoefficientSystem

variable {M : Type u} [TopologicalSpace M] [T2Space M] {R : Type u} [Ring R]
  (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of M)) {n : ℕ}

omit [T2Space M] in
/-- In module coefficients, a class along `S ∪ T` restricting to zero on `S` and on `T` vanishes,
under the hypotheses of `TauCeti.LocalCoefficientSystem.twistedLocalHomology_hom_ext_of_union`. -/
private lemma eq_zero_of_union {S T : Set M} (hS : IsClosed S) (hT : IsClosed T) {k : ℕ}
    (h : IsZero (L.twistedLocalHomology (S ∩ T) (k + 1))) (α : L.twistedLocalHomology (S ∪ T) k)
    (hαS : L.twistedHomologyComplRestriction subset_union_left k α = 0)
    (hαT : L.twistedHomologyComplRestriction subset_union_right k α = 0) : α = 0 := by
  have := twistedLocalHomology_hom_ext_of_union L (X := TopCat.of M) hS hT h
    (f := ModuleCat.ofHom (LinearMap.toSpanSingleton R (L.twistedLocalHomology (S ∪ T) k) α))
    (g := 0) ?_ ?_
  · exact (LinearMap.toSpanSingleton_eq_zero_iff R _).1 congr(ModuleCat.Hom.hom $this)
  all_goals
    ext1
    rw [zero_comp]
    refine (LinearMap.comp_toSpanSingleton _ _).trans
      ((LinearMap.toSpanSingleton_eq_zero_iff R _).2 ?_)
  exacts [hαS, hαT]

section SameUniverse

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

/-- **Detection at points along a compact subset of a chart ball.** Let `U = chartBall φ x ε` be
a chart ball about `x`, for an open partial homeomorphism `φ` of `M` into `E` whose source
contains `x` and whose target contains the ball of radius `ε` about `φ x`. For compact `B ⊆ U`,
a class of `Hₙ(M, M ∖ B; L)` whose restriction to every point of `B` vanishes is zero: on `U` the
system `L` is constant, and this is the statement for local homology with constant coefficients
in the fibre of `L` over `x`. -/
private lemma eq_zero_of_subset_chartBall (hn : finrank ℝ E = n) (φ : OpenPartialHomeomorph M E)
    {x : M} (hx : x ∈ φ.source) {ε : ℝ} (hε : ball (φ x) ε ⊆ φ.target) {B : Set M}
    (hB : IsCompact B) (hBU : B ⊆ φ.chartBall x ε) (α : L.twistedLocalHomology B n)
    (hα : ∀ y (hy : y ∈ B), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n α = 0) :
    α = 0 := by
  let N := L.obj (FundamentalGroupoid.mk (X := TopCat.of M) x)
  -- On the chart ball, `L` is the constant system at its fibre over `x`.
  let e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of (φ.chartBall x ε), TopCat.of M))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of (φ.chartBall x ε), TopCat.of M))).obj
          ((constantFunctor (TopCat.of M)).obj N) :=
    pullbackIsoConstantOfHomotopy (φ.chartBallHomotopy hx hε (g := ⟨Subtype.val,
      continuous_subtypeVal⟩) fun z ↦ z.property) L ≪≫ (pullbackConstantIso _ N).symm
  have hBc : closure B ⊆ φ.chartBall x ε := hB.isClosed.closure_eq.symm ▸ hBU
  let Φ := TopPair.twistedHomologyComplIsoOfRestrictIso (φ.isOpen_chartBall x ε) hBc e n ≪≫
    (TopPair.ofSubset (Bᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N n
  -- The image of `α` in local homology with coefficients in `N` restricts to zero at every point.
  have key : Φ.hom α = 0 := eq_zero_of_forall_localHomologyRestriction_eq_zero N hn hB _
    fun y hy ↦ by
      have hc := twistedHomologyComplRestriction_comp_twistedHomologyComplIsoOfRestrictIso_hom
        (φ.isOpen_chartBall x ε) hBc (singleton_subset_iff.2 hy) e n
      have hcon := twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom
        (X := TopCat.of M) N (singleton_subset_iff.2 hy) n
      have hfac := (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hc).trans <|
        (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) hcon
      have h := congrArg (fun f ↦ f α) hfac
      simp only [ConcreteCategory.comp_apply, hα y hy, map_zero] at h
      rw [localHomologyRestriction_def]
      exact h.symm
  simpa using congrArg Φ.inv key

end SameUniverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

/-- **A twisted local homology class of a compact set is detected at its points.** Let `M` be a
Hausdorff space modelled on a real normed space of finite dimension `n`, `L` a local coefficient
system of modules on `M` and `A ⊆ M` compact. A class of `Hₙ(M, M ∖ A; L)` whose restriction to
`Hₙ(M, M ∖ {x}; L)` vanishes for every `x ∈ A` is zero. -/
theorem eq_zero_of_forall_twistedHomologyComplRestriction_eq_zero (hn : finrank ℝ E = n)
    {A : Set M} (hA : IsCompact A) (α : L.twistedLocalHomology A n)
    (hα : ∀ x (hx : x ∈ A), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n α = 0) :
    α = 0 := by
  -- Replace the model space by one of the same dimension in the universe of `M`.
  let F := ULift.{u} (Fin n) → ℝ
  let _ : ChartedSpace F M := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := E) M (by simp [F, hn])
  -- Induct over the compact set along the Mayer–Vietoris sequence. The degree carried by the
  -- induction is not used: the vanishing of `Hₙ₊₁` along the compact intersections that the
  -- union step needs is already known.
  refine mayerVietoris_induction_isCompact (n := n)
    (P := fun S _ ↦ IsCompact S → ∀ α : L.twistedLocalHomology S n,
      (∀ x (hx : x ∈ S), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n α = 0) →
        α = 0)
    (fun _ _ _ α _ ↦
      (ModuleCat.subsingleton_of_isZero (isZero_twistedHomology_ofSubset_compl_empty L n)).elim
        α 0)
    (fun S T hS hT _ _ hPS hPT _ hST α hα ↦ ?_) (fun x ↦ ?_) hA (lt_add_one n) hA α hα
  · have hSc := hST.of_isClosed_subset hS subset_union_left
    have hTc := hST.of_isClosed_subset hT subset_union_right
    refine eq_zero_of_union L hS hT (isZero_twistedHomology_ofSubset_compl_of_isCompact L hn
      (hSc.inter_right hT) (lt_add_one n)) α ?_ ?_
    · refine hPS hSc _ fun x hx ↦ ?_
      rw [twistedHomologyComplRestriction_comp_apply]
      exact hα x (Or.inl hx)
    · refine hPT hTc _ fun x hx ↦ ?_
      rw [twistedHomologyComplRestriction_comp_apply]
      exact hα x (Or.inr hx)
  · obtain ⟨ε, hε₀, hε⟩ := isOpen_iff.1 (chartAt F x).open_target _ (mem_chart_target F x)
    exact ⟨_, ((chartAt F x).isOpen_chartBall x ε).mem_nhds
      ((chartAt F x).mem_chartBall_self (mem_chart_source F x) hε₀),
      fun B hBU hB _ _ _ α hα ↦ eq_zero_of_subset_chartBall L (E := F) (by simp [F]) _
        (mem_chart_source F x) hε hB hBU α hα⟩

/-- **Uniqueness of twisted local homology classes of a compact set.** Let `M` be a Hausdorff
space modelled on a real normed space of finite dimension `n`, `L` a local coefficient system of
modules on `M` and `A ⊆ M` compact. Two classes of `Hₙ(M, M ∖ A; L)` with the same restrictions to
`Hₙ(M, M ∖ {x}; L)` for every `x ∈ A` are equal. This is the uniqueness part of Hatcher's
Lemma 3.27(a) with twisted coefficients. -/
theorem twistedLocalHomology_ext_of_isCompact (hn : finrank ℝ E = n) {A : Set M}
    (hA : IsCompact A) {α β : L.twistedLocalHomology A n}
    (h : ∀ x (hx : x ∈ A), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n α =
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n β) :
    α = β :=
  sub_eq_zero.1 (eq_zero_of_forall_twistedHomologyComplRestriction_eq_zero L hn hA _
    fun x hx ↦ by rw [map_sub, h x hx, sub_self])

/-- A class of `Hₙ(M, M ∖ S; L)` restricting to `α x` at every point `x` of `S`. -/
private def Glues (α : ∀ x : M, L.twistedLocalHomology {x} n) (S : Set M) : Prop :=
  ∃ γ : L.twistedLocalHomology S n,
    ∀ x (hx : x ∈ S), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ = α x

/-- **The gluing step.** Classes along compact sets `S` and `T` restricting to the same family
glue to a class along `S ∪ T`: they agree on `S ∩ T` by uniqueness. -/
private lemma Glues.union (hn : finrank ℝ E = n) {α : ∀ x : M, L.twistedLocalHomology {x} n}
    {S T : Set M} (hS : IsCompact S) (hT : IsCompact T) (hαS : Glues L α S)
    (hαT : Glues L α T) : Glues L α (S ∪ T) := by
  obtain ⟨γS, hγS⟩ := hαS
  obtain ⟨γT, hγT⟩ := hαT
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_twistedHomologyComplRestriction_union_eq L (X := TopCat.of M)
    hS.isClosed hT.isClosed γS γT
    (twistedLocalHomology_ext_of_isCompact L hn (hS.inter_right hT.isClosed) fun x hx ↦ by
      rw [twistedHomologyComplRestriction_comp_apply, twistedHomologyComplRestriction_comp_apply,
        hγS x hx.1, hγT x hx.2])
  refine ⟨γ, fun x hx ↦ ?_⟩
  rcases hx with hx | hx
  · rw [← hγS x hx, ← hγ₁, twistedHomologyComplRestriction_comp_apply]
  · rw [← hγT x hx, ← hγ₂, twistedHomologyComplRestriction_comp_apply]

/-- **Existence of twisted local homology classes of a compact set.** Let `M` be a Hausdorff
space modelled on a real normed space of finite dimension `n`, `L` a local coefficient system of
modules on `M` and `A ⊆ M` compact, and let `α x ∈ Hₙ(M, M ∖ {x}; L)` be local classes that are
locally restrictions of a single class: every `x ∈ A` has a neighbourhood `U` within `A` and a
class of `Hₙ(M, M ∖ U; L)` restricting to `α y` at each point `y ∈ U ∩ A`. Then some class of
`Hₙ(M, M ∖ A; L)` restricts to `α x` at every `x ∈ A`. This is the existence part of Hatcher's
Lemma 3.27(a) with twisted coefficients. -/
theorem exists_twistedHomologyComplRestriction_eq_of_isCompact (hn : finrank ℝ E = n)
    {A : Set M} (hA : IsCompact A) (α : ∀ x : M, L.twistedLocalHomology {x} n)
    (hα : ∀ x ∈ A, ∃ U ∈ 𝓝[A] x, ∃ β : L.twistedLocalHomology U n, ∀ y (hy : y ∈ U), y ∈ A →
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n β = α y) :
    ∃ γ : L.twistedLocalHomology A n,
      ∀ x (hx : x ∈ A), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ =
        α x := by
  have := ChartedSpace.locallyCompactSpace E M
  -- Induct over `A`: the part of `A` in `t` lies in a compact `K ⊆ A` along which the family glues.
  obtain ⟨K, _, hAK, hKA, hglue⟩ : ∃ K, IsCompact K ∧ A ∩ A ⊆ K ∧ K ⊆ A ∧ Glues L α K := by
    refine hA.induction_on (p := fun t ↦ ∃ K, IsCompact K ∧ t ∩ A ⊆ K ∧ K ⊆ A ∧ Glues L α K)
      ⟨∅, isCompact_empty, by simp, empty_subset _, 0, fun x hx ↦ hx.elim⟩
      (fun s t hst ⟨K, hKc, htK, hKA, hK⟩ ↦
        ⟨K, hKc, (inter_subset_inter_left _ hst).trans htK, hKA, hK⟩)
      (fun s t ⟨K, hKc, hsK, hKA, hK⟩ ⟨K', hK'c, htK', hK'A, hK'⟩ ↦
        ⟨K ∪ K', hKc.union hK'c, union_inter_distrib_right s t A ▸ union_subset_union hsK htK',
          union_subset hKA hK'A, hK.union L hn hKc hK'c hK'⟩) fun x hx ↦ ?_
    obtain ⟨U, hU, β, hβ⟩ := hα x hx
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    obtain ⟨K, hK, hKV, hKc⟩ := local_compact_nhds hV
    have hAK : A ∩ K ⊆ U := fun y hy ↦ hVU ⟨hKV hy.2, hy.1⟩
    refine ⟨K, mem_nhdsWithin_of_mem_nhds hK, A ∩ K, hA.inter_right hKc.isClosed,
      fun y hy ↦ ⟨hy.2, hy.1⟩, inter_subset_left, L.twistedHomologyComplRestriction hAK n β,
      fun y hy ↦ ?_⟩
    rw [twistedHomologyComplRestriction_comp_apply]
    exact hβ y (hAK hy) hy.1
  rwa [subset_antisymm hKA (inter_self A ▸ hAK)] at hglue

/-- **Twisted local homology classes of a compact set are glued from local data.** Let `M` be a
Hausdorff space modelled on a real normed space of finite dimension `n`, `L` a local coefficient
system of modules on `M` and `A ⊆ M` compact, and let `α x ∈ Hₙ(M, M ∖ {x}; L)` be local classes
such that every `x ∈ A` has a neighbourhood `U` within `A` and a class of `Hₙ(M, M ∖ U; L)`
restricting to `α y` at each point `y ∈ U ∩ A`. Then exactly one class of `Hₙ(M, M ∖ A; L)`
restricts to `α x` at every `x ∈ A`. This is Hatcher's Lemma 3.27(a) with coefficients in a local
system, with the continuous section of the covering space there replaced by its defining
property: locally, the family is the family of restrictions of a single class. -/
theorem existsUnique_twistedHomologyComplRestriction_eq_of_isCompact (hn : finrank ℝ E = n)
    {A : Set M} (hA : IsCompact A) (α : ∀ x : M, L.twistedLocalHomology {x} n)
    (hα : ∀ x ∈ A, ∃ U ∈ 𝓝[A] x, ∃ β : L.twistedLocalHomology U n, ∀ y (hy : y ∈ U), y ∈ A →
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n β = α y) :
    ∃! γ : L.twistedLocalHomology A n,
      ∀ x (hx : x ∈ A), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ =
        α x := by
  obtain ⟨γ, hγ⟩ := exists_twistedHomologyComplRestriction_eq_of_isCompact L hn hA α hα
  exact ⟨γ, hγ, fun δ hδ ↦ twistedLocalHomology_ext_of_isCompact L hn hA fun x hx ↦ by
    rw [hδ x hx, hγ x hx]⟩

end TauCeti.LocalCoefficientSystem
