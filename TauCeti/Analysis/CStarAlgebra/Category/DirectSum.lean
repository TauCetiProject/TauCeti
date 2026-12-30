/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Biproduct
import TauCeti.Analysis.CStarAlgebra.Category.Order
import TauCeti.CategoryTheory.Dagger.Isometry

/-!
# Direct sums of arbitrary families in C⋆-categories

An infinite family of objects of a C⋆-category need not have a biproduct: an unbounded family of
arrows out of the summands does not extend to their sum. A *direct sum* of a family `X j`, indexed
by any type, is an object `S` with arrows `ι j : X j ⟶ S` such that arrows `f : S ⟶ Y` correspond to
the families `g j : X j ⟶ Y` for which the finite partial sums of `∑ j, g_j g_j†` are bounded in
norm, and `‖f‖ ^ 2` is the least upper bound of the norms of these partial sums. It follows that the
`ι j` are isometries with mutually orthogonal ranges.

By taking adjoints one gets the description of arrows into `S`: they are the families
`g j : Y ⟶ X j` for which the finite partial sums of `∑ j, g_j† g_j` are bounded in norm.

## Main declarations

* `TauCeti.CStarCategory.IsDirectSum`: a family of arrows `X j ⟶ S` exhibits `S` as a direct sum.
* `TauCeti.CStarCategory.IsDirectSum.comp_dagger_self` and
  `TauCeti.CStarCategory.IsDirectSum.comp_dagger_of_ne`: the inclusions of a direct sum are
  isometries with mutually orthogonal ranges.
* `TauCeti.CStarCategory.IsDirectSum.exists_comp_eq_iff` and
  `TauCeti.CStarCategory.IsDirectSum.exists_comp_dagger_eq_iff`: which families are the components
  of an arrow out of `S`, and of an arrow into `S`.
* `TauCeti.CStarCategory.IsDirectSum.norm_le_iff`: the norm of an arrow out of `S` in terms of its
  components.
* `TauCeti.CStarCategory.IsDirectSum.existsUnique_isUnitary`: direct sums are unique up to a unique
  unitary compatible with the inclusions.
* `TauCeti.CStarCategory.isDirectSum_iff_isOrthogonalSum`: direct sums of finite families are the
  orthogonal sums `TauCeti.IsOrthogonalSum`.
* `TauCeti.CStarCategory.HasDirectSums`: all families indexed by types in a universe have direct
  sums. Such a C⋆-category has finite orthogonal sums.

## References

* P. Ghez, R. Lima, J. E. Roberts, *W⋆-categories*, Pacific J. Math. 120 (1985), 79–109.
* T. Fritz, B. Westerbaan, *The universal property of infinite direct sums in C⋆-categories and
  W⋆-categories*, arXiv:1907.04714. The definition is their Definition 4.2, in the form (b) of
  Theorem 5.1, and the proof that the inclusions are isometries with orthogonal ranges is theirs.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti.CStarCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {J : Type*} {X : J → C} {S Y : C} {ι : ∀ j, X j ⟶ S}

/-- Arrows `ι j : X j ⟶ S` exhibit `S` as a *direct sum* of the family `X`, indexed by any type,
when they are contractions, they are jointly epimorphic, and every family `g j : X j ⟶ Y` for which
the finite partial sums of `∑ j, g_j g_j†` are bounded in norm by `c ^ 2` extends to an arrow
`S ⟶ Y` of norm at most `c`. In categorical notation `g_j g_j†` is `dagger (g j) ≫ g j`.

The `ι j` are then isometries with mutually orthogonal ranges, by
`TauCeti.CStarCategory.IsDirectSum.comp_dagger_self` and
`TauCeti.CStarCategory.IsDirectSum.comp_dagger_of_ne`. -/
structure IsDirectSum (ι : ∀ j, X j ⟶ S) : Prop where
  /-- Each inclusion is a contraction. -/
  norm_le_one (j : J) : ‖ι j‖ ≤ 1
  /-- The inclusions are jointly epimorphic. -/
  hom_ext {Y : C} {f g : S ⟶ Y} (h : ∀ j, ι j ≫ f = ι j ≫ g) : f = g
  /-- A family with bounded partial sums extends to an arrow out of the direct sum. -/
  exists_norm_le {Y : C} (g : ∀ j, X j ⟶ Y) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : Finset J, ‖∑ j ∈ s, dagger (g j) ≫ g j‖ ≤ c ^ 2) :
    ∃ f : S ⟶ Y, ‖f‖ ≤ c ∧ ∀ j, ι j ≫ f = g j

/-- For isometries `ι j` with orthogonal ranges, `‖∑ j, ι_j g_j†‖ ^ 2 = ‖∑ j, g_j g_j†‖`. -/
private theorem norm_sum_dagger_comp_sq (h₁ : ∀ j, ι j ≫ dagger (ι j) = 𝟙 (X j))
    (h₂ : Pairwise fun j k ↦ ι j ≫ dagger (ι k) = 0) (g : ∀ j, X j ⟶ Y) (s : Finset J) :
    ‖∑ j ∈ s, dagger (g j) ≫ ι j‖ ^ 2 = ‖∑ j ∈ s, dagger (g j) ≫ g j‖ := by
  rw [← norm_self_comp_dagger, sum_comp_dagger_sum_of_pairwise fun j _ k _ hjk ↦ by
    beta_reduce
    rw [dagger_comp, Category.assoc, reassoc_of% h₂ hjk, zero_comp, comp_zero]]
  simp only [comp_comp_dagger_comp_of_isometry (h₁ _), dagger_dagger]

namespace IsDirectSum

open Classical in
/-- The adjoint of an inclusion is the projection to the summand: the arrow out of the direct sum
whose components are the identity and `0`. -/
private theorem comp_dagger (hι : IsDirectSum ι) (j k : J) :
    ι j ≫ dagger (ι k) = if h : j = k then eqToHom (congrArg X h) else 0 := by
  obtain ⟨p, hp, hιp⟩ := hι.exists_norm_le
    (fun j ↦ if h : j = k then eqToHom (congrArg X h) else 0) zero_le_one fun s ↦ by
      by_cases hk : k ∈ s
      · rw [Finset.sum_eq_single_of_mem k hk fun j _ hj ↦ by simp [hj]]
        simpa using norm_id_le_one (X k)
      · rw [Finset.sum_eq_zero fun j hj ↦ by simp [ne_of_mem_of_not_mem hj hk]]
        simp
  rw [dagger_eq_of_comp_eq_id (by simpa using hιp k) (hι.norm_le_one k) hp, hιp]

/-- The inclusions of a direct sum are isometries. -/
@[reassoc]
theorem comp_dagger_self (hι : IsDirectSum ι) (j : J) : ι j ≫ dagger (ι j) = 𝟙 (X j) := by
  simp [hι.comp_dagger]

/-- Distinct inclusions of a direct sum have orthogonal ranges. -/
@[reassoc]
theorem comp_dagger_of_ne (hι : IsDirectSum ι) {j k : J} (h : j ≠ k) :
    ι j ≫ dagger (ι k) = 0 := by
  simp [hι.comp_dagger, h]

omit [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C] in
/-- An arrow into a direct sum is determined by its components. -/
theorem hom_ext_dagger (hι : IsDirectSum ι) {f g : Y ⟶ S}
    (h : ∀ j, f ≫ dagger (ι j) = g ≫ dagger (ι j)) : f = g := by
  rw [← dagger_dagger f, ← dagger_dagger g]
  exact congrArg dagger (hι.hom_ext fun j ↦ by simpa using congrArg dagger (h j))

/-- The finite partial sums of `∑ j, ι_j ι_j†` are contractions. -/
private theorem norm_sum_dagger_comp_self_le (hι : IsDirectSum ι) (s : Finset J) :
    ‖∑ j ∈ s, dagger (ι j) ≫ ι j‖ ≤ 1 := by
  have := norm_sum_dagger_comp_sq hι.comp_dagger_self (fun _ _ ↦ hι.comp_dagger_of_ne) ι s
  nlinarith [sq_nonneg (‖∑ j ∈ s, dagger (ι j) ≫ ι j‖ - 1)]

/-- The norm of an arrow `f` out of a direct sum with components `f_j`: `‖f‖ ^ 2` is the least upper
bound of the norms of the finite partial sums of `∑ j, f_j f_j†`. -/
theorem norm_le_iff (hι : IsDirectSum ι) (f : S ⟶ Y) {c : ℝ} (hc : 0 ≤ c) :
    ‖f‖ ≤ c ↔ ∀ s : Finset J, ‖∑ j ∈ s, dagger (ι j ≫ f) ≫ ι j ≫ f‖ ≤ c ^ 2 := by
  refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · rw [← norm_sum_dagger_comp_sq hι.comp_dagger_self fun _ _ ↦ hι.comp_dagger_of_ne]
    simp only [dagger_comp, Category.assoc, ← Preadditive.comp_sum]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_comp_le _ _).trans ?_) 2
    rw [norm_dagger]
    exact (mul_le_of_le_one_right (norm_nonneg f) (hι.norm_sum_dagger_comp_self_le s)).trans h
  · obtain ⟨f', hf', h'⟩ := hι.exists_norm_le (fun j ↦ ι j ≫ f) hc h
    rwa [← hι.hom_ext h']

/-- **The bounded row criterion.** Arrows `g j : X j ⟶ Y` are the components of an arrow out of the
direct sum exactly when the finite partial sums of `∑ j, g_j g_j†` are bounded in norm. -/
theorem exists_comp_eq_iff (hι : IsDirectSum ι) (g : ∀ j, X j ⟶ Y) :
    (∃ f : S ⟶ Y, ∀ j, ι j ≫ f = g j) ↔
      BddAbove (Set.range fun s : Finset J ↦ ‖∑ j ∈ s, dagger (g j) ≫ g j‖) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨‖f‖ ^ 2, Set.forall_mem_range.2 fun s ↦ ?_⟩
    simpa only [hf] using (hι.norm_le_iff f (norm_nonneg f)).1 le_rfl s
  · rintro ⟨M, hM⟩
    obtain ⟨f, -, hf⟩ := hι.exists_norm_le g (Real.sqrt_nonneg M) fun s ↦ by
      have h := hM ⟨s, rfl⟩
      rwa [Real.sq_sqrt ((norm_nonneg _).trans h)]
    exact ⟨f, hf⟩

/-- **The bounded column criterion.** Arrows `g j : Y ⟶ X j` are the components of an arrow into the
direct sum exactly when the finite partial sums of `∑ j, g_j† g_j` are bounded in norm. -/
theorem exists_comp_dagger_eq_iff (hι : IsDirectSum ι) (g : ∀ j, Y ⟶ X j) :
    (∃ f : Y ⟶ S, ∀ j, f ≫ dagger (ι j) = g j) ↔
      BddAbove (Set.range fun s : Finset J ↦ ‖∑ j ∈ s, g j ≫ dagger (g j)‖) := by
  have := hι.exists_comp_eq_iff fun j ↦ dagger (g j)
  simp only [dagger_dagger] at this
  rw [← this]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨dagger f, fun j ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨dagger f, fun j ↦ ?_⟩⟩
  · simpa using congrArg dagger (hf j)
  · simpa using congrArg dagger (hf j)

/-- Composing the inclusions of a direct sum with a unitary gives a direct sum. -/
theorem comp_isUnitary (hι : IsDirectSum ι) {S' : C} {u : S ⟶ S'} (hu : IsUnitary u) :
    IsDirectSum fun j ↦ ι j ≫ u where
  norm_le_one j := (hu.norm_comp_right (ι j)).trans_le (hι.norm_le_one j)
  hom_ext {Y f g} h := by
    have := hu.isIso
    exact (cancel_epi u).1 (hι.hom_ext fun j ↦ by simpa using h j)
  exists_norm_le g c hc h := by
    obtain ⟨f, hf, hfg⟩ := hι.exists_norm_le g hc h
    refine ⟨dagger u ≫ f, by rwa [hu.dagger.norm_comp_left], fun j ↦ ?_⟩
    rw [Category.assoc, hu.hom_dagger_id_assoc, hfg]

omit [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C] in
/-- Reindexing a direct sum along an equivalence gives a direct sum. -/
theorem comp_equiv (hι : IsDirectSum ι) {K : Type*} (e : K ≃ J) :
    IsDirectSum fun k ↦ ι (e k) where
  norm_le_one k := hι.norm_le_one (e k)
  hom_ext h := hι.hom_ext (e.forall_congr_right.1 h)
  exists_norm_le {Y} g c hc h := by
    obtain ⟨g, rfl⟩ := (e.piCongrLeft fun j ↦ (X j ⟶ Y)).symm.surjective g
    obtain ⟨f, hf, hfg⟩ := hι.exists_norm_le g hc fun s ↦ by
      obtain ⟨t, rfl⟩ := (Equiv.finsetCongr e).surjective s
      simpa using h t
    exact ⟨f, hf, fun k ↦ hfg (e k)⟩

/-- **Uniqueness of direct sums.** Two direct sums of a family are related by a unique unitary
compatible with the inclusions. -/
theorem existsUnique_isUnitary (hι : IsDirectSum ι) {S' : C} {ι' : ∀ j, X j ⟶ S'}
    (hι' : IsDirectSum ι') : ∃! u : S ⟶ S', IsUnitary u ∧ ∀ j, ι j ≫ u = ι' j := by
  obtain ⟨u, hu1, hu⟩ := hι.exists_norm_le ι' zero_le_one fun s ↦ by
    simpa using hι'.norm_sum_dagger_comp_self_le s
  obtain ⟨v, hv1, hv⟩ := hι'.exists_norm_le ι zero_le_one fun s ↦ by
    simpa using hι.norm_sum_dagger_comp_self_le s
  have huv : u ≫ v = 𝟙 S := hι.hom_ext fun j ↦ by rw [reassoc_of% hu j, hv, Category.comp_id]
  have hvu : v ≫ u = 𝟙 S' := hι'.hom_ext fun j ↦ by rw [reassoc_of% hv j, hu, Category.comp_id]
  obtain rfl := dagger_eq_of_comp_eq_id huv hu1 hv1
  exact ⟨u, ⟨(isUnitary_iff u).2 ⟨huv, hvu⟩, hu⟩,
    fun w hw ↦ hι.hom_ext fun j ↦ (hw.2 j).trans (hu j).symm⟩

end IsDirectSum

/-- A finite family of arrows exhibits a direct sum exactly when it exhibits an orthogonal sum: the
arrows are isometries with orthogonal ranges and their range projections sum to the identity. -/
theorem isDirectSum_iff_isOrthogonalSum [Fintype J] : IsDirectSum ι ↔ IsOrthogonalSum ι := by
  refine ⟨fun h ↦ ⟨h.comp_dagger_self, h.comp_dagger_of_ne, h.hom_ext fun j ↦ ?_⟩,
    fun h ↦ ⟨fun j ↦ ?_, fun {Y f g} hfg ↦ ?_,
      fun {Y} g c hc hg ↦ ⟨∑ j, dagger (ι j) ≫ g j, ?_, fun j ↦ ?_⟩⟩⟩
  · rw [comp_sum_dagger_comp_eq_self h.comp_dagger_self (fun _ _ ↦ h.comp_dagger_of_ne),
      Category.comp_id]
  · simpa using
      (norm_comp_of_comp_dagger_id (h.comp_dagger_self j) (𝟙 _)).trans_le (norm_id_le_one (X j))
  · rw [← Category.id_comp f, ← Category.id_comp g, ← h.sum_dagger_comp]
    simp only [Preadditive.sum_comp, Category.assoc, hfg]
  · rw [← norm_dagger, dagger_sum]
    simp only [dagger_comp, dagger_dagger]
    refine (sq_le_sq₀ (norm_nonneg _) hc).1 ?_
    rw [norm_sum_dagger_comp_sq h.comp_dagger_self fun _ _ ↦ h.comp_dagger_of_ne]
    exact hg _
  · classical
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [h.comp_dagger_self_assoc]
    · intro k _ hk
      rw [h.comp_dagger_of_ne_assoc hk.symm, zero_comp]
    · simp

variable (C) in
/-- A C⋆-category *has direct sums* of families indexed by types in `Type w` when every such family
of its objects has a direct sum. -/
class HasDirectSums : Prop where
  /-- Every family indexed by a type in `Type w` has a direct sum. -/
  exists_isDirectSum {J : Type w} (X : J → C) : ∃ (S : C) (ι : ∀ j, X j ⟶ S), IsDirectSum ι

/-- A C⋆-category with direct sums has finite orthogonal sums. This is not an instance, because the
universe of the index types does not occur in the conclusion. -/
theorem HasDirectSums.hasFiniteOrthogonalBiproducts [HasDirectSums.{w} C] :
    HasFiniteOrthogonalBiproducts C where
  out n F := by
    obtain ⟨S, ι, hι⟩ := exists_isDirectSum fun j : ULift.{w} (Fin n) ↦ F j.down
    have h := isDirectSum_iff_isOrthogonalSum.1 (hι.comp_equiv Equiv.ulift.symm)
    exact ⟨⟨⟨h.bicone, h.isBilimitBicone⟩, h.isOrthogonal_bicone⟩⟩

end TauCeti.CStarCategory
