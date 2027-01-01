/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Thomason
public import TauCeti.Topology.LocallyClosed

import TauCeti.CategoryTheory.Triangulated.Triangle.Tensor

/-!
# Balmer–Favi idempotents

Let `T` be a rigidly-compactly generated tensor triangulated category, and let `K` be the category
of its compact objects. A Thomason subset `Y` of the Balmer spectrum `Spc K` has a left idempotent
`e_Y` and a right idempotent `f_Y` in `T`. For Thomason subsets `Y₁` and `Y₂`, the object
`e_(Y₁) ⊗ f_(Y₂)` depends only on the difference `W = Y₁ \ Y₂`. It is the *Balmer–Favi idempotent*
`g_W` of `W`. The most important case is a *weakly visible* point `P`, one with `{P} = Y₁ \ Y₂`.
The object `g_{P}` isolates the part of `T` at `P`.

The calculus of these idempotents rests on two rules:

* `g_W ⊗ g_(W')` is a Balmer–Favi idempotent of `W ∩ W'`;
* `g_W = 0` if and only if `W = ∅`.

For example, `g_W` lies in the ideal `T_Y` of a Thomason subset `Y` if and only if
`g_W ⊗ f_Y = 0`. Since `f_Y` is an idempotent of the complement of `Y`, this says that `W` is
contained in `Y`. So tensoring with `g_W` does not change `g_(W')` if `W'` is contained in `W`, and
two idempotents `g` and `g'` of the same subset are isomorphic, because `g ≅ g' ⊗ g ≅ g ⊗ g' ≅ g'`.

The idempotents are only defined up to isomorphism, so they enter through a predicate, as in
`TauCeti/CategoryTheory/Triangulated/BalmerSpectrum/Thomason.lean`. The setting is also the one of
that file: a fully faithful monoidal triangle functor `i : K ⥤ T` from an essentially small rigid
category whose image generates `T` as a localizing subcategory, where the unit of `T` is compact. A
Thomason subset is an open subset of the inverse topology. So the differences of two Thomason
subsets are the locally closed subsets of the inverse topology, by
`TauCeti.isLocallyClosed_iff_exists_sdiff`.

## Main declarations

* `TauCeti.Spc.IsBalmerFaviIdempotent`: the Balmer–Favi idempotents of a subset of the spectrum;
* `TauCeti.Spc.exists_isBalmerFaviIdempotent_iff`: they exist exactly for the differences of two
  Thomason subsets;
* `TauCeti.Spc.IsBalmerFaviIdempotent.tensorObj` and
  `TauCeti.Spc.IsBalmerFaviIdempotent.isZero_iff`: the two rules;
* `TauCeti.Spc.IsBalmerFaviIdempotent.localizingSupportedOn_iff` and
  `TauCeti.Spc.IsBalmerFaviIdempotent.rightOrthogonal_localizingSupportedOn_iff`: the idempotents
  in the ideal of a Thomason subset and in its right orthogonal;
* `TauCeti.Spc.IsBalmerFaviIdempotent.nonempty_tensorObj_iso`: absorption;
* `TauCeti.Spc.IsBalmerFaviIdempotent.nonempty_iso`: uniqueness.

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), Lemma 7.4 and Corollary 7.5.
* T. Barthel, D. Heard and B. Sanders, *Stratification in tensor triangular geometry with
  applications to spectral Mackey functors*, Camb. J. Math. 11 (2023),
  [arXiv:2106.15540](https://arxiv.org/abs/2106.15540), Definition 2.7 and Remark 2.10.
-/

public section

universe v u

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated Set Topology

variable {K : Type*} [Category* K] [HasZeroObject K] [Preadditive K] [HasShift K ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [MonoidalCategory K]
  {T : Type u} [Category.{v} T] [HasZeroObject T] [Preadditive T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [MonoidalCategory T]
  (i : K ⥤ T)

/-! ### The predicate -/

/-- An object of `T` is a Balmer–Favi idempotent of the subset `W` of the Balmer spectrum of `K` if
it is isomorphic to `e_(Y₁) ⊗ f_(Y₂)` for Thomason subsets `Y₁` and `Y₂` with `W = Y₁ \ Y₂`. Here
`e_(Y₁)` is a left idempotent of the ideal `T_(Y₁)`, and `f_(Y₂)` is a right idempotent of
`T_(Y₂)`. -/
def IsBalmerFaviIdempotent (W : Set (Spc K)) : ObjectProperty T := fun G ↦
  ∃ Y₁ Y₂ : Set (Spc K), IsOpen[inverseTopology (Spc K)] Y₁ ∧ IsOpen[inverseTopology (Spc K)] Y₂ ∧
    W = Y₁ \ Y₂ ∧ ∃ E F : T, (localizingSupportedOn i Y₁).IsLeftIdempotent E ∧
      (localizingSupportedOn i Y₂).IsRightIdempotent F ∧ Nonempty (E ⊗ F ≅ G)

/-- The defining formula of `TauCeti.Spc.IsBalmerFaviIdempotent`. -/
lemma isBalmerFaviIdempotent_iff {W : Set (Spc K)} {G : T} :
    IsBalmerFaviIdempotent i W G ↔
      ∃ Y₁ Y₂ : Set (Spc K), IsOpen[inverseTopology (Spc K)] Y₁ ∧
        IsOpen[inverseTopology (Spc K)] Y₂ ∧ W = Y₁ \ Y₂ ∧
        ∃ E F : T, (localizingSupportedOn i Y₁).IsLeftIdempotent E ∧
          (localizingSupportedOn i Y₂).IsRightIdempotent F ∧ Nonempty (E ⊗ F ≅ G) := Iff.rfl

variable {i}

/-- The tensor product of the idempotents of two Thomason subsets is a Balmer–Favi idempotent of the
difference of the subsets. -/
lemma isBalmerFaviIdempotent_sdiff {Y₁ Y₂ : Set (Spc K)}
    (hY₁ : IsOpen[inverseTopology (Spc K)] Y₁) (hY₂ : IsOpen[inverseTopology (Spc K)] Y₂) {E F : T}
    (hE : (localizingSupportedOn i Y₁).IsLeftIdempotent E)
    (hF : (localizingSupportedOn i Y₂).IsRightIdempotent F) :
    IsBalmerFaviIdempotent i (Y₁ \ Y₂) (E ⊗ F) :=
  ⟨Y₁, Y₂, hY₁, hY₂, rfl, E, F, hE, hF, ⟨Iso.refl _⟩⟩

instance (W : Set (Spc K)) : (IsBalmerFaviIdempotent i W).IsClosedUnderIsomorphisms where
  of_iso := fun e ⟨Y₁, Y₂, hY₁, hY₂, hW, E, F, hE, hF, ⟨e'⟩⟩ ↦
    ⟨Y₁, Y₂, hY₁, hY₂, hW, E, F, hE, hF, ⟨e' ≪≫ e⟩⟩

/-- A subset with a Balmer–Favi idempotent is the difference of two Thomason subsets. -/
lemma IsBalmerFaviIdempotent.isLocallyClosed {W : Set (Spc K)} {G : T}
    (hG : IsBalmerFaviIdempotent i W G) : @IsLocallyClosed _ (inverseTopology (Spc K)) W := by
  obtain ⟨Y₁, Y₂, hY₁, hY₂, rfl, -⟩ := hG
  exact (@isLocallyClosed_iff_exists_sdiff _ (inverseTopology (Spc K)) _).2
    ⟨Y₁, Y₂, hY₁, hY₂, rfl⟩

section Calculus

variable [i.Monoidal]

/-- A right idempotent of the ideal of a Thomason subset is a Balmer–Favi idempotent of the
complement of the subset. -/
lemma isBalmerFaviIdempotent_compl {Y : Set (Spc K)} (hY : IsOpen[inverseTopology (Spc K)] Y)
    {F : T} (hF : (localizingSupportedOn i Y).IsRightIdempotent F) :
    IsBalmerFaviIdempotent i Yᶜ F := by
  rw [compl_eq_univ_sdiff]
  refine prop_of_iso _ (λ_ F) (isBalmerFaviIdempotent_sdiff
    (@isOpen_univ _ (inverseTopology (Spc K))) hY ?_ hF)
  rw [localizingSupportedOn_univ]
  exact isLeftIdempotent_top

variable [BraidedCategory T] [∀ X : T, (tensorLeft X).CommShift ℤ]
  [∀ X : T, (tensorLeft X).IsTriangulated] [RightRigidCategory K] [i.Full] [i.Faithful]
  [i.CommShift ℤ] [i.IsTriangulated]

/-- A left idempotent of the ideal of a Thomason subset is a Balmer–Favi idempotent of the
subset. -/
lemma isBalmerFaviIdempotent_of_isLeftIdempotent {Y : Set (Spc K)}
    (hY : IsOpen[inverseTopology (Spc K)] Y) {E : T}
    (hE : (localizingSupportedOn i Y).IsLeftIdempotent E) : IsBalmerFaviIdempotent i Y E := by
  let := BraidedCategory.ofFullyFaithful i
  obtain ⟨_, _⟩ := i.exists_commShift_isTriangulated_tensorLeft
  rw [← sdiff_empty (s := Y)]
  refine prop_of_iso _ (ρ_ E) (isBalmerFaviIdempotent_sdiff hY
    (@isOpen_empty _ (inverseTopology (Spc K))) hE ?_)
  rw [localizingSupportedOn_empty]
  exact isRightIdempotent_isZero

/-- The unit is a Balmer–Favi idempotent of the whole spectrum. -/
lemma isBalmerFaviIdempotent_univ : IsBalmerFaviIdempotent i univ (𝟙_ T) := by
  refine isBalmerFaviIdempotent_of_isLeftIdempotent (@isOpen_univ _ (inverseTopology (Spc K))) ?_
  rw [localizingSupportedOn_univ]
  exact isLeftIdempotent_top

/-- If the spectrum has at most one point, then the unit is a Balmer–Favi idempotent of it. -/
lemma isBalmerFaviIdempotent_unit_of_subsingleton [Subsingleton (Spc K)] (P : Spc K) :
    IsBalmerFaviIdempotent i {P} (𝟙_ T) := by
  rw [Subsingleton.eq_univ_of_nonempty (singleton_nonempty P)]
  exact isBalmerFaviIdempotent_univ

variable [∀ (X : T) (J : Type v), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  (hi : i.essImage.localizingClosure = ⊤)
  (h₁ : IsCompactForCoproducts (𝟙_ T)) {W W' : Set (Spc K)} {G G' : T}

include hi h₁

/-- **Vanishing of Balmer–Favi idempotents.** A Balmer–Favi idempotent of `W` is zero exactly when
`W` is empty. In particular, a Balmer–Favi idempotent of a point is not zero. -/
theorem IsBalmerFaviIdempotent.isZero_iff [HasCoproductsOfShape ℕ T]
    (hG : IsBalmerFaviIdempotent i W G) : IsZero G ↔ W = ∅ := by
  obtain ⟨Y₁, Y₂, hY₁, -, rfl, E, F, hE, hF, ⟨e⟩⟩ := hG
  rw [← e.isZero_iff, isZero_tensorObj_iff_subset i hi h₁ hY₁ hE hF, sdiff_eq_empty]

variable [HasCoproducts.{v} T] [EssentiallySmall.{v} K]

variable (i) in
omit [i.Full] [i.Faithful] [i.CommShift ℤ] [i.IsTriangulated] in
/-- **Existence of Balmer–Favi idempotents.** A subset of the spectrum has a Balmer–Favi idempotent
exactly when it is a difference of two Thomason subsets, that is, locally closed in the inverse
topology. In particular, a point has one exactly when it is weakly visible. -/
theorem exists_isBalmerFaviIdempotent_iff :
    (∃ G, IsBalmerFaviIdempotent i W G) ↔ @IsLocallyClosed _ (inverseTopology (Spc K)) W := by
  refine ⟨fun ⟨_, hG⟩ ↦ hG.isLocallyClosed, fun hW ↦ ?_⟩
  obtain ⟨Y₁, Y₂, hY₁, hY₂, rfl⟩ :=
    (@isLocallyClosed_iff_exists_sdiff _ (inverseTopology (Spc K)) _).1 hW
  obtain ⟨E, hE⟩ := exists_isLeftIdempotent_localizingSupportedOn i hi h₁ Y₁
  obtain ⟨F, hF⟩ := (exists_isLeftIdempotent_iff_exists_isRightIdempotent _).1
    (exists_isLeftIdempotent_localizingSupportedOn i hi h₁ Y₂)
  exact ⟨_, isBalmerFaviIdempotent_sdiff hY₁ hY₂ hE hF⟩

/-- **Tensor products of Balmer–Favi idempotents.** The tensor product of Balmer–Favi idempotents of
two subsets is a Balmer–Favi idempotent of their intersection. -/
theorem IsBalmerFaviIdempotent.tensorObj (hG : IsBalmerFaviIdempotent i W G)
    (hG' : IsBalmerFaviIdempotent i W' G') : IsBalmerFaviIdempotent i (W ∩ W') (G ⊗ G') := by
  obtain ⟨Y₁, Y₂, hY₁, hY₂, rfl, E, F, hE, hF, ⟨e⟩⟩ := hG
  obtain ⟨Y₁', Y₂', hY₁', hY₂', rfl, E', F', hE', hF', ⟨e'⟩⟩ := hG'
  rw [sdiff_eq, sdiff_eq, inter_inter_inter_comm, ← compl_union, ← sdiff_eq]
  let μ : (E ⊗ E') ⊗ (F ⊗ F') ≅ (E ⊗ F) ⊗ (E' ⊗ F') :=
    ⟨tensorμ E E' F F', tensorδ E E' F F', tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  exact prop_of_iso _ (μ ≪≫ (e ⊗ᵢ e')) (isBalmerFaviIdempotent_sdiff
    (@IsOpen.inter _ (inverseTopology (Spc K)) _ _ hY₁ hY₁')
    (@IsOpen.union _ _ _ (inverseTopology (Spc K)) hY₂ hY₂')
    (isLeftIdempotent_tensorObj_inter i hi h₁ hE hE')
    (isRightIdempotent_tensorObj_union i hi h₁ hY₂ hY₂' hF hF'))

/-- A Balmer–Favi idempotent of `W` lies in the localizing tensor ideal `T_Y` of a Thomason subset
`Y` exactly when `W` is contained in `Y`. -/
theorem IsBalmerFaviIdempotent.localizingSupportedOn_iff (hG : IsBalmerFaviIdempotent i W G)
    {Y : Set (Spc K)} (hY : IsOpen[inverseTopology (Spc K)] Y) :
    localizingSupportedOn i Y G ↔ W ⊆ Y := by
  have := hasCoproductsOfShape_of_small.{v} T ℕ
  have := isLocalizingTensorIdeal_rightOrthogonal_localizingSupportedOn i hi h₁ Y
  obtain ⟨F, hF⟩ := (exists_isLeftIdempotent_iff_exists_isRightIdempotent _).1
    (exists_isLeftIdempotent_localizingSupportedOn i hi h₁ Y)
  rw [hF.eq_kernel_tensorLeft]
  exact (((isBalmerFaviIdempotent_compl hY hF).tensorObj hi h₁ hG).isZero_iff hi h₁).trans
    (by rw [inter_comm, ← sdiff_eq, sdiff_eq_empty])

/-- A Balmer–Favi idempotent of `W` is right orthogonal to the localizing tensor ideal `T_Y` of a
Thomason subset `Y` exactly when `W` and `Y` are disjoint. -/
theorem IsBalmerFaviIdempotent.rightOrthogonal_localizingSupportedOn_iff
    (hG : IsBalmerFaviIdempotent i W G) {Y : Set (Spc K)}
    (hY : IsOpen[inverseTopology (Spc K)] Y) :
    (localizingSupportedOn i Y).rightOrthogonal G ↔ Disjoint W Y := by
  have := hasCoproductsOfShape_of_small.{v} T ℕ
  have := isLocalizingTensorIdeal_rightOrthogonal_localizingSupportedOn i hi h₁ Y
  obtain ⟨E, hE⟩ := exists_isLeftIdempotent_localizingSupportedOn i hi h₁ Y
  rw [hE.rightOrthogonal_eq_kernel_tensorLeft]
  exact (((isBalmerFaviIdempotent_of_isLeftIdempotent hY hE).tensorObj hi h₁ hG).isZero_iff
    hi h₁).trans (by rw [disjoint_comm, disjoint_iff_inter_eq_empty])

/-- **Absorption.** If `W'` is contained in `W`, then tensoring a Balmer–Favi idempotent of `W'`
with one of `W` does not change it. In particular `G ⊗ G ≅ G` for a Balmer–Favi idempotent `G`. -/
theorem IsBalmerFaviIdempotent.nonempty_tensorObj_iso (hG : IsBalmerFaviIdempotent i W G)
    (hG' : IsBalmerFaviIdempotent i W' G') (h : W' ⊆ W) : Nonempty (G ⊗ G' ≅ G') := by
  obtain ⟨Y₁, Y₂, hY₁, hY₂, rfl, E, F, hE, hF, ⟨e⟩⟩ := hG
  have := isLocalizingTensorIdeal_rightOrthogonal_localizingSupportedOn i hi h₁ Y₁
  have := isLocalizingTensorIdeal_rightOrthogonal_localizingSupportedOn i hi h₁ Y₂
  obtain ⟨hW₁, hW₂⟩ := subset_sdiff.1 h
  obtain ⟨a⟩ := hE.nonempty_tensorObj_iso ((hG'.localizingSupportedOn_iff hi h₁ hY₁).2 hW₁)
  obtain ⟨b⟩ := hF.nonempty_tensorObj_iso
    ((hG'.rightOrthogonal_localizingSupportedOn_iff hi h₁ hY₂).2 hW₂)
  exact ⟨whiskerRightIso e.symm G' ≪≫ α_ E F G' ≪≫ whiskerLeftIso E b ≪≫ a⟩

/-- **Uniqueness of Balmer–Favi idempotents.** Two Balmer–Favi idempotents of the same subset are
isomorphic: `e_(Y₁) ⊗ f_(Y₂)` depends only on `Y₁ \ Y₂`. -/
theorem IsBalmerFaviIdempotent.nonempty_iso (hG : IsBalmerFaviIdempotent i W G)
    (hG' : IsBalmerFaviIdempotent i W G') : Nonempty (G ≅ G') := by
  obtain ⟨a⟩ := hG.nonempty_tensorObj_iso hi h₁ hG' subset_rfl
  obtain ⟨b⟩ := hG'.nonempty_tensorObj_iso hi h₁ hG subset_rfl
  exact ⟨b.symm ≪≫ β_ G' G ≪≫ a⟩

end Calculus

end TauCeti.Spc
