/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Dagger.Functor
import TauCeti.CategoryTheory.Dagger.Isometry

/-!
# Orthogonal sums in dagger categories

A bicone `c` of a family `F` of objects of a dagger category is *orthogonal* when each inclusion
`c.ι j` is the dagger of the corresponding projection `c.π j`. Its inclusions are then
isometries with mutually orthogonal ranges. An orthogonal limit bicone is an *orthogonal sum*
(also called a *dagger biproduct*) of `F`: unlike a native biproduct, it is determined up to a
unitary isomorphism, not merely up to an isomorphism.

## Main declarations

* `CategoryTheory.Limits.Bicone.IsOrthogonal`: the inclusions of a bicone are the daggers of its
  projections.
* `CategoryTheory.Limits.Bicone.IsOrthogonal.map`: dagger functors preserve orthogonal bicones.
* `CategoryTheory.Limits.Bicone.IsOrthogonal.isUnitary_conePointUniqueUpToIso_hom`: the
  comparison isomorphism between the points of two orthogonal limit bicones of the same family is
  unitary.
* `TauCeti.HasOrthogonalBiproduct`: a family has an orthogonal sum, with a chosen orthogonal limit
  bicone `TauCeti.HasOrthogonalBiproduct.limitBicone`.
* `TauCeti.HasFiniteOrthogonalBiproducts`: every finite family has an orthogonal sum.
* `TauCeti.IsOrthogonalSum`: isometries `v i : s i ⟶ X` with orthogonal ranges whose range
  projections sum to `𝟙 X`; equivalently, the inclusions of an orthogonal limit bicone with point
  `X` (`TauCeti.isOrthogonalSum_iff_exists_bicone`).
* `TauCeti.IsOrthogonalSum.map`: additive dagger functors preserve orthogonal sums.

## References

* P. Selinger, *Dagger compact closed categories and completely positive maps*, Electron. Notes
  Theor. Comput. Sci. 170 (2007), 139–163.
* C. Heunen, J. Vicary, *Categories for Quantum Theory*, Oxford University Press, 2019.
-/

public section

open CategoryTheory Limits TauCeti

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Limits.Bicone

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [DaggerCategory C]
variable {J : Type w} {F : J → C}

/-- A bicone in a dagger category is *orthogonal* when each inclusion is the dagger of the
corresponding projection. -/
def IsOrthogonal (c : Bicone F) : Prop :=
  ∀ j, dagger (c.π j) = c.ι j

/-- A bicone is orthogonal exactly when the dagger of each projection is the corresponding
inclusion. -/
theorem isOrthogonal_iff (c : Bicone F) : c.IsOrthogonal ↔ ∀ j, dagger (c.π j) = c.ι j :=
  Iff.rfl

namespace IsOrthogonal

variable {c : Bicone F}

/-- The dagger of a projection of an orthogonal bicone is the corresponding inclusion. -/
theorem dagger_π (hc : c.IsOrthogonal) (j : J) : dagger (c.π j) = c.ι j :=
  hc j

/-- The dagger of an inclusion of an orthogonal bicone is the corresponding projection. -/
theorem dagger_ι (hc : c.IsOrthogonal) (j : J) : dagger (c.ι j) = c.π j := by
  rw [← hc.dagger_π, dagger_dagger]

/-- The inclusions of an orthogonal bicone are isometries. -/
@[reassoc]
theorem ι_comp_dagger_ι (hc : c.IsOrthogonal) (j : J) : c.ι j ≫ dagger (c.ι j) = 𝟙 (F j) := by
  rw [hc.dagger_ι, bicone_ι_π_self]

/-- The inclusions of an orthogonal bicone have mutually orthogonal ranges. -/
@[reassoc]
theorem ι_comp_dagger_ι_of_ne (hc : c.IsOrthogonal) {j k : J} (h : j ≠ k) :
    c.ι j ≫ dagger (c.ι k) = 0 := by
  rw [hc.dagger_ι, bicone_ι_π_ne c h]

/-- A dagger functor sends orthogonal bicones to orthogonal bicones. -/
theorem map {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [DaggerCategory D]
    (G : C ⥤ D) [G.PreservesZeroMorphisms] [G.PreservesDagger] (hc : c.IsOrthogonal) :
    (G.mapBicone c).IsOrthogonal := fun j =>
  (G.map_dagger (c.π j)).symm.trans (congrArg G.map (hc.dagger_π j))

/-- The comparison isomorphism between the points of two orthogonal limit bicones of the same
family is unitary. -/
theorem isUnitary_conePointUniqueUpToIso_hom {d : Bicone F} (hc : c.IsOrthogonal)
    (hd : d.IsOrthogonal) (hc' : IsLimit c.toCone) (hd' : IsLimit d.toCone) :
    IsUnitary (hc'.conePointUniqueUpToIso hd').hom := by
  rw [Iso.isUnitary_hom_iff]
  refine hc'.hom_ext fun ⟨j⟩ => ?_
  rw [IsLimit.conePointUniqueUpToIso_inv_comp]
  simp [← hc.dagger_ι, ← dagger_comp, hd.dagger_ι]

end IsOrthogonal

end CategoryTheory.Limits.Bicone

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [DaggerCategory C]
variable {J : Type w}

/-- A family of objects of a dagger category *has an orthogonal sum* when it has a limit bicone
whose inclusions are the daggers of its projections. -/
class HasOrthogonalBiproduct (F : J → C) : Prop where
  /-- Some limit bicone of the family is orthogonal. -/
  exists_isOrthogonal : ∃ b : LimitBicone F, b.bicone.IsOrthogonal

namespace HasOrthogonalBiproduct

/-- A chosen orthogonal limit bicone of a family with an orthogonal sum. -/
noncomputable def limitBicone (F : J → C) [HasOrthogonalBiproduct F] : LimitBicone F :=
  (exists_isOrthogonal (F := F)).choose

/-- The chosen limit bicone of a family with an orthogonal sum is orthogonal. -/
theorem isOrthogonal_limitBicone (F : J → C) [HasOrthogonalBiproduct F] :
    (limitBicone F).bicone.IsOrthogonal :=
  (exists_isOrthogonal (F := F)).choose_spec

/-- A family with an orthogonal sum has a biproduct. -/
theorem hasBiproduct (F : J → C) [HasOrthogonalBiproduct F] : HasBiproduct F :=
  .mk (limitBicone F)

/-- Reindexing a family with an orthogonal sum along an equivalence gives a family with an
orthogonal sum. -/
theorem comp_equiv {K : Type*} (F : K → C) [HasOrthogonalBiproduct F] (e : J ≃ K) :
    HasOrthogonalBiproduct (F ∘ e) :=
  ⟨⟨⟨(limitBicone F).bicone.whisker e,
    ((limitBicone F).bicone.whiskerIsBilimitIff e).invFun (limitBicone F).isBilimit⟩,
    fun j => isOrthogonal_limitBicone F (e j)⟩⟩

end HasOrthogonalBiproduct

variable (C) in
/-- A dagger category *has finite orthogonal sums* when every finite family of its objects has an
orthogonal sum. -/
class HasFiniteOrthogonalBiproducts : Prop where
  /-- Every family indexed by `Fin n` has an orthogonal sum. -/
  out : ∀ (n : ℕ) (F : Fin n → C), HasOrthogonalBiproduct F

/-- In a dagger category with finite orthogonal sums, every finite family has an orthogonal
sum. -/
instance (priority := 100) HasFiniteOrthogonalBiproducts.hasOrthogonalBiproduct
    [HasFiniteOrthogonalBiproducts C] [Finite J] (F : J → C) : HasOrthogonalBiproduct F := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have := HasFiniteOrthogonalBiproducts.out n (F ∘ e.symm)
  simpa only [Function.comp_def, e.symm_apply_apply] using
    HasOrthogonalBiproduct.comp_equiv (F ∘ e.symm) e

variable (C) in
/-- A dagger category with finite orthogonal sums has finite biproducts. -/
theorem HasFiniteOrthogonalBiproducts.hasFiniteBiproducts [HasFiniteOrthogonalBiproducts C] :
    HasFiniteBiproducts C :=
  ⟨fun _ => ⟨fun F => HasOrthogonalBiproduct.hasBiproduct F⟩⟩

/-! ### Orthogonal sums given by isometries -/

section IsOrthogonalSum

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [DaggerCategory C]
variable {ι : Type*} [Fintype ι] {X : C} {s : ι → C}

/-- Arrows `v i : s i ⟶ X` exhibit `X` as the *orthogonal sum* of a finite family `s` when they
are isometries, their ranges are mutually orthogonal, and their range projections sum to the
identity. In operator order, `v_i† v_i = 1`, `v_j† v_i = 0` for `i ≠ j`, and `∑ i, v_i v_i† = 1`. -/
structure IsOrthogonalSum (v : ∀ i, s i ⟶ X) : Prop where
  /-- Each arrow is an isometry. -/
  comp_dagger_self (i : ι) : v i ≫ dagger (v i) = 𝟙 (s i)
  /-- Distinct arrows have orthogonal ranges. -/
  comp_dagger_of_ne {i j : ι} (hij : i ≠ j) : v i ≫ dagger (v j) = 0
  /-- The range projections sum to the identity. -/
  sum_dagger_comp : ∑ i, dagger (v i) ≫ v i = 𝟙 X

attribute [reassoc] IsOrthogonalSum.comp_dagger_self IsOrthogonalSum.comp_dagger_of_ne
  IsOrthogonalSum.sum_dagger_comp

namespace IsOrthogonalSum

variable {v : ∀ i, s i ⟶ X}

/-- The bicone with point `X` whose inclusions are the arrows of an orthogonal sum and whose
projections are their daggers. -/
@[expose, simps]
def bicone (h : IsOrthogonalSum v) : Bicone s where
  pt := X
  ι := v
  π i := dagger (v i)
  ι_π i j := by
    split_ifs with hij
    · subst hij
      simpa using h.comp_dagger_self i
    · exact h.comp_dagger_of_ne hij

/-- The bicone of an orthogonal sum is orthogonal. -/
theorem isOrthogonal_bicone (h : IsOrthogonalSum v) : h.bicone.IsOrthogonal :=
  fun i ↦ dagger_dagger (v i)

/-- The bicone of an orthogonal sum is a limit bicone. -/
def isBilimitBicone (h : IsOrthogonalSum v) : h.bicone.IsBilimit :=
  isBilimitOfTotal _ h.sum_dagger_comp

/-- An additive dagger functor sends orthogonal sums to orthogonal sums. -/
theorem map {D : Type u₂} [Category.{v₂} D] [Preadditive D] [DaggerCategory D] (G : C ⥤ D)
    [G.Additive] [G.PreservesDagger] (h : IsOrthogonalSum v) :
    IsOrthogonalSum fun i ↦ G.map (v i) where
  comp_dagger_self i := by
    rw [← G.map_dagger, ← G.map_comp, h.comp_dagger_self, G.map_id]
  comp_dagger_of_ne hij := by
    rw [← G.map_dagger, ← G.map_comp, h.comp_dagger_of_ne hij, G.map_zero]
  sum_dagger_comp := by
    simp only [← G.map_dagger, ← G.map_comp, ← G.map_sum, h.sum_dagger_comp, G.map_id]

/-- An orthogonal sum of nonzero objects is zero exactly when it has no summands. -/
theorem isZero_iff_isEmpty (h : IsOrthogonalSum v) (hs : ∀ i, ¬ IsZero (s i)) :
    IsZero X ↔ IsEmpty ι := by
  refine ⟨fun hX ↦ ⟨fun i ↦ hs i ?_⟩, fun _ ↦ ?_⟩
  · rw [IsZero.iff_id_eq_zero, ← h.comp_dagger_self i, hX.eq_of_tgt (v i) 0, zero_comp]
  · rw [IsZero.iff_id_eq_zero, ← h.sum_dagger_comp, Finset.univ_eq_empty, Finset.sum_empty]

/-- Composing the arrows of an orthogonal sum decomposition of `X` with an arrow `w : X ⟶ Y` gives
arrows whose range projections sum to `dagger w ≫ w`. If `w` is an isometry, these arrows are again
isometries with orthogonal ranges, by `TauCeti.comp_comp_dagger_comp_of_isometry`. -/
@[reassoc]
theorem sum_dagger_comp_comp (h : IsOrthogonalSum v) {Y : C} (w : X ⟶ Y) :
    ∑ i, dagger (v i ≫ w) ≫ v i ≫ w = dagger w ≫ w := by
  calc ∑ i, dagger (v i ≫ w) ≫ v i ≫ w = dagger w ≫ (∑ i, dagger (v i) ≫ v i) ≫ w := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
    _ = dagger w ≫ w := by rw [h.sum_dagger_comp, Category.id_comp]

/-- **Completing a family of isometries to an orthogonal sum.** Let `v i : s i ⟶ X` be isometries
with orthogonal ranges, and let `w : Z ⟶ X` be an isometry onto the complement of their ranges.
Then an orthogonal sum decomposition of `Z` completes the `v i` to one of `X`. -/
theorem sumRec [DaggerPreadditive C] (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (s i))
    (hvo : Pairwise fun i j ↦ v i ≫ dagger (v j) = 0) {Z : C} {w : Z ⟶ X}
    (hw : w ≫ dagger w = 𝟙 Z) (hvw : dagger w ≫ w = 𝟙 X - ∑ i, dagger (v i) ≫ v i)
    {κ : Type*} [Fintype κ] {t : κ → C} {u : ∀ k, t k ⟶ Z} (hu : IsOrthogonalSum u) :
    IsOrthogonalSum (s := Sum.elim s t) (Sum.rec v fun k ↦ u k ≫ w) := by
  -- The ranges of the `v i` are orthogonal to the range of `w`.
  have hvw' (i : ι) : v i ≫ dagger w = 0 := by
    calc v i ≫ dagger w = v i ≫ (dagger w ≫ w) ≫ dagger w := by
          rw [Category.assoc, hw, Category.comp_id]
      _ = 0 := by rw [hvw, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
          comp_sum_dagger_comp_eq_self_assoc hv hvo, sub_self]
  have hvu (i : ι) (k : κ) : v i ≫ dagger (u k ≫ w) = 0 := by
    rw [dagger_comp, reassoc_of% hvw' i, zero_comp]
  have huv (k : κ) (i : ι) : (u k ≫ w) ≫ dagger (v i) = 0 := by
    rw [← dagger_dagger (u k ≫ w), ← dagger_comp, hvu, dagger_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | k)
    · exact hv i
    · exact (comp_comp_dagger_comp_of_isometry hw _ _).trans (hu.comp_dagger_self k)
  · rintro (i | k) (j | l) hij
    · exact hvo (ne_of_apply_ne Sum.inl hij)
    · exact hvu i l
    · exact huv k j
    · exact (comp_comp_dagger_comp_of_isometry hw _ _).trans
        (hu.comp_dagger_of_ne (ne_of_apply_ne Sum.inr hij))
  · rw [Fintype.sum_sum_type]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [hu.sum_dagger_comp_comp, hvw, add_sub_cancel]

end IsOrthogonalSum

/-- The inclusions of an orthogonal limit bicone exhibit its point as an orthogonal sum. -/
theorem _root_.CategoryTheory.Limits.Bicone.IsOrthogonal.isOrthogonalSum {b : Bicone s}
    (hb : b.IsOrthogonal) (hb' : b.IsBilimit) : IsOrthogonalSum b.ι where
  comp_dagger_self := hb.ι_comp_dagger_ι
  comp_dagger_of_ne := hb.ι_comp_dagger_ι_of_ne
  sum_dagger_comp := by simpa only [hb.dagger_ι] using IsBilimit.total hb'

/-- Orthogonal sums given by isometries are the orthogonal limit bicones. -/
theorem isOrthogonalSum_iff_exists_bicone {v : ∀ i, s i ⟶ X} : IsOrthogonalSum v ↔
    ∃ π : ∀ i, X ⟶ s i, ∃ h, (Bicone.mk X π v h).IsOrthogonal ∧
      Nonempty (Bicone.mk X π v h).IsBilimit :=
  ⟨fun h ↦ ⟨_, h.bicone.ι_π, h.isOrthogonal_bicone, ⟨h.isBilimitBicone⟩⟩,
    fun ⟨_, _, h, ⟨h'⟩⟩ ↦ h.isOrthogonalSum h'⟩

end IsOrthogonalSum

end TauCeti
