/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds

/-!
# Bounded objects of the derived category with homology in a given class

Let `C` be an abelian category and `P` a weak Serre subcategory of `C`: a property of objects
closed under isomorphisms, kernels, cokernels and extensions, and containing zero. The bounded
objects of `D(C)` with homology in `P` form a triangulated subcategory `Dᵇ_P(C)`, the property
`TStructure.t.bounded ⊓ homologyIn P`, with the t-structure induced by the canonical one. An object
of `C` placed in one degree lies in `Dᵇ_P(C)` exactly when it satisfies `P`, so the heart of
`Dᵇ_P(C)` is `P` by `CategoryTheory.ObjectProperty.tStructureHeart` applied to
`DerivedCategory.instHeartT`.

Every object of `Dᵇ_P(C)` is an iterated extension of its homology objects, placed in their degrees.
So a triangulated functor on `D(C)` which sends the objects of `P`, placed in degree zero, to a
triangulated subcategory `Q` sends all of `Dᵇ_P(C)` to `Q`.

Boundedness is a genuine condition. When the coproduct `⨁_{n ≥ 0} A⟦n⟧` exists in `D(C)`, its
homology is `A` in every degree `≤ 0` and zero in the others, so it lies in `homologyIn P` when `A`
satisfies `P`, but it is not bounded unless `A` is zero. Exactness of coproducts in `C` plays no
role: in a given degree only finitely many summands contribute.

## Main results

* `DerivedCategory.triangEnvelope_map_singleFunctor_le_bounded_inf_homologyIn`: the thick
  envelope of generators in a weak Serre class has bounded cohomology in that class.
* `DerivedCategory.bounded_inf_homologyIn_singleFunctor_obj_iff`: an object placed in one degree
  lies in `Dᵇ_P(C)` exactly when it satisfies `P`.
* `DerivedCategory.bounded_inf_homologyIn_Q_obj_iff`: a complex defines an object of `Dᵇ_P(C)`
  exactly when its homology satisfies `P` and vanishes outside a finite set of degrees.
* `DerivedCategory.prop_obj_of_bounded_inf_homologyIn`,
  `DerivedCategory.prop_obj_obj_of_bounded_inf_homologyIn`: triangulated functors and bifunctors on
  `Dᵇ_P(C)` are controlled by their values on the objects of `P`.
* `DerivedCategory.homologyIn_sigma_shift_singleFunctor` and
  `DerivedCategory.not_bounded_sigma_shift_singleFunctor`: the example `⨁_{n ≥ 0} A⟦n⟧`.

## References

* The Stacks project, Tag 06UQ: the triangulated subcategory of complexes with cohomology in a weak
  Serre subcategory.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

universe w w' v v' v'' u u' u''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace DerivedCategory

open TStructure

variable {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] [P.ContainsZero]

/-- An object placed in one degree is bounded with homology in `P` if and only if it satisfies
`P`. -/
theorem bounded_inf_homologyIn_singleFunctor_obj_iff (A : C) (n : ℤ) :
    (t.bounded ⊓ homologyIn P) ((singleFunctor C n).obj A) ↔ P A :=
  ⟨fun h ↦ (homologyIn_singleFunctor_obj_iff A n).1 h.2, fun h ↦
    ⟨⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩, (homologyIn_singleFunctor_obj_iff A n).2 h⟩⟩

omit [P.ContainsZero] in
/-- The object of the derived category given by a complex `K` is bounded with homology in `P` if and
only if the homology of `K` vanishes outside a finite set of degrees and satisfies `P`. -/
theorem bounded_inf_homologyIn_Q_obj_iff {K : CochainComplex C ℤ} :
    (t.bounded ⊓ homologyIn P) (Q.obj K) ↔
      (∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n)) ∧ ∀ n, P (K.homology n) :=
  (bounded_iff_exists_finset_isZero_homology.and (homologyIn_iff _)).trans
    (and_congr
      (exists_congr fun _ ↦ forall₂_congr fun n _ ↦ ((homologyFunctorFactors C n).app K).isZero_iff)
      (forall_congr' fun n ↦ P.prop_iff_of_iso ((homologyFunctorFactors C n).app K)))

/-- If a weak Serre class contains the generators, then their thick envelope in any single
degree consists of bounded objects with cohomology in that class. -/
theorem triangEnvelope_map_singleFunctor_le_bounded_inf_homologyIn
    {S Q : ObjectProperty C} [Q.ContainsZero] [Q.IsClosedUnderKernels]
    [Q.IsClosedUnderCokernels] [Q.IsClosedUnderExtensions] (h : S ≤ Q) (n : ℤ) :
    (S.map (singleFunctor C n)).triangEnvelope ≤ t.bounded ⊓ homologyIn Q := by
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ((ObjectProperty.map_le_iff _ _ _).2 ?_)
  exact fun X hX ↦ (bounded_inf_homologyIn_singleFunctor_obj_iff X n).2 (h X hX)

section Functor

variable {T : Type u''} [Category.{v''} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] {Q : ObjectProperty T}
  [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]

omit [P.IsClosedUnderIsomorphisms] [P.ContainsZero] in
/-- A triangulated functor which sends the objects of `P`, placed in degree zero, to a triangulated
subcategory `Q` sends all bounded objects with homology in `P` to `Q`. -/
theorem prop_obj_of_bounded_inf_homologyIn (F : DerivedCategory C ⥤ T) [F.CommShift ℤ]
    [F.IsTriangulated] (h : ∀ X, P X → Q (F.obj ((singleFunctor C 0).obj X)))
    {K : DerivedCategory C} (hK : (t.bounded ⊓ homologyIn P) K) : Q (F.obj K) :=
  (Q.inverseImage F).prop_of_bounded_of_homology hK.1 fun i ↦
    -- an object in degree `i` is a shift of the same object in degree zero
    (Q.inverseImage F).prop_of_iso (((singleFunctors C).shiftIso (-i) i 0 (by simp)).app _)
      ((Q.inverseImage F).le_shift (-i) _ (h _ ((homologyIn_iff K).1 hK.2 i)))

omit [P.IsClosedUnderIsomorphisms] [P.ContainsZero] in
/-- A bifunctor which is triangulated in each variable and sends the objects of `P` and `P'`, placed
in degree zero, to a triangulated subcategory `Q` sends all bounded objects with homology in `P` and
`P'` to `Q`. -/
theorem prop_obj_obj_of_bounded_inf_homologyIn {D : Type u'} [Category.{v'} D] [Abelian D]
    [HasDerivedCategory.{w'} D] {P' : ObjectProperty D}
    (F : DerivedCategory C ⥤ DerivedCategory D ⥤ T)
    [∀ K, (F.obj K).CommShift ℤ] [∀ K, (F.obj K).IsTriangulated]
    [∀ L, (F.flip.obj L).CommShift ℤ] [∀ L, (F.flip.obj L).IsTriangulated]
    (h : ∀ X Y, P X → P' Y →
      Q ((F.obj ((singleFunctor C 0).obj X)).obj ((singleFunctor D 0).obj Y)))
    {K : DerivedCategory C} {L : DerivedCategory D} (hK : (t.bounded ⊓ homologyIn P) K)
    (hL : (t.bounded ⊓ homologyIn P') L) : Q ((F.obj K).obj L) :=
  prop_obj_of_bounded_inf_homologyIn (F.obj K) (fun Y hY ↦
    prop_obj_of_bounded_inf_homologyIn (F.flip.obj ((singleFunctor D 0).obj Y))
      (fun X hX ↦ h X Y hX hY) hK) hL

end Functor

section Unbounded

variable {A : C} [HasCoproduct fun n : ℕ ↦ ((singleFunctor C 0).obj A)⟦(n : ℤ)⟧]

/-- The homology of `⨁_{n ≥ 0} A⟦n⟧` satisfies `P` in every degree when `A` does: it is `A` in
degrees `≤ 0` and zero in the others. -/
theorem homologyIn_sigma_shift_singleFunctor (hA : P A) :
    homologyIn P (∐ fun n : ℕ ↦ ((singleFunctor C 0).obj A)⟦(n : ℤ)⟧) := by
  let G (n : ℕ) : DerivedCategory C := ((singleFunctor C 0).obj A)⟦(n : ℤ)⟧
  have hG (n : ℕ) : homologyIn P (G n) :=
    (homologyIn P).le_shift (n : ℤ) _ ((homologyIn_singleFunctor_obj_iff A 0).2 hA)
  have hLE (n : ℕ) : t.IsLE (G n) (-n) := t.isLE_shift ((singleFunctor C 0).obj A) 0 n (-n)
  have hGE (n : ℕ) : t.IsGE (G n) (-n) := t.isGE_shift ((singleFunctor C 0).obj A) 0 n (-n)
  refine (homologyIn_iff _).2 fun m ↦ ?_
  let H := homologyFunctor C m
  have hH (n : ℕ) (hn : (n : ℤ) ≠ -m) : IsZero (H.obj (G n)) := by
    obtain h | h := lt_or_gt_of_ne hn
    · exact isZero_of_isGE _ (-n) m (by lia)
    · exact isZero_of_isLE _ (-n) m (by lia)
  -- The summands with `n > -m` lie in degrees `< m`, so up to them the identity of the coproduct
  -- is the sum of the projections to the finitely many others.
  let s := Finset.range (1 - m).toNat
  have hs : (𝟙 (∐ G) - ∑ l ∈ s, Sigma.π G l ≫ Sigma.ι G l) ≫ (t.truncGEπ m).app (∐ G) = 0 := by
    refine Sigma.hom_ext _ _ fun n ↦ ?_
    by_cases hn : n ∈ s
    · rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Preadditive.sum_comp,
        Preadditive.comp_sum, Finset.sum_eq_single_of_mem n hn fun l _ hl ↦ ?_]
      · simp
      · simp [Sigma.ι_π_of_ne_assoc _ hl.symm]
    · have : t.IsLE (G n) (m - 1) := t.isLE_of_le _ (-n) _ (by simp [s] at hn; lia)
      rw [comp_zero]
      exact t.zero _ (m - 1) m (by lia)
  have hid : 𝟙 (H.obj (∐ G)) = ∑ l ∈ s, H.map (Sigma.π G l) ≫ H.map (Sigma.ι G l) := by
    have := isIso_homologyFunctor_map_truncGEπ_app (∐ G) le_rfl (n := m)
    have h : H.map (𝟙 (∐ G) - ∑ l ∈ s, Sigma.π G l ≫ Sigma.ι G l) = 0 := by
      rw [← cancel_mono (H.map ((t.truncGEπ m).app (∐ G))), ← H.map_comp, hs, H.map_zero, zero_comp]
    simpa [sub_eq_zero] using h
  by_cases hm : ∃ n : ℕ, (n : ℤ) = -m
  · -- only the summand with `n = -m` contributes
    obtain ⟨n, hn⟩ := hm
    refine P.prop_of_iso ⟨H.map (Sigma.ι G n), H.map (Sigma.π G n), ?_, ?_⟩
      ((homologyIn_iff _).1 (hG n) m)
    · rw [← H.map_comp, Sigma.ι_π_eq_id, H.map_id]
    · rw [hid, Finset.sum_eq_single_of_mem n (by simp [s]; lia)]
      exact fun l _ hl ↦ by rw [(hH l (by lia)).eq_zero_of_src (H.map (Sigma.ι G l)), comp_zero]
  · refine P.prop_of_isZero ((IsZero.iff_id_eq_zero _).2 (hid.trans (Finset.sum_eq_zero ?_)))
    exact fun l _ ↦ by
      rw [(hH l fun h ↦ hm ⟨l, h⟩).eq_zero_of_src (H.map (Sigma.ι G l)), comp_zero]

omit [P.IsClosedUnderIsomorphisms] [P.ContainsZero] in
/-- The object `⨁_{n ≥ 0} A⟦n⟧` of the derived category is not bounded below, hence not bounded,
unless `A` is zero: its homology in degree `-n` has the direct summand `A`. -/
theorem not_bounded_sigma_shift_singleFunctor (hA : ¬ IsZero A) :
    ¬ t.bounded (∐ fun n : ℕ ↦ ((singleFunctor C 0).obj A)⟦(n : ℤ)⟧) := by
  rintro ⟨⟨a, _⟩, -⟩
  let G (n : ℕ) : DerivedCategory C := ((singleFunctor C 0).obj A)⟦(n : ℤ)⟧
  obtain ⟨n, hn⟩ : ∃ n : ℕ, -(n : ℤ) < a := ⟨(1 - a).toNat, by lia⟩
  have h₀ : IsZero ((homologyFunctor C (-n)).obj (∐ G)) := isZero_of_isGE _ a _ hn
  have h₁ : IsZero ((homologyFunctor C (-n)).obj (G n)) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← Sigma.ι_π_eq_id G n,
      Functor.map_comp]
    exact h₀.eq_zero_of_tgt _ =≫ _ |>.trans zero_comp
  exact hA (h₁.of_iso (((homologyFunctor C 0).shiftIso (n : ℤ) (-n) 0 (by lia)).app _ ≪≫
    (singleFunctorCompHomologyFunctorIso C 0).app A).symm)

end Unbounded

end DerivedCategory
