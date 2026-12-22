/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
public import TauCeti.Algebra.Homology.DerivedCategory.Heart
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn

/-!
# Bounded objects of the derived category with homology in a given class

Let `C` be an abelian category and `P` a weak Serre subcategory of `C`: a property of objects
closed under isomorphisms, kernels, cokernels and extensions, and containing zero. The bounded
objects of `D(C)` with homology in `P` form a triangulated subcategory `Dᵇ_P(C)`, the property
`TStructure.t.bounded ⊓ homologyIn P`, with the t-structure induced by the canonical one. This file
identifies its heart with `P`: an object of `P`, placed in degree `0`, lies in `Dᵇ_P(C)`, and an
object of the heart is its homology in degree `0`.

Boundedness is a genuine condition. If `C` has countable coproducts and they are exact, the
coproduct `⨁_{n ≥ 0} A⟦n⟧` has homology `A` in every degree `≤ 0` and zero in the others, so it lies
in `homologyIn P` when `A` satisfies `P`, but it is not bounded unless `A` is zero.

## Main definitions and results

* `DerivedCategory.heartOfSingleFunctor`: if a triangulated subcategory `Q` of `D(C)` with an
  induced t-structure contains an object placed in degree `0` exactly when it satisfies `P`, then
  `P` is a heart of the induced t-structure.
* `DerivedCategory.bounded_inf_homologyIn_singleFunctor_obj_iff`: an object placed in one degree
  lies in `Dᵇ_P(C)` exactly when it satisfies `P`.
* `DerivedCategory.homologyIn_sigma_shift_singleFunctor` and
  `DerivedCategory.not_bounded_sigma_shift_singleFunctor`: the example `⨁_{n ≥ 0} A⟦n⟧`.

## References

* The Stacks project, Tag 06UQ: the triangulated subcategory of complexes with cohomology in a weak
  Serre subcategory.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace DerivedCategory

open TStructure

section Heart

variable (P : ObjectProperty C) (Q : ObjectProperty (DerivedCategory C)) [Q.IsTriangulated]
  [Q.IsClosedUnderIsomorphisms] [Q.HasInducedTStructure t]
  (hQ : ∀ A : C, Q ((singleFunctor C 0).obj A) ↔ P A)

/-- Let `Q` be a triangulated subcategory of `D(C)` on which the canonical t-structure induces a
t-structure. If `Q` contains an object of `C` placed in degree `0` exactly when that object
satisfies `P`, then the full subcategory of `C` on `P` is a heart of the induced t-structure. Its
inclusion places an object in degree `0`. -/
@[instance_reducible, expose]
noncomputable def heartOfSingleFunctor : (Q.tStructure t).Heart P.FullSubcategory where
  ι := Q.lift (P.ι ⋙ singleFunctor C 0) fun A ↦ (hQ A.obj).2 A.property
  additive_ι := ⟨fun {_ _ f g} ↦
    ObjectProperty.hom_ext _ ((P.ι ⋙ singleFunctor C 0).map_add (f := f) (g := g))⟩
  essImage_eq_heart := by
    ext X
    refine ⟨?_, fun hX ↦ ?_⟩
    · rintro ⟨A, ⟨e⟩⟩
      refine (Q.tStructure t).heart.prop_of_iso e (((Q.tStructure t).mem_heart_iff _).2 ⟨?_, ?_⟩)
      · exact (Q.tStructure_isLE_iff t _ 0).2
          (inferInstanceAs (((singleFunctor C 0).obj A.obj).IsLE 0))
      · exact (Q.tStructure_isGE_iff t _ 0).2
          (inferInstanceAs (((singleFunctor C 0).obj A.obj).IsGE 0))
    · obtain ⟨h₁, h₂⟩ := ((Q.tStructure t).mem_heart_iff X).1 hX
      have : X.obj.IsLE 0 := (Q.tStructure_isLE_iff t X 0).1 h₁
      have : X.obj.IsGE 0 := (Q.tStructure_isGE_iff t X 0).1 h₂
      obtain ⟨A, ⟨e⟩⟩ := X.obj.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
      exact ⟨⟨A, (hQ A).1 (Q.prop_of_iso e X.property)⟩, ⟨Q.isoMk e.symm⟩⟩

end Heart

variable {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] [P.ContainsZero]

/-- An object placed in one degree is bounded with homology in `P` if and only if it satisfies
`P`. -/
theorem bounded_inf_homologyIn_singleFunctor_obj_iff (A : C) (n : ℤ) :
    (t.bounded ⊓ homologyIn P) ((singleFunctor C n).obj A) ↔ P A :=
  ⟨fun h ↦ (homologyIn_singleFunctor_obj_iff A n).1 h.2, fun h ↦
    ⟨⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩, (homologyIn_singleFunctor_obj_iff A n).2 h⟩⟩

section Unbounded

variable [HasColimitsOfShape (Discrete ℕ) C] [TauCeti.HasKInjectiveResolutions C]

/-- If `C` has exact countable coproducts, the homology of `⨁_{n ≥ 0} A⟦n⟧` satisfies `P` in every
degree when `A` does: it is `A` in degrees `≤ 0` and zero in the others. -/
theorem homologyIn_sigma_shift_singleFunctor [HasExactColimitsOfShape (Discrete ℕ) C] {A : C}
    (hA : P A) :
    homologyIn P (∐ fun n : ℕ ↦ ((singleFunctor C 0).obj A)⟦(n : ℤ)⟧) := by
  have hA' (n : ℕ) : homologyIn P (((singleFunctor C 0).obj A)⟦(n : ℤ)⟧) :=
    (homologyIn P).le_shift (n : ℤ) _ ((homologyIn_singleFunctor_obj_iff A 0).2 hA)
  refine (homologyIn_iff _).2 fun m ↦ ?_
  let G (n : ℕ) : C := (homologyFunctor C m).obj (((singleFunctor C 0).obj A)⟦(n : ℤ)⟧)
  have hG (n : ℕ) (hn : (n : ℤ) ≠ -m) : IsZero (G n) := by
    have := t.isLE_shift ((singleFunctor C 0).obj A) 0 n (-n)
    have := t.isGE_shift ((singleFunctor C 0).obj A) 0 n (-n)
    obtain h | h := lt_or_gt_of_ne hn
    · exact isZero_of_isGE _ (-n) m (by lia)
    · exact isZero_of_isLE _ (-n) m (by lia)
  refine P.prop_of_iso (PreservesCoproduct.iso (homologyFunctor C m) _).symm ?_
  change P (∐ G)
  by_cases hm : ∃ n : ℕ, (n : ℤ) = -m
  · -- only the term with `n = -m` contributes
    obtain ⟨n, hn⟩ := hm
    refine P.prop_of_iso ⟨Sigma.ι G n, Sigma.π G n, Sigma.ι_π_eq_id G n, ?_⟩
      ((homologyIn_iff _).1 (hA' n) m)
    refine Sigma.hom_ext _ _ fun l ↦ ?_
    by_cases hl : l = n
    · subst hl
      simp
    · exact (hG l (by lia)).eq_of_src _ _
  · refine P.prop_of_isZero ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun l ↦ ?_))
    exact (hG l fun h ↦ hm ⟨l, h⟩).eq_of_src _ _

omit [P.IsClosedUnderIsomorphisms] [P.ContainsZero] in
/-- The object `⨁_{n ≥ 0} A⟦n⟧` of the derived category is not bounded below, hence not bounded,
unless `A` is zero: its homology in degree `-n` has the direct summand `A`. -/
theorem not_bounded_sigma_shift_singleFunctor {A : C} (hA : ¬ IsZero A) :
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
