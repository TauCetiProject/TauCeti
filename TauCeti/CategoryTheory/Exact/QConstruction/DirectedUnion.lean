/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.Cones
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.FilteredColimit
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FilteredColimit

/-!
# The Q-construction of a directed union of exact subcategories

Let `E` be a small exact category and `P i` a directed family of extension-closed properties of its
objects, increasing with `i`, such that every object satisfies some `P i`. Then the Q-construction
of `E` is the colimit of the Q-constructions of the full exact subcategories on the `P i`: a
Q-morphism `X ↞ M ↣ Y` is given by two conflations, and the finitely many objects in them satisfy a
common `P i`.

Classifying spaces turn filtered colimits of categories along homotopy equivalences into homotopy
equivalences. So if the inclusions of the `i`-th subcategory in the later ones induce weak
equivalences on Q-constructions, then so does its inclusion in `E`.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.directedDiagram`: the diagram of the Q-constructions of the
  subcategories.
* `TauCeti.ExactStructure.QConstruction.directedCocone`: its cocone with point `Q(E)`.

## Main results

* `TauCeti.ExactStructure.QConstruction.map_ιOfLE_refl`,
  `TauCeti.ExactStructure.QConstruction.map_ιOfLE_comp_map_ιOfLE` and
  `TauCeti.ExactStructure.QConstruction.map_ιOfLE_comp_map_ι`: the functors induced by inclusions of
  extension-closed subcategories compose.
* `TauCeti.ExactStructure.QConstruction.nonempty_isColimit_directedCocone`: `Q(E)` is the colimit.
* `TauCeti.ExactStructure.QConstruction.weakEquivalence_nerveMap_map_ι_of_monotone`: the inclusion
  of a stage induces a weak equivalence of nerves of Q-constructions if the transitions out of it
  do.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2, for the Q-construction of a filtered colimit of exact
  categories, and §4, Corollary 1 of Theorem 3, for the application to resolutions.
-/

public section

open CategoryTheory Limits ZeroObject HomotopicalAlgebra SSet.modelCategoryQuillen

universe w v u

namespace TauCeti.ExactStructure.QConstruction

section Inclusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P Q R : ObjectProperty C} [P.ContainsZero]
  [P.IsClosedUnderBinaryProducts] [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts]
  [R.ContainsZero] [R.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
  (hQ : E.IsExtensionClosed Q) (hR : E.IsExtensionClosed R)

/-! In the next three lemmas, the equalities of inclusion functors hold by definition: `ιOfLE h` and
`ι` keep the underlying object and the underlying morphism. -/

/-- The inclusion of an extension-closed subcategory in itself induces the identity of its
Q-construction. This is not a simp lemma, because simp proves it by `map_id`. -/
theorem map_ιOfLE_refl : map (E.isConflationExact_ιOfLE hP hP le_rfl) = 𝟭 _ :=
  map_id _

/-- The functors on Q-constructions induced by inclusions of extension-closed subcategories
compose. -/
theorem map_ιOfLE_comp_map_ιOfLE (h : P ≤ Q) (h' : Q ≤ R) :
    map (E.isConflationExact_ιOfLE hP hQ h) ⋙ map (E.isConflationExact_ιOfLE hQ hR h') =
      map (E.isConflationExact_ιOfLE hP hR (h.trans h')) :=
  (map_eq_map_comp_map _ rfl _ _).symm

/-- The functors on Q-constructions induced by the inclusions of extension-closed subcategories in
the ambient category are compatible with the inclusions between the subcategories. -/
theorem map_ιOfLE_comp_map_ι (h : P ≤ Q) :
    map (E.isConflationExact_ιOfLE hP hQ h) ⋙ map (E.isConflationExact_ι hQ) =
      map (E.isConflationExact_ι hP) :=
  (map_eq_map_comp_map _ rfl _ _).symm

end Inclusion

variable {C : Type (max u v)} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C} {ι : Type w} [Preorder ι]
  {P : ι → ObjectProperty C} [∀ i, (P i).ContainsZero] [∀ i, (P i).IsClosedUnderBinaryProducts]
  (hP : ∀ i, E.IsExtensionClosed (P i)) (hmono : Monotone P)

-- `directedDiagram` and `directedCocone` are exposed because `simps` proves its lemmas by `rfl`.

/-- The diagram of the Q-constructions of the full exact subcategories on an increasing family of
extension-closed properties. -/
@[expose, simps]
noncomputable def directedDiagram : ι ⥤ Cat.{max u v, max u v} where
  obj i := Cat.of (E.fullSubcategory (P i) (hP i)).QConstruction
  map {i j} f := (map (E.isConflationExact_ιOfLE (hP i) (hP j) (hmono f.le))).toCatHom
  map_id i := Cat.ext (map_ιOfLE_refl (hP i))
  map_comp {i j k} f g := Cat.ext
    (map_ιOfLE_comp_map_ιOfLE (hP i) (hP j) (hP k) (hmono f.le) (hmono g.le)).symm

/-- The cocone over `directedDiagram` given by the inclusions of the subcategories, with point the
Q-construction of the ambient exact category. -/
@[expose, simps]
noncomputable def directedCocone : Cocone (directedDiagram hP hmono) where
  pt := Cat.of E.QConstruction
  ι :=
    { app i := (map (E.isConflationExact_ι (hP i))).toCatHom
      naturality i j f := Cat.ext (map_ιOfLE_comp_map_ι (hP i) (hP j) (hmono f.le)) }

/-- **The Q-construction of a directed union.** If every object satisfies some `P i`, then the
Q-construction of `E` is the colimit of the Q-constructions of the full exact subcategories on the
properties `P i`. -/
theorem nonempty_isColimit_directedCocone [IsDirectedOrder ι]
    (hcover : ∀ X, ∃ i, P i X) : Nonempty (IsColimit (directedCocone hP hmono)) := by
  have : Nonempty ι := ⟨(hcover 0).choose⟩
  -- By definition, the leg of the cocone at `j` is the functor `Q(P j) ⥤ Q(E)` induced by the
  -- inclusion, and `Functor.mapArrow` applies it to the source, the target and the morphism of an
  -- arrow. Both parts of the proof use this.
  refine Cat.nonempty_isColimit_of_arrow (fun f ↦ ?_) fun j f g h ↦ ⟨j, 𝟙 j, ?_⟩
  · -- The span `X ↞ M ↣ Y` of `f` belongs to conflations `K ↣ M ↠ X` and `M ↣ Y ↠ Z`.
    obtain ⟨(X : E.QConstruction), (Y : E.QConstruction), f⟩ := f
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective (X := X.obj) (Y := Y.obj) f
    obtain ⟨K, k, hkp, hK⟩ := (ConflationClass.isDeflation_iff E.toConflationClass _).1 hp
    obtain ⟨Z, q, hiq, hZ⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).1 hi
    classical
    choose s hs using hcover
    obtain ⟨j, hj⟩ := Finset.exists_le {s X.obj, s Y.obj, s M, s K, s Z}
    have hPj {A : C} (hA : s A ≤ j) : P j A := hmono hA A (hs A)
    let X' : (P j).FullSubcategory := ⟨X.obj, hPj (hj _ (by simp))⟩
    let Y' : (P j).FullSubcategory := ⟨Y.obj, hPj (hj _ (by simp))⟩
    let M' : (P j).FullSubcategory := ⟨M, hPj (hj _ (by simp))⟩
    let K' : (P j).FullSubcategory := ⟨K, hPj (hj _ (by simp))⟩
    let Z' : (P j).FullSubcategory := ⟨Z, hPj (hj _ (by simp))⟩
    let p' : M' ⟶ X' := ObjectProperty.homMk p
    let i' : M' ⟶ Y' := ObjectProperty.homMk i
    have hp' : (E.fullSubcategory (P j) (hP j)).IsDeflation p' :=
      (ConflationClass.isDeflation_iff _ _).2
        ⟨K', _, _, E.fullSubcategory_conflation_homMk (X := K') (Y := M') (Z := X') hK⟩
    have hi' : (E.fullSubcategory (P j) (hP j)).IsInflation i' :=
      (ConflationClass.isInflation_iff _ _).2
        ⟨Z', _, _, E.fullSubcategory_conflation_homMk (X := M') (Y := Y') (Z := Z') hZ⟩
    exact ⟨j, Arrow.mk (homMk p' hp' i' hi'),
      congrArg Arrow.mk (map_map_homMk (E.isConflationExact_ι (hP j)) p' hp' i' hi')⟩
  · -- The functor `Q(P j) ⥤ Q(E)` is faithful, and injective on objects.
    have hinj {X Y : (E.fullSubcategory (P j) (hP j)).QConstruction}
        (h : (map (E.isConflationExact_ι (hP j))).obj X =
          (map (E.isConflationExact_ι (hP j))).obj Y) : X = Y := by
      obtain ⟨X, rfl⟩ := mk_surjective _ X
      obtain ⟨Y, rfl⟩ := mk_surjective _ Y
      rw [map_obj_mk, map_obj_mk] at h
      exact congrArg (mk _) (ObjectProperty.FullSubcategory.ext (mk_injective _ h))
    obtain ⟨X, Y, f⟩ := f
    obtain ⟨X', Y', g⟩ := g
    obtain rfl := hinj congr(($h).left)
    obtain rfl := hinj congr(($h).right)
    obtain rfl := (map (E.isConflationExact_ι (hP j))).map_injective (Arrow.mk_injective _ _ h)
    rfl

/-- **Weak equivalences on Q-constructions pass to directed unions.** Let `P i` be a directed
increasing family of extension-closed properties of the objects of `E`, such that every object
satisfies some `P i`. If the inclusions of the exact subcategory on `P i` in the later ones induce
weak equivalences of nerves of Q-constructions, then so does its inclusion in `E`. -/
theorem weakEquivalence_nerveMap_map_ι_of_monotone [IsDirectedOrder ι]
    (hcover : ∀ X, ∃ i, P i X) (i : ι)
    (h : ∀ ⦃j⦄ (hij : i ≤ j), WeakEquivalence
      (nerveMap (map (E.isConflationExact_ιOfLE (hP i) (hP j) (hmono hij))))) :
    WeakEquivalence (nerveMap (map (E.isConflationExact_ι (hP i)))) := by
  -- Classifying spaces commute with filtered colimits indexed by the universe of `E`, so replace
  -- the index set by the set of the properties `P j` with `i ≤ j`, which lies in that universe.
  let T := Set.range fun j : Set.Ici i ↦ P j
  have : IsDirectedOrder T := ⟨by
    rintro ⟨_, j, rfl⟩ ⟨_, k, rfl⟩
    obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j.val k.val
    exact ⟨⟨_, ⟨l, j.property.trans hjl⟩, rfl⟩, hmono hjl, hmono hkl⟩⟩
  have hT : ∀ q : T, E.IsExtensionClosed q.val := by
    rintro ⟨_, j, rfl⟩
    exact hP j
  have : ∀ q : T, q.val.ContainsZero := by
    rintro ⟨_, j, rfl⟩
    infer_instance
  have : ∀ q : T, q.val.IsClosedUnderBinaryProducts := by
    rintro ⟨_, j, rfl⟩
    infer_instance
  have ⟨hc⟩ := nonempty_isColimit_directedCocone hT (Subtype.val_monotone _) fun X ↦
    have ⟨j, hj⟩ := hcover X
    have ⟨k, hik, hjk⟩ := exists_ge_ge i j
    ⟨⟨_, ⟨k, hik⟩, rfl⟩, hmono hjk X hj⟩
  -- The leg at `P i` and the transitions out of it are, by definition, the functors induced by the
  -- inclusions of the subcategory on `P i`.
  refine (weakEquivalence_iff _).2 <|
    CategoryTheory.isWeakHomotopyEquivalence_classifyingSpaceMap_ι_app hc
      (j := ⟨P i, ⟨i, Set.self_mem_Ici⟩, rfl⟩) ?_
  rintro ⟨_, j, rfl⟩ _
  exact (weakEquivalence_iff _).1 (h j.property)

end TauCeti.ExactStructure.QConstruction
