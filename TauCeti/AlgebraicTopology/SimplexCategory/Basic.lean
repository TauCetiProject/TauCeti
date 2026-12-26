/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Data.Set.Monotone

/-!
# Basic properties of the simplex category

Every epimorphism `f : x ⟶ y` in `SimplexCategory` is surjective on vertices and monotone, so it
fixes the initial vertex `0` (`SimplexCategory.toOrderHom_zero_of_epi`). This ensures that
simplicial objects whose `n`-simplices are indexed by simplices via their initial vertex inherit
degeneracy splittings along epimorphisms in `SimplexCategory`.

The endpoint-gluing inclusions `SimplexCategory.gluingInl` and `SimplexCategory.gluingInr`
identify the greatest vertex of `⦋n⦌` with the least vertex of `⦋m⦌` inside `⦋n + m⦌`.
Their restrictions determine every map from the glued ordinal (`SimplexCategory.gluing_hom_ext`).
These give the underlying ordinal construction for horizontal composition in the
finite-ordinal models of the walking adjunction.

The retractions `SimplexCategory.minRetraction j : i ↦ min i j` and
`SimplexCategory.maxRetraction j : i ↦ max i j` of a finite ordinal onto its initial segment
through `j` and its final segment from `j` are exchanged by the reversal `SimplexCategory.rev`,
which sends a constant map to the constant map at the reversed vertex
(`SimplexCategory.rev_map_const`).

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial

namespace SimplexCategory

/-- Every epimorphism in `SimplexCategory` fixes the initial vertex `0`. -/
@[simp]
theorem toOrderHom_zero_of_epi {x y : SimplexCategory} (f : x ⟶ y) [Epi f] :
    f.toOrderHom 0 = 0 := by
  obtain ⟨k, hk⟩ := (epi_iff_surjective.mp ‹Epi f›) 0
  exact le_antisymm (hk ▸ f.toOrderHom.monotone (Fin.zero_le k)) (Fin.zero_le _)

/-- The inclusion of the first ordinal into their endpoint gluing. -/
def gluingInl (X : SimplexCategory) (Y : SimplexCategory) :
    X ⟶ ⦋X.len + Y.len⦌ :=
  subinterval 0 X.len (by omega)

/-- The inclusion of the second ordinal into their endpoint gluing. -/
def gluingInr (X : SimplexCategory) (Y : SimplexCategory) :
    Y ⟶ ⦋X.len + Y.len⦌ :=
  subinterval X.len Y.len (by omega)

@[simp]
theorem gluingInl_apply (X : SimplexCategory) (Y : SimplexCategory) (i : Fin (X.len + 1)) :
    (gluingInl X Y).toOrderHom i = ⟨i.val, by dsimp; omega⟩ := by
  ext
  simp [gluingInl, subinterval]

@[simp]
theorem gluingInr_apply (X : SimplexCategory) (Y : SimplexCategory) (i : Fin (Y.len + 1)) :
    (gluingInr X Y).toOrderHom i = ⟨X.len + i.val, by dsimp; omega⟩ := by
  ext
  simp [gluingInr, subinterval, Nat.add_comm]

/-- Gluing a singleton on the right leaves the first inclusion an equality map. -/
@[simp]
theorem gluingInl_mk_zero_right (X : SimplexCategory) :
    gluingInl X ⦋0⦌ = eqToHom (by cases X; simp) := by
  apply Hom.ext
  ext i : 2
  simp

/-- Gluing a singleton on the left leaves the second inclusion an equality map. -/
@[simp]
theorem gluingInr_mk_zero_left (Y : SimplexCategory) :
    gluingInr ⦋0⦌ Y = eqToHom (by cases Y; simp) := by
  apply Hom.ext
  ext i : 2
  simp [eqToHom_toOrderHom, Fin.ext_iff]

/-- The last vertex of the first factor is the first vertex of the second. -/
theorem gluingInl_last_eq_gluingInr_zero (X : SimplexCategory) (Y : SimplexCategory) :
    (gluingInl X Y).toOrderHom (Fin.last _) = (gluingInr X Y).toOrderHom 0 := by
  ext
  simp

/-- Maps out of the glued ordinal are determined by their two restrictions. -/
theorem gluing_hom_ext {X : SimplexCategory} {Y : SimplexCategory} {Z : SimplexCategory}
    {f g : ⦋X.len + Y.len⦌ ⟶ Z}
    (hl : gluingInl X Y ≫ f = gluingInl X Y ≫ g)
    (hr : gluingInr X Y ≫ f = gluingInr X Y ≫ g) : f = g := by
  apply Hom.ext
  apply DFunLike.ext
  intro i
  by_cases hi : i.val ≤ X.len
  · have h := congrArg (fun k ↦ k.toOrderHom ⟨i.val, by omega⟩) hl
    simpa using h
  · have hi' := i.isLt
    simp only [len_mk] at hi'
    have h := congrArg (fun k ↦ k.toOrderHom ⟨i.val - X.len, by omega⟩) hr
    have he : X.len + (i.val - X.len) = i.val := by omega
    simpa [he] using h

/-- A surjective map has a section through every element. -/
lemma exists_section_apply_eq {a k : ℕ} (u : ⦋a⦌ ⟶ ⦋k⦌) (hu : Function.Surjective u)
    (x : Fin (a + 1)) :
    ∃ s : ⦋k⦌ ⟶ ⦋a⦌, s ≫ u = 𝟙 _ ∧ s (u x) = x := by
  classical
  let f : Fin (k + 1) → Fin (a + 1) := Function.update (Function.surjInv hu) (u x) x
  have hf (y) : u (f y) = y := by
    by_cases h : y = u x
    · subst h; simp [f]
    · simp [f, h, Function.surjInv_eq hu]
  have hm : Monotone f := Function.monotone_of_rightInverse u.toOrderHom.monotone hf
  refine ⟨mkHom ⟨f, hm⟩, ?_, ?_⟩
  · ext y : 3
    exact hf y
  · exact Function.update_self _ _ _

/-- Degeneracy maps in equal dimensions with numerically equal collapsed indices are
heterogeneously equal. -/
lemma σ_heq_of_eq {n m : ℕ} (h : n = m) {i : Fin (n + 1)} {j : Fin (m + 1)}
    (hij : i.val = j.val) : HEq (σ i) (σ j) := by
  subst h
  exact heq_of_eq (congrArg σ (Fin.ext hij))

/-- The last codegeneracy fixes the vertices before the last one. -/
@[simp]
theorem σ_last_apply_castSucc {n : ℕ} (i : Fin (n + 1)) :
    (σ (Fin.last n)).toOrderHom i.castSucc = i :=
  (congrFun (coe_σ (Fin.last n)) i.castSucc).trans Fin.predAbove_last_castSucc

/-- The last codegeneracy sends the last vertex to the last vertex. -/
@[simp]
theorem σ_last_apply_last (n : ℕ) :
    (σ (Fin.last n)).toOrderHom (Fin.last (n + 1)) = Fin.last n :=
  (congrFun (coe_σ (Fin.last n)) (Fin.last (n + 1))).trans Fin.predAbove_right_last

/-- Transport along an object equality in `SimplexCategory` preserves vertex indices. -/
lemma eqToHom_toOrderHom_val {x y : SimplexCategory} (h : x = y) (i : Fin (x.len + 1)) :
    ((eqToHom h).toOrderHom i).val = i.val := by
  subst h
  rfl

/-- Reversal takes a constant ordinal map to the constant map at the reversed vertex. -/
@[simp]
lemma rev_map_const (m n : SimplexCategory) (i : Fin (n.len + 1)) :
    rev.map (const m n i) = const m n i.rev := by
  -- Both sides evaluate to the same constant vertex function.
  ext j : 3
  rfl

/-- The retraction `i ↦ min i j` of a finite ordinal onto its initial segment through `j`. -/
def minRetraction {m : SimplexCategory} (j : Fin (m.len + 1)) : m ⟶ m :=
  Hom.mk ⟨fun i ↦ min i j, fun _ _ h ↦ min_le_min_right j h⟩

/-- The vertex map of the initial-segment retraction is minimum with its endpoint. -/
@[simp]
lemma minRetraction_apply {m : SimplexCategory} (j i : Fin (m.len + 1)) :
    (minRetraction j).toOrderHom i = min i j :=
  (rfl)

/-- The retraction `i ↦ max i j` of a finite ordinal onto its final segment starting at `j`. -/
def maxRetraction {m : SimplexCategory} (j : Fin (m.len + 1)) : m ⟶ m :=
  rev.map (minRetraction j.rev)

/-- The final-segment retraction is obtained by reversing the initial-segment retraction. -/
lemma maxRetraction_def {m : SimplexCategory} (j : Fin (m.len + 1)) :
    maxRetraction j = rev.map (minRetraction j.rev) :=
  (rfl)

/-- The vertex map of the final-segment retraction is maximum with its endpoint. -/
@[simp]
lemma maxRetraction_apply {m : SimplexCategory} (j i : Fin (m.len + 1)) :
    (maxRetraction j).toOrderHom i = max i j := by
  simp only [maxRetraction, rev_map_apply, minRetraction_apply, Fin.rev_anti.map_min, Fin.rev_rev]

end SimplexCategory

namespace CategoryTheory.WideSubcategory

/-- Conjugating a morphism in a wide subcategory of `SimplexCategory` by `eqToHom` preserves
vertex values, casting the input vertex along the domain equality. -/
lemma eqToHom_comp_comp_eqToHom_toOrderHom_val
    {P : MorphismProperty SimplexCategory} [P.IsMultiplicative]
    {X X' Y Y' : WideSubcategory P}
    (hX : X' = X) (hY : Y = Y') (f : X ⟶ Y) (j : Fin (X'.obj.len + 1)) :
    ((eqToHom hX ≫ f ≫ eqToHom hY).hom.toOrderHom j).val =
      (f.hom.toOrderHom (j.cast (congrArg (fun Z ↦ Z.obj.len + 1) hX))).val := by
  subst hX hY
  simp

end CategoryTheory.WideSubcategory
