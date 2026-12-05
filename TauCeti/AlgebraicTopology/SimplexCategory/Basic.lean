/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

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

/-- Evaluating a face map `δ i` on a vertex `j` gives `i.succAbove j`. -/
lemma toOrderHom_δ_apply {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (δ i).toOrderHom j = i.succAbove j := rfl

/-- Evaluating a degeneracy map `σ i` on a vertex `j` gives `i.predAbove j`. -/
lemma toOrderHom_σ_apply {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (σ i).toOrderHom j = i.predAbove j := rfl

/-- Numeric vertex formula for a face map `δ i`. -/
lemma toOrderHom_δ_val {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    ((δ i).toOrderHom k).val = if k.val < i.val then k.val else k.val + 1 := by
  rw [toOrderHom_δ_apply]
  by_cases h : k.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt i k h]
    simp only [Fin.lt_def, Fin.val_castSucc] at h
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc i k (not_lt.mp h)]
    simp only [Fin.lt_def, Fin.val_castSucc] at h
    simp [h]

/-- Numeric vertex formula for a degeneracy map `σ i`. -/
lemma toOrderHom_σ_val {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    ((σ i).toOrderHom k).val = if k.val ≤ i.val then k.val else k.val - 1 := by
  rw [toOrderHom_σ_apply]
  by_cases h : k ≤ i.castSucc
  · rw [Fin.predAbove_of_le_castSucc i k h]
    simp only [Fin.le_def, Fin.val_castSucc] at h
    simp [h]
  · rw [Fin.predAbove_of_castSucc_lt i k (not_le.mp h)]
    simp only [Fin.le_def, Fin.val_castSucc] at h
    simp [h]

/-- Morphisms in `SimplexCategory` between equal objects are heterogeneously equal when their
vertex maps agree numerically. -/
lemma hom_heq_of_toOrderHom_val {X₁ Y₁ X₂ Y₂ : SimplexCategory}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (h : ∀ k : Fin (X₁.len + 1),
      (f.toOrderHom k).val = (g.toOrderHom (Fin.cast (congrArg (fun T ↦ T.len + 1) hX) k)).val) :
    HEq f g := by
  subst hX hY
  apply heq_of_eq
  apply Hom.ext; apply DFunLike.ext; intro k; apply Fin.ext
  exact h k

/-- Face maps in equal dimensions with numerically equal omitted indices are heterogeneously
equal. -/
lemma δ_heq_of_eq {n m : ℕ} (h : n = m) {i : Fin (n + 2)} {j : Fin (m + 2)}
    (hij : i.val = j.val) : HEq (δ i) (δ j) := by
  subst h
  exact heq_of_eq (congrArg δ (Fin.ext hij))

/-- Degeneracy maps in equal dimensions with numerically equal collapsed indices are
heterogeneously equal. -/
lemma σ_heq_of_eq {n m : ℕ} (h : n = m) {i : Fin (n + 1)} {j : Fin (m + 1)}
    (hij : i.val = j.val) : HEq (σ i) (σ j) := by
  subst h
  exact heq_of_eq (congrArg σ (Fin.ext hij))

/-- Transport along an object equality in `SimplexCategory` preserves vertex indices. -/
lemma eqToHom_toOrderHom_val {x y : SimplexCategory} (h : x = y) (i : Fin (x.len + 1)) :
    ((eqToHom h).toOrderHom i).val = i.val := by
  subst h
  rfl

end SimplexCategory
