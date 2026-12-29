/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval

/-!
# Restricting simplicial operators to front faces

The front face `0, …, j` of `⦋n⦌` is the inclusion `SimplexCategory.subinterval 0 j : ⦋j⦌ ⟶ ⦋n⦌`. An
operator `f : ⦋m⦌ ⟶ ⦋n⦌` is monotone, so it maps the front face `0, …, j` to the front face
`0, …, f j`. The induced map `SimplexCategory.Hom.restrictFront f j : ⦋j⦌ ⟶ ⦋f j⦌` is functorial in
`f` and compatible with the inclusions of front faces. It describes the simplicial operators on
families of simplices indexed by the front faces of a simplex, as in the weighted nerve of a diagram
of simplicial sets.
-/

public section

open CategoryTheory Simplicial

namespace SimplexCategory.Hom

/-- The restriction of an operator `f : ⦋m⦌ ⟶ ⦋n⦌` to front faces: the map from the front face
`0, …, j` of `⦋m⦌` to the front face `0, …, f j` of `⦋n⦌` that `f` induces. -/
def restrictFront {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) : ⦋j⦌ ⟶ ⦋f.toOrderHom j⦌ :=
  mkHom
    { toFun i := ⟨f.toOrderHom (i.castLE j.isLt),
        Nat.lt_succ_of_le (f.toOrderHom.monotone (Fin.le_def.2 (Nat.le_of_lt_succ i.isLt)))⟩
      monotone' _ _ h := f.toOrderHom.monotone h }

@[simp]
lemma val_restrictFront_toOrderHom_apply {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1))
    (i : Fin (j + 1)) :
    ((restrictFront f j).toOrderHom i : ℕ) = f.toOrderHom (i.castLE j.isLt) := (rfl)

/-- The restriction of `f` to front faces, followed by the inclusion of the front face, is `f` on
the front face. -/
@[reassoc]
lemma restrictFront_comp_subinterval {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) :
    restrictFront f j ≫
        subinterval 0 (f.toOrderHom j) ((Nat.zero_add _).trans_le (f.toOrderHom j).is_le) =
      subinterval 0 j (by omega) ≫ f := by
  ext v : 3
  exact Fin.ext rfl

/-- Restrictions to front faces are compatible with the inclusions between front faces. -/
@[reassoc]
lemma subinterval_comp_restrictFront {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {i j : Fin (m + 1)} (h : i ≤ j) :
    subinterval 0 i (by simpa using h) ≫ restrictFront f j =
      restrictFront f i ≫ subinterval 0 (f.toOrderHom i)
        (by simpa using f.toOrderHom.monotone h) := by
  ext v : 3
  exact Fin.ext rfl

@[simp]
lemma restrictFront_id {n : ℕ} (j : Fin (n + 1)) : restrictFront (𝟙 ⦋n⦌) j = 𝟙 ⦋j⦌ := (rfl)

lemma restrictFront_comp {l m n : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (l + 1)) :
    restrictFront (f ≫ g) j = restrictFront f j ≫ restrictFront g (f.toOrderHom j) := (rfl)

end SimplexCategory.Hom
