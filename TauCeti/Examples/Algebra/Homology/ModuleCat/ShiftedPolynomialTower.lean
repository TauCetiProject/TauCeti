/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.CategoryTheory.Functor.ProZero

/-!
# A tower of shifted polynomial complexes

Give the generator of `K[X]` degree `-2` over a commutative ring `K`.
The tower `shiftedPolynomialTower` of complexes of `K`-modules has terms `K[X][2(n+1)]`
with zero differentials. Its cohomology is pro-zero in each fixed degree
(`isProZero_shiftedPolynomialTower_homology`). Over a nontrivial ring no transition
is null-homotopic (`isEmpty_homotopy_shiftedPolynomialTower_map_zero`). This also holds
for transitions to the unshifted complex (`isEmpty_homotopy_shiftedPolynomialMap_zero`).
Thus degreewise pro-vanishing need not imply pro-vanishing in the homotopy category.
-/

public section

noncomputable section

open CategoryTheory Limits Polynomial Opposite

namespace TauCeti

variable (K : Type*) [CommRing K]

/-- The submodule of polynomials of degree `i` after shifting by `2n`. -/
def shiftedPolynomialPiece (n : ℕ) (i : ℤ) : Submodule K K[X] :=
  AddMonoidAlgebra.gradeBy K (fun k : ℕ ↦ -2 * ((k : ℤ) + n)) i

/-- Membership means that each nonzero coefficient has the prescribed shifted degree. -/
@[simp]
lemma mem_shiftedPolynomialPiece_iff {n : ℕ} {i : ℤ} {p : K[X]} :
    p ∈ shiftedPolynomialPiece K n i ↔ ∀ k, p.coeff k ≠ 0 → -2 * ((k : ℤ) + n) = i := by
  rw [shiftedPolynomialPiece]
  simp

/-- Each power of the generator belongs to its shifted degree. -/
lemma X_pow_mem_shiftedPolynomialPiece (n k : ℕ) :
    (X ^ k : K[X]) ∈ shiftedPolynomialPiece K n (-2 * ((k : ℤ) + n)) := by
  rw [X_pow_eq_monomial, shiftedPolynomialPiece]
  exact AddMonoidAlgebra.single_mem_gradeBy _ k 1

/-- A piece vanishes if its degree is not the shifted degree of any monomial. -/
lemma shiftedPolynomialPiece_eq_bot_of_forall_ne {n : ℕ} {i : ℤ}
    (h : ∀ k : ℕ, -2 * ((k : ℤ) + n) ≠ i) : shiftedPolynomialPiece K n i = ⊥ := by
  rw [shiftedPolynomialPiece]
  exact AddMonoidAlgebra.gradeBy_eq_bot K h

/-- The shifted polynomial complex with zero differential. The abbreviation lets the
component formula take elements of the polynomial submodule directly. -/
abbrev shiftedPolynomialComplex (n : ℕ) : CochainComplex (ModuleCat K) ℤ :=
  HomologicalComplex.graded (.up ℤ) fun i ↦ ModuleCat.of K (shiftedPolynomialPiece K n i)

/-- The term in degree `i` is the corresponding shifted piece. -/
@[simp]
lemma shiftedPolynomialComplex_X (n : ℕ) (i : ℤ) :
    (shiftedPolynomialComplex K n).X i = ModuleCat.of K (shiftedPolynomialPiece K n i) :=
  (rfl)

/-- All differentials in the shifted complex vanish. -/
@[simp]
lemma shiftedPolynomialComplex_d (n : ℕ) (i j : ℤ) :
    (shiftedPolynomialComplex K n).d i j = 0 :=
  (rfl)

/-- Multiplication by `X^(m-n)` from the shift by `2m` to the shift by `2n`. -/
def shiftedPolynomialMap {m n : ℕ} (h : n ≤ m) :
    shiftedPolynomialComplex K m ⟶ shiftedPolynomialComplex K n :=
  HomologicalComplex.gradedMap (.up ℤ)
    (E₁ := fun i ↦ ModuleCat.of K (shiftedPolynomialPiece K m i))
    (E₂ := fun i ↦ ModuleCat.of K (shiftedPolynomialPiece K n i)) fun i ↦
    ModuleCat.ofHom ((LinearMap.mulLeft K (X ^ (m - n))).restrict
      (p := shiftedPolynomialPiece K m i) (q := shiftedPolynomialPiece K n i) (by
        intro p hp
        apply (mem_shiftedPolynomialPiece_iff K).mpr
        intro k hk
        rw [LinearMap.mulLeft_apply, Polynomial.coeff_X_pow_mul'] at hk
        split at hk
        · have hd := (mem_shiftedPolynomialPiece_iff K).mp hp (k - (m - n)) hk
          omega
        · exact (hk rfl).elim))

/-- A transition multiplies the underlying polynomial by the shift difference power. -/
@[simp]
lemma shiftedPolynomialMap_f_apply {m n : ℕ} (h : n ≤ m) (i : ℤ)
    (x : shiftedPolynomialPiece K m i) :
    (((shiftedPolynomialMap K h).f i).hom x : shiftedPolynomialPiece K n i).val =
      X ^ (m - n) * x.val := by
  rw [shiftedPolynomialMap, HomologicalComplex.gradedMap_f]
  -- The restricted multiplication has the same underlying value as multiplication.
  rfl

/-- For the transition laws it suffices to compare underlying polynomials in each degree. -/
private lemma shiftedPolynomial_hom_ext {m n : ℕ}
    {f g : shiftedPolynomialComplex K m ⟶ shiftedPolynomialComplex K n}
    (h : ∀ i (x : shiftedPolynomialPiece K m i),
      ((f.f i).hom x : shiftedPolynomialPiece K n i).val =
        ((g.f i).hom x : shiftedPolynomialPiece K n i).val) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (h i x))

/-- The transition from a shift to itself is the identity. -/
@[simp]
lemma shiftedPolynomialMap_refl (n : ℕ) :
    shiftedPolynomialMap K (le_refl n) = 𝟙 (shiftedPolynomialComplex K n) := by
  apply shiftedPolynomial_hom_ext
  intro i x
  rw [shiftedPolynomialMap_f_apply, Nat.sub_self, pow_zero, one_mul]
  rw [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]

/-- Two successive transitions compose to the direct transition. -/
@[reassoc (attr := simp)]
lemma shiftedPolynomialMap_comp {l m n : ℕ} (h₁ : m ≤ l) (h₂ : n ≤ m) :
    shiftedPolynomialMap K h₁ ≫ shiftedPolynomialMap K h₂ =
      shiftedPolynomialMap K (h₂.trans h₁) := by
  apply shiftedPolynomial_hom_ext
  intro i x
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [shiftedPolynomialMap_f_apply K h₂, shiftedPolynomialMap_f_apply K h₁,
    shiftedPolynomialMap_f_apply K (h₂.trans h₁)]
  have he : m - n + (l - m) = l - n := by omega
  rw [← mul_assoc, ← pow_add, he]

/-- The tower of positive shifts. Its abbreviation lets the map equation refer to
the transition between the corresponding shifted complexes without transports. -/
abbrev shiftedPolynomialTower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat K) ℤ where
  obj n := shiftedPolynomialComplex K (n.unop + 1)
  map f := shiftedPolynomialMap K (Nat.succ_le_succ (leOfHom f.unop))
  map_id n := shiftedPolynomialMap_refl K (n.unop + 1)
  map_comp f g := (shiftedPolynomialMap_comp K (Nat.succ_le_succ (leOfHom f.unop))
    (Nat.succ_le_succ (leOfHom g.unop))).symm

/-- The tower starts at shift two and increases the shift by two at every step. -/
@[simp]
lemma shiftedPolynomialTower_obj (n : ℕᵒᵖ) :
    (shiftedPolynomialTower K).obj n = shiftedPolynomialComplex K (n.unop + 1) :=
  (rfl)

/-- The tower maps are the transitions between the corresponding positive shifts. -/
@[simp]
lemma shiftedPolynomialTower_map {m n : ℕᵒᵖ} (f : m ⟶ n) :
    (shiftedPolynomialTower K).map f = shiftedPolynomialMap K (Nat.succ_le_succ (leOfHom f.unop)) :=
  (rfl)

/-- For each integer `i`, the tower of degree-`i` cohomology modules is pro-zero. -/
theorem isProZero_shiftedPolynomialTower_homology (i : ℤ) :
    (shiftedPolynomialTower K ⋙ HomologicalComplex.homologyFunctor _ _ i).IsProZero := by
  apply (Functor.isProZero_iff_forall_exists_le _).mpr
  intro n
  refine ⟨n + i.natAbs, Nat.le_add_right _ _, ?_⟩
  rw [Functor.comp_map, shiftedPolynomialTower_map]
  apply HomologicalComplex.homologyMap_eq_zero_of_f_eq_zero
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hb : shiftedPolynomialPiece K (n + i.natAbs + 1) i = ⊥ :=
    shiftedPolynomialPiece_eq_bot_of_forall_ne K (by intro k; omega)
  have hx : x = 0 := Subtype.ext ((Submodule.mem_bot K).mp (hb.le x.property))
  rw [hx, map_zero, map_zero]

/-- Over a nontrivial ring every transition is nonzero, including the maps to shift zero. -/
theorem shiftedPolynomialMap_ne_zero [Nontrivial K] {m n : ℕ} (h : n ≤ m) :
    shiftedPolynomialMap K h ≠ 0 := by
  intro e
  let i := -2 * (m : ℤ)
  let x : shiftedPolynomialPiece K m i :=
    ⟨1, by simpa [i] using X_pow_mem_shiftedPolynomialPiece K m 0⟩
  have he := congrArg (fun f : shiftedPolynomialComplex K m ⟶ shiftedPolynomialComplex K n ↦
    ((f.f i).hom x : shiftedPolynomialPiece K n i).val) e
  apply (monic_X_pow (R := K) (m - n)).ne_zero
  dsimp only at he
  rw [shiftedPolynomialMap_f_apply, HomologicalComplex.zero_f, ModuleCat.hom_zero,
    LinearMap.zero_apply] at he
  simpa only [x, mul_one, Submodule.coe_zero] using he

/-- Over a nontrivial ring no transition is null-homotopic, even when the target is unshifted. -/
theorem isEmpty_homotopy_shiftedPolynomialMap_zero [Nontrivial K] {m n : ℕ} (h : n ≤ m) :
    IsEmpty (Homotopy (shiftedPolynomialMap K h) 0) := by
  refine ⟨fun H ↦ shiftedPolynomialMap_ne_zero K h ?_⟩
  apply HomologicalComplex.hom_ext
  intro i
  exact H.f_eq_of_dFrom_eq_zero_of_dTo_eq_zero (shiftedPolynomialComplex_d K _ _ _)
    (shiftedPolynomialComplex_d K _ _ _)

/-- Over a nontrivial ring no transition in the tower is null-homotopic. -/
theorem isEmpty_homotopy_shiftedPolynomialTower_map_zero [Nontrivial K] {m n : ℕᵒᵖ}
    (f : m ⟶ n) : IsEmpty (Homotopy ((shiftedPolynomialTower K).map f) 0) := by
  rw [shiftedPolynomialTower_map]
  exact isEmpty_homotopy_shiftedPolynomialMap_zero K _

end TauCeti
