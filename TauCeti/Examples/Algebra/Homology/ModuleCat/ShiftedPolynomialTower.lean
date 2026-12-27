/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.CategoryTheory.Functor.ProZero
public import Mathlib.Algebra.Homology.Homotopy

/-!
# A tower of shifted polynomial complexes

The example in EnhancedDerivedSheaves E2:towers.2 uses a polynomial generator of degree
`-2`. For a commutative domain `K`, `shiftedPolynomialTower` has terms `K[X][2(n+1)]`
with zero differentials. Its cohomology towers are pro-zero by
`isProZero_shiftedPolynomialTower_homology`, but no transition is null-homotopic by
`shiftedPolynomialTower_not_nullHomotopic`. This calculation is in complexes of
`K)-modules and does not identify an enhanced Amitsur tower.
-/

public section

noncomputable section

open CategoryTheory Limits Polynomial Opposite

namespace TauCeti

variable (K : Type*) [CommRing K]

/-- The submodule of polynomials of degree `i` after shifting by `2n`. -/
def shiftedPolynomialPiece (n : ℕ) (i : ℤ) : Submodule K K[X] :=
  Submodule.span K {p | ∃ k : ℕ, i = -2 * ((k : ℤ) + n) ∧ p = X ^ k}

/-- The shifted polynomial complex with zero differential. -/
@[expose] def shiftedPolynomialComplex (n : ℕ) : CochainComplex (ModuleCat K) ℤ where
  X i := ModuleCat.of K (shiftedPolynomialPiece K n i)
  d _ _ := 0

/-- Multiplication by `X^(m-n)` from the shift by `2m` to the shift by `2n`. -/
def shiftedPolynomialMap {m n : ℕ} (h : n ≤ m) :
    shiftedPolynomialComplex K m ⟶ shiftedPolynomialComplex K n where
  f i := ModuleCat.ofHom ((LinearMap.mulLeft K (X ^ (m - n))).restrict
    (p := shiftedPolynomialPiece K m i) (q := shiftedPolynomialPiece K n i) (by
      intro p hp
      refine (Submodule.span_le (s := {p | ∃ k : ℕ, i = -2 * ((k : ℤ) + m) ∧ p = X ^ k})
        (p := (shiftedPolynomialPiece K n i).comap
        (LinearMap.mulLeft K (X ^ (m - n))))).mpr ?_ hp
      rintro _ ⟨k, hk, rfl⟩
      exact Submodule.subset_span ⟨m - n + k, by omega, (pow_add _ _ _).symm⟩))
  comm' _ _ _ := by simp [shiftedPolynomialComplex]

/-- On each component the transition multiplies the underlying polynomial by the
power corresponding to the difference of the shifts. -/
lemma shiftedPolynomialMap_f_apply {m n : ℕ} (h : n ≤ m) (i : ℤ)
    (x : shiftedPolynomialPiece K m i) :
    (((shiftedPolynomialMap K h).f i).hom x : shiftedPolynomialPiece K n i).val =
      X ^ (m - n) * x.val :=
  (rfl)

/-- The inverse system of positive shifts, with successive maps multiplication by `X`. -/
def shiftedPolynomialTower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat K) ℤ where
  obj n := shiftedPolynomialComplex K (n.unop + 1)
  map f := shiftedPolynomialMap K (Nat.succ_le_succ (leOfHom f.unop))
  map_id n := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    refine (shiftedPolynomialMap_f_apply K (le_refl _) i x).trans ?_
    rw [Nat.sub_self, pow_zero, one_mul]
    rfl
  map_comp {l m n} f g := by
    have hf := leOfHom f.unop
    have hg := leOfHom g.unop
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    have h₁ := Nat.succ_le_succ hf
    have h₂ := Nat.succ_le_succ hg
    have h₃ := h₂.trans h₁
    have inner := shiftedPolynomialMap_f_apply K h₁ i x
    have outer := shiftedPolynomialMap_f_apply K h₂ i (((shiftedPolynomialMap K h₁).f i).hom x)
    refine (shiftedPolynomialMap_f_apply K h₃ i x).trans ?_
    refine Eq.trans ?_ (outer.trans
      (congrArg (fun p ↦ X ^ (m.unop + 1 - (n.unop + 1)) * p) inner)).symm
    rw [← mul_assoc, ← pow_add]
    rw [show l.unop + 1 - (n.unop + 1) = m.unop + 1 - (n.unop + 1) +
      (l.unop + 1 - (m.unop + 1)) by omega]

/-- In a fixed degree the terms eventually vanish, so the cohomology tower is pro-zero. -/
theorem isProZero_shiftedPolynomialTower_homology (i : ℤ) :
    (shiftedPolynomialTower K ⋙ HomologicalComplex.homologyFunctor _ _ i).IsProZero := by
  apply (Functor.isProZero_iff_forall_exists_le _).mpr
  intro n
  refine ⟨n + i.natAbs, Nat.le_add_right _ _, ?_⟩
  apply HomologicalComplex.homologyMap_eq_zero_of_f_eq_zero
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x.val = 0 := by
    have h : shiftedPolynomialPiece K (n + i.natAbs + 1) i ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, rfl⟩
      omega
    exact (Submodule.mem_bot K).mp (h x.property)
  have hx' : x = 0 := Subtype.ext hx
  rw [hx', map_zero, map_zero]

/-- The map on the constant monomial is the nonzero power `X^(m-n)`, including
the augmentation to the unshifted complex when `n = 0`. -/
theorem shiftedPolynomialMap_ne_zero [IsDomain K] {m n : ℕ} (h : n ≤ m) :
    shiftedPolynomialMap K h ≠ 0 := by
  intro e
  let i := -2 * (m : ℤ)
  let x : shiftedPolynomialPiece K m i :=
    ⟨1, Submodule.subset_span ⟨0, by simp [i], by simp⟩⟩
  have he := congrArg (fun f : shiftedPolynomialComplex K m ⟶ shiftedPolynomialComplex K n ↦
    ((f.f i).hom x : shiftedPolynomialPiece K n i).val) e
  apply pow_ne_zero (m - n) (X_ne_zero (R := K))
  have hz : ((0 : shiftedPolynomialComplex K m ⟶ shiftedPolynomialComplex K n).f i).hom x =
      (0 : shiftedPolynomialPiece K n i) := (rfl)
  exact (mul_one _).symm.trans ((shiftedPolynomialMap_f_apply K h i x).symm.trans
    (he.trans (congrArg Subtype.val hz)))

/-- No transition in the tower is null-homotopic over a domain. -/
theorem shiftedPolynomialTower_not_nullHomotopic [IsDomain K] {m n : ℕᵒᵖ} (f : m ⟶ n) :
    IsEmpty (Homotopy ((shiftedPolynomialTower K).map f) 0) := by
  refine ⟨fun h ↦ shiftedPolynomialMap_ne_zero K (Nat.succ_le_succ (leOfHom f.unop)) ?_⟩
  apply HomologicalComplex.hom_ext
  intro i
  have hc := h.comm i
  rw [dNext, AddMonoidHom.mk'_apply, prevD, AddMonoidHom.mk'_apply] at hc
  have hd (n : ℕᵒᵖ) (i j : ℤ) : ((shiftedPolynomialTower K).obj n).d i j = 0 := (rfl)
  rw [hd, hd, zero_comp, comp_zero] at hc
  let z : (shiftedPolynomialComplex K (m.unop + 1)).X i ⟶
      (shiftedPolynomialComplex K (n.unop + 1)).X i := 0
  have h₁ : z + z + z = z + z := congrArg (· + z) (zero_add z)
  have h₂ : z + z = z := zero_add z
  exact Eq.trans hc (Eq.trans h₁ h₂)

end TauCeti
