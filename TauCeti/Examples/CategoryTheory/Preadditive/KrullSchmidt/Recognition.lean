/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Mat
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.Algebra.Category.FGModuleCat.Residue.Indecomposable
public import TauCeti.Algebra.Category.ModuleCat.FreeFinite
public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.FullSubcategory
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
public import TauCeti.CategoryTheory.Preadditive.SingleObj
public import TauCeti.Data.ZMod.LocalRing
public import TauCeti.RingTheory.Idempotents.Corner.Local

/-!
# Tests: summand decompositions and the recognition of Krull-Schmidt categories

Checks of the summand decomposition
`TauCeti.exists_completeOrthogonalIdempotents_isLocalRing_corner_end`, of the recognition theorem
`TauCeti.isKrullSchmidt_of_module_finite` and of the closure of Krull-Schmidt categories under full
subcategories.

* For a zero object the family of idempotents is empty.
* In `mod (ℤ/p²ℤ)`, `ℤ/pℤ ⊞ ℤ/p²ℤ` gets the two projections onto its summands, and
  `mod (ℤ/p²ℤ)` is recognized as Krull-Schmidt.
* In the one-object category with endomorphism ring `k × k`, the identity is `(1, 0) + (0, 1)` with
  local corners, but `(1, 0)` does not split. Its additive hull `Mat_` still does not split
  `(1, 0)`, and the Karoubi envelope of `Mat_` is recognized as Krull-Schmidt.
* The finitely generated free modules over `k × k` have finite biproducts and finitely generated
  Hom modules over `k × k`, but they are not idempotent complete, not closed under direct summands
  and not Krull-Schmidt.
* The full subcategory of zero objects is closed under isomorphisms, finite biproducts and direct
  summands, and is Krull-Schmidt with only the empty decomposition.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u

/-! ### Summand decomposition -/

/-- **For `X = 0` the family of idempotents is empty**: the corners of the zero ring `End 0` are
zero, so none of them is local. -/
example {C : Type*} [Category* C] [Preadditive C] {X : C} (hX : IsZero X) {n : ℕ}
    {f : Fin n → End X} (hf : CompleteOrthogonalIdempotents f)
    (hl : ∀ i, IsLocalRing (hf.idem i).Corner) : n = 0 := by
  have : Subsingleton (End X) := ⟨fun a b ↦ End.ext (hX.eq_of_src _ _)⟩
  refine Nat.eq_zero_of_not_pos fun h ↦ ?_
  have : Nontrivial (Subsemigroup.corner (f ⟨0, h⟩)) := (hl ⟨0, h⟩).toNontrivial
  exact not_subsingleton (Subsemigroup.corner (f ⟨0, h⟩)) inferInstance

section ZModPrimeSq

variable (p : ℕ) [Fact p.Prime]

/-- In `mod (ℤ/p²ℤ)`, `X = ℤ/pℤ ⊞ ℤ/p²ℤ` gets two idempotents, the projections onto the two
summands, with local corners. -/
example : ∃ hf : CompleteOrthogonalIdempotents (![End.of (biprod.fst ≫ biprod.inl),
      End.of (biprod.snd ≫ biprod.inr)] : Fin 2 →
        End (residueFG (ZMod (p ^ 2)) ⊞ FGModuleCat.of (ZMod (p ^ 2)) (ZMod (p ^ 2)))),
    ∀ i, IsLocalRing (hf.idem i).Corner := by
  have hloc {Y : FGModuleCat.{0} (ZMod (p ^ 2))} (hY : Indecomposable Y) : IsLocalRing (End Y) :=
    FGModuleCat.isLocalRing_end_of_indecomposable ((FGModuleCat.indecomposable_obj_iff _).2 hY)
  have := hloc (indecomposable_residueFG (ZMod (p ^ 2)))
  have := hloc (FGModuleCat.indecomposable_self (ZMod (p ^ 2)))
  let hf : CompleteOrthogonalIdempotents (![End.of (biprod.fst ≫ biprod.inl),
      End.of (biprod.snd ≫ biprod.inr)] : Fin 2 →
        End (residueFG (ZMod (p ^ 2)) ⊞ FGModuleCat.of (ZMod (p ^ 2)) (ZMod (p ^ 2)))) :=
    ⟨⟨fun i ↦ by fin_cases i <;> exact End.ext (by simp),
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij | exact End.ext (by simp)⟩,
      End.ext (by simp [Fin.sum_univ_two])⟩
  refine ⟨hf, fun i ↦ ?_⟩
  fin_cases i
  · exact (IsIdempotentElem.endRingEquivCorner (hf.idem 0) biprod.inl biprod.fst (by simp)
      rfl).isLocalRing
  · exact (IsIdempotentElem.endRingEquivCorner (hf.idem 1) biprod.inr biprod.snd (by simp)
      rfl).isLocalRing

/-- **`mod (ℤ/p²ℤ)` is recognized**: it is idempotent complete, has finite biproducts, and its Hom
modules are finitely generated over the commutative Artinian ring `ℤ/p²ℤ`. Its indecomposables
`ℤ/p²ℤ` and `ℤ/pℤ` have lengths `2` and `1`
(`TauCeti.length_self_eq_two_of_maximalIdeal_eq_span`, `Ideal.length_quotient_eq_one`). -/
example : IsKrullSchmidt (FGModuleCat.{0} (ZMod (p ^ 2))) :=
  isKrullSchmidt_of_module_finite (ZMod (p ^ 2))

end ZModPrimeSq

section KTimesK

variable (k : Type u) [Field k]

/-- In the one-object category with endomorphism ring `k × k`, the identity is the sum of the
idempotents `(1, 0)` and `(0, 1)`, and their corners are local. -/
example : ∃ hf : CompleteOrthogonalIdempotents (![End.of ((1, 0) : k × k),
      End.of ((0, 1) : k × k)] : Fin 2 → End (SingleObj.star (k × k))),
    ∀ i, IsLocalRing (hf.idem i).Corner := by
  let φ := SingleObj.toEndRingEquiv (k × k)
  have : IsArtinianRing (End (SingleObj.star (k × k))) := φ.isArtinianRing
  have hφ (x : k × k) : End.of x = φ x := (SingleObj.toEndRingEquiv_apply _ x).symm
  have h01 (a : k) (ha : a * a = a) : a = 0 ∨ a = 1 := IsIdempotentElem.iff_eq_zero_or_one.1 ha
  -- The only idempotents below `(1, 0)` are `0` and `(1, 0)`, and similarly for `(0, 1)`.
  have key (e : k × k) (he : e = (1, 0) ∨ e = (0, 1)) :
      IsPrimitiveIdempotent (End.of (X := SingleObj.star (k × k)) e) := by
    rw [hφ]
    refine isPrimitiveIdempotent_of_eq_zero_or_eq ((?_ : IsIdempotentElem e).map φ) ?_
      fun f hf h1 _ ↦ ?_
    · rcases he with rfl | rfl <;> simp [IsIdempotentElem]
    · rw [map_ne_zero_iff φ φ.injective]
      rcases he with rfl | rfl <;> simp [Prod.ext_iff]
    · obtain ⟨x, rfl⟩ := φ.surjective f
      have hx : x * x = x := φ.injective (by rw [map_mul]; exact hf)
      rw [← map_mul, φ.injective.eq_iff] at h1
      rw [map_eq_zero_iff φ φ.injective, φ.injective.eq_iff]
      obtain ⟨x₁, x₂⟩ := x
      rcases he with rfl | rfl
      · obtain rfl : x₂ = 0 := by simpa using (Prod.ext_iff.1 h1).2.symm
        rcases h01 x₁ (Prod.ext_iff.1 hx).1 with rfl | rfl <;> simp
      · obtain rfl : x₁ = 0 := by simpa using (Prod.ext_iff.1 h1).1.symm
        rcases h01 x₂ (Prod.ext_iff.1 hx).2 with rfl | rfl <;> simp
  let hf : CompleteOrthogonalIdempotents (![End.of ((1, 0) : k × k),
      End.of ((0, 1) : k × k)] : Fin 2 → End (SingleObj.star (k × k))) :=
    ⟨⟨fun i ↦ by fin_cases i <;> simp [hφ, IsIdempotentElem, ← map_mul],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij | simp [hφ, ← map_mul]⟩,
      by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hφ]
        rw [← map_add, ← map_one φ]
        congr 1
        ext <;> simp⟩
  refine ⟨hf, fun i ↦ ?_⟩
  fin_cases i
  · exact (key _ (.inl rfl)).isLocalRing_corner
  · exact (key _ (.inr rfl)).isLocalRing_corner

/-- **The idempotent `(1, 0)` does not split in the one-object category on `k × k`**: a splitting
`i ≫ p = 𝟙`, `p ≫ i = (1, 0)` would make `(1, 0)` invertible, since `k × k` is commutative. So
this category is not idempotent complete. -/
example : ¬ IsIdempotentComplete (SingleObj (k × k)) := by
  intro h
  obtain ⟨_, i, e, hie, hei⟩ := h.idempotents_split (SingleObj.star _) ((1, 0) : k × k) (by
    rw [SingleObj.comp_as_mul]
    exact Prod.ext (mul_one 1) (mul_zero 0))
  rw [SingleObj.comp_as_mul, SingleObj.id_as_one] at hie
  rw [SingleObj.comp_as_mul] at hei
  -- The morphisms `i` and `e` are elements of the commutative ring `k × k`, so they commute.
  have h1 : ((1, 0) : k × k) = 1 := hei.symm.trans ((mul_comm (G := k × k) i e).trans hie)
  simpa using congrArg Prod.snd h1

/-- The additive hull `Mat_` of the one-object category on `k × k` has finite biproducts, but it
does not split `(1, 0)`: comparing traces, a splitting through an object with `n` summands would
give `(n, n) = (1, 0)` in `k × k`. -/
example : ¬ IsIdempotentComplete (Mat_ (SingleObj (k × k))) := by
  intro h
  let E := Mat_.embedding (SingleObj (k × k))
  obtain ⟨Y, i, p, hip, hpi⟩ := h.idempotents_split (E.obj (SingleObj.star _))
    (E.map ((1, 0) : k × k)) (by
      rw [← E.map_comp, SingleObj.comp_as_mul]
      exact congrArg E.map (Prod.ext (mul_one 1) (mul_zero 0)))
  -- The trace of `i ≫ p = 𝟙 Y` is `(n, n)`, and that of `p ≫ i = (1, 0)` is `(1, 0)`.
  -- Morphisms of `SingleObj (k × k)` are elements of `k × k`, composed by reversed multiplication.
  have htr : ∑ a, (i ≫ p) a a = ∑ b, (p ≫ i) b b := by
    simp only [Mat_.comp_apply, SingleObj.comp_as_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [hip, hpi] at htr
  simp only [Mat_.id_apply_self, SingleObj.id_as_one] at htr
  -- By definition of `Mat_.embedding`, `E.obj star` has the summand index `PUnit` and `E.map f`
  -- is the `1 × 1` matrix with entry `f`.
  have hE : ∑ b : (E.obj (SingleObj.star _)).ι, E.map ((1, 0) : k × k) b b =
      ∑ _b : PUnit, ((1, 0) : k × k) := rfl
  rw [hE, Fintype.sum_unique (ι := PUnit)] at htr
  have h : ∑ _a : Y.ι, (1 : k × k) = (1, 0) := htr
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_natCast, Prod.snd_natCast] at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

/-- The Karoubi envelope of `Mat_` of the one-object category on `k × k` is idempotent complete,
with finite biproducts and finite-dimensional Hom spaces over `k`, so it is Krull-Schmidt by the
recognition theorem. -/
example : IsKrullSchmidt (Idempotents.Karoubi (Mat_ (SingleObj (k × k)))) := by
  -- By definition, the morphisms of `SingleObj (k × k)` are the elements of `k × k`.
  have (X Y : SingleObj (k × k)) : Module.Finite k (X ⟶ Y) :=
    inferInstanceAs (Module.Finite k (k × k))
  exact isKrullSchmidt_of_module_finite k

/-- The finitely generated free modules over `k × k` form a category with finite biproducts whose
Hom modules are finitely generated over the commutative Artinian ring `k × k`. -/
example (X Y : (isFreeFiniteModule.{u} (k × k)).FullSubcategory) :
    Module.Finite (k × k) (X ⟶ Y) :=
  Module.Finite.equiv (M := X.obj →ₗ[k × k] Y.obj)
    (((ObjectProperty.ι _).homLinearEquiv (k × k) X Y).trans ModuleCat.homLinearEquiv).symm

/-- **The free modules over `k × k` are not closed under direct summands and not Krull-Schmidt**,
since they are not idempotent complete. So the recognition theorem needs idempotent completeness. -/
example : ¬ (isFreeFiniteModule.{u} (k × k)).IsStableUnderRetracts ∧
    ¬ IsKrullSchmidt (isFreeFiniteModule.{u} (k × k)).FullSubcategory :=
  ⟨fun _ ↦ not_isIdempotentComplete_isFreeFiniteModule_prod k k inferInstance,
    fun _ ↦ not_isIdempotentComplete_isFreeFiniteModule_prod k k inferInstance⟩

end KTimesK

section Zero

variable {C : Type*} [Category* C] [Preadditive C]

/-- The full subcategory `{0}` of zero objects is closed under isomorphisms, finite biproducts and
direct summands. -/
example : ObjectProperty.IsClosedUnderIsomorphisms (IsZero : ObjectProperty C) ∧
    ObjectProperty.IsClosedUnderFiniteProducts (IsZero : ObjectProperty C) ∧
    ObjectProperty.IsStableUnderRetracts (IsZero : ObjectProperty C) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The full subcategory `{0}` is Krull-Schmidt, and the empty decomposition is its only one: the
endomorphism ring of a zero object is not local. -/
example [HasFiniteBiproducts C] :
    IsKrullSchmidt (ObjectProperty.FullSubcategory (IsZero : ObjectProperty C)) ∧
    ∀ (X : ObjectProperty.FullSubcategory (IsZero : ObjectProperty C)) (n : ℕ)
      (Q : Fin n → ObjectProperty.FullSubcategory (IsZero : ObjectProperty C)),
      (∀ i, IsLocalRing (End (Q i))) → Nonempty (X ≅ ⨁ Q) → n = 0 := by
  have hZ (X : ObjectProperty.FullSubcategory (IsZero : ObjectProperty C)) : IsZero X :=
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X X.property
  refine ⟨⟨fun X ↦ ⟨0, isEmptyElim, isEmptyElim, ⟨(hZ X).iso (hZ _)⟩⟩⟩,
    fun X n Q hQ _ ↦ Nat.eq_zero_of_not_pos fun h ↦ ?_⟩
  have := (hQ ⟨0, h⟩).toNontrivial
  exact not_subsingleton (End (Q ⟨0, h⟩)) ⟨fun a b ↦ End.ext ((hZ _).eq_of_src _ _)⟩

end Zero

end TauCeti
