/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.CategoryTheory.Pi.ContractNth
public import TauCeti.CategoryTheory.Pi.InsertNth
public import TauCeti.CategoryTheory.Pi.Multilinear

/-!
# Tensor powers of a functor

For a functor `F : C ⥤ D` into a monoidal category, `F.tensorPow n : (Fin n → C) ⥤ D` is the
`n`-fold tensor functor of `F`. It sends `(X₀, …, X_{n-1})` to
`F X₀ ⊗ (F X₁ ⊗ (⋯ ⊗ F X_{n-1}))`, nested to the right, and the empty tuple to `𝟙_ D`. The
identification `F ⊗ F.tensorPow n ≅ F.tensorPow (n + 1)`, pointwise in Mathlib's monoidal structure
on functor categories, is `Functor.tensorPowSuccIso'`, and holds by definition. Splitting off the
last factor instead, `F.tensorPow n ⊗ F ≅ F.tensorPow (n + 1)` is `Functor.tensorPowSuccIso`, built
from associators of `D`.

When `C` is monoidal and `F` is a monoidal functor, the tensor powers are compatible with the
two operations on tuples that the Davydov–Yetter cochain complex is built from:

* `TauCeti.piContractNth C i : (Fin (n + 1) → C) ⥤ (Fin n → C)` tensors the entries `i` and
  `i + 1` of a tuple together (Mathlib's `Fin.contractNth` with `⊗` as the operation), and
  `Functor.tensorPowContractNthIso F i` identifies `F.tensorPow n` at the contracted tuple with
  `F.tensorPow (n + 1)` at the original one, through the tensorator of `F` and associators of `D`;
* inserting the monoidal unit at position `i` (the contraction of an empty block) is identified
  with the identity of `F.tensorPow n` by `Functor.tensorPowInsertUnitIso F i`, through the unit
  isomorphism of `F` and the left unitor.

These identifications are coherent. Contracting twice, in either order, gives the same
identification up to the comparison `TauCeti.piContractNthContractNthHom` of the two contracted
tuples (`Functor.tensorPowContractNthIso_hom_app_comp_hom_app_succ`), by the associativity of the
tensorator of `F`. Contracting commutes with splitting off the last factor
(`Functor.tensorPowContractNthIso_hom_app_whiskerRight_comp_tensorPowSuccIso_hom_app`), and
contracting the last two entries is splitting them off and applying the inverse tensorator of `F`
(`Functor.tensorPowSuccIso_hom_app_comp_tensorPowContractNthIso_last_hom_app`). These are the
coherences behind the cosimplicial identities of the Davydov–Yetter complex.

Finally, varying one entry of the tuple and fixing the others (through `TauCeti.piInsertNth`),
the tensor power of an additive or `R`-linear functor is additive or `R`-linear in that slot,
provided the tensor product of `D` is. Equivalently, the action of the tensor power of an additive
`R`-linear functor on tuples of morphisms is `R`-multilinear
(`CategoryTheory.Functor.multilinear_tensorPow`).

## References

* A. M. Gainutdinov, J. Haferkamp and C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, §3.1, (3.4) and (3.5).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open TauCeti

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (F : C ⥤ D)

-- Exposed and implicitly reducible: morphisms out of `(F.tensorPow (n + 1)).obj X` are used as
-- morphisms out of `F.obj (X 0) ⊗ (F.tensorPow n).obj _` without rewriting the objects.
/-- The `n`-fold tensor functor of `F`, sending `(X₀, …, X_{n-1})` to
`F X₀ ⊗ (F X₁ ⊗ (⋯ ⊗ F X_{n-1}))` and the empty tuple to `𝟙_ D`. -/
@[implicit_reducible]
def tensorPow : (n : ℕ) → (Fin n → C) ⥤ D
  | 0 => (Functor.const _).obj (𝟙_ D)
  | n + 1 =>
    { obj X := F.obj (X 0) ⊗ (tensorPow n).obj fun j ↦ X j.succ
      map f := F.map (f 0) ⊗ₘ (tensorPow n).map fun j ↦ f j.succ
      map_id X := by
        rw [Pi.id_apply, F.map_id]
        exact (congrArg (𝟙 _ ⊗ₘ ·) ((tensorPow n).map_id _)).trans (id_tensorHom_id _ _)
      map_comp f g := by
        rw [Pi.comp_apply, F.map_comp, tensorHom_comp_tensorHom]
        exact congrArg (_ ⊗ₘ ·) ((tensorPow n).map_comp _ _) }

@[simp]
theorem tensorPow_zero_obj (X : Fin 0 → C) : (F.tensorPow 0).obj X = 𝟙_ D :=
  (rfl)

@[simp]
theorem tensorPow_succ_obj {n : ℕ} (X : Fin (n + 1) → C) :
    (F.tensorPow (n + 1)).obj X = F.obj (X 0) ⊗ (F.tensorPow n).obj fun j ↦ X j.succ :=
  (rfl)

@[simp]
theorem tensorPow_zero_map {X Y : Fin 0 → C} (f : X ⟶ Y) : (F.tensorPow 0).map f = 𝟙 (𝟙_ D) :=
  (rfl)

@[simp]
theorem tensorPow_succ_map {n : ℕ} {X Y : Fin (n + 1) → C} (f : X ⟶ Y) :
    (F.tensorPow (n + 1)).map f = F.map (f 0) ⊗ₘ (F.tensorPow n).map fun j ↦ f j.succ :=
  (rfl)

/-- The pointwise tensor product of `F`, applied to the first entry, with the `n`-fold tensor
functor, applied to the others, is the `(n + 1)`-fold tensor functor. The new factor is on the
left, unlike in the object-level `TauCeti.tensorPowSuccIso`, as in `pow_succ'`. -/
def tensorPowSuccIso' (n : ℕ) :
    (Pi.eval (fun _ ↦ C) 0 ⋙ F) ⊗ (Pi.comap (fun _ ↦ C) Fin.succ ⋙ F.tensorPow n) ≅
      F.tensorPow (n + 1) :=
  Iso.refl _

@[simp]
theorem tensorPowSuccIso'_hom_app (n : ℕ) (X : Fin (n + 1) → C) :
    (F.tensorPowSuccIso' n).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem tensorPowSuccIso'_inv_app (n : ℕ) (X : Fin (n + 1) → C) :
    (F.tensorPowSuccIso' n).inv.app X = 𝟙 _ :=
  (rfl)

/-- The pointwise tensor product of the `n`-fold tensor functor, applied to all entries but the
last, with `F`, applied to the last entry, is the `(n + 1)`-fold tensor functor. The new factor is
on the right, as in the object-level `TauCeti.tensorPowSuccIso`; unlike `tensorPowSuccIso'`,
this needs the associators of `D`. -/
def tensorPowSuccIso : (n : ℕ) →
    (Pi.comap (fun _ ↦ C) Fin.castSucc ⋙ F.tensorPow n) ⊗ (Pi.eval (fun _ ↦ C) (Fin.last n) ⋙ F) ≅
      F.tensorPow (n + 1)
  | 0 => NatIso.ofComponents (fun _ ↦ λ_ _ ≪≫ (ρ_ _).symm) fun {X Y} f ↦ by
      -- `change` exposes the definitional computation of both functors on `f`.
      change (𝟙 (𝟙_ D) ⊗ₘ F.map (f 0)) ≫ (λ_ _).hom ≫ (ρ_ _).inv =
        ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (F.map (f 0) ⊗ₘ 𝟙 (𝟙_ D))
      rw [id_tensorHom, leftUnitor_naturality_assoc, tensorHom_id, Category.assoc,
        rightUnitor_inv_naturality]
  | n + 1 => NatIso.ofComponents
      (fun X ↦ α_ _ _ _ ≪≫ whiskerLeftIso (F.obj (X 0)) ((tensorPowSuccIso n).app fun j ↦ X j.succ))
      fun {X Y} f ↦ by
        have h := (tensorPowSuccIso n).hom.naturality fun j ↦ f j.succ
        -- `change` exposes the definitional computation of both functors on `f`.
        change ((F.map (f 0) ⊗ₘ (F.tensorPow n).map fun j ↦ f j.castSucc.succ) ⊗ₘ
            F.map (f (Fin.last (n + 1)))) ≫ (α_ _ _ _).hom ≫
              F.obj (Y 0) ◁ (tensorPowSuccIso n).hom.app (fun j ↦ Y j.succ) =
          ((α_ _ _ _).hom ≫ F.obj (X 0) ◁ (tensorPowSuccIso n).hom.app fun j ↦ X j.succ) ≫
            (F.map (f 0) ⊗ₘ (F.tensorPow (n + 1)).map fun j ↦ f j.succ)
        rw [associator_naturality_assoc, Category.assoc, tensorHom_comp_whiskerLeft,
          whiskerLeft_comp_tensorHom]
        exact congrArg _ (congrArg (F.map (f 0) ⊗ₘ ·) h)

/-- For one entry, `tensorPowSuccIso` is the composite of unitors `𝟙_ D ⊗ F X₀ ≅ F X₀ ⊗ 𝟙_ D`. -/
@[simp]
theorem tensorPowSuccIso_zero_hom_app (X : Fin 1 → C) :
    (F.tensorPowSuccIso 0).hom.app X = (λ_ _).hom ≫ (ρ_ _).inv :=
  (rfl)

@[simp]
theorem tensorPowSuccIso_zero_inv_app (X : Fin 1 → C) :
    (F.tensorPowSuccIso 0).inv.app X = (ρ_ _).hom ≫ (λ_ _).inv :=
  (rfl)

/-- For `n + 2` entries, `tensorPowSuccIso` is an associator followed by `tensorPowSuccIso` for
the last `n + 1` entries, whiskered by `F` applied to the first entry. -/
@[simp]
theorem tensorPowSuccIso_succ_hom_app {n : ℕ} (X : Fin (n + 2) → C) :
    (F.tensorPowSuccIso (n + 1)).hom.app X =
      (α_ _ _ _).hom ≫ F.obj (X 0) ◁ (F.tensorPowSuccIso n).hom.app fun j ↦ X j.succ :=
  (rfl)

@[simp]
theorem tensorPowSuccIso_succ_inv_app {n : ℕ} (X : Fin (n + 2) → C) :
    (F.tensorPowSuccIso (n + 1)).inv.app X =
      F.obj (X 0) ◁ (F.tensorPowSuccIso n).inv.app (fun j ↦ X j.succ) ≫ (α_ _ _ _).inv :=
  (rfl)

/-- On a constant tuple, the tensor functor gives the tensor powers of `F.obj X`. -/
theorem tensorPow_obj_const (X : C) (n : ℕ) :
    (F.tensorPow n).obj (fun _ ↦ X) = TauCeti.tensorPow (F.obj X) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (F.obj X ⊗ ·) ih

/-- On a constant tuple of morphisms, the tensor functor gives the tensor power of the
image morphism. The equality is heterogeneous because the two object recursions are identified
by `tensorPow_obj_const`. -/
theorem tensorPow_map_const {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (F.tensorPow n).map (fun _ : Fin n ↦ f) ≍ TauCeti.tensorPowMap (F.map f) n := by
  induction n with
  | zero => simp [TauCeti.tensorPowMap_zero]
  | succ n ih =>
    simp only [tensorPow_succ_map, TauCeti.tensorPowMap_succ]
    congr! 1 <;> apply tensorPow_obj_const

/-- Varying the first entry of the tuple, the tensor functor whiskers `F` on the right. -/
theorem prod'_comp_piInsertNth_zero_comp_tensorPow_map {n : ℕ} (y : Fin n → C) {X X' : C}
    (f : X ⟶ X') :
    ((𝟭 C).prod' ((Functor.const C).obj y) ⋙ piInsertNth C 0 ⋙ F.tensorPow (n + 1)).map f =
      F.map f ▷ (F.tensorPow n).obj y := by
  -- The composite computes definitionally on `f`, through the recursions defining
  -- `piInsertNth` and `tensorPow`; `change` exposes the computed form. Rewriting with the map
  -- lemmas of `piInsertNth` instead leaves morphisms whose endpoints, such as
  -- `(piInsertNth C 0).obj p 0`, are only definitionally the expected objects, which `rw` rejects.
  change F.map f ⊗ₘ (F.tensorPow n).map (𝟙 y) = _
  rw [Functor.map_id, tensorHom_id]

/-- Varying the entry in slot `i.succ`, the tensor functor whiskers the slot-`i` functor of the
remaining entries on the left by `F` applied to the first entry. -/
theorem prod'_comp_piInsertNth_succ_comp_tensorPow_map {n : ℕ} (i : Fin (n + 1))
    (y : Fin (n + 1) → C) {X X' : C} (f : X ⟶ X') :
    ((𝟭 C).prod' ((Functor.const C).obj y) ⋙ piInsertNth C i.succ ⋙ F.tensorPow (n + 2)).map f =
      F.obj (y 0) ◁ ((𝟭 C).prod' ((Functor.const C).obj fun j ↦ y j.succ) ⋙ piInsertNth C i ⋙
        F.tensorPow (n + 1)).map f := by
  -- As above, `change` exposes the definitional computation of the composite on `f`.
  change F.map (𝟙 (y 0)) ⊗ₘ _ = _
  rw [Functor.map_id, id_tensorHom]
  -- Both sides are now `F.obj (y 0) ◁ _` of the same morphism, whose tuple is written once
  -- through the slot functor and once through its unfolding.
  rfl

/-- Varying the first entry of the tuple, the tensor functor is `F` followed by tensoring on the
right with the tensor power of the fixed entries. -/
private def tensorPowSlotZeroIso {n : ℕ} (y : Fin n → C) :
    F ⋙ tensorRight ((F.tensorPow n).obj y) ≅
      (𝟭 C).prod' ((Functor.const C).obj y) ⋙ piInsertNth C 0 ⋙ F.tensorPow (n + 1) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    rw [prod'_comp_piInsertNth_zero_comp_tensorPow_map]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Varying the entry in slot `i.succ`, the tensor functor is the slot-`i` functor of the remaining
entries followed by tensoring on the left with `F` applied to the first entry. -/
private def tensorPowSlotSuccIso {n : ℕ} (i : Fin (n + 1))
    (y : Fin (n + 1) → C) :
    ((𝟭 C).prod' ((Functor.const C).obj fun j ↦ y j.succ) ⋙ piInsertNth C i ⋙
        F.tensorPow (n + 1)) ⋙ tensorLeft (F.obj (y 0)) ≅
      (𝟭 C).prod' ((Functor.const C).obj y) ⋙ piInsertNth C i.succ ⋙ F.tensorPow (n + 2) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    rw [prod'_comp_piInsertNth_succ_comp_tensorPow_map]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

section Linear

variable [Preadditive C] [Preadditive D] [MonoidalPreadditive D]

/-- The tensor functor of an additive functor is additive in each slot. -/
instance additive_prod'_comp_piInsertNth_comp_tensorPow [F.Additive] {n : ℕ}
    (i : Fin (n + 1)) (y : Fin n → C) :
    ((𝟭 C).prod' ((Functor.const C).obj y) ⋙ piInsertNth C i ⋙ F.tensorPow (n + 1)).Additive := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact Functor.additive_of_iso (tensorPowSlotZeroIso F y)
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact Functor.additive_of_iso (tensorPowSlotZeroIso F y)
    | succ k =>
      have := ih k fun j ↦ y j.succ
      exact Functor.additive_of_iso (tensorPowSlotSuccIso F k y)

variable {R : Type*} [Semiring R] [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
  [MonoidalLinear R D]

/-- The tensor functor of an `R`-linear functor is `R`-linear in each slot. -/
instance linear_prod'_comp_piInsertNth_comp_tensorPow [F.Linear R] {n : ℕ}
    (i : Fin (n + 1)) (y : Fin n → C) :
    ((𝟭 C).prod' ((Functor.const C).obj y) ⋙ piInsertNth C i ⋙ F.tensorPow (n + 1)).Linear R := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact Functor.linear_of_iso R (tensorPowSlotZeroIso F y)
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact Functor.linear_of_iso R (tensorPowSlotZeroIso F y)
    | succ k =>
      have := ih k fun j ↦ y j.succ
      exact Functor.linear_of_iso R (tensorPowSlotSuccIso F k y)

/-- The tensor functor of an additive `R`-linear functor is `R`-multilinear: its action on
tuples of morphisms is `R`-linear in each entry. -/
instance multilinear_tensorPow [F.Additive] [F.Linear R] (n : ℕ) :
    (F.tensorPow n).Multilinear R := by
  induction n with
  | zero => exact ⟨fun _ j ↦ j.elim0, fun _ j ↦ j.elim0⟩
  | succ n ih =>
    -- Updating the entry `0` changes only the factor `F.map (f 0)`; updating the entry `k.succ`
    -- changes only the tensor power of the remaining entries, where `ih` applies.
    -- Both laws hold for any decidable equality on `Fin (n + 1)`; replace it by the canonical one,
    -- which `Fin.tail_update_succ` is stated with.
    constructor
    · intro inst X Y f j g h
      obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
      cases j using Fin.cases with
      | zero =>
        simp only [tensorPow_succ_map, Function.update_self, F.map_add,
          MonoidalPreadditive.add_tensor, Function.update_of_ne (Fin.succ_ne_zero _)]
      | succ k =>
        simp only [tensorPow_succ_map, Function.update_of_ne (Fin.succ_ne_zero k).symm]
        have hk (x : X k.succ ⟶ Y k.succ) : (fun j : Fin n ↦ Function.update f k.succ x j.succ) =
            Function.update (fun j ↦ f j.succ) k x :=
          Fin.tail_update_succ f k x
        rw [hk, hk, hk, ih.map_update_add, MonoidalPreadditive.tensor_add]
    · intro inst X Y f j r g
      obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
      cases j using Fin.cases with
      | zero =>
        simp only [tensorPow_succ_map, Function.update_self, F.map_smul,
          Function.update_of_ne (Fin.succ_ne_zero _), tensorHom_def,
          MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
      | succ k =>
        simp only [tensorPow_succ_map, Function.update_of_ne (Fin.succ_ne_zero k).symm]
        have hk (x : X k.succ ⟶ Y k.succ) : (fun j : Fin n ↦ Function.update f k.succ x j.succ) =
            Function.update (fun j ↦ f j.succ) k x :=
          Fin.tail_update_succ f k x
        rw [hk, hk, ih.map_update_smul, tensorHom_def, tensorHom_def,
          MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

end Linear

section Monoidal

variable [MonoidalCategory C] [F.Monoidal]

/-- For a monoidal functor `F`, the tensor functor at a tuple whose entries `i` and `i + 1` have
been contracted is isomorphic to the tensor functor at the original tuple: the component at
`(X₀, …, Xₙ)` is `F X₀ ⊗ ⋯ ⊗ F (X_i ⊗ X_{i+1}) ⊗ ⋯ ≅ F X₀ ⊗ ⋯ ⊗ F X_i ⊗ F X_{i+1} ⊗ ⋯`,
given by the inverse tensorator of `F` followed by an associator. -/
def tensorPowContractNthIso :
    {n : ℕ} → (i : Fin n) → piContractNth C i ⋙ F.tensorPow n ≅ F.tensorPow (n + 1)
  | 0, i => i.elim0
  | m + 1, i => Fin.cases
      (motive := fun i ↦ piContractNth C i ⋙ F.tensorPow (m + 1) ≅ F.tensorPow (m + 2))
      (NatIso.ofComponents
        (fun X ↦ whiskerRightIso (Monoidal.μIso F (X 0) (X 1)).symm _ ≪≫ α_ _ _ _)
        fun {X Y} f ↦ by
          -- `change` exposes the definitional computation of both functors on `f`.
          change (F.map (f 0 ⊗ₘ f 1) ⊗ₘ (F.tensorPow m).map fun j ↦ f j.succ.succ) ≫
              (Monoidal.μIso F (Y 0) (Y 1)).inv ▷ _ ≫ (α_ _ _ _).hom =
            ((Monoidal.μIso F (X 0) (X 1)).inv ▷ _ ≫ (α_ _ _ _).hom) ≫
              (F.map (f 0) ⊗ₘ F.map (f 1) ⊗ₘ (F.tensorPow m).map fun j ↦ f j.succ.succ)
          -- Move the associator to the right; what remains is the naturality of `δ` tensored
          -- with `(F.tensorPow m).map _`.
          rw [Category.assoc, ← associator_naturality, ← Category.assoc, ← Category.assoc]
          congr 1
          simp only [Monoidal.μIso_inv, ← tensorHom_id, tensorHom_comp_tensorHom,
            OplaxMonoidal.δ_natural, Category.comp_id, Category.id_comp])
      (fun k ↦ NatIso.ofComponents
        (fun X ↦ whiskerLeftIso (F.obj (X 0)) ((tensorPowContractNthIso k).app fun j ↦ X j.succ))
        fun {X Y} f ↦ by
          have h := (tensorPowContractNthIso k).hom.naturality fun j ↦ f j.succ
          -- `change` exposes the definitional computation of both functors on `f`.
          change (F.map (f 0) ⊗ₘ (F.tensorPow m).map ((piContractNth C k).map fun j ↦ f j.succ)) ≫
              F.obj (Y 0) ◁ (tensorPowContractNthIso k).hom.app (fun j ↦ Y j.succ) =
            F.obj (X 0) ◁ (tensorPowContractNthIso k).hom.app (fun j ↦ X j.succ) ≫
              (F.map (f 0) ⊗ₘ (F.tensorPow (m + 1)).map fun j ↦ f j.succ)
          rw [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom]
          exact congrArg (F.map (f 0) ⊗ₘ ·) h) i

/-- Contracting the first two entries is the inverse tensorator of `F` followed by an associator. -/
@[simp]
theorem tensorPowContractNthIso_zero_hom_app {n : ℕ} (X : Fin (n + 2) → C) :
    (F.tensorPowContractNthIso 0).hom.app X =
      OplaxMonoidal.δ F (X 0) (X 1) ▷ (F.tensorPow n).obj (fun j ↦ X j.succ.succ) ≫
        (α_ (F.obj (X 0)) (F.obj (X 1)) ((F.tensorPow n).obj fun j ↦ X j.succ.succ)).hom :=
  (rfl)

@[simp]
theorem tensorPowContractNthIso_zero_inv_app {n : ℕ} (X : Fin (n + 2) → C) :
    (F.tensorPowContractNthIso 0).inv.app X =
      (α_ (F.obj (X 0)) (F.obj (X 1)) ((F.tensorPow n).obj fun j ↦ X j.succ.succ)).inv ≫
        LaxMonoidal.μ F (X 0) (X 1) ▷ (F.tensorPow n).obj (fun j ↦ X j.succ.succ) :=
  (rfl)

/-- Contracting at position `i.succ` whiskers the contraction at position `i` of the remaining
entries. -/
@[simp]
theorem tensorPowContractNthIso_succ_hom_app {n : ℕ} (i : Fin (n + 1)) (X : Fin (n + 3) → C) :
    (F.tensorPowContractNthIso i.succ).hom.app X =
      F.obj (X 0) ◁ (F.tensorPowContractNthIso i).hom.app fun j ↦ X j.succ :=
  (rfl)

@[simp]
theorem tensorPowContractNthIso_succ_inv_app {n : ℕ} (i : Fin (n + 1)) (X : Fin (n + 3) → C) :
    (F.tensorPowContractNthIso i.succ).inv.app X =
      F.obj (X 0) ◁ (F.tensorPowContractNthIso i).inv.app fun j ↦ X j.succ :=
  (rfl)

/-- For a monoidal functor `F`, inserting the monoidal unit into a tuple at position `i` does not
change its tensor power up to isomorphism: the component at `(X₀, …, X_{n-1})` removes
`F (𝟙_ C)` through the unit isomorphism of `F` and the left unitor. This is the contraction of an
empty block, whose value is the zero-fold tensor product `𝟙_ C`. -/
def tensorPowInsertUnitIso : {n : ℕ} → (i : Fin (n + 1)) →
    ((Functor.const _).obj (𝟙_ C)).prod' (𝟭 _) ⋙ piInsertNth C i ⋙ F.tensorPow (n + 1) ≅
      F.tensorPow n
  | n, i => Fin.cases (motive := fun i ↦
      ((Functor.const _).obj (𝟙_ C)).prod' (𝟭 _) ⋙ piInsertNth C i ⋙ F.tensorPow (n + 1) ≅
        F.tensorPow n)
      (NatIso.ofComponents (fun y ↦ whiskerRightIso (Monoidal.εIso F).symm _ ≪≫ λ_ _)
        fun {y y'} g ↦ by
          -- `change` exposes the definitional computation of both functors on `g`.
          change (F.map (𝟙 (𝟙_ C)) ⊗ₘ (F.tensorPow n).map g) ≫
              (Monoidal.εIso F).inv ▷ _ ≫ (λ_ _).hom =
            ((Monoidal.εIso F).inv ▷ _ ≫ (λ_ _).hom) ≫ (F.tensorPow n).map g
          simp [tensorHom_def, whisker_exchange_assoc])
      (match n with
        | 0 => fun k ↦ k.elim0
        | m + 1 => fun k ↦ NatIso.ofComponents
          (fun y ↦ whiskerLeftIso (F.obj (y 0)) ((tensorPowInsertUnitIso k).app fun j ↦ y j.succ))
          fun {y y'} g ↦ by
            have h := (tensorPowInsertUnitIso k).hom.naturality fun j ↦ g j.succ
            -- `change` exposes the definitional computation of both functors on `g`.
            change (F.map (g 0) ⊗ₘ (F.tensorPow (m + 1)).map
                  ((piInsertNth C k).map (𝟙 (𝟙_ C), fun j ↦ g j.succ))) ≫
                F.obj (y' 0) ◁ (tensorPowInsertUnitIso k).hom.app (fun j ↦ y' j.succ) =
              F.obj (y 0) ◁ (tensorPowInsertUnitIso k).hom.app (fun j ↦ y j.succ) ≫
                (F.map (g 0) ⊗ₘ (F.tensorPow m).map fun j ↦ g j.succ)
            rw [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom]
            exact congrArg (F.map (g 0) ⊗ₘ ·) h) i

/-- Removing a unit inserted in front is the inverse unit isomorphism of `F` followed by the left
unitor. -/
@[simp]
theorem tensorPowInsertUnitIso_zero_hom_app {n : ℕ} (y : Fin n → C) :
    (F.tensorPowInsertUnitIso 0).hom.app y =
      OplaxMonoidal.η F ▷ (F.tensorPow n).obj y ≫ (λ_ ((F.tensorPow n).obj y)).hom := by
  -- The definition matches on `n` to rule out positions in `Fin 0`; splitting `n` lets that match
  -- reduce, after which both sides agree by definition.
  cases n <;> rfl

@[simp]
theorem tensorPowInsertUnitIso_zero_inv_app {n : ℕ} (y : Fin n → C) :
    (F.tensorPowInsertUnitIso 0).inv.app y =
      (λ_ ((F.tensorPow n).obj y)).inv ≫ LaxMonoidal.ε F ▷ (F.tensorPow n).obj y := by
  -- As above, splitting `n` lets the match in the definition reduce.
  cases n <;> rfl

/-- Removing a unit inserted at position `i.succ` whiskers the removal at position `i` from the
remaining entries. -/
@[simp]
theorem tensorPowInsertUnitIso_succ_hom_app {n : ℕ} (i : Fin (n + 1)) (y : Fin (n + 1) → C) :
    (F.tensorPowInsertUnitIso i.succ).hom.app y =
      F.obj (y 0) ◁ (F.tensorPowInsertUnitIso i).hom.app fun j ↦ y j.succ :=
  (rfl)

@[simp]
theorem tensorPowInsertUnitIso_succ_inv_app {n : ℕ} (i : Fin (n + 1)) (y : Fin (n + 1) → C) :
    (F.tensorPowInsertUnitIso i.succ).inv.app y =
      F.obj (y 0) ◁ (F.tensorPowInsertUnitIso i).inv.app fun j ↦ y j.succ :=
  (rfl)

section Coherence

variable {A₀ A₁ A₂ M₀₁ M₁₂ P Q B B' : D}

private theorem contractNth_zero_zero_aux (a : P ⟶ Q) (d₀ : P ⟶ A₀ ⊗ M₁₂) (d₁₂ : M₁₂ ⟶ A₁ ⊗ A₂)
    (d₀₁₂ : Q ⟶ M₀₁ ⊗ A₂) (d₀₁ : M₀₁ ⟶ A₀ ⊗ A₁)
    (h : d₀ ≫ A₀ ◁ d₁₂ ≫ (α_ A₀ A₁ A₂).inv = a ≫ d₀₁₂ ≫ d₀₁ ▷ A₂) :
    (d₀ ▷ B ≫ (α_ A₀ M₁₂ B).hom) ≫ A₀ ◁ (d₁₂ ▷ B ≫ (α_ A₁ A₂ B).hom) =
      a ▷ B ≫ (d₀₁₂ ▷ B ≫ (α_ M₀₁ A₂ B).hom) ≫ d₀₁ ▷ (A₂ ⊗ B) ≫ (α_ A₀ A₁ (A₂ ⊗ B)).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (d₀ ≫ A₀ ◁ d₁₂ ≫ (α_ A₀ A₁ A₂).inv) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

private theorem contractNth_zero_succ_aux (d : M₀₁ ⟶ A₀ ⊗ A₁) (c : B' ⟶ B) :
    (d ▷ B' ≫ (α_ A₀ A₁ B').hom) ≫ A₀ ◁ A₁ ◁ c = M₀₁ ◁ c ≫ d ▷ B ≫ (α_ A₀ A₁ B).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (d ▷ B' ≫ (A₀ ⊗ A₁) ◁ c) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem succIso_contractNth_zero_aux {L S : D} (d : M₀₁ ⟶ A₀ ⊗ A₁) (s : B ⊗ L ⟶ S) :
    (d ▷ B ≫ (α_ A₀ A₁ B).hom) ▷ L ≫ (α_ A₀ (A₁ ⊗ B) L).hom ≫
        A₀ ◁ ((α_ A₁ B L).hom ≫ A₁ ◁ s) =
      ((α_ M₀₁ B L).hom ≫ M₀₁ ◁ s) ≫ d ▷ S ≫ (α_ A₀ A₁ S).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (d ▷ (B ⊗ L) ≫ (A₀ ⊗ A₁) ◁ s) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem succIso_contractNth_succ_aux {B'' L L' S S' : D} (c : B'' ⟶ B) (s₁ : B ⊗ L ⟶ S)
    (t : B'' ⟶ B') (l : L ⟶ L') (s₀ : B' ⊗ L' ⟶ S') (c' : S' ⟶ S)
    (h : A₀ ◁ (c ▷ L ≫ s₁) = A₀ ◁ ((t ⊗ₘ l) ≫ s₀ ≫ c')) :
    (A₀ ◁ c) ▷ L ≫ (α_ A₀ B L).hom ≫ A₀ ◁ s₁ =
      ((A₀ ◁ t) ⊗ₘ l) ≫ ((α_ A₀ B' L').hom ≫ A₀ ◁ s₀) ≫ A₀ ◁ c' := by
  calc
    _ = (α_ A₀ B'' L).hom ≫ A₀ ◁ (c ▷ L ≫ s₁) := by monoidal
    _ = _ := by rw [h]; monoidal

private theorem succIso_contractNth_last_zero_aux (d : M₀₁ ⟶ A₀ ⊗ A₁) :
    ((λ_ M₀₁).hom ≫ (ρ_ M₀₁).inv) ≫ d ▷ 𝟙_ D ≫ (α_ A₀ A₁ (𝟙_ D)).hom =
      𝟙_ D ◁ d ≫ (α_ (𝟙_ D) A₀ A₁).inv ≫ ((λ_ A₀).hom ≫ (ρ_ A₀).inv) ▷ A₁ ≫
        (α_ A₀ (𝟙_ D) A₁).hom ≫ A₀ ◁ ((λ_ A₁).hom ≫ (ρ_ A₁).inv) := by
  monoidal

private theorem succIso_contractNth_last_succ_aux {W L₁ L₂ S S₀ T : D} (s : B ⊗ B' ⟶ S) (c : S ⟶ T)
    (t : B ⟶ W) (l : B' ⟶ M₀₁) (d : M₀₁ ⟶ L₁ ⊗ L₂) (s₀ : W ⊗ L₁ ⟶ S₀) (s₁ : S₀ ⊗ L₂ ⟶ T)
    (h : A₀ ◁ (s ≫ c) =
      A₀ ◁ ((t ⊗ₘ l) ≫ W ◁ d ≫ (α_ W L₁ L₂).inv ≫ s₀ ▷ L₂ ≫ s₁)) :
    ((α_ A₀ B B').hom ≫ A₀ ◁ s) ≫ A₀ ◁ c =
      ((A₀ ◁ t) ⊗ₘ l) ≫ (A₀ ⊗ W) ◁ d ≫ (α_ (A₀ ⊗ W) L₁ L₂).inv ≫
        ((α_ A₀ W L₁).hom ≫ A₀ ◁ s₀) ▷ L₂ ≫ (α_ A₀ S₀ L₂).hom ≫ A₀ ◁ s₁ := by
  calc
    _ = (α_ A₀ B B').hom ≫ A₀ ◁ (s ≫ c) := by monoidal
    _ = _ := by rw [h]; monoidal

end Coherence

/-- Contracting at `b + 1` and then at `a`, or at `a` and then at `b`, for `a ≤ b`, gives the same
identification of the tensor functor of the doubly contracted tuple with that of the original
tuple, up to the comparison `TauCeti.piContractNthContractNthHom` of the two contracted tuples.
For `a = b` this is the associativity of the tensorator of `F`. -/
theorem tensorPowContractNthIso_hom_app_comp_hom_app_succ : {n : ℕ} → (a b : Fin n) → (h : a ≤ b) →
    (X : Fin (n + 2) → C) →
    (F.tensorPowContractNthIso a).hom.app ((piContractNth C b.succ).obj X) ≫
        (F.tensorPowContractNthIso b.succ).hom.app X =
      (F.tensorPow n).map (piContractNthContractNthHom a b h X) ≫
        (F.tensorPowContractNthIso b).hom.app ((piContractNth C a.castSucc).obj X) ≫
        (F.tensorPowContractNthIso a.castSucc).hom.app X
  | 0, a, _, _, _ => a.elim0
  | m + 1, a, b, h, X => by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero =>
        have ht : (F.tensorPow (m + 1)).map (piContractNthContractNthHom 0 0 h X) =
            F.map (α_ (X 0) (X 1) (X 2)).inv ▷ (F.tensorPow m).obj fun j ↦ X j.succ.succ.succ := by
          rw [tensorPow_succ_map, piContractNthContractNthHom_zero_zero]
          -- `Fin.cases` computes on `0` and `j.succ`, but `Fin.cases_zero`/`Fin.cases_succ` cannot
          -- rewrite it: its components, like the objects here, agree with `X` only definitionally.
          change F.map (α_ (X 0) (X 1) (X 2)).inv ⊗ₘ (F.tensorPow m).map (𝟙 _) = _
          rw [Functor.map_id, tensorHom_id]
          rfl
        rw [ht]
        simp only [tensorPowContractNthIso_zero_hom_app, tensorPowContractNthIso_succ_hom_app]
        exact contractNth_zero_zero_aux _ _ _ _ _ (OplaxMonoidal.associativity_inv F _ _ _)
      | succ b =>
        have ht : (F.tensorPow (m + 1)).map (piContractNthContractNthHom 0 b.succ h X) = 𝟙 _ := by
          rw [tensorPow_succ_map, piContractNthContractNthHom_zero_succ]
          -- `Fin.cases` computes on `0` and `j.succ`, as above.
          change F.map (𝟙 _) ⊗ₘ (F.tensorPow m).map (𝟙 _) = _
          rw [Functor.map_id, Functor.map_id, id_tensorHom_id]
          rfl
        rw [ht]
        refine Eq.trans ?_ (Category.id_comp _).symm
        simp only [tensorPowContractNthIso_zero_hom_app, tensorPowContractNthIso_succ_hom_app]
        exact contractNth_zero_succ_aux _ _
    | succ a =>
      cases b using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ b =>
        have h' : a ≤ b := Fin.succ_le_succ_iff.mp h
        have ht : (F.tensorPow (m + 1)).map (piContractNthContractNthHom a.succ b.succ h X) =
            F.obj (X 0) ◁ (F.tensorPow m).map
              (piContractNthContractNthHom a b h' fun j ↦ X j.succ) := by
          rw [tensorPow_succ_map, piContractNthContractNthHom_succ_succ _ _ h']
          -- `Fin.cases` computes on `0` and `j.succ`, as above.
          change F.map (𝟙 (X 0)) ⊗ₘ (F.tensorPow m).map
            (piContractNthContractNthHom a b h' fun j ↦ X j.succ) = _
          rw [Functor.map_id, id_tensorHom]
        rw [ht]
        have := congrArg (F.obj (X 0) ◁ ·)
          (tensorPowContractNthIso_hom_app_comp_hom_app_succ a b h' fun j ↦ X j.succ)
        simp only [MonoidalCategory.whiskerLeft_comp] at this
        simp only [Fin.castSucc_succ, tensorPowContractNthIso_succ_hom_app]
        exact this

/-- Contracting at a position `a` other than the last commutes with splitting off the last factor
by `tensorPowSuccIso`, up to the comparisons `TauCeti.piContractNthInitHom` and
`TauCeti.piContractNthLastHom` of the contracted tuples. -/
theorem tensorPowContractNthIso_hom_app_whiskerRight_comp_tensorPowSuccIso_hom_app :
    {n : ℕ} → (a : Fin n) → (X : Fin (n + 2) → C) →
    (F.tensorPowContractNthIso a).hom.app (fun j ↦ X j.castSucc) ▷ F.obj (X (Fin.last (n + 1))) ≫
        (F.tensorPowSuccIso (n + 1)).hom.app X =
      ((F.tensorPow n).map (piContractNthInitHom a X) ⊗ₘ F.map (piContractNthLastHom a X)) ≫
        (F.tensorPowSuccIso n).hom.app ((piContractNth C a.castSucc).obj X) ≫
        (F.tensorPowContractNthIso a.castSucc).hom.app X
  | 0, a, _ => a.elim0
  | m + 1, a, X => by
    cases a using Fin.cases with
    | zero =>
      have ht : ((F.tensorPow (m + 1)).map (piContractNthInitHom 0 X) ⊗ₘ
          F.map (piContractNthLastHom 0 X)) = 𝟙 _ := by
        rw [tensorPow_succ_map, piContractNthInitHom_zero, piContractNthLastHom_zero]
        -- `Fin.cases` computes on `0` and `j.succ`, but `Fin.cases_zero`/`Fin.cases_succ` cannot
        -- rewrite it: its components, like the objects here, agree with `X` only definitionally.
        change (F.map (𝟙 _) ⊗ₘ (F.tensorPow m).map (𝟙 _)) ⊗ₘ F.map (𝟙 _) = _
        rw [Functor.map_id, Functor.map_id, Functor.map_id, id_tensorHom_id, id_tensorHom_id]
        rfl
      rw [ht]
      refine Eq.trans ?_ (Category.id_comp _).symm
      simp only [tensorPowContractNthIso_zero_hom_app, tensorPowSuccIso_succ_hom_app]
      exact succIso_contractNth_zero_aux _ _
    | succ a =>
      have ht : (F.tensorPow (m + 1)).map (piContractNthInitHom a.succ X) =
          F.obj (X 0) ◁ (F.tensorPow m).map (piContractNthInitHom a fun j ↦ X j.succ) := by
        rw [tensorPow_succ_map, piContractNthInitHom_succ]
        -- `Fin.cases` computes on `0` and `j.succ`, as above.
        change F.map (𝟙 (X 0)) ⊗ₘ (F.tensorPow m).map (piContractNthInitHom a fun j ↦ X j.succ) = _
        rw [Functor.map_id, id_tensorHom]
      rw [ht]
      have ih := congrArg (F.obj (X 0) ◁ ·)
        (tensorPowContractNthIso_hom_app_whiskerRight_comp_tensorPowSuccIso_hom_app a
          fun j ↦ X j.succ)
      simp only [Fin.castSucc_succ, tensorPowSuccIso_succ_hom_app,
        tensorPowContractNthIso_succ_hom_app]
      exact succIso_contractNth_succ_aux _ _ _ _ _ _ ih

/-- Splitting off the last factor of a tuple contracted at the last position and then removing the
contraction is splitting off the last two factors and applying the inverse tensorator of `F` to
the last one, up to the comparisons `TauCeti.piContractNthLastInitHom` and
`TauCeti.piContractNthLastLastHom` of the contracted tuples. -/
theorem tensorPowSuccIso_hom_app_comp_tensorPowContractNthIso_last_hom_app : (n : ℕ) →
    (X : Fin (n + 2) → C) →
    (F.tensorPowSuccIso n).hom.app ((piContractNth C (Fin.last n)).obj X) ≫
        (F.tensorPowContractNthIso (Fin.last n)).hom.app X =
      ((F.tensorPow n).map (piContractNthLastInitHom n X) ⊗ₘ
          F.map (piContractNthLastLastHom n X)) ≫
        (F.tensorPow n).obj (fun j ↦ X j.castSucc.castSucc) ◁
          OplaxMonoidal.δ F (X (Fin.last n).castSucc) (X (Fin.last (n + 1))) ≫ (α_ _ _ _).inv ≫
        (F.tensorPowSuccIso n).hom.app (fun j ↦ X j.castSucc) ▷ F.obj (X (Fin.last (n + 1))) ≫
        (F.tensorPowSuccIso (n + 1)).hom.app X
  | 0, X => by
    have ht : ((F.tensorPow 0).map (piContractNthLastInitHom 0 X) ⊗ₘ
        F.map (piContractNthLastLastHom 0 X)) = 𝟙 _ := by
      rw [tensorPow_zero_map, piContractNthLastLastHom_zero]
      -- The identity of the last entry of the contracted tuple is typed as a morphism to
      -- `X (Fin.last 0).castSucc ⊗ X (Fin.last 1)`, which that entry is only definitionally; the
      -- two identities below are of the same object, computed differently.
      change 𝟙 (𝟙_ D) ⊗ₘ F.map (𝟙 _) = _
      rw [Functor.map_id, id_tensorHom_id]
      rfl
    rw [ht]
    refine Eq.trans ?_ (Category.id_comp _).symm
    simp only [tensorPowSuccIso_zero_hom_app, tensorPowSuccIso_succ_hom_app]
    exact succIso_contractNth_last_zero_aux _
  | m + 1, X => by
    have ht : (F.tensorPow (m + 1)).map (piContractNthLastInitHom (m + 1) X) =
        F.obj (X 0) ◁ (F.tensorPow m).map (piContractNthLastInitHom m fun j ↦ X j.succ) := by
      rw [tensorPow_succ_map, piContractNthLastInitHom_succ]
      -- `Fin.cases` computes on `0` and `j.succ`, but `Fin.cases_zero`/`Fin.cases_succ` cannot
      -- rewrite it: its components agree with `X` only definitionally.
      change F.map (𝟙 (X 0)) ⊗ₘ
        (F.tensorPow m).map (piContractNthLastInitHom m fun j ↦ X j.succ) = _
      rw [Functor.map_id, id_tensorHom]
    rw [ht]
    have ih := congrArg (F.obj (X 0) ◁ ·)
      (tensorPowSuccIso_hom_app_comp_tensorPowContractNthIso_last_hom_app m fun j ↦ X j.succ)
    simp only [← Fin.succ_last, tensorPowSuccIso_succ_hom_app,
      tensorPowContractNthIso_succ_hom_app]
    exact succIso_contractNth_last_succ_aux _ _ _ _ _ _ _ ih

end Monoidal

end CategoryTheory.Functor
