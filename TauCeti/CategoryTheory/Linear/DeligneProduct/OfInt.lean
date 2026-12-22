/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Basic

/-!
# Tensor products of categories over `ℤ` and over a commutative semiring

Let `C` and `D` be linear categories over a commutative semiring `R`. Their tensor product
`LinearTensor ℤ C D` as preadditive categories and their tensor product `LinearTensor R C D` over
`R` have the same objects, and the quotient maps
`(X ⟶ X') ⊗[ℤ] (Y ⟶ Y') → (X ⟶ X') ⊗[R] (Y ⟶ Y')` form a full functor
`TauCeti.LinearTensor.ofInt R C D : LinearTensor ℤ C D ⥤ LinearTensor R C D`, the identity on
objects.

An additive functor `G` out of `LinearTensor ℤ C D` factors through `ofInt` when it is
*`R`-balanced*: for all objects `X`, `Y` and scalars `r`, it sends `(r • 𝟙 X) ⊗ 𝟙 Y` and
`𝟙 X ⊗ (r • 𝟙 Y)` to the same morphism. The factorization is `TauCeti.LinearTensor.descend`.
For bimodules over preadditive categories this singles out the `R`-central ones, on which the
two actions of `R` agree.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §11, pp. 50–52 (the tensor
  product of `K`-categories, the `K`-functors among the additive functors, and restriction along a
  full additive functor which is a bijection on objects).
-/

public section

open CategoryTheory

namespace TauCeti.LinearTensor

universe u₁ u₂ u₃ v₁ v₂ v₃

variable (R : Type*) [CommSemiring R]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear R C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear R D]

/-- The comparison functor from the tensor product of `C` and `D` over `ℤ` to their tensor product
over `R`: the identity on pairs of objects, sending `f ⊗ g` to `f ⊗ g`. -/
-- Expose the construction so that the objects of the source and target are identified.
@[expose]
def ofInt : LinearTensor ℤ C D ⥤ LinearTensor R C D :=
  lift ℤ (bifunctor R C D)

variable {R C D}

@[simp]
theorem ofInt_obj (P : LinearTensor ℤ C D) : (ofInt R C D).obj P = ⟨P.fst, P.snd⟩ :=
  rfl

@[simp]
theorem ofInt_map_tmul {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (ofInt R C D).map (tmul (k := ℤ) f g) = tmul f g :=
  (lift_map_tmul _ f g).trans (by simp)

instance : (ofInt R C D).Additive :=
  inferInstanceAs (lift ℤ (bifunctor R C D)).Additive

/-- Every morphism of the tensor product over `R` comes from one of the tensor product over `ℤ`. -/
theorem exists_ofInt_map_eq {X X' : C} {Y Y' : D}
    (t : (⟨X, Y⟩ : LinearTensor R C D) ⟶ ⟨X', Y'⟩) :
    ∃ u : (⟨X, Y⟩ : LinearTensor ℤ C D) ⟶ ⟨X', Y'⟩, (ofInt R C D).map u = t := by
  induction t using hom_induction_on with
  | tmul f g => exact ⟨tmul f g, ofInt_map_tmul f g⟩
  | add t t' ht ht' =>
    obtain ⟨u, rfl⟩ := ht
    obtain ⟨u', rfl⟩ := ht'
    exact ⟨u + u', (ofInt R C D).map_add⟩

instance : (ofInt R C D).Full where
  map_surjective {P Q} t := exists_ofInt_map_eq (X := P.fst) (X' := Q.fst) t

section Descend

variable {E : Type u₃} [Category.{v₃} E] [Preadditive E] (G : LinearTensor ℤ C D ⥤ E) [G.Additive]
  (hG : ∀ (X : C) (Y : D) (r : R), G.map (tmul (r • 𝟙 X) (𝟙 Y)) = G.map (tmul (𝟙 X) (r • 𝟙 Y)))

include hG in
/-- An additive functor `G` out of the tensor product over `ℤ` which is `R`-balanced, sending
`(r • 𝟙 X) ⊗ 𝟙 Y` and `𝟙 X ⊗ (r • 𝟙 Y)` to the same morphism, descends to the tensor product
over `R`: the functor with the same values on objects and on pure tensors. -/
-- Expose the construction so that its values on objects are those of `G`.
@[expose]
def descend : LinearTensor R C D ⥤ E where
  obj P := G.obj ⟨P.fst, P.snd⟩
  map {P Q} := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun f ↦ AddMonoidHom.mk' (fun g ↦ G.map (tmul f g))
      fun g g' ↦ by rw [tmul_add, G.map_add])
      fun f f' ↦ by ext g; simp [G.map_add])
    (fun r f g ↦ by
      -- Both `(r • f) ⊗ g` and `f ⊗ (r • g)` factor through a scalar identity, where `G` agrees.
      have h₁ : tmul (k := ℤ) (r • f) g = tmul (r • 𝟙 _) (𝟙 _) ≫ tmul f g := by simp
      have h₂ : tmul (k := ℤ) f (r • g) = tmul (𝟙 _) (r • 𝟙 _) ≫ tmul f g := by simp
      simp only [AddMonoidHom.mk'_apply]
      rw [h₁, h₂, G.map_comp, G.map_comp, hG])
  map_id P := by
    obtain ⟨X, Y⟩ := P
    rw [← tmul_id_id, tmul, TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply,
      AddMonoidHom.mk'_apply, tmul_id_id, G.map_id]
  map_comp {P Q S} t t' := by
    obtain ⟨X₁, Y₁⟩ := P
    obtain ⟨X₂, Y₂⟩ := Q
    obtain ⟨X₃, Y₃⟩ := S
    induction t using hom_induction_on with
    | add t₁ t₂ h₁ h₂ => simp only [Preadditive.add_comp, map_add, h₁, h₂]
    | tmul f g =>
      induction t' using hom_induction_on with
      | add t₁ t₂ h₁ h₂ => simp only [Preadditive.comp_add, map_add, h₁, h₂]
      | tmul f' g' =>
        rw [tmul_comp_tmul]
        -- On a pure tensor `tmul f g = f ⊗ₜ g`, `liftAddHom` computes to `G.map (tmul f g)`.
        change G.map (tmul (f ≫ f') (g ≫ g')) = G.map (tmul f g) ≫ G.map (tmul f' g')
        rw [← G.map_comp, tmul_comp_tmul]

@[simp]
theorem descend_obj (P : LinearTensor R C D) : (descend G hG).obj P = G.obj ⟨P.fst, P.snd⟩ :=
  rfl

@[simp]
theorem descend_map_tmul {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (descend G hG).map (tmul f g) = G.map (tmul f g) :=
  rfl

instance : (descend G hG).Additive where
  map_add := map_add _ _ _

/-- The descended functor restricts along `ofInt` to `G`, with identity components. -/
def ofIntCompDescendIso : ofInt R C D ⋙ descend G hG ≅ G :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun t ↦
    naturality_of_tmul (G := ofInt R C D ⋙ descend G hG) (G' := G) (fun _ ↦ 𝟙 _)
      (fun f Y ↦ by simp) (fun X _ _ g ↦ by simp) t

@[simp]
theorem ofIntCompDescendIso_hom_app (P : LinearTensor ℤ C D) :
    (ofIntCompDescendIso G hG).hom.app P = 𝟙 _ :=
  (rfl)

@[simp]
theorem ofIntCompDescendIso_inv_app (P : LinearTensor ℤ C D) :
    (ofIntCompDescendIso G hG).inv.app P = 𝟙 _ :=
  (rfl)

/-- The descended functor agrees with `G` on every morphism coming from the tensor product
over `ℤ`. -/
@[simp]
theorem descend_map_ofInt_map {P Q : LinearTensor ℤ C D} (u : P ⟶ Q) :
    (descend G hG).map ((ofInt R C D).map u) = G.map u :=
  -- The components of `ofIntCompDescendIso` are identities.
  (Category.comp_id _).symm.trans
    (((ofIntCompDescendIso G hG).hom.naturality u).trans (Category.id_comp _))

end Descend

end TauCeti.LinearTensor
