/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Projection of endomorphisms to an orthogonal summand

An additive functor and a finite biproduct decomposition of its value induce a ring map
on endomorphisms at any summand with no maps to the other summands.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

/-- Project endomorphisms to a summand left orthogonal to the other summands. -/
def biproductEndProj {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} [Finite ι] (L : ι → D) (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) :
    End X →+* End (L i₀) where
  toFun f := End.of (biproduct.ι L i₀ ≫ e.inv ≫ F.map f.asHom ≫ e.hom ≫ biproduct.π L i₀)
  map_one' := End.ext <| by
    -- Unfold `End.of` and `1` to the underlying composite morphism.
    change biproduct.ι L i₀ ≫ e.inv ≫ F.map (𝟙 X) ≫ e.hom ≫ biproduct.π L i₀ = 𝟙 (L i₀)
    rw [F.map_id, Category.id_comp, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
  map_zero' := End.ext <| by
    -- Unfold `End.of` and `0` to the underlying composite morphism.
    change biproduct.ι L i₀ ≫ e.inv ≫ F.map 0 ≫ e.hom ≫ biproduct.π L i₀ = 0
    rw [F.map_zero, zero_comp, comp_zero, comp_zero]
  map_add' f g := End.ext <| by
    -- Unfold `End.of` and `+` to the underlying composite morphism.
    change biproduct.ι L i₀ ≫ e.inv ≫ F.map (f.asHom + g.asHom) ≫ e.hom ≫ biproduct.π L i₀ =
      (biproduct.ι L i₀ ≫ e.inv ≫ F.map f.asHom ≫ e.hom ≫ biproduct.π L i₀) +
      (biproduct.ι L i₀ ≫ e.inv ≫ F.map g.asHom ≫ e.hom ≫ biproduct.π L i₀)
    rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
  map_mul' f g := End.ext <| by
    let : Fintype ι := Fintype.ofFinite ι
    let u := e.inv ≫ F.map g.asHom ≫ e.hom
    let v := e.inv ≫ F.map f.asHom ≫ e.hom
    have hcomp : biproduct.ι L i₀ ≫ e.inv ≫ F.map (g.asHom ≫ f.asHom) ≫
        e.hom ≫ biproduct.π L i₀ = biproduct.ι L i₀ ≫ u ≫ v ≫ biproduct.π L i₀ := by
      rw [F.map_comp]
      calc _ = biproduct.ι L i₀ ≫ e.inv ≫ (F.map g.asHom ≫ 𝟙 _ ≫ F.map f.asHom) ≫
            e.hom ≫ biproduct.π L i₀ := by rw [Category.id_comp]
        _ = _ := by rw [← e.hom_inv_id]; simp only [u, v, Category.assoc]
    simp only [End.mul_asHom]
    rw [hcomp]
    conv_lhs =>
      rw [← Category.id_comp v, ← biproduct.total (f := L), Preadditive.sum_comp,
        Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
    refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp only [u, v, Category.assoc])
    have hzero : biproduct.ι L i₀ ≫ u ≫ biproduct.π L i = 0 := (horth i hi).elim _ _
    have hzero' : (biproduct.ι L i₀ ≫ u ≫ biproduct.π L i) ≫
        (biproduct.ι L i ≫ v ≫ biproduct.π L i₀) = 0 := by rw [hzero, zero_comp]
    simpa only [Category.assoc] using hzero'

@[simp] theorem biproductEndProj_apply_asHom {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} [Finite ι] (L : ι → D) (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End X) :
    (biproductEndProj F L e i₀ horth f).asHom =
      biproduct.ι L i₀ ≫ e.inv ≫ F.map f.asHom ≫ e.hom ≫ biproduct.π L i₀ := (rfl)

end CategoryTheory.Functor
