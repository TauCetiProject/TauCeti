/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Projection of endomorphisms to an orthogonal summand

An additive functor and a biproduct decomposition of its value induce a ring map on
endomorphisms at any summand admitting no nonzero maps to the other summands.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.biproduct

private theorem ι_comp_end_comp_π_comp_ι {D : Type*} [Category* D] [Preadditive D]
    {ι : Type*} (L : ι → D) [HasBiproduct L] (i₀ : ι)
    (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End (⨁ L)) :
    (biproduct.ι L i₀ ≫ f.asHom ≫ biproduct.π L i₀) ≫ biproduct.ι L i₀ =
      biproduct.ι L i₀ ≫ f.asHom := by
  apply biproduct.hom_ext
  intro i
  by_cases hi : i = i₀
  · subst i; simp
  · exact (horth i hi).elim _ _

/-- Restrict endomorphisms to a summand left orthogonal to the other summands. -/
def endRingHom {D : Type*} [Category* D] [Preadditive D]
    {ι : Type*} (L : ι → D) [HasBiproduct L]
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) :
    End (⨁ L) →+* End (L i₀) where
  toFun f := End.of (biproduct.ι L i₀ ≫ f.asHom ≫ biproduct.π L i₀)
  map_one' := End.ext <| by simp
  map_zero' := End.ext <| by simp
  map_add' f g := End.ext <| by simp [Preadditive.add_comp, Preadditive.comp_add]
  map_mul' f g := End.ext <| by
    simp only [End.mul_asHom, Category.assoc]
    rw [← Category.assoc, ← ι_comp_end_comp_π_comp_ι L i₀ horth g]
    simp only [Category.assoc]

@[simp] theorem endRingHom_apply_asHom {D : Type*} [Category* D] [Preadditive D]
    {ι : Type*} (L : ι → D) [HasBiproduct L] (i₀ : ι)
    (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End (⨁ L)) :
    (endRingHom L i₀ horth f).asHom = biproduct.ι L i₀ ≫ f.asHom ≫ biproduct.π L i₀ := (rfl)

/-- The inclusion intertwines the restricted endomorphism with the original endomorphism. -/
@[reassoc]
theorem endRingHom_apply_asHom_comp_ι {D : Type*} [Category* D] [Preadditive D]
    {ι : Type*} (L : ι → D) [HasBiproduct L] (i₀ : ι)
    (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End (⨁ L)) :
    (endRingHom L i₀ horth f).asHom ≫ biproduct.ι L i₀ = biproduct.ι L i₀ ≫ f.asHom := by
  rw [endRingHom_apply_asHom]
  exact ι_comp_end_comp_π_comp_ι L i₀ horth f

end CategoryTheory.Limits.biproduct

namespace CategoryTheory.Functor

/-- Project endomorphisms to a summand left orthogonal to the other summands. -/
def biproductEndProj {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} (L : ι → D) [HasBiproduct L] (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) :
    End X →+* End (L i₀) :=
  (biproduct.endRingHom L i₀ horth).comp
    (e.endRingEquiv.toRingHom.comp (F.mapEndRingHom X))

@[simp] theorem biproductEndProj_apply_asHom {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} (L : ι → D) [HasBiproduct L] (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End X) :
    (biproductEndProj F L e i₀ horth f).asHom =
      biproduct.ι L i₀ ≫ e.inv ≫ F.map f.asHom ≫ e.hom ≫ biproduct.π L i₀ := by
  simp only [biproductEndProj, RingHom.comp_apply, biproduct.endRingHom_apply_asHom,
    RingEquiv.coe_toRingHom, Iso.endRingEquiv_apply_asHom,
    mapEndRingHom_apply_asHom, Category.assoc]

/-- The transported inclusion intertwines the projected endomorphism with the functor's image. -/
@[reassoc]
theorem biproductEndProj_apply_asHom_comp_ι_inv {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} (L : ι → D) [HasBiproduct L] (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End X) :
    (biproductEndProj F L e i₀ horth f).asHom ≫ (biproduct.ι L i₀ ≫ e.inv) =
      (biproduct.ι L i₀ ≫ e.inv) ≫ F.map f.asHom := by
  simp only [biproductEndProj, RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [biproduct.endRingHom_apply_asHom_comp_ι_assoc, Iso.endRingEquiv_apply_asHom,
    mapEndRingHom_apply_asHom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.Functor
