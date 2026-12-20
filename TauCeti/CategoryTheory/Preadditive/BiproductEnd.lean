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

namespace CategoryTheory.Limits.biproduct

/-- Restrict endomorphisms to a summand left orthogonal to the other summands. -/
def endRingHom {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    {ι : Type*} [Finite ι] (L : ι → D)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) :
    End (⨁ L) →+* End (L i₀) where
  toFun f := End.of (biproduct.ι L i₀ ≫ f.asHom ≫ biproduct.π L i₀)
  map_one' := End.ext <| by simp
  map_zero' := End.ext <| by simp
  map_add' f g := End.ext <| by simp [Preadditive.add_comp, Preadditive.comp_add]
  map_mul' f g := End.ext <| by
    let : Fintype ι := Fintype.ofFinite ι
    let u := g.asHom
    let v := f.asHom
    simp only [End.mul_asHom, Category.assoc]
    conv_lhs =>
      rw [← Category.id_comp f.asHom, ← biproduct.total (f := L), Preadditive.sum_comp,
        Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
    refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp only [Category.assoc])
    have hzero : biproduct.ι L i₀ ≫ u ≫ biproduct.π L i = 0 := (horth i hi).elim _ _
    have hzero' : (biproduct.ι L i₀ ≫ u ≫ biproduct.π L i) ≫
        (biproduct.ι L i ≫ v ≫ biproduct.π L i₀) = 0 := by rw [hzero, zero_comp]
    simpa only [Category.assoc] using hzero'

@[simp] theorem endRingHom_apply_asHom {D : Type*} [Category* D] [Preadditive D]
    [HasFiniteBiproducts D] {ι : Type*} [Finite ι] (L : ι → D) (i₀ : ι)
    (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End (⨁ L)) :
    (endRingHom L i₀ horth f).asHom = biproduct.ι L i₀ ≫ f.asHom ≫ biproduct.π L i₀ := (rfl)

end CategoryTheory.Limits.biproduct

namespace CategoryTheory.Functor

/-- Project endomorphisms to a summand left orthogonal to the other summands. -/
def biproductEndProj {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} [Finite ι] (L : ι → D) (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) :
    End X →+* End (L i₀) :=
  (biproduct.endRingHom L i₀ horth).comp
    (e.endRingEquiv.toRingHom.comp (F.mapEndRingHom X))

@[simp] theorem biproductEndProj_apply_asHom {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} [Finite ι] (L : ι → D) (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) (f : End X) :
    (biproductEndProj F L e i₀ horth f).asHom =
      biproduct.ι L i₀ ≫ e.inv ≫ F.map f.asHom ≫ e.hom ≫ biproduct.π L i₀ := by
  simp only [biproductEndProj, RingHom.comp_apply, biproduct.endRingHom_apply_asHom,
    RingEquiv.coe_toRingHom, Iso.endRingEquiv_apply_asHom,
    mapEndRingHom_apply_asHom, Category.assoc]

end CategoryTheory.Functor
