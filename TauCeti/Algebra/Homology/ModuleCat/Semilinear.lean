/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Semilinear maps on cohomology and products

A map of complexes into a restriction of scalars induces a semilinear map
on cohomology with the original target coefficients. Compatibility with
bilinear operations can be checked on representatives.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u v w

namespace HomologicalComplex

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
  {ι : Type*} {c : ComplexShape ι} {K : HomologicalComplex (ModuleCat.{w} R) c}
  {L : HomologicalComplex (ModuleCat.{w} S) c}
  (f : K ⟶ ((ModuleCat.restrictScalars φ).mapHomologicalComplex c).obj L)

local notation "U" => ModuleCat.restrictScalars φ

/-- Map of cycles before restriction of the target scalars. -/
def semilinearCyclesMap (i : ι) : K.cycles i →ₛₗ[φ] L.cycles i where
  toFun := (cyclesMap f i ≫ ((L.sc i).mapCyclesIso U).hom).hom
  map_add' := map_add _
  map_smul' r x := map_smul (cyclesMap f i ≫ ((L.sc i).mapCyclesIso U).hom).hom r x

/-- The semilinear map on homology, using the exactness of restriction of scalars. -/
def semilinearHomologyMap (i : ι) : K.homology i →ₛₗ[φ] L.homology i where
  toFun := (homologyMap f i ≫ ((L.sc i).mapHomologyIso U).hom).hom
  map_add' := map_add _
  map_smul' r x := map_smul (homologyMap f i ≫ ((L.sc i).mapHomologyIso U).hom).hom r x

theorem iCycles_semilinearCyclesMap (i : ι) (a : K.cycles i) :
    (L.iCycles i).hom (semilinearCyclesMap φ f i a) = (f.f i).hom ((K.iCycles i).hom a) := by
  have he : cyclesMap f i ≫ ((L.sc i).mapCyclesIso U).hom ≫ (U).map (L.iCycles i) =
      K.iCycles i ≫ f.f i :=
    (congrArg (cyclesMap f i ≫ ·) (ShortComplex.mapCyclesIso_hom_iCycles (L.sc i) U)).trans
      (cyclesMap_i f i)
  exact ConcreteCategory.congr_hom he a

theorem semilinearHomologyMap_homologyπ (i : ι) (a : K.cycles i) :
    semilinearHomologyMap φ f i ((K.homologyπ i).hom a) =
      (L.homologyπ i).hom (semilinearCyclesMap φ f i a) :=
  ConcreteCategory.congr_hom ((U).homologyπ_comp_homologyMap_comp_mapHomologyIso_hom c i f) a

end HomologicalComplex

namespace TauCeti.CochainComplex

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
  {K₁ K₂ K₀ : CochainComplex (ModuleCat.{w} R) ℕ}
  {L₁ L₂ L₀ : CochainComplex (ModuleCat.{w} S) ℕ}
  (μ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₀.X n)
  (hμ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₀.d n (n + 1)).hom (μ p q n h a b) =
      μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (ν : ∀ p q n : ℕ, p + q = n → L₁.X p →ₗ[S] L₂.X q →ₗ[S] L₀.X n)
  (hν : ∀ (p q n : ℕ) (h : p + q = n) (a : L₁.X p) (b : L₂.X q),
    (L₀.d n (n + 1)).hom (ν p q n h a b) =
      ν (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((L₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ν p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((L₂.d q (q + 1)).hom b))
  (f₁ : K₁ ⟶ ((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj L₁)
  (f₂ : K₂ ⟶ ((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj L₂)
  (f₀ : K₀ ⟶ ((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj L₀)

/-- Semilinear cochain maps intertwining products induce semilinear maps
intertwining the products on cohomology, with no flatness assumption. -/
theorem semilinearHomologyMap_moduleCatHomologyMap₂ {p q n : ℕ} (h : p + q = n)
    (hf : ∀ (a : K₁.X p) (b : K₂.X q),
      (f₀.f n).hom (μ p q n h a b) = ν p q n h ((f₁.f p).hom a) ((f₂.f q).hom b))
    (x : K₁.homology p) (y : K₂.homology q) :
    semilinearHomologyMap φ f₀ n (moduleCatHomologyMap₂ μ hμ p q n h x y) =
      moduleCatHomologyMap₂ ν hν p q n h (semilinearHomologyMap φ f₁ p x)
        (semilinearHomologyMap φ f₂ q y) := by
  obtain ⟨a, rfl⟩ := K₁.moduleCat_homologyπ_surjective p x
  obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q y
  simp only [semilinearHomologyMap_homologyπ, moduleCatHomologyMap₂_homologyπ]
  congr 1
  apply L₀.moduleCat_iCycles_injective n
  rw [iCycles_semilinearCyclesMap, iCycles_moduleCatCyclesMap₂, iCycles_moduleCatCyclesMap₂,
    iCycles_semilinearCyclesMap, iCycles_semilinearCyclesMap, hf]

end TauCeti.CochainComplex
