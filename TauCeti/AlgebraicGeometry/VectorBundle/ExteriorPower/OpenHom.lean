/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.DegreeOne
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom

/-!
# Exterior powers of morphisms of finite locally free sheaves on opens

For finite locally free sheaves `E` and `F` on a scheme `X` and a morphism `f : E|_U ⟶ F|_U` over
an open `U`, this file defines the exterior power `⋀ʳ f : (⋀ʳ E)|_U ⟶ (⋀ʳ F)|_U`
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerOpenHom`). It is the functorial
exterior power on `U`, transported through the isomorphisms `(⋀ʳ E)|_U ≅ ⋀ʳ (E|_U)`. So a
meromorphic morphism of vector bundles on `X` has exterior powers that are again meromorphic
morphisms of vector bundles on `X`.

The construction is functorial, extends the exterior powers of morphisms on all of `X`, commutes
with restriction to smaller opens (`restrictOpenHom_exteriorPowerOpenHom`) and with pullback along
morphisms of schemes (`pullbackOpenHom_exteriorPowerOpenHom`), and recovers `f` for `r = 1`
(`exteriorPowerOpenHom_one_comp`).
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry
open Scheme.Hom
open Scheme.Opens (ι)

variable {X : Scheme.{u}} {E F G : FiniteLocallyFreeSheaf X} {U : X.Opens}

/-- The `r`-th exterior power `(⋀ʳ E)|_U ⟶ (⋀ʳ F)|_U` of a morphism `E|_U ⟶ F|_U` of finite locally
free sheaves over an open `U`. -/
def exteriorPowerOpenHom (r : ℕ) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (pullback (ι U)).obj ((exteriorPower X r).obj E) ⟶
      (pullback (ι U)).obj ((exteriorPower X r).obj F) :=
  (pullbackExteriorPowerIso (ι U) r).hom.app E ≫ (exteriorPower U r).map f ≫
    (pullbackExteriorPowerIso (ι U) r).inv.app F

/-- The exterior power of a morphism on an open is conjugate to the exterior power on that open. -/
theorem exteriorPowerOpenHom_def (r : ℕ)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    exteriorPowerOpenHom r f =
      (pullbackExteriorPowerIso (ι U) r).hom.app E ≫ (exteriorPower U r).map f ≫
        (pullbackExteriorPowerIso (ι U) r).inv.app F := (rfl)

@[simp]
theorem exteriorPowerOpenHom_id (r : ℕ) (E : FiniteLocallyFreeSheaf X) :
    exteriorPowerOpenHom r (𝟙 ((pullback (ι U)).obj E)) = 𝟙 _ := by
  simp [exteriorPowerOpenHom]

@[simp]
theorem exteriorPowerOpenHom_comp (r : ℕ)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F)
    (g : (pullback (ι U)).obj F ⟶ (pullback (ι U)).obj G) :
    exteriorPowerOpenHom r (f ≫ g) = exteriorPowerOpenHom r f ≫ exteriorPowerOpenHom r g := by
  simp [exteriorPowerOpenHom]

/-- The exterior power of the restriction of a morphism on `X` is the restriction of its exterior
power. -/
@[simp]
theorem exteriorPowerOpenHom_map (r : ℕ) (f : E ⟶ F) :
    exteriorPowerOpenHom r ((pullback (ι U)).map f) =
      (pullback (ι U)).map ((exteriorPower X r).map f) :=
  NatIso.naturality_2 (pullbackExteriorPowerIso (ι U) r) f

instance (r : ℕ) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    IsIso (exteriorPowerOpenHom r f) := by
  unfold exteriorPowerOpenHom
  infer_instance

@[simp]
theorem exteriorPowerOpenHom_inv (r : ℕ)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    exteriorPowerOpenHom r (inv f) = inv (exteriorPowerOpenHom r f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← exteriorPowerOpenHom_comp, IsIso.hom_inv_id, exteriorPowerOpenHom_id]

/-- Exterior powers preserve the commutative squares whose vertical sides are restrictions of
morphisms on `X`. -/
theorem _root_.CategoryTheory.CommSq.exteriorPowerOpenHom (r : ℕ)
    {E' F' : FiniteLocallyFreeSheaf X}
    {m : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F}
    {m' : (pullback (ι U)).obj E' ⟶ (pullback (ι U)).obj F'} {u : E ⟶ E'} {v : F ⟶ F'}
    (sq : CommSq m ((pullback (ι U)).map u) ((pullback (ι U)).map v) m') :
    CommSq (exteriorPowerOpenHom r m) ((pullback (ι U)).map ((exteriorPower X r).map u))
      ((pullback (ι U)).map ((exteriorPower X r).map v)) (exteriorPowerOpenHom r m') :=
  ⟨by simpa only [exteriorPowerOpenHom_comp, exteriorPowerOpenHom_map] using
    congrArg (FiniteLocallyFreeSheaf.exteriorPowerOpenHom r) sq.w⟩

/-- For `r = 1` the exterior power of `f` is `f`, through the isomorphisms `⋀¹ E ≅ E`. -/
@[reassoc]
theorem exteriorPowerOpenHom_one_comp (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    exteriorPowerOpenHom 1 f ≫ (pullback (ι U)).map ((exteriorPowerOneIso X).hom.app F) =
      (pullback (ι U)).map ((exteriorPowerOneIso X).hom.app E) ≫ f := by
  have h := (exteriorPowerOneIso (U : Scheme.{u})).hom.naturality f
  simp only [← pullbackExteriorPowerIso_hom_app_comp_exteriorPowerOneIso_hom_app,
    exteriorPowerOpenHom, Category.assoc, Iso.inv_hom_id_app_assoc] at h ⊢
  rw [h, Functor.id_map]

/-- The conjugate of `⋀ʳ` of a morphism by the comparisons of two iterated pullbacks, which are
compatible with the formation of exterior powers, is `⋀ʳ` of its conjugate. -/
private theorem conj_exteriorPowerOpenHom {Y V : Scheme.{u}} (r : ℕ) (k : V ⟶ U) (j : V ⟶ Y)
    {E' F' : FiniteLocallyFreeSheaf Y}
    {a : (pullback j).obj E' ≅ (pullback k).obj ((pullback (ι U)).obj E)}
    {b : (pullback j).obj F' ≅ (pullback k).obj ((pullback (ι U)).obj F)}
    {a' : (pullback j).obj ((exteriorPower Y r).obj E') ≅
      (pullback k).obj ((pullback (ι U)).obj ((exteriorPower X r).obj E))}
    {b' : (pullback j).obj ((exteriorPower Y r).obj F') ≅
      (pullback k).obj ((pullback (ι U)).obj ((exteriorPower X r).obj F))}
    (ha : a'.hom ≫ (pullback k).map ((pullbackExteriorPowerIso (ι U) r).hom.app E) ≫
        (pullbackExteriorPowerIso k r).hom.app _ =
      (pullbackExteriorPowerIso j r).hom.app E' ≫ (exteriorPower V r).map a.hom)
    (hb : b'.hom ≫ (pullback k).map ((pullbackExteriorPowerIso (ι U) r).hom.app F) ≫
        (pullbackExteriorPowerIso k r).hom.app _ =
      (pullbackExteriorPowerIso j r).hom.app F' ≫ (exteriorPower V r).map b.hom)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    a'.hom ≫ (pullback k).map (exteriorPowerOpenHom r f) ≫ b'.inv =
      (pullbackExteriorPowerIso j r).hom.app E' ≫
        (exteriorPower V r).map (a.hom ≫ (pullback k).map f ≫ b.inv) ≫
        (pullbackExteriorPowerIso j r).inv.app F' := by
  -- On `U` and on `V`, the comparisons of pullback with exterior powers are natural.
  have hf : (pullback k).map (exteriorPowerOpenHom r f) ≫
      (pullback k).map ((pullbackExteriorPowerIso (ι U) r).hom.app F) ≫
        (pullbackExteriorPowerIso k r).hom.app _ =
      (pullback k).map ((pullbackExteriorPowerIso (ι U) r).hom.app E) ≫
        (pullbackExteriorPowerIso k r).hom.app _ ≫
          (exteriorPower V r).map ((pullback k).map f) := by
    have h : exteriorPowerOpenHom r f ≫ (pullbackExteriorPowerIso (ι U) r).hom.app F =
        (pullbackExteriorPowerIso (ι U) r).hom.app E ≫ (exteriorPower U r).map f := by
      simp [exteriorPowerOpenHom]
    rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc]
    exact congrArg _ ((pullbackExteriorPowerIso k r).hom.naturality f)
  rw [← cancel_mono ((pullbackExteriorPowerIso j r).hom.app F' ≫ (exteriorPower V r).map b.hom)]
  simp only [← hb, Category.assoc, Iso.inv_hom_id_assoc, hf, reassoc_of% ha]
  simp only [hb, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Exterior powers commute with restriction to smaller opens. -/
@[simp]
theorem restrictOpenHom_exteriorPowerOpenHom {V : X.Opens} (h : V ≤ U) (r : ℕ)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom h (exteriorPowerOpenHom r f) =
      exteriorPowerOpenHom r (restrictOpenHom h f) := by
  have key (K : FiniteLocallyFreeSheaf X) :
      (restrictOpenIso h).hom.app ((exteriorPower X r).obj K) ≫
          (pullback (X.homOfLE h)).map ((pullbackExteriorPowerIso (ι U) r).hom.app K) ≫
          (pullbackExteriorPowerIso (X.homOfLE h) r).hom.app _ =
        (pullbackExteriorPowerIso (ι V) r).hom.app K ≫
          (exteriorPower V r).map ((restrictOpenIso h).hom.app K) := by
    rw [← cancel_mono ((exteriorPower V r).map ((restrictOpenIso h).inv.app K))]
    have := map_pullbackExteriorPowerIso_hom_app_comp_pullbackCompIsoOfEq (X.homOfLE_ι h) r K
    simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc, this, ← Functor.map_comp,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    simp
  -- The components of the isomorphisms in the conjugation formula are those of `restrictOpenIso h`.
  rw [restrictOpenHom_def, exteriorPowerOpenHom_def r (restrictOpenHom h f), restrictOpenHom_def]
  exact conj_exteriorPowerOpenHom r (X.homOfLE h) (ι V) (a := (restrictOpenIso h).app E)
    (b := (restrictOpenIso h).app F) (a' := (restrictOpenIso h).app _)
    (b' := (restrictOpenIso h).app _) (key E) (key F) f

/-- Exterior powers commute with pullback along a morphism of schemes, through the isomorphisms
`g^* ⋀ʳ E ≅ ⋀ʳ g^* E`. -/
theorem pullbackOpenHom_exteriorPowerOpenHom {X' : Scheme.{u}} (g : X' ⟶ X) {V : X'.Opens}
    (hle : V ≤ g ⁻¹ᵁ U) (r : ℕ) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom g hle (exteriorPowerOpenHom r f) ≫
        (pullback (ι V)).map ((pullbackExteriorPowerIso g r).hom.app F) =
      (pullback (ι V)).map ((pullbackExteriorPowerIso g r).hom.app E) ≫
        exteriorPowerOpenHom r (pullbackOpenHom g hle f) := by
  have key (K : FiniteLocallyFreeSheaf X) :
      ((pullback (ι V)).map ((pullbackExteriorPowerIso g r).inv.app K) ≫
          (pullbackOpenIso g hle).hom.app ((exteriorPower X r).obj K)) ≫
          (pullback (g.resLE U V hle)).map ((pullbackExteriorPowerIso (ι U) r).hom.app K) ≫
          (pullbackExteriorPowerIso (g.resLE U V hle) r).hom.app _ =
        (pullbackExteriorPowerIso (ι V) r).hom.app ((pullback g).obj K) ≫
          (exteriorPower V r).map ((pullbackOpenIso g hle).hom.app K) := by
    rw [← cancel_mono ((exteriorPower V r).map ((pullbackOpenIso g hle).inv.app K))]
    have := map_pullbackExteriorPowerIso_hom_app_comp_pullbackCompIsoOfCommSq
      ⟨Scheme.Hom.resLE_comp_ι g hle⟩ r K
    simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc, this, ← Functor.map_comp,
      ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    simp
  have h := conj_exteriorPowerOpenHom r (g.resLE U V hle) (ι V)
      (a := (pullbackOpenIso g hle).app E) (b := (pullbackOpenIso g hle).app F)
      (a' := ((pullback (ι V)).mapIso ((pullbackExteriorPowerIso g r).app E)).symm ≪≫
        (pullbackOpenIso g hle).app _)
      (b' := ((pullback (ι V)).mapIso ((pullbackExteriorPowerIso g r).app F)).symm ≪≫
        (pullbackOpenIso g hle).app _) (key E) (key F) f
  rw [exteriorPowerOpenHom_def r (pullbackOpenHom g hle f), pullbackOpenHom_def g hle f]
  simp only [Iso.app_hom, Iso.app_inv] at h
  rw [← h]
  simp [pullbackOpenHom_def, ← Functor.map_comp_assoc]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
