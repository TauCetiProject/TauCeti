/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.HomologicalComplex
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.RingTheory.DeRham.Differential

/-!
# The relative de Rham complex of presheaves of rings

Exterior differentiation for a morphism of presheaves of commutative rings is defined
sectionwise using the de Rham complex of the map on sections. The sectionwise differentials
are linear over the source presheaf and commute with restriction, so they give a cochain
complex of presheaves of modules. This complex can be sheafified for applications to ringed
spaces.
-/

public section

open CategoryTheory Opposite

universe u v w

noncomputable section

namespace PresheafOfModulesOfCommRing

open DifferentialsConstruction

variable {C : Type v} [Category.{w} C] {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ B)

/-- The presheaf of relative exterior forms before restriction of scalars or sheafification. -/
abbrev deRhamForms (n : ℕ) : PresheafOfModulesOfCommRing.{u} B :=
  (exteriorPower n).obj (relativeDifferentials' φ)

/-- Restriction sends the coefficient and factors of an elementary form to their restrictions. -/
@[simp]
theorem deRhamForms_map_elementary {n : ℕ} {U V : Cᵒᵖ} (i : U ⟶ V)
    (c : B.obj U) (b : Fin n → B.obj U) :
    let : Algebra (A.obj U) (B.obj U) := (φ.app U).hom.toAlgebra
    let : Algebra (A.obj V) (B.obj V) := (φ.app V).hom.toAlgebra
    (deRhamForms φ n).map i (TauCeti.DeRham.elementary (A.obj U) c b) =
      TauCeti.DeRham.elementary (A.obj V) (B.map i c) (fun j ↦ B.map i (b j)) := by
  dsimp only
  rw [TauCeti.DeRham.elementary_def, TauCeti.DeRham.elementary_def]
  -- Identify the exterior power on sections with the carrier of the presheaf of forms.
  erw [PresheafOfModules.map_smul, exteriorPower_obj_map_mk]
  congr 2
  funext j
  exact relativeDifferentials'_map_d φ i (b j)

private theorem deRhamD_naturality (n : ℕ) {U V : Cᵒᵖ} (i : U ⟶ V)
    (ω : (deRhamForms φ n).obj U) :
    let : Algebra (A.obj U) (B.obj U) := (φ.app U).hom.toAlgebra
    let : Algebra (A.obj V) (B.obj V) := (φ.app V).hom.toAlgebra
    (deRhamForms φ (n + 1)).map i (TauCeti.DeRham.d (A.obj U) (B.obj U) n ω) =
      TauCeti.DeRham.d (A.obj V) (B.obj V) n ((deRhamForms φ n).map i ω) := by
  let : Algebra (A.obj U) (B.obj U) := (φ.app U).hom.toAlgebra
  let : Algebra (A.obj V) (B.obj V) := (φ.app V).hom.toAlgebra
  dsimp only
  induction ω using TauCeti.DeRham.induction_elementary with
  | add x y hx hy =>
    let ρ (k : ℕ) :
        TauCeti.DeRham.Forms (A.obj U) (B.obj U) k →+
          TauCeti.DeRham.Forms (A.obj V) (B.obj V) k :=
      ((deRhamForms φ k).map i).hom.toAddMonoidHom
    -- The bundled section restriction and its underlying additive map act on the same forms.
    change ρ (n + 1) (TauCeti.DeRham.d (A.obj U) (B.obj U) n (x + y)) =
      TauCeti.DeRham.d (A.obj V) (B.obj V) n (ρ n (x + y))
    change ρ (n + 1) (TauCeti.DeRham.d (A.obj U) (B.obj U) n x) =
      TauCeti.DeRham.d (A.obj V) (B.obj V) n (ρ n x) at hx
    change ρ (n + 1) (TauCeti.DeRham.d (A.obj U) (B.obj U) n y) =
      TauCeti.DeRham.d (A.obj V) (B.obj V) n (ρ n y) at hy
    simp only [map_add, hx, hy]
  | elem c b =>
    simp only [deRhamForms_map_elementary, TauCeti.DeRham.d_elementary_cons]
    calc
      _ = (deRhamForms φ (n + 1)).map i
          (TauCeti.DeRham.elementary (A.obj U) 1 (Fin.cons c b)) := by
            rw [TauCeti.DeRham.elementary_one, Function.comp_def]
      _ = _ := by
        rw [deRhamForms_map_elementary, map_one, TauCeti.DeRham.elementary_one,
          ← Function.comp_def (B.map i) (Fin.cons c b), Fin.comp_cons]
        -- The last expression expands the composite with the new list of factors.
        rfl

/-- The sectionwise exterior differential, linear over the source presheaf of rings. -/
def deRhamD (n : ℕ) :
    (PresheafOfModules.restrictScalars
      (Functor.whiskerRight φ (forget₂ CommRingCat RingCat))).obj (deRhamForms φ n) ⟶
      (PresheafOfModules.restrictScalars
        (Functor.whiskerRight φ (forget₂ CommRingCat RingCat))).obj
        (deRhamForms φ (n + 1)) where
  app U :=
    letI : Algebra (A.obj U) (B.obj U) := (φ.app U).hom.toAlgebra
    let res := PresheafOfModules.restrictScalars
      (Functor.whiskerRight φ (forget₂ CommRingCat RingCat))
    ModuleCat.ofHom (X := (res.obj (deRhamForms φ n)).obj U)
      (Y := (res.obj (deRhamForms φ (n + 1))).obj U)
      { toFun := TauCeti.DeRham.d (A.obj U) (B.obj U) n
        map_add' := map_add _
        map_smul' := fun r ω ↦ (TauCeti.DeRham.d (A.obj U) (B.obj U) n).map_smul r ω }
  naturality i := by
    ext x
    exact (deRhamD_naturality φ n i x).symm

/-- On sections, the differential is the algebraic exterior differential. -/
@[simp↓]
theorem deRhamD_app_apply (n : ℕ) (U : Cᵒᵖ) :
    let : Algebra (A.obj U) (B.obj U) := (φ.app U).hom.toAlgebra
    ∀ ω : TauCeti.DeRham.Forms (A.obj U) (B.obj U) n,
      (deRhamD φ n).app U ω = TauCeti.DeRham.d (A.obj U) (B.obj U) n ω :=
  fun _ ↦ (rfl)

/-- Successive sectionwise exterior differentials compose to zero. -/
@[simp, reassoc (attr := simp)]
theorem deRhamD_comp_deRhamD (n : ℕ) : deRhamD φ n ≫ deRhamD φ (n + 1) = 0 := by
  ext U ω
  let : Algebra (A.obj U) (B.obj U) := (φ.app U).hom.toAlgebra
  -- Composition and zero evaluate sectionwise, and scalar restriction keeps the carriers.
  exact TauCeti.DeRham.d_d (A := A.obj U) (B := B.obj U) ω

/-- The de Rham complex of a map of presheaves of commutative rings, before sheafification. -/
-- Expose degree evaluation so that the differential equation needs no transports.
@[expose]
def deRhamComplex :
    CochainComplex (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ℕ :=
  CochainComplex.of
    (fun n ↦ (PresheafOfModules.restrictScalars
      (Functor.whiskerRight φ (forget₂ CommRingCat RingCat))).obj (deRhamForms φ n))
    (deRhamD φ) (deRhamD_comp_deRhamD φ)

/-- In degree `n` the complex has the `n`-th exterior power of the relative
differentials, with scalars restricted to the base. -/
@[simp]
theorem deRhamComplex_X (n : ℕ) :
    (deRhamComplex φ).X n =
      (PresheafOfModules.restrictScalars
        (Functor.whiskerRight φ (forget₂ CommRingCat RingCat))).obj (deRhamForms φ n) :=
  (rfl)

/-- The differential in consecutive degrees is the sectionwise exterior differential. -/
@[simp]
theorem deRhamComplex_d (n : ℕ) :
    (deRhamComplex φ).d n (n + 1) = deRhamD φ n := by
  simp only [deRhamComplex, CochainComplex.of_d]

end PresheafOfModulesOfCommRing

end
