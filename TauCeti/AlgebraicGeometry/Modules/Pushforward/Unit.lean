/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections of the direct image of the structure sheaf

On an open of the target, the sections of the direct image of the structure sheaf are
the regular functions on the inverse image. Scalars act through the section ring map. If all
these ring maps are isomorphisms, the module-sheaf unit identifies the two structure sheaves
(`AlgebraicGeometry.Scheme.Hom.isIso_unitToPushforwardObjUnit_of_isIso_app`). If the direct image
is quasi-coherent, all these ring maps are isomorphisms as soon as those over the members of an
affine open cover are (`AlgebraicGeometry.Scheme.Hom.isIso_app_of_forall_exists_isAffineOpen`).
The unit is an epimorphism as soon as some morphism of modules `𝒪_Y ⟶ f_* 𝒪_X` is one
(`AlgebraicGeometry.Scheme.Hom.epi_unitToPushforwardObjUnit_of_epi`).

The map `𝒪_Y ⟶ f_* 𝒪_X` determines the unit `M ⟶ f_* f^* M` of the adjunction between pullback and
direct image, for every sheaf of modules `M` on `Y`: tensor it with `M` and apply the projection
morphism (`AlgebraicGeometry.Scheme.Hom.pullbackPushforwardAdjunction_unit_app_eq`).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}}

/-- Sections of the direct image of the structure sheaf over an open are regular functions
on the inverse image. -/
def pushforwardUnitSectionsLinearEquiv (f : X ⟶ Y) (U : Y.Opens) :
    letI := (f.app U).hom.toAlgebra
    Γ((pushforward f).obj (𝟙_ X.Modules), U) ≃ₗ[Γ(Y, U)] Γ(X, f ⁻¹ᵁ U) := by
  letI := (f.app U).hom.toAlgebra
  have h (r : Γ(Y, U)) (x : Γ(X, f ⁻¹ᵁ U)) : r • x = f.app U r * x :=
    Algebra.smul_def r x
  exact { AddEquiv.refl _ with
    map_smul' := fun r x ↦
      (TauCeti.AlgebraicGeometry.pushforward_obj_smul f (𝟙_ X.Modules) r x).trans
        ((unit_smul_eq_mul X (f ⁻¹ᵁ U) (f.app U r) x).trans (h r x).symm) }

/-- The section comparison is the identity on the underlying additive group. -/
theorem pushforwardUnitSectionsLinearEquiv_toAddEquiv (f : X ⟶ Y) (U : Y.Opens) :
    letI := (f.app U).hom.toAlgebra
    (pushforwardUnitSectionsLinearEquiv f U).toAddEquiv = AddEquiv.refl Γ(X, f ⁻¹ᵁ U) :=
  (rfl)

/-- The forward comparison sends a direct-image section to the same regular function. -/
-- Apply before simp rewrites the section type with `pushforward_obj_obj`.
@[simp↓]
theorem pushforwardUnitSectionsLinearEquiv_apply (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ((pushforward f).obj (𝟙_ X.Modules), U)) :
    (pushforwardUnitSectionsLinearEquiv f U) s = s :=
  (rfl)

/-- The inverse comparison regards the same regular function as a direct-image section. -/
-- Apply before simp rewrites the section type with `pushforward_obj_obj`.
@[simp↓]
theorem pushforwardUnitSectionsLinearEquiv_symm_apply (f : X ⟶ Y) (U : Y.Opens)
    (x : Γ(X, f ⁻¹ᵁ U)) :
    (pushforwardUnitSectionsLinearEquiv f U).symm x = x :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A morphism inducing isomorphisms on functions over every open of its target identifies the
structure sheaf of the target with the direct image of the structure sheaf of the source.
Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/Modules/Pullback/FiniteLocallyFree.lean`. -/
theorem isIso_unitToPushforwardObjUnit_of_isIso_app (hf : ∀ U, IsIso (f.app U)) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦ ?_
  have := hf U
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (ConcreteCategory.bijective_of_isIso (f.app U))

/-- **`f_* 𝒪_X = 𝒪_Y` can be checked on an affine cover.** Let `f : X ⟶ Y` be a morphism of schemes
with quasi-coherent direct image `f_* 𝒪_X`, for instance a quasi-compact and quasi-separated one,
and suppose that every point of `Y` has an affine open neighbourhood `V` for which
`Γ(V, 𝒪_Y) ⟶ Γ(f⁻¹ V, 𝒪_X)` is an isomorphism. Then `Γ(U, 𝒪_Y) ⟶ Γ(f⁻¹ U, 𝒪_X)` is an isomorphism
for every open `U` of `Y`. -/
theorem isIso_app_of_forall_exists_isAffineOpen
    [((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).IsQuasicoherent]
    (h : ∀ y : Y, ∃ V : Y.Opens, y ∈ V ∧ IsAffineOpen V ∧ IsIso (f.app V)) (U : Y.Opens) :
    IsIso (f.app U) := by
  choose V hyV hV hfV using h
  -- On sections over `U`, the map `𝒪_Y ⟶ f_* 𝒪_X` of sheaves of modules is by definition `f.app U`.
  let φ : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : IsIso φ := Scheme.Modules.Hom.isIso_of_bijective_app φ hV
    (eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hyV y⟩)
    fun y ↦ ConcreteCategory.bijective_of_isIso (f.app (V y))
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (ConcreteCategory.bijective_of_isIso (φ.app U))

open Scheme.Modules in
/-- If some morphism of modules `𝒪_Y ⟶ f_* 𝒪_X` is an epimorphism, then so is the canonical one. -/
theorem epi_unitToPushforwardObjUnit_of_epi
    (ψ : 𝟙_ Y.Modules ⟶ (pushforward f).obj (𝟙_ X.Modules)) [Epi ψ] :
    @Epi Y.Modules _ (𝟙_ Y.Modules) ((pushforward f).obj (𝟙_ X.Modules))
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  -- By definition, the sections of `f_* 𝒪_X` over `V` are the functions on `f ⁻¹ V`, with the
  -- restriction maps `ρ`, and a function `c` on `V` acts on them as `f.app V c`. Let `s V` be the
  -- image of `1` under `ψ`, so that `ψ c = c * s V`.
  let ρ {U V : Y.Opens} (i : V ⟶ U) : Γ(X, f ⁻¹ᵁ U) →+* Γ(X, f ⁻¹ᵁ V) :=
    (X.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op).hom
  let s (V : Y.Opens) : Γ(X, f ⁻¹ᵁ V) := ψ.app V (1 : Γ(Y, V))
  have hψ (V : Y.Opens) (c : Γ(Y, V)) : ψ.app V c = f.app V c * s V :=
    (congrArg (ψ.app V) (mul_one c).symm).trans (ψ.app_smul c (1 : Γ(Y, V)))
  have hs {U V : Y.Opens} (i : V ⟶ U) : s V = ρ i (s U) :=
    (congrArg (ψ.app V) (map_one (Y.presheaf.map i.op).hom).symm).trans
      (ConcreteCategory.congr_hom (ψ.mapPresheaf.naturality i.op) (1 : Γ(Y, U)))
  -- As `ψ` is an epimorphism, every section is locally a multiple of `s`.
  have hloc {U : Y.Opens} (y : Γ(X, f ⁻¹ᵁ U)) {x : Y} (hx : x ∈ U) :
      ∃ (V : Y.Opens) (i : V ⟶ U) (c : Γ(Y, V)), x ∈ V ∧ f.app V c * s V = ρ i y := by
    obtain ⟨V, i, c, hxV, hc⟩ := exists_app_eq_of_exact
      (K := .mk ψ (0 : _ ⟶ 𝟙_ Y.Modules) Limits.comp_zero)
      ((ShortComplex.exact_iff_epi _ rfl).2 ‹_›) y rfl hx
    exact ⟨V, i, c, hxV, (hψ V c).symm.trans hc⟩
  let η : 𝟙_ Y.Modules ⟶ (pushforward f).obj (𝟙_ X.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : Sheaf.IsLocallySurjective
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf Y).map η) := by
    refine ⟨fun {U} (y : Γ(X, f ⁻¹ᵁ U)) x hx ↦ ?_⟩
    -- Near `x`, the section `s` is a unit and `y * s = b * s` for a function `b`, so `y = b`.
    obtain ⟨V, i, a, hxV, ha⟩ := hloc 1 hx
    obtain ⟨W, j, b, hxW, hb⟩ := hloc (ρ i y * s V) hxV
    have hu : IsUnit (s W) := by
      rw [hs j]
      exact (IsUnit.of_mul_eq_one_right _ (ha.trans (map_one _))).map _
    rw [map_mul, ← hs j, hu.mul_left_inj] at hb
    have hρ : ρ j (ρ i y) = ρ (j ≫ i) y := by
      simp only [ρ, Functor.map_comp, op_comp, CommRingCat.hom_comp, RingHom.comp_apply]
    -- On sections over `W`, the canonical map is `f.app W` by definition.
    exact ⟨W, j ≫ i, ⟨b, hb.trans hρ⟩, hxW⟩
  exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf Y).epi_of_epi_map (f := η)
    (Sheaf.epi_of_isLocallySurjective _)

open Scheme.Modules in
/-- The unit `M ⟶ f_* f^* M` of the adjunction between pullback and direct image is the composite
of the map `M ≅ M ⊗ 𝒪_Y ⟶ M ⊗ f_* 𝒪_X` and the projection morphism
`M ⊗ f_* 𝒪_X ⟶ f_* (f^* M ⊗ 𝒪_X) ≅ f_* f^* M`, for every sheaf of modules `M` on `Y`. -/
theorem pullbackPushforwardAdjunction_unit_app_eq (M : Y.Modules) :
    (pullbackPushforwardAdjunction f).unit.app M =
      (ρ_ M).inv ≫ M ◁ Functor.LaxMonoidal.ε (pushforward f) ≫
        f.tensorPushforwardHom M (𝟙_ X.Modules) ≫
          (pushforward f).map (ρ_ ((pullback f).obj M)).hom := by
  rw [Iso.eq_inv_comp, tensorPushforwardHom_def, Category.assoc, whisker_exchange_assoc]
  have h := rightUnitor_naturality ((pullbackPushforwardAdjunction f).unit.app M)
  simp only [Functor.comp_obj, Functor.id_obj] at h ⊢
  rw [← h, Functor.LaxMonoidal.right_unitality]

end AlgebraicGeometry.Scheme.Hom
