/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Kernel
public import TauCeti.CategoryTheory.Sites.CommRingCat.Quotient

/-!
# The quotient of a sheaf of rings by an ideal sheaf

Let `R` be a sheaf of commutative rings on a site and `N ⊆ R` an ideal sheaf. The rings
`R(U) ⧸ N(U)` form a presheaf of rings (`SheafOfModules.Submodule.quotientPresheaf`), which is not
a sheaf in general; its sheafification is the quotient sheaf `R ⧸ N`
(`SheafOfModules.Submodule.quotient`), with the projection `N.toQuotient : R ⟶ R ⧸ N`.

The projection has the following properties:

* when the rings live in the universe of the site and the forgetful functor of commutative rings
  preserves sheafification (for instance on a topological space), its ideal kernel is exactly `N`
  (`SheafOfModules.Submodule.idealKernel_toQuotient`), so a section of `R` maps to zero in
  `R ⧸ N` exactly when it is a section of `N`;
* under the same hypotheses, it is locally surjective
  (`SheafOfModules.Submodule.isLocallySurjective_toQuotient`);
* it is universal among morphisms of sheaves of commutative rings killing `N`: a morphism
  `φ : R ⟶ S` to a sheaf of commutative rings whose ideal kernel contains `N` factors uniquely
  through it (`SheafOfModules.Submodule.quotientLift`, `toQuotient_quotientLift`,
  `quotient_hom_ext`).

In particular, for ideal sheaves `N ≤ N'` the projection onto `R ⧸ N'` induces the reduction
`R ⧸ N ⟶ R ⧸ N'` (`SheafOfModules.Submodule.quotientFactor`), functorially in the inclusion.

When `R` is the structure sheaf of a locally ringed space and `N` is proper over every nonempty
open set, the quotient sheaf is the structure sheaf of the closed subspace cut out by `N`
(`AlgebraicGeometry.LocallyRingedSpace.quotient`); for an ideal of definition `𝒥` of a formal
scheme `X`, which is always proper over every nonempty open set, it is the structure sheaf
`O_X ⧸ 𝒥` of the quotient `X_𝒥` on the underlying space of `X`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.5.2.
* K. Fujiwara and F. Kato, *Foundations of Rigid Geometry I*, Ch. I, 1.1.19–1.1.20.
-/

public section

universe v₁ u₁ u

open CategoryTheory Opposite
open TauCeti.SheafOfModules

namespace SheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {R : Sheaf J CommRingCat.{u}}
  (N : (SheafOfModules.unit (ringCatSheaf R)).Submodule)

/-! ### The quotient presheaf -/

/-- The presheaf of quotient rings `U ↦ R(U) ⧸ N(U)`, with the restriction maps induced by those
of `R`. Its sheafification is the quotient sheaf `N.quotient`. -/
noncomputable abbrev quotientPresheaf : Cᵒᵖ ⥤ CommRingCat.{u} :=
  TauCeti.CategoryTheory.Presheaf.quotientPresheaf R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f))

/-- The projection of `R` onto the presheaf of quotient rings `U ↦ R(U) ⧸ N(U)`. -/
noncomputable def toQuotientPresheaf : R.obj ⟶ N.quotientPresheaf :=
  TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f))

/-- The projection onto the quotient presheaf is the quotient map on every ring of sections. -/
@[simp]
theorem toQuotientPresheaf_app_apply {U : Cᵒᵖ} (s : R.obj.obj U) :
    N.toQuotientPresheaf.app U s = Ideal.Quotient.mk (N.sections U) s :=
  TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf_app_apply R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f)) U s

/-- The projection onto the quotient presheaf is surjective on every ring of sections. -/
theorem toQuotientPresheaf_app_surjective (U : Cᵒᵖ) :
    Function.Surjective (N.toQuotientPresheaf.app U) :=
  TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf_app_surjective R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f)) U

/-- The projection onto the quotient presheaf is an epimorphism of presheaves. -/
instance : Epi N.toQuotientPresheaf :=
  TauCeti.CategoryTheory.Presheaf.epi_toQuotientPresheaf R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f))

/-! ### The quotient sheaf -/

variable [HasWeakSheafify J CommRingCat.{u}]

/-- The quotient `R ⧸ N` of a sheaf of commutative rings `R` by an ideal sheaf `N`: the
sheafification of the presheaf of quotient rings `U ↦ R(U) ⧸ N(U)`. -/
noncomputable abbrev quotient : Sheaf J CommRingCat.{u} :=
  TauCeti.CategoryTheory.Presheaf.quotientSheaf R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f)) J

/-- The projection `R ⟶ R ⧸ N` onto the quotient sheaf. -/
noncomputable def toQuotient : R ⟶ N.quotient :=
  ⟨TauCeti.CategoryTheory.Presheaf.toQuotientSheaf R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f)) J⟩

/-- The projection onto the quotient sheaf is the projection onto the quotient presheaf followed by
the sheafification map. -/
theorem toQuotient_hom :
    N.toQuotient.hom = N.toQuotientPresheaf ≫ toSheafify J N.quotientPresheaf :=
  TauCeti.CategoryTheory.Presheaf.toQuotientSheaf_def R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f)) J

/-- The projection onto the quotient sheaf sends a section to the sheafified class of the section
modulo `N`. -/
theorem toQuotient_hom_app_apply {U : Cᵒᵖ} (s : R.obj.obj U) :
    N.toQuotient.hom.app U s =
      (toSheafify J N.quotientPresheaf).app U (N.toQuotientPresheaf.app U s) := by
  rw [toQuotient_hom]
  rfl

/-! ### The universal property -/

variable {S : Sheaf J CommRingCat.{u}} (φ : R ⟶ S) (hφ : N ≤ Sheaf.idealKernel φ)

/-- **The universal property of the quotient sheaf.** A morphism `φ : R ⟶ S` of sheaves of
commutative rings whose ideal kernel contains `N` factors through `R ⧸ N`
(`toQuotient_quotientLift`), and uniquely so (`quotient_hom_ext`). -/
noncomputable def quotientLift : N.quotient ⟶ S :=
  TauCeti.CategoryTheory.Presheaf.quotientSheafLift R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f)) J φ.hom
    (fun U _ hs ↦ (Sheaf.le_idealKernel_iff φ N).mp hφ U _ (mem_sections.mp hs))

@[reassoc (attr := simp)]
theorem toQuotient_quotientLift : N.toQuotient ≫ N.quotientLift φ hφ = φ := by
  ext1
  exact TauCeti.CategoryTheory.Presheaf.toQuotientSheaf_comp_quotientSheafLift_hom R.obj
    (fun U ↦ N.sections U) (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f)) J φ.hom
    (fun U _ hs ↦ (Sheaf.le_idealKernel_iff φ N).mp hφ U _ (mem_sections.mp hs))

/-- Morphisms out of the quotient sheaf agree when they agree after the projection. -/
theorem quotient_hom_ext {ψ₁ ψ₂ : N.quotient ⟶ S} (h : N.toQuotient ≫ ψ₁ = N.toQuotient ≫ ψ₂) :
    ψ₁ = ψ₂ :=
  TauCeti.CategoryTheory.Presheaf.quotientSheaf_hom_ext R.obj (fun U ↦ N.sections U)
    (fun f ↦ Ideal.map_le_iff_le_comap.mp (N.map_sections_le f)) J (congrArg (·.hom) h)

/-- The projection onto the quotient sheaf is an epimorphism of sheaves. -/
instance : Epi N.toQuotient :=
  ⟨fun _ _ h ↦ quotient_hom_ext N h⟩

/-! ### Functoriality in the ideal sheaf -/

/-- The projection onto the quotient sheaf kills `N`. -/
theorem le_idealKernel_toQuotient : N ≤ Sheaf.idealKernel N.toQuotient := by
  refine (Sheaf.le_idealKernel_iff _ _).mpr fun U s hs ↦ ?_
  have key (t : R.obj.obj U) (ht : t ∈ N.sections U) : N.toQuotient.hom.app U t = 0 := by
    have h0 : N.toQuotientPresheaf.app U t = 0 := by
      rw [toQuotientPresheaf_app_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
    rw [toQuotient_hom_app_apply, h0, map_zero]
  exact key s (mem_sections.mpr hs)

variable {N} {N' N'' : (SheafOfModules.unit (ringCatSheaf R)).Submodule}

/-- For ideal sheaves `N ≤ N'`, the reduction `R ⧸ N ⟶ R ⧸ N'` induced by the identity of `R`:
the sheaf analogue of `Ideal.Quotient.factor`. -/
noncomputable def quotientFactor (h : N ≤ N') : N.quotient ⟶ N'.quotient :=
  N.quotientLift N'.toQuotient (h.trans N'.le_idealKernel_toQuotient)

/-- The reduction commutes with the projections from `R`. -/
@[reassoc (attr := simp)]
theorem toQuotient_quotientFactor (h : N ≤ N') :
    N.toQuotient ≫ quotientFactor h = N'.toQuotient :=
  N.toQuotient_quotientLift _ _

/-- The reduction from a quotient to itself is the identity. -/
@[simp]
theorem quotientFactor_refl : quotientFactor (le_refl N) = 𝟙 _ :=
  N.quotient_hom_ext (by simp)

/-- The reductions compose. -/
@[reassoc (attr := simp)]
theorem quotientFactor_comp (h : N ≤ N') (h' : N' ≤ N'') :
    quotientFactor h ≫ quotientFactor h' = quotientFactor (h.trans h') :=
  N.quotient_hom_ext (by simp)

/-! ### The kernel of the projection

Sheafification is locally injective and locally surjective when the forgetful functor of
commutative rings preserves it; this needs the rings to live in the universe of the site. -/

section Kernel

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u₁ v₁})]
  {R : Sheaf J CommRingCat.{max u₁ v₁}} (N : (SheafOfModules.unit (ringCatSheaf R)).Submodule)
  [HasWeakSheafify J CommRingCat.{max u₁ v₁}]
  [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u₁ v₁})]
  [J.PreservesSheafification (CategoryTheory.forget CommRingCat.{max u₁ v₁})]

/-- Every section of the quotient sheaf is locally the image of a section of `R`. -/
instance isLocallySurjective_toQuotient :
    Sheaf.IsLocallySurjective N.toQuotient := by
  have : Presheaf.IsLocallySurjective J N.toQuotientPresheaf :=
    Presheaf.isLocallySurjective_of_surjective J _ N.toQuotientPresheaf_app_surjective
  rw [Sheaf.IsLocallySurjective, toQuotient_hom]
  infer_instance

/-- **The kernel of the projection onto the quotient sheaf.** A section of `R` maps to zero in
`R ⧸ N` exactly when it is a section of the ideal sheaf `N`. -/
@[simp]
theorem idealKernel_toQuotient :
    Sheaf.idealKernel N.toQuotient = N := by
  refine le_antisymm (le_iff_sections.mpr fun U s hs ↦ ?_) N.le_idealKernel_toQuotient
  -- a section killed by the sheafification map is locally killed in the quotient presheaf,
  -- so it lies locally in `N`, hence in `N` because `N` is a sheaf
  rw [mem_sections, Sheaf.idealKernel_obj] at hs
  have h0 : N.toQuotient.hom.app U s = 0 := RingHom.mem_ker.mp hs
  rw [toQuotient_hom_app_apply] at h0
  have hmem := Presheaf.equalizerSieve_mem J (toSheafify J N.quotientPresheaf)
    (N.toQuotientPresheaf.app U s) 0 (h0.trans (map_zero _).symm)
  refine mem_sections.mpr (N.isSheaf s (J.superset_covering (fun V f hf ↦ ?_) hmem))
  have hf' : N.quotientPresheaf.map f.op (N.toQuotientPresheaf.app U s) = 0 :=
    hf.trans (map_zero _)
  rw [← NatTrans.naturality_apply, toQuotientPresheaf_app_apply] at hf'
  exact mem_sections.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf')

/-- A section of `R` maps to zero in the quotient sheaf `R ⧸ N` exactly when it is a section
of `N`. -/
@[simp]
theorem toQuotient_app_eq_zero_iff {U : Cᵒᵖ} {s : R.obj.obj U} :
    N.toQuotient.hom.app U s = 0 ↔ s ∈ N.sections U := by
  rw [← RingHom.mem_ker, ← Sheaf.idealKernel_obj, idealKernel_toQuotient]
  exact mem_sections.symm

end Kernel

end SheafOfModules.Submodule
