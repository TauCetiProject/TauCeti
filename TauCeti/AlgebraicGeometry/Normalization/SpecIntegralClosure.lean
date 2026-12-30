/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.RingTheory.IntegralClosure.TensorProduct

/-!
# Relative normalization of a morphism of affine schemes

## Main results

* `TauCeti.AlgebraicGeometry.isIso_normalizationDesc_spec_iff` characterizes the affine
  normalization comparison by injectivity and containment of the integral elements.
* `TauCeti.AlgebraicGeometry.normalizationSpecIso` identifies the relative normalization of a
  morphism of spectra with the spectrum of its integral closure, compatibly with both maps
  in the normalization factorization.
* `TauCeti.AlgebraicGeometry.overNormalizationSpecIso` states the same identification as an
  isomorphism of schemes over `Spec A`, for any morphism equal to the structure morphism, and
  `TauCeti.AlgebraicGeometry.toNormalization_overNormalizationSpecIso_hom_left` computes it on the
  map from `Spec B`.
* `TauCeti.AlgebraicGeometry.not_locallyOfFiniteType_spec_algebraMap_integralClosure_of_not_finite`
  shows that relative normalization in an algebraic algebra of infinite dimension over the
  fraction field fails to be locally of finite type over the base ring.

The comparison uses Mathlib's `Scheme.Hom.normalizationDesc`, `Scheme.ΓSpecIso`,
and `arrowIsoSpecΓOfIsAffine`, together with Tau Ceti's
`Scheme.Hom.isIso_normalizationDesc_app_iff`.

## References

* [Stacks Project, Definition 29.54.3](https://stacks.math.columbia.edu/tag/035H) and
  [Lemma 29.54.4](https://stacks.math.columbia.edu/tag/035I).
-/

public section

open _root_.AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.Spec

universe u

/-- The structure morphism of the spectrum of an integral algebra is integral. -/
instance isIntegralHom_algebraMap (A C : Type u) [CommRing A] [CommRing C] [Algebra A C]
    [h : Algebra.IsIntegral A C] : IsIntegralHom (Spec.algebraMap A C) :=
  IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr h)

end AlgebraicGeometry.Spec

namespace TauCeti.AlgebraicGeometry

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra C B]

/-- The integral-closure criterion for `C → B` is equivalent to the criterion on global
sections of the corresponding spectra, which are identified by `Scheme.ΓSpecIso`. -/
theorem appTop_injective_and_isIntegralElem_mem_range_iff :
    (Function.Injective (Spec.algebraMap C B).appTop ∧
      ∀ s, (Spec.algebraMap A B).appTop.hom.IsIntegralElem s →
        s ∈ (Spec.algebraMap C B).appTop.hom.range) ↔
      Function.Injective (algebraMap C B) ∧
        ∀ b, _root_.IsIntegral A b → b ∈ (algebraMap C B).range := by
  let g := (Spec.algebraMap C B).appTop
  let eB := Scheme.ΓSpecIso (CommRingCat.of B)
  let eC := Scheme.ΓSpecIso (CommRingCat.of C)
  have hB : Function.Bijective eB.hom := ConcreteCategory.bijective_of_isIso _
  have hC : Function.Bijective eC.hom := ConcreteCategory.bijective_of_isIso _
  have hcomp : eB.hom ∘ g = algebraMap C B ∘ eC.hom :=
    funext (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap C B))))
  have hinj : Function.Injective g ↔ Function.Injective (algebraMap C B) := by
    rw [← hB.injective.of_comp_iff g, hcomp, Function.Injective.of_comp_iff' _ hC]
  have hint (s) : (Spec.algebraMap A B).appTop.hom.IsIntegralElem s ↔
      _root_.IsIntegral A (eB.hom s) := by
    let φ := CommRingCat.ofHom (algebraMap A B)
    let eA := Scheme.ΓSpecIso (CommRingCat.of A)
    rw [_root_.IsIntegral]
    refine (RingHom.IsIntegralElem.map_iff (g := eB.hom.hom) hB.injective).symm.trans ?_
    rw [← CommRingCat.hom_comp, Scheme.ΓSpecIso_naturality φ]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hs
      exact hs.of_comp
    · have hpre : (eA.inv ≫ eA.hom ≫ φ).hom.IsIntegralElem (eB.hom s) := by
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, CommRingCat.hom_ofHom]
        exact hs
      rw [CommRingCat.hom_comp] at hpre
      exact hpre.of_comp
  have hrange : eB.hom ⁻¹' Set.range (algebraMap C B) = Set.range g.hom := by
    rw [← hC.surjective.range_comp (algebraMap C B), ← hcomp, Set.range_comp,
      hB.injective.preimage_image]
  have hmem (s) : eB.hom s ∈ (algebraMap C B).range ↔ s ∈ g.hom.range := by
    simpa only [Set.mem_preimage, ← RingHom.coe_range, SetLike.mem_coe] using
      Set.ext_iff.mp hrange s
  refine and_congr hinj ?_
  exact (forall_congr' fun s ↦ imp_congr (hint s) (hmem s).symm).trans
    (hB.surjective.forall (p := fun b ↦ _root_.IsIntegral A b → b ∈ (algebraMap C B).range)).symm

variable [Algebra A C] [IsScalarTower A C B]

/-- In a tower of rings with `Spec C → Spec A` integral, the comparison from the relative
normalization of `Spec A` in `Spec B` to `Spec C` is an isomorphism exactly when `C → B` is
injective and its image contains the elements integral over `A` (Stacks, Tag 035I). -/
theorem isIso_normalizationDesc_spec_iff [IsIntegralHom (Spec.algebraMap A C)] :
    IsIso ((Spec.algebraMap A B).normalizationDesc (Spec.algebraMap C B) (Spec.algebraMap A C)
      (Spec.algebraMap_comp_algebraMap A C B).symm) ↔
      Function.Injective (algebraMap C B) ∧
        ∀ b, _root_.IsIntegral A b → b ∈ (algebraMap C B).range := by
  let f := Spec.algebraMap A B
  let g := Spec.algebraMap C B
  let h := Spec.algebraMap A C
  have H : f = g ≫ h := (Spec.algebraMap_comp_algebraMap A C B).symm
  let k := f.normalizationDesc g h H
  have hiso : IsIso k ↔ IsIso k.appTop := by
    have : IsAffine f.normalization := isAffine_of_isAffineHom k
    refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (arrowIsoSpecΓOfIsAffine k)).trans ?_
    exact (isIso_iff_of_reflects_iso k.appTop.op Scheme.Spec).trans (isIso_op_iff _)
  have htop : g.appLE ⊤ ⊤ le_top = g.appTop := by
    simpa only [Scheme.Hom.preimage_top] using g.appLE_eq_app (U := ⊤)
  have hcriterion := f.isIso_normalizationDesc_app_iff g h H (isAffineOpen_top _)
  simp only [Scheme.Hom.preimage_top, htop] at hcriterion
  rw [hiso, hcriterion]
  exact appTop_injective_and_isIntegralElem_mem_range_iff

variable [IsIntegralClosure C A B]

/-- If `C` is the integral closure of `A` in `B`, the canonical map from the relative
normalization of `Spec A` in `Spec B` to `Spec C` is an isomorphism (Stacks, Tags 035H and 035I). -/
theorem isIso_normalizationDesc_spec_of_isIntegralClosure :
    IsIso (@Scheme.Hom.normalizationDesc _ _ (Spec.algebraMap A B) inferInstance inferInstance _
      (Spec.algebraMap C B) (Spec.algebraMap A C)
      (Spec.isIntegralHom_algebraMap A C (h := IsIntegralClosure.isIntegral_algebra A B))
      (Spec.algebraMap_comp_algebraMap A C B).symm) := by
  have := IsIntegralClosure.isIntegral_algebra A (A := C) B
  exact isIso_normalizationDesc_spec_iff.mpr ⟨IsIntegralClosure.algebraMap_injective C A B,
    fun _ hb ↦ RingHom.mem_range.mpr ((IsIntegralClosure.isIntegral_iff (A := C)).mp hb)⟩

/-- If `C` is the integral closure of `A` in `B`, the canonical isomorphism from the relative
normalization of `Spec A` in `Spec B` to `Spec C` (Stacks, Tags 035H and 035I). -/
noncomputable def normalizationSpecIso (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B] [IsIntegralClosure C A B] :
    (Spec.algebraMap A B).normalization ≅ Spec (CommRingCat.of C) :=
  letI := IsIntegralClosure.isIntegral_algebra A (A := C) B
  letI := isIso_normalizationDesc_spec_of_isIntegralClosure (A := A) (B := B) (C := C)
  asIso ((Spec.algebraMap A B).normalizationDesc (Spec.algebraMap C B) (Spec.algebraMap A C)
    (Spec.algebraMap_comp_algebraMap A C B).symm)

/-- The forward map of the affine normalization comparison is the universal descent morphism. -/
theorem normalizationSpecIso_hom :
    (normalizationSpecIso A B C).hom =
      @Scheme.Hom.normalizationDesc _ _ (Spec.algebraMap A B) inferInstance inferInstance _
        (Spec.algebraMap C B) (Spec.algebraMap A C)
        (Spec.isIntegralHom_algebraMap A C (h := IsIntegralClosure.isIntegral_algebra A B))
        (Spec.algebraMap_comp_algebraMap A C B).symm := (rfl)

/-- The affine normalization isomorphism identifies the map from `Spec B` with the map given
by the inclusion of its integral closure. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationSpecIso_hom :
    (Spec.algebraMap A B).toNormalization ≫ (normalizationSpecIso A B C).hom =
      Spec.algebraMap C B := by
  rw [normalizationSpecIso_hom, Scheme.Hom.toNormalization_normalizationDesc]

/-- The affine normalization isomorphism identifies the structure map to `Spec A`. -/
@[reassoc (attr := simp)]
theorem normalizationSpecIso_hom_algebraMap :
    (normalizationSpecIso A B C).hom ≫ Spec.algebraMap A C =
      (Spec.algebraMap A B).fromNormalization := by
  rw [normalizationSpecIso_hom, Scheme.Hom.normalizationDesc_comp]

/-- If `C` is the integral closure of `A` in `B`, the relative normalization of a morphism
`Spec B ⟶ Spec A` equal to the structure morphism is `Spec C`, as schemes over `Spec A`.

The equality `h` lets the morphism come in another form, for instance through the generic point of
`Spec A` when `B` is its function field. -/
noncomputable def overNormalizationSpecIso (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B] [IsIntegralClosure C A B]
    {f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)} [QuasiCompact f] [QuasiSeparated f]
    (h : f = Spec.algebraMap A B) :
    Over.mk f.fromNormalization ≅ Over.mk (Spec.algebraMap A C) := by
  subst h
  exact Over.isoMk (normalizationSpecIso A B C) normalizationSpecIso_hom_algebraMap

/-- The identification `overNormalizationSpecIso` sends the map from `Spec B` to the relative
normalization to the spectrum of the inclusion of the integral closure `C` into `B`. -/
@[reassoc (attr := simp)]
theorem toNormalization_overNormalizationSpecIso_hom_left (A B C : Type u) [CommRing A]
    [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
    [IsIntegralClosure C A B] {f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)}
    [QuasiCompact f] [QuasiSeparated f] (h : f = Spec.algebraMap A B) :
    f.toNormalization ≫ (overNormalizationSpecIso A B C h).hom.left = Spec.algebraMap C B := by
  subst h
  exact toNormalization_normalizationSpecIso_hom

open scoped nonZeroDivisors in
/-- If `B` is integrally closed and integral over `A`, and `L` is both a total ring of
fractions of `B` and a fraction ring of `A`, then `Spec B` is the normalization of `Spec A`
in any fraction ring `F` of `A`, compatibly with the structure morphism. -/
theorem exists_normalizationIso_of_isFractionRing (A B : Type u)
    [CommRing A] [CommRing B] [IsIntegrallyClosed B]
    [Algebra A B] [Algebra.IsIntegral A B]
    (L : Type*) [CommRing L] [Algebra B L] [Algebra A L] [IsScalarTower A B L]
    [IsFractionRing B L] [IsFractionRing A L]
    (F : Type u) [CommRing F] [Algebra A F] [IsFractionRing A F]
    (g : Spec (.of F) ⟶ Spec (.of A)) [QuasiCompact g] [QuasiSeparated g]
    (hg : g = Spec.algebraMap A F) :
    ∃ e : Spec (.of B) ≅ g.normalization, e.hom ≫ g.fromNormalization = Spec.algebraMap A B := by
  let e : L ≃ₐ[A] F := IsLocalization.algEquiv A⁰ _ _
  let ψ := e.toAlgHom.comp (IsScalarTower.toAlgHom A B L)
  let _ := ψ.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom ψ
  have : IsIntegralClosure B A F := IsIntegralClosure.of_algEquiv B e fun _ ↦ rfl
  let i := overNormalizationSpecIso A F B hg
  exact ⟨(Over.forget _).mapIso i.symm, Over.w i.inv⟩

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- Let `F` be the fraction field of a commutative ring `A`, and `L` an algebraic commutative
`F`-algebra with compatible `A`-algebra structure. If `L` is not a finite `F`-module, the morphism
`Spec (integralClosure A L) ⟶ Spec A` is not locally of finite type. -/
theorem not_locallyOfFiniteType_spec_algebraMap_integralClosure_of_not_finite
    (A F L : Type u) [CommRing A] [Field F] [Algebra A F] [IsFractionRing A F]
    [CommRing L] [Algebra A L] [Algebra F L] [IsScalarTower A F L] [Algebra.IsAlgebraic F L]
    (hL : ¬ Module.Finite F L) :
    ¬ LocallyOfFiniteType (Spec.algebraMap A (integralClosure A L)) := by
  intro hType
  have : Algebra.FiniteType A (integralClosure A L) :=
    LocallyOfFiniteType.Spec_algebraMap_iff.mp hType
  have hModule : Module.Finite A (integralClosure A L) := Algebra.IsIntegral.finite
  have hGenerators : (integralClosure A L).toSubmodule.FG :=
    (Module.Finite.iff_fg (N := (integralClosure A L).toSubmodule)).mp hModule
  have hSpan : (Submodule.span F ((integralClosure A L).toSubmodule : Set L)).FG := hGenerators.span
  rw [Subalgebra.coe_toSubmodule, span_integralClosure_eq_top] at hSpan
  exact hL ⟨hSpan⟩

end TauCeti.AlgebraicGeometry
