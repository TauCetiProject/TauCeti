/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Flat base change for sections of the structure sheaf

Let `g : Y ⟶ X` lie over the morphism `Spec R' ⟶ Spec R` induced by a ring map `R → R'`.
The sections of the structure sheaf over opens are algebras over the base
ring through `Scheme.baseRingToStructurePresheaf`. Using
`AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_comp_appLE` (from
`TauCeti.AlgebraicGeometry.Modules.GlobalSections`), this file packages pulling back sections
along `g` as an `R`-linear map `Γ(X, W) → Γ(Y, W')`, where `R` acts on `Γ(Y, W')` through
`R → R'`.

When the square is cartesian, `R → R'` is flat and `W` is quasi-compact and quasi-separated,
Mathlib's
`AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right` says that
`Γ(Y, g⁻¹ W) = R' ⊗_R Γ(X, W)`. This file restates it in terms of the base-ring maps, as a pushout
square of commutative rings and as `IsBaseChange` for the linear map above.

## Main definitions and results

* `TauCeti.AlgebraicGeometry.isPushout_baseRingToStructurePresheaf_app_of_flat`: flat base change
  for sections of the structure sheaf, as a pushout square of commutative rings.
* `TauCeti.AlgebraicGeometry.sectionsBaseChange`: pulling back sections along `g`, as an `R`-linear
  map.
* `TauCeti.AlgebraicGeometry.isBaseChange_sectionsBaseChange`: flat base change for sections of
  the structure sheaf, as `IsBaseChange`.
* `TauCeti.AlgebraicGeometry.affineSectionsTensorEquiv`: the tensor-product equivalence
  for sections over an affine open, with no flatness assumption.
* `TauCeti.AlgebraicGeometry.exists_appTop_eq_mul_of_isPullback`: denominator clearing for global
  sections after base change to a localization.
* `TauCeti.AlgebraicGeometry.span_range_appTop_eq_top_of_isPullback`: the global functions on the
  base change of an affine scheme are spanned by those of the scheme, with no flatness assumption.
* `TauCeti.AlgebraicGeometry.isPullback_isoSpec_hom_SpecMap_of_isBaseChange`: conversely, if the
  global functions on an affine scheme over `R'` are the base change of an `R`-algebra `A`, the
  scheme is the base change of `Spec A`.

## References

* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH), flat base change.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {R' : Type u} [CommRing R'] [Algebra R R']
  {Y : Scheme.{u}} [Y.Over (Spec (.of R'))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

include H in
/-- **Flat base change for sections of the structure sheaf**, as a pushout square of commutative
rings: for a flat ring map `R → R'` and a quasi-compact quasi-separated open `W` of `X`,
`Γ(Y, g⁻¹ W) = R' ⊗_R Γ(X, W)`. -/
lemma isPushout_baseRingToStructurePresheaf_app_of_flat [Module.Flat R R'] {W : X.Opens}
    (hW : IsCompact (W : Set X)) (hW' : IsQuasiSeparated (W : Set X)) {W' : Y.Opens}
    (hW'eq : W' = g ⁻¹ᵁ W) :
    IsPushout ((X.baseRingToStructurePresheaf R).app (op W)) (CommRingCat.ofHom (algebraMap R R'))
      (g.appLE W W' hW'eq.le) ((Y.baseRingToStructurePresheaf R').app (op W')) := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H (US := ⊤) (UT := ⊤)
    (UX := W) (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)
    (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) (UY := W') (by simp [hW'eq])
    (isAffineOpen_top _) (isAffineOpen_top _) hW hW'
  refine ((isIso_pushoutSection_iff ..).mp h).of_iso (Scheme.ΓSpecIso _) (Iso.refl _)
    (Scheme.ΓSpecIso _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Iso.hom_inv_id_assoc,
      Iso.refl_hom, Category.comp_id]
  · exact Category.comp_id _ |>.trans (Scheme.ΓSpecIso_naturality _)
  · simp
  · simp only [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Iso.hom_inv_id_assoc,
      Iso.refl_hom, Category.comp_id]

section LinearMap

variable (C : CommSq g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

/-- Pullback of structure sheaf sections along `g` in a commuting square, as an `R`-linear map.
Here `R` and `R'` act on sections through `Scheme.baseRingToStructurePresheaf`, and `R` acts on
the sections of `Y` through `R → R'`. -/
def sectionsBaseChange {W : X.Opens} {W' : Y.Opens} (hW : W' ≤ g ⁻¹ᵁ W) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    letI : Algebra R' Γ(Y, W') := ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
    letI : Module R Γ(Y, W') := Module.compHom _ (algebraMap R R')
    Γ(X, W) →ₗ[R] Γ(Y, W') :=
  letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  letI : Algebra R' Γ(Y, W') := ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
  letI : Module R Γ(Y, W') := Module.compHom _ (algebraMap R R')
  { toFun := g.appLE W W' hW
    map_add' := map_add _
    map_smul' r s := by
      rw [Algebra.smul_def, map_mul, RingHom.id_apply]
      exact congrArg (· * _)
        (Scheme.baseRingToStructurePresheaf_app_comp_appLE_apply C.w hW r) }

/-- `sectionsBaseChange` pulls back sections along `g`. -/
@[simp]
lemma sectionsBaseChange_apply {W : X.Opens} {W' : Y.Opens} (hW : W' ≤ g ⁻¹ᵁ W) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    letI : Algebra R' Γ(Y, W') := ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
    letI : Module R Γ(Y, W') := Module.compHom _ (algebraMap R R')
    ∀ s : Γ(X, W), sectionsBaseChange C hW s = g.appLE W W' hW s := by
  intro s
  rfl

end LinearMap

include H in
/-- **Flat base change for sections of the structure sheaf**: for a flat ring map `R → R'` and a
quasi-compact quasi-separated open `W` of `X`, pulling back sections exhibits `Γ(Y, g⁻¹ W)` as
the base change `R' ⊗_R Γ(X, W)`. -/
theorem isBaseChange_sectionsBaseChange [Module.Flat R R'] {W : X.Opens}
    (hW : IsCompact (W : Set X)) (hW' : IsQuasiSeparated (W : Set X)) {W' : Y.Opens}
    (hW'eq : W' = g ⁻¹ᵁ W) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    letI : Algebra R' Γ(Y, W') := ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
    letI : Module R Γ(Y, W') := Module.compHom _ (algebraMap R R')
    haveI : IsScalarTower R R' Γ(Y, W') := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange R' (sectionsBaseChange H.toCommSq hW'eq.le) := by
  let : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : Algebra R' Γ(Y, W') := ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
  let : Algebra Γ(X, W) Γ(Y, W') := (g.appLE W W' hW'eq.le).hom.toAlgebra
  let : Algebra R Γ(Y, W') := ((algebraMap R' Γ(Y, W')).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' Γ(Y, W') := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R Γ(X, W) Γ(Y, W') := IsScalarTower.of_algebraMap_eq fun r ↦
    (Scheme.baseRingToStructurePresheaf_app_comp_appLE_apply H.w hW'eq.le r).symm
  have := (CommRingCat.isPushout_iff_isPushout (R := R) (R' := Γ(X, W)) (S := R')
    (S' := Γ(Y, W'))).mp (isPushout_baseRingToStructurePresheaf_app_of_flat H hW hW' hW'eq)
  -- The `R`-module structure of the algebra `Γ(Y, W')` is the one restricted along `R → R'`.
  exact this.symm.out

/-- The canonical algebra equivalence from the tensor product of sections over an affine
open to sections over its preimage under base change. -/
def affineSectionsTensorEquiv {U : X.Opens} (hU : IsAffineOpen U) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U
    letI : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    Γ(X, U) ⊗[R] R' ≃ₐ[Γ(X, U)] Γ(Y, g ⁻¹ᵁ U) := by
  let W := g ⁻¹ᵁ U
  let : Algebra R Γ(X, U) := X.algebraOfOver R U
  let : Algebra R' Γ(Y, W) := Y.algebraOfOver R' W
  let : Algebra Γ(X, U) Γ(Y, W) := (g.app U).hom.toAlgebra
  let : Algebra R Γ(Y, W) := ((g.app U).hom.comp (algebraMap R Γ(X, U))).toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(Y, W) :=
    .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)
  have : IsScalarTower R R' Γ(Y, W) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq
  have : Algebra.IsPushout R Γ(X, U) R' Γ(Y, W) :=
    (Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hU).symm
  exact Algebra.IsPushout.equiv R Γ(X, U) R' Γ(Y, W)

/-- The affine base-change equivalence sends a simple tensor to the product of the
images of its factors. -/
@[simp]
theorem affineSectionsTensorEquiv_tmul {U : X.Opens}
    (hU : IsAffineOpen U) (a : Γ(X, U)) (b : R') :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U
    letI : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    affineSectionsTensorEquiv H hU (a ⊗ₜ[R] b) =
      g.app U a * (Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ U)) b := by
  rw [affineSectionsTensorEquiv, Algebra.IsPushout.equiv_tmul,
    Scheme.algebraMap_eq_baseRingToStructurePresheaf_app, RingHom.algebraMap_toAlgebra]

end

/-- In a cartesian square of schemes over `Spec R' ⟶ Spec R`, with `X` affine, the global functions
on the base change `Y` of `X` are spanned over `R'` by those coming from `X`. -/
theorem span_range_appTop_eq_top_of_isPullback {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] {X Y : Scheme.{u}} [IsAffine X] {g : Y ⟶ X} {p : Y ⟶ Spec (.of R')}
    {f : X ⟶ Spec (.of R)} (H : IsPullback g p f (Spec.algebraMap R R')) :
    letI : Y.Over (Spec (.of R')) := ⟨p⟩
    letI := Y.algebraOfOver R' ⊤
    Submodule.span R' (Set.range g.appTop) = (⊤ : Submodule R' Γ(Y, ⊤)) := by
  -- The local `Over` instances take `f` and `p` as the structure morphisms, so `H` is a cartesian
  -- square for them. As `g ⁻¹ᵁ ⊤ = ⊤` by definition, `g.app ⊤` is `g.appTop`.
  let : X.Over (Spec (.of R)) := ⟨f⟩
  let : Y.Over (Spec (.of R')) := ⟨p⟩
  let : Algebra R Γ(X, ⊤) := X.algebraOfOver R ⊤
  let : Algebra R' Γ(Y, ⊤) := Y.algebraOfOver R' ⊤
  let : Algebra Γ(X, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  let : Algebra R Γ(Y, ⊤) := (g.appTop.hom.comp (algebraMap R Γ(X, ⊤))).toAlgebra
  have : IsScalarTower R Γ(X, ⊤) Γ(Y, ⊤) := .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)
  have : IsScalarTower R R' Γ(Y, ⊤) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g ⊤ H.toCommSq
  have h : Algebra.IsPushout R R' Γ(X, ⊤) Γ(Y, ⊤) :=
    Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H (isAffineOpen_top X)
  -- The algebra map `Γ(X, ⊤) → Γ(Y, ⊤)` is `g.appTop`, by definition of the local instance.
  exact h.out.span_range_eq_top

/-- Let `Y` be an affine scheme over `R'` and `φ : A →ₐ[R] Γ(Y, ⊤)` a homomorphism of `R`-algebras
which exhibits the global functions on `Y` as the base change of `A` along `R → R'`. Then the
morphism `Y ⟶ Spec A` given by `φ` exhibits `Y` as the base change of `Spec A`. -/
theorem isPullback_isoSpec_hom_SpecMap_of_isBaseChange {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] {Y : Scheme.{u}} [IsAffine Y] (p : Y ⟶ Spec (.of R')) :
    letI : Y.Over (Spec (.of R')) := ⟨p⟩
    letI := Y.algebraOfOver R' ⊤
    letI := Algebra.compHom Γ(Y, ⊤) (algebraMap R R')
    ∀ {A : Type u} [CommRing A] [Algebra R A] (φ : A →ₐ[R] Γ(Y, ⊤)),
      haveI : IsScalarTower R R' Γ(Y, ⊤) := .of_algebraMap_eq' rfl
      IsBaseChange R' φ.toLinearMap →
      IsPullback (Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (φ : A →+* Γ(Y, ⊤)))) p
        (Spec.algebraMap R A) (Spec.algebraMap R R') := by
  let : Y.Over (Spec (.of R')) := ⟨p⟩
  let : Algebra R' Γ(Y, ⊤) := Y.algebraOfOver R' ⊤
  let : Algebra R Γ(Y, ⊤) := Algebra.compHom Γ(Y, ⊤) (algebraMap R R')
  -- The `R`-algebra structure is by definition the one restricted along `R → R'`.
  have : IsScalarTower R R' Γ(Y, ⊤) := .of_algebraMap_eq' rfl
  intro A _ _ φ hφ
  let : Algebra A Γ(Y, ⊤) := (φ : A →+* Γ(Y, ⊤)).toAlgebra
  have : IsScalarTower R A Γ(Y, ⊤) := .of_algebraMap_eq' φ.comp_algebraMap.symm
  -- The algebra map `A → Γ(Y, ⊤)` is `φ`, by definition of the local instance.
  have : Algebra.IsPushout R R' A Γ(Y, ⊤) := ⟨hφ⟩
  have := Algebra.IsPushout.symm this
  have hp : Y.isoSpec.hom ≫ Spec.algebraMap R' Γ(Y, ⊤) = p := by
    rw [Spec.algebraMap, Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
      Scheme.baseRingToStructurePresheaf_app_top]
    -- `Y.isoSpec.hom` is `Y.toSpecΓ`, and the local `Over` instance takes `p` as the structure
    -- morphism of `Y`.
    exact Y.toSpecΓ_SpecMap_baseRingToGlobalSections R'
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R A R' Γ(Y, ⊤))).of_iso Y.isoSpec.symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp [RingHom.algebraMap_toAlgebra])
    (by simp [← hp, Spec.algebraMap]) (by simp [Spec.algebraMap]) (by simp [Spec.algebraMap])

/-- After base change from `R` to a localization `R'`, multiplying a global section by a
denominator makes it the pullback of a global section of the original qcqs scheme. -/
theorem exists_appTop_eq_mul_of_isPullback {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {g : Y ⟶ X} {p : Y ⟶ Spec (.of R')} {f : X ⟶ Spec (.of R)}
    (H : IsPullback g p f (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (D : Submonoid R) [IsLocalization D R'] (b : Γ(Y, ⊤)) :
    ∃ (a : Γ(X, ⊤)) (d : D), g.appTop a =
      p.appTop ((Scheme.ΓSpecIso (.of R')).inv (algebraMap R R' d)) * b := by
  let _ : X.Over (Spec (.of R)) := ⟨f⟩
  let _ : Y.Over (Spec (.of R')) := ⟨p⟩
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : Algebra R' Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf R').app (op ⊤)).hom.toAlgebra
  let : Module R Γ(Y, ⊤) := Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' Γ(Y, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have := IsLocalization.flat R' D
  have H' : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := H
  have htop : (⊤ : Y.Opens) = g ⁻¹ᵁ (⊤ : X.Opens) := by simp
  have := (isLocalizedModule_iff_isBaseChange D R' _).2
    (isBaseChange_sectionsBaseChange H' isCompact_univ isQuasiSeparated_univ htop)
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalizedModule.surj D (sectionsBaseChange H'.toCommSq htop.le) b
  have happ : g.appLE ⊤ ⊤ htop.le = g.appTop := g.appLE_eq_app
  refine ⟨a, d, ?_⟩
  calc
    _ = (Y.baseRingToStructurePresheaf R').app (op ⊤) (algebraMap R R' d) * b := by
      rw [← happ, ← sectionsBaseChange_apply H'.toCommSq htop.le]
      -- The restricted scalar action of `d` is multiplication by its image on `Y`.
      exact hd.symm
    _ = _ := by
      -- The local `Over` instance takes `p` as the structure morphism of `Y`.
      have hbase : (Y ↘ Spec (.of R')).appLE ⊤ ⊤ le_top = p.appTop := p.appLE_eq_app
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply, hbase]

end TauCeti.AlgebraicGeometry
