/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Flat base change for sections of the structure sheaf

Let `X` be a scheme over a commutative ring `R`, let `R → R'` be a ring map, and let
`Y = X ×_R R'` be the base change, given as a pullback square `H` over `Spec R' ⟶ Spec R`, with
projection `g : Y ⟶ X`. The sections of the structure sheaf over opens are algebras over the base
ring through `Scheme.baseRingToStructurePresheaf`. This file records that pulling back sections
along `g` is compatible with these base-ring maps, and packages it as an `R`-linear map
`Γ(X, W) → Γ(Y, W')`, where `R` acts on `Γ(Y, W')` through `R → R'`.

When `R → R'` is flat and `W` is quasi-compact and quasi-separated, Mathlib's
`AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right` says that
`Γ(Y, g⁻¹ W) = R' ⊗_R Γ(X, W)`. This file restates it in terms of the base-ring maps, as a pushout
square of commutative rings and as `IsBaseChange` for the linear map above.

## Main definitions and results

* `TauCeti.AlgebraicGeometry.baseRingToStructurePresheaf_app_comp_appLE_of_isPullback`: pulling
  back sections along `g` commutes with the base-ring maps.
* `TauCeti.AlgebraicGeometry.appTop_baseRingToGlobalSections_of_isPullback`: the same on global
  sections, for the base-ring maps to global functions.
* `TauCeti.AlgebraicGeometry.isPushout_baseRingToStructurePresheaf_app_of_flat`: flat base change
  for sections of the structure sheaf, as a pushout square of commutative rings.
* `TauCeti.AlgebraicGeometry.sectionsBaseChange`: pulling back sections along `g`, as an `R`-linear
  map.
* `TauCeti.AlgebraicGeometry.isBaseChange_sectionsBaseChange`: flat base change for sections of
  the structure sheaf, as `IsBaseChange`.
* `TauCeti.AlgebraicGeometry.exists_appTop_eq_mul_of_isPullback`: denominator clearing for global
  sections after base change to a localization.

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
/-- Pulling back sections along the base change `g` is compatible with the base-ring maps on both
sides. -/
lemma baseRingToStructurePresheaf_app_comp_appLE_of_isPullback {W : X.Opens} {W' : Y.Opens}
    (hW : W' ≤ g ⁻¹ᵁ W) :
    (X.baseRingToStructurePresheaf R).app (op W) ≫ g.appLE W W' hW =
      CommRingCat.ofHom (algebraMap R R') ≫ (Y.baseRingToStructurePresheaf R').app (op W') := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE R X,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE R' Y, Category.assoc]
  -- The map `appLE` on sections depends only on the morphism, whatever the inclusion proofs.
  have hw : ∀ e₁ e₂, (g ≫ X ↘ Spec (.of R)).appLE ⊤ W' e₁ =
      (Y ↘ Spec (.of R') ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))).appLE ⊤ W' e₂ := by
    rw [H.w]
    exact fun _ _ ↦ rfl
  refine (congrArg _ ((Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans ((hw _
    (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)).trans
    (Scheme.Hom.comp_appLE _ _ _ _ (le_top.trans_eq (Scheme.Hom.preimage_top _).symm))))).trans ?_
  -- The open `Spec.map φ ⁻¹ᵁ ⊤` is `⊤` only up to definitional unfolding.
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R R'))).symm).trans
      (Category.assoc _ _ _))

include H in
/-- The base change `g` carries the action of the base ring `R` on global functions to the action
of `R'`, through `algebraMap R R'`. -/
lemma appTop_baseRingToGlobalSections_of_isPullback (r : R) :
    g.appTop (Scheme.Modules.baseRingToGlobalSections R X r) =
      Scheme.Modules.baseRingToGlobalSections R' Y (algebraMap R R' r) := by
  have h := congrArg (fun φ ↦ φ.hom r)
    (baseRingToStructurePresheaf_app_comp_appLE_of_isPullback H (W := ⊤) (W' := ⊤) le_top)
  simp only [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.comp_apply,
    CommRingCat.hom_ofHom] at h
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  exact h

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

/-- Pulling back sections of the structure sheaf along the base change `g`, as an `R`-linear map.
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
        congr($(baseRingToStructurePresheaf_app_comp_appLE_of_isPullback H hW) r) }

/-- `sectionsBaseChange` pulls back sections along `g`. -/
@[simp]
lemma sectionsBaseChange_apply {W : X.Opens} {W' : Y.Opens} (hW : W' ≤ g ⁻¹ᵁ W) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    letI : Algebra R' Γ(Y, W') := ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
    letI : Module R Γ(Y, W') := Module.compHom _ (algebraMap R R')
    ∀ s : Γ(X, W), sectionsBaseChange H hW s = g.appLE W W' hW s := by
  intro s
  rfl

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
    IsBaseChange R' (sectionsBaseChange H hW'eq.le) := by
  let : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : Algebra R' Γ(Y, W') := ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
  let : Algebra Γ(X, W) Γ(Y, W') := (g.appLE W W' hW'eq.le).hom.toAlgebra
  let : Algebra R Γ(Y, W') := ((algebraMap R' Γ(Y, W')).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' Γ(Y, W') := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R Γ(X, W) Γ(Y, W') := IsScalarTower.of_algebraMap_eq fun r ↦
    congr($(baseRingToStructurePresheaf_app_comp_appLE_of_isPullback H hW'eq.le) r).symm
  have := (CommRingCat.isPushout_iff_isPushout (R := R) (R' := Γ(X, W)) (S := R')
    (S' := Γ(Y, W'))).mp (isPushout_baseRingToStructurePresheaf_app_of_flat H hW hW' hW'eq)
  -- The `R`-module structure of the algebra `Γ(Y, W')` is the one restricted along `R → R'`.
  exact this.symm.out

include H in
/-- Over an affine open, flat base change of sections is given by a tensor product.
The algebra equivalence takes a simple tensor to the product of the two section images. -/
theorem exists_affineSectionsTensor [Module.Flat R R'] {U : X.Opens} (hU : IsAffineOpen U) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    ∃ e : Γ(X, U) ⊗[R] R' ≃ₐ[Γ(X, U)] Γ(Y, g ⁻¹ᵁ U),
      ∀ a b, e (a ⊗ₜ[R] b) =
        g.app U a * (Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ U)) b := by
  let W := g ⁻¹ᵁ U
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(Y, W) := (g.app U).hom.toAlgebra
  let : Algebra R' Γ(Y, W) := ((Y.baseRingToStructurePresheaf R').app (op W)).hom.toAlgebra
  let : Algebra R Γ(Y, W) := ((algebraMap R' Γ(Y, W)).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' Γ(Y, W) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R Γ(X, U) Γ(Y, W) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    have hcat := baseRingToStructurePresheaf_app_comp_appLE_of_isPullback H (W := U)
      (W' := W) le_rfl
    rw [g.appLE_eq_app] at hcat
    have eq := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcat) r
    exact eq.symm
  have hpush : IsPushout (CommRingCat.ofHom (algebraMap R Γ(X, U)))
      (CommRingCat.ofHom (algebraMap R R'))
      (CommRingCat.ofHom (algebraMap Γ(X, U) Γ(Y, W)))
      (CommRingCat.ofHom (algebraMap R' Γ(Y, W))) := by
    -- Recover the original section morphisms from the algebra structures on the three corners.
    change IsPushout (CommRingCat.ofHom ((X.baseRingToStructurePresheaf R).app (op U)).hom)
      (CommRingCat.ofHom (algebraMap R R')) (CommRingCat.ofHom (g.app U).hom)
      (CommRingCat.ofHom ((Y.baseRingToStructurePresheaf R').app (op W)).hom)
    simp only [CommRingCat.ofHom_hom]
    simpa only [← Scheme.Hom.app_eq_appLE] using
      isPushout_baseRingToStructurePresheaf_app_of_flat H hU.isCompact hU.isQuasiSeparated rfl
  have : Algebra.IsPushout R Γ(X, U) R' Γ(Y, W) := CommRingCat.isPushout_iff_isPushout.mp hpush
  exact ⟨Algebra.IsPushout.equiv R Γ(X, U) R' Γ(Y, W),
    fun a b ↦ Algebra.IsPushout.equiv_tmul R Γ(X, U) R' Γ(Y, W) a b⟩

end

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
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalizedModule.surj D (sectionsBaseChange H' htop.le) b
  have happ : g.appLE ⊤ ⊤ htop.le = g.appTop := g.appLE_eq_app
  refine ⟨a, d, ?_⟩
  calc
    _ = (Y.baseRingToStructurePresheaf R').app (op ⊤) (algebraMap R R' d) * b := by
      rw [← happ, ← sectionsBaseChange_apply H' htop.le]
      -- The restricted scalar action of `d` is multiplication by its image on `Y`.
      exact hd.symm
    _ = _ := by
      -- The local `Over` instance takes `p` as the structure morphism of `Y`.
      have hbase : (Y ↘ Spec (.of R')).appLE ⊤ ⊤ le_top = p.appTop := p.appLE_eq_app
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply, hbase]

section AffinePointSection

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {X : Scheme.{u}}

open Scheme.Hom (le_preimage_preimage_of_comp_eq_id)

local notation "Specₐ[" k "," B "]" => Spec.map (CommRingCat.ofHom (algebraMap k B))

private theorem specPoint_comp_structure (p : B →ₐ[k] k) :
    Spec.map (CommRingCat.ofHom p.toRingHom) ≫ Specₐ[k,B] = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
    p.comp_algebraMap, CommRingCat.ofHom_id, Spec.map_id]

/-- The section of the first projection of an affine base change at a rational point
of the affine parameter scheme. -/
def _root_.AlgebraicGeometry.Scheme.Hom.affinePointSection
    (f : X ⟶ Spec (.of k)) (p : B →ₐ[k] k) :
    X ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k B))) :=
  pullback.lift (𝟙 _) (f ≫ Spec.map (CommRingCat.ofHom p.toRingHom))
    (by rw [Category.id_comp, Category.assoc, specPoint_comp_structure, Category.comp_id])

/-- The affine point section splits the first projection. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Hom.affinePointSection_fst
    (f : X ⟶ Spec (.of k)) (p : B →ₐ[k] k) :
    f.affinePointSection p ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k B))) =
      𝟙 _ :=
  pullback.lift_fst _ _ _

/-- The second projection of the affine point section is the given rational point. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Hom.affinePointSection_snd
    (f : X ⟶ Spec (.of k)) (p : B →ₐ[k] k) :
    f.affinePointSection p ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k B))) =
      f ≫ Spec.map (CommRingCat.ofHom p.toRingHom) :=
  pullback.lift_snd _ _ _

/-- Pulling a base-ring section back along an affine point section evaluates it at that point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.affinePointSection_baseRing
    (f : X ⟶ Spec (.of k)) (p : B →ₐ[k] k)
    (U : X.Opens) (b : B) :
    let Y := Limits.pullback f Specₐ[k,B]
    let π := pullback.fst f Specₐ[k,B]
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    letI : Y.Over (Spec (.of B)) := ⟨pullback.snd f Specₐ[k,B]⟩
    (f.affinePointSection p).appLE _ U
        (le_preimage_preimage_of_comp_eq_id (f.affinePointSection_fst p) le_rfl)
        ((Y.baseRingToStructurePresheaf B).app (op (π ⁻¹ᵁ U)) b) =
      (X.baseRingToStructurePresheaf k).app (op U) (p b) := by
  dsimp only
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  simp only [CommRingCat.comp_apply]
  let π := pullback.fst f Specₐ[k,B]
  let q := pullback.snd f Specₐ[k,B]
  let s := f.affinePointSection p
  let a := (Scheme.ΓSpecIso (.of B)).inv b
  -- The structure morphism in the local Over instance is the second projection.
  change s.appLE (π ⁻¹ᵁ U) U _ (q.appLE ⊤ (π ⁻¹ᵁ U) (by simp) a) = _
  have hc := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE s q ⊤ (π ⁻¹ᵁ U) U (by simp)
      (le_preimage_preimage_of_comp_eq_id (f.affinePointSection_fst p) le_rfl)) a
  have heq := Scheme.Hom.congr_appLE _ (f.affinePointSection_snd p) ⊤ U
    (by simp only [Scheme.Hom.preimage_top, le_top])
    (by simp only [Scheme.Hom.preimage_top, le_top])
  refine (hc.trans (ConcreteCategory.congr_hom heq a)).trans ?_
  have hd := ConcreteCategory.congr_hom
    (Scheme.Hom.comp_appLE f (Spec.map (CommRingCat.ofHom p.toRingHom)) ⊤ U (by simp)) a
  refine hd.trans ?_
  have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom p.toRingHom))) b
  -- The inverse image of the top open under the parameter point is the top open.
  change f.appLE ⊤ U (by simp) ((Spec.map (CommRingCat.ofHom p.toRingHom)).appTop a) =
    f.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of k)).inv (p b))
  exact congrArg (f.appLE ⊤ U (by simp)) h.symm

/-- A map of affine parameter rings induces a map in the opposite direction on base changes. -/
def _root_.AlgebraicGeometry.Scheme.Hom.mapAffineParameter (f : X ⟶ Spec (.of k))
    {A : Type u} [CommRing A] [Algebra k A] (φ : A →ₐ[k] B) :
    Limits.pullback f Specₐ[k,B] ⟶ Limits.pullback f Specₐ[k,A] :=
  pullback.map f Specₐ[k,B] f Specₐ[k,A]
    (𝟙 X) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _)
    (by simp) (by
      rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
        φ.comp_algebraMap])

/-- The parameter map preserves the projection to the base scheme. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Hom.mapAffineParameter_fst
    (f : X ⟶ Spec (.of k)) {A : Type u} [CommRing A] [Algebra k A] (φ : A →ₐ[k] B) :
    f.mapAffineParameter φ ≫ pullback.fst f Specₐ[k,A] = pullback.fst f Specₐ[k,B] := by
  simp [Scheme.Hom.mapAffineParameter]

/-- The parameter projection of the induced base-change map is given by `Spec.map`. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Hom.mapAffineParameter_snd
    (f : X ⟶ Spec (.of k)) {A : Type u} [CommRing A] [Algebra k A] (φ : A →ₐ[k] B) :
    f.mapAffineParameter φ ≫ pullback.snd f Specₐ[k,A] =
      pullback.snd f Specₐ[k,B] ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  simp [Scheme.Hom.mapAffineParameter, pullback.map]

/-- Composing an affine point section with a parameter map evaluates the composite ring map. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.affinePointSection_comp_mapAffineParameter
    (f : X ⟶ Spec (.of k)) {A : Type u} [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] B) (p : B →ₐ[k] k) :
    f.affinePointSection p ≫ f.mapAffineParameter φ = f.affinePointSection (p.comp φ) := by
  apply pullback.hom_ext
  · simp
  · rw [Category.assoc, Scheme.Hom.mapAffineParameter_snd, ← Category.assoc,
      Scheme.Hom.affinePointSection_snd, Scheme.Hom.affinePointSection_snd,
      Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]

end AffinePointSection

end TauCeti.AlgebraicGeometry
