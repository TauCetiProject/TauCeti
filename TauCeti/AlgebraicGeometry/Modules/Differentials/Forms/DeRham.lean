/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.RingTheory.DeRham.Pullback
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The algebraic de Rham complex of a scheme

For a scheme `X` over a commutative ring `R`, the sections of the sheaf `Ωᵖ_{X/R}` of relative
differential `p`-forms over any affine open `U` are identified with the module of algebraic
differential `p`-forms `TauCeti.DeRham.Forms R Γ(X, U) p` (`differentialFormsSectionsEquiv`),
compatibly with restriction between affine opens (`map_differentialFormsSectionsEquiv`).

Because the affine de Rham differential `TauCeti.DeRham.d` commutes with pullback along every
algebra homomorphism, the local differentials on affine opens glue uniquely to a morphism of
presheaves of `R`-modules `differentialFormsD R X p : Ωᵖ_{X/R} ⟶ Ωᵖ⁺¹_{X/R}` satisfying `d ∘ d = 0`
(`differentialFormsD_comp_differentialFormsD`). These assemble into the algebraic de Rham complex
`deRhamComplex R X` of `X` over `R` as a cochain complex of presheaves of `R`-modules.

For any open immersion `j : U ⟶ X` over `Spec R`, the restriction isomorphism
`differentialFormsRestrictIso` induces the restriction map
`differentialFormsToPushforward : Ωᵖ_{X/R} ⟶ j_* Ωᵖ_{U/R}`, which matches algebraic pullback on
affine charts (`differentialFormsToPushforward_app_sectionsEquiv`) and commutes with the de Rham
differential (`differentialFormsDApp_toPushforward`).

## References

* The Stacks Project, Section 10.132 (Tag 0FKF), the algebraic de Rham complex.
* R. Hartshorne, *Algebraic Geometry*, Section II.8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]

/-- The restriction map `Γ(X, U) → Γ(X, V)` for `V ≤ U` as an `R`-algebra homomorphism. -/
def sectionResAlgHom (X : Scheme.{u}) [X.Over (Spec (.of R))] {V U : X.Opens} (hVU : V ≤ U) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  letI : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  { toRingHom := (X.presheaf.map (homOfLE hVU).op).hom
    commutes' r := by
      have h := congrArg (fun f ↦ f.hom r)
        ((X.baseRingToStructurePresheaf R).naturality (homOfLE hVU).op)
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
        CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h.symm }

/-- `sectionResAlgHom` acts as presheaf restriction on sections. -/
@[simp]
lemma sectionResAlgHom_apply (X : Scheme.{u}) [X.Over (Spec (.of R))] {V U : X.Opens}
    (hVU : V ≤ U) (f : Γ(X, U)) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    sectionResAlgHom R X hVU f = X.presheaf.map (homOfLE hVU).op f := by
  unfold sectionResAlgHom; rfl

/-- The pullback map `j.appLE W V hVW : Γ(X, W) → Γ(U, V)` along a morphism `j : U ⟶ X` over
`Spec R` as an `R`-algebra homomorphism. -/
def homAppLEAlgHom {U X : Scheme.{u}} [X.Over (Spec (.of R))] [U.Over (Spec (.of R))]
    (j : U ⟶ X) [j.IsOver (Spec (.of R))] {W : X.Opens} {V : U.Opens} (hVW : V ≤ j ⁻¹ᵁ W) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    letI : Algebra R Γ(U, V) := ((U.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    Γ(X, W) →ₐ[R] Γ(U, V) :=
  letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  letI : Algebra R Γ(U, V) := ((U.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  { toRingHom := (j.appLE W V hVW).hom
    commutes' r := by
      simp only [RingHom.algebraMap_toAlgebra]
      have h := Scheme.Modules.app_baseRingToStructurePresheaf (R := R) j W r
      have hn := congrArg (fun f ↦ f.hom r)
        ((U.baseRingToStructurePresheaf R).naturality (homOfLE hVW).op)
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
        CommRingCat.hom_comp, RingHom.comp_apply] at hn
      exact (congrArg (U.presheaf.map (homOfLE hVW).op) h).trans hn.symm }

/-- `homAppLEAlgHom` acts as `j.appLE` on sections. -/
@[simp]
lemma homAppLEAlgHom_apply {U X : Scheme.{u}} [X.Over (Spec (.of R))] [U.Over (Spec (.of R))]
    (j : U ⟶ X) [j.IsOver (Spec (.of R))] {W : X.Opens} {V : U.Opens} (hVW : V ≤ j ⁻¹ᵁ W)
    (f : Γ(X, W)) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    letI : Algebra R Γ(U, V) := ((U.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    homAppLEAlgHom R j hVW f = j.appLE W V hVW f := by
  unfold homAppLEAlgHom; rfl

private abbrev extPowDiff (X : Scheme.{u}) [X.Over (Spec (.of R))] (p : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R)

/-- The canonical identification `Γ(⋀ᵖ Ω_{X/R}, U) ≃ₗ[Γ(X, U)] Γ(Ωᵖ_{X/R}, U)`. -/
private def extPowEquivDiffForms (X : Scheme.{u}) [X.Over (Spec (.of R))] (U : X.Opens) (p : ℕ) :
    Γ(extPowDiff R X p, U) ≃ₗ[Γ(X, U)] Γ(differentialForms R (X ↘ Spec (.of R)) p, U) :=
  let e : extPowDiff R X p ≅ differentialForms R (X ↘ Spec (.of R)) p :=
    eqToIso (differentialForms_def R X p).symm
  { toFun := e.hom.app U
    invFun := e.inv.app U
    left_inv := e.modules_hom_inv_id_app_apply U
    right_inv := e.modules_inv_hom_id_app_apply U
    map_add' := map_add _
    map_smul' := e.hom.app_smul }

private lemma extPowEquivDiffForms_naturality (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {V U : X.Opens} (hVU : V ≤ U) (p : ℕ) (s : Γ(extPowDiff R X p, U)) :
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hVU).op
        (extPowEquivDiffForms R X U p s) =
      extPowEquivDiffForms R X V p ((extPowDiff R X p).presheaf.map (homOfLE hVU).op s) :=
  ((eqToHom (differentialForms_def R X p).symm).mapPresheaf.naturality_apply
    (homOfLE hVU).op s).symm

/-- On an affine open `U` of a scheme `X` over `Spec R`, the sections of `Ωᵖ_{X/R}` are identified
with the algebraic differential `p`-forms `TauCeti.DeRham.Forms R Γ(X, U) p`. -/
def differentialFormsSectionsEquiv (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.affineOpens) (p : ℕ) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    TauCeti.DeRham.Forms R Γ(X, U) p ≃ₗ[Γ(X, U)]
      Γ(differentialForms R (X ↘ Spec (.of R)) p, U.val) :=
  letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  ((relativeDifferentialsSectionsEquiv R X U).exteriorPower p).trans
    (((X.relativeDifferentials R).exteriorPowerSectionsEquiv U.property p).trans
      (extPowEquivDiffForms R X U.val p))

/-- `differentialFormsSectionsEquiv` sends a wedge of Kähler differentials to the corresponding
sheaf wedge of sections of `Ω_{X/R}`. -/
lemma differentialFormsSectionsEquiv_ιMulti (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.affineOpens) (p : ℕ)
    (ω : Fin p → letI : Algebra R Γ(X, U) :=
        ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
      KaehlerDifferential R Γ(X, U)) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    differentialFormsSectionsEquiv R X U p (exteriorPower.ιMulti Γ(X, U) p ω) =
      (eqToHom (differentialForms_def R X p).symm).app U.val
        ((X.relativeDifferentials R).exteriorPowerSections U.val p
          (ModuleCat.exteriorPower.mk (fun k ↦ relativeDifferentialsSectionsEquiv R X U (ω k)))) := by
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  unfold differentialFormsSectionsEquiv
  exact (LinearEquiv.trans_apply _).trans <|
    (congrArg (((X.relativeDifferentials R).exteriorPowerSectionsEquiv U.property p).trans
        (extPowEquivDiffForms R X U.val p))
      (LinearEquiv.exteriorPower_apply_ιMulti _ p ω)).trans <|
    (LinearEquiv.trans_apply _).trans <|
    congrArg (extPowEquivDiffForms R X U.val p)
      (Scheme.Modules.exteriorPowerSectionsEquiv_apply _ U.property p _)

/-- `differentialFormsSectionsEquiv` sends an elementary form `c • dv₀ ∧ ⋯ ∧ dv_{p-1}` to the
corresponding wedge of universal differentials over `U`. -/
theorem differentialFormsSectionsEquiv_elementary (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.affineOpens) {p : ℕ} (c : Γ(X, U)) (v : Fin p → Γ(X, U)) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    differentialFormsSectionsEquiv R X U p (TauCeti.DeRham.elementary R c v) =
      c • (eqToHom (differentialForms_def R X p).symm).app U.val
        ((X.relativeDifferentials R).exteriorPowerSections U.val p
          (ModuleCat.exteriorPower.mk (fun k ↦ (X.universalDerivation R).d (X := op U.val) (v k)))) := by
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  rw [TauCeti.DeRham.elementary_def, map_smul, differentialFormsSectionsEquiv_ιMulti]
  simp only [relativeDifferentialsSectionsEquiv_D]

/-- `differentialFormsSectionsEquiv` is `R`-linear with respect to `sectionsBaseModule`. -/
lemma differentialFormsSectionsEquiv_smul_base (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.affineOpens) (p : ℕ) (r : R)
    (ω : letI : Algebra R Γ(X, U) :=
        ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
      TauCeti.DeRham.Forms R Γ(X, U) p) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    letI := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) p) U.val
    differentialFormsSectionsEquiv R X U p (r • ω) =
      r • differentialFormsSectionsEquiv R X U p ω := by
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  rw [← algebraMap_smul Γ(X, U) r ω, map_smul]
  rfl

/-- Restriction of differential forms between affine opens `V ≤ U` corresponds under
`differentialFormsSectionsEquiv` to algebraic pullback along the restriction of functions. -/
theorem map_differentialFormsSectionsEquiv (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {V U : X.affineOpens} (hVU : V.val ≤ U.val) (p : ℕ)
    (ω : letI : Algebra R Γ(X, U) :=
        ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
      TauCeti.DeRham.Forms R Γ(X, U) p) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    letI : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hVU).op
        (differentialFormsSectionsEquiv R X U p ω) =
      differentialFormsSectionsEquiv R X V p
        (TauCeti.DeRham.pullback (sectionResAlgHom R X (U := U.val) (V := V.val) hVU) p ω) := by
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  induction ω using TauCeti.DeRham.induction_elementary with
  | zero => simp only [map_zero]
  | add ω₁ ω₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | elem c v =>
    rw [TauCeti.DeRham.pullback_elementary, differentialFormsSectionsEquiv_elementary,
      differentialFormsSectionsEquiv_elementary, Scheme.Modules.map_smul]
    congr 1
    -- The sheaf exterior-power restriction formula applies directly to the wedge after
    -- transporting along `differentialForms_def`.
    refine (extPowEquivDiffForms_naturality R X hVU p _).trans ?_
    refine congrArg (extPowEquivDiffForms R X V.val p)
      (((X.relativeDifferentials R).exteriorPowerSections_restrict_mk (homOfLE hVU) p _).trans ?_)
    congr 1; congr 1; funext k
    exact ((X.universalDerivation R).d_map (homOfLE hVU).op (v k)).symm

section GluedDifferential

variable (X : Scheme.{u}) [X.Over (Spec (.of R))]

private def localD (p : ℕ) (W : X.Opens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W))
    (U : {U : X.affineOpens // U.val ≤ W}) :
    Γ(differentialForms R (X ↘ Spec (.of R)) (p + 1), U.val.val) :=
  letI : Algebra R Γ(X, U.val) :=
    ((X.baseRingToStructurePresheaf R).app (op U.val.val)).hom.toAlgebra
  differentialFormsSectionsEquiv R X U.val (p + 1)
    (TauCeti.DeRham.d R Γ(X, U.val) p
      ((differentialFormsSectionsEquiv R X U.val p).symm
        ((differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE U.property).op ω)))

private lemma map_localD {p : ℕ} {W : X.Opens}
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W))
    (U : {U : X.affineOpens // U.val ≤ W}) (V : X.affineOpens) (hVU : V.val ≤ U.val.val) :
    (differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE hVU).op
        (localD R X p W ω U) =
      localD R X p W ω ⟨V, hVU.trans U.property⟩ := by
  let : Algebra R Γ(X, U.val) :=
    ((X.baseRingToStructurePresheaf R).app (op U.val.val)).hom.toAlgebra
  let : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  unfold localD
  rw [map_differentialFormsSectionsEquiv R X hVU (p + 1), TauCeti.DeRham.pullback_d]
  congr 2
  apply (differentialFormsSectionsEquiv R X V p).injective
  rw [LinearEquiv.apply_symm_apply, ← map_differentialFormsSectionsEquiv R X hVU p,
    LinearEquiv.apply_symm_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma localD_existsUnique (p : ℕ) (W : X.Opens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    ∃! s : Γ(differentialForms R (X ↘ Spec (.of R)) (p + 1), W),
      ∀ U : {U : X.affineOpens // U.val ≤ W},
        (differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE U.property).op s =
          localD R X p W ω U := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X :=
    ⟨(differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf,
      (differentialForms R (X ↘ Spec (.of R)) (p + 1)).isSheaf⟩
  refine F.existsUnique_gluing' (fun U : {U : X.affineOpens // U.val ≤ W} ↦ U.val.val) W
    (fun U ↦ homOfLE U.property) (fun x hx ↦ ?_) (localD R X p W ω) fun U₁ U₂ ↦ ?_
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUW⟩, hxU⟩
  · refine Scheme.Modules.sections_ext_of_isAffineOpen fun V hV hVle ↦ ?_
    let V' : X.affineOpens := ⟨V, hV⟩
    have h₁ : V ≤ U₁.val.val := hVle.trans inf_le_left
    have h₂ : V ≤ U₂.val.val := hVle.trans inf_le_right
    have step (U : {U : X.affineOpens // U.val ≤ W}) (hVU : V ≤ U.val.val)
        (hle : U₁.val.val ⊓ U₂.val.val ≤ U.val.val) :
        (differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE hVle).op
            ((differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE hle).op
              (localD R X p W ω U)) =
          localD R X p W ω ⟨V', hVU.trans U.property⟩ := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact map_localD R X ω U V' hVU
    exact (step U₁ h₁ inf_le_left).trans (step U₂ h₂ inf_le_right).symm

private def differentialFormsDFun (p : ℕ) (W : X.Opens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    Γ(differentialForms R (X ↘ Spec (.of R)) (p + 1), W) :=
  (localD_existsUnique R X p W ω).choose

private lemma map_differentialFormsDFun {p : ℕ} {W : X.Opens}
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W))
    (U : X.affineOpens) (hUW : U.val ≤ W) :
    (differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE hUW).op
        (differentialFormsDFun R X p W ω) =
      localD R X p W ω ⟨U, hUW⟩ :=
  (localD_existsUnique R X p W ω).choose_spec.1 ⟨U, hUW⟩

private lemma differentialFormsDFun_smul (p : ℕ) (W : X.Opens) (r : R)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    letI := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) p) W
    letI := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) (p + 1)) W
    differentialFormsDFun R X p W (r • ω) = r • differentialFormsDFun R X p W ω := by
  let := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) p) W
  let := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) (p + 1)) W
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUW ↦ ?_
  let U' : X.affineOpens := ⟨U, hU⟩
  let : Algebra R Γ(X, U') := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  rw [map_differentialFormsDFun R X _ U' hUW]
  -- Expose `sectionsBaseModule`'s scalar multiplication via `baseRingToStructurePresheaf`.
  change localD R X p W ((X.baseRingToStructurePresheaf R).app (op W) r • ω) ⟨U', hUW⟩ =
    (differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE hUW).op
      ((X.baseRingToStructurePresheaf R).app (op W) r • differentialFormsDFun R X p W ω)
  rw [Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul,
    map_differentialFormsDFun R X _ U' hUW]
  simp only [localD, Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul]
  have hsymm : (differentialFormsSectionsEquiv R X U' p).symm
      ((X.baseRingToStructurePresheaf R).app (op U) r •
        (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hUW).op ω) =
      r • (differentialFormsSectionsEquiv R X U' p).symm
        ((differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hUW).op ω) := by
    apply (differentialFormsSectionsEquiv R X U' p).injective
    rw [LinearEquiv.apply_symm_apply, differentialFormsSectionsEquiv_smul_base,
      LinearEquiv.apply_symm_apply]
    rfl
  rw [hsymm, map_smul, differentialFormsSectionsEquiv_smul_base]
  rfl

private lemma differentialFormsDFun_add (p : ℕ) (W : X.Opens)
    (ω η : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    differentialFormsDFun R X p W (ω + η) =
      differentialFormsDFun R X p W ω + differentialFormsDFun R X p W η :=
  Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUW ↦ by
    let U' : X.affineOpens := ⟨U, hU⟩
    let : Algebra R Γ(X, U') := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    rw [map_add, map_differentialFormsDFun R X _ U' hUW,
      map_differentialFormsDFun R X _ U' hUW, map_differentialFormsDFun R X _ U' hUW]
    simp only [localD, map_add]

private lemma differentialFormsDFun_naturality (p : ℕ) {W V : X.Opensᵒᵖ} (i : W ⟶ V)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W.unop)) :
    differentialFormsDFun R X p V.unop
        ((differentialForms R (X ↘ Spec (.of R)) p).presheaf.map i ω) =
      (differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map i
        (differentialFormsDFun R X p W.unop ω) :=
  Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUV ↦ by
    let U' : X.affineOpens := ⟨U, hU⟩
    have hUW : U ≤ W.unop := hUV.trans (leOfHom i.unop)
    have hcomp : i ≫ (homOfLE hUV).op = (homOfLE hUW).op := Subsingleton.elim _ _
    rw [map_differentialFormsDFun R X _ U' hUV, ← ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp, hcomp, map_differentialFormsDFun R X _ U' hUW]
    simp only [localD, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, hcomp]

/-- The **algebraic de Rham differential** `d : Ωᵖ_{X/R} ⟶ Ωᵖ⁺¹_{X/R}` as a morphism of
presheaves of `R`-modules on a scheme `X` over `Spec R`. -/
def differentialFormsD (p : ℕ) :
    (Scheme.Modules.sectionsBasePresheafFunctor R).obj
      (differentialForms R (X ↘ Spec (.of R)) p) ⟶
    (Scheme.Modules.sectionsBasePresheafFunctor R).obj
      (differentialForms R (X ↘ Spec (.of R)) (p + 1)) where
  app W :=
    letI := Scheme.Modules.sectionsBaseModule R
      (differentialForms R (X ↘ Spec (.of R)) p) W.unop
    letI := Scheme.Modules.sectionsBaseModule R
      (differentialForms R (X ↘ Spec (.of R)) (p + 1)) W.unop
    ModuleCat.ofHom
      { toFun := differentialFormsDFun R X p W.unop
        map_add' := differentialFormsDFun_add R X p W.unop
        map_smul' := differentialFormsDFun_smul R X p W.unop }
  naturality _ _ i := by
    ext ω
    exact differentialFormsDFun_naturality R X p i ω

/-- Componentwise action of `differentialFormsD` on sections over an open `W`. -/
def differentialFormsDApp (p : ℕ) (W : X.Opens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    Γ(differentialForms R (X ↘ Spec (.of R)) (p + 1), W) :=
  ((differentialFormsD R X p).app (op W)).hom ω

/-- `differentialFormsDApp` preserves addition. -/
@[simp]
lemma differentialFormsDApp_add (p : ℕ) (W : X.Opens)
    (ω η : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    differentialFormsDApp R X p W (ω + η) =
      differentialFormsDApp R X p W ω + differentialFormsDApp R X p W η :=
  map_add ((differentialFormsD R X p).app (op W)).hom ω η

/-- `differentialFormsDApp` preserves zero. -/
@[simp]
lemma differentialFormsDApp_zero (p : ℕ) (W : X.Opens) :
    differentialFormsDApp R X p W 0 = 0 :=
  map_zero ((differentialFormsD R X p).app (op W)).hom

/-- `differentialFormsDApp` is `R`-linear. -/
lemma differentialFormsDApp_smul_base (p : ℕ) (W : X.Opens) (r : R)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    letI := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) p) W
    letI := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) (p + 1)) W
    differentialFormsDApp R X p W (r • ω) = r • differentialFormsDApp R X p W ω :=
  ((differentialFormsD R X p).app (op W)).hom.map_smul r ω

/-- `differentialFormsDApp` commutes with restriction to smaller opens. -/
lemma map_differentialFormsDApp (p : ℕ) {V W : X.Opens} (hVW : V ≤ W)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    (differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE hVW).op
        (differentialFormsDApp R X p W ω) =
      differentialFormsDApp R X p V
        ((differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hVW).op ω) :=
  (congrArg (fun f ↦ f.hom ω) ((differentialFormsD R X p).naturality (homOfLE hVW).op)).symm

/-- On an affine open `U`, `differentialFormsDApp` agrees with `TauCeti.DeRham.d` under
`differentialFormsSectionsEquiv`. -/
@[simp]
theorem differentialFormsDApp_sectionsEquiv (U : X.affineOpens) (p : ℕ)
    (ω : letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
      TauCeti.DeRham.Forms R Γ(X, U) p) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    differentialFormsDApp R X p U.val (differentialFormsSectionsEquiv R X U p ω) =
      differentialFormsSectionsEquiv R X U (p + 1) (TauCeti.DeRham.d R Γ(X, U) p ω) := by
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  have h := map_differentialFormsDFun R X (differentialFormsSectionsEquiv R X U p ω) U le_rfl
  have hid : (homOfLE (le_rfl : U.val ≤ U.val)).op = 𝟙 (op U.val) := rfl
  have hid_app (q : ℕ) (η : Γ(differentialForms R (X ↘ Spec (.of R)) q, U.val)) :
      (differentialForms R (X ↘ Spec (.of R)) q).presheaf.map (homOfLE (le_rfl : U.val ≤ U.val)).op
        η = η := by
    rw [hid, (differentialForms R (X ↘ Spec (.of R)) q).presheaf.map_id]; rfl
  rw [hid_app] at h
  -- Unfold `differentialFormsDApp` on the left to match `differentialFormsDFun`.
  exact (show differentialFormsDApp R X p U.val (differentialFormsSectionsEquiv R X U p ω) =
    differentialFormsDFun R X p U.val (differentialFormsSectionsEquiv R X U p ω) from rfl).trans
    (h.trans (by simp only [localD, hid_app, LinearEquiv.symm_apply_apply]))

/-- The algebraic de Rham differential squares to zero on sections over every open. -/
@[simp]
theorem differentialFormsDApp_comp (p : ℕ) (W : X.Opens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    differentialFormsDApp R X (p + 1) W (differentialFormsDApp R X p W ω) = 0 := by
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUW ↦ ?_
  let U' : X.affineOpens := ⟨U, hU⟩
  let : Algebra R Γ(X, U') := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  rw [map_differentialFormsDApp R X (p + 1) hUW, map_differentialFormsDApp R X p hUW, map_zero]
  let α := (differentialFormsSectionsEquiv R X U' p).symm
    ((differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hUW).op ω)
  have hα : (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hUW).op ω =
      differentialFormsSectionsEquiv R X U' p α :=
    ((differentialFormsSectionsEquiv R X U' p).apply_symm_apply _).symm
  rw [hα]
  exact (congrArg (differentialFormsDApp R X (p + 1) U)
      (differentialFormsDApp_sectionsEquiv R X U' p α)).trans
    ((differentialFormsDApp_sectionsEquiv R X U' (p + 1) _).trans
      (by rw [TauCeti.DeRham.d_d, map_zero]))

/-- The algebraic de Rham differential squares to zero as a morphism of presheaves. -/
@[simp]
theorem differentialFormsD_comp_differentialFormsD (p : ℕ) :
    differentialFormsD R X p ≫ differentialFormsD R X (p + 1) = 0 := by
  ext W ω
  exact differentialFormsDApp_comp R X p W.unop ω

/-- **The algebraic de Rham complex** of a scheme `X` over `Spec R`, as a cochain complex of
presheaves of `R`-modules. -/
@[expose]
def deRhamComplex : CochainComplex (X.Opensᵒᵖ ⥤ ModuleCat.{u} R) ℕ :=
  CochainComplex.of
    (fun p ↦ (Scheme.Modules.sectionsBasePresheafFunctor R).obj
      (differentialForms R (X ↘ Spec (.of R)) p))
    (fun p ↦ differentialFormsD R X p)
    (fun p ↦ differentialFormsD_comp_differentialFormsD R X p)

/-- The degree-`p` term of `deRhamComplex R X` is `Ωᵖ_{X/R}` as a presheaf of `R`-modules. -/
@[simp]
theorem deRhamComplex_X (p : ℕ) :
    (deRhamComplex R X).X p =
      (Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (differentialForms R (X ↘ Spec (.of R)) p) := by
  simp only [deRhamComplex, CochainComplex.of_X]

/-- The differential of `deRhamComplex R X` in degree `p` is `differentialFormsD R X p`. -/
@[simp]
theorem deRhamComplex_d (p : ℕ) :
    (deRhamComplex R X).d p (p + 1) = differentialFormsD R X p := by
  simp only [deRhamComplex, CochainComplex.of_d]

end GluedDifferential

section OpenImmersion

variable {U X : Scheme.{u}} [X.Over (Spec (.of R))] [U.Over (Spec (.of R))]
  (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of R))]

/-- Relative differential `p`-forms commute with restriction along an open immersion over
`Spec R`. -/
def differentialFormsRestrictIso (p : ℕ) :
    (differentialForms R (X ↘ Spec (.of R)) p).restrict j ≅
      differentialForms R (U ↘ Spec (.of R)) p :=
  (Scheme.Modules.restrictFunctor j).mapIso (eqToIso (differentialForms_def R X p)) ≪≫
    (restrictExteriorPowerIso j p).symm.app (X.relativeDifferentials R) ≪≫
    (SheafOfModules.exteriorPower U.sheaf p).mapIso (relativeDifferentialsRestrictIso R j) ≪≫
    eqToIso (differentialForms_def R U p).symm

/-- The canonical restriction morphism `Ωᵖ_{X/R} ⟶ j_* Ωᵖ_{U/R}` along an open immersion
`j : U ⟶ X` over `Spec R`. -/
def differentialFormsToPushforward (p : ℕ) :
    differentialForms R (X ↘ Spec (.of R)) p ⟶
      (Scheme.Modules.pushforward j).obj (differentialForms R (U ↘ Spec (.of R)) p) :=
  (Scheme.Modules.restrictAdjunction j).unit.app _ ≫
    (Scheme.Modules.pushforward j).map (differentialFormsRestrictIso R j p).hom

private lemma eqToHom_unit_comp {M N : X.Modules} (heq : M = N) :
    eqToHom heq.symm ≫ (Scheme.Modules.restrictAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map ((Scheme.Modules.restrictFunctor j).map (eqToHom heq)) =
    (Scheme.Modules.restrictAdjunction j).unit.app N := by
  subst heq
  simp

private lemma differentialFormsToPushforward_comp (p : ℕ) :
    eqToHom (differentialForms_def R X p).symm ≫ differentialFormsToPushforward R j p =
      (SheafOfModules.exteriorPower X.sheaf p).map
        ((Scheme.Modules.restrictAdjunction j).unit.app (X.relativeDifferentials R)) ≫
      (SheafOfModules.pushforwardExteriorPowerComparison j.toRingCatSheafHom p).app
        ((X.relativeDifferentials R).restrict j) ≫
      (Scheme.Modules.pushforward j).map
        ((SheafOfModules.exteriorPower U.sheaf p).map (relativeDifferentialsRestrictIso R j).hom) ≫
      (Scheme.Modules.pushforward j).map (eqToHom (differentialForms_def R U p).symm) := by
  have h := restrictAdjunction_unit_app_exteriorPower j p (X.relativeDifferentials R)
  have hmid := eqToHom_unit_comp j (differentialForms_def R X p)
  unfold differentialFormsToPushforward differentialFormsRestrictIso
  simp only [Iso.trans_hom, Functor.map_comp]
  have hstep : ((Scheme.Modules.restrictAdjunction j).unit.app _ ≫
      (Scheme.Modules.pushforward j).map
        ((Scheme.Modules.restrictFunctor j).mapIso (eqToIso (differentialForms_def R X p))).hom) =
      (Scheme.Modules.restrictAdjunction j).unit.app _ ≫
      (Scheme.Modules.pushforward j).map
        ((Scheme.Modules.restrictFunctor j).map (eqToHom (differentialForms_def R X p))) := rfl
  refine (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  rw [hstep]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hmid).trans ?_
  rw [h]
  let f₁ : (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R) ⟶ _ :=
    (SheafOfModules.exteriorPower X.sheaf p).map
      ((Scheme.Modules.restrictAdjunction j).unit.app (X.relativeDifferentials R))
  let f₂ := (SheafOfModules.pushforwardExteriorPowerComparison j.toRingCatSheafHom p).app
    ((X.relativeDifferentials R).restrict j)
  let f₃ := (Scheme.Modules.pushforward j).map
    ((restrictExteriorPowerIso j p).hom.app (X.relativeDifferentials R))
  let g₁ := (Scheme.Modules.pushforward j).map
    ((restrictExteriorPowerIso j p).symm.app (X.relativeDifferentials R)).hom
  let g₂ := (Scheme.Modules.pushforward j).map
    ((SheafOfModules.exteriorPower U.sheaf p).map (relativeDifferentialsRestrictIso R j).hom)
  let g₃ := (Scheme.Modules.pushforward j).map (eqToHom (differentialForms_def R U p).symm)
  have hcancel : f₃ ≫ g₁ = 𝟙 _ :=
    ((Scheme.Modules.pushforward j).map_comp _ _).symm.trans <|
      (congrArg (Scheme.Modules.pushforward j).map
        (Iso.hom_inv_id_app (restrictExteriorPowerIso j p) (X.relativeDifferentials R))).trans
      ((Scheme.Modules.pushforward j).map_id _)
  -- Reassociate `(f₁ ≫ f₂ ≫ f₃) ≫ (g₁ ≫ g₂ ≫ g₃)` to cancel `f₃ ≫ g₁`.
  calc (f₁ ≫ f₂ ≫ f₃) ≫ (g₁ ≫ g₂ ≫ g₃)
      = f₁ ≫ (f₂ ≫ f₃) ≫ (g₁ ≫ g₂ ≫ g₃) := Category.assoc f₁ (f₂ ≫ f₃) _
    _ = f₁ ≫ f₂ ≫ f₃ ≫ (g₁ ≫ g₂ ≫ g₃) := congrArg (f₁ ≫ ·) (Category.assoc f₂ f₃ _)
    _ = f₁ ≫ f₂ ≫ (f₃ ≫ g₁) ≫ (g₂ ≫ g₃) :=
        congrArg (fun φ ↦ f₁ ≫ f₂ ≫ φ) (Category.assoc f₃ g₁ (g₂ ≫ g₃)).symm
    _ = f₁ ≫ f₂ ≫ g₂ ≫ g₃ :=
        congrArg (fun φ ↦ f₁ ≫ f₂ ≫ φ)
          ((congrArg (· ≫ (g₂ ≫ g₃)) hcancel).trans (Category.id_comp _))

private lemma differentialFormsToPushforward_app_d (W : X.Opens) (f : Γ(X, W)) :
    (relativeDifferentialsRestrictIso R j).hom.app (j ⁻¹ᵁ W)
        (((Scheme.Modules.restrictAdjunction j).unit.app (X.relativeDifferentials R)).app W
          ((X.universalDerivation R).d (X := op W) f)) =
      (U.universalDerivation R).d (X := op (j ⁻¹ᵁ W)) (j.app W f) := by
  have hη :
      ((Scheme.Modules.restrictAdjunction j).unit.app (X.relativeDifferentials R)).app W
        ((X.universalDerivation R).d (X := op W) f) =
      (X.relativeDifferentials R).val.map (homOfLE (j.image_preimage_le W)).op
        ((X.universalDerivation R).d (X := op W) f) := rfl
  rw [hη, ← (X.universalDerivation R).d_map (homOfLE (j.image_preimage_le W)).op f,
    relativeDifferentialsRestrictIso_hom_app_d]
  exact congrArg (U.universalDerivation R).d
    (((congrArg (fun φ : Γ(X, W) ⟶ Γ(U, j ⁻¹ᵁ W) ↦ φ f)
      ((Iso.comp_inv_eq _).mp (j.app_appIso_inv W))).trans (CommRingCat.comp_apply _ _ f)).symm)

private lemma differentialFormsToPushforward_app_wedge (W : X.Opens) (p : ℕ) (v : Fin p → Γ(X, W)) :
    (differentialFormsToPushforward R j p).app W
      ((eqToHom (differentialForms_def R X p).symm).app W
        ((X.relativeDifferentials R).exteriorPowerSections W p
          (ModuleCat.exteriorPower.mk (fun k ↦ (X.universalDerivation R).d (X := op W) (v k))))) =
      (eqToHom (differentialForms_def R U p).symm).app (j ⁻¹ᵁ W)
        ((U.relativeDifferentials R).exteriorPowerSections (j ⁻¹ᵁ W) p
          (ModuleCat.exteriorPower.mk (fun k ↦ (U.universalDerivation R).d (X := op (j ⁻¹ᵁ W))
            (j.app W (v k))))) := by
  have hev := ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.app W) (differentialFormsToPushforward_comp R j p))
    ((X.relativeDifferentials R).exteriorPowerSections W p
      (ModuleCat.exteriorPower.mk (fun k ↦ (X.universalDerivation R).d (X := op W) (v k))))
  refine hev.trans ?_
  let η : X.relativeDifferentials R ⟶
      (Scheme.Modules.pushforward j).obj ((X.relativeDifferentials R).restrict j) :=
    (Scheme.Modules.restrictAdjunction j).unit.app (X.relativeDifferentials R)
  have h1 := (X.relativeDifferentials R).exteriorPower_map_app_exteriorPowerSections_mk η W
    (fun k ↦ (X.universalDerivation R).d (X := op W) (v k))
  have h2 := SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    j.toRingCatSheafHom p ((X.relativeDifferentials R).restrict j) (op W)
    (fun k ↦ η.app W ((X.universalDerivation R).d (X := op W) (v k)))
  have h3 := ((X.relativeDifferentials R).restrict j).exteriorPower_map_app_exteriorPowerSections_mk
    (relativeDifferentialsRestrictIso R j).hom (j ⁻¹ᵁ W)
    (fun k ↦ η.app W ((X.universalDerivation R).d (X := op W) (v k)))
  let cmp : (SheafOfModules.exteriorPower X.sheaf p).obj
      ((Scheme.Modules.pushforward j).obj ((X.relativeDifferentials R).restrict j)) ⟶
      (Scheme.Modules.pushforward j).obj
        ((SheafOfModules.exteriorPower U.sheaf p).obj ((X.relativeDifferentials R).restrict j)) :=
    (SheafOfModules.pushforwardExteriorPowerComparison j.toRingCatSheafHom p).app
      ((X.relativeDifferentials R).restrict j)
  let extMap : (SheafOfModules.exteriorPower U.sheaf p).obj
        ((X.relativeDifferentials R).restrict j) ⟶
      (SheafOfModules.exteriorPower U.sheaf p).obj (U.relativeDifferentials R) :=
    (SheafOfModules.exteriorPower U.sheaf p).map (relativeDifferentialsRestrictIso R j).hom
  have h12 : Scheme.Modules.Hom.app cmp W
      (Scheme.Modules.Hom.app ((SheafOfModules.exteriorPower X.sheaf p).map η) W
      ((X.relativeDifferentials R).exteriorPowerSections W p
        (ModuleCat.exteriorPower.mk (fun k ↦ (X.universalDerivation R).d (X := op W) (v k))))) =
      ((X.relativeDifferentials R).restrict j).exteriorPowerSections (j ⁻¹ᵁ W) p
        (ModuleCat.exteriorPower.mk (fun k ↦
          η.app W ((X.universalDerivation R).d (X := op W) (v k)))) := by
    refine (congrArg (Scheme.Modules.Hom.app cmp W) h1).trans ?_
    refine (congrArg (Scheme.Modules.Hom.app cmp W)
      (Scheme.Modules.exteriorPowerSections_mk _ W _)).trans ?_
    exact h2.trans (Scheme.Modules.exteriorPowerSections_mk _ (j ⁻¹ᵁ W) _).symm
  refine (congrArg ((eqToHom (differentialForms_def R U p).symm).app (j ⁻¹ᵁ W))
    ((congrArg (Scheme.Modules.Hom.app extMap (j ⁻¹ᵁ W)) h12).trans h3)).trans ?_
  refine congrArg ((eqToHom (differentialForms_def R U p).symm).app (j ⁻¹ᵁ W))
    (congrArg ((U.relativeDifferentials R).exteriorPowerSections (j ⁻¹ᵁ W) p)
      (congrArg ModuleCat.exteriorPower.mk (funext fun k ↦
        differentialFormsToPushforward_app_d R j W (v k))))

/-- On affine opens `V ≤ j⁻¹ W`, `differentialFormsToPushforward` agrees under
`differentialFormsSectionsEquiv` with algebraic pullback along `j.appLE`. -/
theorem differentialFormsToPushforward_app_sectionsEquiv
    (W : X.affineOpens) (V : U.affineOpens) (hVW : V.val ≤ j ⁻¹ᵁ W.val) (p : ℕ)
    (ω : letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W.val)).hom.toAlgebra
      TauCeti.DeRham.Forms R Γ(X, W) p) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W.val)).hom.toAlgebra
    letI : Algebra R Γ(U, V) := ((U.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
    (differentialForms R (U ↘ Spec (.of R)) p).presheaf.map (homOfLE hVW).op
        ((differentialFormsToPushforward R j p).app W.val
          (differentialFormsSectionsEquiv R X W p ω)) =
      differentialFormsSectionsEquiv R U V p
        (TauCeti.DeRham.pullback (homAppLEAlgHom R j hVW) p ω) := by
  let : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W.val)).hom.toAlgebra
  let : Algebra R Γ(U, V) := ((U.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  induction ω using TauCeti.DeRham.induction_elementary with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact (map_zero _).trans (map_zero _).symm
  | add ω₁ ω₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, ← h₁, ← h₂]
    exact map_add _ _ _
  | elem c v =>
    rw [TauCeti.DeRham.pullback_elementary, differentialFormsSectionsEquiv_elementary,
      differentialFormsSectionsEquiv_elementary, Scheme.Modules.Hom.app_smul,
      pushforward_obj_smul, differentialFormsToPushforward_app_wedge R j W.val p v,
      Scheme.Modules.map_smul]
    refine congrArg₂ (· • ·) rfl ?_
    refine (extPowEquivDiffForms_naturality R U hVW p _).trans ?_
    refine congrArg (extPowEquivDiffForms R U V.val p)
      (((U.relativeDifferentials R).exteriorPowerSections_restrict_mk (homOfLE hVW) p _).trans ?_)
    congr 1; congr 1; funext k
    exact ((U.universalDerivation R).d_map (homOfLE hVW).op (j.app W.val (v k))).symm

private lemma differentialFormsDApp_toPushforward_restrict_affine (p : ℕ) (W : X.Opens)
    (W₀ : X.affineOpens) (V : U.affineOpens) (hW₀W : W₀.val ≤ W) (hVW₀ : V.val ≤ j ⁻¹ᵁ W₀.val)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    (differentialForms R (U ↘ Spec (.of R)) (p + 1)).presheaf.map
        (homOfLE (hVW₀.trans (j.preimage_mono hW₀W))).op
        (differentialFormsDApp R U p (j ⁻¹ᵁ W) ((differentialFormsToPushforward R j p).app W ω)) =
      (differentialForms R (U ↘ Spec (.of R)) (p + 1)).presheaf.map
        (homOfLE (hVW₀.trans (j.preimage_mono hW₀W))).op
        ((differentialFormsToPushforward R j (p + 1)).app W
          (differentialFormsDApp R X p W ω)) := by
  let : Algebra R Γ(X, W₀) := ((X.baseRingToStructurePresheaf R).app (op W₀.val)).hom.toAlgebra
  let : Algebra R Γ(U, V) := ((U.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  have hV_le : V.val ≤ j ⁻¹ᵁ W := hVW₀.trans (j.preimage_mono hW₀W)
  let α := (differentialFormsSectionsEquiv R X W₀ p).symm
    ((differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hW₀W).op ω)
  have hα : (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hW₀W).op ω =
      differentialFormsSectionsEquiv R X W₀ p α :=
    ((differentialFormsSectionsEquiv R X W₀ p).apply_symm_apply _).symm
  have hnatJ (q : ℕ) (η : Γ(differentialForms R (X ↘ Spec (.of R)) q, W)) :
      (differentialForms R (U ↘ Spec (.of R)) q).presheaf.map (homOfLE (j.preimage_mono hW₀W)).op
          ((differentialFormsToPushforward R j q).app W η) =
        (differentialFormsToPushforward R j q).app W₀.val
          ((differentialForms R (X ↘ Spec (.of R)) q).presheaf.map (homOfLE hW₀W).op η) :=
    ((differentialFormsToPushforward R j q).mapPresheaf.naturality_apply (homOfLE hW₀W).op η).symm
  have hfac (q : ℕ) (η : Γ(differentialForms R (U ↘ Spec (.of R)) q, j ⁻¹ᵁ W)) :
      (differentialForms R (U ↘ Spec (.of R)) q).presheaf.map (homOfLE hV_le).op η =
        (differentialForms R (U ↘ Spec (.of R)) q).presheaf.map (homOfLE hVW₀).op
          ((differentialForms R (U ↘ Spec (.of R)) q).presheaf.map
            (homOfLE (j.preimage_mono hW₀W)).op η) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  let s : Γ(differentialForms R (U ↘ Spec (.of R)) p, j ⁻¹ᵁ W) :=
    (differentialFormsToPushforward R j p).app W ω
  let t : Γ(differentialForms R (U ↘ Spec (.of R)) (p + 1), j ⁻¹ᵁ W) :=
    (differentialFormsToPushforward R j (p + 1)).app W (differentialFormsDApp R X p W ω)
  -- Name the pushforward section expressions as sections over `j ⁻¹ᵁ W` for rewriting.
  change (differentialForms R (U ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE hV_le).op
      (differentialFormsDApp R U p (j ⁻¹ᵁ W) s) =
    (differentialForms R (U ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE hV_le).op t
  rw [map_differentialFormsDApp R U p hV_le, hfac p s, hnatJ p, hα,
    differentialFormsToPushforward_app_sectionsEquiv R j W₀ V hVW₀ p,
    differentialFormsDApp_sectionsEquiv, ← TauCeti.DeRham.pullback_d,
    ← differentialFormsToPushforward_app_sectionsEquiv R j W₀ V hVW₀ (p + 1),
    ← differentialFormsDApp_sectionsEquiv, ← hα, ← map_differentialFormsDApp R X p hW₀W,
    ← hnatJ (p + 1), ← hfac (p + 1) t]

/-- The restriction morphism `Ωᵖ_{X/R} ⟶ j_* Ωᵖ_{U/R}` commutes with the algebraic de Rham
differential. -/
theorem differentialFormsDApp_toPushforward (p : ℕ) (W : X.Opens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    differentialFormsDApp R U p (j ⁻¹ᵁ W) ((differentialFormsToPushforward R j p).app W ω) =
      (differentialFormsToPushforward R j (p + 1)).app W (differentialFormsDApp R X p W ω) := by
  let ι := {q : X.affineOpens × U.affineOpens // q.fst.val ≤ W ∧ q.snd.val ≤ j ⁻¹ᵁ q.fst.val}
  let F : TopCat.Sheaf AddCommGrpCat.{u} U :=
    ⟨(differentialForms R (U ↘ Spec (.of R)) (p + 1)).presheaf,
      (differentialForms R (U ↘ Spec (.of R)) (p + 1)).isSheaf⟩
  refine F.eq_of_locally_eq' (fun i : ι ↦ i.val.snd.val) (j ⁻¹ᵁ W)
    (fun i ↦ homOfLE (i.property.2.trans (j.preimage_mono i.property.1))) (fun x hx ↦ ?_) _ _
    fun ⟨⟨W₀, V⟩, hW₀W, hVW₀⟩ ↦
      differentialFormsDApp_toPushforward_restrict_affine R j p W W₀ V hW₀W hVW₀ ω
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxW₀, hW₀W⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW₀⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open hxW₀ (j ⁻¹ᵁ W₀).isOpen
  exact Opens.mem_iSup.mpr ⟨⟨(⟨W₀, hW₀⟩, ⟨V, hV⟩), hW₀W, hVW₀⟩, hxV⟩

end OpenImmersion

end

end TauCeti.AlgebraicGeometry
