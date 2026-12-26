/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.RingTheory.DeRham.Pullback
import Mathlib.Topology.Sheaves.SheafCondition.Sites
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
(`differentialFormsD_comp_differentialFormsD`). The differential is linear over functions whose own
differential is zero (`differentialFormsDApp_smul_of_d_eq_zero`). These morphisms assemble into the
algebraic de Rham complex `deRhamComplex R X` of `X` over `R` as a cochain complex of presheaves of
`R`-modules.

For any morphism `j : U ⟶ X` over `Spec R`, the adjoint of the pullback of forms
`differentialFormsPullbackHom` gives the pullback-of-forms morphism
`differentialFormsToPushforward : Ωᵖ_{X/R} ⟶ j_* Ωᵖ_{U/R}`, which matches algebraic pullback on
affine charts (`differentialFormsToPushforward_app_differentialFormsSectionsEquiv`) and commutes
with the de Rham differential (`differentialFormsDApp_differentialFormsToPushforward_app`). For an
open immersion it gives restriction.
These component maps
`differentialFormsToPushforwardPresheaf R j` assemble into a morphism of cochain complexes
`deRhamComplexToPushforward R j` from the de Rham complex of `X` to the pushforward of the de Rham
complex of `U`. The morphism is the identity for `j = 𝟙 X` and respects composition
(`deRhamComplexToPushforward_id`, `deRhamComplexToPushforward_comp`).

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

/-- On an affine open `U` of a scheme `X` over `Spec R`, the sections of `Ωᵖ_{X/R}` are identified
with the algebraic differential `p`-forms `TauCeti.DeRham.Forms R Γ(X, U) p`. -/
def differentialFormsSectionsEquiv (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.affineOpens) (p : ℕ) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    TauCeti.DeRham.Forms R Γ(X, U) p ≃ₗ[Γ(X, U)]
      Γ(differentialForms R (X ↘ Spec (.of R)) p, U.val) :=
  letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  ((relativeDifferentialsSectionsEquiv R X U).exteriorPower p).trans
    (((X.relativeDifferentials R).exteriorPowerSectionsEquiv U.property p).trans
      (Scheme.Modules.sectionsLinearEquiv
          (eqToIso (differentialForms_def R X p).symm) U.val))

/-- The affine comparison first takes the exterior power of the comparison in degree one,
then applies the exterior-power sections map. -/
theorem differentialFormsSectionsEquiv_apply (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.affineOpens) (n : ℕ)
    (ω : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      DeRham.Forms R Γ(X, U) n) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    differentialFormsSectionsEquiv R X U n ω =
      (eqToHom (differentialForms_def R X n).symm).app U.val
        ((X.relativeDifferentials R).exteriorPowerSections U.val n
          ((relativeDifferentialsSectionsEquiv R X U).exteriorPower n ω)) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  simp only [differentialFormsSectionsEquiv, LinearEquiv.trans_apply]
  -- The second composite uses the module of sections on the underlying open.
  erw [Scheme.Modules.sectionsLinearEquiv_apply, Scheme.Modules.exteriorPowerSectionsEquiv_apply,
    eqToIso.hom]

/-- The affine comparison commutes with transport along equality of form degrees. -/
theorem differentialFormsSectionsEquiv_cast (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.affineOpens) {i j : ℕ} (h : i = j)
    (α : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      DeRham.Forms R Γ(X, U) i) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    differentialFormsSectionsEquiv R X U j (cast (congrArg (DeRham.Forms R Γ(X, U)) h) α) =
      (eqToHom (congrArg (differentialForms R (X ↘ Spec (.of R))) h)).app U.val
        (differentialFormsSectionsEquiv R X U i α) := by
  subst j
  simp [Scheme.Modules.Hom.id_app]

/-- `differentialFormsSectionsEquiv` sends a wedge of Kähler differentials to the corresponding
sheaf wedge of sections of `Ω_{X/R}`. -/
lemma differentialFormsSectionsEquiv_ιMulti (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.affineOpens) (p : ℕ)
    (ω : Fin p → letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      KaehlerDifferential R Γ(X, U)) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    differentialFormsSectionsEquiv R X U p (exteriorPower.ιMulti Γ(X, U) p ω) =
      (eqToHom (differentialForms_def R X p).symm).app U.val
        ((X.relativeDifferentials R).exteriorPowerSections U.val p
          (ModuleCat.exteriorPower.mk (fun k ↦
            relativeDifferentialsSectionsEquiv R X U (ω k)))) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  rw [differentialFormsSectionsEquiv_apply, LinearEquiv.exteriorPower_apply_ιMulti]
  -- ModuleCat.exteriorPower.mk is ιMulti applied to the coordinatewise composite.
  rfl

/-- `differentialFormsSectionsEquiv` sends an elementary form `c • dv₀ ∧ ⋯ ∧ dv_{p-1}` to the
corresponding wedge of universal differentials over `U`. -/
theorem differentialFormsSectionsEquiv_elementary (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.affineOpens) {p : ℕ} (c : Γ(X, U)) (v : Fin p → Γ(X, U)) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    differentialFormsSectionsEquiv R X U p (TauCeti.DeRham.elementary R c v) =
      c • (eqToHom (differentialForms_def R X p).symm).app U.val
        ((X.relativeDifferentials R).exteriorPowerSections U.val p
          (ModuleCat.exteriorPower.mk (fun k ↦
            (X.universalDerivation R).d (X := op U.val) (v k)))) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  rw [TauCeti.DeRham.elementary_def, map_smul, differentialFormsSectionsEquiv_ιMulti]
  simp only [relativeDifferentialsSectionsEquiv_D]

section Pushforward

variable {U X : Scheme.{u}} [X.Over (Spec (.of R))] [U.Over (Spec (.of R))]
  (j : U ⟶ X) [j.IsOver (Spec (.of R))]

/-- On affine opens `V ≤ j⁻¹ W`, `differentialFormsToPushforward` agrees under
`differentialFormsSectionsEquiv` with algebraic pullback along `j.appLE`. -/
theorem differentialFormsToPushforward_app_differentialFormsSectionsEquiv
    (W : X.affineOpens) (V : U.affineOpens) (hVW : V.val ≤ j ⁻¹ᵁ W.val) (p : ℕ)
    (ω : letI : Algebra R Γ(X, W) := X.algebraOfOver R W.val
      TauCeti.DeRham.Forms R Γ(X, W) p) :
    letI : Algebra R Γ(X, W) := X.algebraOfOver R W.val
    letI : Algebra R Γ(U, V) := U.algebraOfOver R V.val
    letI : Algebra Γ(X, W) Γ(U, V) := (j.appLE W.val V.val hVW).hom.toAlgebra
    haveI : IsScalarTower R Γ(X, W) Γ(U, V) :=
      Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R j W.val V.val hVW
    (differentialForms R (U ↘ Spec (.of R)) p).presheaf.map (homOfLE hVW).op
        ((differentialFormsToPushforward R j p).app W.val
          (differentialFormsSectionsEquiv R X W p ω)) =
      differentialFormsSectionsEquiv R U V p
        (TauCeti.DeRham.pullback (IsScalarTower.toAlgHom R Γ(X, W) Γ(U, V)) p ω) := by
  let : Algebra R Γ(X, W) := X.algebraOfOver R W.val
  let : Algebra R Γ(U, V) := U.algebraOfOver R V.val
  let : Algebra Γ(X, W) Γ(U, V) := (j.appLE W.val V.val hVW).hom.toAlgebra
  have : IsScalarTower R Γ(X, W) Γ(U, V) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R j W.val V.val hVW
  induction ω using TauCeti.DeRham.induction_elementary with
  | add ω₁ ω₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, ← h₁, ← h₂]
    exact map_add _ _ _
  | elem c v =>
    rw [TauCeti.DeRham.pullback_elementary, differentialFormsSectionsEquiv_elementary,
      differentialFormsSectionsEquiv_elementary, Scheme.Modules.Hom.app_smul,
      pushforward_obj_smul,
      differentialFormsToPushforward_app_exteriorPowerSections_mk_d R j W.val p v,
      Scheme.Modules.map_smul]
    have hr (x : Γ(X, W)) :
        U.presheaf.map (homOfLE hVW).op (j.app W.val x) =
          IsScalarTower.toAlgHom R Γ(X, W) Γ(U, V) x := by
      rw [← CommRingCat.comp_apply, IsScalarTower.coe_toAlgHom', RingHom.algebraMap_toAlgebra,
        j.app_eq_appLE, Scheme.Hom.appLE_map]
    refine congrArg₂ (· • ·) (hr c) ?_
    exact differentialForms_map_exteriorPowerSections_mk_d R U hVW p
      (fun k ↦ j.app W.val (v k)) _ (fun k ↦ hr (v k))

end Pushforward

/-- Restriction of differential forms between affine opens `V ≤ U` corresponds under
`differentialFormsSectionsEquiv` to algebraic pullback along the restriction of functions. -/
theorem map_differentialFormsSectionsEquiv (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {V U : X.affineOpens} (hVU : V.val ≤ U.val) (p : ℕ)
    (ω : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      TauCeti.DeRham.Forms R Γ(X, U) p) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    letI : Algebra R Γ(X, V) := X.algebraOfOver R V.val
    letI : Algebra Γ(X, U) Γ(X, V) := (Scheme.Hom.appLE (𝟙 X) U.val V.val hVU).hom.toAlgebra
    haveI : IsScalarTower R Γ(X, U) Γ(X, V) :=
      Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R (𝟙 X) U.val V.val hVU
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hVU).op
        (differentialFormsSectionsEquiv R X U p ω) =
      differentialFormsSectionsEquiv R X V p
        (TauCeti.DeRham.pullback (IsScalarTower.toAlgHom R Γ(X, U) Γ(X, V)) p ω) := by
  have h := differentialFormsToPushforward_app_differentialFormsSectionsEquiv R (𝟙 X) U V hVU p ω
  rw [differentialFormsToPushforward_id, Scheme.Modules.pushforwardId_inv_app_app] at h
  -- The identity pushforward evaluates at the original open by definitional equality.
  erw [ConcreteCategory.id_apply] at h
  exact h

section GluedDifferential

variable (X : Scheme.{u}) [X.Over (Spec (.of R))]

private abbrev formsPresheaf (p : ℕ) :=
  (Scheme.Modules.sectionsBasePresheafFunctor R).obj
    (differentialForms R (X ↘ Spec (.of R)) p)

private def affineD (p : ℕ) (U : X.affineOpens) :
    (formsPresheaf R X p).obj (op U.val) ⟶ (formsPresheaf R X (p + 1)).obj (op U.val) :=
  letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  letI := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) p) U.val
  letI := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) (p+1)) U.val
  let e := differentialFormsSectionsEquiv R X U p
  let e' := differentialFormsSectionsEquiv R X U (p + 1)
  haveI : IsScalarTower R Γ(X, U) Γ(differentialForms R (X ↘ Spec (.of R)) p, U.val) :=
    IsScalarTower.of_compHom R Γ(X, U) _
  haveI : IsScalarTower R Γ(X, U) Γ(differentialForms R (X ↘ Spec (.of R)) (p + 1), U.val) :=
    IsScalarTower.of_compHom R Γ(X, U) _
  ModuleCat.ofHom
    ((e.restrictScalars R).arrowCongr (e'.restrictScalars R) (TauCeti.DeRham.d R Γ(X, U) p))

private lemma affineD_apply (p : ℕ) (U : X.affineOpens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, U.val)) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    (affineD R X p U).hom ω = differentialFormsSectionsEquiv R X U (p + 1)
      (TauCeti.DeRham.d R Γ(X, U) p ((differentialFormsSectionsEquiv R X U p).symm ω)) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  let := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) p) U.val
  let := Scheme.Modules.sectionsBaseModule R (differentialForms R (X ↘ Spec (.of R)) (p + 1)) U.val
  dsimp only [affineD, formsPresheaf, Scheme.Modules.sectionsBasePresheafFunctor]
  rw [ModuleCat.hom_ofHom]
  -- The restricted equivalences use the base modules on the section types.
  erw [LinearEquiv.arrowCongr_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.restrictScalars_symm_apply]

private def affineDifferential (p : ℕ) :
    (inducedFunctor (fun U : X.affineOpens ↦ U.val)).op ⋙ formsPresheaf R X p ⟶
      (inducedFunctor (fun U : X.affineOpens ↦ U.val)).op ⋙ formsPresheaf R X (p + 1) where
  app U := affineD R X p U.unop
  naturality U V i := by
    let h : V.unop.val ≤ U.unop.val := leOfHom i.unop.hom
    let : Algebra R Γ(X, U.unop.val) := X.algebraOfOver R U.unop.val
    let : Algebra R Γ(X, V.unop.val) := X.algebraOfOver R V.unop.val
    refine ConcreteCategory.hom_ext _ _ fun ω ↦ ?_
    symm
    simp only [Functor.comp_map, Functor.op_map, inducedFunctor_map, ConcreteCategory.comp_apply,
      formsPresheaf]
    -- The induced functor identifies each affine open with its underlying open for evaluation.
    conv_lhs => erw [Scheme.Modules.sectionsBasePresheafFunctor_obj_map_hom_apply R]
    conv_rhs => erw [Scheme.Modules.sectionsBasePresheafFunctor_obj_map_hom_apply R]
    refine (congrArg ((differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map _)
      (affineD_apply R X p U.unop ω)).trans ?_
    refine Eq.trans ?_ (affineD_apply R X p V.unop _).symm
    rw [Subsingleton.elim i.unop.hom (homOfLE h)]
    rw [map_differentialFormsSectionsEquiv R X h (p + 1), TauCeti.DeRham.pullback_d]
    refine congrArg (differentialFormsSectionsEquiv R X V.unop (p + 1)) ?_
    refine congrArg (TauCeti.DeRham.d R Γ(X, V.unop.val) p) ?_
    apply (differentialFormsSectionsEquiv R X V.unop p).injective
    rw [LinearEquiv.apply_symm_apply, ← map_differentialFormsSectionsEquiv R X h p]
    exact congrArg ((differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE h).op)
      ((differentialFormsSectionsEquiv R X U.unop p).apply_symm_apply ω)

/-- The algebraic de Rham differential extends the differential on the affine basis. -/
def differentialFormsD (p : ℕ) :
    (Scheme.Modules.sectionsBasePresheafFunctor R).obj
      (differentialForms R (X ↘ Spec (.of R)) p) ⟶
    (Scheme.Modules.sectionsBasePresheafFunctor R).obj
      (differentialForms R (X ↘ Spec (.of R)) (p + 1)) :=
  TopCat.Sheaf.restrictHomEquivHom (formsPresheaf R X p)
    ⟨_, Scheme.Modules.isSheaf_sectionsBasePresheafFunctor_obj R _⟩
    (X.isBasis_range_affineOpens) (affineDifferential R X p)

/-- Componentwise action of `differentialFormsD` on sections over an open `W`. -/
abbrev differentialFormsDApp (p : ℕ) (W : X.Opens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    Γ(differentialForms R (X ↘ Spec (.of R)) (p + 1), W) :=
  ((differentialFormsD R X p).app (op W)).hom ω

/-- `differentialFormsD` commutes with restriction to smaller opens. -/
lemma map_differentialFormsDApp (p : ℕ) {V W : X.Opens} (hVW : V ≤ W)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    (differentialForms R (X ↘ Spec (.of R)) (p + 1)).presheaf.map (homOfLE hVW).op
        (differentialFormsDApp R X p W ω) =
      differentialFormsDApp R X p V
        ((differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hVW).op ω) := by
  exact ((differentialFormsD R X p).naturality_apply (homOfLE hVW).op ω).symm

/-- On an affine open `U`, `differentialFormsD` agrees with `TauCeti.DeRham.d` under
`differentialFormsSectionsEquiv`. -/
@[simp]
theorem differentialFormsDApp_differentialFormsSectionsEquiv (U : X.affineOpens) (p : ℕ)
    (ω : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      TauCeti.DeRham.Forms R Γ(X, U) p) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    differentialFormsDApp R X p U.val (differentialFormsSectionsEquiv R X U p ω) =
      differentialFormsSectionsEquiv R X U (p + 1) (TauCeti.DeRham.d R Γ(X, U) p ω) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  have he := TopCat.Sheaf.extend_hom_app (formsPresheaf R X p)
    ⟨_, Scheme.Modules.isSheaf_sectionsBasePresheafFunctor_obj R _⟩
    (X.isBasis_range_affineOpens) (affineDifferential R X p) U
  unfold differentialFormsDApp differentialFormsD
  rw [he]
  dsimp only [affineDifferential]
  rw [affineD_apply, LinearEquiv.symm_apply_apply]

/-- The affine formula determines the differential on the entire presheaf of forms. -/
theorem differentialFormsD_unique (p : ℕ)
    (φ : (Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (differentialForms R (X ↘ Spec (.of R)) p) ⟶
      (Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (differentialForms R (X ↘ Spec (.of R)) (p + 1)))
    (hφ : ∀ U : X.affineOpens,
      letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      ∀ ω : TauCeti.DeRham.Forms R Γ(X, U) p,
        (φ.app (op U.val)).hom (differentialFormsSectionsEquiv R X U p ω) =
          differentialFormsSectionsEquiv R X U (p + 1) (TauCeti.DeRham.d R Γ(X, U) p ω)) :
    φ = differentialFormsD R X p := by
  apply TopCat.Sheaf.hom_ext (formsPresheaf R X p)
    ⟨_, Scheme.Modules.isSheaf_sectionsBasePresheafFunctor_obj R _⟩ X.isBasis_range_affineOpens
  intro U
  ext ω
  obtain ⟨α, rfl⟩ := (differentialFormsSectionsEquiv R X U p).surjective ω
  exact (hφ U α).trans (differentialFormsDApp_differentialFormsSectionsEquiv R X U p α).symm

/-- The inverse degree-zero identification sends a function to its elementary zero-form. -/
lemma differentialFormsZeroIso_inv_app_eq_differentialFormsSectionsEquiv
    (U : X.affineOpens) (g : Γ(X, U)) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    (differentialFormsZeroIso R (X ↘ Spec (.of R))).inv.app U.val g =
      differentialFormsSectionsEquiv R X U 0 (TauCeti.DeRham.elementary R g ![]) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  let e := differentialFormsZeroIso R (X ↘ Spec (.of R))
  rw [differentialFormsSectionsEquiv_elementary]
  have h := differentialFormsZeroIso_hom_app_exteriorPowerSections_mk R X U.val (fun k : Fin 0 ↦
    (X.universalDerivation R).d (X := op U.val) ((![] : Fin 0 → Γ(X, U)) k))
  let t := (eqToHom (differentialForms_def R X 0).symm).app U.val
    ((X.relativeDifferentials R).exteriorPowerSections U.val 0
      (ModuleCat.exteriorPower.mk fun k : Fin 0 ↦
        (X.universalDerivation R).d (X := op U.val) ((![] : Fin 0 → Γ(X, U)) k)))
  -- Fold the degree-zero comparison into `e` and the elementary generator into `t`.
  change e.inv.app U.val g = g • t
  refine (congrArg (e.inv.app U.val) ?_).trans (e.modules_hom_inv_id_app_apply U.val (g • t))
  exact (mul_one g).symm.trans ((congrArg (g * ·) h).symm.trans
    (Scheme.Modules.Hom.app_smul e.hom g t).symm)

/-- The degree-one identification agrees with the affine equivalence for differentials. -/
lemma differentialFormsOneIso_hom_app_differentialFormsSectionsEquiv (U : X.affineOpens)
    (ω : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      KaehlerDifferential R Γ(X, U)) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    (differentialFormsOneIso R X).hom.app U.val
      (differentialFormsSectionsEquiv R X U 1 (exteriorPower.ιMulti Γ(X, U) 1 ![ω])) =
        relativeDifferentialsSectionsEquiv R X U ω := by
  rw [differentialFormsSectionsEquiv_ιMulti]
  rw [differentialFormsOneIso_hom_app_exteriorPowerSections_mk]
  rw [Matrix.cons_val_zero]

/-- On functions, the de Rham differential is the universal relative derivation. -/
@[simp] theorem differentialFormsDApp_zero_eq_universalDerivation_d (W : X.Opens) (f : Γ(X, W)) :
    (differentialFormsOneIso R X).hom.app W
      (differentialFormsDApp R X 0 W
        ((differentialFormsZeroIso R (X ↘ Spec (.of R))).inv.app W f)) =
      (X.universalDerivation R).d (X := op W) f := by
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUW ↦ ?_
  let V : X.affineOpens := ⟨U, hU⟩
  let : Algebra R Γ(X, V) := X.algebraOfOver R U
  let g : Γ(X, V) := X.presheaf.map (homOfLE hUW).op f
  let e := differentialFormsZeroIso R (X ↘ Spec (.of R))
  rw [← Scheme.Modules.Hom.naturality_apply, map_differentialFormsDApp,
    ← e.inv.naturality_apply (homOfLE hUW) f]
  refine Eq.trans ?_ ((X.universalDerivation R).d_map (homOfLE hUW).op f)
  -- Name the restricted function `g` and regard `U` as the underlying open of the affine open `V`.
  change (differentialFormsOneIso R X).hom.app U
    (differentialFormsDApp R X 0 V.val (e.inv.app U g)) = _
  have hg := differentialFormsZeroIso_inv_app_eq_differentialFormsSectionsEquiv R X V g
  rw [hg, differentialFormsDApp_differentialFormsSectionsEquiv, TauCeti.DeRham.d_elementary_cons]
  exact (differentialFormsOneIso_hom_app_differentialFormsSectionsEquiv R X V
    (KaehlerDifferential.D R Γ(X, V) g)).trans (relativeDifferentialsSectionsEquiv_D R X V g)

/-- The algebraic de Rham differential squares to zero as a morphism of presheaves. -/
@[reassoc (attr := simp)]
theorem differentialFormsD_comp_differentialFormsD (p : ℕ) :
    differentialFormsD R X p ≫ differentialFormsD R X (p + 1) = 0 := by
  apply TopCat.Sheaf.hom_ext (formsPresheaf R X p)
    ⟨_, Scheme.Modules.isSheaf_sectionsBasePresheafFunctor_obj R _⟩ X.isBasis_range_affineOpens
  intro W
  refine ConcreteCategory.hom_ext _ _ fun ω ↦ ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.app_zero]
  let : Algebra R Γ(X, W) := X.algebraOfOver R W.val
  obtain ⟨α, rfl⟩ := (differentialFormsSectionsEquiv R X W p).surjective ω
  have h := (congrArg (differentialFormsDApp R X (p + 1) W.val)
      (differentialFormsDApp_differentialFormsSectionsEquiv R X W p α)).trans
    (differentialFormsDApp_differentialFormsSectionsEquiv R X W (p + 1) _)
  rw [TauCeti.DeRham.d_d, map_zero] at h
  exact h

/-- The algebraic de Rham differential squares to zero on sections over every open. -/
@[simp]
theorem differentialFormsDApp_differentialFormsDApp (p : ℕ) (W : X.Opens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    differentialFormsDApp R X (p + 1) W (differentialFormsDApp R X p W ω) = 0 :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (differentialFormsD_comp_differentialFormsD R X p) (op W)) ω

/-- The de Rham differential commutes with multiplication by a function whose differential is
zero. -/
theorem differentialFormsDApp_smul_of_d_eq_zero (n : ℕ) (U : X.Opens) {a : Γ(X, U)}
    (ha : (X.universalDerivation R).d (X := op U) a = 0)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) n, U)) :
    differentialFormsDApp R X n U (a • ω) = a • differentialFormsDApp R X n U ω := by
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun V hV hVU ↦ ?_
  let : Algebra R Γ(X, V) := X.algebraOfOver R V
  let e := differentialFormsSectionsEquiv R X ⟨V, hV⟩
  let b : Γ(X, V) := X.presheaf.map (homOfLE hVU).op a
  have hb : KaehlerDifferential.D R Γ(X, V) b = 0 := by
    apply (relativeDifferentialsSectionsEquiv R X ⟨V, hV⟩).injective
    rw [relativeDifferentialsSectionsEquiv_D, map_zero]
    refine ((X.universalDerivation R).d_map (homOfLE hVU).op a).trans ?_
    exact (congrArg _ ha).trans (map_zero _)
  obtain ⟨α, hα⟩ := (e n).surjective
    ((differentialForms R (X ↘ Spec (.of R)) n).presheaf.map (homOfLE hVU).op ω)
  rw [Scheme.Modules.map_smul, map_differentialFormsDApp, map_differentialFormsDApp,
    Scheme.Modules.map_smul, ← hα, ← map_smul]
  refine (differentialFormsDApp_differentialFormsSectionsEquiv R X ⟨V, hV⟩ n (b • α)).trans ?_
  rw [TauCeti.DeRham.d_smul_of_D_eq_zero hb, map_smul]
  exact congrArg (b • ·)
    (differentialFormsDApp_differentialFormsSectionsEquiv R X ⟨V, hV⟩ n α).symm

/-- **The algebraic de Rham complex** of a scheme `X` over `Spec R`, as a cochain complex of
presheaves of `R`-modules. -/
-- Expose the terms so the differential equation is well typed without equality transports.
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
@[simp] theorem deRhamComplex_d (p : ℕ) :
    (deRhamComplex R X).d p (p + 1) = differentialFormsD R X p := by
  simp only [deRhamComplex, CochainComplex.of_d]

end GluedDifferential

section PushforwardComplex

variable {U X : Scheme.{u}} [X.Over (Spec (.of R))] [U.Over (Spec (.of R))]
  (j : U ⟶ X) [j.IsOver (Spec (.of R))]

private lemma differentialFormsDApp_differentialFormsToPushforward_app_affine
    (p : ℕ) (W : X.affineOpens) (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    differentialFormsDApp R U p (j ⁻¹ᵁ W) ((differentialFormsToPushforward R j p).app W ω) =
      (differentialFormsToPushforward R j (p + 1)).app W (differentialFormsDApp R X p W ω) := by
  apply Scheme.Modules.sections_ext_of_isAffineOpen
    (M := differentialForms R (U ↘ Spec (.of R)) (p + 1)) (V := j ⁻¹ᵁ W.val)
  intro V₁ hV₁ hVW
  let V : U.affineOpens := ⟨V₁, hV₁⟩
  let : Algebra R Γ(X, W) := X.algebraOfOver R W.val
  let : Algebra R Γ(U, V) := U.algebraOfOver R V.val
  obtain ⟨α, hα⟩ := (differentialFormsSectionsEquiv R X W p).surjective ω
  refine (map_differentialFormsDApp R U p hVW
    ((differentialFormsToPushforward R j p).app W.val ω)).trans ?_
  rw [← hα,
    differentialFormsToPushforward_app_differentialFormsSectionsEquiv R j W V hVW p,
    differentialFormsDApp_differentialFormsSectionsEquiv R X W,
    differentialFormsToPushforward_app_differentialFormsSectionsEquiv R j W V hVW (p + 1),
    TauCeti.DeRham.pullback_d]
  exact differentialFormsDApp_differentialFormsSectionsEquiv R U V p _

private def formsPullbackApp (p : ℕ) (W : X.Opensᵒᵖ) :
    ((Scheme.Modules.sectionsBasePresheafFunctor R).obj
      (differentialForms R (X ↘ Spec (.of R)) p)).obj W ⟶
    ((Opens.map j.base).op ⋙ (Scheme.Modules.sectionsBasePresheafFunctor R).obj
      (differentialForms R (U ↘ Spec (.of R)) p)).obj W :=
  letI := Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pushforward j).obj
    (differentialForms R (U ↘ Spec (.of R)) p)) W.unop
  letI := Scheme.Modules.sectionsBaseModule R (differentialForms R (U ↘ Spec (.of R)) p)
    (j ⁻¹ᵁ W.unop)
  ((Scheme.Modules.sectionsBasePresheafFunctor R).map
    (differentialFormsToPushforward R j p)).app W ≫
    ModuleCat.ofHom (Y := Γ(differentialForms R (U ↘ Spec (.of R)) p, j ⁻¹ᵁ W.unop))
      (Scheme.Modules.pushforwardSectionsBaseLinearEquiv R j
        (differentialForms R (U ↘ Spec (.of R)) p) W.unop).toLinearMap

private theorem formsPullbackApp_apply (p : ℕ) (W : X.Opensᵒᵖ)
    (x : Γ(differentialForms R (X ↘ Spec (.of R)) p, W.unop)) :
    formsPullbackApp R j p W x = (differentialFormsToPushforward R j p).app W.unop x := by
  let M := differentialForms R (U ↘ Spec (.of R)) p
  let := Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pushforward j).obj M) W.unop
  let := Scheme.Modules.sectionsBaseModule R M (j ⁻¹ᵁ W.unop)
  let φ := ((Scheme.Modules.sectionsBasePresheafFunctor R).map
    (differentialFormsToPushforward R j p)).app W
  let e := ModuleCat.ofHom (Y := Γ(M, j ⁻¹ᵁ W.unop))
    (Scheme.Modules.pushforwardSectionsBaseLinearEquiv R j M W.unop).toLinearMap
  refine (ConcreteCategory.comp_apply φ e x).trans ?_
  exact Scheme.Modules.pushforwardSectionsBaseLinearEquiv_apply R j M W.unop _

/-- The pullback of forms over the base ring, viewed on inverse images of opens. -/
def differentialFormsToPushforwardPresheaf (p : ℕ) :
    (Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (differentialForms R (X ↘ Spec (.of R)) p) ⟶
      (Opens.map j.base).op ⋙ (Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (differentialForms R (U ↘ Spec (.of R)) p) where
  app := formsPullbackApp R j p
  naturality W V i := ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [Functor.comp_map, ConcreteCategory.comp_apply]
    have h := ((Scheme.Modules.sectionsBasePresheafFunctor R).map
      (differentialFormsToPushforward R j p)).naturality_apply i x
    exact (formsPullbackApp_apply R j p V _).trans
      (h.trans (congrArg _ (formsPullbackApp_apply R j p W x).symm))

@[simp↓] theorem differentialFormsToPushforwardPresheaf_app_apply (p : ℕ) (W : X.Opensᵒᵖ)
    (x : Γ(differentialForms R (X ↘ Spec (.of R)) p, W.unop)) :
    ((differentialFormsToPushforwardPresheaf R j p).app W).hom x =
      (differentialFormsToPushforward R j p).app W.unop x :=
  formsPullbackApp_apply R j p W x

/-- The presheaf pullback of forms commutes with the de Rham differential. -/
@[reassoc]
theorem differentialFormsToPushforwardPresheaf_comp_differentialFormsD (p : ℕ) :
    differentialFormsToPushforwardPresheaf R j p ≫
        Functor.whiskerLeft (Opens.map j.base).op (differentialFormsD R U p) =
      differentialFormsD R X p ≫ differentialFormsToPushforwardPresheaf R j (p + 1) := by
  apply TopCat.Sheaf.hom_ext (formsPresheaf R X p)
    ⟨_, TopCat.Sheaf.pushforward_sheaf_of_sheaf j.base
      (Scheme.Modules.isSheaf_sectionsBasePresheafFunctor_obj R _)⟩ X.isBasis_range_affineOpens
  intro W
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  rw [differentialFormsToPushforwardPresheaf_app_apply R j p (op W.val) x,
    differentialFormsToPushforwardPresheaf_app_apply R j (p + 1) (op W.val)
      (differentialFormsDApp R X p W.val x)]
  exact differentialFormsDApp_differentialFormsToPushforward_app_affine R j p W x

/-- The pullback-of-forms morphism `Ωᵖ_{X/R} ⟶ j_* Ωᵖ_{U/R}` commutes with the algebraic de Rham
differential. -/
theorem differentialFormsDApp_differentialFormsToPushforward_app (p : ℕ) (W : X.Opens)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    differentialFormsDApp R U p (j ⁻¹ᵁ W) ((differentialFormsToPushforward R j p).app W ω) =
      (differentialFormsToPushforward R j (p + 1)).app W (differentialFormsDApp R X p W ω) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (differentialFormsToPushforwardPresheaf_comp_differentialFormsD R j p)
      (op W)) ω
  rw [← differentialFormsToPushforwardPresheaf_app_apply R j p (op W) ω,
    ← differentialFormsToPushforwardPresheaf_app_apply R j (p + 1) (op W)
      (differentialFormsDApp R X p W ω)]
  exact h

/-- Pullback of differential forms as a morphism to the pushed-forward de Rham complex. -/
def deRhamComplexToPushforward :
    deRhamComplex R X ⟶
      (Functor.mapHomologicalComplex
        ((Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj (Opens.map j.base).op)
        (ComplexShape.up ℕ)).obj (deRhamComplex R U) :=
  CochainComplex.ofHom (differentialFormsToPushforwardPresheaf R j) fun p ↦ by
    symm
    rw [Functor.mapHomologicalComplex_obj_d, deRhamComplex_d, deRhamComplex_d]
    exact differentialFormsToPushforwardPresheaf_comp_differentialFormsD R j p

@[simp] theorem deRhamComplexToPushforward_f (p : ℕ) :
    (deRhamComplexToPushforward R j).f p = differentialFormsToPushforwardPresheaf R j p :=
  (rfl)

/-- Pullback of the presheaf of forms along the identity is the identity. -/
@[simp] theorem differentialFormsToPushforwardPresheaf_id (p : ℕ) :
    differentialFormsToPushforwardPresheaf R (𝟙 X) p = 𝟙 _ := by
  ext W x
  rw [differentialFormsToPushforwardPresheaf_app_apply R (𝟙 X) p W x,
    differentialFormsToPushforward_id, Scheme.Modules.pushforwardId_inv_app_app]
  rw [NatTrans.id_app]
  exact (ConcreteCategory.id_apply x).trans (ModuleCat.id_apply _ x).symm

/-- Pullback of the presheaf of forms along a composite is successive pullback. -/
theorem differentialFormsToPushforwardPresheaf_comp {V : Scheme.{u}} [V.Over (Spec (.of R))]
    (f : U ⟶ V) (g : V ⟶ X) [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))] (p : ℕ) :
    differentialFormsToPushforwardPresheaf R (f ≫ g) p =
      differentialFormsToPushforwardPresheaf R g p ≫
        Functor.whiskerLeft (Opens.map g.base).op
          (differentialFormsToPushforwardPresheaf R f p) := by
  apply NatTrans.ext
  funext W
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let W' := (Opens.map g.base).op.obj W
  rw [NatTrans.comp_app, Functor.whiskerLeft_app]
  refine Eq.trans ?_ (ConcreteCategory.comp_apply
    ((differentialFormsToPushforwardPresheaf R g p).app W)
    ((differentialFormsToPushforwardPresheaf R f p).app W') x).symm
  rw [differentialFormsToPushforwardPresheaf_app_apply R (f ≫ g) p W x,
    differentialFormsToPushforwardPresheaf_app_apply R g p W x,
    differentialFormsToPushforwardPresheaf_app_apply R f p W'
      ((differentialFormsToPushforward R g p).app W.unop x)]
  rw [differentialFormsToPushforward_comp, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforward_map_app]
  exact ConcreteCategory.comp_apply _ _ _

/-- Pullback of the de Rham complex along the identity is the identity. -/
@[simp] theorem deRhamComplexToPushforward_id :
    deRhamComplexToPushforward R (𝟙 X) = 𝟙 (deRhamComplex R X) := by
  ext p : 1
  exact differentialFormsToPushforwardPresheaf_id R p

/-- Pullback of the de Rham complex along a composite is successive pullback. -/
theorem deRhamComplexToPushforward_comp {V : Scheme.{u}} [V.Over (Spec (.of R))]
    (f : U ⟶ V) (g : V ⟶ X) [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))] :
    deRhamComplexToPushforward R (f ≫ g) =
      deRhamComplexToPushforward R g ≫
        (Functor.mapHomologicalComplex
          ((Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj (Opens.map g.base).op)
          (ComplexShape.up ℕ)).map (deRhamComplexToPushforward R f) := by
  ext p : 1
  exact differentialFormsToPushforwardPresheaf_comp R f g p

end PushforwardComplex

end

end TauCeti.AlgebraicGeometry
