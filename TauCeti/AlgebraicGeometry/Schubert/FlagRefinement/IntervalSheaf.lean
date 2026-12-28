/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.AffineSubmodule
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.Subbundle
public import TauCeti.RingTheory.Grassmannian.Interval.BaseChange

import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-!
# The bundle between two flag steps

Let `E` be a quasi-coherent sheaf of modules on a scheme `X`. Consider two families of
Grassmannian kernels `U`, `V` in its sections over all affine opens, each compatible with
restriction. Take the quotient of the sheaf of `V` by the inverse image of `U`
(`flagIntervalSheaf`).

On any affine open `W` where the kernel of `U W` lies in that of `V W`, the affine sections
are the corresponding interval module (`flagIntervalSectionsEquiv`). The inclusion persists on
smaller affine opens (`IsCompatibleFlagStep.toSubmodule_le`), and restricting a section amounts
to restricting its representative (`flagIntervalSectionsEquiv_map`). The same comparison
commutes with the chart maps of the interval flag bundle
(`flagBundleChartMap_flagSchemeHom_flagIntervalSectionsEquiv`). When the
inclusion holds on every affine open and the ambient quotient ranks are `e + d` and `d`,
this gives the vector bundle `flagIntervalBundle` of rank `e` in which to choose the
intermediate steps of a refinement. The ambient sheaf need not be finite locally free.

Each compatible step is locally split (`IsCompatibleFlagStep.isLocallySplit`) and has finite
locally free quotient (`IsCompatibleFlagStep.isFiniteLocallyFree_quotient`). So its inclusion
stays a monomorphism after pullback along any morphism
(`IsCompatibleFlagStep.mono_pullback_map_flagStepData_ι`). When the ambient
sheaf is finite locally free, `AffineSubmoduleData.isFiniteLocallyFree_sheaf` therefore gives
a subbundle. For nested steps, `AffineSubmoduleData.shortExact_subquotient` gives the exact
sequence with third term `flagIntervalSheaf`. Equal quotient ranks make the inclusion an
isomorphism (`IsCompatibleFlagStep.isIso_inclusion_of_rank_eq`) and the interval sheaf zero
(`IsCompatibleFlagStep.isZero_flagIntervalSheaf_of_rank_eq`).

For a map `g^* E ⟶ E'` matching nested steps and monic on the pullback of the larger step,
`AffineSubmoduleData.IsPullbackAlong.subquotientIso_hom_app_flagIntervalSectionsEquiv_symm`
identifies the comparison of interval sheaves on affine sections with the induced map of
interval modules.

The graded pieces used for the flag refinement product in SGA 5, Exposé VII, §5, (5.1)
are examples of these bundles.

## Source

Adapted from `Grassmannians.Refinement.IntervalSheaf` and
`Grassmannians.Refinement.IntervalSequence` in Richard Eager's unpublished Lean formalization
of Grassmannians. The affine argument for the quotient of a step also appears for a section
of the relative Grassmannian in `TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified`.
-/

public section

open CategoryTheory Module.Grassmannian TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

variable {X : Scheme.{u}} (E : X.Modules) {d e : ℕ}

/-- A family of Grassmannian kernels is compatible if the kernel on each smaller affine open
is spanned by restrictions of elements of the larger open's kernel. -/
abbrev IsCompatibleFlagStep (U : ∀ W : X.affineOpens, G(d, Γ(E, W); Γ(X, W))) : Prop :=
  ∀ ⦃W W' : X.affineOpens⦄ (i : W'.val ≤ W.val),
    (U W').toSubmodule =
      Submodule.span Γ(X, W') (E.presheaf.map (homOfLE i).op '' (U W).toSubmodule)

variable {E} in
/-- An inclusion of compatible kernels on one affine open holds on every smaller affine open. -/
theorem IsCompatibleFlagStep.toSubmodule_le
    {U : ∀ W : X.affineOpens, G(e, Γ(E, W); Γ(X, W))}
    {V : ∀ W : X.affineOpens, G(d, Γ(E, W); Γ(X, W))}
    (hU : E.IsCompatibleFlagStep U) (hV : E.IsCompatibleFlagStep V)
    {W W' : X.affineOpens} (i : W'.val ≤ W.val) (h : (U W).toSubmodule ≤ (V W).toSubmodule) :
    (U W').toSubmodule ≤ (V W').toSubmodule := by
  rw [hU i, hV i]
  exact Submodule.span_mono (Set.image_mono h)

/-- The affine submodule data of a compatible step. This is an abbreviation so that the
submodule on each affine open is the kernel used by `Module.Grassmannian.flagInterval`. -/
abbrev flagStepData (U : ∀ W : X.affineOpens, G(d, Γ(E, W); Γ(X, W)))
    (hU : E.IsCompatibleFlagStep U) : E.AffineSubmoduleData where
  submodule W := (U W).toSubmodule
  submodule_eq_span i := hU i

variable [E.IsQuasicoherent]

/-- For two compatible steps the interval sheaf has affine sections `V / (V ∩ U)`.
In particular they are `V / U` wherever the kernels are nested. -/
abbrev flagIntervalSheaf (U : ∀ W : X.affineOpens, G(e, Γ(E, W); Γ(X, W)))
    (V : ∀ W : X.affineOpens, G(d, Γ(E, W); Γ(X, W)))
    (hU : E.IsCompatibleFlagStep U) (hV : E.IsCompatibleFlagStep V) : X.Modules :=
  ((E.flagStepData U hU).submoduleOf (E.flagStepData V hV)).quotient

namespace IsCompatibleFlagStep

variable {E} {U : ∀ W : X.affineOpens, G(e, Γ(E, W); Γ(X, W))}
  {V : ∀ W : X.affineOpens, G(d, Γ(E, W); Γ(X, W))}
  (hU : E.IsCompatibleFlagStep U) (hV : E.IsCompatibleFlagStep V)

omit [E.IsQuasicoherent] in
/-- The kernels of a compatible step are direct summands on every affine open. -/
theorem isLocallySplit : (E.flagStepData U hU).IsLocallySplit :=
  AffineSubmoduleData.isLocallySplit_iff.mpr fun W ↦
    (U W).toSubmodule.isComplemented_of_projective_quotient

/-- The quotient of the ambient sheaf by a compatible step is finite locally free. -/
theorem isFiniteLocallyFree_quotient : isFiniteLocallyFree X (E.flagStepData U hU).quotient :=
  (isFiniteLocallyFree_iff_forall_isAffineOpen _).mpr fun W hW ↦
    let f := (E.flagStepData U hU).sectionsQuotientEquiv ⟨W, hW⟩
    ⟨Module.Finite.equiv f.symm, Module.Projective.of_equiv f.symm⟩

/-- The pullback of the inclusion of a compatible step along any morphism is a monomorphism, since
the quotient by the step is locally free. -/
instance mono_pullback_map_flagStepData_ι {Y : Scheme.{u}} (g : Y ⟶ X) :
    Mono ((pullback g).map (E.flagStepData U hU).ι) :=
  (shortExact_map_pullback_of_isFiniteLocallyFree_X₃ g (E.flagStepData U hU).shortExact_ι_π
    hU.isFiniteLocallyFree_quotient).mono_f

variable (h : ∀ W, (U W).toSubmodule ≤ (V W).toSubmodule)

/-- The inclusion of two nested steps of the same quotient rank is an isomorphism. -/
theorem isIso_inclusion_of_rank_eq (hd : e = d) :
    IsIso ((E.flagStepData U hU).inclusion (E.flagStepData V hV) h) := by
  subst e
  have huv : U = V := funext fun W ↦ Module.Grassmannian.eq_of_le (h W)
  subst U
  simp only [AffineSubmoduleData.inclusion_self]
  infer_instance

include h in
/-- The interval between nested steps of the same quotient rank vanishes. -/
theorem isZero_flagIntervalSheaf_of_rank_eq (hd : e = d) :
    Limits.IsZero (E.flagIntervalSheaf U V hU hV) :=
  ((E.flagStepData U hU).shortExact_subquotient (E.flagStepData V hV) h).isIso_f_iff.mp
    (hU.isIso_inclusion_of_rank_eq hV h hd)

end IsCompatibleFlagStep

variable (U : ∀ W : X.affineOpens, G(e + d, Γ(E, W); Γ(X, W)))
  (V : ∀ W : X.affineOpens, G(d, Γ(E, W); Γ(X, W)))
  (hU : E.IsCompatibleFlagStep U) (hV : E.IsCompatibleFlagStep V)

local notation "D" => E.flagStepData V hV
local notation "UV" => AffineSubmoduleData.submoduleOf (E.flagStepData U hU) D

/-- On each affine open where the kernels are nested, the sections of the interval sheaf
identify with the interval module. -/
def flagIntervalSectionsEquiv (W : X.affineOpens) (h : (U W).toSubmodule ≤ (V W).toSubmodule) :
    Γ(E.flagIntervalSheaf U V hU hV, W) ≃ₗ[Γ(X, W)] flagIntervalModule (U W) (V W) h :=
  (E.flagStepData U hU).sectionsSubquotientEquiv D W ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by rw [toSubmodule_flagInterval, Submodule.submoduleOf])

/-- The quotient projection takes a section of the upper step to its class in the interval. -/
@[simp]
theorem flagIntervalSectionsEquiv_π_app (W : X.affineOpens)
    (h : (U W).toSubmodule ≤ (V W).toSubmodule) (s : Γ((D).sheaf, W)) :
    E.flagIntervalSectionsEquiv U V hU hV W h ((UV).π.app W s) =
      Submodule.Quotient.mk ((D).sectionsEquiv W s) := by
  rw [flagIntervalSectionsEquiv, LinearEquiv.trans_apply,
    AffineSubmoduleData.sectionsSubquotientEquiv_π_app, Submodule.quotEquivOfEq_mk]

/-- The inverse comparison takes a class to the projection of the corresponding section. -/
@[simp]
theorem flagIntervalSectionsEquiv_symm_mk (W : X.affineOpens)
    (h : (U W).toSubmodule ≤ (V W).toSubmodule) (s : (V W).toSubmodule) :
    (E.flagIntervalSectionsEquiv U V hU hV W h).symm (Submodule.Quotient.mk s) =
      (UV).π.app W (((D).sectionsEquiv W).symm s) := by
  rw [LinearEquiv.symm_apply_eq, flagIntervalSectionsEquiv_π_app, LinearEquiv.apply_symm_apply]

section Restriction

variable {W W' : X.affineOpens} [Algebra Γ(X, W) Γ(X, W')]
  [Module Γ(X, W) Γ(E, W')] [IsScalarTower Γ(X, W) Γ(X, W') Γ(E, W')]
  (i : W'.val ≤ W.val)
  (hA : ∀ r, algebraMap Γ(X, W) Γ(X, W') r = X.presheaf.map (homOfLE i).op r)

variable {E} in
omit [E.IsQuasicoherent] in
/-- Express the span condition in terms of the linear restriction map used for base change. -/
theorem IsCompatibleFlagStep.eq_span
    {T : ∀ A : X.affineOpens, G(d, Γ(E, A); Γ(X, A))} (hT : E.IsCompatibleFlagStep T) :
    (T W').toSubmodule = Submodule.span Γ(X, W')
      (E.sectionsRestrictionLinearMap i hA '' (T W).toSubmodule) := by
  rw [funext (sectionsRestrictionLinearMap_apply E i hA)]
  exact hT i

/-- The affine interval identifications commute with restriction. Nesting on the larger open
implies nesting on the smaller one by compatibility. -/
theorem flagIntervalSectionsEquiv_map (h : (U W).toSubmodule ≤ (V W).toSubmodule)
    (s : Γ(E.flagIntervalSheaf U V hU hV, W)) :
    E.flagIntervalSectionsEquiv U V hU hV W' (hU.toSubmodule_le hV i h)
      ((E.flagIntervalSheaf U V hU hV).presheaf.map (homOfLE i).op s) =
    flagIntervalRestrict (U W) (V W) h (U W') (V W') (hU.toSubmodule_le hV i h)
      (E.sectionsRestrictionLinearMap i hA) (hU.eq_span i hA).ge (hV.eq_span i hA).ge
      (E.flagIntervalSectionsEquiv U V hU hV W h s) := by
  obtain ⟨t, rfl⟩ := (UV).π.app_surjective_of_epi_of_isAffineOpen W W.property s
  rw [← (UV).π.naturality_apply (homOfLE i) t, flagIntervalSectionsEquiv_π_app,
    flagIntervalSectionsEquiv_π_app, flagIntervalRestrict_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  -- Project the restricted representative before rewriting its value in the ambient sheaf.
  dsimp only
  rw [AffineSubmoduleData.coe_sectionsEquiv_apply, AffineSubmoduleData.coe_sectionsEquiv_apply,
    Hom.naturality_apply, sectionsRestrictionLinearMap_apply]

end Restriction

variable {E} {Y : Scheme.{u}} in
/-- Let `φ : g^* E ⟶ E'` match two nested flag steps `U ≤ V` of `E` with two of `E'`, and suppose
that `g^* V ⟶ g^* E ⟶ E'` is a monomorphism, so that `φ` induces an isomorphism of the interval
sheaves. On sections over affine opens `B ≤ g⁻¹ A` this isomorphism is the map of interval modules
induced by `s ↦ φ (g^* s)`. -/
theorem AffineSubmoduleData.IsPullbackAlong.subquotientIso_hom_app_flagIntervalSectionsEquiv_symm
    {g : Y ⟶ X} {E' : Y.Modules}
    [E'.IsQuasicoherent] {φ : (Modules.pullback g).obj E ⟶ E'} {k k' d d' : ℕ}
    {U : ∀ W : X.affineOpens, G(k + d, Γ(E, W); Γ(X, W))}
    {V : ∀ W : X.affineOpens, G(d, Γ(E, W); Γ(X, W))}
    {U' : ∀ W : Y.affineOpens, G(k' + d', Γ(E', W); Γ(Y, W))}
    {V' : ∀ W : Y.affineOpens, G(d', Γ(E', W); Γ(Y, W))}
    {hU : E.IsCompatibleFlagStep U} {hV : E.IsCompatibleFlagStep V}
    {hU' : E'.IsCompatibleFlagStep U'} {hV' : E'.IsCompatibleFlagStep V'}
    (HU : AffineSubmoduleData.IsPullbackAlong φ (E.flagStepData U hU) (E'.flagStepData U' hU'))
    (HV : AffineSubmoduleData.IsPullbackAlong φ (E.flagStepData V hV) (E'.flagStepData V' hV'))
    [Mono ((Modules.pullback g).map (E.flagStepData V hV).ι ≫ φ)]
    (h : ∀ W, (U W).toSubmodule ≤ (V W).toSubmodule) {A : X.affineOpens} {B : Y.affineOpens}
    (hB : B.val ≤ g ⁻¹ᵁ A.val) [Algebra Γ(X, A) Γ(Y, B)] [Module Γ(X, A) Γ(E', B)]
    [IsScalarTower Γ(X, A) Γ(Y, B) Γ(E', B)] {f : Γ(E, A) →ₗ[Γ(X, A)] Γ(E', B)}
    (hf : ∀ s, f s = φ.app B (g.pullbackSectionsLE E A B hB s))
    (z : flagIntervalModule (U A) (V A) (h A)) :
    (HU.subquotientIso HV h).hom.app B (g.pullbackSectionsLE (E.flagIntervalSheaf U V hU hV) A B hB
        ((E.flagIntervalSectionsEquiv U V hU hV A (h A)).symm z)) =
      (E'.flagIntervalSectionsEquiv U' V' hU' hV' B (HU.submodule_le HV h B)).symm
        (flagIntervalRestrict _ _ _ _ _ _ f
          (by simpa only [← hf] using (HU.submodule_eq_span hB).ge)
          (by simpa only [← hf] using (HV.submodule_eq_span hB).ge) z) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [flagIntervalRestrict_mk, flagIntervalSectionsEquiv_symm_mk,
    flagIntervalSectionsEquiv_symm_mk]
  exact HU.subquotientIso_hom_app_pullbackSectionsLE HV h hB z _ (hf z).symm

section Charts

local notation "Q" => E.flagIntervalSheaf U V hU hV

/-- Identifying the affine sections with the interval module commutes with changing
charts on the flag bundle of the interval sheaf. -/
@[reassoc]
theorem flagBundleChartMap_flagSchemeHom_flagIntervalSectionsEquiv {k : ℕ}
    {W W' : X.affineOpens} (i : W'.val ≤ W.val)
    (h : (U W).toSubmodule ≤ (V W).toSubmodule) (r : Fin k → ℕ) :
    letI := restrictionAlgebra i
    letI := restrictionModule E i
    haveI := isScalarTower_restriction E i
    let h' := hU.toSubmodule_le hV i h
    let hc := isBaseChange_flagIntervalRestrict h h' (hU.eq_span i (fun _ ↦ rfl)).ge
      (hV.eq_span i (fun _ ↦ rfl))
    (Q).flagBundleChartMap r i ≫
        (IsBaseChange.ofEquiv (E.flagIntervalSectionsEquiv U V hU hV W h).symm).flagSchemeHom r =
      (IsBaseChange.ofEquiv (E.flagIntervalSectionsEquiv U V hU hV W' h').symm).flagSchemeHom r ≫
        hc.flagSchemeHom r := by
  let _ := restrictionAlgebra i
  let _ := restrictionModule E i
  have _ := isScalarTower_restriction E i
  let _ := restrictionModule (Q) i
  have _ := isScalarTower_restriction (Q) i
  let h' := hU.toSubmodule_le hV i h
  have hc := isBaseChange_flagIntervalRestrict h h' (hU.eq_span i (fun _ ↦ rfl)).ge
    (hV.eq_span i (fun _ ↦ rfl))
  have hq := (Q).isBaseChange_sectionsRestrictionLinearMap W.property W'.property i (fun _ ↦ rfl)
  have he := IsBaseChange.ofEquiv (E.flagIntervalSectionsEquiv U V hU hV W h).symm
  rw [flagBundleChartMap_eq, he.flagSchemeHom_comp hq (he.comp hq) r (fun _ ↦ rfl)]
  dsimp only
  symm
  apply hc.flagSchemeHom_comp
  intro s
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    sectionsRestrictionLinearMap_apply, LinearEquiv.symm_apply_eq,
    E.flagIntervalSectionsEquiv_map U V hU hV i (fun _ ↦ rfl) h,
    LinearEquiv.apply_symm_apply]

end Charts

/-- On any affine open where the steps are nested, the sections have rank `e` at every prime. -/
theorem rankAtStalk_sections_flagIntervalSheaf (W : X.affineOpens)
    (h : (U W).toSubmodule ≤ (V W).toSubmodule) (p : PrimeSpectrum Γ(X, W)) :
    Module.rankAtStalk (R := Γ(X, W)) Γ(E.flagIntervalSheaf U V hU hV, W) p = e := by
  rw [Module.rankAtStalk_eq_of_equiv (E.flagIntervalSectionsEquiv U V hU hV W h)]
  exact (flagInterval (U W) (V W) h).rankAtStalk_eq p

variable (h : ∀ W, (U W).toSubmodule ≤ (V W).toSubmodule)

include h in
/-- When the kernels are nested, each affine interval is finite projective, so the interval
sheaf is finite locally free. -/
theorem isFiniteLocallyFree_flagIntervalSheaf :
    isFiniteLocallyFree X (E.flagIntervalSheaf U V hU hV) :=
  (isFiniteLocallyFree_iff_forall_isAffineOpen _).mpr fun A hA ↦
    let a := E.flagIntervalSectionsEquiv U V hU hV ⟨A, hA⟩ (h ⟨A, hA⟩)
    ⟨Module.Finite.equiv a.symm, Module.Projective.of_equiv a.symm⟩

/-- The successive quotient bundle between two nested steps of a flag. The underlying sheaf
is definitionally `flagIntervalSheaf` so its flag charts use `flagIntervalSectionsEquiv`
without a transport. -/
abbrev flagIntervalBundle : FiniteLocallyFreeSheaf X :=
  ⟨E.flagIntervalSheaf U V hU hV, E.isFiniteLocallyFree_flagIntervalSheaf U V hU hV h⟩

/-- The underlying sheaf of the bundle is the subquotient sheaf. -/
@[simp]
theorem flagIntervalBundle_obj :
    (E.flagIntervalBundle U V hU hV h).obj = E.flagIntervalSheaf U V hU hV :=
  (rfl)

/-- The interval bundle has constant rank `e` on the whole scheme. -/
@[simp]
theorem rank_flagIntervalBundle (x : X) :
    (E.flagIntervalBundle U V hU hV h).rank x = e := by
  apply (FiniteLocallyFreeSheaf.forall_rankAtStalk_sections_iff _ (P := (· = e))).mp _ x
  rw [flagIntervalBundle_obj]
  exact fun W ↦ E.rankAtStalk_sections_flagIntervalSheaf U V hU hV W (h W)

end

end AlgebraicGeometry.Scheme.Modules
