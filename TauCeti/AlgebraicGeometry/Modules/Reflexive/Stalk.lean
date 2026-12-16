/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Reflexive.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Scheme.Depth
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.RingTheory.Depth.Bijectivity
import TauCeti.RingTheory.IntegralClosure.Reflexive
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.Spectrum.Prime.IsomorphismLocus

/-!
# Locality and stalks of reflexive sheaves

Reflexivity of an `𝒪_X`-module is Zariski-local (`isReflexive_iff_of_iSup_eq_top`,
`isReflexive_iff_forall_affineOpens`) and on a locally Noetherian scheme `X` is detected on stalks
(`isReflexive_iff_forall_stalk`, `isReflexive_iff_forall_closedPoint_stalk`;
Stacks, Lemma 31.13.5 (0AY3)) and affine sections
(`isReflexive_iff_forall_affineOpens_sections`; Stacks, Lemma 31.13.2 (0AY0)). Coherent reflexive
modules have stalk depth at least two where `𝒪_{X,x}` does (`IsReflexive.two_le_stalkDepth`;
Stacks, Lemma 31.13.11 (0EBI)). On normal locally Noetherian schemes duals are reflexive
(`isReflexive_dual_of_isNormalScheme`; the normal special case of Stacks, Lemma 31.13.8 (0AY4)).

## References

* [Stacks Project, Lemma 31.13.2](https://stacks.math.columbia.edu/tag/0AY0)
* [Stacks Project, Lemma 31.13.5](https://stacks.math.columbia.edu/tag/0AY3)
* [Stacks Project, Lemma 31.13.8](https://stacks.math.columbia.edu/tag/0AY4)
* [Stacks Project, Lemma 31.13.11](https://stacks.math.columbia.edu/tag/0EBI)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

/-! ### Restriction and Zariski locality -/

/-- Restricting the double-dual map of `M` along an open immersion `j` is an isomorphism if and
only if `M.restrict j` is reflexive. -/
theorem isIso_restrictFunctor_map_doubleDualMap_iff {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (M : X.Modules) :
    IsIso ((restrictFunctor j).map (doubleDualMap M)) ↔ (M.restrict j).IsReflexive := by
  let P := pullback j; let e := restrictFunctorIsoPullback j
  have : IsIso ((P.ihomComparison M).app (𝟙_ X.Modules) ≫
      (ihom (P.obj M)).map (Functor.OplaxMonoidal.η P)) :=
    IsIso.comp_isIso
  have : IsIso ((P.ihomComparison ((ihom M).obj (𝟙_ X.Modules))).app (𝟙_ X.Modules) ≫
      (ihom (P.obj ((ihom M).obj (𝟙_ X.Modules)))).map (Functor.OplaxMonoidal.η P)) :=
    IsIso.comp_isIso
  have : IsIso ((pre ((P.ihomComparison M).app (𝟙_ X.Modules) ≫
      (ihom (P.obj M)).map (Functor.OplaxMonoidal.η P))).app (𝟙_ Y.Modules)) :=
    (NatTrans.isIso_iff_isIso_app _).mp inferInstance (𝟙_ Y.Modules)
  have hP : IsIso (P.map (doubleDualMap M)) ↔ IsIso (doubleDualMap (P.obj M)) := by
    rw [← isIso_comp_right_iff (P.map (doubleDualMap M))
      ((P.ihomComparison ((ihom M).obj (𝟙_ X.Modules))).app (𝟙_ X.Modules) ≫
        (ihom (P.obj ((ihom M).obj (𝟙_ X.Modules)))).map (Functor.OplaxMonoidal.η P)),
      P.map_doubleDualMap_comp_ihomComparison_app M, isIso_comp_right_iff]
  have hR := NatIso.isIso_map_iff e (doubleDualMap M)
  have hIso : (M.restrict j).IsReflexive ↔ IsIso (doubleDualMap (P.obj M)) :=
    ⟨fun _ ↦ (IsReflexive.of_iso (e.app M)).isIso_doubleDualMap,
      fun h ↦ @IsReflexive.of_iso _ _ _ (e.app M).symm ⟨h⟩⟩
  exact hR.trans (hP.trans hIso.symm)

/-- The restriction of a reflexive `𝒪_X`-module along an open immersion is reflexive. -/
instance IsReflexive.restrict {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    [M.IsReflexive] : (M.restrict j).IsReflexive :=
  (isIso_restrictFunctor_map_doubleDualMap_iff j M).mp inferInstance

/-- Reflexivity of an `𝒪_X`-module is local on any open cover. -/
theorem isReflexive_iff_of_iSup_eq_top {ι : Sort*} (M : X.Modules) (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) : M.IsReflexive ↔ ∀ i, (M.restrict (U i).ι).IsReflexive := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨?_⟩⟩
  -- Lift the index into `Type` for the open-cover criterion while allowing an arbitrary sort.
  have hcover : IsOpenCover (fun i : PLift ι ↦ U i.down) := by
    exact IsOpenCover.mk ((iSup_plift_down U).trans hU)
  exact (isIso_iff_of_isOpenCover hcover (doubleDualMap M)).mpr fun i ↦
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback (U i.down).ι) _).mp
      ((isIso_restrictFunctor_map_doubleDualMap_iff _ M).mpr (h i.down))

/-- An `𝒪_X`-module is reflexive if and only if its restriction to every affine open is
reflexive. -/
theorem isReflexive_iff_forall_affineOpens (M : X.Modules) :
    M.IsReflexive ↔ ∀ U : X.affineOpens, (M.restrict U.val.ι).IsReflexive :=
  isReflexive_iff_of_iSup_eq_top M (fun U : X.affineOpens ↦ U.val) (iSup_affineOpens_eq_top X)

/-! ### Stalk and affine characterizations -/

/-- For a module `M` such that `M` and `M^∨` are finitely presented, the stalk of the double dual
`M^∨∨` at `x` is canonically linearly equivalent to
`Module.Dual 𝒪_{X,x} (Module.Dual 𝒪_{X,x} M_x)`. -/
def doubleDualStalkLinearEquiv (M : X.Modules) [M.IsFinitePresentation]
    [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] (x : X) :
    ((ihom ((ihom M).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)).presheaf.stalk x ≃ₗ[
        X.presheaf.stalk x]
      Module.Dual (X.presheaf.stalk x) (Module.Dual (X.presheaf.stalk x) (M.presheaf.stalk x)) :=
  (dualStalkLinearEquiv ((ihom M).obj (𝟙_ X.Modules)) x).trans
    (LinearEquiv.congrLeft (X.presheaf.stalk x) (X.presheaf.stalk x)
      (dualStalkLinearEquiv M x))

/-- The stalk comparison for the double dual evaluates by transporting the dual section
along the inverse comparison for the dual. -/
@[simp]
theorem doubleDualStalkLinearEquiv_apply (M : X.Modules) [M.IsFinitePresentation]
    [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] (x : X)
    (f : ((ihom ((ihom M).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)).presheaf.stalk x)
    (φ : Module.Dual (X.presheaf.stalk x) (M.presheaf.stalk x)) :
    doubleDualStalkLinearEquiv M x f φ =
      dualStalkLinearEquiv ((ihom M).obj (𝟙_ X.Modules)) x f
        ((dualStalkLinearEquiv M x).symm φ) :=
  (rfl)

/-- Under `doubleDualStalkLinearEquiv`, the stalk map of `doubleDualMap M` at `x` corresponds
to the algebraic evaluation map `Module.Dual.eval 𝒪_{X,x} M_x`. -/
theorem doubleDualStalkLinearEquiv_comp_stalkₗ_doubleDualMap (M : X.Modules)
    [M.IsFinitePresentation] [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] (x : X) :
    (doubleDualStalkLinearEquiv M x).toLinearMap ∘ₗ (doubleDualMap M).stalkₗ x =
      Module.Dual.eval (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  ext m φ
  obtain ⟨U, hxU, m₀, rfl⟩ := M.presheaf.exists_germ_eq m
  obtain ⟨φ, rfl⟩ := (dualStalkLinearEquiv M x).surjective φ
  obtain ⟨V, hxV, φ₀, rfl⟩ := ((ihom M).obj (𝟙_ X.Modules)).presheaf.exists_germ_eq φ
  let W := U ⊓ V; have hxW : x ∈ W := ⟨hxU, hxV⟩
  let iU : W ⟶ U := homOfLE inf_le_left; let iV : W ⟶ V := homOfLE inf_le_right
  rw [← M.presheaf.germ_res_apply iU x hxW m₀,
    ← ((ihom M).obj (𝟙_ X.Modules)).presheaf.germ_res_apply iV x hxW φ₀]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Hom.stalkₗ_germ,
    Module.Dual.eval_apply, doubleDualStalkLinearEquiv_apply, LinearEquiv.symm_apply_apply,
    dualStalkLinearEquiv_germ_apply, ihomObjEquiv_doubleDualMap_apply]

/-- An `𝒪_X`-module `M` such that `M` and `M^∨` are finitely presented is reflexive if and only
if every stalk `M_x` is reflexive over `𝒪_{X,x}` (Stacks, Lemma 31.13.5 (0AY3)). -/
@[stacks 0AY3]
theorem isReflexive_iff_forall_stalk_of_isFinitePresentation (M : X.Modules)
    [M.IsFinitePresentation] [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] :
    M.IsReflexive ↔ ∀ x : X, Module.IsReflexive (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  have hstalk : M.IsReflexive ↔ ∀ x : X, Function.Bijective ((doubleDualMap M).stalkₗ x) := by
    -- `Hom.coe_stalkₗ` identifies `stalkₗ` with the presheaf stalk functor on `mapPresheaf`,
    -- which is definitionally the stalk map in `isIso_iff_forall_bijective_stalkMap`.
    have hcoe (x : X) :
        ⇑((doubleDualMap M).stalkₗ x) =
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
            ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (doubleDualMap M).val)) :=
      Hom.coe_stalkₗ (doubleDualMap M) x
    refine ⟨fun ⟨h⟩ x ↦ ?_, fun h ↦ ⟨?_⟩⟩
    · rw [hcoe x]
      exact (SheafOfModules.isIso_iff_forall_bijective_stalkMap (doubleDualMap M)).mp h x
    · refine (SheafOfModules.isIso_iff_forall_bijective_stalkMap (doubleDualMap M)).mpr fun x ↦ ?_
      rw [← hcoe x]
      exact h x
  refine hstalk.trans (forall_congr' fun x ↦ ?_)
  rw [← EquivLike.comp_bijective _ (doubleDualStalkLinearEquiv M x),
    ← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp,
    doubleDualStalkLinearEquiv_comp_stalkₗ_doubleDualMap]
  exact ⟨fun h ↦ ⟨h⟩, fun _ ↦ Module.bijective_dual_eval _ _⟩

/-- On a locally Noetherian scheme, a coherent `𝒪_X`-module is reflexive if and only if every
stalk `M_x` is reflexive over `𝒪_{X,x}` (Stacks, Lemma 31.13.5 (0AY3)). -/
@[stacks 0AY3]
theorem isReflexive_iff_forall_stalk [IsLocallyNoetherian X] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    M.IsReflexive ↔ ∀ x : X, Module.IsReflexive (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  have := (isPseudoCoherent_of_isLocallyNoetherian M).isFinitePresentation
  exact isReflexive_iff_forall_stalk_of_isFinitePresentation M

/-- At the point of an affine open corresponding to `p`, stalk reflexivity is equivalent
to bijectivity of the evaluation map on sections localized at `p`. -/
theorem bijective_localized_dual_eval_iff_isReflexive_stalk (M : X.Modules) [M.IsQuasicoherent]
    (U : X.affineOpens) [Module.FinitePresentation Γ(X, U) Γ(M, U)]
    [Module.FinitePresentation Γ(X, U) (Module.Dual Γ(X, U) Γ(M, U))]
    (p : Ideal Γ(X, U)) [p.IsPrime] :
    let y : U.val := ⟨U.property.fromSpec ⟨p, inferInstance⟩,
      U.property.fromSpec_mem _⟩
    Function.Bijective (LocalizedModule.map p.primeCompl (Module.Dual.eval Γ(X, U) Γ(M, U))) ↔
      Module.IsReflexive (X.presheaf.stalk y.val) (M.presheaf.stalk y.val) := by
  intro y
  let := X.presheaf.algebra_section_stalk y; let := M.moduleSectionStalk y
  let := M.isScalarTower_sectionStalk y
  have : IsLocalization.AtPrime (X.presheaf.stalk y.val) p :=
    U.property.isLocalization_stalk' ⟨p, inferInstance⟩ (U.property.fromSpec_mem _)
  have : IsLocalizedModule p.primeCompl (M.germₗ y) :=
    M.isLocalizedModule_germₗ_fromSpec U.property ⟨p, inferInstance⟩
  exact (LocalizedModule.bijective_map_dual_eval_iff p.primeCompl
    (X.presheaf.stalk y.val) (M.germₗ y)).trans
    ⟨fun h ↦ ⟨h⟩, fun _ ↦ Module.bijective_dual_eval _ _⟩

/-- On a locally Noetherian scheme, a coherent `𝒪_X`-module is reflexive if and only if its
stalk at each closed point is reflexive (Stacks, Lemma 31.13.5 (0AY3)). -/
@[stacks 0AY3]
theorem isReflexive_iff_forall_closedPoint_stalk [IsLocallyNoetherian X] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    M.IsReflexive ↔ ∀ x : X, IsClosed ({x} : Set X) →
      Module.IsReflexive (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  rw [isReflexive_iff_forall_stalk]
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  obtain ⟨y, hxy, hy⟩ := Scheme.exists_specializes_closedPoint x
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have hxU := hxy.mem_open U.isOpen hyU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.Finite Γ(X, U) Γ(M, U) := M.finite_sections_of_isAffineOpen U hU
  have := Module.finitePresentation_of_finite Γ(X, U) Γ(M, U)
  have := Module.finitePresentation_of_finite Γ(X, U) (Module.Dual Γ(X, U) Γ(M, U))
  let ev := Module.Dual.eval Γ(X, U) Γ(M, U)
  have hchart (z : U) : hU.primeIdealOf z ∈ ev.isoLocus ↔
      Module.IsReflexive (X.presheaf.stalk z.val) (M.presheaf.stalk z.val) := by
    rw [LinearMap.mem_isoLocus]
    let p := hU.primeIdealOf z
    have hloc := M.bijective_localized_dual_eval_iff_isReflexive_stalk ⟨U, hU⟩ p.asIdeal
    -- The prime reconstructed from its ideal represents the original point of the chart.
    change Function.Bijective (LocalizedModule.map p.asIdeal.primeCompl ev) ↔
      Module.IsReflexive (X.presheaf.stalk (hU.fromSpec p)) (M.presheaf.stalk (hU.fromSpec p))
      at hloc
    have hz : hU.fromSpec p = z.val := hU.fromSpec_primeIdealOf z
    rwa [hz] at hloc
  have hpq : hU.primeIdealOf ⟨x, hxU⟩ ⤳ hU.primeIdealOf ⟨y, hyU⟩ :=
    hU.fromSpec.isEmbedding.isInducing.specializes_iff.mp
      (by simpa only [hU.fromSpec_primeIdealOf] using hxy)
  exact (hchart ⟨x, hxU⟩).mp
    (hpq.mem_open ev.isOpen_isoLocus ((hchart ⟨y, hyU⟩).mpr (h y hy)))

/-- On a locally Noetherian scheme, a coherent `𝒪_X`-module `M` is reflexive if and only if
`Γ(M, U)` is a reflexive `Γ(X, U)`-module for affine opens `U` (Stacks 0AY0). -/
@[stacks 0AY0]
theorem isReflexive_iff_forall_affineOpens_sections [IsLocallyNoetherian X] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    M.IsReflexive ↔ ∀ U : X.affineOpens, Module.IsReflexive Γ(X, U) Γ(M, U) := by
  rw [isReflexive_iff_forall_stalk]
  have hfp (U : X.affineOpens) : IsNoetherianRing Γ(X, U) ∧
      Module.FinitePresentation Γ(X, U) Γ(M, U) ∧
      Module.FinitePresentation Γ(X, U) (Module.Dual Γ(X, U) Γ(M, U)) := by
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    have : Module.Finite Γ(X, U) Γ(M, U) := M.finite_sections_of_isAffineOpen U U.property
    exact ⟨inferInstance, Module.finitePresentation_of_finite _ _,
      Module.finitePresentation_of_finite _ _⟩
  refine ⟨fun h U ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨_, _, _⟩ := hfp U
    exact ⟨LinearMap.bijective_of_depth (Module.Dual.eval Γ(X, U) Γ(M, U)) fun p _ ↦
      Or.inl ((M.bijective_localized_dual_eval_iff_isReflexive_stalk U p).mpr (h _))⟩
  · obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    let U' : X.affineOpens := ⟨U, hU⟩
    obtain ⟨_, _, _⟩ := hfp U'
    have : Module.IsReflexive Γ(X, U) Γ(M, U) := h U'
    let p := hU.primeIdealOf ⟨x, hxU⟩
    let S := p.asIdeal.primeCompl
    have he := Module.bijective_dual_eval Γ(X, U) Γ(M, U)
    have hbij : Function.Bijective (LocalizedModule.map S (Module.Dual.eval Γ(X, U) Γ(M, U))) :=
      ⟨LocalizedModule.map_injective S _ he.1, LocalizedModule.map_surjective S _ he.2⟩
    have href := (M.bijective_localized_dual_eval_iff_isReflexive_stalk U' p.asIdeal).mp hbij
    -- Reduce the local point in `href` and use the eta rule for the prime spectrum point
    -- rebuilt from `p.asIdeal`; this lets `fromSpec_primeIdealOf` match directly.
    change Module.IsReflexive (X.presheaf.stalk (hU.fromSpec p))
      (M.presheaf.stalk (hU.fromSpec p)) at href
    rwa [hU.fromSpec_primeIdealOf ⟨x, hxU⟩] at href

/-! ### Stalk depth of coherent reflexive sheaves -/

/-- A coherent reflexive `𝒪_X`-module on a locally Noetherian scheme has stalk depth at least two
at every point where `𝒪_{X,x}` has depth at least two (Stacks, Lemma 31.13.11 (0EBI)). -/
@[stacks 0EBI]
theorem IsReflexive.two_le_stalkDepth [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] [F.IsReflexive] (x : X) (hdepth : 2 ≤
      IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    2 ≤ F.stalkDepth x := by
  rw [stalkDepth_congr (IsReflexive.doubleDualIso F) x]
  exact le_stalkDepth_dual ((ihom F).obj (𝟙_ X.Modules)) x le_rfl hdepth

/-- On a normal locally Noetherian scheme, every coherent reflexive `𝒪_X`-module has stalk depth
at least two at every point of coheight at least two. -/
theorem IsReflexive.two_le_stalkDepth_of_isNormalScheme [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] (F : X.Modules) [F.IsQuasicoherent]
    [F.IsFiniteType] [F.IsReflexive] (x : X) (hx : 2 ≤ Order.coheight x) : 2 ≤ F.stalkDepth x :=
  IsReflexive.two_le_stalkDepth F x (IsNormalScheme.two_le_depth_stalk x hx)

/-! ### Reflexive duals -/

/-- On a normal locally Noetherian scheme, `𝓗om(F, 𝒪_X)` is reflexive for coherent `F` (the
normal special case of Stacks, Lemma 31.13.8 (0AY4)). -/
instance isReflexive_dual_of_isNormalScheme [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] : ((ihom F).obj (𝟙_ X.Modules)).IsReflexive := by
  rw [isReflexive_iff_forall_stalk]; intro x
  have := (isPseudoCoherent_of_isLocallyNoetherian F).isFinitePresentation
  have := finite_stalk F x
  exact Module.equiv (dualStalkLinearEquiv F x).symm

end

end AlgebraicGeometry.Scheme.Modules
