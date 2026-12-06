/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Reflexive.Stalk
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.JacobsonSpace

import Mathlib.RingTheory.Support
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Restriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Presentation
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Scheme.NoetherianClosedPoints

/-!
# Reflexivity on the closed stalks of a locally Noetherian scheme

The dual of a coherent module is coherent. The stalk criterion for reflexivity
then applies to these modules, and it suffices to test at the closed points.

The use of the supports of the kernel and cokernel to detect invertibility on closed stalks
adapts AxiomMath/Stacks, revision `0fda22615cc667db43a1f335ab21abba659c976e`,
`StacksFrontier/AlgebraicGeometry/ReflexiveStalk/ClosedPoints.lean`, lines 151–253 (Apache 2.0).
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed Limits
open AlgebraicGeometry TopologicalSpace

namespace TauCeti

universe u

noncomputable section

variable {X : Scheme.{u}}

private abbrev sheafDual (M : X.Modules) : X.Modules := (ihom M).obj (𝟙_ X.Modules)

private theorem dual_finitePresentation_of_isAffine [IsLocallyNoetherian X] [IsAffine X]
    (M : X.Modules) [M.IsFinitePresentation] : (sheafDual M).IsFinitePresentation := by
  obtain ⟨P, hP⟩ := Scheme.Modules.exists_isFinite_presentation_of_isAffine M
  have : P.IsFinite := hP
  let A : X.Modules := SheafOfModules.free P.relations.I
  let B : X.Modules := SheafOfModules.free P.generators.I
  let a : A ⟶ B := P.relations.π ≫ kernel.ι P.generators.π
  let b : B ⟶ M := P.generators.π
  have w : a ≫ b = 0 := (fun {c : CokernelCofork a} (_ : IsColimit c) => c.condition)
    P.isColimit
  have hp : IsColimit (CokernelCofork.ofπ b w) := P.isColimit
  have : P.generators.IsFiniteType := hP.isFiniteType_generators
  have : P.relations.IsFiniteType := hP.isFiniteType_relations
  have : Finite P.generators.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  have : Finite P.relations.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  have hfree (I : Type u) [Finite I] :
      (sheafDual (SheafOfModules.free (R := X.ringCatSheaf) I)).IsFiniteType := by
    let L : X.Modules := SheafOfModules.free I
    have : (sheafDual L).IsFinitePresentation :=
      (SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) L).2
    exact SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (sheafDual L)
  have : (sheafDual B).IsFiniteType := hfree P.generators.I
  have : (sheafDual B).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_ihom_of_isLocallyFree B _
  have : (sheafDual A).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_ihom_of_isLocallyFree A _
  let d : sheafDual B ⟶ sheafDual A := (pre a).app (𝟙_ X.Modules)
  have hk : (kernel d).IsFinitePresentation := Scheme.Modules.isFinitePresentation_kernel d
  let e : sheafDual M ≅ kernel d := ihomIsoKernelOfIsColimit a b w hp (𝟙_ X.Modules)
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e.symm hk

/-- On a locally Noetherian scheme the internal-Hom dual of a coherent module is coherent. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFinitePresentation_dual
    [IsLocallyNoetherian X] (M : X.Modules) [M.IsFinitePresentation] :
    ((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation := by
  refine Scheme.Modules.isFinitePresentation_of_isFinitePresentation_restrict (sheafDual M)
    (fun U : X.affineOpens => U.val) (iSup_affineOpens_eq_top X) fun U => ?_
  let j := U.val.ι
  let F := Scheme.Modules.pullback j
  have : IsAffine U.val.toScheme := U.property
  let e := (Scheme.Modules.restrictFunctorIsoPullback j).app M
  let eD := (Scheme.Modules.restrictFunctorIsoPullback j).app (sheafDual M)
  have : (M.restrict j).IsFinitePresentation := inferInstance
  have : (F.obj M).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation U.val.toScheme.ringCatSheaf).prop_of_iso e inferInstance
  have : IsIso ((F.ihomComparison M).app (𝟙_ X.Modules)) :=
    U.val.isIso_pullback_ihomComparison_app M _
  let eH : F.obj (sheafDual M) ≅ sheafDual (F.obj M) :=
    asIso ((F.ihomComparison M).app (𝟙_ X.Modules)) ≪≫
      (ihom (F.obj M)).mapIso (Scheme.Modules.pullbackObjUnitIso j)
  exact (SheafOfModules.isFinitePresentation U.val.toScheme.ringCatSheaf).prop_of_iso
    (eD ≪≫ eH).symm (dual_finitePresentation_of_isAffine (F.obj M))

/-- A coherent module on a locally Noetherian scheme is reflexive exactly when each stalk is. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isReflexive_iff_forall_stalk
    [IsLocallyNoetherian X] (M : X.Modules) [M.IsFinitePresentation] :
    M.IsReflexive ↔ ∀ x : X, Module.IsReflexive (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  have := M.isFinitePresentation_dual
  exact M.isReflexive_iff_forall_stalk_of_isFinitePresentation

/-- The nonzero stalks of a quasicoherent module are stable under specialization. -/
private theorem nontrivial_stalk_of_specializes (M : X.Modules) [M.IsQuasicoherent]
    {x y : X} (hxy : x ⤳ y) (hx : Nontrivial (M.presheaf.stalk x)) :
    Nontrivial (M.presheaf.stalk y) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let xU : U := ⟨x, hxy.mem_open U.isOpen hyU⟩
  let yU : U := ⟨y, hyU⟩
  have hle : hU.primeIdealOf xU ≤ hU.primeIdealOf yU := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mpr
    exact hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp (by
      simpa only [hU.fromSpec_primeIdealOf] using hxy)
  have hstalk (z : U) : hU.primeIdealOf z ∈ Module.support Γ(X, U) Γ(M, U) ↔
      Nontrivial (M.presheaf.stalk z) := by
    have := hU.isLocalization_stalk z
    have := M.isLocalizedModule_germₗ z hU
    exact (IsLocalizedModule.iso _ (M.germₗ z)).toEquiv.nontrivial_congr
  exact (hstalk yU).mp (Module.mem_support_mono hle ((hstalk xU).mpr hx))

/-- A quasicoherent sheaf on a locally Noetherian scheme vanishes if its stalks at the closed
points vanish. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isZero_of_forall_closed_stalk
    [IsLocallyNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (h : ∀ x ∈ closedPoints X, Subsingleton (M.presheaf.stalk x)) : IsZero M := by
  apply (M.isZero_iff_forall_subsingleton_stalk).mpr
  intro x
  by_contra! hM
  obtain ⟨y, hy, hxy⟩ := AlgebraicGeometry.exists_specializes_closedPoint X x
  exact not_subsingleton_iff_nontrivial.mpr (nontrivial_stalk_of_specializes M hxy hM) (h y hy)

/-- A morphism of quasicoherent sheaves on a locally Noetherian scheme is an isomorphism if its
stalk maps at the closed points are bijective. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_bijective_closed_stalk
    [IsLocallyNoetherian X] {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) (h : ∀ x ∈ closedPoints X, Function.Bijective (f.stalkₗ x)) : IsIso f := by
  have hm := (kernel f).isZero_of_forall_closed_stalk fun x hx =>
    f.subsingleton_stalk_kernel_of_injective_stalkₗ (h x hx).injective
  have hn := (cokernel f).isZero_of_forall_closed_stalk fun x hx =>
    f.subsingleton_stalk_cokernel_of_surjective_stalkₗ (h x hx).surjective
  have : Mono f := Abelian.mono_of_kernel_ι_eq_zero f (hm.eq_zero_of_src _)
  have : Epi f := Abelian.epi_of_cokernel_π_eq_zero f (hn.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi f

/-- A coherent module on a locally Noetherian scheme is reflexive exactly when each of
its stalks at closed points is reflexive. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isReflexive_iff_forall_closed_stalk
    [IsLocallyNoetherian X] (M : X.Modules) [M.IsFinitePresentation] :
    M.IsReflexive ↔ ∀ x ∈ closedPoints X, Module.IsReflexive (X.presheaf.stalk x)
      (M.presheaf.stalk x) := by
  have := M.isFinitePresentation_dual
  have := (sheafDual M).isFinitePresentation_dual
  refine ⟨fun h x _ => M.isReflexive_iff_forall_stalk.mp h x, fun h => ⟨?_⟩⟩
  exact (doubleDualMap M).isIso_of_bijective_closed_stalk fun x hx =>
    (M.bijective_doubleDualMap_stalkₗ_iff x).mpr (h x hx)

end

end TauCeti
