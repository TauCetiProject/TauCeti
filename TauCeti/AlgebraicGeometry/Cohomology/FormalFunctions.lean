/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.ModuleSections
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.AlgebraicGeometry.AdicThickeningSystem.InfinitesimalFiberSections
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Injectivity of the degree-zero formal functions comparison

For a scheme over an affine base, an ideal of the base defines a tower of infinitesimal fibres.
The canonical map from the adic completion of global sections of a module to the compatible
sections on these fibres is `Scheme.Modules.completedSectionsToFormalSections`. It is injective
for coherent modules on a proper scheme over a Noetherian affine base.

The separation argument on a locally Noetherian scheme uses Krull intersection at points of the
closed subscheme. Every point that specializes to one of these points has zero germ as well.
The proof for a proper scheme applies this separation after flat base change to the completed
base ring.

## References

* [Stacks, Theorem 30.20.5](https://stacks.math.columbia.edu/tag/02OC) for the comparison map.
* [Stacks, Lemma 52.28.2](https://stacks.math.columbia.edu/tag/0EL2) for the stalkwise use of
  Krull intersection. The argument extends the section detection for functions in
  `TauCeti.AlgebraicGeometry.AdicThickeningSystem.GlobalSections` to module sections.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.CompactCoefficients

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- If every point of a locally Noetherian scheme specializes into the support of an ideal
sheaf, restriction to the thickenings of that support detects global sections of any
quasi-coherent module of finite type. -/
theorem toFormalSections_injective {X : Scheme.{u}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ y ∈ I.support, x ⤳ y) :
    Function.Injective (M.toFormalSections I) := by
  apply (injective_iff_map_eq_zero (M.toFormalSections I)).mpr
  intro s hs
  have hgerm (y : X) (hy : y ∈ I.support) : M.presheaf.germ ⊤ y (Opens.mem_top y) s = 0 := by
    have hproper := (I.mem_support_iff_stalkIdeal_ne_top y).mp hy
    rw [← Submodule.mem_bot (R := X.presheaf.stalk y),
      ← (I.stalkIdeal y).iInf_pow_smul_eq_bot_of_isLocalRing hproper,
      Submodule.mem_iInf]
    intro n
    cases n with
    | zero => simp
    | succ n =>
      let i := formalCompletion.toScheme X I n
      have hres : i.pullbackSections M ⊤ s = 0 := by
        have h := congrArg (fun t : M.formalSections I ↦ t.val n) hs
        have hzero : (0 : M.formalSections I).val n = 0 := rfl
        rw [coe_toFormalSections_apply, hzero] at h
        exact (i.pullbackSectionsLE_top M s).symm.trans h
      let η := (pullbackPushforwardAdjunction i).unit.app M
      have hker := i.ker_stalkₗ_unit_app_of_isClosedImmersion M y
      rw [formalCompletion.ker_toScheme, IdealSheafData.stalkIdeal_pow] at hker
      rw [← hker, LinearMap.mem_ker]
      have hη : η.app ⊤ s = 0 := (i.pullbackSections_apply M ⊤ s).symm.trans hres
      exact (Hom.stalkₗ_germ (M := M) η ⊤ y (Opens.mem_top y) s).trans
        ((congrArg _ hη).trans (map_zero _))
  refine TopCat.Presheaf.section_ext (F := (SheafOfModules.toSheaf _).obj M) ⊤ s 0 fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := hI x
  -- Use the underlying presheaf to transport the vanishing germ along specialization.
  change M.presheaf.germ ⊤ x hx s = M.presheaf.germ ⊤ x hx 0
  rw [← M.presheaf.germ_stalkSpecializes (Opens.mem_top y) hxy]
  simp only [ConcreteCategory.comp_apply, map_zero, hgerm y hy]

open IdealSheafData in
/-- For a closed, locally finite-type morphism to a Noetherian affine base, restriction to the
infinitesimal fibres of an ideal in the Jacobson radical detects global sections of a
quasi-coherent module of finite type. -/
theorem toFormalSections_injective_of_isClosedMap {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] (hf : IsClosedMap f)
    (J : Ideal R) (hJ : J ≤ Ring.jacobson R) :
    Function.Injective (M.toFormalSections ((ofIdealSpec J).comap f)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  apply M.toFormalSections_injective
  intro x
  obtain ⟨y, hxy, hy⟩ := hf.exists_specializes_le_asIdeal hJ x
  refine ⟨y, ?_, hxy⟩
  rw [support_comap]
  exact (mem_support_ofIdealSpec_iff (R := .of R) J (f y)).mpr hy

section Comparison

open IdealSheafData

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) (J : Ideal R)

local notation "pX" => (X ↘ Spec (CommRingCat.of R))
local notation "K" => comap (ofIdealSpec J) pX
local notation "ι" => formalCompletion.toScheme X K

private theorem appTop_baseRingToGlobalSections_eq_zero (n : ℕ) {r : R}
    (hr : r ∈ J ^ (n + 1)) :
    (ι n).appTop (baseRingToGlobalSections R X r) = 0 := by
  let q : (AdicThickeningSystem.spf J).X n ⟶ Spec (.of R) :=
    (AdicThickeningSystem.spfToSpec J).app n
  let g : (X.formalCompletion K).X n ⟶ (AdicThickeningSystem.spf J).X n :=
    ((pX).infinitesimalFiberToSpec J).app n
  have h : ι n ≫ pX = g ≫ q := ((pX).isPullback_infinitesimalFiberToSpec J n).w
  have hq : q.appTop ((Scheme.ΓSpecIso (.of R)).inv r) = 0 := by
    dsimp only [q]
    rw [AdicThickeningSystem.spfToSpec_app]
    have hn := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))))) r
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.ofHom_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero] at hn
    exact hn.symm
  rw [baseRingToGlobalSections_apply, ← CommRingCat.comp_apply, ← Hom.comp_appTop,
    h, Hom.comp_appTop, CommRingCat.comp_apply, hq, map_zero]

/-- Restriction of global sections to the `n`-th infinitesimal fibre factors through their
quotient by the corresponding power of the base ideal. -/
private noncomputable def infinitesimalFiberSectionsQuotientMap (n : ℕ) :
    (Γ(M, ⊤) ⧸ (J ^ (n + 1) • ⊤ : Submodule R Γ(M, ⊤))) →+
      (M.formalSectionsTower K).obj n := by
  let g := ι n
  let ρ : R →+* Γ((X.formalCompletion K).X n, ⊤) :=
    g.appTop.hom.comp (baseRingToGlobalSections R X)
  let N := Γ((pullback g).obj M, ⊤)
  letI : Module R N := Module.compHom N ρ
  let p := g.pullbackSections M ⊤
  let pₗ : Γ(M, ⊤) →ₗ[R] N :=
    { toFun := p
      map_add' := map_add p
      map_smul' r x := by
        exact (congrArg p (base_smul_globalSections R X M r x)).trans
          (p.map_smulₛₗ _ x) }
  refine ((J ^ (n + 1) • ⊤ : Submodule R Γ(M, ⊤)).liftQ pₗ ?_).toAddMonoidHom
  intro s hs
  refine Submodule.smul_induction_on hs (fun r hr x _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [LinearMap.mem_ker, LinearMap.map_smul]
    -- The `R`-action on the fibre is restriction of scalars along `ρ`.
    change ρ r • pₗ x = 0
    rw [RingHom.comp_apply, appTop_baseRingToGlobalSections_eq_zero J n hr, zero_smul]
  · exact Submodule.add_mem _ hx hy

@[simp]
private theorem infinitesimalFiberSectionsQuotientMap_mk (n : ℕ) (s : Γ(M, ⊤)) :
    infinitesimalFiberSectionsQuotientMap M J n (Submodule.Quotient.mk s) =
      (M.toFormalSections K s).val n := by
  rw [coe_toFormalSections_apply, Hom.pullbackSectionsLE_top]
  rfl

private noncomputable def completedSectionsToFormalSectionsComponent (n : ℕ) :
    AdicCompletion J Γ(M, ⊤) →+ (M.formalSectionsTower K).obj n where
  toFun x := infinitesimalFiberSectionsQuotientMap M J n (x.val (n + 1))
  map_zero' := by rw [AdicCompletion.val_zero_apply, map_zero]
  map_add' x y := by rw [AdicCompletion.val_add_apply, map_add]

private theorem infinitesimalFiberSectionsQuotientMap_compatible (n : ℕ)
    (x : AdicCompletion J Γ(M, ⊤)) :
    (M.formalSectionsTower K).map n
      (infinitesimalFiberSectionsQuotientMap M J (n + 1) (x.val (n + 2))) =
        infinitesimalFiberSectionsQuotientMap M J n (x.val (n + 1)) := by
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 2))
  have hn := AdicCompletion.transitionMap_comp_eval_apply (I := J) (M := Γ(M, ⊤))
    (Nat.le_succ (n + 1)) x
  rw [← hs] at hn
  have hn' : Submodule.Quotient.mk s = x.val (n + 1) := hn
  rw [← hn', ← hs, infinitesimalFiberSectionsQuotientMap_mk,
    infinitesimalFiberSectionsQuotientMap_mk]
  exact (M.formalSectionsTower K).mem_lim.mp (M.toFormalSections K s).property n

/-- The canonical degree-zero comparison from the adic completion of global sections
to compatible sections on the infinitesimal fibres. Its `n`-th component reduces
a completed section modulo `J ^ (n + 1)` and restricts the result to the fibre. -/
noncomputable def completedSectionsToFormalSections :
    AdicCompletion J Γ(M, ⊤) →+ M.formalSections K := by
  let T := M.formalSectionsTower K
  let P := AdicCompletion J Γ(M, ⊤)
  exact @Tower.limLift T P inferInstance (completedSectionsToFormalSectionsComponent M J)
    (infinitesimalFiberSectionsQuotientMap_compatible M J)

/-- If a global section represents a completed section modulo `J ^ (n + 1)`, their
images on the `n`-th infinitesimal fibre agree. -/
theorem completedSectionsToFormalSections_apply_of_eval_eq (x : AdicCompletion J Γ(M, ⊤))
    (n : ℕ) (s : Γ(M, ⊤)) (hs : AdicCompletion.eval J Γ(M, ⊤) (n + 1) x =
      Submodule.Quotient.mk s) :
    (M.completedSectionsToFormalSections J x).val n = (M.toFormalSections K s).val n := by
  let T := M.formalSectionsTower K
  let P := AdicCompletion J Γ(M, ⊤)
  have h : (M.completedSectionsToFormalSections J x).val n =
      completedSectionsToFormalSectionsComponent M J n x :=
    @Tower.coe_limLift_apply T P inferInstance (completedSectionsToFormalSectionsComponent M J)
      (infinitesimalFiberSectionsQuotientMap_compatible M J) x n
  exact h.trans ((congrArg (infinitesimalFiberSectionsQuotientMap M J n) hs).trans
    (infinitesimalFiberSectionsQuotientMap_mk M J n s))

/-- The comparison sends an ambient section to its compatible restrictions. -/
@[simp]
theorem completedSectionsToFormalSections_of (s : Γ(M, ⊤)) :
    M.completedSectionsToFormalSections J (AdicCompletion.of J Γ(M, ⊤) s) =
      M.toFormalSections K s :=
  Tower.lim_ext _ fun n ↦ M.completedSectionsToFormalSections_apply_of_eval_eq J _ n s
    (AdicCompletion.eval_of J Γ(M, ⊤) (n + 1) s)

section NoetherianBase

variable [IsNoetherianRing R]

local notation "Rhat" => AdicCompletion J R
local notation "fhat" => Spec.algebraMap R Rhat
local notation "Yhat" => Limits.pullback pX fhat
local notation "g" => Limits.pullback.fst pX fhat
local notation "pY" => Limits.pullback.snd pX fhat
local notation "Jhat" => J.map (algebraMap R Rhat)

private theorem pullbackSections_zero_on_thickening {X Y : Scheme.{u}} (M : X.Modules)
    (a : Y ⟶ X) (I : X.IdealSheafData) (L : Y.IdealSheafData) (hL : I.comap a ≤ L)
    (n : ℕ) (s : Γ(M, ⊤))
    (hs : (formalCompletion.toScheme X I n).pullbackSections M ⊤ s = 0) :
    (formalCompletion.toScheme Y L n).pullbackSections
      ((pullback a).obj M) ⊤ (a.pullbackSections M ⊤ s) = 0 := by
  let iX := formalCompletion.toScheme X I n
  let iY := formalCompletion.toScheme Y L n
  let m := (formalCompletion.map a hL).app n
  have hw : m ≫ iX = iY ≫ a := formalCompletion.map_app_toScheme a hL n
  have hz := bigSectionsRestrictLE_pullbackSectionsLE M m hw ⊤ ⊤ ⊤
    iX.preimage_top.ge m.preimage_top.ge (iY ≫ a).preimage_top.ge s
  have hs' : iX.pullbackSectionsLE M ⊤ ⊤ iX.preimage_top.ge s = 0 :=
    (iX.pullbackSectionsLE_top M s).trans hs
  rw [hs', bigSectionsRestrictLE_apply, map_zero, map_zero] at hz
  have hz' : (iY ≫ a).pullbackSections M ⊤ s = 0 :=
    (Hom.pullbackSectionsLE_top _ M s).symm.trans hz.symm
  let α := (((pullbackComp iY a).inv.app M).app ((iY ≫ a) ⁻¹ᵁ ⊤)).hom
  exact (a.pullbackSections_comp M ⊤ iY s).symm.trans
    ((congrArg (fun t : Γ((pullback (iY ≫ a)).obj M, (iY ≫ a) ⁻¹ᵁ ⊤) ↦
      α t) hz').trans (map_zero α))

private theorem pullbackSections_completedSection_eq_of_eval_eq
    {Y : Scheme.{u}} [Y.Over (Spec (.of Rhat))] (N : Y.Modules)
    (e : AdicCompletion J Γ(M, ⊤) ≃ₗ[Rhat] Γ(N, ⊤)) (n : ℕ)
    (x : AdicCompletion J Γ(M, ⊤)) (s : Γ(M, ⊤))
    (hs : Submodule.Quotient.mk s = AdicCompletion.eval J Γ(M, ⊤) (n + 1) x) :
    let iY := formalCompletion.toScheme Y ((ofIdealSpec Jhat).comap (Y ↘ Spec (.of Rhat))) n
    iY.pullbackSections N ⊤ (e x) =
      iY.pullbackSections N ⊤ (e (AdicCompletion.of J Γ(M, ⊤) s)) := by
  dsimp only
  let L := (ofIdealSpec Jhat).comap (Y ↘ Spec (.of Rhat))
  let iY := formalCompletion.toScheme Y L n
  have hm : x - AdicCompletion.of J Γ(M, ⊤) s ∈
      J ^ (n + 1) • (⊤ : Submodule R (AdicCompletion J Γ(M, ⊤))) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval J.fg_of_isNoetherianRing, LinearMap.mem_ker,
      map_sub, AdicCompletion.eval_of, Submodule.mkQ_apply, ← hs, sub_self]
  suffices h : iY.pullbackSections N ⊤ (e (x - AdicCompletion.of J Γ(M, ⊤) s)) = 0 by
    refine sub_eq_zero.mp (((congrArg (iY.pullbackSections N ⊤) (e.map_sub _ _)).trans
      ((iY.pullbackSections N ⊤).map_sub (e x) (e (AdicCompletion.of J Γ(M, ⊤) s)))).symm.trans h)
  refine Submodule.smul_induction_on hm (fun r hr t _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [← algebraMap_smul Rhat r t, LinearEquiv.map_smul, base_smul_globalSections,
      LinearMap.map_smulₛₗ]
    have hr' : algebraMap R Rhat r ∈ Jhat ^ (n + 1) := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hr
    have h0 := appTop_baseRingToGlobalSections_eq_zero (X := Y) Jhat n hr'
    have hsmul := congrArg (fun a : Γ((Y.formalCompletion L).X n, iY ⁻¹ᵁ ⊤) ↦
      a • iY.pullbackSections N ⊤ (e t)) h0
    exact hsmul.trans (zero_smul Γ((Y.formalCompletion L).X n, iY ⁻¹ᵁ ⊤) _)
  · rw [map_add, map_add, ha, hb, add_zero]

/-- The degree-zero comparison for a proper scheme over a Noetherian affine base is
injective. Flat base change to the completed base identifies the source with the global
sections of the pulled-back module. -/
theorem completedSectionsToFormalSections_injective
    [IsProper pX] [M.IsFinitePresentation] :
    Function.Injective (M.completedSectionsToFormalSections J) := by
  -- Identify completed sections with sections over the completed base.
  let : (Yhat).Over (Spec (.of Rhat)) := ⟨pY⟩
  let N := (pullback g).obj M
  have : N.IsFinitePresentation := isFinitePresentation_pullback g M
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace pX
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated pX
  have : Module.Finite R Γ(M, ⊤) :=
    have := finite_cohomology_of_isProper R M 0
    Module.Finite.of_surjective _ (cohomologyZeroBaseLinearEquiv R X M).surjective
  have H : IsPullback g (Yhat ↘ Spec (.of Rhat)) pX fhat :=
    IsPullback.of_hasPullback _ _
  let eX := cohomologyZeroBaseLinearEquiv R X M
  let eY := cohomologyZeroBaseLinearEquiv Rhat Yhat N
  let e : AdicCompletion J Γ(M, ⊤) ≃ₗ[Rhat] Γ(N, ⊤) :=
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian J Γ(M, ⊤)).symm.trans
      ((eX.symm.baseChange R Rhat _ _).trans
        ((linearEquivTensorCohomologyZeroPullback H M).trans eY))
  have he (s : Γ(M, ⊤)) :
      e (AdicCompletion.of J Γ(M, ⊤) s) = (g).pullbackSections M ⊤ s := by
    dsimp only [e, LinearEquiv.trans_apply]
    rw [AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_symm_of, LinearEquiv.baseChange_tmul]
    exact (cohomologyZeroBaseLinearEquiv_apply Rhat Yhat N _).trans <|
      (linearEquivTensorCohomologyZeroPullback_one_tmul H M (eX.symm s)).trans <|
        congrArg ((g).pullbackSections M ⊤)
          ((cohomologyZeroBaseLinearEquiv_apply R X M _).symm.trans (eX.apply_symm_apply s))
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ e.injective ?_
  rw [map_zero]
  have : IsAdicComplete Jhat Rhat := AdicCompletion.isAdicComplete_self J J.fg_of_isNoetherianRing
  apply (N.toFormalSections_injective_of_isClosedMap pY (pY).isClosedMap Jhat
    (IsAdicComplete.le_jacobson Jhat))
  apply Tower.lim_ext _
  intro n
  -- At each level an ambient representative of the completed section suffices.
  rw [coe_toFormalSections_apply, map_zero, Hom.pullbackSectionsLE_top]
  obtain ⟨s, hs⟩ :=
    Submodule.Quotient.mk_surjective _ (AdicCompletion.eval J Γ(M, ⊤) (n + 1) x)
  have hz := M.completedSectionsToFormalSections_apply_of_eval_eq J x n s hs.symm
  rw [hx, AddSubgroup.coe_zero, Pi.zero_apply, coe_toFormalSections_apply,
    Hom.pullbackSectionsLE_top] at hz
  let iY := formalCompletion.toScheme Yhat ((ofIdealSpec Jhat).comap pY) n
  have hL : (K).comap g ≤ (ofIdealSpec Jhat).comap pY := by
    rw [← comap_comp, Limits.pullback.condition, comap_comp, comap_ofIdealSpec]
    exact le_rfl
  have hc : iY.pullbackSections N ⊤ ((g).pullbackSections M ⊤ s) = 0 :=
    pullbackSections_zero_on_thickening M g _ _ hL n s hz.symm
  exact (pullbackSections_completedSection_eq_of_eval_eq M J N e n x s hs).trans
    ((congrArg (iY.pullbackSections N ⊤) (he s)).trans hc)

end NoetherianBase

end Comparison

end AlgebraicGeometry.Scheme.Modules
