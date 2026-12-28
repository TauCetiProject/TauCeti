/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.SmoothSingular.Area
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.IntegralComparison

/-!
# Closed forms with prescribed periods

Let `M` be a Hausdorff `σ`-compact smooth manifold modelled on a finite-dimensional real model
with corners. A closed `p`-form `φ` has periods `⟨[φ], c⟩` on the integral singular homology
classes `c ∈ H_p(M; ℤ)` (`TauCeti.closedFormHomologyPeriod`). This file proves de Rham's theorem in
the form of prescribed periods: **every homomorphism `H_p(M; ℤ) → ℝ` is the period map of a closed
`p`-form** (`TauCeti.exists_closedFormHomologyPeriod_eq`), in every degree. In degree one this is
`TauCeti.deRhamCohomology.homologyPeriod_surjective`, proved there through the universal cover.

**The proof.** By the smoothing theorem it suffices to prescribe the periods on the integral
smooth singular homology `H_p^∞(M; ℤ)` (`TauCeti.exists_smoothHomologyPeriodHom_eq`). Since `ℝ`
is divisible, hence an injective abelian group, a homomorphism `f : H_p^∞(M; ℤ) → ℝ` extends from
the cycles to an integral cochain `a` vanishing on boundaries. The real cochain `b` with the same
values on smooth simplices is a cocycle of `Hom(C_*^∞(M; ℝ), ℝ)`
(`TauCeti.exists_cocycle_iCycles_comp_eq`). By the de Rham theorem integration
is onto the cohomology of these cochains (`TauCeti.deRhamCohomology.bijective_integration`), so
the integration cochain of some closed form `φ` differs from `b` by a coboundary `d η`. Read back
on integral chains, the integration cochain of `φ` is `a` plus the coboundary of the integral
cochain with the values of `η`, which vanishes on cycles, so the periods of `φ` are `f`.

**Periods determine the class.** Conversely a closed form of positive degree all of whose periods
vanish is exact (`TauCeti.mem_exactForms_iff_closedFormHomologyPeriod_eq_zero`): its integration
cochain vanishes on integral cycles, so, `ℝ` being injective, it is a coboundary. In degree one this
is `TauCeti.mem_exactForms_one_iff_homologyPeriodHom_eq_zero`, stated there for periods along loops.
So the periods of a wedge product of closed forms of positive degrees depend only on the periods of
the factors (`TauCeti.closedFormHomologyPeriod_wedge_congr`).
In degree two, read through the integrals `TauCeti.areaHom` over classes of `H₂(M; ℤ)`, a closed
two-form is exact exactly when all these integrals vanish
(`TauCeti.mem_exactForms_iff_areaHom_eq_zero`).

**Spanning periods.** Consequently the period maps of closed `p`-forms span the real vector space
of homomorphisms `H_p(M; ℤ) → ℝ` (`TauCeti.span_range_closedFormHomologyPeriod`). When `H_p(M; ℤ)`
is finitely generated, as for a compact manifold, this is the hypothesis under which finitely many
of these periods have injective real extension `ℝ ⊗ H_p(M; ℤ) → ℝⁿ`
(`TauCeti.exists_finset_liftBaseChange_pi_injective`), and under which bounds on all periods leave
only finitely many integral classes, torsion included (`TauCeti.finite_setOf_forall_abs_apply_le`).
This is the comparison behind Gromov's finiteness of the classes of pseudoholomorphic curves of
bounded area.

## Main results

* `TauCeti.exists_smoothHomologyPeriodHom_eq`: every homomorphism `H_p^∞(M; ℤ) → ℝ` is the period
  map of a closed form on integral smooth singular homology.
* `TauCeti.exists_closedForm_integrationCochain_iCycles_eq`: a real cochain on integral smooth
  singular chains vanishing on boundaries agrees on cycles with the integration cochain of a closed
  form.
* `TauCeti.mem_exactForms_of_integrationCochain_eq_d_comp`: a closed form whose integration
  cochain on integral smooth singular chains is a real coboundary is exact.
* `TauCeti.exists_closedFormHomologyPeriod_eq`: every homomorphism `H_p(M; ℤ) → ℝ` is the period
  map of a closed form.
* `TauCeti.mem_exactForms_iff_closedFormHomologyPeriod_eq_zero`: a closed form of positive degree is
  exact exactly when its period map vanishes.
* `TauCeti.closedFormHomologyPeriod_wedge_congr`: the periods of a wedge product of closed forms
  of positive degrees depend only on the periods of the factors.
* `TauCeti.mem_exactForms_iff_areaHom_eq_zero`: a closed two-form is exact exactly when its
  integrals over all classes of `H₂(M; ℤ)` vanish.
* `TauCeti.span_range_closedFormHomologyPeriod`: the period maps of closed forms span the real
  homomorphisms `H_p(M; ℤ) → ℝ`.

## References

* G. de Rham, *Sur l'analysis situs des variétés à n dimensions*, J. Math. Pures Appl. 10
  (1931), 115–200.
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 18.
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] {p : ℕ}

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- If the integration cocycle of a closed form `φ` and a real cocycle `b` of the smooth singular
cochains have the same class, they differ by a coboundary `d ≫ η`. -/
private theorem exists_integrationCochain_sub_eq_d_comp (φ : closedForms I M p)
    {b : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X p ⟶
      ModuleCat.of ℝ ℝ}
    (hb : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d
      ((ComplexShape.up ℕ).next p) p ≫ b = 0)
    (hc : deRhamCohomology.integration I M p (deRhamCohomology.mk I p φ) =
      ChainComplex.homologyClassOfComp ℝ (ModuleCat.of ℝ ℝ) b hb (𝟙 _)) :
    ∃ η : ((smoothSingularSubcomplex I M : SSet).chainComplex
        (ModuleCat.of ℝ ℝ)).X ((ComplexShape.up ℕ).prev p) ⟶ ModuleCat.of ℝ ℝ,
      integrationCochain (R := ℝ) (φ.val : RoughForm I M ℝ p) - b =
        ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d p
          ((ComplexShape.up ℕ).prev p) ≫ η := by
  let L := ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
    ℝ (ModuleCat.of ℝ ℝ)
  have hzero : L.homologyπ p (integrationCocycle I M p φ -
      ChainComplex.cocycleOfComp ℝ (ModuleCat.of ℝ ℝ) b hb (𝟙 _)) = 0 := by
    rw [map_sub, ← deRhamCohomology.integration_mk, hc, ChainComplex.homologyClassOfComp_eq b hb
      (𝟙 _) _ (ChainComplex.iCycles_cocycleOfComp b hb (𝟙 _)), sub_self]
  obtain ⟨η, hη⟩ := (L.moduleCat_homologyπ_eq_zero_iff rfl _).1 hzero
  -- Name `η` with its morphism type, so that composites with it can be rewritten.
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : ((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).X ((ComplexShape.up ℕ).prev p) ⟶ ModuleCat.of ℝ ℝ, η₀ = η := ⟨η, rfl⟩
  refine ⟨η₀, ?_⟩
  have := congrArg (L.iCycles p) hη
  rw [L.moduleCat_iCycles_toCycles_apply, map_sub, iCycles_integrationCocycle,
    ChainComplex.iCycles_cocycleOfComp, Category.comp_id,
    ChainComplex.linearYonedaObj_d_apply] at this
  rw [hη₀]
  exact this.symm

/-- **Closed forms with prescribed periods on smooth singular homology.** Every homomorphism
`g : H_p^∞(M; ℤ) → ℝ` from the integral smooth singular homology of `M` is the period map of a
closed `p`-form `φ`: `∫_z φ = g [z]` for every integral smooth singular cycle `z`. -/
theorem exists_smoothHomologyPeriodHom_eq
    (g : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homology p →+ ℝ) :
    ∃ φ : closedForms I M p,
      (smoothHomologyPeriodHom (φ.val : RoughForm I M ℝ p)).toAddMonoidHom = g := by
  -- Work with `g` as a morphism of modules `f` out of the homology object.
  obtain ⟨f, hf⟩ : ∃ f : ((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℤ ℤ)).homology p ⟶ ModuleCat.of ℤ ℝ, ∀ x, f x = g x :=
    ⟨ModuleCat.ofHom (intLinearMapAddEquivAddMonoidHom.symm g),
      intLinearMapAddEquivAddMonoidHom_symm_apply_apply g⟩
  have : Injective (ModuleCat.of ℤ ℝ) := by
    have := (Module.Baer.of_isDivisibleBy ℝ).injective
    exact Module.injective_object_of_injective_module ℤ ℝ
  obtain ⟨b, hb, hbf⟩ :=
    exists_cocycle_iCycles_comp_eq ℝ (smoothSingularSubcomplex I M : SSet) ℝ p f
  -- By the de Rham theorem, the class of `b` is that of the integration cocycle of a form `φ`, so
  -- the integration cochain of `φ` differs from `b` by a coboundary `d ≫ η`.
  obtain ⟨c, hc⟩ := (deRhamCohomology.bijective_integration I M p).2
    (ChainComplex.homologyClassOfComp ℝ (ModuleCat.of ℝ ℝ) b hb (𝟙 _))
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I p c
  refine ⟨φ, ?_⟩
  obtain ⟨η, hη⟩ := exists_integrationCochain_sub_eq_d_comp φ hb hc
  -- Read on integral chains, the integration cochain of `φ` is that of `b` plus a coboundary.
  have hz := congrArg (fun x ↦
    (cochainValuesEquiv ℤ (ModuleCat.of ℤ ℝ) (smoothSingularSubcomplex I M : SSet) p).symm
      (cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) (smoothSingularSubcomplex I M : SSet) p x)) hη
  simp only [map_sub, cochainValuesEquiv_symm_cochainValuesEquiv_integrationCochain] at hz
  -- The integral coefficient object `ModuleCat.of ℤ (ModuleCat.of ℝ ℝ)` of the transport lemma is
  -- `ModuleCat.of ℤ ℝ` by definition, so it is chained with `trans` rather than rewritten.
  replace hz := hz.trans (cochainValuesEquiv_symm_cochainValuesEquiv_d_comp ℝ (ModuleCat.of ℝ ℝ)
    (smoothSingularSubcomplex I M : SSet) p _ η)
  -- On integral cycles the coboundary vanishes, and the values of `b` give `f`.
  refine HomologicalComplex.moduleCat_addMonoidHom_ext_homologyπ fun z ↦ ?_
  rw [LinearMap.toAddMonoidHom_coe, ← hf, smoothHomologyPeriodHom_homologyπ
    (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property),
    eq_add_of_sub_eq hz]
  simpa [HomologicalComplex.moduleCat_d_iCycles_apply] using ConcreteCategory.congr_hom hbf z

/-- **Closed forms with prescribed periods, on cochains.** A real cochain `g` on the integral smooth
singular `p`-chains of `M` that vanishes on boundaries agrees on cycles with the integration cochain
of a closed `p`-form. -/
theorem exists_closedForm_integrationCochain_iCycles_eq
    (g : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).X p ⟶
      ModuleCat.of ℤ ℝ)
    (hg : ∀ c, g.hom (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).d
      (p + 1) p c) = 0) :
    ∃ φ : closedForms I M p, ∀ z,
      (integrationCochain (R := ℤ) (φ.val : RoughForm I M ℝ p)).hom
          (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).iCycles p z) =
        g.hom (((smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℤ ℤ)).iCycles p z) := by
  -- The values of `g` on cycles descend to smooth singular homology.
  let π := (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ
    p).hom.toAddMonoidHom
  have hπ : Function.Surjective π := HomologicalComplex.moduleCat_homologyπ_surjective _ p
  let g₀ := g.hom.toAddMonoidHom.comp (((smoothSingularSubcomplex I M : SSet).chainComplex
    (ModuleCat.of ℤ ℤ)).iCycles p).hom.toAddMonoidHom
  have hker : π.ker ≤ g₀.ker := fun z hz ↦ by
    obtain ⟨c, rfl⟩ := (HomologicalComplex.moduleCat_homologyπ_eq_zero_iff _
      (ChainComplex.prev ℕ p) z).1 hz
    rw [AddMonoidHom.mem_ker]
    simpa [g₀, HomologicalComplex.moduleCat_iCycles_toCycles_apply] using hg c
  obtain ⟨φ, hφ⟩ := exists_smoothHomologyPeriodHom_eq (π.liftOfSurjective hπ ⟨g₀, hker⟩)
  refine ⟨φ, fun z ↦ ?_⟩
  have h := DFunLike.congr_fun hφ (π z)
  rw [AddMonoidHom.liftOfRightInverse_comp_apply π _ (Function.rightInverse_surjInv hπ)] at h
  simp only [LinearMap.toAddMonoidHom_coe, π] at h
  rwa [smoothHomologyPeriodHom_homologyπ (φ.val.isSmoothForm.of_le (by simp))
    ((mem_closedForms I _).mp φ.property)] at h

/-- **Exactness from integral chains.** A closed `(p + 1)`-form whose integration cochain on the
integral smooth singular chains of `M` is the coboundary `T ∘ ∂` of a real cochain `T` is exact. -/
theorem mem_exactForms_of_integrationCochain_eq_d_comp (φ : closedForms I M (p + 1))
    (T : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).X p ⟶
      ModuleCat.of ℤ ℝ)
    (h : integrationCochain (R := ℤ) (φ.val : RoughForm I M ℝ (p + 1)) =
      ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).d (p + 1) p ≫ T) :
    φ.val ∈ exactForms I M (p + 1) := by
  let K := (smoothSingularSubcomplex I M : SSet)
  -- The real cochain on real chains with the simplex values of `T`.
  let Tℝ : ((K.chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).X p :=
    (cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) K p).symm
      (cochainValuesEquiv ℤ (ModuleCat.of ℤ ℝ) K p T)
  have hℝ : integrationCochain (R := ℝ) (φ.val : RoughForm I M ℝ (p + 1)) =
      (K.chainComplex (ModuleCat.of ℝ ℝ)).d (p + 1) p ≫ Tℝ := by
    apply ((cochainValuesEquiv ℤ (ModuleCat.of ℤ ℝ) K (p + 1)).symm.injective.comp
      (cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) K (p + 1)).injective)
    simp only [Function.comp_apply]
    rw [cochainValuesEquiv_symm_cochainValuesEquiv_integrationCochain, h]
    refine Eq.trans ?_ (cochainValuesEquiv_symm_cochainValuesEquiv_d_comp ℝ (ModuleCat.of ℝ ℝ) K
      (p + 1) p Tℝ).symm
    simp only [Tℝ, K, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  rw [← deRhamCohomology.mk_eq_zero_iff]
  apply (deRhamCohomology.bijective_integration I M (p + 1)).1
  rw [map_zero, deRhamCohomology.integration_mk,
    HomologicalComplex.moduleCat_homologyπ_eq_zero_iff _ (CochainComplex.prev_nat_succ p)]
  refine ⟨Tℝ, HomologicalComplex.moduleCat_iCycles_injective _ _ ?_⟩
  rw [ChainComplex.linearYonedaObj_iCycles_toCycles_apply, iCycles_integrationCocycle, hℝ]

/-- **De Rham's theorem on periods.** On a Hausdorff `σ`-compact smooth manifold `M` modelled on a
finite-dimensional real model with corners, every homomorphism `g : H_p(M; ℤ) → ℝ` is the period
map of a closed `p`-form `φ`: `⟨[φ], c⟩ = g c` for every integral singular homology class `c`. -/
theorem exists_closedFormHomologyPeriod_eq
    (g : ((singularChains ℤ).obj (TopCat.of M)).homology p →+ ℝ) :
    ∃ φ : closedForms I M p, closedFormHomologyPeriod φ = g := by
  obtain ⟨φ, hφ⟩ := exists_smoothHomologyPeriodHom_eq (I := I) (M := M) (p := p)
    (g.comp (smoothSingularHomologyIso I M (ModuleCat.of ℤ ℤ) p).hom.hom.toAddMonoidHom)
  refine ⟨φ, AddMonoidHom.ext fun c ↦ ?_⟩
  rw [closedFormHomologyPeriod_apply]
  exact (DFunLike.congr_fun hφ _).trans
    (congrArg g ((smoothSingularHomologyIso I M (ModuleCat.of ℤ ℤ) p).inv_hom_id_apply c))

/-- **The periods of a closed form determine its de Rham class.** A closed `(p + 1)`-form is exact
exactly when all its periods on `H_{p+1}(M; ℤ)` vanish. -/
theorem mem_exactForms_iff_closedFormHomologyPeriod_eq_zero (φ : closedForms I M (p + 1)) :
    φ.val ∈ exactForms I M (p + 1) ↔ closedFormHomologyPeriod φ = 0 := by
  refine ⟨closedFormHomologyPeriod_eq_zero_of_mem_exactForms φ, fun h ↦ ?_⟩
  let K := (smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)
  let d := (K.d (p + 1) p).hom.toAddMonoidHom
  let c := (integrationCochain (R := ℤ) (φ.val : RoughForm I M ℝ (p + 1))).hom.toAddMonoidHom
  -- The integration cochain vanishes on integral cycles.
  have hc : d.ker ≤ c.ker := fun x hx ↦ by
    have hz := closedFormHomologyPeriod_homologyMap_ι_homologyπ φ
      (K.cyclesMk x p (ChainComplex.next_nat_succ p) hx)
    rw [h] at hz
    exact (congrArg c (K.i_cyclesMk x p _ hx)).symm.trans hz.symm
  -- `ℝ` is an injective abelian group, so the cochain factors through the boundary map.
  obtain ⟨T, hT⟩ := (Module.Baer.of_isDivisibleBy ℝ).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift d) (QuotientAddGroup.kerLift_injective d)
    (QuotientAddGroup.lift d.ker c hc)
  refine mem_exactForms_of_integrationCochain_eq_d_comp φ
    (ModuleCat.ofHom (intLinearMapAddEquivAddMonoidHom.symm T)) ?_
  ext x
  exact (DFunLike.congr_fun hT (x : _ ⧸ d.ker)).symm.trans
    (intLinearMapAddEquivAddMonoidHom_symm_apply_apply T _).symm

/-- **The periods of a wedge product depend only on the periods of the factors.** If the closed
`(p + 1)`-forms `φ` and `φ'` have the same periods, and so do the closed `(q + 1)`-forms `θ` and
`θ'`, then `φ ∧ θ` and `φ' ∧ θ'` have the same periods: the factors differ by exact forms
(`TauCeti.mem_exactForms_iff_closedFormHomologyPeriod_eq_zero`), and so do the wedge products. -/
theorem closedFormHomologyPeriod_wedge_congr {q : ℕ} {φ φ' : closedForms I M (p + 1)}
    {θ θ' : closedForms I M (q + 1)}
    (hφ : closedFormHomologyPeriod φ = closedFormHomologyPeriod φ')
    (hθ : closedFormHomologyPeriod θ = closedFormHomologyPeriod θ') :
    closedFormHomologyPeriod (⟨SmoothForm.wedge φ.val θ.val,
        SmoothForm.wedge_mem_closedForms φ.property θ.property⟩ :
          closedForms I M (p + 1 + (q + 1))) =
      closedFormHomologyPeriod (⟨SmoothForm.wedge φ'.val θ'.val,
        SmoothForm.wedge_mem_closedForms φ'.property θ'.property⟩ :
          closedForms I M (p + 1 + (q + 1))) := by
  have h₁ := (mem_exactForms_iff_closedFormHomologyPeriod_eq_zero (φ - φ')).2
    (by rw [closedFormHomologyPeriod_sub, hφ, sub_self])
  have h₂ := (mem_exactForms_iff_closedFormHomologyPeriod_eq_zero (θ - θ')).2
    (by rw [closedFormHomologyPeriod_sub, hθ, sub_self])
  rw [← sub_eq_zero, ← closedFormHomologyPeriod_sub]
  refine closedFormHomologyPeriod_eq_zero_of_mem_exactForms _ ?_
  have h := add_mem (SmoothForm.wedge_mem_exactForms_of_left_mem h₁ θ.property)
    (SmoothForm.wedge_mem_exactForms_of_right_mem φ'.property h₂)
  convert h using 1
  simp only [Submodule.coe_sub, map_sub, LinearMap.sub_apply]
  abel

/-- **A closed two-form is exact exactly when its integrals over `H₂(M; ℤ)` vanish.** The integral
`TauCeti.areaHom` is minus the period read with `ULift ℤ` coefficients, so this is
`TauCeti.mem_exactForms_iff_closedFormHomologyPeriod_eq_zero` in degree two. -/
theorem mem_exactForms_iff_areaHom_eq_zero (σ : closedForms I M 2) :
    σ.val ∈ exactForms I M 2 ↔ areaHom σ = 0 := by
  rw [mem_exactForms_iff_closedFormHomologyPeriod_eq_zero]
  refine ⟨fun h ↦ AddMonoidHom.ext fun z ↦ ?_, fun h ↦ AddMonoidHom.ext fun c ↦ ?_⟩
  · exact (areaHom_apply σ z).trans ((congrArg Neg.neg (DFunLike.congr_fun h _)).trans neg_zero)
  · obtain ⟨z, rfl⟩ := (uliftIntHomologyIso (TopCat.of M) 2).toLinearEquiv.surjective c
    exact neg_eq_zero.1 ((areaHom_apply σ z).symm.trans (DFunLike.congr_fun h z))

/-- The periods of closed `p`-forms span the real homomorphisms `H_p(M; ℤ) → ℝ`; indeed every such
homomorphism is a period map (`TauCeti.exists_closedFormHomologyPeriod_eq`). -/
theorem span_range_closedFormHomologyPeriod :
    Submodule.span ℝ (Set.range fun φ : closedForms I M p ↦ closedFormHomologyPeriod φ) = ⊤ :=
  Submodule.eq_top_iff'.2 fun g ↦ Submodule.subset_span (exists_closedFormHomologyPeriod_eq g)

end TauCeti
