/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange

/-!
# Canonical base change for cohomology

The canonical map extends cohomological pullback along any base ring map. It is natural
in the coefficients and compatible with connecting maps, and agrees in degree zero with
extension of scalars of the pullback of global sections.

## Main results

* `TauCeti.AlgebraicGeometry.cohomologyBaseChange`: the canonical map
  `R' ⊗_R Hⁿ(X, M) →ₗ[R'] Hⁿ(Y, g^* M)`, characterized by `cohomologyBaseChange_tmul`.
* `TauCeti.AlgebraicGeometry.range_cohomologyBaseChange`: its image is the `R'`-span of the
  pullbacks of cohomology classes.
* `TauCeti.AlgebraicGeometry.cohomologyMapBaseLinear_comp_cohomologyBaseChange` and
  `TauCeti.AlgebraicGeometry.cohomologyδBaseLinear_comp_cohomologyBaseChange`: its naturality and
  compatibility with connecting maps.
* `TauCeti.AlgebraicGeometry.cohomologyBaseChange_zero_eq_sectionsPullbackExtend`: in degree zero
  the canonical map agrees with the scalar extension of pulling back global sections, and
  `TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend`
  gives its bijectivity when that extension is an isomorphism.
* `TauCeti.AlgebraicGeometry.globalSectionsBaseChangeLinearEquiv` and
  `TauCeti.AlgebraicGeometry.isBaseChange_pullbackSections_of_bijective`: a bijective degree-zero
  comparison identifies pullback of global sections with scalar extension.
* `TauCeti.AlgebraicGeometry.pullbackSections_ne_zero_of_functional`: injectivity of the canonical
  degree-zero comparison preserves nonvanishing of a section on which a linear functional takes
  value one, after base change to a nontrivial ring.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3 (flat base change).
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH), flat base change.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry TensorProduct Module Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry


variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

include H in
/-- The pullback map on cohomology along the base change `g` is `R`-linear, for the action of `R`
on the target through `algebraMap R R'`. -/
private lemma cohomologyPullback_base_smul (M : X.Modules) (n : ℕ) (r : R)
    (x : Cohomology M n) :
    g.cohomologyPullback M n (r • x) = algebraMap R R' r • g.cohomologyPullback M n x := by
  rw [base_smul_cohomology, base_smul_cohomology, g.cohomologyPullback_smul,
    appTop_baseRingToGlobalSections_of_isPullback H]

/-- The canonical base change map `R' ⊗_R Hⁿ(X, M) →ₗ[R'] Hⁿ(Y, g^* M)` for the base change
`Y = X ×_R R'` along a ring map `R → R'`: the `R'`-linear extension of the pullback map on
cohomology. It is an isomorphism when `R → R'` is flat, `M` is quasi-coherent and `X` is
quasi-compact and quasi-separated (`bijective_cohomologyBaseChange`). -/
def cohomologyBaseChange (M : X.Modules) (n : ℕ) :
    R' ⊗[R] Cohomology M n →ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n :=
  letI : Module R (Cohomology ((Scheme.Modules.pullback g).obj M) n) :=
    Module.compHom _ (algebraMap R R')
  haveI : IsScalarTower R R' (Cohomology ((Scheme.Modules.pullback g).obj M) n) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.liftBaseChange R'
    { toFun := g.cohomologyPullback M n
      map_add' := map_add _
      map_smul' := cohomologyPullback_base_smul H M n }

/-- The canonical base change map sends `r' ⊗ x` to `r'` times the pullback of `x`. -/
@[simp]
lemma cohomologyBaseChange_tmul (M : X.Modules) (n : ℕ) (r' : R') (x : Cohomology M n) :
    cohomologyBaseChange H M n (r' ⊗ₜ x) = r' • g.cohomologyPullback M n x :=
  (rfl)

/-- The image of the base change map is the `R'`-span of the pullbacks of cohomology classes. In
particular, the base change map is surjective exactly when these pullbacks span
`Hⁿ(Y, g^* M)` over `R'`; no hypothesis on `R → R'` or on `M` is needed. -/
theorem range_cohomologyBaseChange (M : X.Modules) (n : ℕ) :
    LinearMap.range (cohomologyBaseChange H M n) =
      Submodule.span R' (Set.range (g.cohomologyPullback M n)) :=
  letI : Module R (Cohomology ((Scheme.Modules.pullback g).obj M) n) :=
    Module.compHom _ (algebraMap R R')
  haveI : IsScalarTower R R' (Cohomology ((Scheme.Modules.pullback g).obj M) n) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.range_liftBaseChange R' _

/-- The canonical base change map is natural in the coefficient sheaf. -/
theorem cohomologyMapBaseLinear_comp_cohomologyBaseChange {M N : X.Modules} (α : M ⟶ N) (n : ℕ) :
    (cohomologyMapBaseLinear R' Y ((Scheme.Modules.pullback g).map α) n).comp
        (cohomologyBaseChange H M n) =
      (cohomologyBaseChange H N n).comp ((cohomologyMapBaseLinear R X α n).baseChange R') := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r' x =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      cohomologyBaseChange_tmul, cohomologyBaseChange_tmul, LinearMap.map_smul]
    congr 1
    rw [cohomologyMapBaseLinear_apply, cohomologyMapBaseLinear_apply, cohomologyFunctor_map,
      cohomologyFunctor_map]
    exact (g.cohomologyPullback_cohomologyMap α n x).symm

/-- The canonical base change map commutes with the connecting maps of a short exact sequence whose
pullback is short exact. -/
theorem cohomologyδBaseLinear_comp_cohomologyBaseChange {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (hS' : (S.map (Scheme.Modules.pullback g)).ShortExact) (n : ℕ) :
    (cohomologyδBaseLinear R' Y hS' n (n + 1) rfl).comp (cohomologyBaseChange H S.X₃ n) =
      (cohomologyBaseChange H S.X₁ (n + 1)).comp
        ((cohomologyδBaseLinear R X hS n (n + 1) rfl).baseChange R') := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r' x =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      cohomologyBaseChange_tmul, cohomologyBaseChange_tmul, LinearMap.map_smul]
    congr 1
    rw [cohomologyδBaseLinear_apply, cohomologyδBaseLinear_apply]
    exact (g.cohomologyPullback_cohomologyδ hS hS' rfl x).symm

/-- In degree zero, the base change map is the component at `⊤` of `sectionsPullbackExtend`, the
extension of scalars of pulling back global sections, transported along the identifications of
degree-zero cohomology with global sections (`Scheme.Modules.cohomologyZeroBaseLinearEquiv`
followed by `Scheme.Modules.globalSectionsLinearEquivSectionsBaseTop`). No hypothesis on `R → R'`
or on `M` is needed. -/
theorem cohomologyBaseChange_zero_eq_sectionsPullbackExtend (M : X.Modules) :
    cohomologyBaseChange H M 0 =
      ((cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M)).trans
          (globalSectionsLinearEquivSectionsBaseTop R' _)).symm.toLinearMap ∘ₗ
        ((sectionsPullbackExtend H.toCommSq M).app (op ⊤)).hom ∘ₗ
          (ModuleCat.extendScalarsAlgebraMapIso _).inv.hom ∘ₗ
            (((cohomologyZeroBaseLinearEquiv R X M).trans
              (globalSectionsLinearEquivSectionsBaseTop R M)).baseChange R R' _ _).toLinearMap := by
  let : Module R (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let A := (sectionsPullbackExtend H.toCommSq M).app (op ⊤)
  let eX :=
    (cohomologyZeroBaseLinearEquiv R X M).trans (globalSectionsLinearEquivSectionsBaseTop R M)
  have hX (x : Cohomology M 0) : eX x = cohomologyZeroEquiv M x := by
    simp only [eX, LinearEquiv.trans_apply, cohomologyZeroBaseLinearEquiv_apply]
    exact globalSectionsLinearEquivSectionsBaseTop_apply R _ _
  -- An `R'`-linear map out of `R' ⊗[R] H⁰(X, M)` is determined by its values on unit tensors.
  refine (LinearMap.liftBaseChangeEquiv R').symm.injective (LinearMap.ext fun x ↦ ?_)
  rw [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.liftBaseChangeEquiv_symm_apply,
    cohomologyBaseChange_tmul, one_smul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.eq_symm_apply]
  -- Evaluate both sides on the unit tensor `1 ⊗ x`: each is the pullback of the section of `x`.
  have h₁ : A ((ModuleCat.extendScalarsAlgebraMapIso _).inv (1 ⊗ₜ eX x)) =
      g.pullbackSections M ⊤ (cohomologyZeroEquiv M x) := by
    rw [hX]
    exact (congrArg A (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ 1 _)).trans
      ((congrArg A (ModuleCat.ExtendScalars.oneTmul_apply _ _ _)).symm.trans
        (sectionsPullbackExtend_app_oneTmul H.toCommSq M (op ⊤) _))
  have h₂ : ((cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M)).trans
      (globalSectionsLinearEquivSectionsBaseTop R' _)) (g.cohomologyPullback M 0 x) =
        g.pullbackSections M ⊤ (cohomologyZeroEquiv M x) := by
    rw [LinearEquiv.trans_apply, globalSectionsLinearEquivSectionsBaseTop_apply,
      g.cohomologyZeroBaseLinearEquiv_cohomologyPullback (R := R),
      cohomologyZeroBaseLinearEquiv_apply]
  exact h₂.trans h₁.symm

/-- In degree zero, the base change map is bijective as soon as pulling back global sections,
extended to `R' ⊗_R Γ(X, M)`, is an isomorphism onto `Γ(Y, g^* M)`. -/
theorem bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend (M : X.Modules)
    [IsIso ((sectionsPullbackExtend H.toCommSq M).app (op ⊤))] :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  have h₁ := ConcreteCategory.bijective_of_isIso ((sectionsPullbackExtend H.toCommSq M).app (op ⊤))
  have h₂ := ConcreteCategory.bijective_of_isIso
    (ModuleCat.extendScalarsAlgebraMapIso (S := R') (((sectionsBasePresheafFunctor R).obj M).obj
      (op ⊤))).inv
  rw [cohomologyBaseChange_zero_eq_sectionsPullbackExtend]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.bijective _).comp (h₁.comp (h₂.comp (LinearEquiv.bijective _)))

section GlobalSections

variable (M : X.Modules)

/-- The canonical comparison on global sections when the degree-zero cohomology map is
bijective. -/
def globalSectionsBaseChangeLinearEquiv (h : Function.Bijective (cohomologyBaseChange H M 0)) :
    R' ⊗[R] Γ(M, ⊤) ≃ₗ[R'] Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
  ((cohomologyZeroBaseLinearEquiv R X M).symm.baseChange R R' _ _).trans
    ((LinearEquiv.ofBijective _ h).trans
      (cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M)))

/-- The comparison multiplies the pullback of a section by the scalar in a pure tensor.
The scalar action uses the carrier over `⊤`, definitionally the inverse image of `⊤`. -/
@[simp]
theorem globalSectionsBaseChangeLinearEquiv_tmul
    (h : Function.Bijective (cohomologyBaseChange H M 0)) (a : R') (s : Γ(M, ⊤)) :
    globalSectionsBaseChangeLinearEquiv H M h (a ⊗ₜ[R] s) =
      HSMul.hSMul (β := Γ((Scheme.Modules.pullback g).obj M, ⊤))
        a (g.pullbackSections M ⊤ s) := by
  obtain ⟨x, rfl⟩ := (cohomologyZeroBaseLinearEquiv R X M).surjective s
  simp only [globalSectionsBaseChangeLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply,
    LinearEquiv.ofBijective_apply, cohomologyBaseChange_tmul, LinearEquiv.map_smul,
    g.cohomologyZeroBaseLinearEquiv_cohomologyPullback (R := R)]

/-- The comparison sends a unit tensor to the pullback of its section. -/
theorem globalSectionsBaseChangeLinearEquiv_one_tmul
    (h : Function.Bijective (cohomologyBaseChange H M 0)) (s : Γ(M, ⊤)) :
    globalSectionsBaseChangeLinearEquiv H M h ((1 : R') ⊗ₜ[R] s) =
      g.pullbackSections M ⊤ s :=
  (globalSectionsBaseChangeLinearEquiv_tmul H M h 1 s).trans (one_smul R' _)

/-- The inverse comparison sends a pulled-back section to its unit tensor. -/
@[simp↓]
theorem globalSectionsBaseChangeLinearEquiv_symm_pullbackSections
    (h : Function.Bijective (cohomologyBaseChange H M 0)) (s : Γ(M, ⊤)) :
    (globalSectionsBaseChangeLinearEquiv H M h).symm (g.pullbackSections M ⊤ s) =
      (1 : R') ⊗ₜ[R] s := by
  exact (congrArg (globalSectionsBaseChangeLinearEquiv H M h).symm
    (globalSectionsBaseChangeLinearEquiv_one_tmul H M h s).symm).trans
      ((globalSectionsBaseChangeLinearEquiv H M h).symm_apply_apply _)

/-- Pullback of global sections is scalar extension when the canonical degree-zero
cohomology comparison is bijective. The scalar towers determine the actions on sections. -/
theorem isBaseChange_pullbackSections_of_bijective
    (h : Function.Bijective (cohomologyBaseChange H M 0)) :
    letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    letI : Algebra R' Γ(Y, g ⁻¹ᵁ ⊤) :=
      ((Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
    ∀ [Module R Γ(M, ⊤)] [Module R' Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤)]
      [Module R Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤)]
      [IsScalarTower R Γ(X, ⊤) Γ(M, ⊤)]
      [IsScalarTower R' Γ(Y, g ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤)]
      [IsScalarTower R R' Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤)],
      IsBaseChange R' (g.pullbackSectionsBaseLinear M ⊤ H.toCommSq) := by
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : Algebra R' Γ(Y, g ⁻¹ᵁ ⊤) :=
    ((Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  intro sourceModule targetModule _ _ _ _
  have hSource : sourceModule = globalSectionsBaseModule R X M :=
    Module.ext' _ _ fun r s ↦ (IsScalarTower.algebraMap_smul Γ(X, ⊤) r s).symm.trans
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r s).symm
  -- The inverse image of the top open is definitionally top, so the same action is available.
  have hTarget : targetModule = globalSectionsBaseModule R' Y ((Scheme.Modules.pullback g).obj M) :=
    Module.ext' _ _ fun a s ↦ (IsScalarTower.algebraMap_smul Γ(Y, g ⁻¹ᵁ ⊤) a s).symm.trans
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R' Y _ a s).symm
  subst sourceModule
  subst targetModule
  let : Module R' Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
    globalSectionsBaseModule R' Y ((Scheme.Modules.pullback g).obj M)
  refine IsBaseChange.of_equiv (globalSectionsBaseChangeLinearEquiv H M h) ?_
  intro s
  exact (globalSectionsBaseChangeLinearEquiv_one_tmul H M h s).trans
    (g.pullbackSectionsBaseLinear_apply M ⊤ H.toCommSq s).symm

/-- A section admitting a functional taking value one stays nonzero after base change
to a nontrivial ring whenever the canonical degree-zero comparison is injective. -/
theorem pullbackSections_ne_zero_of_functional [Nontrivial R']
    (h : Function.Injective (cohomologyBaseChange H M 0)) (s : Γ(M, ⊤))
    (φ : Γ(M, ⊤) →ₗ[R] R) (hs : φ s = 1) : g.pullbackSections M ⊤ s ≠ 0 := by
  intro hzero
  obtain ⟨x, rfl⟩ := (cohomologyZeroBaseLinearEquiv R X M).surjective s
  have htensor : (1 : R') ⊗ₜ[R] x = 0 := by
    apply h
    apply (cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M)).injective
    rw [cohomologyBaseChange_tmul, one_smul,
      g.cohomologyZeroBaseLinearEquiv_cohomologyPullback (R := R),
      map_zero (cohomologyBaseChange H M 0),
      map_zero (cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M))]
    exact hzero
  let ψ := (((Algebra.linearMap R R').comp φ).comp
    (cohomologyZeroBaseLinearEquiv R X M).toLinearMap).liftBaseChange R'
  exact one_ne_zero (α := R') (by
    simpa only [ψ, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Algebra.linearMap_apply, hs, map_one, one_smul, map_zero] using congrArg ψ htensor)

end GlobalSections

/-- In degree zero, if the base change map is surjective, then so is pulling back global
sections, extended to `R' ⊗_R Γ(X, M)`, onto `Γ(Y, g^* M)`. -/
theorem epi_sectionsPullbackExtend_app_top_of_surjective_cohomologyBaseChange_zero
    (M : X.Modules) (h : Function.Surjective (cohomologyBaseChange H M 0)) :
    Epi ((sectionsPullbackExtend H.toCommSq M).app (op ⊤)) := by
  rw [cohomologyBaseChange_zero_eq_sectionsPullbackExtend] at h
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] at h
  refine (ModuleCat.epi_iff_surjective _).2 fun y ↦ ?_
  obtain ⟨x, hx⟩ := (EquivLike.comp_surjective _ _).1 h y
  exact ⟨_, hx⟩


end TauCeti.AlgebraicGeometry
