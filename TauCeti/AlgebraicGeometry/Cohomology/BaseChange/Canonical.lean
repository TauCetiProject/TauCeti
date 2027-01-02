/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Canonical base change for cohomology

For any commuting square over `Spec R' ⟶ Spec R`, `cohomologyBaseChange` extends pullback
to `R' ⊗_R Hⁿ(X, M) →ₗ[R'] Hⁿ(Y, g^* M)`.
It is natural, commutes with connecting maps, and in degree zero agrees with scalar extension
of pullback on global sections. If it is surjective in degree `n` and `R → R'` is surjective, every
class in `Hⁿ(Y, g^* M)` lifts to `Hⁿ(X, M)`
(`surjective_cohomologyPullback_of_surjective_cohomologyBaseChange`), and for `n = 0` every global
section of `g^* M` lifts to `M`
(`surjective_pullbackSections_of_surjective_cohomologyBaseChange_zero`). Whether it is bijective
depends only on the isomorphism class of `M` (`bijective_cohomologyBaseChange_of_iso`). In
degree zero it is surjective onto a one-dimensional target over a field as soon as some global
section has nonzero pullback
(`CommSq.surjective_cohomologyBaseChange_zero_of_pullbackSections_ne_zero_of_finrank_eq_one`),
and in general if and only if the pullbacks of global sections span `Γ(Y, g^* M)` over `R'`
(`CommSq.surjective_cohomologyBaseChange_zero_iff_span`).
On an open `U`, `cohomologyOnBaseChange` extends pullback to
`R' ⊗_R Hⁿ(U, M) →ₗ[R'] Hⁿ(g⁻¹ U, g^* M)`. These maps commute with restriction and the
Mayer-Vietoris connecting maps. On the top open this recovers the whole-scheme map via
`cohomologyOnTopBaseLinearEquiv_comp_cohomologyOnBaseChange`.

If one global section spans, its pullback spans after surjective degree-zero base change.

`surjectiveOnSectionsAfterAffineBaseChange_of_surjective_cohomologyBaseChange_zero`
transports surjectivity of restriction via degree-zero base change, without properness or
finite projectivity. Only the restricted family must be a pullback.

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
  (H : CommSq g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

/-- The canonical map `R' ⊗_R Hⁿ(X, M) →ₗ[R'] Hⁿ(Y, g^* M)` extends pullback along `g`
in any commuting square over `Spec R' ⟶ Spec R`. It is an isomorphism when the square is
cartesian, `R → R'` is flat, `M` is quasi-coherent and `X` is quasi-compact and quasi-separated
(`bijective_cohomologyBaseChange`). -/
def cohomologyBaseChange (M : X.Modules) (n : ℕ) :
    R' ⊗[R] Cohomology M n →ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n :=
  letI : Module R (Cohomology ((Scheme.Modules.pullback g).obj M) n) :=
    Module.compHom _ (algebraMap R R')
  haveI : IsScalarTower R R' (Cohomology ((Scheme.Modules.pullback g).obj M) n) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.liftBaseChange R'
    { toFun := g.cohomologyPullback M n
      map_add' := map_add _
      map_smul' := g.cohomologyPullback_base_smul H.w M n }

/-- The canonical base change map sends `r' ⊗ x` to `r'` times the pullback of `x`. -/
@[simp]
lemma cohomologyBaseChange_tmul (M : X.Modules) (n : ℕ) (r' : R') (x : Cohomology M n) :
    cohomologyBaseChange H M n (r' ⊗ₜ x) = r' • g.cohomologyPullback M n x := (rfl)

/-- Precomposing a scalar extension projection with an isomorphism over the new base preserves
bijectivity of the cohomology comparison. -/
theorem bijective_cohomologyBaseChange_of_isIso_of_bijective (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    {A B C : Scheme.{u}} [A.Over (Spec (.of R))] [B.Over (Spec (.of S))] [C.Over (Spec (.of S))]
    (e : C ⟶ B) [IsIso e] [e.IsOver (Spec (.of S))]
    {a : B ⟶ A} {b : C ⟶ A} (h : e ≫ a = b)
    (H : CommSq a (B ↘ Spec (.of S)) (A ↘ Spec (.of R)) (Spec.algebraMap R S))
    (K : CommSq b (C ↘ Spec (.of S)) (A ↘ Spec (.of R)) (Spec.algebraMap R S))
    (F : A.Modules) (q : ℕ) (ha : Function.Bijective (cohomologyBaseChange H F q)) :
    Function.Bijective (cohomologyBaseChange K F q) := by
  subst b
  let G := (Scheme.Modules.pullback a).obj F
  let L := e.cohomologyPullbackBaseLinear S G q
  have hL_apply (x : Cohomology G q) : L x = e.cohomologyPullback G q x :=
    e.cohomologyPullbackBaseLinear_apply S G q x
  have hL : Function.Bijective L := by
    rw [funext hL_apply]
    exact e.cohomologyPullback_bijective_of_isIso G q
  let D := cohomologyBaseLinearEquivOfIso S ((pullbackComp e a).app F) q
  have hD_apply (x : Cohomology ((Scheme.Modules.pullback e).obj G) q) :
      D x = cohomologyMap ((pullbackComp e a).hom.app F) q x :=
    (cohomologyBaseLinearEquivOfIso_apply S ((pullbackComp e a).app F) q x).trans
      (congrFun (coe_cohomologyMapBaseLinear S C ((pullbackComp e a).app F).hom q) x)
  have heq : cohomologyBaseChange K F q =
      D.toLinearMap.comp (L.comp (cohomologyBaseChange H F q)) := by
    apply LinearMap.ext_one_tmul
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      cohomologyBaseChange_tmul, cohomologyBaseChange_tmul, one_smul, one_smul, hL_apply]
    have hc := e.cohomologyPullback_comp_apply a F q x
    exact hc.symm.trans (hD_apply _).symm
  rw [heq, LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact D.bijective.comp (hL.comp ha)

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

/-- Bijectivity of the base change map on `Hⁿ` is unchanged when the coefficient sheaf is
replaced by an isomorphic one. -/
theorem bijective_cohomologyBaseChange_of_iso {M N : X.Modules} (e : M ≅ N) (n : ℕ)
    (h : Function.Bijective (cohomologyBaseChange H M n)) :
    Function.Bijective (cohomologyBaseChange H N n) := by
  set f := cohomologyBaseLinearEquivOfIso R e n
  set f' := cohomologyBaseLinearEquivOfIso R' ((Scheme.Modules.pullback g).mapIso e) n
  have hw : f'.toLinearMap ∘ₗ cohomologyBaseChange H M n =
      cohomologyBaseChange H N n ∘ₗ (f.baseChange R R' _ _).toLinearMap := by
    have h₁ : f.toLinearMap = cohomologyMapBaseLinear R X e.hom n :=
      LinearMap.ext fun x ↦ cohomologyBaseLinearEquivOfIso_apply R e n x
    have h₂ : f'.toLinearMap =
        cohomologyMapBaseLinear R' Y ((Scheme.Modules.pullback g).map e.hom) n :=
      LinearMap.ext fun x ↦ cohomologyBaseLinearEquivOfIso_apply R' _ n x
    rw [h₂, LinearEquiv.coe_baseChange, h₁]
    exact cohomologyMapBaseLinear_comp_cohomologyBaseChange H e.hom n
  exact (LinearEquiv.bijective_iff_of_comp_eq (f.baseChange R R' _ _) f' hw).mpr h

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
        ((sectionsPullbackExtend H M).app (op ⊤)).hom ∘ₗ
          (ModuleCat.extendScalarsAlgebraMapIso _).inv.hom ∘ₗ
            (((cohomologyZeroBaseLinearEquiv R X M).trans
              (globalSectionsLinearEquivSectionsBaseTop R M)).baseChange R R' _ _).toLinearMap := by
  let : Module R (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let A := (sectionsPullbackExtend H M).app (op ⊤)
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
        (sectionsPullbackExtend_app_oneTmul H M (op ⊤) _))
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
    [IsIso ((sectionsPullbackExtend H M).app (op ⊤))] :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  have h₁ := ConcreteCategory.bijective_of_isIso ((sectionsPullbackExtend H M).app (op ⊤))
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
      IsBaseChange R' (g.pullbackSectionsBaseLinear M ⊤ H) := by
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
    (g.pullbackSectionsBaseLinear_apply M ⊤ H s).symm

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
    Epi ((sectionsPullbackExtend H M).app (op ⊤)) := by
  rw [cohomologyBaseChange_zero_eq_sectionsPullbackExtend] at h
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] at h
  refine (ModuleCat.epi_iff_surjective _).2 fun y ↦ ?_
  obtain ⟨x, hx⟩ := (EquivLike.comp_surjective _ _).1 h y
  exact ⟨_, hx⟩

/-- If the degree-zero cohomology comparison is surjective, pulled-back global sections span
the global sections of the pulled-back sheaf over the receiving base ring. -/
theorem span_range_pullbackSections_of_surjective_cohomologyBaseChange_zero
    (M : X.Modules) (h : Function.Surjective (cohomologyBaseChange H M 0)) :
    letI := sectionsBaseModule R' ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
    Submodule.span R' (Set.range (g.pullbackSections M ⊤)) = ⊤ := by
  exact (range_sectionsPullbackExtend_app H M ⊤).symm.trans
    ((ModuleCat.epi_iff_range_eq_top _).mp
      (epi_sectionsPullbackExtend_app_top_of_surjective_cohomologyBaseChange_zero H M h))

/-- The degree-zero cohomology comparison is surjective if and only if the pulled-back global
sections span the global sections of the pulled-back sheaf over the receiving base ring. -/
theorem _root_.CategoryTheory.CommSq.surjective_cohomologyBaseChange_zero_iff_span (M : X.Modules) :
    Function.Surjective (cohomologyBaseChange H M 0) ↔
      Submodule.span R' (M := Γ((Scheme.Modules.pullback g).obj M, ⊤))
        (Set.range (g.pullbackSections M ⊤)) = ⊤ := by
  let N := (Scheme.Modules.pullback g).obj M
  -- The inverse image of the top open is definitionally top, so both actions of `R'` are defined.
  have hN : sectionsBaseModule R' N (g ⁻¹ᵁ ⊤) = globalSectionsBaseModule R' Y N := Module.ext' _ _
    fun a s ↦ (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R' Y N a s).symm
  refine ⟨fun h ↦ hN ▸ span_range_pullbackSections_of_surjective_cohomologyBaseChange_zero H M h,
    fun h ↦ LinearMap.range_eq_top.mp ?_⟩
  rw [range_cohomologyBaseChange, ← Submodule.map_eq_top_iff
    (e := cohomologyZeroBaseLinearEquiv R' Y N), ← Submodule.span_image_linearEquiv,
    ← Set.range_comp]
  exact (congrArg (Submodule.span R') ((congrArg Set.range (funext fun x ↦
    g.cohomologyZeroBaseLinearEquiv_cohomologyPullback (R := R) ..)).trans
      ((cohomologyZeroBaseLinearEquiv R X M).surjective.range_comp _))).trans h

/-- If `s` spans the global sections of `M` and degree-zero base change is surjective, every
global section of the pullback is a scalar multiple of the pullback of `s`. -/
theorem exists_eq_base_smul_pullbackSections_of_span_singleton_eq_top (M : X.Modules)
    (h : Function.Surjective (cohomologyBaseChange H M 0)) {s : Γ(M, ⊤)}
    (hs : Submodule.span R {s} = ⊤) (t : Γ((Scheme.Modules.pullback g).obj M, ⊤)) :
    ∃ a : R', t = HSMul.hSMul (β := Γ((Scheme.Modules.pullback g).obj M, ⊤))
      a (g.pullbackSections M ⊤ s) := by
  have hsmul (a : R') := base_smul_globalSections_eq_baseRingToStructurePresheaf_smul
    R' Y ((Scheme.Modules.pullback g).obj M) a (g.pullbackSections M ⊤ s)
  let := sectionsBaseModule R' ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
  have hspan : Submodule.span R' (Set.range (g.pullbackSections M ⊤)) ≤
      Submodule.span R' {g.pullbackSections M ⊤ s} := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span R {s} := hs ▸ Submodule.mem_top
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.mem_span_singleton.mpr
      ⟨algebraMap R R' r,
        ((pullbackSections_base_smul_of_commSq H M r s).trans (hsmul _)).symm⟩
  rw [span_range_pullbackSections_of_surjective_cohomologyBaseChange_zero H M h] at hspan
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan (x := t) Submodule.mem_top)
  exact ⟨a, ha.symm.trans (hsmul a).symm⟩

/-- **Classes lift along a surjective base change.** If `R → R'` is surjective and the base change
map on `Hⁿ` is surjective, then every class in `Hⁿ(Y, g^* M)` is the pullback of a class in
`Hⁿ(X, M)`. -/
theorem surjective_cohomologyPullback_of_surjective_cohomologyBaseChange (M : X.Modules) (n : ℕ)
    (hR : Function.Surjective (algebraMap R R'))
    (h : Function.Surjective (cohomologyBaseChange H M n)) :
    Function.Surjective (g.cohomologyPullback M n) := by
  intro y
  obtain ⟨x, hx⟩ := h y
  obtain ⟨w, rfl⟩ := TensorProduct.mk_surjective R (Cohomology M n) R' hR x
  refine ⟨w, ?_⟩
  simpa only [TensorProduct.mk_apply, cohomologyBaseChange_tmul, one_smul] using hx

/-- **Sections lift along a surjective base change.** If `R → R'` is surjective and the base
change map on `H⁰` is surjective, then every global section of `g^* M` is the pullback of a
global section of `M`. -/
theorem surjective_pullbackSections_of_surjective_cohomologyBaseChange_zero (M : X.Modules)
    (hR : Function.Surjective (algebraMap R R'))
    (h : Function.Surjective (cohomologyBaseChange H M 0)) :
    Function.Surjective (g.pullbackSections M ⊤) := by
  intro y
  obtain ⟨x, hx⟩ := surjective_cohomologyPullback_of_surjective_cohomologyBaseChange H M 0 hR h
    ((cohomologyZeroEquiv ((Scheme.Modules.pullback g).obj M)).symm y)
  refine ⟨cohomologyZeroEquiv M x, ?_⟩
  apply (cohomologyZeroEquiv ((Scheme.Modules.pullback g).obj M)).symm.injective
  rw [← g.cohomologyZeroEquiv_cohomologyPullback, AddEquiv.symm_apply_apply, hx]

/-- Under surjective zeroth cohomology base change, some global section has nonzero
pullback if the base-changed module has nontrivial zeroth cohomology. -/
theorem exists_pullbackSections_ne_zero_of_surjective_cohomologyBaseChange_zero
    (M : X.Modules)
    (h : Function.Surjective (cohomologyBaseChange H M 0))
    [Nontrivial (Cohomology ((Scheme.Modules.pullback g).obj M) 0)] :
    ∃ s : Γ(M, ⊤), g.pullbackSections M ⊤ s ≠ 0 := by
  by_contra! hn
  have hpb (x : Cohomology M 0) : g.cohomologyPullback M 0 x = 0 := by
    apply (cohomologyZeroEquiv _).injective
    rw [map_zero, g.cohomologyZeroEquiv_cohomologyPullback]
    exact hn (cohomologyZeroEquiv M x)
  have htop := LinearMap.range_eq_top.mpr h
  rw [range_cohomologyBaseChange] at htop
  have hbot : Submodule.span R' (Set.range (g.cohomologyPullback M 0)) = ⊥ :=
    Submodule.span_eq_bot.mpr (by rintro _ ⟨x, rfl⟩; exact hpb x)
  exact top_ne_bot (htop.symm.trans hbot)

section Opens

variable (M : X.Modules)

/-- The map `R' ⊗_R Hⁿ(U, M) →ₗ[R'] Hⁿ(g⁻¹ U, g^* M)` extends pullback on the cohomology of
`U` in any commuting square over `Spec R' ⟶ Spec R`. It is an isomorphism when the square is
cartesian, `R → R'` is flat, `M` is quasi-coherent and `U` is quasi-compact and quasi-separated
(`bijective_cohomologyOnBaseChange`). -/
def cohomologyOnBaseChange (n : ℕ) (U : X.Opens) :
    R' ⊗[R] cohomologyOn M n U →ₗ[R']
      cohomologyOn ((Scheme.Modules.pullback g).obj M) n (g ⁻¹ᵁ U) :=
  letI : Module R (cohomologyOn ((Scheme.Modules.pullback g).obj M) n (g ⁻¹ᵁ U)) :=
    Module.compHom _ (algebraMap R R')
  haveI : IsScalarTower R R' (cohomologyOn ((Scheme.Modules.pullback g).obj M) n (g ⁻¹ᵁ U)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.liftBaseChange R'
    { toFun := g.cohomologyOnPullback M n U
      map_add' := map_add _
      map_smul' := g.cohomologyOnPullback_base_smul H.w M n U }

/-- The base change map on an open sends `r' ⊗ x` to `r'` times the pullback of `x`. -/
@[simp]
lemma cohomologyOnBaseChange_tmul (n : ℕ) (U : X.Opens) (r' : R') (x : cohomologyOn M n U) :
    cohomologyOnBaseChange H M n U (r' ⊗ₜ x) = r' • g.cohomologyOnPullback M n U x :=
  (rfl)

/-- The base change maps on the cohomology of opens commute with restriction. -/
lemma cohomologyOnRes_cohomologyOnBaseChange_tmul (n : ℕ) {U V : X.Opens} (h : U ≤ V) (r' : R')
    (x : cohomologyOn M n V) :
    cohomologyOnRes ((Scheme.Modules.pullback g).obj M) n (g.preimage_mono h)
        (cohomologyOnBaseChange H M n V (r' ⊗ₜ x)) =
      cohomologyOnBaseChange H M n U (r' ⊗ₜ cohomologyOnRes M n h x) := by
  rw [cohomologyOnBaseChange_tmul, cohomologyOnBaseChange_tmul, base_smul_cohomologyOn,
    base_smul_cohomologyOn, ← cohomologyOnResLinear_apply, LinearMap.map_smul,
    cohomologyOnResLinear_apply]
  exact congrArg _
    (ConcreteCategory.congr_hom (g.cohomologyOnRes_comp_cohomologyOnPullback M n h) x).symm

/-- The base change maps on the cohomology of opens commute with the Mayer-Vietoris connecting
maps of `U ∪ V` and of `g⁻¹ U ∪ g⁻¹ V`. -/
lemma mayerVietorisδ_cohomologyOnBaseChange_tmul (U V : X.Opens) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (r' : R') (x : cohomologyOn M n₀ (U ⊓ V)) :
    mayerVietorisδ ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) n₀ n₁ h
        (cohomologyOnBaseChange H M n₀ (U ⊓ V) (r' ⊗ₜ x)) =
      cohomologyOnBaseChange H M n₁ (U ⊔ V) (r' ⊗ₜ mayerVietorisδ M U V n₀ n₁ h x) := by
  let N := (Scheme.Modules.pullback g).obj M
  -- `R'` acts on the cohomology of `Y` through global functions, which commute with `δ`.
  have hδ (y : cohomologyOn N n₀ (g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V)) :
      mayerVietorisδ N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) n₀ n₁ h (r' • y) =
        r' • mayerVietorisδ N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) n₀ n₁ h y := by
    rw [base_smul_cohomologyOn, base_smul_cohomologyOn, ← mayerVietorisδLinear_apply,
      LinearMap.map_smul, mayerVietorisδLinear_apply]
  exact (hδ _).trans
    (congrArg (r' • ·) (g.cohomologyOnPullback_mayerVietorisδ M U V n₀ n₁ h x).symm)

end Opens

/-- The top-open base change map agrees with the whole-scheme base change map under
extension of scalars of the terminal-open comparison. -/
lemma cohomologyOnTopBaseLinearEquiv_comp_cohomologyOnBaseChange (M : X.Modules) (n : ℕ) :
    (cohomologyOnTopBaseLinearEquiv ((Scheme.Modules.pullback g).obj M) R' n).toLinearMap ∘ₗ
        cohomologyOnBaseChange H M n ⊤ =
      cohomologyBaseChange H M n ∘ₗ
        ((cohomologyOnTopBaseLinearEquiv M R n).baseChange R R' _ _).toLinearMap := by
  let eX := cohomologyOnTopBaseLinearEquiv M R n
  let eY := cohomologyOnTopBaseLinearEquiv ((Scheme.Modules.pullback g).obj M) R' n
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r' x =>
    have ht : eY (g.cohomologyOnPullback M n ⊤ x) = g.cohomologyPullback M n (eX x) :=
      g.cohomologyOnTopBaseLinearEquiv_cohomologyOnPullback R R' M n x
    have hr : cohomologyBaseChange H M n ((eX.baseChange R R' _ _) (r' ⊗ₜ x)) =
        r' • g.cohomologyPullback M n (eX x) := by
      rw [LinearEquiv.baseChange_tmul, cohomologyBaseChange_tmul]
    -- Evaluate the composites as terms: rewriting through the two presentations of
    -- the preimage of the top open does not match at implicit transparency.
    exact ((congrArg eY (cohomologyOnBaseChange_tmul H M n ⊤ r' x)).trans
      ((eY.map_smul r' _).trans (congrArg (r' • ·) ht))).trans hr.symm
  | add z w hz hw =>
    simpa only [_root_.map_add] using congrArg₂ (· + ·) hz hw

/-- The top-open and whole-scheme cohomology base change maps are bijective together. -/
theorem _root_.CategoryTheory.CommSq.bijective_cohomologyOnBaseChange_top_iff
    (M : X.Modules) (n : ℕ) :
    Function.Bijective (cohomologyOnBaseChange H M n ⊤) ↔
      Function.Bijective (cohomologyBaseChange H M n) :=
  (LinearEquiv.bijective_iff_of_comp_eq
    ((cohomologyOnTopBaseLinearEquiv M R n).baseChange R R' _ _)
    (cohomologyOnTopBaseLinearEquiv ((Scheme.Modules.pullback g).obj M) R' n)
    (cohomologyOnTopBaseLinearEquiv_comp_cohomologyOnBaseChange H M n)).symm

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.CommSq

open TauCeti.AlgebraicGeometry

/-- **Surjectivity of base change onto a line of global sections.** Let `M` be a sheaf of modules
on a scheme `X` over a ring `R`, and let `Z` be a scheme over a field `K` with a morphism
`j : Z ⟶ X` over `Spec K ⟶ Spec R`. If `H⁰(Z, j^* M)` has dimension one over `K` and some global
section `t` of `M` has nonzero pullback to `Z`, then the base change map
`K ⊗_R H⁰(X, M) ⟶ H⁰(Z, j^* M)` is surjective: its target is the line spanned by the pullback of
`t`. -/
theorem surjective_cohomologyBaseChange_zero_of_pullbackSections_ne_zero_of_finrank_eq_one
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {K : Type u} [Field K] [Algebra R K] {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {j : Z ⟶ X}
    (H : CommSq j (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (M : X.Modules) {t : Γ(M, ⊤)} (ht : j.pullbackSections M ⊤ t ≠ 0)
    (h : finrank K (Cohomology ((Scheme.Modules.pullback j).obj M) 0) = 1) :
    Function.Surjective (cohomologyBaseChange H M 0) := by
  refine surjective_of_ne_zero_of_finrank_eq_one h fun hz ↦ ht ?_
  -- The base change map sends `1 ⊗ t` to the pullback of `t`.
  let x := (cohomologyZeroEquiv M).symm t
  have h₁ := (cohomologyBaseChange_tmul H M 0 1 x).symm.trans (LinearMap.congr_fun hz (1 ⊗ₜ x))
  rw [one_smul, LinearMap.zero_apply] at h₁
  have h₂ := congrArg (cohomologyZeroEquiv _) h₁
  rw [Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback, AddEquiv.apply_symm_apply,
    map_zero] at h₂
  exact h₂

end CategoryTheory.CommSq

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X D : Scheme.{u}} (i : D ⟶ X) (p : X ⟶ Spec (.of R))

/-- For each affine base change of the closed family, restriction of global sections of the
pullback of `M` to any compatible ambient scheme over the new base is surjective. The ambient
scheme need not itself be the base change of `X`. -/
def SurjectiveOnSectionsAfterAffineBaseChange (M : X.Modules) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] {Y V : Scheme.{u}}
    (q : V ⟶ Spec (.of A)) (r : Y ⟶ Spec (.of A)) (w : V ⟶ D) (k : V ⟶ Y) (b : Y ⟶ X),
    IsPullback w q (i ≫ p) (Spec.algebraMap R A) → w ≫ i = k ≫ b → k ≫ r = q →
      Function.Surjective (k.pullbackSections ((Scheme.Modules.pullback b).obj M) ⊤)

/-- Introduce or eliminate surjectivity of restriction on arbitrary affine tests. -/
theorem surjectiveOnSectionsAfterAffineBaseChange_iff (M : X.Modules) :
    SurjectiveOnSectionsAfterAffineBaseChange i p M ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A] {Y V : Scheme.{u}}
        (q : V ⟶ Spec (.of A)) (r : Y ⟶ Spec (.of A)) (w : V ⟶ D) (k : V ⟶ Y) (b : Y ⟶ X),
        IsPullback w q (i ≫ p) (Spec.algebraMap R A) → w ≫ i = k ≫ b → k ≫ r = q →
          Function.Surjective (k.pullbackSections ((Scheme.Modules.pullback b).obj M) ⊤) :=
  Iff.rfl

variable {i p} in
/-- An affine base change of the family in a compatible ambient square has surjective
restriction of sections. -/
theorem SurjectiveOnSectionsAfterAffineBaseChange.surjective_pullbackSections {M : X.Modules}
    (h : SurjectiveOnSectionsAfterAffineBaseChange i p M) (A : Type u) [CommRing A] [Algebra R A]
    {Y V : Scheme.{u}}
    {q : V ⟶ Spec (.of A)} {r : Y ⟶ Spec (.of A)} {w : V ⟶ D} {k : V ⟶ Y} {b : Y ⟶ X}
    (H : IsPullback w q (i ≫ p) (Spec.algebraMap R A)) (hcomm : w ≫ i = k ≫ b) (hkq : k ≫ r = q) :
    Function.Surjective (k.pullbackSections ((Scheme.Modules.pullback b).obj M) ⊤) :=
  h A q r w k b H hcomm hkq

/-- Surjectivity of restriction and of the degree-zero comparison on every affine base change
suffice for surjectivity of restriction in any compatible ambient family. -/
theorem surjectiveOnSectionsAfterAffineBaseChange_of_surjective_cohomologyBaseChange_zero
    (M : X.Modules)
    (hs : Function.Surjective (i.pullbackSections M ⊤))
    (hb : letI : D.Over (Spec (.of R)) := ⟨i ≫ p⟩
      ∀ (A : Type u) [CommRing A] [Algebra R A] {V : Scheme.{u}} [V.Over (Spec (.of A))]
        {w : V ⟶ D}
        (H : IsPullback w (V ↘ Spec (.of A)) (i ≫ p) (Spec.algebraMap R A)),
        Function.Surjective
          (cohomologyBaseChange H.toCommSq ((Scheme.Modules.pullback i).obj M) 0)) :
    SurjectiveOnSectionsAfterAffineBaseChange i p M := by
  intro A _ _ Y V q r w k b H h hkq
  let : D.Over (Spec (.of R)) := ⟨i ≫ p⟩
  let : V.Over (Spec (.of A)) := ⟨q⟩
  let : Y.Over (Spec (.of A)) := ⟨r⟩
  let N := (Scheme.Modules.pullback i).obj M
  have hspan := (H.toCommSq.surjective_cohomologyBaseChange_zero_iff_span N).mp (hb A H)
  let sq : CommSq w k i b := ⟨h⟩
  let e := (pullbackCompIsoOfCommSq sq).app M
  have : k.IsOver (Spec (.of A)) := ⟨hkq⟩
  let kLinear := k.pullbackGlobalSectionsBaseLinear A ((Scheme.Modules.pullback b).obj M)
  let f : Γ(N, ⊤) → Γ((Scheme.Modules.pullback w).obj N, ⊤) := w.pullbackSections N ⊤
  let g : Γ((Scheme.Modules.pullback w).obj N, ⊤) →
      Γ((Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback b).obj M), ⊤) := e.hom.app ⊤
  have he : Submodule.span A (Set.range (g ∘ f)) = ⊤ :=
    (congrArg (Submodule.span A) (Set.range_comp g f)).trans
      ((e.hom.span_image_app_top_eq_top_iff (K := A) (Set.range f)).mpr hspan)
  have hk : ⇑kLinear = ⇑(k.pullbackSections ((Scheme.Modules.pullback b).obj M) ⊤) :=
    funext (k.pullbackGlobalSectionsBaseLinear_apply A ((Scheme.Modules.pullback b).obj M))
  refine (congrArg Function.Surjective hk).mp ?_
  refine kLinear.surjective_of_span_range_eq_top he fun s ↦ ?_
  obtain ⟨a, rfl⟩ := hs s
  let t := b.pullbackSections M ⊤ a
  exact ⟨t, (congrFun hk t).trans (pullbackCompIsoOfCommSq_hom_app_pullbackSections sq M a).symm⟩

end TauCeti.AlgebraicGeometry
