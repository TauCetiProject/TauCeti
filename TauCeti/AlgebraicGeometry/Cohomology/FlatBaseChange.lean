/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.AlgebraicGeometry.Scheme.Induction

/-!
# The flat base change map on cohomology is an isomorphism

Let `X` be a scheme over a commutative ring `R`, let `R → R'` be a ring map and let
`Y = X ×_R R'` be the base change, given as a pullback square `H` with projection `g : Y ⟶ X`. For
a sheaf of modules `M` on `X`, the comparison
`cohomologyBaseChange H M n : R' ⊗[R] Cohomology M n →ₗ[R'] Cohomology ((pullback g).obj M) n`
and its version on opens, `cohomologyOnBaseChange`, are defined in
`TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Comparison`.

This file proves that this canonical map is an isomorphism in every degree when `R → R'` is flat,
`M` is quasi-coherent and `X` is quasi-compact and quasi-separated: this is flat base change over
an affine base (Stacks 02KH, Hartshorne III.9.3).
Unlike `TauCeti.AlgebraicGeometry.nonempty_linearEquiv_tensor_cohomology_pullback_of_iSup_eq_top`,
which computes both sides by Čech complexes of a chosen cover, the isomorphism here does not depend
on any choice, and it is compatible with the maps induced by morphisms of sheaves and with the
connecting maps of short exact sequences. Over a field `k` and a field extension `K / k` it shows
that the dimension of `Hⁿ(X, M)` does not change when `k` is extended to `K`.

The whole-scheme result follows from the version for opens below, using
`Scheme.Hom.cohomologyOnTopIso_hom_cohomologyOnPullback`: under the terminal-open comparison,
pullback on the cohomology of the top open is pullback on whole-scheme cohomology.

The comparison on opens is bijective for flat `R → R'` and quasi-coherent `M` on every
quasi-compact quasi-separated open `U`, with no separation hypothesis on `X`. The proof is a
Mayer-Vietoris induction on the
number of affine opens covering `U`
(`AlgebraicGeometry.Scheme.Opens.induction_on_isCompact_isQuasiSeparated`). On an affine open the
map is the flat base change of sections in degree zero, and both sides vanish in positive degrees
because `g` is affine. Pullback commutes with restriction and with the Mayer-Vietoris connecting
maps (`AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback_mayerVietorisδ`), and tensoring with the
flat `R'` keeps the Mayer-Vietoris sequence of `U ∪ V` exact, so the five lemma gives the map of
`U ∪ V` in degree `n + 1` from those of `U`, `V` and `U ∩ V`
(`TauCeti.AlgebraicGeometry.bijective_cohomologyOnBaseChange_sup_succ`). In degree zero the map is
the flat base change of sections over a quasi-compact quasi-separated open
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSections_of_isQuasiSeparated`).

## Main declarations

* `TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange`: it is bijective for flat
  `R → R'`, quasi-coherent `M` and `X` quasi-compact and quasi-separated;
* `TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero`: in degree zero it is bijective
  for every quasi-compact quasi-separated `X`, being the flat base change of global sections
  (`TauCeti.AlgebraicGeometry.linearEquivTensorCohomologyZeroPullback_toLinearMap`);
* `TauCeti.AlgebraicGeometry.cohomologyBaseChange_zero_eq_sectionsPullbackExtend`: along any
  ring map `R → R'`, in degree zero it is the scalar extension of pulling back global sections
  (`TauCeti.AlgebraicGeometry.sectionsPullbackExtend`), so it is bijective whenever that map is
  an isomorphism
  (`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend`);
* `TauCeti.AlgebraicGeometry.globalSectionsBaseChangeLinearEquiv` and
  `TauCeti.AlgebraicGeometry.isBaseChange_pullbackSections_of_bijective`: a bijective degree-zero
  comparison identifies pullback of global sections with scalar extension. Mathlib's
  `IsBaseChange.basis` and `IsBaseChange.lift` can then transport bases and functionals.
  Injectivity alone preserves the nonvanishing of a section on which a linear functional takes
  the value one, after base change to a nontrivial ring
  (`TauCeti.AlgebraicGeometry.pullbackSections_ne_zero_of_functional`);
* `TauCeti.AlgebraicGeometry.cohomologyMapBaseLinear_comp_cohomologyBaseChange` and
  `TauCeti.AlgebraicGeometry.cohomologyδBaseLinear_comp_cohomologyBaseChange`: its naturality and
  its compatibility with connecting maps;
* `TauCeti.AlgebraicGeometry.cohomologyBaseChangeLinearEquiv`: the resulting flat base change
  isomorphism, whose underlying linear map is `cohomologyBaseChange`
  (`TauCeti.AlgebraicGeometry.cohomologyBaseChangeLinearEquiv_toLinearMap`);
* `TauCeti.AlgebraicGeometry.subsingleton_cohomology_pullback_iff_of_isPullback`: for faithfully
  flat `R → R'`, `Hⁿ(X, M)` vanishes exactly when `Hⁿ(Y, g^* M)` does, and
  `TauCeti.AlgebraicGeometry.subsingleton_cohomology_unit_iff_of_isPullback`: its specialisation
  to the structure sheaf;
* `TauCeti.AlgebraicGeometry.finrank_cohomology_pullback_eq_of_isPullback` and
  `TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_pullback_of_isPullback`: invariance of
  the dimension and finite-dimensionality of `Hⁿ(X, M)` under extension of the base field,
  `TauCeti.AlgebraicGeometry.finrank_cohomology_trivial_eq_of_isPullback` and
  `TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isPullback`: their
  specialisation to the structure sheaf, whose pullback is identified with `𝒪_Y`, with
  `TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isPullback_of_isProper` the
  finite-dimensionality for a proper scheme, and
  `TauCeti.AlgebraicGeometry.eulerCharBelow_pullback_eq_of_isPullback`: the same invariance of the
  truncated Euler characteristic `Scheme.Modules.eulerCharBelow`;
* `TauCeti.AlgebraicGeometry.bijective_cohomologyOnBaseChange_sup_succ`: propagation of
  bijectivity along the Mayer-Vietoris sequence;
* `TauCeti.AlgebraicGeometry.bijective_cohomologyOnBaseChange` and
  `TauCeti.AlgebraicGeometry.cohomologyOnBaseChangeLinearEquiv`: flat base change
  `R' ⊗_R Hⁿ(U, M) ≅ Hⁿ(g⁻¹ U, g^* M)` on every quasi-compact quasi-separated open `U`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH), and Lemmas
  30.4.2–30.4.6 (tag 01XH) for the Mayer-Vietoris induction.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite TensorProduct
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

section FlatBaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

section Aux

variable (M : X.Modules) (U V : X.Opens) [Algebra R Γ(X, ⊤)] [Algebra R' Γ(Y, ⊤)]
  [∀ W : X.Opens, Module R Γ(M, W)] [∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W)]
  [∀ W' : Y.Opens, Module R' Γ((Scheme.Modules.pullback g).obj M, W')]
  [∀ W' : Y.Opens, IsScalarTower R' Γ(Y, ⊤) Γ((Scheme.Modules.pullback g).obj M, W')]
  [∀ W' : Y.Opens, Module R Γ((Scheme.Modules.pullback g).obj M, W')]
  [∀ W' : Y.Opens, IsScalarTower R R' Γ((Scheme.Modules.pullback g).obj M, W')]

/-- Pulling back sections commutes with the restriction of `H⁰` to the two members of a cover. -/
lemma mayerVietorisSectionsRestrictionLinear_comm_cohomologyPullback
    [IsScalarTower R Γ(X, ⊤) (Cohomology M 0)]
    [IsScalarTower R' Γ(Y, ⊤) (Cohomology ((Scheme.Modules.pullback g).obj M) 0)]
    [Module R (Cohomology ((Scheme.Modules.pullback g).obj M) 0)]
    [IsScalarTower R R' (Cohomology ((Scheme.Modules.pullback g).obj M) 0)]
    (σU : Γ(M, U) →ₗ[R] Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ U))
    (σV : Γ(M, V) →ₗ[R] Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ V))
    (h₁ : Cohomology M 0 →ₗ[R] Cohomology ((Scheme.Modules.pullback g).obj M) 0)
    (hσU : ∀ s, σU s = g.pullbackSections M U s) (hσV : ∀ s, σV s = g.pullbackSections M V s)
    (h₁_apply : ∀ x, h₁ x = g.cohomologyPullback M 0 x) :
    (σU.prodMap σV).comp (((mayerVietorisSectionsRestrictionLinear M U V).comp
        (cohomologyZeroLinearEquiv M).toLinearMap).restrictScalars R) =
      ((((mayerVietorisSectionsRestrictionLinear ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
        (g ⁻¹ᵁ V)).comp (cohomologyZeroLinearEquiv _).toLinearMap).restrictScalars
          R').restrictScalars R).comp h₁ := by
  refine LinearMap.ext fun x ↦ ?_
  -- Pullback lands in sections over `g ⁻¹ᵁ ⊤`, which is `⊤` by definition.
  have hx := mayerVietorisSectionsRestrictionLinear_apply ((Scheme.Modules.pullback g).obj M)
    (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) (g.pullbackSections M ⊤ (cohomologyZeroEquiv M x))
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.prodMap_apply, cohomologyZeroLinearEquiv_apply,
    mayerVietorisSectionsRestrictionLinear_apply, h₁_apply,
    g.cohomologyZeroEquiv_cohomologyPullback, hσU, hσV]
  refine Eq.trans ?_ hx.symm
  -- Pullback of sections commutes with the restrictions from `⊤` to `U` and to `V`.
  exact Prod.ext (g.pullbackSections_restrict M ⊤ U.leTop _).symm
    (g.pullbackSections_restrict M ⊤ V.leTop _).symm

end Aux

/-- The flat base change map is natural in the coefficient sheaf. -/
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

/-- The flat base change map commutes with the connecting maps of a short exact sequence whose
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

/-- In degree zero the flat base change map is the flat base change isomorphism of global
sections `linearEquivTensorCohomologyZeroPullback`, for `R → R'` flat, `M` quasi-coherent and `X`
quasi-compact and quasi-separated. -/
lemma linearEquivTensorCohomologyZeroPullback_toLinearMap [Module.Flat R R'] [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent] :
    (linearEquivTensorCohomologyZeroPullback H M).toLinearMap = cohomologyBaseChange H M 0 := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r' x =>
    rw [show r' ⊗ₜ[R] x = r' • ((1 : R') ⊗ₜ[R] x) by rw [smul_tmul', smul_eq_mul, mul_one],
      LinearMap.map_smul, LinearMap.map_smul, cohomologyBaseChange_tmul, one_smul,
      LinearEquiv.coe_toLinearMap]
    refine congrArg (r' • ·) ?_
    exact (cohomologyZeroEquiv _).injective
      ((linearEquivTensorCohomologyZeroPullback_one_tmul H M x).trans
        (g.cohomologyZeroEquiv_cohomologyPullback M x).symm)

/-- **Flat base change in degree zero.** For a flat ring map `R → R'` and a quasi-coherent sheaf
`M` on a quasi-compact quasi-separated scheme `X` over `R`, the canonical map
`R' ⊗_R H⁰(X, M) ⟶ H⁰(Y, g^* M)` is bijective. -/
theorem bijective_cohomologyBaseChange_zero [Module.Flat R R'] [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent] :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  rw [← linearEquivTensorCohomologyZeroPullback_toLinearMap]
  exact (linearEquivTensorCohomologyZeroPullback H M).bijective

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
      (extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply H.toCommSq M (op ⊤) _)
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

section Opens

variable (M : X.Modules)

/-- **Flat base change propagates along the Mayer-Vietoris sequence.** For a flat ring map
`R → R'` and open subsets `U` and `V` of `X`, the base change map of `U ⊔ V` is bijective in
degree `n + 1` as soon as those of `U` and `V` are surjective in degree `n` and bijective in degree
`n + 1`, and that of `U ⊓ V` is bijective in degree `n` and injective in degree `n + 1`. -/
theorem bijective_cohomologyOnBaseChange_sup_succ [Module.Flat R R'] {U V : X.Opens} (n : ℕ)
    (hU₀ : Function.Surjective (cohomologyOnBaseChange H M n U))
    (hV₀ : Function.Surjective (cohomologyOnBaseChange H M n V))
    (hUV₀ : Function.Bijective (cohomologyOnBaseChange H M n (U ⊓ V)))
    (hU₁ : Function.Bijective (cohomologyOnBaseChange H M (n + 1) U))
    (hV₁ : Function.Bijective (cohomologyOnBaseChange H M (n + 1) V))
    (hUV₁ : Function.Injective (cohomologyOnBaseChange H M (n + 1) (U ⊓ V))) :
    Function.Bijective (cohomologyOnBaseChange H M (n + 1) (U ⊔ V)) := by
  -- The five lemma, for the Mayer-Vietoris sequence of `U ∪ V` tensored with `R'` (exact since
  -- `R'` is flat) mapping to that of `g⁻¹ U ∪ g⁻¹ V`. The vertical maps are the base change maps,
  -- with the inverse images of `U ⊓ V` and `U ⊔ V` written as the intersection and union of those
  -- of `U` and `V`, and `hfrom`, `hδ` and `hto` are the commuting squares.
  let N := (Scheme.Modules.pullback g).obj M
  let : Algebra R Γ(X, ⊤) := (baseRingToGlobalSections R X).toAlgebra
  have (k : ℕ) (W : X.Opens) : IsScalarTower R Γ(X, ⊤) (cohomologyOn M k W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let i (k : ℕ) := ((cohomologyOnBaseChange H M k U).prodMap (cohomologyOnBaseChange H M k V)) ∘ₗ
    (TensorProduct.prodRight R R' R' _ _).toLinearMap
  have hi (k : ℕ) (r' : R') (p : cohomologyOn M k U × cohomologyOn M k V) :
      i k (r' ⊗ₜ p) =
        (cohomologyOnBaseChange H M k U (r' ⊗ₜ p.1), cohomologyOnBaseChange H M k V (r' ⊗ₜ p.2)) :=
    cohomologyOnBaseChange_prodMap_comp_prodRight_tmul H M U V k r' p
  let iInf (k : ℕ) : R' ⊗[R] cohomologyOn M k (U ⊓ V) →ₗ[R'] cohomologyOn N k (g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V) :=
    cohomologyOnBaseChange H M k (U ⊓ V)
  let iSup : R' ⊗[R] cohomologyOn M (n + 1) (U ⊔ V) →ₗ[R']
      cohomologyOn N (n + 1) (g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V) :=
    cohomologyOnBaseChange H M (n + 1) (U ⊔ V)
  have hfrom (k : ℕ) :
      (mayerVietorisFromProdLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) k).toAddMonoidHom.comp
          (i k).toAddMonoidHom =
        (iInf k).toAddMonoidHom.comp
          (((mayerVietorisFromProdLinear M U V k).restrictScalars R).lTensor
            R').toAddMonoidHom :=
    mayerVietorisFromProdLinear_comp_cohomologyOnBaseChange H M U V k
  have hδ :
      (mayerVietorisδLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) n (n + 1) rfl).toAddMonoidHom.comp
          (iInf n).toAddMonoidHom =
        iSup.toAddMonoidHom.comp
          (((mayerVietorisδLinear M U V n (n + 1) rfl).restrictScalars R).lTensor
            R').toAddMonoidHom :=
    mayerVietorisδLinear_comp_cohomologyOnBaseChange H M U V n
  have hto :
      (mayerVietorisToProdLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) (n + 1)).toAddMonoidHom.comp
          iSup.toAddMonoidHom =
        (i (n + 1)).toAddMonoidHom.comp
          (((mayerVietorisToProdLinear M U V (n + 1)).restrictScalars R).lTensor
            R').toAddMonoidHom := by
    refine AddMonoidHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul r' x =>
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
        mayerVietorisToProdLinear_apply, hi]
      exact Prod.ext
        (cohomologyOnRes_cohomologyOnBaseChange_tmul H M (n + 1) (le_sup_left : U ≤ U ⊔ V) r' x)
        (cohomologyOnRes_cohomologyOnBaseChange_tmul H M (n + 1) (le_sup_right : V ≤ U ⊔ V) r' x)
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ (i n).toAddMonoidHom _ _ (i (n + 1)).toAddMonoidHom _
    (hfrom n) hδ hto (hfrom (n + 1))
    (Module.Flat.lTensor_exact R' (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear M U V n))
    (Module.Flat.lTensor_exact R' (exact_mayerVietorisδLinear_mayerVietorisToProdLinear M U V n))
    (Module.Flat.lTensor_exact R'
      (exact_mayerVietorisToProdLinear_mayerVietorisFromProdLinear M U V (n + 1)))
    (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) n)
    (exact_mayerVietorisδLinear_mayerVietorisToProdLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) n)
    (exact_mayerVietorisToProdLinear_mayerVietorisFromProdLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) (n + 1))
    ((hU₀.prodMap hV₀).comp (TensorProduct.prodRight R R' R' _ _).surjective) hUV₀
    ((hU₁.prodMap hV₁).comp (TensorProduct.prodRight R R' R' _ _).bijective) hUV₁

/-- On an affine open `U`, the base change map is bijective in positive degrees: both `U` and its
inverse image, which is affine since `g` is, have no higher quasi-coherent cohomology. -/
private lemma bijective_cohomologyOnBaseChange_succ_of_isAffineOpen [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (n : ℕ) :
    Function.Bijective (cohomologyOnBaseChange H M (n + 1) U) := by
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have := subsingleton_cohomologyOn_succ_of_isAffineOpen M hU n
  have := subsingleton_cohomologyOn_succ_of_isAffineOpen ((Scheme.Modules.pullback g).obj M)
    (hU.preimage g) n
  exact Function.bijective_of_subsingleton' _

/-- **Flat base change for the cohomology of quasi-coherent sheaves on quasi-compact
quasi-separated opens.** Let `R → R'` be a flat ring map, `Y = X ×_R R'` with projection `g`, and
`M` a quasi-coherent sheaf on `X`. For every quasi-compact and quasi-separated open `U` of `X` and
every `n`, the canonical map `R' ⊗_R Hⁿ(U, M) ⟶ Hⁿ(g⁻¹ U, g^* M)`, `r' ⊗ x ↦ r' • g^* x`, is
bijective. No separation hypothesis on `X` is needed. -/
theorem bijective_cohomologyOnBaseChange [Module.Flat R R'] [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (n : ℕ) :
    Function.Bijective (cohomologyOnBaseChange H M n U) := by
  refine Scheme.Opens.induction_on_isCompact_isQuasiSeparated
    (P := fun U ↦ ∀ n, Function.Bijective (cohomologyOnBaseChange H M n U)) U hU hU' ?_ ?_ n
  · rintro V hV (_ | n)
    · exact bijective_cohomologyOnBaseChange_zero H M hV.isCompact hV.isQuasiSeparated
    · exact bijective_cohomologyOnBaseChange_succ_of_isAffineOpen H M hV n
  · rintro V W hV hW hVW hPV hPW hPVW (_ | n)
    · exact bijective_cohomologyOnBaseChange_zero H M (hV.union hW) hVW
    · exact bijective_cohomologyOnBaseChange_sup_succ H M n (hPV n).2 (hPW n).2 (hPVW n)
        (hPV (n + 1)) (hPW (n + 1)) (hPVW (n + 1)).1

/-- **Flat base change for the cohomology of quasi-coherent sheaves on quasi-compact
quasi-separated opens**, as the canonical linear equivalence
`R' ⊗_R Hⁿ(U, M) ≃ₗ[R'] Hⁿ(g⁻¹ U, g^* M)` for a flat ring map `R → R'`. -/
def cohomologyOnBaseChangeLinearEquiv [Module.Flat R R'] [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (n : ℕ) :
    R' ⊗[R] cohomologyOn M n U ≃ₗ[R']
      cohomologyOn ((Scheme.Modules.pullback g).obj M) n (g ⁻¹ᵁ U) :=
  LinearEquiv.ofBijective (cohomologyOnBaseChange H M n U)
    (bijective_cohomologyOnBaseChange H M hU hU' n)

/-- The flat base change isomorphism on an open is the canonical base change map
`cohomologyOnBaseChange`. -/
@[simp]
lemma cohomologyOnBaseChangeLinearEquiv_apply [Module.Flat R R'] [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (n : ℕ)
    (z : R' ⊗[R] cohomologyOn M n U) :
    cohomologyOnBaseChangeLinearEquiv H M hU hU' n z = cohomologyOnBaseChange H M n U z :=
  (rfl)

end Opens

include H in
/-- **Flat base change for the cohomology of quasi-coherent sheaves.** Let `X` be a
quasi-compact quasi-separated scheme over `R`, let `R → R'` be flat and let `Y = X ×_R R'`,
given as a pullback square with projection `g`. For every quasi-coherent sheaf `M` on `X`
and every `n`, the canonical map `R' ⊗_R Hⁿ(X, M) ⟶ Hⁿ(Y, g^* M)` is bijective. -/
theorem bijective_cohomologyBaseChange [Module.Flat R R'] [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) : Function.Bijective (cohomologyBaseChange H M n) := by
  exact (bijective_cohomologyBaseChange_iff_bijective_cohomologyOnBaseChange_top H M n).mpr
    (bijective_cohomologyOnBaseChange H M isCompact_univ isQuasiSeparated_univ n)

/-- **Flat base change for the cohomology of quasi-coherent sheaves**, as the canonical linear
equivalence `R' ⊗_R Hⁿ(X, M) ≃ₗ[R'] Hⁿ(Y, g^* M)` for a quasi-coherent sheaf `M` on a quasi-compact
quasi-separated scheme `X` over `R` and a flat ring map `R → R'`. -/
def cohomologyBaseChangeLinearEquiv [Module.Flat R R'] [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) : R' ⊗[R] Cohomology M n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n :=
  LinearEquiv.ofBijective (cohomologyBaseChange H M n) (bijective_cohomologyBaseChange H M n)

/-- The underlying linear map of the flat base change isomorphism is the canonical base change
map `cohomologyBaseChange`. -/
@[simp]
lemma cohomologyBaseChangeLinearEquiv_toLinearMap [Module.Flat R R'] [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) :
    (cohomologyBaseChangeLinearEquiv H M n).toLinearMap = cohomologyBaseChange H M n :=
  (rfl)

/-- The flat base change isomorphism sends `r' ⊗ x` to `r'` times the pullback of `x`. -/
@[simp]
lemma cohomologyBaseChangeLinearEquiv_tmul [Module.Flat R R'] [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) (r' : R') (x : Cohomology M n) :
    cohomologyBaseChangeLinearEquiv H M n (r' ⊗ₜ x) = r' • g.cohomologyPullback M n x := by
  rw [← LinearEquiv.coe_toLinearMap, cohomologyBaseChangeLinearEquiv_toLinearMap,
    cohomologyBaseChange_tmul]

include H in
/-- `Hⁿ(X, M)` vanishes exactly when it vanishes after a faithfully flat base change `R → R'`,
for instance an extension of the base field, for a quasi-coherent sheaf `M` on a quasi-compact
quasi-separated scheme over `R`. The vanishing is that of the canonical pullback sheaf `g^* M`. -/
theorem subsingleton_cohomology_pullback_iff_of_isPullback [Module.FaithfullyFlat R R']
    [CompactSpace X] [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) n) ↔
      Subsingleton (Cohomology M n) := by
  rw [← (cohomologyBaseChangeLinearEquiv H M n).toEquiv.subsingleton_congr,
    Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right]

include H in
/-- `Hⁿ(X, 𝒪_X)` vanishes exactly when `Hⁿ(Y, 𝒪_Y)` does, for a faithfully flat base change
`R → R'`, for instance an extension of the base field, on a quasi-compact quasi-separated scheme
over `R`. -/
theorem subsingleton_cohomology_unit_iff_of_isPullback [Module.FaithfullyFlat R R']
    [CompactSpace X] [QuasiSeparatedSpace X] (n : ℕ) :
    Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) ↔
      Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
  (cohomologyBaseLinearEquivOfIso R' (pullbackObjUnitIso g) n).toEquiv.subsingleton_congr.symm.trans
    (subsingleton_cohomology_pullback_iff_of_isPullback H _ n)

end FlatBaseChange

section Field

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include H in
/-- The dimension of `Hⁿ(X, M)` does not change under extension of the base field, for a
quasi-coherent sheaf `M` on a quasi-compact quasi-separated scheme over a field, for instance a
separated scheme of finite type. The coefficients after base change are the canonical pullback
sheaf. -/
theorem finrank_cohomology_pullback_eq_of_isPullback [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) :
    Module.finrank K (Cohomology ((Scheme.Modules.pullback g).obj M) n) =
      Module.finrank k (Cohomology M n) := by
  rw [← (cohomologyBaseChangeLinearEquiv H M n).finrank_eq, Module.finrank_baseChange]

include H in
/-- The cohomology `Hⁿ(X, M)` of a quasi-coherent sheaf stays finite-dimensional under extension of
the base field, on a quasi-compact quasi-separated scheme over a field. -/
theorem finiteDimensional_cohomology_pullback_of_isPullback [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) [FiniteDimensional k (Cohomology M n)] :
    FiniteDimensional K (Cohomology ((Scheme.Modules.pullback g).obj M) n) :=
  Module.Finite.equiv (cohomologyBaseChangeLinearEquiv H M n)

include H in
/-- The dimension of `Hⁿ(X, 𝒪_X)` does not change under extension of the base field, on a
quasi-compact quasi-separated scheme over a field, for instance a proper one. -/
theorem finrank_cohomology_trivial_eq_of_isPullback [CompactSpace X]
    [QuasiSeparatedSpace X] (n : ℕ) :
    Module.finrank K (Cohomology (InvertibleSheaf.trivial Y).obj n) =
      Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj n) := by
  let e := InvertibleSheaf.pullbackTrivialObjIso g
  rw [← finrank_cohomology_congr K e n, finrank_cohomology_pullback_eq_of_isPullback H]

include H in
/-- `Hⁿ(X, 𝒪_X)` stays finite-dimensional under extension of the base field, on a quasi-compact
quasi-separated scheme over a field, for instance a proper one. -/
theorem finiteDimensional_cohomology_trivial_of_isPullback [CompactSpace X]
    [QuasiSeparatedSpace X] (n : ℕ)
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj n)] :
    FiniteDimensional K (Cohomology (InvertibleSheaf.trivial Y).obj n) := by
  let e := InvertibleSheaf.pullbackTrivialObjIso g
  exact (finiteDimensional_cohomology_congr K e n).mp
    (finiteDimensional_cohomology_pullback_of_isPullback H _ n)

include H in
/-- For a proper scheme over a field, `Hⁿ(X, 𝒪_X)` stays finite-dimensional under extension of the
base field. -/
theorem finiteDimensional_cohomology_trivial_of_isPullback_of_isProper
    [IsProper (X ↘ Spec (.of k))] (n : ℕ)
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj n)] :
    FiniteDimensional K (Cohomology (InvertibleSheaf.trivial Y).obj n) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  exact finiteDimensional_cohomology_trivial_of_isPullback H n

include H in
/-- The truncated Euler characteristic `∑_{i < n} (-1)ⁱ dim Hⁱ(X, M)` of a quasi-coherent sheaf
does not change under extension of the base field, on a quasi-compact quasi-separated scheme
over a field. -/
theorem eulerCharBelow_pullback_eq_of_isPullback [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) :
    eulerCharBelow K Y ((Scheme.Modules.pullback g).obj M) n = eulerCharBelow k X M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerCharBelow_succ, eulerCharBelow_succ, ih,
      finrank_cohomology_pullback_eq_of_isPullback H]

end Field

end TauCeti.AlgebraicGeometry
