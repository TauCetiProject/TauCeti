/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-!
# Canonical cohomology comparison under affine base change

The cohomology comparison over an affine base is the linear extension of pullback. It
commutes with the Mayer–Vietoris maps and with passage from the top open to the whole scheme.
On a union of two affine opens meeting in an affine open, it is bijective in degree one
because tensoring preserves the Mayer–Vietoris cokernel.

* `cohomologyBaseChange` and `cohomologyOnBaseChange` are the comparison maps, with
  pure-tensor equations `cohomologyBaseChange_tmul` and `cohomologyOnBaseChange_tmul`.
* `range_cohomologyBaseChange` identifies the image with the span of pullback classes.
* `bijective_cohomologyOnBaseChange_zero` gives flat base change on quasi-compact
  quasi-separated opens in degree zero.
* `bijective_cohomologyOnBaseChange_zero_of_isAffineOpen` gives arbitrary base change in
  degree zero on affine opens.
* `bijective_cohomologyOnBaseChange_sup_one_of_isAffineOpen` gives arbitrary base change in
  degree one on the union of two affine opens with affine intersection.
* `cohomologyBaseChangeOneLinearEquiv` is the canonical equivalence when that union is all
  of the scheme.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite TensorProduct
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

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
`Hⁿ(Y, g^* M)` over `R'`. -/
theorem range_cohomologyBaseChange (M : X.Modules) (n : ℕ) :
    LinearMap.range (cohomologyBaseChange H M n) =
      Submodule.span R' (Set.range (g.cohomologyPullback M n)) :=
  letI : Module R (Cohomology ((Scheme.Modules.pullback g).obj M) n) :=
    Module.compHom _ (algebraMap R R')
  haveI : IsScalarTower R R' (Cohomology ((Scheme.Modules.pullback g).obj M) n) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.range_liftBaseChange R' _

section Opens

variable (M : X.Modules)

include H in
/-- Pullback on the cohomology of an open is `R`-linear, for the action of `R` on the target
through `algebraMap R R'`. -/
private lemma cohomologyOnPullback_base_smul (n : ℕ) (U : X.Opens) (r : R)
    (x : cohomologyOn M n U) :
    g.cohomologyOnPullback M n U (r • x) = algebraMap R R' r • g.cohomologyOnPullback M n U x := by
  rw [base_smul_cohomologyOn, base_smul_cohomologyOn, g.cohomologyOnPullback_smul,
    appTop_baseRingToGlobalSections_of_isPullback H]

/-- The canonical base change map `R' ⊗_R Hⁿ(U, M) →ₗ[R'] Hⁿ(g⁻¹ U, g^* M)` on an open subset `U` of
`X`, for the base change `Y = X ×_R R'`: the `R'`-linear extension of pullback on the cohomology of
`U`. It is an isomorphism when `R → R'` is flat, `M` is quasi-coherent and `U` is quasi-compact and
quasi-separated (`bijective_cohomologyOnBaseChange`). -/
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
      map_smul' := cohomologyOnPullback_base_smul H M n U }

/-- The canonical base change map on an open sends `r' ⊗ x` to `r'` times the pullback of `x`. -/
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

/-- The cohomology base change maps commute with the Mayer–Vietoris difference map. -/
theorem mayerVietorisFromProdLinear_comp_cohomologyOnBaseChange
    (U V : X.Opens) (n : ℕ) :
    letI : Algebra R Γ(X, ⊤) := (baseRingToGlobalSections R X).toAlgebra
    haveI (k : ℕ) (W : X.Opens) : IsScalarTower R Γ(X, ⊤) (cohomologyOn M k W) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    let iInf : R' ⊗[R] cohomologyOn M n (U ⊓ V) →ₗ[R']
        cohomologyOn ((Scheme.Modules.pullback g).obj M) n (g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V) :=
      cohomologyOnBaseChange H M n (U ⊓ V)
    (mayerVietorisFromProdLinear ((Scheme.Modules.pullback g).obj M)
        (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) n).toAddMonoidHom.comp
        (((cohomologyOnBaseChange H M n U).prodMap (cohomologyOnBaseChange H M n V)) ∘ₗ
          (TensorProduct.prodRight R R' R' _ _).toLinearMap).toAddMonoidHom =
      iInf.toAddMonoidHom.comp
        (((mayerVietorisFromProdLinear M U V n).restrictScalars R).lTensor
          R').toAddMonoidHom := by
  refine AddMonoidHom.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r' p =>
    have hi : (((cohomologyOnBaseChange H M n U).prodMap
        (cohomologyOnBaseChange H M n V)) ∘ₗ
        (TensorProduct.prodRight R R' R' _ _).toLinearMap) (r' ⊗ₜ p) =
        (cohomologyOnBaseChange H M n U (r' ⊗ₜ p.1),
          cohomologyOnBaseChange H M n V (r' ⊗ₜ p.2)) := rfl
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hi, LinearMap.lTensor_tmul,
      LinearMap.restrictScalars_apply, mayerVietorisFromProdLinear_apply, tmul_sub, map_sub]
    exact congrArg₂ (· - ·)
      (cohomologyOnRes_cohomologyOnBaseChange_tmul H M n (inf_le_left : U ⊓ V ≤ U) r' p.1)
      (cohomologyOnRes_cohomologyOnBaseChange_tmul H M n (inf_le_right : U ⊓ V ≤ V) r' p.2)

/-- The cohomology base change maps commute with the Mayer–Vietoris boundary map. -/
theorem mayerVietorisδLinear_comp_cohomologyOnBaseChange
    (U V : X.Opens) (n : ℕ) :
    letI : Algebra R Γ(X, ⊤) := (baseRingToGlobalSections R X).toAlgebra
    haveI (k : ℕ) (W : X.Opens) : IsScalarTower R Γ(X, ⊤) (cohomologyOn M k W) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    let N := (Scheme.Modules.pullback g).obj M
    let iInf : R' ⊗[R] cohomologyOn M n (U ⊓ V) →ₗ[R']
        cohomologyOn N n (g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V) := cohomologyOnBaseChange H M n (U ⊓ V)
    let iSup : R' ⊗[R] cohomologyOn M (n + 1) (U ⊔ V) →ₗ[R']
        cohomologyOn N (n + 1) (g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V) :=
      cohomologyOnBaseChange H M (n + 1) (U ⊔ V)
    (mayerVietorisδLinear ((Scheme.Modules.pullback g).obj M)
        (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) n (n + 1) rfl).toAddMonoidHom.comp
        iInf.toAddMonoidHom =
      iSup.toAddMonoidHom.comp
        (((mayerVietorisδLinear M U V n (n + 1) rfl).restrictScalars R).lTensor
          R').toAddMonoidHom := by
  refine AddMonoidHom.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r' x =>
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, mayerVietorisδLinear_apply]
    exact mayerVietorisδ_cohomologyOnBaseChange_tmul H M U V n (n + 1) rfl r' x

private theorem bijective_cohomologyOnBaseChange_zero_aux [M.IsQuasicoherent]
    {U : X.Opens}
    (hU : IsAffineOpen U ∨
      (Module.Flat R R' ∧ IsCompact (U : Set X) ∧ IsQuasiSeparated (U : Set X))) :
    Function.Bijective (cohomologyOnBaseChange H M 0 U) := by
  let N := (Scheme.Modules.pullback g).obj M
  let : Module R Γ(M, U) := Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(M, U) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R' Γ(N, g ⁻¹ᵁ U) :=
    Module.compHom _ ((Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ U))).hom
  let : Algebra R' Γ(Y, g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  have : IsScalarTower R' Γ(Y, g ⁻¹ᵁ U) Γ(N, g ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R Γ(N, g ⁻¹ᵁ U) := Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' Γ(N, g ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hσ : IsBaseChange R' (g.pullbackSectionsBaseLinear M U H.toCommSq) := by
    rcases hU with hU | ⟨hflat, hU, hU'⟩
    · exact g.isBaseChange_pullbackSections M U H hU
    · exact g.isBaseChange_pullbackSections_of_isQuasiSeparated M H hU hU'
  -- Degree-zero cohomology is sections, compatibly with the base-ring actions.
  let eX : cohomologyOn M 0 U ≃ₗ[R] Γ(M, U) :=
    { cohomologyOnZeroEquiv M U with
      map_smul' := fun r x ↦ by
        -- State the action of `R` on sections through `baseRingToStructurePresheaf`, whose
        -- value on `U` is computed by `Scheme.baseRingToStructurePresheaf_app`.
        change cohomologyOnZeroEquiv M U (r • x) =
          ((X.baseRingToStructurePresheaf R).app (op U)).hom r • cohomologyOnZeroEquiv M U x
        rw [base_smul_cohomologyOn, cohomologyOnZeroEquiv_smul,
          Scheme.baseRingToStructurePresheaf_app]
        rfl }
  have heY (r' : R') (y : cohomologyOn N 0 (g ⁻¹ᵁ U)) :
      cohomologyOnZeroEquiv N (g ⁻¹ᵁ U) (r' • y) = r' • cohomologyOnZeroEquiv N (g ⁻¹ᵁ U) y := by
    -- As for `eX`, state the action of `R'` on sections through `baseRingToStructurePresheaf`.
    change _ = ((Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ U))).hom r' •
      cohomologyOnZeroEquiv N (g ⁻¹ᵁ U) y
    rw [base_smul_cohomologyOn, cohomologyOnZeroEquiv_smul, Scheme.baseRingToStructurePresheaf_app]
    rfl
  have hcomp : ⇑(cohomologyOnZeroEquiv N (g ⁻¹ᵁ U)) ∘ cohomologyOnBaseChange H M 0 U =
      hσ.equiv ∘ LinearMap.lTensor R' eX.toLinearMap := by
    ext z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [Function.comp_apply, map_add] at ha hb ⊢
      rw [ha, hb]
    | tmul r' x =>
      simp only [Function.comp_apply, cohomologyOnBaseChange_tmul, LinearMap.lTensor_tmul,
        IsBaseChange.equiv_tmul, heY]
      exact congrArg (r' • ·) ((g.cohomologyOnZeroEquiv_cohomologyOnPullback M U x).trans
        (g.pullbackSectionsBaseLinear_apply M U H.toCommSq _).symm)
  rw [← (cohomologyOnZeroEquiv N (g ⁻¹ᵁ U)).bijective.of_comp_iff', hcomp]
  exact hσ.equiv.bijective.comp (LinearEquiv.lTensor R' eX).bijective

/-- On an affine open, degree-zero cohomology commutes with arbitrary affine base change. -/
theorem bijective_cohomologyOnBaseChange_zero_of_isAffineOpen [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (cohomologyOnBaseChange H M 0 U) :=
  bijective_cohomologyOnBaseChange_zero_aux H M (.inl hU)

/-- **Flat base change in degree zero on an open.** For a flat ring map `R → R'`, a
quasi-coherent sheaf `M` on `X` and a quasi-compact quasi-separated open `U`, the base change map
`R' ⊗_R H⁰(U, M) ⟶ H⁰(g⁻¹ U, g^* M)` is bijective: it is the flat base change of sections over
`U`. -/
theorem bijective_cohomologyOnBaseChange_zero [Module.Flat R R'] [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    Function.Bijective (cohomologyOnBaseChange H M 0 U) :=
  bijective_cohomologyOnBaseChange_zero_aux H M (.inr ⟨inferInstance, hU, hU'⟩)

/-- For affine opens `U`, `V` with affine intersection, the degree-one comparison on
`U ⊔ V` is bijective for every ring map `R → R'`. -/
theorem bijective_cohomologyOnBaseChange_sup_one_of_isAffineOpen [M.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) :
    Function.Bijective (cohomologyOnBaseChange H M 1 (U ⊔ V)) := by
  let N := (Scheme.Modules.pullback g).obj M
  let U' := g ⁻¹ᵁ U
  let V' := g ⁻¹ᵁ V
  let : Algebra R Γ(X, ⊤) := (baseRingToGlobalSections R X).toAlgebra
  let : Algebra R' Γ(Y, ⊤) := (baseRingToGlobalSections R' Y).toAlgebra
  have (k : ℕ) (W : X.Opens) : IsScalarTower R Γ(X, ⊤) (cohomologyOn M k W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have (k : ℕ) (W : Y.Opens) : IsScalarTower R' Γ(Y, ⊤) (cohomologyOn N k W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let d := (mayerVietorisFromProdLinear M U V 0).restrictScalars R
  let δ := (mayerVietorisδLinear M U V 0 1 rfl).restrictScalars R
  let d' := mayerVietorisFromProdLinear N U' V' 0
  let δ' := mayerVietorisδLinear N U' V' 0 1 rfl
  let i := ((cohomologyOnBaseChange H M 0 U).prodMap (cohomologyOnBaseChange H M 0 V)) ∘ₗ
    (TensorProduct.prodRight R R' R' _ _).toLinearMap
  let iInf : R' ⊗[R] cohomologyOn M 0 (U ⊓ V) →ₗ[R'] cohomologyOn N 0 (U' ⊓ V') :=
    cohomologyOnBaseChange H M 0 (U ⊓ V)
  let iSup : R' ⊗[R] cohomologyOn M 1 (U ⊔ V) →ₗ[R'] cohomologyOn N 1 (U' ⊔ V') :=
    cohomologyOnBaseChange H M 1 (U ⊔ V)
  have hfrom : d'.toAddMonoidHom.comp i.toAddMonoidHom =
      iInf.toAddMonoidHom.comp (d.lTensor R').toAddMonoidHom :=
    mayerVietorisFromProdLinear_comp_cohomologyOnBaseChange H M U V 0
  have hδ : δ'.toAddMonoidHom.comp iInf.toAddMonoidHom =
      iSup.toAddMonoidHom.comp (δ.lTensor R').toAddMonoidHom :=
    mayerVietorisδLinear_comp_cohomologyOnBaseChange H M U V 0
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hδ_surj := surjective_mayerVietorisδLinear_zero_of_isAffineOpen M hU hV
  have hδ'_surj :=
    surjective_mayerVietorisδLinear_zero_of_isAffineOpen N (hU.preimage g) (hV.preimage g)
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
    (d.lTensor R').toAddMonoidHom (δ.lTensor R').toAddMonoidHom
    d'.toAddMonoidHom δ'.toAddMonoidHom i.toAddMonoidHom iInf.toAddMonoidHom iSup.toAddMonoidHom
    hfrom hδ
    (lTensor_exact R' (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear M U V 0) hδ_surj)
    (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear N U' V' 0)
    (((bijective_cohomologyOnBaseChange_zero_of_isAffineOpen H M hU).surjective.prodMap
      (bijective_cohomologyOnBaseChange_zero_of_isAffineOpen H M hV).surjective).comp
      (TensorProduct.prodRight R R' R' _ _).surjective)
    (bijective_cohomologyOnBaseChange_zero_of_isAffineOpen H M hInter)
    (LinearMap.lTensor_surjective R' hδ_surj) hδ'_surj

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
      g.cohomologyOnTopBaseLinearEquiv_cohomologyOnPullback M R R' n x
    have hr : cohomologyBaseChange H M n ((eX.baseChange R R' _ _) (r' ⊗ₜ x)) =
        r' • g.cohomologyPullback M n (eX x) := by
      rw [LinearEquiv.baseChange_tmul, cohomologyBaseChange_tmul]
    -- Evaluate the composites as terms: rewriting through the two presentations of
    -- the preimage of the top open does not match at implicit transparency.
    exact ((congrArg eY (cohomologyOnBaseChange_tmul H M n ⊤ r' x)).trans
      ((eY.map_smul r' _).trans (congrArg (r' • ·) ht))).trans hr.symm
  | add z w hz hw =>
    simpa only [_root_.map_add] using congrArg₂ (· + ·) hz hw

/-- Bijectivity of the top-open comparison implies bijectivity on whole-scheme cohomology. -/
theorem bijective_cohomologyBaseChange_of_bijective_cohomologyOnBaseChange_top
    (M : X.Modules) (n : ℕ)
    (hBC : Function.Bijective (cohomologyOnBaseChange H M n ⊤)) :
    Function.Bijective (cohomologyBaseChange H M n) := by
  let eX := cohomologyOnTopBaseLinearEquiv M R n
  let eY := cohomologyOnTopBaseLinearEquiv ((Scheme.Modules.pullback g).obj M) R' n
  have he := cohomologyOnTopBaseLinearEquiv_comp_cohomologyOnBaseChange H M n
  have hb := (congrArg (fun (φ : R' ⊗[R] cohomologyOn M n ⊤ →ₗ[R']
      Cohomology ((Scheme.Modules.pullback g).obj M) n) ↦ Function.Bijective φ) he).mp
    (eY.bijective.comp hBC)
  exact (Function.Bijective.of_comp_iff (cohomologyBaseChange H M n)
    (eX.baseChange R R' _ _).bijective).mp hb

/-- Bijectivity on whole-scheme cohomology implies bijectivity of the top-open comparison. -/
theorem bijective_cohomologyOnBaseChange_top_of_bijective_cohomologyBaseChange
    (M : X.Modules) (n : ℕ) (hBC : Function.Bijective (cohomologyBaseChange H M n)) :
    Function.Bijective (cohomologyOnBaseChange H M n ⊤) := by
  let eX := (cohomologyOnTopBaseLinearEquiv M R n).baseChange R R' _ _
  let eY := cohomologyOnTopBaseLinearEquiv ((Scheme.Modules.pullback g).obj M) R' n
  have he := cohomologyOnTopBaseLinearEquiv_comp_cohomologyOnBaseChange H M n
  have hb := (congrArg (fun (φ : R' ⊗[R] cohomologyOn M n ⊤ →ₗ[R']
      Cohomology ((Scheme.Modules.pullback g).obj M) n) ↦ Function.Bijective φ) he).mpr
    (hBC.comp eX.bijective)
  exact (Function.Bijective.of_comp_iff' eY.bijective (cohomologyOnBaseChange H M n ⊤)).mp hb

include H in
/-- For two affine opens covering the scheme and meeting in an affine open, degree-one
cohomology commutes with arbitrary affine base change through the canonical map. -/
theorem bijective_cohomologyBaseChange_one_of_isAffineOpen_of_sup_eq_top
    (M : X.Modules) [M.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) :
    Function.Bijective (cohomologyBaseChange H M 1) := by
  apply bijective_cohomologyBaseChange_of_bijective_cohomologyOnBaseChange_top
  rw [← hUV]
  exact bijective_cohomologyOnBaseChange_sup_one_of_isAffineOpen H M hU hV hInter

/-- The canonical degree-one base-change equivalence for a scheme covered by two affine opens
with affine intersection. -/
def cohomologyBaseChangeOneLinearEquiv (M : X.Modules) [M.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) :
    R' ⊗[R] Cohomology M 1 ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) 1 :=
  LinearEquiv.ofBijective (cohomologyBaseChange H M 1)
    (bijective_cohomologyBaseChange_one_of_isAffineOpen_of_sup_eq_top H M hU hV hInter hUV)

/-- The degree-one base-change equivalence sends a pure tensor to a scalar multiple of the
pullback cohomology class. -/
@[simp]
theorem cohomologyBaseChangeOneLinearEquiv_tmul (M : X.Modules) [M.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) (r' : R') (x : Cohomology M 1) :
    cohomologyBaseChangeOneLinearEquiv H M hU hV hInter hUV (r' ⊗ₜ x) =
      r' • g.cohomologyPullback M 1 x :=
  cohomologyBaseChange_tmul H M 1 r' x

end TauCeti.AlgebraicGeometry

end
