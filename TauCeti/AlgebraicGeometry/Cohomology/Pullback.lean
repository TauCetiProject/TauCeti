/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ToSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-!
# Pullback on the cohomology of sheaves of modules

Let `g : Y ⟶ X` be a morphism of schemes and `M` a sheaf of modules on `X`. This file constructs
the pullback map

`g.cohomologyPullback M n : Hⁿ(X, M) →+ Hⁿ(Y, g^* M)`.

It is the inverse image map on the cohomology of the underlying abelian sheaves, the pullback
`CategoryTheory.Sheaf.H.pullback` along the inverse image functor `g⁻¹` and the identification
`g⁻¹ ℤ ≅ ℤ` of constant sheaves (`CategoryTheory.Functor.sheafPullbackConstantSheafIso`),
followed by the map induced on cohomology by the
comparison `g⁻¹ M ⟶ g^* M` between the inverse image of the underlying abelian sheaf of `M` and
the underlying abelian sheaf of the module pullback
(`AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison`).

The pullback map is natural in `M`, commutes with the connecting maps of a short exact sequence
whose pullback is still short exact (for instance for flat `g`), is
semilinear for the action of global functions along `g^♯ : Γ(X, 𝒪_X) ⟶ Γ(Y, 𝒪_Y)`, and is the
pullback of global sections in degree zero. For the base change `Y = X ×_R R'` along a ring map
`R → R'`, its `R'`-linear extension is the flat base change map
`R' ⊗_R Hⁿ(X, M) ⟶ Hⁿ(X_{R'}, M_{R'})` (`TauCeti.AlgebraicGeometry.cohomologyBaseChange`).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.cohomologyPullback`: the map `Hⁿ(X, M) →+ Hⁿ(Y, g^* M)`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_cohomologyMap`: naturality in `M`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyMap_cohomologyPullback_cohomologyδ`: compatibility
  with the connecting maps, for any morphism from the pullback of a short exact sequence to a
  short exact sequence, and `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_cohomologyδ`, its
  case of a short exact pullback;
* `AlgebraicGeometry.Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback`: the degree-zero case;
* `AlgebraicGeometry.Scheme.Hom.cohomologyZeroBaseLinearEquiv_cohomologyPullback`: its formula
  using the section identifications over the respective base rings;
* `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_smul`: semilinearity over global functions;
* `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_base_smul` and
  `AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback_base_smul`: semilinearity over the base
  rings for a commuting square over `Spec R' ⟶ Spec R`, on the whole scheme and on opens.
* `AlgebraicGeometry.Scheme.Hom.cohomologyPullbackBaseLinear`: the pullback as an `R`-linear map
  for a morphism over `Spec R`.

For an open subset `U` the analogous map is `Scheme.Hom.cohomologyOnPullback`, from
`Hⁿ(U, M)` to `Hⁿ(g⁻¹ U, g^* M)`. It is semilinear over global functions, commutes with
restriction and with the connecting maps for the covers `U ∪ V` and `g⁻¹ U ∪ g⁻¹ V`, and
in degree zero is pullback of sections; as `U` varies these maps form a morphism of cohomology
presheaves (`Scheme.Hom.cohomologyPresheafPullback`). A class on `Y` that vanishes over the inverse
images of the affine opens of a scheme `B` is killed by pullback to a fibre of `Y ⟶ B`
(`Scheme.Hom.cohomologyOnPullback_eq_zero_of_comp_apply_eq`). These comparisons provide the
commutative Mayer–Vietoris ladders used to transport cohomological statements across a morphism of
schemes, without any affine-diagonal hypothesis.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise III.8.1 and Proposition III.9.3.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- The pullback map `Hⁿ(X, M) →+ Hⁿ(Y, g^* M)` on the cohomology of a sheaf of modules along a
morphism of schemes `g : Y ⟶ X`. -/
def cohomologyPullback (M : X.Modules) (n : ℕ) :
    Cohomology M n →+ Cohomology ((Scheme.Modules.pullback g).obj M) n :=
  (CategoryTheory.Sheaf.H.map ((toSheafPullbackComparison g).app M) n).comp
    (CategoryTheory.Sheaf.H.pullback
      ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
      ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
      ((toSheaf X).obj M) n)

/-- The pullback map on cohomology is the pullback `Sheaf.H.pullback` of the underlying abelian
sheaf along the inverse image functor `g⁻¹`, followed by the map induced by the comparison
`g⁻¹ M ⟶ g^* M`. -/
lemma cohomologyPullback_def (M : X.Modules) (n : ℕ) :
    g.cohomologyPullback M n =
      (CategoryTheory.Sheaf.H.map ((toSheafPullbackComparison g).app M) n).comp
        (CategoryTheory.Sheaf.H.pullback
          ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
          ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
          ((toSheaf X).obj M) n) :=
  (rfl)

/-- The pullback map on cohomology is abelian inverse image followed by the map induced by the
comparison `g⁻¹ M ⟶ g^* M`. -/
lemma cohomologyPullback_apply (M : X.Modules) (n : ℕ) (x : Cohomology M n) :
    g.cohomologyPullback M n x = CategoryTheory.Sheaf.H.map ((toSheafPullbackComparison g).app M) n
      (CategoryTheory.Sheaf.H.pullback
        ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
        ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
        ((toSheaf X).obj M) n x) :=
  (rfl)

/-- The pullback map on cohomology is natural in the coefficient sheaf. -/
theorem cohomologyPullback_cohomologyMap {M N : X.Modules} (α : M ⟶ N) (n : ℕ)
    (x : Cohomology M n) :
    g.cohomologyPullback N n (cohomologyMap α n x) =
      cohomologyMap ((Scheme.Modules.pullback g).map α) n (g.cohomologyPullback M n x) := by
  let pb := (Opens.map g.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let c := ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) (AddCommGrpCat.of (ULift ℤ))).inv
  rw [cohomologyPullback_apply, cohomologyPullback_apply, cohomologyMap_eq, cohomologyMap_eq]
  calc _ = CategoryTheory.Sheaf.H.map ((toSheafPullbackComparison g).app N) n
        (CategoryTheory.Sheaf.H.map (pb.map ((toSheaf X).map α)) n
          (CategoryTheory.Sheaf.H.pullback pb c ((toSheaf X).obj M) n x)) :=
        congrArg _ (CategoryTheory.Sheaf.H.pullback_naturality pb c ((toSheaf X).map α) x)
    _ = _ := (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun φ ↦ CategoryTheory.Sheaf.H.map φ n
        (CategoryTheory.Sheaf.H.pullback pb c ((toSheaf X).obj M) n x))
          ((toSheafPullbackComparison g).naturality α)).trans
        (CategoryTheory.Sheaf.H.map_comp_apply _ _ _))

/-- The pullback map on cohomology, followed by a morphism `α` from the pullback of a short exact
sequence `S` on `X` to a short exact sequence `S'` on `Y`, commutes with the connecting maps. The
pullback of `S` itself need not be short exact, so this applies to every morphism `g`. -/
theorem cohomologyMap_cohomologyPullback_cohomologyδ {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {S' : ShortComplex Y.Modules} (hS' : S'.ShortExact)
    (α : S.map (Scheme.Modules.pullback g) ⟶ S') {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : Cohomology S.X₃ n₀) :
    cohomologyMap α.τ₁ n₁ (g.cohomologyPullback S.X₁ n₁ (cohomologyδ hS n₀ n₁ h x)) =
      cohomologyδ hS' n₀ n₁ h (cohomologyMap α.τ₃ n₀ (g.cohomologyPullback S.X₃ n₀ x)) := by
  let φ := toSheafPullbackComparison g
  -- The comparison followed by `α`, as a morphism from the inverse image of the underlying short
  -- exact sequence of abelian sheaves to the underlying short exact sequence of `S'`.
  let ψ : ((S.map (toSheaf X)).map ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))) ⟶ S'.map (toSheaf Y) :=
    { τ₁ := φ.app S.X₁ ≫ (toSheaf Y).map α.τ₁
      τ₂ := φ.app S.X₂ ≫ (toSheaf Y).map α.τ₂
      τ₃ := φ.app S.X₃ ≫ (toSheaf Y).map α.τ₃
      comm₁₂ := by
        have hα := α.comm₁₂
        dsimp only [ShortComplex.map_f] at hα ⊢
        rw [Category.assoc, ← Functor.map_comp, hα, Functor.map_comp]
        exact (φ.naturality_assoc S.f _).symm
      comm₂₃ := by
        have hα := α.comm₂₃
        dsimp only [ShortComplex.map_g] at hα ⊢
        rw [Category.assoc, ← Functor.map_comp, hα, Functor.map_comp]
        exact (φ.naturality_assoc S.g _).symm }
  have key := CategoryTheory.Sheaf.H.map_pullback_δ
    ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
    ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
    (shortExact_map_toSheaf hS) (shortExact_map_toSheaf hS') ψ n₀ n₁ h x
  simp only [ψ, CategoryTheory.Sheaf.H.map_comp_apply] at key
  rw [cohomologyPullback_apply, cohomologyPullback_apply, cohomologyδ_eq, cohomologyδ_eq,
    cohomologyMap_eq, cohomologyMap_eq]
  exact key

/-- The pullback map on cohomology commutes with the connecting maps of a short exact sequence
`S` of sheaves of modules on `X` whose pullback to `Y` is short exact, for instance when `g` is flat
(`AlgebraicGeometry.Scheme.Modules.preservesHomology_pullback_of_flat`). -/
theorem cohomologyPullback_cohomologyδ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hS' : (S.map (Scheme.Modules.pullback g)).ShortExact) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : Cohomology S.X₃ n₀) :
    g.cohomologyPullback S.X₁ n₁ (cohomologyδ hS n₀ n₁ h x) =
      cohomologyδ hS' n₀ n₁ h (g.cohomologyPullback S.X₃ n₀ x) := by
  simpa using g.cohomologyMap_cohomologyPullback_cohomologyδ hS hS' (𝟙 _) h x

/-- In degree zero, under the identification of `H⁰` with global sections, the pullback map on
cohomology is the pullback of global sections. -/
@[simp]
theorem cohomologyZeroEquiv_cohomologyPullback (M : X.Modules) (x : Cohomology M 0) :
    cohomologyZeroEquiv ((Scheme.Modules.pullback g).obj M) (g.cohomologyPullback M 0 x) =
      g.pullbackSections M ⊤ (cohomologyZeroEquiv M x) := by
  rw [cohomologyZeroEquiv_apply, cohomologyZeroEquiv_apply, cohomologyPullback_apply]
  refine (CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop
    ((toSheafPullbackComparison g).app M) _).symm.trans ?_
  refine (congrArg (((toSheafPullbackComparison g).app M).hom.app (op ⊤))
    (CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback (Opens.map g.base) isTerminalTop
      isTerminalTop ((toSheaf X).obj M) x)).trans ?_
  exact g.toSheafPullbackComparison_unit_apply M ⊤ _

/-- The base-linear identification of zeroth cohomology with global sections commutes with
pullback along any scheme morphism. -/
theorem cohomologyZeroBaseLinearEquiv_cohomologyPullback
    {R R' : Type u} [CommRing R] [CommRing R'] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
    (M : X.Modules) (x : Cohomology M 0) :
    cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M)
        (g.cohomologyPullback M 0 x) =
      g.pullbackSections M ⊤ (cohomologyZeroBaseLinearEquiv R X M x) := by
  rw [cohomologyZeroBaseLinearEquiv_apply, cohomologyZeroBaseLinearEquiv_apply,
    g.cohomologyZeroEquiv_cohomologyPullback]

/-- The pullback map on cohomology is semilinear for the action of global functions along
`g^♯ : Γ(X, 𝒪_X) ⟶ Γ(Y, 𝒪_Y)`. -/
theorem cohomologyPullback_smul (M : X.Modules) (n : ℕ) (r : Γ(X, ⊤)) (x : Cohomology M n) :
    g.cohomologyPullback M n (r • x) = g.appTop r • g.cohomologyPullback M n x := by
  rw [← Scheme.Modules.cohomologyMap_globalSectionsSmul_apply,
    ← Scheme.Modules.cohomologyMap_globalSectionsSmul_apply,
    g.cohomologyPullback_cohomologyMap, Scheme.Modules.pullback_map_globalSectionsSmul]

/-- If `g` lies over the map of spectra induced by `φ : R →+* R'`, pullback on
cohomology is semilinear over `φ` for the actions of the base rings. -/
theorem cohomologyPullback_base_smul
    {R R' : Type u} [CommRing R] [CommRing R'] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
    {φ : R →+* R'}
    (h : g ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of R')) ≫ Spec.map (CommRingCat.ofHom φ))
    (M : X.Modules) (n : ℕ) (r : R) (x : Cohomology M n) :
    g.cohomologyPullback M n (r • x) = φ r • g.cohomologyPullback M n x := by
  rw [base_smul_cohomology, base_smul_cohomology, g.cohomologyPullback_smul,
    appTop_baseRingToGlobalSections_of_comp_eq h]

/-- For a morphism `g` over `Spec R`, pullback on cohomology as an `R`-linear map
`Hⁿ(X, M) →ₗ[R] Hⁿ(Y, g^* M)`. -/
def cohomologyPullbackBaseLinear (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] [g.IsOver (Spec (.of R))] (M : X.Modules) (n : ℕ) :
    Cohomology M n →ₗ[R] Cohomology ((Scheme.Modules.pullback g).obj M) n where
  toFun := g.cohomologyPullback M n
  map_add' := map_add _
  map_smul' r x := by
    simpa only [RingHom.id_apply] using g.cohomologyPullback_base_smul (φ := RingHom.id R)
      (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, HomIsOver.comp_over]) M n r x

/-- The underlying map of `cohomologyPullbackBaseLinear` is the pullback on cohomology. -/
@[simp]
lemma cohomologyPullbackBaseLinear_apply (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] [g.IsOver (Spec (.of R))] (M : X.Modules) (n : ℕ)
    (x : Cohomology M n) :
    g.cohomologyPullbackBaseLinear R M n x = g.cohomologyPullback M n x :=
  (rfl)

section Opens

/-- Pullback `Hⁿ(U, M) ⟶ Hⁿ(g⁻¹ U, g^* M)` on the cohomology of an open subset. It is the
inverse image of extensions from the free abelian sheaf on `U`, followed by the comparison
from abelian inverse image to module pullback. -/
def cohomologyOnPullback (M : X.Modules) (n : ℕ) (U : X.Opens) :
    cohomologyOn M n U ⟶ cohomologyOn ((Scheme.Modules.pullback g).obj M) n (g ⁻¹ᵁ U) :=
  CategoryTheory.Sheaf.H'.pullback
      ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
      ((Opens.map g.base).freeYonedaSheafToSheafPullback _ _) ((toSheaf X).obj M) n (𝟙 _) ≫
    ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
      ((toSheafPullbackComparison g).app M)).app (op (g ⁻¹ᵁ U))

/-- Pullback over an open is the pullback of cohomology over the open `U` along the morphism of
sites, followed by the comparison from abelian inverse image to module pullback. -/
lemma cohomologyOnPullback_def (M : X.Modules) (n : ℕ) (U : X.Opens) :
    g.cohomologyOnPullback M n U =
      CategoryTheory.Sheaf.H'.pullback
          ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
          ((Opens.map g.base).freeYonedaSheafToSheafPullback _ _) ((toSheaf X).obj M) n (𝟙 _) ≫
        ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
          ((toSheafPullbackComparison g).app M)).app (op (g ⁻¹ᵁ U)) :=
  (rfl)

/-- Pullback over an open is abelian inverse image followed by the map from inverse image
to the underlying sheaf of the module pullback. -/
lemma cohomologyOnPullback_apply (M : X.Modules) (n : ℕ) (U : X.Opens)
    (x : cohomologyOn M n U) :
    g.cohomologyOnPullback M n U x =
      ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
        ((toSheafPullbackComparison g).app M)).app (op (g ⁻¹ᵁ U))
        (CategoryTheory.Sheaf.H'.pullback
          ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
          ((Opens.map g.base).freeYonedaSheafToSheafPullback _ _) ((toSheaf X).obj M) n (𝟙 _) x) :=
  (rfl)

/-- Pullback over the top open agrees with pullback of whole-scheme cohomology under
the terminal-open comparison. -/
lemma cohomologyOnTopIso_hom_cohomologyOnPullback (M : X.Modules) (n : ℕ)
    (x : cohomologyOn M n ⊤) :
    (cohomologyOnTopIso ((Scheme.Modules.pullback g).obj M) n).hom
        (g.cohomologyOnPullback M n ⊤ x) =
      g.cohomologyPullback M n ((cohomologyOnTopIso M n).hom x) := by
  let F := (toSheaf X).obj M
  let pb := (Opens.map g.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let c := (Opens.map g.base).freeYonedaSheafToSheafPullback
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let y : CategoryTheory.Sheaf.H'.{u} (pb.obj F) n ⊤ :=
    CategoryTheory.Sheaf.H'.pullback pb c F n (U := ⊤) (V := ⊤) (𝟙 _) x
  have h := ConcreteCategory.congr_hom
    ((CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH
      (Opens.grothendieckTopology Y) n isTerminalTop).hom.naturality
        ((toSheafPullbackComparison g).app M)) y
  rw [cohomologyOnPullback_apply, cohomologyPullback_apply]
  exact h.trans (congrArg (CategoryTheory.Sheaf.H.map ((toSheafPullbackComparison g).app M) n)
    (CategoryTheory.Sheaf.cohomologyPresheafObjIsoH_hom_pullback_sheafPullback (Opens.map g.base)
      isTerminalTop isTerminalTop F n x))

/-- Pullback over the top open commutes with the base-linear comparisons to whole-scheme
cohomology. The two comparisons may use different base rings. -/
lemma cohomologyOnTopBaseLinearEquiv_cohomologyOnPullback
    (R S : Type u) [CommRing R] [CommRing S] [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (M : X.Modules) (n : ℕ) (x : cohomologyOn M n ⊤) :
    cohomologyOnTopBaseLinearEquiv ((Scheme.Modules.pullback g).obj M) S n
        (g.cohomologyOnPullback M n ⊤ x) =
      g.cohomologyPullback M n (cohomologyOnTopBaseLinearEquiv M R n x) := by
  -- The preimage of the top open is definitionally the top open.
  let y : cohomologyOn ((Scheme.Modules.pullback g).obj M) n ⊤ :=
    g.cohomologyOnPullback M n ⊤ x
  exact (cohomologyOnTopBaseLinearEquiv_apply _ S n y).trans
    ((g.cohomologyOnTopIso_hom_cohomologyOnPullback M n x).trans
      (congrArg _ (cohomologyOnTopBaseLinearEquiv_apply M R n x).symm))

/-- A class of the whole scheme has zero pullback if and only if its pullback over the top open
vanishes, under the terminal-open comparison. -/
lemma cohomologyOnPullback_cohomologyOnTopIso_inv_eq_zero_iff (M : X.Modules) (n : ℕ)
    (x : Cohomology M n) :
    g.cohomologyOnPullback M n ⊤ ((cohomologyOnTopIso M n).inv x) = 0 ↔
      g.cohomologyPullback M n x = 0 := by
  have h := g.cohomologyOnTopIso_hom_cohomologyOnPullback M n ((cohomologyOnTopIso M n).inv x)
  rw [Iso.inv_hom_id_apply] at h
  rw [← h]
  -- The class lives over `g ⁻¹ᵁ ⊤`, which is `⊤` by definition.
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (cohomologyOnTopIso ((Scheme.Modules.pullback g).obj M) n).hom).1).symm

/-- Pullback on the cohomology of opens is natural in the coefficient module. -/
@[reassoc]
lemma cohomologyOnMap_comp_cohomologyOnPullback {M N : X.Modules} (α : M ⟶ N)
    (n : ℕ) (U : X.Opens) :
    cohomologyOnMap α n U ≫ g.cohomologyOnPullback N n U =
      g.cohomologyOnPullback M n U ≫
        cohomologyOnMap ((Scheme.Modules.pullback g).map α) n (g ⁻¹ᵁ U) := by
  let pb := (Opens.map g.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let c := (Opens.map g.base).freeYonedaSheafToSheafPullback
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let HX := CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n
  let HY := CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology Y) n
  -- The older cohomology maps use the raw forgetful functor. Use its packaged form throughout
  -- this naturality square so that the intermediate sheaf objects have the same expressions.
  change (HX.map ((toSheaf X).map α)).app (op U) ≫
      (CategoryTheory.Sheaf.H'.pullback pb c ((toSheaf X).obj N) n (𝟙 _) ≫
        (HY.map ((toSheafPullbackComparison g).app N)).app (op (g ⁻¹ᵁ U))) =
    (CategoryTheory.Sheaf.H'.pullback pb c ((toSheaf X).obj M) n (𝟙 _) ≫
      (HY.map ((toSheafPullbackComparison g).app M)).app (op (g ⁻¹ᵁ U))) ≫
        (HY.map ((toSheaf Y).map ((Scheme.Modules.pullback g).map α))).app (op (g ⁻¹ᵁ U))
  rw [CategoryTheory.Sheaf.H'.pullback_naturality_assoc]
  have hn := congrArg (fun φ ↦ (HY.map φ).app
    (op (g ⁻¹ᵁ U))) ((toSheafPullbackComparison g).naturality α)
  simpa only [Functor.comp_map, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    using congrArg (fun φ ↦ CategoryTheory.Sheaf.H'.pullback pb c
      ((toSheaf X).obj M) n (𝟙 _) ≫ φ) hn

/-- Pullback on the cohomology of opens commutes with restriction. -/
@[reassoc]
lemma cohomologyOnRes_comp_cohomologyOnPullback (M : X.Modules) (n : ℕ) {U V : X.Opens}
    (h : U ≤ V) :
    cohomologyOnRes M n h ≫ g.cohomologyOnPullback M n U =
      g.cohomologyOnPullback M n V ≫
        cohomologyOnRes ((Scheme.Modules.pullback g).obj M) n (g.preimage_mono h) := by
  let pb := (Opens.map g.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let c := (Opens.map g.base).freeYonedaSheafToSheafPullback
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let β := (CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
    ((toSheafPullbackComparison g).app M)
  -- As in coefficient naturality, express the cohomology maps through the packaged functor.
  change (((toSheaf X).obj M).cohomologyPresheaf n).map (homOfLE h).op ≫
      (CategoryTheory.Sheaf.H'.pullback pb c ((toSheaf X).obj M) n (𝟙 _) ≫ β.app _) =
    (CategoryTheory.Sheaf.H'.pullback pb c ((toSheaf X).obj M) n (𝟙 _) ≫ β.app _) ≫
      (((toSheaf Y).obj ((Scheme.Modules.pullback g).obj M)).cohomologyPresheaf n).map
        ((Opens.map g.base).map (homOfLE h)).op
  have hn := β.naturality ((Opens.map g.base).map (homOfLE h)).op
  dsimp only [Functor.comp_obj, CategoryTheory.Sheaf.cohomologyPresheaf] at hn ⊢
  rw [← Category.assoc, CategoryTheory.Sheaf.H'.map_comp_pullback,
    Category.assoc, ← hn, ← Category.assoc,
    CategoryTheory.Sheaf.H'.pullback_comp_map]
  simp

/-- A class of `Hⁿ(Y, N)` which vanishes over the inverse image under `f : Y ⟶ B` of every affine
open of `B` is killed by pullback along every morphism `s : Z ⟶ Y` which `f` maps to one point. -/
theorem cohomologyOnPullback_eq_zero_of_comp_apply_eq {B Z : Scheme.{u}} (f : Y ⟶ B)
    (N : Y.Modules) (n : ℕ) {c : cohomologyOn N n ⊤}
    (hc : ∀ V : B.Opens, IsAffineOpen V → cohomologyOnRes N n (le_top : f ⁻¹ᵁ V ≤ ⊤) c = 0)
    (s : Z ⟶ Y) (b₀ : B) (hs : ∀ z, f (s z) = b₀) :
    s.cohomologyOnPullback N n ⊤ c = 0 := by
  obtain ⟨V₀, hV₀, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (x := b₀) (U := ⊤) trivial
  have htop : s ⁻¹ᵁ f ⁻¹ᵁ V₀ = ⊤ := by
    refine top_le_iff.1 fun z _ ↦ ?_
    rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage, hs]
    exact hmem
  have e := ConcreteCategory.congr_hom
    (cohomologyOnRes_comp_cohomologyOnPullback s N n (le_top : f ⁻¹ᵁ V₀ ≤ ⊤)) c
  simp only [ConcreteCategory.comp_apply] at e
  rw [hc V₀ hV₀, map_zero] at e
  -- Both opens are all of `Z`, so the restriction between them is invertible.
  have e₃ := congrArg (cohomologyOnRes ((Scheme.Modules.pullback s).obj N) n
    (U := s ⁻¹ᵁ ⊤) (le_top.trans htop.ge)) e
  rw [map_zero, ← ConcreteCategory.comp_apply, cohomologyOnRes_comp, cohomologyOnRes_refl] at e₃
  exact e₃.symm

/-- Pullback on the cohomology of the opens of `X`, as a morphism from the cohomology presheaf
`U ↦ Hⁿ(U, M)` to the presheaf `U ↦ Hⁿ(g⁻¹ U, g^* M)`. -/
def cohomologyPresheafPullback (M : X.Modules) (n : ℕ) :
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).cohomologyPresheaf n ⟶
      (Opens.map g.base).op ⋙
        ((SheafOfModules.toSheaf Y.ringCatSheaf).obj
          ((Scheme.Modules.pullback g).obj M)).cohomologyPresheaf n where
  app U := g.cohomologyOnPullback M n U.unop
  naturality U V i := by
    exact g.cohomologyOnRes_comp_cohomologyOnPullback M n (leOfHom i.unop)

/-- The components of `cohomologyPresheafPullback` are pullback on the cohomology of opens. -/
@[simp]
lemma cohomologyPresheafPullback_app (M : X.Modules) (n : ℕ) (U : X.Opensᵒᵖ) :
    (g.cohomologyPresheafPullback M n).app U = g.cohomologyOnPullback M n U.unop :=
  (rfl)

/-- Pullback on the cohomology of an open is semilinear over global functions. -/
lemma cohomologyOnPullback_smul (M : X.Modules) (n : ℕ) (U : X.Opens)
    (r : Γ(X, ⊤)) (x : cohomologyOn M n U) :
    g.cohomologyOnPullback M n U (r • x) =
      g.appTop r • g.cohomologyOnPullback M n U x := by
  rw [Scheme.Modules.cohomologyOn_smul_def, Scheme.Modules.cohomologyOn_smul_def,
    ← ConcreteCategory.comp_apply, cohomologyOnMap_comp_cohomologyOnPullback,
    ConcreteCategory.comp_apply, Scheme.Modules.pullback_map_globalSectionsSmul]

/-- If `g` lies over the map of spectra induced by `φ : R →+* R'`, pullback on
the cohomology of an open is semilinear over `φ` for the actions of the base rings. -/
theorem cohomologyOnPullback_base_smul
    {R R' : Type u} [CommRing R] [CommRing R'] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
    {φ : R →+* R'}
    (h : g ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of R')) ≫ Spec.map (CommRingCat.ofHom φ))
    (M : X.Modules) (n : ℕ) (U : X.Opens) (r : R) (x : cohomologyOn M n U) :
    g.cohomologyOnPullback M n U (r • x) = φ r • g.cohomologyOnPullback M n U x := by
  rw [base_smul_cohomologyOn, base_smul_cohomologyOn, g.cohomologyOnPullback_smul,
    appTop_baseRingToGlobalSections_of_comp_eq h]

/-- Pullback on the cohomology of an open as a semilinear map over global functions. -/
def cohomologyOnPullbackSemilinear (M : X.Modules) (n : ℕ) (U : X.Opens) :
    cohomologyOn M n U →ₛₗ[g.appTop.hom]
      cohomologyOn ((Scheme.Modules.pullback g).obj M) n (g ⁻¹ᵁ U) where
  toFun := g.cohomologyOnPullback M n U
  map_add' := map_add _
  map_smul' := g.cohomologyOnPullback_smul M n U

@[simp]
lemma cohomologyOnPullbackSemilinear_apply (M : X.Modules) (n : ℕ) (U : X.Opens)
    (x : cohomologyOn M n U) :
    g.cohomologyOnPullbackSemilinear M n U x = g.cohomologyOnPullback M n U x :=
  (rfl)

/-- In degree zero pullback on the cohomology of an open is pullback of sections. -/
@[simp]
lemma cohomologyOnZeroEquiv_cohomologyOnPullback (M : X.Modules) (U : X.Opens)
    (x : cohomologyOn M 0 U) :
    Scheme.Modules.cohomologyOnZeroEquiv ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
        (g.cohomologyOnPullback M 0 U x) =
      g.pullbackSections M U (Scheme.Modules.cohomologyOnZeroEquiv M U x) := by
  rw [cohomologyOnZeroEquiv_apply ((Scheme.Modules.pullback g).obj M),
    cohomologyOnZeroEquiv_apply M, cohomologyOnPullback_apply]
  let pb := (Opens.map g.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let c := (Opens.map g.base).freeYonedaSheafToSheafPullback
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  -- The site formulas use the packaged underlying sheaf, whereas `cohomologyOnZeroEquiv`
  -- uses the raw forgetful functor. Align both the class and the section equivalences.
  change ((toSheaf X).obj M).H' 0 U at x
  change TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv
      ((toSheaf Y).obj ((Scheme.Modules.pullback g).obj M)) (g ⁻¹ᵁ U)
      (((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ 0).map
        ((toSheafPullbackComparison g).app M)).app _
        (CategoryTheory.Sheaf.H'.pullback pb c ((toSheaf X).obj M) 0 (𝟙 _) x)) =
    g.pullbackSections M U
      (TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv ((toSheaf X).obj M) U x)
  refine (TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_right
    ((toSheafPullbackComparison g).app M) (g ⁻¹ᵁ U) _).trans ?_
  have hx := CategoryTheory.Sheaf.H'.cohomologyZeroSectionsEquiv_pullback_sheafPullback
    (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology Y)
    (Opens.map g.base) ((toSheaf X).obj M) (𝟙 ((Opens.map g.base).obj U)) x
  simp only [op_id] at hx
  -- The identity restriction is over `g⁻¹ U`, also written `(Opens.map g.base).obj U`.
  erw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hx
  refine (congrArg (((toSheafPullbackComparison g).app M).hom.app (op (g ⁻¹ᵁ U))) hx).trans ?_
  exact g.toSheafPullbackComparison_unit_apply M U _

/-- Pullback commutes with the connecting maps of the Mayer–Vietoris sequences for two opens
and their inverse images. No flatness or quasi-coherence hypothesis is required. -/
lemma cohomologyOnPullback_mayerVietorisδ (M : X.Modules) (U V : X.Opens)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : cohomologyOn M n₀ (U ⊓ V)) :
    g.cohomologyOnPullback M n₁ (U ⊔ V) (mayerVietorisδ M U V n₀ n₁ h x) =
      mayerVietorisδ ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)
        n₀ n₁ h (g.cohomologyOnPullback M n₀ (U ⊓ V) x) := by
  let ψ : (Opens.mayerVietorisSquare (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).toSquare ⟶
      (Opens.mayerVietorisSquare U V).toSquare.map (Opens.map g.base) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      τ₄ := 𝟙 _ }
  have hδ := CategoryTheory.Sheaf.H'.δ_comp_pullback
    ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
    ((Opens.map g.base).freeYonedaSheafToSheafPullback _ _)
    (Opens.mayerVietorisSquare U V) (Opens.mayerVietorisSquare (g ⁻¹ᵁ U) (g ⁻¹ᵁ V))
    ψ ((toSheaf X).obj M) n₀ n₁ h
  rw [cohomologyOnPullback_apply, cohomologyOnPullback_apply]
  exact (congrArg (((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n₁).map
    ((toSheafPullbackComparison g).app M)).app _) (ConcreteCategory.congr_hom hδ x)).trans
      (ConcreteCategory.congr_hom
        ((Opens.mayerVietorisSquare (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).δ_naturality_right _
          ((toSheafPullbackComparison g).app M) n₀ n₁ h) _)

end Opens

end AlgebraicGeometry.Scheme.Hom
