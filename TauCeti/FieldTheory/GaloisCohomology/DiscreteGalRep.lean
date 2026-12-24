/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.SMulCommClass
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
public import TauCeti.Topology.Algebra.MulAction.Discrete

/-!
# Discrete Galois modules as `TopRep` objects

Continuous Galois cohomology on `Field.absoluteGaloisGroup F` uses bundled representations
`A : TopRep R (Field.absoluteGaloisGroup F)` (and in particular `A : TauCeti.GalRep n F`, that is,
`TopRep (ZMod n) (Field.absoluteGaloisGroup F)`) with Mathlib's `continuousCohomology`. Arithmetic
applications—such as `(Fˢ)ˣ` for the Brauer group, Kummer modules, elliptic-curve torsion, and
unramified local duality—instead work with discrete `AbsoluteGaloisGroup F`-modules `M` equipped
with a `Module R M` instance and explicit low-degree cohomology `H⁰`, `H¹`, `H²`.

This file builds the shared bridge between the two for an arbitrary field `F` and topological scalar
ring `R`:

* `TauCeti.GalRep`: `TopRep (ZMod n) (Field.absoluteGaloisGroup F)`.
* `TauCeti.galRepOfModule`: restricts the `AbsoluteGaloisGroup F`-action on a discrete `R`-module
  `M` along `TauCeti.absoluteGaloisGroupRestrictEquiv F` to obtain an object of
  `TopRep R (Field.absoluteGaloisGroup F)`, together with `galRepOfModuleEquiv`,
  `galRepOfModuleEquiv_smul`, and `galRepOfModuleH0Equiv` / `H1Equiv` / `H2Equiv`.
* `TauCeti.galRepOfModuleMap`: the morphism of an equivariant `R`-linear map, with
  `galRepOfModuleH1Equiv_explicitCoeff1` its effect on degree-one cohomology.
* `TauCeti.galRepOfModuleIso`: the isomorphism of an equivariant `R`-linear equivalence.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology

universe u

/-- **Coefficient objects for the absolute Galois group with `ZMod n` scalars**: topological
representations of `G_F = Field.absoluteGaloisGroup F` over `ZMod n`, on which Mathlib's
`continuousCohomology` is defined. -/
abbrev GalRep (n : ℕ) (F : Type u) [Field F] : Type (u + 1) :=
  TopRep.{u} (ZMod n) (Field.absoluteGaloisGroup F)

section Module

variable (R : Type*) [Ring R] [TopologicalSpace R] (F : Type u) [Field F]
  (M : Type u) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup F) M] [SMulCommClass (AbsoluteGaloisGroup F) R M]
  [ContinuousSMul R M]

/-- **Bundle a discrete `AbsoluteGaloisGroup F`-module with an `R`-module structure as an object of
`TopRep R (Field.absoluteGaloisGroup F)`**, restricting the Galois action along
`TauCeti.absoluteGaloisGroupRestrictEquiv F`. -/
def galRepOfModule : TopRep.{u} R (Field.absoluteGaloisGroup F) :=
  TopRep.res
    (absoluteGaloisGroupRestrictEquiv F : Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)
    (ofDiscreteModule R (AbsoluteGaloisGroup F) M)

/-- The carrier of `galRepOfModule R F M` has the discrete topology. -/
instance : DiscreteTopology (galRepOfModule R F M).V :=
  inferInstanceAs (DiscreteTopology M)

/-- The coefficient dictionary `M ≃+ (galRepOfModule R F M).V`. -/
def galRepOfModuleEquiv : M ≃+ (galRepOfModule R F M).V :=
  AddEquiv.refl M

/-- The coefficient dictionary commutes with the scalars. -/
@[simp]
theorem galRepOfModuleEquiv_map_smul (c : R) (x : M) :
    galRepOfModuleEquiv R F M (c • x) = c • galRepOfModuleEquiv R F M x :=
  (rfl)

/-- Finiteness of `(galRepOfModule R F M).V` when `M` is finite. -/
instance [Finite M] : Finite (galRepOfModule R F M).V :=
  Finite.of_equiv M (galRepOfModuleEquiv R F M).toEquiv

/-- **The coefficient dictionary is equivariant**: `g ∈ Field.absoluteGaloisGroup F` acts on
`galRepOfModule R F M` as its restriction to the separable closure acts on `M`. -/
@[simp]
theorem galRepOfModuleEquiv_smul (g : Field.absoluteGaloisGroup F) (x : M) :
    galRepOfModuleEquiv R F M (absoluteGaloisGroupRestrictEquiv F g • x) =
      (galRepOfModule R F M).ρ g (galRepOfModuleEquiv R F M x) :=
  (ofDiscreteModule_ρ_apply_apply (R := R)
      (absoluteGaloisGroupRestrictEquiv F g) x).symm.trans
    (ContRepresentation.restrict_apply_apply
      (ofDiscreteModule R (AbsoluteGaloisGroup F) M).ρ
      (absoluteGaloisGroupRestrictEquiv F :
        Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F) g x).symm

section Map

variable {R F M} {N P : Type u} [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [DiscreteTopology N] [DistribMulAction (AbsoluteGaloisGroup F) N]
  [SMulCommClass (AbsoluteGaloisGroup F) R N] [ContinuousSMul R N]
  [AddCommGroup P] [Module R P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (AbsoluteGaloisGroup F) P] [SMulCommClass (AbsoluteGaloisGroup F) R P]
  [ContinuousSMul R P]

/-- Morphisms out of `galRepOfModule R F M` are determined by their values on `M`. -/
theorem galRepOfModule_hom_ext {X : TopRep.{u} R (Field.absoluteGaloisGroup F)}
    {f g : galRepOfModule R F M ⟶ X}
    (h : ∀ x, f.hom (galRepOfModuleEquiv R F M x) = g.hom (galRepOfModuleEquiv R F M x)) :
    f = g :=
  TopRep.hom_ext <| DFunLike.ext _ _ <| (galRepOfModuleEquiv R F M).surjective.forall.2 h

/-- The morphism of representations of `Field.absoluteGaloisGroup F` given by an
`AbsoluteGaloisGroup F`-equivariant `R`-linear map of discrete modules. -/
def galRepOfModuleMap (f : M →ₗ[R] N)
    (hf : ∀ (g : AbsoluteGaloisGroup F) (x : M), f (g • x) = g • f x) :
    galRepOfModule R F M ⟶ galRepOfModule R F N :=
  (TopRep.resFunctor
    (absoluteGaloisGroupRestrictEquiv F : Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)).map
      (ofDiscreteModuleMap f hf)

/-- `galRepOfModuleMap f hf` acts on underlying modules as `f`. -/
@[simp]
theorem galRepOfModuleMap_hom_galRepOfModuleEquiv (f : M →ₗ[R] N)
    (hf : ∀ (g : AbsoluteGaloisGroup F) (x : M), f (g • x) = g • f x) (x : M) :
    (galRepOfModuleMap f hf).hom (galRepOfModuleEquiv R F M x) =
      galRepOfModuleEquiv R F N (f x) :=
  (rfl)

@[simp]
theorem galRepOfModuleMap_id :
    galRepOfModuleMap (LinearMap.id (R := R) (M := M)) (fun _ _ ↦ rfl) =
      𝟙 (galRepOfModule R F M) :=
  (rfl)

/-- `galRepOfModuleMap` preserves composition. -/
@[simp]
theorem galRepOfModuleMap_comp_galRepOfModuleMap (f : M →ₗ[R] N)
    (hf : ∀ (g : AbsoluteGaloisGroup F) (x : M), f (g • x) = g • f x) (f' : N →ₗ[R] P)
    (hf' : ∀ (g : AbsoluteGaloisGroup F) (x : N), f' (g • x) = g • f' x) :
    galRepOfModuleMap f hf ≫ galRepOfModuleMap f' hf' =
      galRepOfModuleMap (f'.comp f) (fun g x ↦ by simp only [LinearMap.comp_apply, hf, hf']) :=
  (rfl)

/-- The isomorphism of representations of `Field.absoluteGaloisGroup F` given by an
`AbsoluteGaloisGroup F`-equivariant `R`-linear equivalence of discrete modules. -/
def galRepOfModuleIso (e : M ≃ₗ[R] N)
    (he : ∀ (g : AbsoluteGaloisGroup F) (x : M), e (g • x) = g • e x) :
    galRepOfModule R F M ≅ galRepOfModule R F N where
  hom := galRepOfModuleMap (e : M →ₗ[R] N) he
  inv := galRepOfModuleMap (e.symm : N →ₗ[R] M) fun g x ↦ by
    simp [e.symm_apply_eq, he]
  hom_inv_id := by
    rw [galRepOfModuleMap_comp_galRepOfModuleMap]
    simp only [LinearEquiv.symm_comp, galRepOfModuleMap_id]
  inv_hom_id := by
    rw [galRepOfModuleMap_comp_galRepOfModuleMap]
    simp only [LinearEquiv.comp_symm, galRepOfModuleMap_id]

@[simp]
theorem galRepOfModuleIso_hom (e : M ≃ₗ[R] N)
    (he : ∀ (g : AbsoluteGaloisGroup F) (x : M), e (g • x) = g • e x) :
    (galRepOfModuleIso e he).hom = galRepOfModuleMap (e : M →ₗ[R] N) he :=
  (rfl)

@[simp]
theorem galRepOfModuleIso_inv (e : M ≃ₗ[R] N)
    (he : ∀ (g : AbsoluteGaloisGroup F) (x : M), e (g • x) = g • e x) :
    (galRepOfModuleIso e he).inv =
      galRepOfModuleMap (e.symm : N →ₗ[R] M) (fun g x ↦ by simp [e.symm_apply_eq, he]) :=
  (rfl)

end Map

attribute [local instance] TopRep.distribMulAction

/-- **Degree-zero cohomology comparison** between explicit `H⁰(AbsoluteGaloisGroup F, M)` and
`continuousCohomology 0 (galRepOfModule R F M)`. -/
def galRepOfModuleH0Equiv :
    H0 (AbsoluteGaloisGroup F) M ≃+ continuousCohomology 0 (galRepOfModule R F M) :=
  ((AddEquiv.ofBijective
      (explicitMap0 (AbsoluteGaloisGroup F) M
        (absoluteGaloisGroupRestrictEquiv F :
          Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)
        (galRepOfModuleEquiv R F M).toAddMonoidHom
        fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
          (TopRep.distribMulAction_smul _ g _).symm)
      (explicitMap0_bijective (AbsoluteGaloisGroup F) M
        (absoluteGaloisGroupRestrictEquiv F :
          Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)
        (absoluteGaloisGroupRestrictEquiv F).surjective
        (galRepOfModuleEquiv R F M).toAddMonoidHom
        (galRepOfModuleEquiv R F M).bijective
        fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
          (TopRep.distribMulAction_smul _ g _).symm)).trans
    (explicitH0IsoContinuousCohomology (Field.absoluteGaloisGroup F)
      (galRepOfModule R F M).V).toContinuousLinearEquiv.toAddEquiv).trans
    (ofDiscreteModuleRestrictScalarsIntEquiv (galRepOfModule R F M) 0)

/-- `galRepOfModuleH0Equiv` is pullback along `absoluteGaloisGroupRestrictEquiv F`
followed by the degree-zero comparison with canonical continuous cohomology. -/
theorem galRepOfModuleH0Equiv_apply (x : H0 (AbsoluteGaloisGroup F) M) :
    galRepOfModuleH0Equiv R F M x =
      ofDiscreteModuleRestrictScalarsIntEquiv (galRepOfModule R F M) 0
        ((explicitH0IsoContinuousCohomology (Field.absoluteGaloisGroup F)
            (galRepOfModule R F M).V).hom
          (explicitMap0 (AbsoluteGaloisGroup F) M
            (absoluteGaloisGroupRestrictEquiv F :
              Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)
            (galRepOfModuleEquiv R F M).toAddMonoidHom
            (fun g m ↦ (galRepOfModuleEquiv_smul R F M g m).trans
              (TopRep.distribMulAction_smul _ g _).symm) x)) :=
  (rfl)

variable [ContinuousSMul (AbsoluteGaloisGroup F) M]

/-- `galRepOfModule R F M` is smooth and discrete when `AbsoluteGaloisGroup F` acts continuously
on `M`. -/
theorem isSmoothDiscrete_galRepOfModule :
    IsSmoothDiscrete R (galRepOfModule R F M) :=
  (ofDiscreteModule_isSmoothDiscrete R (AbsoluteGaloisGroup F) M).res
    (absoluteGaloisGroupRestrictEquiv F).continuous

/-- `Fact` instance for `isSmoothDiscrete_galRepOfModule`. -/
instance : Fact (IsSmoothDiscrete R (galRepOfModule R F M)) :=
  ⟨isSmoothDiscrete_galRepOfModule R F M⟩

attribute [local instance] TopRep.distribMulAction

/-- The action of `Field.absoluteGaloisGroup F` on `galRepOfModule R F M` is continuous. -/
instance : ContinuousSMul (Field.absoluteGaloisGroup F) (galRepOfModule R F M).V :=
  (isSmoothDiscrete_galRepOfModule R F M).continuousSMul

/-- **Degree-one cohomology comparison** between explicit `H¹(AbsoluteGaloisGroup F, M)` and
`continuousCohomology 1 (galRepOfModule R F M)`. -/
def galRepOfModuleH1Equiv :
    H1 (AbsoluteGaloisGroup F) M ≃+ continuousCohomology 1 (galRepOfModule R F M) :=
  (explicitMap1Equiv (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
      (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F)
      (galRepOfModuleEquiv R F M) continuous_of_discreteTopology
      continuous_of_discreteTopology
      fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
        (TopRep.distribMulAction_smul _ g _).symm).trans
    (galRepOfModule R F M).explicitH1AddEquivContinuousCohomologyOfDiscrete

/-- `galRepOfModuleH1Equiv` is degree-one pullback along
`absoluteGaloisGroupRestrictEquiv F` followed by the comparison with canonical continuous
cohomology. -/
theorem galRepOfModuleH1Equiv_apply (x : H1 (AbsoluteGaloisGroup F) M) :
    galRepOfModuleH1Equiv R F M x =
      (galRepOfModule R F M).explicitH1AddEquivContinuousCohomologyOfDiscrete
        (explicitMap1 (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
          (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F).toContinuousMonoidHom
          (galRepOfModuleEquiv R F M).toAddMonoidHom continuous_of_discreteTopology
          (fun g m ↦ (galRepOfModuleEquiv_smul R F M g m).trans
            (TopRep.distribMulAction_smul _ g _).symm) x) := by
  rw [galRepOfModuleH1Equiv, AddEquiv.trans_apply, explicitMap1Equiv_apply]

variable {R F M} in
/-- **`galRepOfModuleH1Equiv` is natural in the module**: it carries the map on explicit `H¹` of an
equivariant `R`-linear map `f` to the map induced by `galRepOfModuleMap f` on
`continuousCohomology 1`. -/
theorem galRepOfModuleH1Equiv_explicitCoeff1 {N : Type u} [AddCommGroup N] [Module R N]
    [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction (AbsoluteGaloisGroup F) N]
    [SMulCommClass (AbsoluteGaloisGroup F) R N] [ContinuousSMul R N]
    [ContinuousSMul (AbsoluteGaloisGroup F) N] (f : M →ₗ[R] N)
    (g : M →+[AbsoluteGaloisGroup F] N) (hfg : ∀ x, f x = g x)
    (x : H1 (AbsoluteGaloisGroup F) M) :
    galRepOfModuleH1Equiv R F N (explicitCoeff1 _ M g continuous_of_discreteTopology x) =
      ((continuousCohomologyFunctor _ _ 1).map
        (galRepOfModuleMap f fun σ x ↦ by rw [hfg, hfg, map_smul])).hom
          (galRepOfModuleH1Equiv R F M x) := by
  rw [galRepOfModuleH1Equiv_apply, galRepOfModuleH1Equiv_apply, continuousCohomologyFunctor_map,
    explicitCoeff1_eq_explicitMap1]
  refine Eq.trans (congrArg _ ?_)
    (TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete_map _ _ _ _
      ((galRepOfModuleEquiv R F N).toAddMonoidHom.comp
        ((g : M →+ N).comp (galRepOfModuleEquiv R F M).symm.toAddMonoidHom))
      (fun m ↦ ?_) _).symm
  · exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by ext; rfl) (by ext; simp) x
  · obtain ⟨m, rfl⟩ := (galRepOfModuleEquiv R F M).surjective m
    exact (galRepOfModuleMap_hom_galRepOfModuleEquiv f _ m).trans (by simp [hfg])

/-- **Degree-two cohomology comparison** between explicit `H²(AbsoluteGaloisGroup F, M)` and
`continuousCohomology 2 (galRepOfModule R F M)`. -/
def galRepOfModuleH2Equiv :
    H2 (AbsoluteGaloisGroup F) M ≃+ continuousCohomology 2 (galRepOfModule R F M) :=
  (explicitMap2Equiv (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
      (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F)
      (galRepOfModuleEquiv R F M) continuous_of_discreteTopology
      continuous_of_discreteTopology
      fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
        (TopRep.distribMulAction_smul _ g _).symm).trans
    (galRepOfModule R F M).explicitH2AddEquivContinuousCohomologyOfDiscrete

/-- `galRepOfModuleH2Equiv` is degree-two pullback along
`absoluteGaloisGroupRestrictEquiv F` followed by the comparison with canonical continuous
cohomology. -/
theorem galRepOfModuleH2Equiv_apply (x : H2 (AbsoluteGaloisGroup F) M) :
    galRepOfModuleH2Equiv R F M x =
      (galRepOfModule R F M).explicitH2AddEquivContinuousCohomologyOfDiscrete
        (explicitMap2 (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
          (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F).toContinuousMonoidHom
          (galRepOfModuleEquiv R F M).toAddMonoidHom continuous_of_discreteTopology
          (fun g m ↦ (galRepOfModuleEquiv_smul R F M g m).trans
            (TopRep.distribMulAction_smul _ g _).symm) x) := by
  rw [galRepOfModuleH2Equiv, AddEquiv.trans_apply, explicitMap2Equiv_apply]

end Module

end TauCeti
