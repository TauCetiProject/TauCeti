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
* `TauCeti.map_smul_of_hom_galRepOfModule` and `TauCeti.resMap_galRepOfModuleH2Equiv`: for fields
  `K` and `L` and corresponding homomorphisms `φ : G_L → G_K` and `ψ : Gal(Lˢ/L) → Gal(Kˢ/K)`, the
  map under a morphism of coefficients along `φ` is equivariant along `ψ`, and in degree two
  Mathlib's map `resMap` is the pullback along `ψ` on the explicit models.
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

section Naturality

variable {K L : Type u} [Field K] [Field L]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]

attribute [local instance] TopRep.distribMulAction

omit [ContinuousSMul (AbsoluteGaloisGroup K) M] in
/-- Let `φ : G_L → G_K` be a homomorphism that corresponds to the map
`ψ : Gal(Lˢ/L) → Gal(Kˢ/K)` under restriction to the separable closures. Let `F` be a morphism of
coefficients along `φ` with underlying map `f : M → N`. Then `f` is equivariant along `ψ`. -/
theorem map_smul_of_hom_galRepOfModule (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    {N : Type u} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [SMulCommClass (AbsoluteGaloisGroup L) R N]
    [ContinuousSMul R N]
    {φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K}
    {ψ : AbsoluteGaloisGroup L → AbsoluteGaloisGroup K}
    (hφψ : ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (φ g) = ψ (absoluteGaloisGroupRestrictEquiv L g))
    (F : TopRep.res φ (galRepOfModule R K M) ⟶ galRepOfModule R L N)
    (f : M → N)
    (hFf : ∀ m, F.hom (galRepOfModuleEquiv R K M m) = galRepOfModuleEquiv R L N (f m))
    (g : AbsoluteGaloisGroup L) (m : M) :
    f (ψ g • m) = g • f m := by
  obtain ⟨h, rfl⟩ := (absoluteGaloisGroupRestrictEquiv L).surjective g
  refine (galRepOfModuleEquiv R L N).injective ?_
  rw [← hφψ, ← hFf, galRepOfModuleEquiv_smul, galRepOfModuleEquiv_smul, ← hFf]
  exact (congrArg F.hom
    (ContRepresentation.restrict_apply_apply (galRepOfModule R K M).ρ φ h _).symm).trans
      (TopRep.hom_comm_apply F h _)

/-- **Naturality of the comparison of the two models in degree two.** Let `φ : G_L → G_K` and
`ψ : Gal(Lˢ/L) → Gal(Kˢ/K)` be continuous homomorphisms that correspond under restriction to the
separable closures. Let `F` be a morphism of coefficients along `φ` with underlying additive map
`f`. Then `resMap` of `F` on canonical continuous cohomology is the pullback along `ψ` and `f` on
the explicit models. For a field extension `L/K` this applies to
`φ = Field.absoluteGaloisGroup.map (algebraMap K L)` and `ψ = absoluteGaloisGroupMap τ` for an
embedding `τ` as in `TauCeti.exists_absoluteGaloisGroupMap_eq_map`. -/
theorem resMap_galRepOfModuleH2Equiv
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    {N : Type u} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [SMulCommClass (AbsoluteGaloisGroup L) R N]
    [ContinuousSMul R N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    {φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K}
    {ψ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K}
    (hφψ : ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (φ g) = ψ (absoluteGaloisGroupRestrictEquiv L g))
    (F : TopRep.res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
      (galRepOfModule R K M) ⟶ galRepOfModule R L N)
    (f : M →+ N)
    (hFf : ∀ m, F.hom (galRepOfModuleEquiv R K M m) = galRepOfModuleEquiv R L N (f m))
    (x : H2 (AbsoluteGaloisGroup K) M) :
    (_root_.ContinuousCohomology.resMap φ F 2).hom (galRepOfModuleH2Equiv R K M x) =
      galRepOfModuleH2Equiv R L N (explicitMap2 (AbsoluteGaloisGroup K) M
        (AbsoluteGaloisGroup L) N ψ f continuous_of_discreteTopology
        (map_smul_of_hom_galRepOfModule R
          (φ := (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K))
          (ψ := ⇑ψ) hφψ F f hFf) x) := by
  have hf := map_smul_of_hom_galRepOfModule R
    (φ := (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)) (ψ := ⇑ψ) hφψ F f hFf
  let X : TopRep R (Field.absoluteGaloisGroup K) := galRepOfModule R K M
  let Y : TopRep R (Field.absoluteGaloisGroup L) := galRepOfModule R L N
  have : ContinuousSMul (Field.absoluteGaloisGroup K) X.V :=
    (isSmoothDiscrete_galRepOfModule R K M).continuousSMul
  have : ContinuousSMul (Field.absoluteGaloisGroup L) Y.V :=
    (isSmoothDiscrete_galRepOfModule R L N).continuousSMul
  let eM : M ≃+ X.V := galRepOfModuleEquiv R K M
  let eN : N ≃+ Y.V := galRepOfModuleEquiv R L N
  let q : X.V →+ Y.V := (eN.toAddMonoidHom.comp f).comp eM.symm.toAddMonoidHom
  have hF (m : X.V) : F.hom m = q m := by
    obtain ⟨m, rfl⟩ := eM.surjective m
    exact (hFf m).trans (congrArg (fun k ↦ eN (f k)) (eM.symm_apply_apply m).symm)
  let r := (absoluteGaloisGroupRestrictEquiv K).toContinuousMonoidHom
  let s := (absoluteGaloisGroupRestrictEquiv L).toContinuousMonoidHom
  have h₀ (g : Field.absoluteGaloisGroup K) (m : M) : eM.toAddMonoidHom (r g • m) =
      g • eM.toAddMonoidHom m :=
    (galRepOfModuleEquiv_smul R K M g m).trans (TopRep.distribMulAction_smul _ g _).symm
  have h₁ (g : Field.absoluteGaloisGroup L) (m : X.V) : q (φ g • m) = g • q m := by
    rw [← hF, ← hF, TopRep.distribMulAction_smul, TopRep.distribMulAction_smul]
    exact (congrArg F.hom (ContRepresentation.restrict_apply_apply X.ρ
      (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) g m).symm).trans
        (TopRep.hom_comm_apply F g m)
  have h₂ (g : Field.absoluteGaloisGroup L) (n : N) : eN.toAddMonoidHom (s g • n) =
      g • eN.toAddMonoidHom n :=
    (galRepOfModuleEquiv_smul R L N g n).trans (TopRep.distribMulAction_smul _ g _).symm
  have hsplit := (explicitMap2_comp (AbsoluteGaloisGroup K) M (Field.absoluteGaloisGroup K) X.V
    r eM.toAddMonoidHom continuous_of_discreteTopology h₀ (Field.absoluteGaloisGroup L) Y.V
    φ q continuous_of_discreteTopology h₁).symm.trans <|
    (explicitMap2_congr_of_eq (AbsoluteGaloisGroup K) M (Field.absoluteGaloisGroup L) Y.V
      (r.comp φ) (ψ.comp s) (q.comp eM.toAddMonoidHom) (eN.toAddMonoidHom.comp f)
      (hf := continuous_of_discreteTopology)
      (hq := continuous_of_discreteTopology) (hφ := r.comp_map_smul φ eM.toAddMonoidHom q h₀ h₁)
      (hψ := ψ.comp_map_smul s f eN.toAddMonoidHom hf h₂)
      (ContinuousMonoidHom.ext hφψ)
      (AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ eN (f k)) (eM.symm_apply_apply m))).trans
      (explicitMap2_comp (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N
        ψ f continuous_of_discreteTopology hf (Field.absoluteGaloisGroup L) Y.V
        s eN.toAddMonoidHom continuous_of_discreteTopology h₂)
  rw [galRepOfModuleH2Equiv_apply, galRepOfModuleH2Equiv_apply]
  refine (X.explicitH2AddEquivContinuousCohomologyOfDiscrete_map Y φ F q hF _).trans ?_
  exact congrArg Y.explicitH2AddEquivContinuousCohomologyOfDiscrete (DFunLike.congr_fun hsplit x)

end Naturality

end TauCeti
