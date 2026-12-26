/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep
import TauCeti.RepresentationTheory.Continuous.TopRep.Discrete
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Restriction in degrees one and two on the explicit separable-closure model

Mathlib's `ContinuousCohomology.tateShafarevich` is the common kernel of the localization maps
`Hⁿ(G_K, A) → Hⁿ(G_{K_v}, A)` along `Field.absoluteGaloisGroup.map (algebraMap K K_v)`, a map
defined with algebraic closures. The explicit low-degree cohomology of a discrete Galois module
`M` uses `Gal(Kˢ/K)` and the maps `absoluteGaloisGroupMap τ` of embeddings `τ : Kˢ → K_vˢ`. This
file compares the two, so that a class of a Tate–Shafarevich kernel in degree one or two can be used
on the explicit model.

The comparison itself is about the groups alone. It holds for fields `K` and `L` and for every pair
of continuous homomorphisms `φ : G_L → G_K` and `ψ : Gal(Lˢ/L) → Gal(Kˢ/K)` that correspond under
restriction to the separable closures; the naturality of the comparison in degree two is
`TauCeti.resMap_galRepOfModuleH2Equiv`. For a field extension `L/K` the maps along two embeddings
`Kˢ → Lˢ` differ by an inner automorphism, which acts trivially on cohomology. So the vanishing on
the explicit local model holds along every embedding `τ`.

## Main results

* `TauCeti.explicitMap1_eq_zero_of_resMap_eq_zero` and
  `TauCeti.explicitMap2_eq_zero_of_resMap_eq_zero`: a class of degree one or two that restricts to
  zero along `φ` has zero pullback along `ψ`.
* `TauCeti.explicitMap1_absoluteGaloisGroupMap_eq_zero_of_resMap_eq_zero` and
  `TauCeti.explicitMap2_absoluteGaloisGroupMap_eq_zero_of_resMap_eq_zero`: for a field extension
  `L/K`, a class of degree one or two that restricts to zero in the cohomology of `G_L` pulls back
  to zero on the explicit local model, along every embedding `τ : Kˢ → Lˢ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §8.6.
-/

public section

namespace TauCeti

open CategoryTheory ContCohomology

universe u

variable {K L : Type u} [Field K] [Field L]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]

/-- Let `τ : Kˢ → Lˢ` be an embedding over `K`. The map `G_L → G_K` that corresponds to
`absoluteGaloisGroupMap τ` is conjugate to Mathlib's `Field.absoluteGaloisGroup.map`. -/
private theorem exists_conj_absoluteGaloisGroupMap [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    ∃ (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K)
      (h : Field.absoluteGaloisGroup K),
      (∀ g, absoluteGaloisGroupRestrictEquiv K (φ g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g)) ∧
      ∀ g, Field.absoluteGaloisGroup.map (algebraMap K L) g = h⁻¹ * φ g * h := by
  -- `φ` is the map `G_L → G_K` that corresponds to `absoluteGaloisGroupMap τ`.
  obtain ⟨φ, hφ⟩ : ∃ φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K,
      ∀ g, absoluteGaloisGroupRestrictEquiv K (φ g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g) :=
    ⟨((absoluteGaloisGroupRestrictEquiv K).symm.toContinuousMonoidHom.comp
        (absoluteGaloisGroupMap τ)).comp
          (absoluteGaloisGroupRestrictEquiv L).toContinuousMonoidHom,
      fun g ↦ (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply
        (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g))⟩
  -- Mathlib's map is realized by an embedding `τ ∘ h`, so it is conjugate to `φ`.
  obtain ⟨τ₀, hτ₀⟩ := exists_absoluteGaloisGroupMap_eq_map K L
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ₀
  refine ⟨φ, (absoluteGaloisGroupRestrictEquiv K).symm h, hφ, fun g ↦
    (absoluteGaloisGroupRestrictEquiv K).injective ?_⟩
  rw [hτ₀, absoluteGaloisGroupMap_comp, map_mul, map_mul, map_inv, hφ,
    ContinuousMulEquiv.apply_symm_apply]

/-! ### Degree one -/

section DegreeOne

attribute [local instance] TopRep.distribMulAction

/-- **A class of degree one that restricts to zero has zero pullback on the explicit model.** Let
`φ : G_L → G_K` and `ψ : Gal(Lˢ/L) → Gal(Kˢ/K)` be continuous homomorphisms that correspond under
restriction to the separable closures. Let `x` be a class in `H¹(Gal(Kˢ/K), M)` whose image in
`H¹(G_K, M)` restricts to zero along `φ`, and `f : M → N` an additive map to a topological module
`N` with a continuous action of `Gal(Lˢ/L)`, equivariant along `ψ`. Then the pullback of `x` along
`ψ` and `f` is zero. The scalars `R` act only on `M`. -/
theorem explicitMap1_eq_zero_of_resMap_eq_zero
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    {φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K}
    {ψ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K}
    (hφψ : ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (φ g) = ψ (absoluteGaloisGroupRestrictEquiv L g))
    (f : M →+ N)
    (hf : ∀ (g : AbsoluteGaloisGroup L) (m : M), f (ψ g • m) = g • f m)
    {x : H1 (AbsoluteGaloisGroup K) M}
    (hx : (_root_.ContinuousCohomology.resMap φ (𝟙 _) 1).hom (galRepOfModuleH1Equiv R K M x) = 0) :
    explicitMap1 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N ψ f
      continuous_of_discreteTopology hf x = 0 := by
  let X : TopRep R (Field.absoluteGaloisGroup K) := galRepOfModule R K M
  let e : M ≃+ X.V := galRepOfModuleEquiv R K M
  -- `Y` is `M` with the action of `G_L` through `φ`. Its carrier is that of `X`, by the definition
  -- of `TopRep.res`.
  let Y : TopRep R (Field.absoluteGaloisGroup L) :=
    TopRep.res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) X
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology X.V)
  let e' : M ≃+ Y.V := e
  have hsmul (h : Field.absoluteGaloisGroup L) (m : M) :
      h • e' m = e' (ψ (absoluteGaloisGroupRestrictEquiv L h) • m) := by
    rw [TopRep.distribMulAction_smul, ← hφψ]
    exact (ContRepresentation.restrict_apply_apply X.ρ _ h _).trans
      (galRepOfModuleEquiv_smul R K M (φ h) m).symm
  have : ContinuousSMul (Field.absoluteGaloisGroup L) Y.V :=
    ⟨(continuous_smul (M := Field.absoluteGaloisGroup K) (X := X.V)).comp
      (φ.continuous.prodMap continuous_id)⟩
  rw [galRepOfModuleH1Equiv_apply] at hx
  have h0 := Y.explicitH1AddEquivContinuousCohomologyOfDiscrete.injective <|
    (X.explicitH1AddEquivContinuousCohomologyOfDiscrete_map Y φ (𝟙 _)
      (AddMonoidHom.id X.V) (fun _ ↦ rfl) _).symm.trans <| hx.trans (map_zero _).symm
  -- Push the vanishing class forward along `f`.
  have hq (g : AbsoluteGaloisGroup L) (y : Y.V) :
      f (e'.symm ((absoluteGaloisGroupRestrictEquiv L).symm g • y)) = g • f (e'.symm y) := by
    obtain ⟨m, rfl⟩ := e'.surjective y
    rw [hsmul, ContinuousMulEquiv.apply_symm_apply, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply, hf]
  have h1 := congrArg (explicitMap1 _ Y.V _ _
    (absoluteGaloisGroupRestrictEquiv L).symm.toContinuousMonoidHom
    (f.comp e'.symm.toAddMonoidHom) continuous_of_discreteTopology hq) h0
  rw [map_zero] at h1
  refine Eq.trans ?_ h1
  refine DFunLike.congr_fun ((explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans
    ((explicitMap1_comp ..).trans (congrArg (AddMonoidHom.comp _) (explicitMap1_comp ..)))) x
  · refine ContinuousMonoidHom.ext fun g ↦ ?_
    refine (congrArg _ ((absoluteGaloisGroupRestrictEquiv L).apply_symm_apply g).symm).trans ?_
    exact (hφψ _).symm
  · exact AddMonoidHom.ext fun m ↦ (congrArg f (e.symm_apply_apply m)).symm

/-- **A class of degree one that restricts to zero dies on the explicit local model, along every
embedding.** Let `L/K` be a field extension and `τ : Kˢ → Lˢ` any embedding over `K`. Let `x` be a
class in `H¹(Gal(Kˢ/K), M)` whose image in `H¹(G_K, M)` restricts to zero in `H¹(G_L, M)`, and
`f : M → N` an additive map, equivariant along `absoluteGaloisGroupMap τ`. Then the pullback of `x`
along `absoluteGaloisGroupMap τ` and `f` is zero. -/
theorem explicitMap1_absoluteGaloisGroupMap_eq_zero_of_resMap_eq_zero [Algebra K L]
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (f : M →+ N)
    (hf : ∀ (g : AbsoluteGaloisGroup L) (m : M), f (absoluteGaloisGroupMap τ g • m) = g • f m)
    {x : H1 (AbsoluteGaloisGroup K) M}
    (hx : (_root_.ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 1).hom (galRepOfModuleH1Equiv R K M x) = 0) :
    explicitMap1 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N (absoluteGaloisGroupMap τ) f
      continuous_of_discreteTopology hf x = 0 := by
  obtain ⟨φ, h, hφ, hconj⟩ := exists_conj_absoluteGaloisGroupMap τ
  exact explicitMap1_eq_zero_of_resMap_eq_zero R hφ f hf
    ((ContinuousCohomology.map_hom_apply_eq_zero_iff_of_conj (galRepOfModule R K M) _ φ
      (Field.absoluteGaloisGroup.map (algebraMap K L)) hconj _).1 hx)

end DegreeOne

/-! ### Degree two -/

/-- The case of `TauCeti.explicitMap2_eq_zero_of_resMap_eq_zero` with unchanged coefficients: `M`
carries an action of `Gal(Lˢ/L)` that is the given one along `ψ`. -/
private theorem explicitMap2_id_eq_zero_of_resMap_eq_zero
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    [DistribMulAction (AbsoluteGaloisGroup L) M] [SMulCommClass (AbsoluteGaloisGroup L) R M]
    [ContinuousSMul (AbsoluteGaloisGroup L) M]
    {φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K}
    {ψ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K}
    (hφψ : ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (φ g) = ψ (absoluteGaloisGroupRestrictEquiv L g))
    (hsmul : ∀ (g : AbsoluteGaloisGroup L) (m : M), ψ g • m = g • m)
    {x : H2 (AbsoluteGaloisGroup K) M}
    (hx : (_root_.ContinuousCohomology.resMap φ (𝟙 _) 2).hom (galRepOfModuleH2Equiv R K M x) = 0) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) M ψ (AddMonoidHom.id M)
      continuous_of_discreteTopology hsmul x = 0 := by
  let X : TopRep R (Field.absoluteGaloisGroup K) := galRepOfModule R K M
  let W : TopRep R (Field.absoluteGaloisGroup L) := galRepOfModule R L M
  let e : M ≃+ X.V := galRepOfModuleEquiv R K M
  let e' : M ≃+ W.V := galRepOfModuleEquiv R L M
  -- `Y` is `M` with the action of `G_L` through `φ`.
  let Y : TopRep R (Field.absoluteGaloisGroup L) :=
    TopRep.res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) X
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology X.V)
  let q : X.V →+ W.V := e'.toAddMonoidHom.comp e.symm.toAddMonoidHom
  have hq (m : M) : q (e m) = e' m := congrArg e' (e.symm_apply_apply m)
  -- The identity of `M` as a morphism of coefficients along `φ`.
  let F : Y ⟶ W := TopRep.homOfAddMonoidHom q
    (fun c m ↦ by
      obtain ⟨m, rfl⟩ := e.surjective m
      exact (congrArg q (galRepOfModuleEquiv_map_smul R K M c m).symm).trans <| (hq _).trans <|
        (galRepOfModuleEquiv_map_smul R L M c m).trans (congrArg (c • ·) (hq m).symm))
    fun h m ↦ by
      obtain ⟨m, rfl⟩ := e.surjective m
      have hm : absoluteGaloisGroupRestrictEquiv K (φ h) • m =
          absoluteGaloisGroupRestrictEquiv L h • m := by rw [hφψ h, hsmul]
      -- `Y.ρ h` is `X.ρ (φ h)` by the definition of `TopRep.res`. `exact` unfolds this; the
      -- left side does not have the syntactic form that `rw` needs.
      exact (congrArg q (galRepOfModuleEquiv_smul R K M (φ h) m).symm).trans <| (hq _).trans <|
        (congrArg e' hm).trans <|
          (galRepOfModuleEquiv_smul R L M h m).trans (congrArg (W.ρ h) (hq m).symm)
  have hzero : (_root_.ContinuousCohomology.resMap φ F 2).hom
      (galRepOfModuleH2Equiv R K M x) = 0 := ContinuousCohomology.resMap_hom_eq_zero φ F 2 hx
  have hnat := resMap_galRepOfModuleH2Equiv R hφψ F (AddMonoidHom.id M)
    (fun m ↦ (TopRep.homOfAddMonoidHom_apply _ _ _ _).trans (hq m)) x
  exact (galRepOfModuleH2Equiv R L M).injective
    ((hnat.symm.trans hzero).trans (map_zero _).symm)

/-- **A class that restricts to zero has zero pullback on the explicit model.** Let `φ : G_L → G_K`
and `ψ : Gal(Lˢ/L) → Gal(Kˢ/K)` be continuous homomorphisms that correspond under restriction to
the separable closures. Let `x` be a class in `H²(Gal(Kˢ/K), M)` whose image in `H²(G_K, M)`
restricts to zero along `φ`, and `f : M → N` a continuous additive map to a topological module `N`
with a continuous action of `Gal(Lˢ/L)`, equivariant along `ψ`. Then the pullback of `x` along `ψ`
and `f` is zero. The scalars `R` act only on `M`. -/
theorem explicitMap2_eq_zero_of_resMap_eq_zero
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    {φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K}
    {ψ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K}
    (hφψ : ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (φ g) = ψ (absoluteGaloisGroupRestrictEquiv L g))
    (f : M →+ N)
    (hf : ∀ (g : AbsoluteGaloisGroup L) (m : M), f (ψ g • m) = g • f m)
    {x : H2 (AbsoluteGaloisGroup K) M}
    (hx : (_root_.ContinuousCohomology.resMap φ (𝟙 _) 2).hom (galRepOfModuleH2Equiv R K M x) = 0) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N ψ f
      continuous_of_discreteTopology hf x = 0 := by
  -- `Gal(Lˢ/L)` acts on `M` through `ψ`.
  let : DistribMulAction (AbsoluteGaloisGroup L) M :=
    DistribMulAction.compHom M ψ.toMonoidHom
  have hsmul (g : AbsoluteGaloisGroup L) (m : M) : ψ g • m = g • m := rfl
  have : SMulCommClass (AbsoluteGaloisGroup L) R M := ⟨fun g r m ↦ smul_comm (ψ g) r m⟩
  have hcont : Continuous fun p : AbsoluteGaloisGroup L × M ↦ ψ p.1 • p.2 :=
    ((map_continuous ψ).comp continuous_fst).smul continuous_snd
  have : ContinuousSMul (AbsoluteGaloisGroup L) M := ⟨hcont⟩
  have hcomp := DFunLike.congr_fun (explicitMap2_comp (AbsoluteGaloisGroup K) M
    (AbsoluteGaloisGroup L) M ψ (AddMonoidHom.id M)
    continuous_of_discreteTopology hsmul (AbsoluteGaloisGroup L) N (ContinuousMonoidHom.id _) f
    continuous_of_discreteTopology hf) x
  refine Eq.trans ?_ (hcomp.trans ?_)
  · exact DFunLike.congr_fun (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext fun _ ↦ rfl)) x
  · rw [AddMonoidHom.comp_apply, explicitMap2_id_eq_zero_of_resMap_eq_zero R hφψ hsmul hx, map_zero]

/-- **A class that restricts to zero dies on the explicit local model, along every embedding.** Let
`L/K` be a field extension and `τ : Kˢ → Lˢ` any embedding over `K`. Let `x` be a class in
`H²(Gal(Kˢ/K), M)` whose image in `H²(G_K, M)` restricts to zero in `H²(G_L, M)`, and `f : M → N`
an additive map, equivariant along `absoluteGaloisGroupMap τ`. Then the pullback of `x` along
`absoluteGaloisGroupMap τ` and `f` is zero. The embedding of algebraic closures that Mathlib chooses
for `Field.absoluteGaloisGroup.map` need not extend `τ`: the two maps of Galois groups differ by an
inner automorphism, which acts trivially on cohomology. -/
theorem explicitMap2_absoluteGaloisGroupMap_eq_zero_of_resMap_eq_zero [Algebra K L]
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (f : M →+ N)
    (hf : ∀ (g : AbsoluteGaloisGroup L) (m : M), f (absoluteGaloisGroupMap τ g • m) = g • f m)
    {x : H2 (AbsoluteGaloisGroup K) M}
    (hx : (_root_.ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 2).hom (galRepOfModuleH2Equiv R K M x) = 0) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N (absoluteGaloisGroupMap τ) f
      continuous_of_discreteTopology hf x = 0 := by
  obtain ⟨φ, h, hφ, hconj⟩ := exists_conj_absoluteGaloisGroupMap τ
  exact explicitMap2_eq_zero_of_resMap_eq_zero R hφ f hf
    ((ContinuousCohomology.map_hom_apply_eq_zero_iff_of_conj (galRepOfModule R K M) _ φ
      (Field.absoluteGaloisGroup.map (algebraMap K L)) hconj _).1 hx)

end TauCeti
