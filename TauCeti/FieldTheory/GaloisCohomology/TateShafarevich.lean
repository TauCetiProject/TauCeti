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
# Tate–Shafarevich kernels in the separable-closure model

Mathlib's `ContinuousCohomology.tateShafarevich` is the common kernel of the localization maps
`Hⁿ(G_K, A) → Hⁿ(G_{K_v}, A)` along `Field.absoluteGaloisGroup.map (algebraMap K K_v)`, a map
defined with algebraic closures. The explicit low-degree cohomology of a discrete Galois module
`M` uses `Gal(Kˢ/K)` and the maps `absoluteGaloisGroupMap τ` of embeddings `τ : Kˢ → K_vˢ`. This
file compares the two, so that a class of a Tate–Shafarevich kernel in degree two can be used on
the explicit model.

The comparison itself is about the groups alone. It holds for fields `K` and `L` and for every pair
of continuous homomorphisms `φ : G_L → G_K` and `ψ : Gal(Lˢ/L) → Gal(Kˢ/K)` that correspond under
restriction to the separable closures. For a field extension `L/K` the maps along two embeddings
`Kˢ → Lˢ` differ by an inner automorphism, which acts trivially on cohomology. So the vanishing on
the explicit local model holds along every embedding `τ`.

## Main results

* `TauCeti.map_smul_of_hom_galRepOfModule`: the map under a morphism of coefficients along
  `φ : G_L → G_K` is equivariant along `ψ : Gal(Lˢ/L) → Gal(Kˢ/K)`.
* `TauCeti.resMap_galRepOfModuleH2Equiv`: naturality in degree two. For a morphism of coefficients
  along `φ`, Mathlib's map `resMap` is the pullback along `ψ` on the explicit models.
* `TauCeti.explicitMap2_eq_zero_of_resMap_eq_zero`: a class of degree two that restricts to zero
  along `φ` has zero pullback along `ψ`.
* `TauCeti.explicitMap2_absoluteGaloisGroupMap_eq_zero_of_resMap_eq_zero`: for a field extension
  `L/K`, a class of degree two that restricts to zero in `H²(G_L, M)` pulls back to zero on the
  explicit local model, along every embedding `τ : Kˢ → Lˢ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §8.6.
-/

public section

namespace TauCeti

open CategoryTheory ContCohomology

universe u v

attribute [local instance] TopRep.distribMulAction

variable {K L : Type u} [Field K] [Field L]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]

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
  exact TopRep.hom_comm_apply F h _

/-- **Naturality of the comparison of the two models in degree two.** Let `φ : G_L → G_K` and
`ψ : Gal(Lˢ/L) → Gal(Kˢ/K)` be continuous homomorphisms that correspond under restriction to the
separable closures. Let `F` be a morphism of coefficients along `φ` with underlying additive map
`f`. Then `resMap` of `F` on canonical continuous cohomology is the pullback along `ψ` and `f` on
the explicit models. For a field extension `L/K` this applies to
`φ = Field.absoluteGaloisGroup.map (algebraMap K L)` and `ψ = absoluteGaloisGroupMap τ` for an
embedding `τ` as in `exists_absoluteGaloisGroupMap_eq_map`. -/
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
    rw [← hF, ← hF]; exact TopRep.hom_comm_apply F g m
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
  -- The identity of `M` as a morphism of coefficients along `φ`.
  let F : Y ⟶ W := TopRep.homOfAddMonoidHom q
    (fun c m ↦ by
      obtain ⟨m, rfl⟩ := e.surjective m
      change e' (e.symm (c • e m)) = c • e' (e.symm (e m))
      rw [← galRepOfModuleEquiv_map_smul R K M, e.symm_apply_apply, e.symm_apply_apply,
        galRepOfModuleEquiv_map_smul R L M])
    fun h m ↦ by
      obtain ⟨m, rfl⟩ := e.surjective m
      change e' (e.symm (X.ρ (φ h) (e m))) = W.ρ h (e' (e.symm (e m)))
      rw [← galRepOfModuleEquiv_smul R K M, ← galRepOfModuleEquiv_smul R L M,
        e.symm_apply_apply, e.symm_apply_apply, hφψ h, hsmul]
  have hzero : (_root_.ContinuousCohomology.resMap φ F 2).hom
      (galRepOfModuleH2Equiv R K M x) = 0 := ContinuousCohomology.resMap_hom_eq_zero φ F 2 hx
  have hnat := resMap_galRepOfModuleH2Equiv R hφψ F (AddMonoidHom.id M)
    (fun m ↦ (TopRep.homOfAddMonoidHom_apply _ _ _ _).trans
      (congrArg e' (e.symm_apply_apply m))) x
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
  have hconj (g : Field.absoluteGaloisGroup L) :
      Field.absoluteGaloisGroup.map (algebraMap K L) g =
        ((absoluteGaloisGroupRestrictEquiv K).symm h)⁻¹ * φ g *
          (absoluteGaloisGroupRestrictEquiv K).symm h :=
    (absoluteGaloisGroupRestrictEquiv K).injective <| by
      rw [hτ₀, absoluteGaloisGroupMap_comp, map_mul, map_mul, map_inv, hφ,
        ContinuousMulEquiv.apply_symm_apply]
  exact explicitMap2_eq_zero_of_resMap_eq_zero R hφ f hf
    ((ContinuousCohomology.map_hom_apply_eq_zero_iff_of_conj (galRepOfModule R K M) _ φ
      (Field.absoluteGaloisGroup.map (algebraMap K L)) hconj _).1 hx)

end TauCeti
