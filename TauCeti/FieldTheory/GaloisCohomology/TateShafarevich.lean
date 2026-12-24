/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep
import TauCeti.RepresentationTheory.Continuous.TopRep.Discrete

/-!
# Tate–Shafarevich kernels in the separable-closure model

Mathlib's `ContinuousCohomology.tateShafarevich` is the common kernel of the localization maps
`Hⁿ(G_K, A) → Hⁿ(G_{K_v}, A)` along `Field.absoluteGaloisGroup.map (algebraMap K K_v)`, a map
defined with algebraic closures. The explicit low-degree cohomology of a discrete Galois module
`M` uses `Gal(Kˢ/K)` and the maps `absoluteGaloisGroupMap τ` of embeddings `τ : Kˢ → K_vˢ`. This
file compares the two, so that a class of a Tate–Shafarevich kernel in degree two can be used on
the explicit model.

## Main results

* `TauCeti.map_absoluteGaloisGroupMap_smul_of_hom_galRepOfModule`: the additive map under a
  morphism of coefficients along `G_L → G_K` is equivariant along `absoluteGaloisGroupMap τ`.
* `TauCeti.resMap_galRepOfModuleH2Equiv`: naturality in degree two. For an extension `L/K`, an
  embedding `τ : Kˢ → Lˢ` that realizes the localization map and a morphism of coefficients,
  Mathlib's map `resMap` is the pullback on the explicit models.
* `TauCeti.explicitMap2_eq_zero_of_resMap_eq_zero`: a class of degree two that restricts to zero
  in `H²(G_L, M)` pulls back to zero on the explicit local model.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §8.6.
-/

public section

namespace TauCeti

open CategoryTheory ContCohomology

universe u v

attribute [local instance] TopRep.distribMulAction

variable {K : Type u} [Field K]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]

omit [ContinuousSMul (AbsoluteGaloisGroup K) M] in
/-- Let `F` be a morphism of coefficients along `G_L → G_K` with underlying additive map
`f : M → N`. Then `f` is equivariant along `absoluteGaloisGroupMap τ`, for every embedding
`τ : Kˢ → Lˢ` that realizes the map `G_L → G_K`. -/
theorem map_absoluteGaloisGroupMap_smul_of_hom_galRepOfModule {L : Type u} [Field L] [Algebra K L]
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    {N : Type u} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [SMulCommClass (AbsoluteGaloisGroup L) R N]
    [ContinuousSMul R N]
    {τ : SeparableClosure K →ₐ[K] SeparableClosure L}
    (hτ : ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map (algebraMap K L) g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g))
    (F : TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (galRepOfModule R K M) ⟶
      galRepOfModule R L N)
    (f : M →+ N)
    (hFf : ∀ m, F.hom (galRepOfModuleEquiv R K M m) = galRepOfModuleEquiv R L N (f m))
    (g : AbsoluteGaloisGroup L) (m : M) :
    f (absoluteGaloisGroupMap τ g • m) = g • f m := by
  obtain ⟨h, rfl⟩ := (absoluteGaloisGroupRestrictEquiv L).surjective g
  refine (galRepOfModuleEquiv R L N).injective ?_
  rw [← hτ, ← hFf, galRepOfModuleEquiv_smul, galRepOfModuleEquiv_smul, ← hFf]
  exact TopRep.hom_comm_apply F h _

/-- **Naturality of the comparison of the two models in degree two.** Let `L/K` be a field
extension and `τ : Kˢ → Lˢ` an embedding that realizes the map `G_L → G_K`
(`exists_absoluteGaloisGroupMap_eq_map`). Let `F` be a morphism of coefficients along `G_L → G_K`
with underlying additive map `f`. Then `resMap` of `F` on canonical continuous cohomology is the
pullback along `absoluteGaloisGroupMap τ` and `f` on the explicit models. -/
theorem resMap_galRepOfModuleH2Equiv {L : Type u} [Field L] [Algebra K L]
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    {N : Type u} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [SMulCommClass (AbsoluteGaloisGroup L) R N]
    [ContinuousSMul R N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    {τ : SeparableClosure K →ₐ[K] SeparableClosure L}
    (hτ : ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map (algebraMap K L) g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g))
    (F : TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (galRepOfModule R K M) ⟶
      galRepOfModule R L N)
    (f : M →+ N)
    (hFf : ∀ m, F.hom (galRepOfModuleEquiv R K M m) = galRepOfModuleEquiv R L N (f m))
    (x : H2 (AbsoluteGaloisGroup K) M) :
    (_root_.ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K L)) F 2).hom
        (galRepOfModuleH2Equiv R K M x) =
      galRepOfModuleH2Equiv R L N (explicitMap2 (AbsoluteGaloisGroup K) M
        (AbsoluteGaloisGroup L) N (absoluteGaloisGroupMap τ) f continuous_of_discreteTopology
        (map_absoluteGaloisGroupMap_smul_of_hom_galRepOfModule R hτ F f hFf) x) := by
  have hf := map_absoluteGaloisGroupMap_smul_of_hom_galRepOfModule R hτ F f hFf
  let φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K :=
    Field.absoluteGaloisGroup.map (algebraMap K L)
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
      (r.comp φ) ((absoluteGaloisGroupMap τ).comp s) (q.comp eM.toAddMonoidHom)
      (eN.toAddMonoidHom.comp f) (hf := continuous_of_discreteTopology)
      (hq := continuous_of_discreteTopology) (hφ := r.comp_map_smul φ eM.toAddMonoidHom q h₀ h₁)
      (hψ := (absoluteGaloisGroupMap τ).comp_map_smul s f eN.toAddMonoidHom hf h₂)
      (ContinuousMonoidHom.ext hτ)
      (AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ eN (f k)) (eM.symm_apply_apply m))).trans
      (explicitMap2_comp (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N
        (absoluteGaloisGroupMap τ) f continuous_of_discreteTopology hf
        (Field.absoluteGaloisGroup L) Y.V s eN.toAddMonoidHom continuous_of_discreteTopology
        h₂)
  rw [galRepOfModuleH2Equiv_apply, galRepOfModuleH2Equiv_apply]
  refine (X.explicitH2AddEquivContinuousCohomologyOfDiscrete_map Y φ F q hF _).trans ?_
  exact congrArg Y.explicitH2AddEquivContinuousCohomologyOfDiscrete (DFunLike.congr_fun hsplit x)

/-- The case of `TauCeti.explicitMap2_eq_zero_of_resMap_eq_zero` with unchanged coefficients: `M`
carries an action of `Gal(Lˢ/L)` that is the given one along `absoluteGaloisGroupMap τ`. -/
private theorem explicitMap2_id_eq_zero_of_resMap_eq_zero {L : Type u} [Field L] [Algebra K L]
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    [DistribMulAction (AbsoluteGaloisGroup L) M] [SMulCommClass (AbsoluteGaloisGroup L) R M]
    [ContinuousSMul (AbsoluteGaloisGroup L) M]
    {τ : SeparableClosure K →ₐ[K] SeparableClosure L}
    (hτ : ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map (algebraMap K L) g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g))
    (hsmul : ∀ (g : AbsoluteGaloisGroup L) (m : M), absoluteGaloisGroupMap τ g • m = g • m)
    {x : H2 (AbsoluteGaloisGroup K) M}
    (hx : (_root_.ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 2).hom (galRepOfModuleH2Equiv R K M x) = 0) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) M
      (absoluteGaloisGroupMap τ) (AddMonoidHom.id M) continuous_of_discreteTopology hsmul x =
        0 := by
  let φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K :=
    Field.absoluteGaloisGroup.map (algebraMap K L)
  let X : TopRep R (Field.absoluteGaloisGroup K) := galRepOfModule R K M
  let W : TopRep R (Field.absoluteGaloisGroup L) := galRepOfModule R L M
  let e : M ≃+ X.V := galRepOfModuleEquiv R K M
  let e' : M ≃+ W.V := galRepOfModuleEquiv R L M
  -- `Y` is `M` with the action of `G_L` through `φ`.
  let Y : TopRep R (Field.absoluteGaloisGroup L) :=
    TopRep.res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) X
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology X.V)
  let q : X.V →+ W.V := e'.toAddMonoidHom.comp e.symm.toAddMonoidHom
  -- The identity of `M` as a morphism of coefficients along `G_L → G_K`.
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
        e.symm_apply_apply, e.symm_apply_apply, hτ h, hsmul]
  have hzero : (_root_.ContinuousCohomology.resMap φ F 2).hom
      (galRepOfModuleH2Equiv R K M x) = 0 := ContinuousCohomology.resMap_hom_eq_zero φ F 2 hx
  have hnat := resMap_galRepOfModuleH2Equiv R hτ F (AddMonoidHom.id M)
    (fun m ↦ (TopRep.homOfAddMonoidHom_apply _ _ _ _).trans
      (congrArg e' (e.symm_apply_apply m))) x
  exact (galRepOfModuleH2Equiv R L M).injective
    ((hnat.symm.trans hzero).trans (map_zero _).symm)

/-- **A class that restricts to zero dies on the explicit local model.** Let `L/K` be a field
extension and `τ : Kˢ → Lˢ` an embedding that realizes the map `G_L → G_K`
(`exists_absoluteGaloisGroupMap_eq_map`). Let `x` be a class in `H²(Gal(Kˢ/K), M)` whose image in
`H²(G_K, M)` restricts to zero in `H²(G_L, M)`, and `f : M → N` an additive map to a discrete
`Gal(Lˢ/L)`-module, equivariant along `absoluteGaloisGroupMap τ`. Then the pullback of `x` along
`absoluteGaloisGroupMap τ` and `f` is zero. The scalars `R` act only on `M`. -/
theorem explicitMap2_eq_zero_of_resMap_eq_zero {L : Type u} [Field L] [Algebra K L]
    (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
    [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    {τ : SeparableClosure K →ₐ[K] SeparableClosure L}
    (hτ : ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map (algebraMap K L) g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g))
    (f : M →+ N)
    (hf : ∀ (g : AbsoluteGaloisGroup L) (m : M),
      f (absoluteGaloisGroupMap τ g • m) = g • f m)
    {x : H2 (AbsoluteGaloisGroup K) M}
    (hx : (_root_.ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 2).hom (galRepOfModuleH2Equiv R K M x) = 0) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N
      (absoluteGaloisGroupMap τ) f continuous_of_discreteTopology hf x = 0 := by
  -- `Gal(Lˢ/L)` acts on `M` through `absoluteGaloisGroupMap τ`.
  let : DistribMulAction (AbsoluteGaloisGroup L) M :=
    DistribMulAction.compHom M (absoluteGaloisGroupMap τ).toMonoidHom
  have hsmul (g : AbsoluteGaloisGroup L) (m : M) : absoluteGaloisGroupMap τ g • m = g • m := rfl
  have : SMulCommClass (AbsoluteGaloisGroup L) R M :=
    ⟨fun g r m ↦ smul_comm (absoluteGaloisGroupMap τ g) r m⟩
  have hcont : Continuous fun p : AbsoluteGaloisGroup L × M ↦ absoluteGaloisGroupMap τ p.1 • p.2 :=
    ((map_continuous (absoluteGaloisGroupMap τ)).comp continuous_fst).smul continuous_snd
  have : ContinuousSMul (AbsoluteGaloisGroup L) M := ⟨hcont⟩
  have hcomp := DFunLike.congr_fun (explicitMap2_comp (AbsoluteGaloisGroup K) M
    (AbsoluteGaloisGroup L) M (absoluteGaloisGroupMap τ) (AddMonoidHom.id M)
    continuous_of_discreteTopology hsmul (AbsoluteGaloisGroup L) N (ContinuousMonoidHom.id _) f
    continuous_of_discreteTopology hf) x
  refine Eq.trans ?_ (hcomp.trans ?_)
  · exact DFunLike.congr_fun (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext fun _ ↦ rfl)) x
  · rw [AddMonoidHom.comp_apply, explicitMap2_id_eq_zero_of_resMap_eq_zero R hτ hsmul hx, map_zero]

end TauCeti
