/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep

/-!
# Tate–Shafarevich kernels in the separable-closure model

Mathlib's `ContinuousCohomology.tateShafarevich` is the common kernel of the localization maps
`Hⁿ(G_K, A) → Hⁿ(G_{K_v}, A)` along `Field.absoluteGaloisGroup.map (algebraMap K K_v)`, a map
defined with algebraic closures. The explicit low-degree cohomology of a discrete Galois module
`M` uses `Gal(Kˢ/K)` and the maps `absoluteGaloisGroupMap τ` of embeddings `τ : Kˢ → K_vˢ`. This
file compares the two, so that a class of a Tate–Shafarevich kernel in degree two can be used on
the explicit model.

## Main results

* `TauCeti.resMap_galRepOfModuleH2Equiv`: naturality in degree two. For an extension `L/K`, an
  embedding `τ : Kˢ → Lˢ` that realizes the localization map and a morphism of coefficients,
  Mathlib's map `resMap` is the pullback on the explicit models.
* `TauCeti.explicitMap2_eq_zero_of_mem_tateShafarevich`: a class of the Tate–Shafarevich kernel in
  degree two has zero pullback to `H²(Gal(K_vˢ/K_v), N)`, for every coefficient map `M → N`
  compatible with an embedding `τ : Kˢ → K_vˢ` that realizes the localization map. Such a `τ` exists
  by `TauCeti.exists_absoluteGaloisGroupMap_eq_map`.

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
    (hf : ∀ (g : AbsoluteGaloisGroup L) (m : M),
      f (absoluteGaloisGroupMap τ g • m) = g • f m)
    (x : H2 (AbsoluteGaloisGroup K) M) :
    (_root_.ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K L)) F 2).hom
        (galRepOfModuleH2Equiv R K M x) =
      galRepOfModuleH2Equiv R L N (explicitMap2 (AbsoluteGaloisGroup K) M
        (AbsoluteGaloisGroup L) N (absoluteGaloisGroupMap τ) f continuous_of_discreteTopology
        hf x) := by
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

/-- An additive map between topological representations that commutes with the scalars and with the
group is a morphism if the source is discrete. For `k = ℤ`, the scalar action is the one of the
representation, and not the default action of `ℤ` on an additive group. -/
private def topRepHomOfAddMonoidHom {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] {Y W : TopRep k G} [DiscreteTopology Y.V] (q : Y.V →+ W.V)
    (hq : ∀ (c : k) (m : Y.V), q (c • m) = c • q m)
    (hρ : ∀ (h : G) (m : Y.V), q (Y.ρ h m) = W.ρ h (q m)) : Y ⟶ W :=
  TopRep.ofHom ⟨⟨{ toFun := q, map_add' := q.map_add, map_smul' := hq },
    continuous_of_discreteTopology⟩, fun h ↦ ContinuousLinearMap.ext (hρ h)⟩

/-- A class that restricts to zero also has image zero under a morphism of coefficients along the
same group homomorphism. -/
private theorem resMap_hom_eq_zero {k : Type v} {G H : Type u} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep k G} {W : TopRep k H}
    (F : TopRep.res (φ : H →* G) X ⟶ W) (n : ℕ) {z : continuousCohomology n X}
    (hz : (_root_.ContinuousCohomology.resMap φ (𝟙 _) n).hom z = 0) :
    (_root_.ContinuousCohomology.resMap φ F n).hom z = 0 := by
  have hid : _root_.ContinuousCohomology.resMap φ (𝟙 (TopRep.res (φ : H →* G) X)) n =
      (_root_.ContinuousCohomology.resNatTrans k φ n).app X :=
    (_root_.ContinuousCohomology.resMap_eq_comp φ (𝟙 _) n).trans
      ((congrArg (_ ≫ ·) ((continuousCohomologyFunctor k H n).map_id _)).trans (Category.comp_id _))
  rw [hid] at hz
  rw [_root_.ContinuousCohomology.resMap_eq_comp, TopModuleCat.hom_comp,
    ContinuousLinearMap.comp_apply, hz, map_zero]

variable {V : Type v} (E : V → Type u) [∀ v, Field (E v)] [∀ v, Algebra K (E v)]

/-- **A class of the Tate–Shafarevich kernel dies on the explicit local model.** Let `x` be a class
in `H²(Gal(Kˢ/K), M)` whose image in `H²(G_K, M)` lies in the Tate–Shafarevich kernel of a family
of extensions `E v` of `K`. Let `τ : Kˢ → (E v)ˢ` be an embedding that realizes the localization
map at `v` (`exists_absoluteGaloisGroupMap_eq_map`), and `f : M → N` an additive map to a discrete
`Gal((E v)ˢ/E v)`-module, equivariant along `absoluteGaloisGroupMap τ`. Then the pullback of `x`
along `absoluteGaloisGroupMap τ` and `f` is zero. -/
theorem explicitMap2_eq_zero_of_mem_tateShafarevich {x : H2 (AbsoluteGaloisGroup K) M}
    (hx : galRepOfModuleH2Equiv ℤ K M x ∈
      _root_.ContinuousCohomology.tateShafarevich E (galRepOfModule ℤ K M) 2)
    (v : V) {τ : SeparableClosure K →ₐ[K] SeparableClosure (E v)}
    (hτ : ∀ g : Field.absoluteGaloisGroup (E v),
      absoluteGaloisGroupRestrictEquiv K
          (Field.absoluteGaloisGroup.map (algebraMap K (E v)) g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv (E v) g))
    {N : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup (E v)) N]
    [ContinuousSMul (AbsoluteGaloisGroup (E v)) N] (f : M →+ N)
    (hf : ∀ (g : AbsoluteGaloisGroup (E v)) (m : M),
      f (absoluteGaloisGroupMap τ g • m) = g • f m) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup (E v)) N
      (absoluteGaloisGroupMap τ) f continuous_of_discreteTopology hf x = 0 := by
  let φ : Field.absoluteGaloisGroup (E v) →ₜ* Field.absoluteGaloisGroup K :=
    Field.absoluteGaloisGroup.map (algebraMap K (E v))
  let X : TopRep ℤ (Field.absoluteGaloisGroup K) := galRepOfModule ℤ K M
  let W : TopRep ℤ (Field.absoluteGaloisGroup (E v)) := galRepOfModule ℤ (E v) N
  let e : M ≃+ X.V := galRepOfModuleEquiv ℤ K M
  let eN : N ≃+ W.V := galRepOfModuleEquiv ℤ (E v) N
  -- `Y` is `M` with the action of `G_{E v}` through `φ`.
  let Y : TopRep ℤ (Field.absoluteGaloisGroup (E v)) :=
    TopRep.res (φ : Field.absoluteGaloisGroup (E v) →* Field.absoluteGaloisGroup K) X
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology X.V)
  let q : X.V →+ W.V := (eN.toAddMonoidHom.comp f).comp e.symm.toAddMonoidHom
  -- `f` as a morphism of coefficients along `G_{E v} → G_K`.
  let F : Y ⟶ W := topRepHomOfAddMonoidHom q
    (fun c m ↦ (congrArg q (int_smul_eq_zsmul Y.hV2 c m)).trans
      ((map_zsmul q c m).trans (int_smul_eq_zsmul W.hV2 c (q m)).symm))
    fun h m ↦ by
      obtain ⟨m, rfl⟩ := e.surjective m
      change eN (f (e.symm (X.ρ (φ h) (e m)))) = W.ρ h (eN (f (e.symm (e m))))
      rw [← galRepOfModuleEquiv_smul ℤ K M, ← galRepOfModuleEquiv_smul ℤ (E v) N,
        e.symm_apply_apply, e.symm_apply_apply, hτ h, hf]
  have hloc : (_root_.ContinuousCohomology.resMap φ (𝟙 Y) 2).hom
      (galRepOfModuleH2Equiv ℤ K M x) = 0 :=
    (_root_.ContinuousCohomology.mem_tateShafarevich E X 2 _).1 hx v
  have hzero : (_root_.ContinuousCohomology.resMap φ F 2).hom
      (galRepOfModuleH2Equiv ℤ K M x) = 0 := resMap_hom_eq_zero φ F 2 hloc
  have hnat := resMap_galRepOfModuleH2Equiv ℤ hτ F f
    (fun m ↦ congrArg (fun k ↦ eN (f k)) (e.symm_apply_apply m)) hf x
  exact (galRepOfModuleH2Equiv ℤ (E v) N).injective
    ((hnat.symm.trans hzero).trans (map_zero _).symm)

end TauCeti
