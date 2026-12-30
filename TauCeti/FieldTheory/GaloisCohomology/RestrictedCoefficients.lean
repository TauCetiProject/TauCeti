/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality.Bijective

/-!
# First cohomology with restricted coefficients on the explicit model

Let `M` be a discrete module over `Gal(Kˢ/K)` and let `φ : G_L → G_K` and
`ψ : Gal(Lˢ/L) → Gal(Kˢ/K)` be continuous homomorphisms that correspond under restriction to the
separable closures. Mathlib's restriction maps take values in `H¹(G_L, M)`, where `G_L` acts on `M`
through `φ`. An additive map `f : M → N` to a `Gal(Lˢ/L)`-module, equivariant along `ψ`, induces a
map from this group to the explicit `H¹(Gal(Lˢ/L), N)`. For `L` a completion of `K` and `M ⊆ N` the
points of an algebraic group over `Kˢ` and over `Lˢ`, this is the change from the fixed global
coefficients to the local ones.

## Main definitions

* `TauCeti.resH1CoeffMap`: the map `H¹(G_L, M) → H¹(Gal(Lˢ/L), N)`.

## Main results

* `TauCeti.resH1CoeffMap_explicitH1AddEquiv`: the map on explicit classes.
* `TauCeti.resH1CoeffMap_resMap`: composed with restriction from `G_K` it is the pullback of
  explicit classes along `ψ` and `f`.
* `TauCeti.resH1CoeffMap_coeffMap`: the map is natural in the pair `(M, N)`.
* `TauCeti.resH1CoeffMap_injective_of_forall_exists` and
  `TauCeti.resH1CoeffMap_surjective_of_forall_exists`: criteria for bijectivity.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology

universe u

variable {K L : Type u} [Field K] [Field L]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  (R : Type*) [Ring R] [TopologicalSpace R] [Module R M]
  [SMulCommClass (AbsoluteGaloisGroup K) R M] [ContinuousSMul R M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
  {φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K}
  {ψ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K}
  (hφψ : ∀ g : Field.absoluteGaloisGroup L,
    absoluteGaloisGroupRestrictEquiv K (φ g) = ψ (absoluteGaloisGroupRestrictEquiv L g))
  (f : M →+ N) (hf : ∀ (g : AbsoluteGaloisGroup L) (m : M), f (ψ g • m) = g • f m)

attribute [local instance] TopRep.distribMulAction

variable (M φ) in
/-- `M` with the action of `G_L` through `φ`. -/
private def resRep : TopRep R (Field.absoluteGaloisGroup L) :=
  TopRep.res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (galRepOfModule R K M)

-- The carrier of `resRep` is that of `galRepOfModule R K M`, by the definition of `TopRep.res`.
private instance discreteTopology_resRep : DiscreteTopology (resRep M R φ).V :=
  inferInstanceAs (DiscreteTopology (galRepOfModule R K M).V)

variable (M φ) in
/-- The underlying group of `resRep` is `M`. -/
private def resRepEquiv : M ≃+ (resRep M R φ).V := galRepOfModuleEquiv R K M

variable (M φ) in
/-- The identity map from `galRepOfModule R K M` to `resRep`, which have the same underlying group
by the definition of `TopRep.res`. -/
private def toResRep : (galRepOfModule R K M).V →+ (resRep M R φ).V := AddMonoidHom.id _

omit [ContinuousSMul (AbsoluteGaloisGroup K) M] in
private theorem resRepEquiv_apply (m : M) :
    resRepEquiv M R φ m = toResRep M R φ (galRepOfModuleEquiv R K M m) := rfl

omit [ContinuousSMul (AbsoluteGaloisGroup K) M] in
/-- `G_L` acts on `resRep` through `φ`, by the definition of `TopRep.res`. -/
private theorem toResRep_smul (h : Field.absoluteGaloisGroup L) (y : (galRepOfModule R K M).V) :
    toResRep M R φ (φ h • y) = h • toResRep M R φ y := rfl

-- The action on `resRep` is the composite of `φ` with that on `galRepOfModule R K M`, by the
-- definition of `TopRep.res`.
private instance continuousSMul_resRep :
    ContinuousSMul (Field.absoluteGaloisGroup L) (resRep M R φ).V :=
  ⟨(continuous_smul (M := Field.absoluteGaloisGroup K) (X := (galRepOfModule R K M).V)).comp
    (φ.continuous.prodMap continuous_id)⟩

omit [ContinuousSMul (AbsoluteGaloisGroup K) M] in
include hφψ in
private theorem smul_resRepEquiv (h : Field.absoluteGaloisGroup L) (m : M) :
    h • resRepEquiv M R φ m =
      resRepEquiv M R φ (ψ (absoluteGaloisGroupRestrictEquiv L h) • m) := by
  rw [TopRep.distribMulAction_smul, ← hφψ]
  -- `ρ h` on `resRep` is `ρ (φ h)` on `galRepOfModule R K M`, by the definition of `TopRep.res`
  exact (galRepOfModuleEquiv_smul R K M (φ h) m).symm

omit [ContinuousSMul (AbsoluteGaloisGroup K) M] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [ContinuousSMul (AbsoluteGaloisGroup L) N] in
include hφψ hf in
private theorem map_symm_smul (g : AbsoluteGaloisGroup L) (y : (resRep M R φ).V) :
    (f.comp (resRepEquiv M R φ).symm.toAddMonoidHom)
        ((absoluteGaloisGroupRestrictEquiv L).symm.toContinuousMonoidHom g • y) =
      g • (f.comp (resRepEquiv M R φ).symm.toAddMonoidHom) y := by
  obtain ⟨m, rfl⟩ := (resRepEquiv M R φ).surjective y
  rw [smul_resRepEquiv R hφψ]
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
    ContinuousMulEquiv.coe_toContinuousMonoidHom, ContinuousMulEquiv.apply_symm_apply, hf]

/-- **Change of coefficients after restriction.** Let `φ : G_L → G_K` and
`ψ : Gal(Lˢ/L) → Gal(Kˢ/K)` correspond under restriction to the separable closures, and let
`f : M → N` be equivariant along `ψ`. This is the map from `H¹(G_L, M)`, where `G_L` acts on `M`
through `φ`, to the explicit `H¹(Gal(Lˢ/L), N)`. -/
def resH1CoeffMap :
    continuousCohomology 1 (TopRep.res
      (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (galRepOfModule R K M)) →+
        H1 (AbsoluteGaloisGroup L) N :=
  (explicitMap1 _ (resRep M R φ).V _ N
    (absoluteGaloisGroupRestrictEquiv L).symm.toContinuousMonoidHom
    (f.comp (resRepEquiv M R φ).symm.toAddMonoidHom) continuous_of_discreteTopology
    (map_symm_smul R hφψ f hf)).comp
      (resRep M R φ).explicitH1AddEquivContinuousCohomologyOfDiscrete.symm.toAddMonoidHom

/-- The defining formula for `resH1CoeffMap`. -/
private theorem resH1CoeffMap_apply (y : continuousCohomology 1 (TopRep.res
    (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (galRepOfModule R K M))) :
    resH1CoeffMap R hφψ f hf y =
      explicitMap1 _ (resRep M R φ).V _ N
        (absoluteGaloisGroupRestrictEquiv L).symm.toContinuousMonoidHom
        (f.comp (resRepEquiv M R φ).symm.toAddMonoidHom) continuous_of_discreteTopology
        (map_symm_smul R hφψ f hf)
        ((resRep M R φ).explicitH1AddEquivContinuousCohomologyOfDiscrete.symm y) := rfl

/-- `resH1CoeffMap` on the explicit `H¹` of `resRep`. -/
private theorem resH1CoeffMap_explicit (z : H1 (Field.absoluteGaloisGroup L) (resRep M R φ).V) :
    resH1CoeffMap R hφψ f hf
        ((resRep M R φ).explicitH1AddEquivContinuousCohomologyOfDiscrete z) =
      explicitMap1 _ (resRep M R φ).V _ N
        (absoluteGaloisGroupRestrictEquiv L).symm.toContinuousMonoidHom
        (f.comp (resRepEquiv M R φ).symm.toAddMonoidHom) continuous_of_discreteTopology
        (map_symm_smul R hφψ f hf) z :=
  (resH1CoeffMap_apply R hφψ f hf _).trans (congrArg _ (AddEquiv.symm_apply_apply _ z))

/-- **The change of coefficients on explicit classes.** On the explicit `H¹` of the restricted
module, `resH1CoeffMap` is the pullback along the isomorphism `G_L ≃ Gal(Lˢ/L)` and the map `q` that
`f` defines on the underlying group. -/
theorem resH1CoeffMap_explicitH1AddEquiv
    [DiscreteTopology (TopRep.res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
      (galRepOfModule R K M)).V]
    [ContinuousSMul (Field.absoluteGaloisGroup L) (TopRep.res
      (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (galRepOfModule R K M)).V]
    (q : (TopRep.res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
      (galRepOfModule R K M)).V →+ N) (hq : ∀ m, q (galRepOfModuleEquiv R K M m) = f m)
    (hq_smul : ∀ (g : AbsoluteGaloisGroup L) y,
      q ((absoluteGaloisGroupRestrictEquiv L).symm.toContinuousMonoidHom g • y) = g • q y)
    (z : H1 (Field.absoluteGaloisGroup L) (TopRep.res
      (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (galRepOfModule R K M)).V) :
    resH1CoeffMap R hφψ f hf
        ((TopRep.res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
          (galRepOfModule R K M)).explicitH1AddEquivContinuousCohomologyOfDiscrete z) =
      explicitMap1 _ _ _ N (absoluteGaloisGroupRestrictEquiv L).symm.toContinuousMonoidHom q
        continuous_of_discreteTopology hq_smul z := by
  obtain rfl : q = f.comp (resRepEquiv M R φ).symm.toAddMonoidHom := AddMonoidHom.ext fun y ↦ by
    obtain ⟨m, rfl⟩ := (resRepEquiv M R φ).surjective y
    exact ((congrArg q (resRepEquiv_apply R m)).trans (hq m)).trans
      (congrArg f ((resRepEquiv M R φ).symm_apply_apply m)).symm
  exact resH1CoeffMap_explicit R hφψ f hf z

omit [ContinuousSMul (AbsoluteGaloisGroup K) M] in
private theorem galRepOfModuleEquiv_smul_restrict (g : Field.absoluteGaloisGroup K) (m : M) :
    (galRepOfModuleEquiv R K M).toAddMonoidHom (absoluteGaloisGroupRestrictEquiv K g • m) =
      g • (galRepOfModuleEquiv R K M).toAddMonoidHom m :=
  (galRepOfModuleEquiv_smul R K M g m).trans (TopRep.distribMulAction_smul _ g _).symm

-- The restriction of a class, read in the explicit cohomology of `resRep`.
private theorem resMap_eq_explicit (x : H1 (AbsoluteGaloisGroup K) M) :
    (_root_.ContinuousCohomology.resMap φ (𝟙 (resRep M R φ)) 1).hom
        (galRepOfModuleH1Equiv R K M x) =
      (resRep M R φ).explicitH1AddEquivContinuousCohomologyOfDiscrete
        (explicitMap1 _ (galRepOfModule R K M).V _ (resRep M R φ).V φ
          (toResRep M R φ) continuous_of_discreteTopology (toResRep_smul R)
          (explicitMap1 (AbsoluteGaloisGroup K) M (Field.absoluteGaloisGroup K)
            (galRepOfModule R K M).V (absoluteGaloisGroupRestrictEquiv K).toContinuousMonoidHom
            (galRepOfModuleEquiv R K M).toAddMonoidHom continuous_of_discreteTopology
            (galRepOfModuleEquiv_smul_restrict R) x)) := by
  rw [galRepOfModuleH1Equiv_apply]
  exact (galRepOfModule R K M).explicitH1AddEquivContinuousCohomologyOfDiscrete_map
    (resRep M R φ) φ (𝟙 _) (toResRep M R φ) (fun y ↦ TopRep.id_apply (resRep M R φ) y) _

/-- **The change of coefficients of a restriction is the explicit pullback**: a class of
`H¹(Gal(Kˢ/K), M)`, restricted to `G_L` along `φ` and mapped to `N`, is its pullback along `ψ` and
`f`. -/
@[simp]
theorem resH1CoeffMap_resMap (x : H1 (AbsoluteGaloisGroup K) M) :
    resH1CoeffMap R hφψ f hf
        ((_root_.ContinuousCohomology.resMap φ (𝟙 _) 1).hom (galRepOfModuleH1Equiv R K M x)) =
      explicitMap1 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N ψ f
        continuous_of_discreteTopology hf x := by
  refine (congrArg (resH1CoeffMap R hφψ f hf) (resMap_eq_explicit R x)).trans
    ((resH1CoeffMap_explicit R hφψ f hf _).trans ?_)
  -- both sides are pullbacks of `x`, so it suffices to compare the group and coefficient maps
  refine DFunLike.congr_fun ((explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans
    ((explicitMap1_comp ..).trans (congrArg (AddMonoidHom.comp _) (explicitMap1_comp ..)))).symm x
  · refine ContinuousMonoidHom.ext fun g ↦ ?_
    simp only [ContinuousMonoidHom.comp_toFun, ContinuousMulEquiv.coe_toContinuousMonoidHom,
      hφψ, ContinuousMulEquiv.apply_symm_apply]
  · exact AddMonoidHom.ext fun m ↦ (congrArg f ((resRepEquiv M R φ).symm_apply_apply m)).symm

variable {f} in
/-- **The change of coefficients is natural** in the pair of modules: for a map `a : M → M'` of
representations of `G_K` and an equivariant map `b : N → N'` with `b ∘ f = f' ∘ a`, it carries the
map induced by `a` on `H¹(G_L, M)` to the map induced by `b` on `H¹(Gal(Lˢ/L), N)`. The map `a` is
given on the underlying modules by `a'`. -/
theorem resH1CoeffMap_coeffMap {M' : Type u} [AddCommGroup M'] [TopologicalSpace M']
    [DiscreteTopology M'] [DistribMulAction (AbsoluteGaloisGroup K) M']
    [ContinuousSMul (AbsoluteGaloisGroup K) M'] [Module R M']
    [SMulCommClass (AbsoluteGaloisGroup K) R M'] [ContinuousSMul R M']
    {N' : Type*} [AddCommGroup N'] [TopologicalSpace N'] [IsTopologicalAddGroup N']
    [DistribMulAction (AbsoluteGaloisGroup L) N'] [ContinuousSMul (AbsoluteGaloisGroup L) N']
    {f' : M' →+ N'} (hf' : ∀ (g : AbsoluteGaloisGroup L) (m : M'), f' (ψ g • m) = g • f' m)
    (a : galRepOfModule R K M ⟶ galRepOfModule R K M') (a' : M →+ M')
    (ha : ∀ m, a.hom (galRepOfModuleEquiv R K M m) = galRepOfModuleEquiv R K M' (a' m))
    (b : N →+[AbsoluteGaloisGroup L] N') (hb : Continuous b) (hab : ∀ m, b (f m) = f' (a' m))
    (y : continuousCohomology 1 (TopRep.res
      (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (galRepOfModule R K M))) :
    resH1CoeffMap R hφψ f' hf' (((continuousCohomologyFunctor _ _ 1).map (TopRep.resMap
        (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) a)).hom y) =
      explicitCoeff1 _ N b hb (resH1CoeffMap R hφψ f hf y) := by
  let Y := resRep M R φ
  let Y' := resRep M' R φ
  let e := resRepEquiv M R φ
  let e' := resRepEquiv M' R φ
  obtain ⟨z, rfl⟩ := Y.explicitH1AddEquivContinuousCohomologyOfDiscrete.surjective y
  let a'' : Y.V →+ Y'.V := e'.toAddMonoidHom.comp (a'.comp e.symm.toAddMonoidHom)
  have ha'' (m : Y.V) : (TopRep.resMap
      (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) a).hom m = a'' m := by
    obtain ⟨m, rfl⟩ := e.surjective m
    -- on underlying modules `TopRep.resMap _ a` is `a`
    exact (ha m).trans (congrArg (fun x ↦ e' (a' x)) (e.symm_apply_apply m).symm)
  have h0 := Y.explicitH1AddEquivContinuousCohomologyOfDiscrete_map Y' (ContinuousMonoidHom.id _)
    (TopRep.resMap (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) a) a'' ha'' z
  rw [continuousCohomologyFunctor_map, explicitCoeff1_eq_explicitMap1]
  refine (congrArg (resH1CoeffMap R hφψ f' hf') h0).trans
    ((resH1CoeffMap_explicit R hφψ f' hf' _).trans
      (Eq.trans ?_ (congrArg _ (resH1CoeffMap_explicit R hφψ f hf z).symm)))
  refine explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ z
  · exact ContinuousMonoidHom.ext fun _ ↦ rfl
  · refine AddMonoidHom.ext fun m ↦ ?_
    obtain ⟨m, rfl⟩ := e.surjective m
    exact (congrArg f' ((e'.symm_apply_apply _).trans (congrArg a' (e.symm_apply_apply m)))).trans
      ((hab m).symm.trans (congrArg (fun x ↦ b (f x)) (e.symm_apply_apply m).symm))

variable {f}

/-- **Injectivity of the change of coefficients.** Suppose that `f : M → N` is injective, and that
every `n : N` with `g • n - n ∈ f(M)` for all `g` is the sum of an invariant element and an element
of `f(M)`. Then `H¹(G_L, M) → H¹(Gal(Lˢ/L), N)` is injective. -/
theorem resH1CoeffMap_injective_of_forall_exists (hinj : Function.Injective f)
    (hdesc : ∀ n : N, (∀ g : AbsoluteGaloisGroup L, g • n - n ∈ f.range) →
      ∃ m : M, n - f m ∈ H0 (AbsoluteGaloisGroup L) N) :
    Function.Injective (resH1CoeffMap R hφψ f hf) := by
  have hinj' : Function.Injective (f.comp (resRepEquiv M R φ).symm.toAddMonoidHom) :=
    hinj.comp (AddEquiv.injective _)
  rw [funext (resH1CoeffMap_apply R hφψ f hf)]
  refine (explicitMap1_injective_of_forall_exists
    (φ := (absoluteGaloisGroupRestrictEquiv L).symm.toContinuousMonoidHom)
    (absoluteGaloisGroupRestrictEquiv L).symm.surjective continuous_of_discreteTopology
    (map_symm_smul R hφψ f hf) hinj' fun n hn ↦ ?_).comp (AddEquiv.injective _)
  obtain ⟨m, hm⟩ := hdesc n fun g ↦ let ⟨y, hy⟩ := hn g; ⟨_, hy⟩
  exact ⟨resRepEquiv M R φ m, by
    rwa [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]⟩

/-- **Surjectivity of the change of coefficients.** Suppose that `N` is discrete, that `f : M → N`
is injective, and that every class of `H¹(Gal(Lˢ/L), N)` is represented by a cocycle with values in
`f(M)`. Then `H¹(G_L, M) → H¹(Gal(Lˢ/L), N)` is surjective. -/
theorem resH1CoeffMap_surjective_of_forall_exists [DiscreteTopology N]
    (hinj : Function.Injective f)
    (hrep : ∀ y : H1 (AbsoluteGaloisGroup L) N, ∃ c : Z1 (AbsoluteGaloisGroup L) N,
      (c : H1 (AbsoluteGaloisGroup L) N) = y ∧
        ∀ g, (c : AbsoluteGaloisGroup L → N) g ∈ f.range) :
    Function.Surjective (resH1CoeffMap R hφψ f hf) := by
  -- an injective map of discrete spaces is an embedding
  have hemb : Topology.IsEmbedding (f.comp (resRepEquiv M R φ).symm.toAddMonoidHom) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
      (hinj.comp (AddEquiv.injective _)) fun _ _ ↦ isClosed_discrete _).isEmbedding
  rw [funext (resH1CoeffMap_apply R hφψ f hf)]
  refine (explicitMap1_surjective_of_forall_exists (absoluteGaloisGroupRestrictEquiv L).symm
    hemb (map_symm_smul R hφψ f hf) fun y ↦ ?_).comp (AddEquiv.surjective _)
  obtain ⟨c, hc, hcf⟩ := hrep y
  refine ⟨c, hc, fun g ↦ ?_⟩
  obtain ⟨m, hm⟩ := hcf g
  exact ⟨resRepEquiv M R φ m, by
    rwa [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]⟩

end TauCeti
