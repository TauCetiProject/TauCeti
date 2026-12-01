/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Symbol
public import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The bundle of `1`-jets is the first-jet bundle

A vector bundle `V → M` with model fibre `F`, over a boundaryless manifold modelled on `E`, has
two constructions of its jets of order one. The first-jet bundle `TauCeti.FirstJetBundle` has
fibre `F × (E →L[𝕜] F)`, the value and the chart derivative of a local representative of a
section, with the first-order chain and product rules as coordinate changes. The bundle of
`r`-jets `TauCeti.JetBundle` at `r = 1` has fibre the symmetric `1`-jets
`TauCeti.SymmetricJet 𝕜 E F 1`, the components of order zero and one of a local representative,
with the coordinate changes of symmetric jets. This file shows that they agree.

The fibres are identified by `TauCeti.SymmetricJet.oneEquiv`, which reads the component of order
zero as a vector and the component of order one as a continuous linear map. It intertwines the
two coordinate changes on every chart overlap (`TauCeti.FirstJetBundle.coordChange_oneEquiv`),
since the coordinate change of a symmetric `1`-jet is the first-jet transformation of the
derivatives of the coordinate maps (`TauCeti.SymmetricJet.oneEquiv_symmetricJetCoordChange`).
Both bundles are indexed by the points of `M` with the same chart domains, so the fibrewise
equivalences `TauCeti.JetBundle.firstJetBundleEquiv` form a vector bundle isomorphism: in the
preferred trivializations of the two bundles it is the constant `oneEquiv`. It is a `C^n` bundle
morphism in both directions when `M` and `V` are `C^(n+1)`
(`TauCeti.JetBundle.contMDiff_firstJetBundleEquiv`,
`TauCeti.JetBundle.contMDiff_firstJetBundleEquiv_symm`).

The isomorphism is compatible with the structure of both bundles: it sends the `1`-jet `j¹s(x)`
of any section to its first jet (`TauCeti.JetBundle.firstJetBundleEquiv_jet`), it commutes with
the projections to `V` (`TauCeti.JetBundle.value_firstJetBundleEquiv`), and it sends the
top-order jet of a linear map `L : TₓM → Vₓ` to `TauCeti.FirstJetBundle.ofDeriv L`, the first jet
with value zero and derivative `L` (`TauCeti.JetBundle.firstJetBundleEquiv_ofTop`). So it matches
the two inclusions of `Hom(TₓM, Vₓ)`, whose images are the kernel of the truncation to order zero
(`TauCeti.JetBundle.range_ofTop`) and the kernel of the projection to `V`
(`TauCeti.FirstJetBundle.range_ofDeriv`), and it identifies the exact sequences
`0 → Hom(TM, V) → J¹V → V → 0` of the two constructions. The inverse forms are
`TauCeti.JetBundle.firstJetBundleEquiv_symm_jet`, `TauCeti.JetBundle.value_firstJetBundleEquiv_symm`
and `TauCeti.JetBundle.firstJetBundleEquiv_symm_ofDeriv`.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.2–12.5 and 12.16–12.17.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

open SymmetricJet

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-! The bundle of `1`-jets `JetBundle I F V 1` asks for the smoothness of `M` and `V` at the cast
`((1 : ℕ) : ℕ∞ω)` of its order, while the first-jet bundle asks for it at `1 : ℕ∞ω`. These local
instances supply the former from the latter. -/

local instance instIsManifoldNatCastOne [IsManifold I 1 M] : IsManifold I ((1 : ℕ) : ℕ∞ω) M := by
  rwa [Nat.cast_one]

local instance instContMDiffVectorBundleNatCastOne [ContMDiffVectorBundle 1 F V I] :
    ContMDiffVectorBundle ((1 : ℕ) : ℕ∞ω) F V I := by
  rwa [Nat.cast_one]

/-- **The two coordinate changes of jets of order one agree.** On a chart overlap, the
first-jet coordinate change of the pair read from a symmetric `1`-jet is the pair read from its
coordinate change of `1`-jets. -/
theorem FirstJetBundle.coordChange_oneEquiv [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
    {i j y : M} (hi : y ∈ baseSet (H := H) F V i) (hj : y ∈ baseSet (H := H) F V j)
    (A : SymmetricJet 𝕜 E F 1) :
    coordChange I F V i j y (oneEquiv 𝕜 E F A) =
      oneEquiv 𝕜 E F (JetBundle.coordChange I F V 1 i j y A) := by
  rw [coordChange_apply, JetBundle.coordChange_def, oneEquiv_symmetricJetCoordChange
    ((contDiffAt_ext_coord_change_of_mem_baseSet I hi hj).differentiableAt one_ne_zero)
    ((contDiffAt_fiberCoordChange ((mem_baseSet_iff F V).1 hi).1 hj).differentiableAt
      one_ne_zero),
    ContinuousLinearMap.firstJetPullback_apply,
    fiberCoordChange_extChartAt ((mem_baseSet_iff F V).1 hj).2, tangentCoordChange_def,
    I.range_eq_univ, fderivWithin_univ, fderivWithin_univ, ContinuousLinearEquiv.coe_coe]

/-- The coordinate change of `1`-jets of the symmetric `1`-jet of a pair is the symmetric `1`-jet
of its first-jet coordinate change. -/
theorem JetBundle.coordChange_oneEquiv_symm [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
    {i j y : M} (hi : y ∈ FirstJetBundle.baseSet (H := H) F V i)
    (hj : y ∈ FirstJetBundle.baseSet (H := H) F V j) (p : F × (E →L[𝕜] F)) :
    coordChange I F V 1 i j y ((oneEquiv 𝕜 E F).symm p) =
      (oneEquiv 𝕜 E F).symm (FirstJetBundle.coordChange I F V i j y p) := by
  rw [ContinuousLinearEquiv.eq_symm_apply, ← FirstJetBundle.coordChange_oneEquiv hi hj,
    ContinuousLinearEquiv.apply_symm_apply]

namespace JetBundle

section Equiv

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

variable (I F V) in
/-- **The bundle of `1`-jets is the first-jet bundle.** At each point, the fibre of `J₁V` is
identified with that of `J¹V` by reading the component of order zero of a symmetric `1`-jet as a
value and its component of order one as a derivative. These fibre maps intertwine the coordinate
changes (`TauCeti.FirstJetBundle.coordChange_oneEquiv`), so they form a vector bundle
isomorphism (`TauCeti.JetBundle.contMDiff_firstJetBundleEquiv`), and they send `1`-jets of
sections to their first jets (`TauCeti.JetBundle.firstJetBundleEquiv_jet`). -/
def firstJetBundleEquiv (x : M) : JetBundle I F V 1 x ≃L[𝕜] FirstJetBundle I F V x :=
  oneEquiv 𝕜 E F

/-- The fibre map of `firstJetBundleEquiv` is `SymmetricJet.oneEquiv`. -/
theorem firstJetBundleEquiv_apply (x : M) (A : JetBundle I F V 1 x) :
    firstJetBundleEquiv I F V x A = oneEquiv 𝕜 E F A :=
  (rfl)

/-- The value coordinate of the image of a `1`-jet under `firstJetBundleEquiv` is its component
of order zero. -/
@[simp]
theorem firstJetBundleEquiv_apply_fst (x : M) (A : JetBundle I F V 1 x) :
    (firstJetBundleEquiv I F V x A).1 = toJets 𝕜 E F 1 A 0 0 :=
  oneEquiv_apply_fst A

/-- The derivative coordinate of the image of a `1`-jet under `firstJetBundleEquiv` is its
component of order one. -/
@[simp]
theorem firstJetBundleEquiv_apply_snd (x : M) (A : JetBundle I F V 1 x) :
    (firstJetBundleEquiv I F V x A).2 = continuousMultilinearCurryFin1 𝕜 E F (toJets 𝕜 E F 1 A 1) :=
  oneEquiv_apply_snd A

/-- The inverse fibre map of `firstJetBundleEquiv` is the inverse of `SymmetricJet.oneEquiv`. -/
theorem firstJetBundleEquiv_symm_apply (x : M) (p : FirstJetBundle I F V x) :
    (firstJetBundleEquiv I F V x).symm p = (oneEquiv 𝕜 E F).symm p :=
  (rfl)

/-- **`firstJetBundleEquiv` sends `1`-jets of sections to first jets.** For every section `s`,
with no regularity assumption, the `1`-jet `j¹s(x)` of the bundle of `1`-jets corresponds to the
first jet of `s` at `x`: both are the value and the derivative at `x` of the local representative
of `s` in the chart and trivialization at `x`. -/
@[simp]
theorem firstJetBundleEquiv_jet (s : ∀ x, V x) (x : M) :
    firstJetBundleEquiv I F V x (jet I F 1 s x) = FirstJetBundle.jet I F s x := by
  rw [firstJetBundleEquiv_apply, jet_eq_symmetrizeJets_of_eventuallyEq EventuallyEq.rfl,
    oneEquiv_symmetrizeJets_iteratedFDeriv]
  refine Prod.ext ?_ ?_
  · rw [FirstJetBundle.jet_fst, FirstJetBundle.localRep_extChartAt I F s (mem_chart_source H x)]
  · rw [FirstJetBundle.jet_snd, I.range_eq_univ, fderivWithin_univ]

/-- **The inverse of `firstJetBundleEquiv` sends first jets to `1`-jets.** For every section `s`,
the first jet of `s` at `x` corresponds to its `1`-jet `j¹s(x)`. -/
@[simp]
theorem firstJetBundleEquiv_symm_jet (s : ∀ x, V x) (x : M) :
    (firstJetBundleEquiv I F V x).symm (FirstJetBundle.jet I F s x) = jet I F 1 s x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, firstJetBundleEquiv_jet]

/-- `firstJetBundleEquiv` commutes with the projections of the two bundles to `V`. -/
@[simp]
theorem value_firstJetBundleEquiv (x : M) (A : JetBundle I F V 1 x) :
    FirstJetBundle.value I F x (firstJetBundleEquiv I F V x A) = value x A := by
  rw [FirstJetBundle.value_apply, value_apply, firstJetBundleEquiv_apply_fst]

/-- The inverse of `firstJetBundleEquiv` commutes with the projections of the two bundles to
`V`. -/
@[simp]
theorem value_firstJetBundleEquiv_symm (x : M) (p : FirstJetBundle I F V x) :
    value x ((firstJetBundleEquiv I F V x).symm p) = FirstJetBundle.value I F x p := by
  rw [← value_firstJetBundleEquiv, ContinuousLinearEquiv.apply_symm_apply]

/-- **`firstJetBundleEquiv` matches the two inclusions of `Hom(TₓM, Vₓ)`.** The `1`-jet with only
a top component, the continuous linear map `L : TₓM → Vₓ` read as a multilinear map of one
variable, is sent to `FirstJetBundle.ofDeriv L`, the first jet with value zero and derivative `L`.
Together with `JetBundle.range_ofTop` (the kernel of the truncation to order zero) and
`FirstJetBundle.range_ofDeriv` (the kernel of the projection to `V`), this identifies the two
kernels. -/
@[simp]
theorem firstJetBundleEquiv_ofTop [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul 𝕜 (V x)] (x : M) (L : TangentSpace I x →L[𝕜] V x) :
    firstJetBundleEquiv I F V x
        (ofTop I F V 1 x
          (ContinuousMultilinearMap.ofSubsingleton 𝕜 (TangentSpace I x) (V x) (0 : Fin 1) L)) =
      FirstJetBundle.ofDeriv I F x L := by
  set A := ContinuousMultilinearMap.ofSubsingleton 𝕜 (TangentSpace I x) (V x) (0 : Fin 1) L
  set B : E [×1]→L[𝕜] F :=
    ((trivializationAt F V x).continuousLinearMapAt 𝕜 x).compContinuousMultilinearMap A
  -- A multilinear map of one variable is symmetric, so the top component of `ofTop A` is `B`.
  have hB : toJets 𝕜 E F 1 (ofTop I F V 1 x A) 1 = B :=
    (toJets_ofTop_last x A).trans (ContinuousMultilinearMap.symmetrize_eq_self_of_subsingleton B)
  refine Prod.ext ?_ ?_
  · rw [firstJetBundleEquiv_apply_fst, FirstJetBundle.ofDeriv_fst,
      toJets_ofTop_of_ne_last x A (by decide), zero_apply]
  · rw [firstJetBundleEquiv_apply_snd, FirstJetBundle.ofDeriv_snd, hB]
    ext v
    -- Both sides are `L v` read in the trivialization at `x`: `ofSubsingleton` evaluates `L` at
    -- the only argument and `compContinuousMultilinearMap` composes with the trivialization, both
    -- by definition. The simp lemmas for these do not fire, as `TangentSpace I x` is `E` only up to
    -- unfolding.
    rfl

/-- The inverse of `firstJetBundleEquiv` sends `FirstJetBundle.ofDeriv L`, the first jet with value
zero and derivative `L : TₓM → Vₓ`, to the `1`-jet with only a top component `L`, read as a
multilinear map of one variable. -/
@[simp]
theorem firstJetBundleEquiv_symm_ofDeriv [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul 𝕜 (V x)] (x : M) (L : TangentSpace I x →L[𝕜] V x) :
    (firstJetBundleEquiv I F V x).symm (FirstJetBundle.ofDeriv I F x L) =
      ofTop I F V 1 x
        (ContinuousMultilinearMap.ofSubsingleton 𝕜 (TangentSpace I x) (V x) (0 : Fin 1) L) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, firstJetBundleEquiv_ofTop]

end Equiv

/-! ### Smoothness -/

omit [I.Boundaryless] in
/-- A constant fibre map `φ` between two vector bundle cores over `M`, which have the same chart
domains and both use the chart at each point, is a `C^n` section of the hom bundle as soon as it
intertwines the coordinate changes: in the preferred trivializations at `x₀` it is `φ` near `x₀`.
This is shared by `contMDiff_firstJetBundleEquiv` and `contMDiff_firstJetBundleEquiv_symm`. -/
private theorem contMDiff_hom_const_of_coordChange {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {n : ℕ∞ω}
    (Z₁ : VectorBundleCore 𝕜 M F₁ M) (Z₂ : VectorBundleCore 𝕜 M F₂ M)
    (h₁ : ∀ x, Z₁.indexAt x = x) (h₂ : ∀ x, Z₂.indexAt x = x) (hbase : Z₂.baseSet = Z₁.baseSet)
    (φ : F₁ →L[𝕜] F₂) (hφ : ∀ {i j y : M} (v : F₁), y ∈ Z₁.baseSet i → y ∈ Z₁.baseSet j →
      Z₂.coordChange i j y (φ v) = φ (Z₁.coordChange i j y v)) :
    ContMDiff I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ Z₁.Fiber x →L[𝕜] Z₂.Fiber x) x φ) := by
  have hself (x : M) : x ∈ Z₁.baseSet x := by simpa only [h₁] using Z₁.mem_baseSet_at x
  refine contMDiff_hom_bundle_of_inCoordinates_eq_const (V := Z₁.Fiber) (W := Z₂.Fiber)
    (c := fun _ ↦ φ) fun x₀ y hy _ ↦ ?_
  -- The preferred trivialization of a core at `x₀` has base set `Z₁.baseSet (Z₁.indexAt x₀)`.
  have hy : y ∈ Z₁.baseSet x₀ := by rw [← h₁ x₀]; exact hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine (congrArg (fun T ↦ T v) (Z₁.inCoordinates_eq Z₂ (x₀ := x₀) (y₀ := x₀) φ
    (by rwa [h₁]) (by rwa [h₂, hbase]))).trans ?_
  simp only [ContinuousLinearMap.comp_apply, h₁, h₂]
  -- The coordinate change back to the chart at `x₀` undoes the one to the chart at `y`.
  rw [hφ _ (hself y) hy, Z₁.coordChange_comp _ _ _ y ⟨⟨hy, hself y⟩, hy⟩ v,
    Z₁.coordChange_self _ y hy v]

/-- **`firstJetBundleEquiv` is a `C^n` bundle morphism.** For a `C^(n+1)` vector bundle over a
`C^(n+1)` manifold, the fibre maps `J₁V → J¹V` form a `C^n` section of `Hom(J₁V, J¹V)`: in the
preferred trivializations at any point they are the constant map `SymmetricJet.oneEquiv`. -/
theorem contMDiff_firstJetBundleEquiv {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle (n + 1) F V I] :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    ContMDiff I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F 1 →L[𝕜] F × (E →L[𝕜] F))) n
      (fun x ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F 1 →L[𝕜] F × (E →L[𝕜] F))
        (E := fun x ↦ JetBundle I F V 1 x →L[𝕜] FirstJetBundle I F V x) x
        (firstJetBundleEquiv I F V x : JetBundle I F V 1 x →L[𝕜] FirstJetBundle I F V x)) := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
  refine contMDiff_hom_const_of_coordChange (I := I) (jetBundleCore I F V 1)
    (firstJetBundleCore I F V) (jetBundleCore_indexAt I F V 1) (firstJetBundleCore_indexAt I F V)
    (by rw [jetBundleCore_baseSet, firstJetBundleCore_baseSet]) (oneEquiv 𝕜 E F : _ →L[𝕜] _)
    fun A hi hj ↦ ?_
  rw [jetBundleCore_baseSet] at hi hj
  rw [jetBundleCore_coordChange, firstJetBundleCore_coordChange]
  exact FirstJetBundle.coordChange_oneEquiv hi hj A

/-- **The inverse of `firstJetBundleEquiv` is a `C^n` bundle morphism.** For a `C^(n+1)` vector
bundle over a `C^(n+1)` manifold, the fibre maps `J¹V → J₁V` form a `C^n` section of
`Hom(J¹V, J₁V)`. -/
theorem contMDiff_firstJetBundleEquiv_symm {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle (n + 1) F V I] :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    ContMDiff I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F) →L[𝕜] SymmetricJet 𝕜 E F 1)) n
      (fun x ↦ TotalSpace.mk' (F × (E →L[𝕜] F) →L[𝕜] SymmetricJet 𝕜 E F 1)
        (E := fun x ↦ FirstJetBundle I F V x →L[𝕜] JetBundle I F V 1 x) x
        ((firstJetBundleEquiv I F V x).symm :
          FirstJetBundle I F V x →L[𝕜] JetBundle I F V 1 x)) := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
  refine contMDiff_hom_const_of_coordChange (I := I) (firstJetBundleCore I F V)
    (jetBundleCore I F V 1) (firstJetBundleCore_indexAt I F V) (jetBundleCore_indexAt I F V 1)
    (by rw [jetBundleCore_baseSet, firstJetBundleCore_baseSet])
    ((oneEquiv 𝕜 E F).symm : _ →L[𝕜] _) fun p hi hj ↦ ?_
  rw [firstJetBundleCore_baseSet] at hi hj
  rw [jetBundleCore_coordChange, firstJetBundleCore_coordChange]
  exact coordChange_oneEquiv_symm hi hj p

end JetBundle

end TauCeti
