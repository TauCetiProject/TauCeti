/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Symbol
public import TauCeti.Topology.VectorBundle.Coordinates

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
top-order jet of a linear map `L : TₓM → Vₓ` to the first jet of `L`
(`TauCeti.JetBundle.firstJetBundleEquiv_ofTop`). So it identifies the exact sequences
`0 → Hom(TM, V) → J¹V → V → 0` of the two constructions.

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
    I.range_eq_univ, fderivWithin_univ, fderivWithin_univ]
  rfl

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
  -- Components of order at most one are symmetric, so the `1`-jet is not changed by its
  -- symmetrization.
  have hjet (k : Fin 2) : toJets 𝕜 E F 1 (jet I F 1 s x) k =
      iteratedFDeriv 𝕜 k.val (FirstJetBundle.localRep I F s x) (extChartAt I x x) := by
    rw [toJets_jet_apply]
    exact ContinuousMultilinearMap.symmetrize_eq_self fun v σ ↦ mem_symmetricJets.1
      (mem_symmetricJets_one fun k : Fin 2 ↦
        iteratedFDeriv 𝕜 k.val (FirstJetBundle.localRep I F s x) (extChartAt I x x)) k v σ
  refine Prod.ext ?_ ?_
  · rw [firstJetBundleEquiv_apply_fst, hjet, FirstJetBundle.jet_fst,
      ← FirstJetBundle.localRep_extChartAt I F s (mem_chart_source H x)]
    exact iteratedFDeriv_zero_apply _
  · rw [firstJetBundleEquiv_apply_snd, hjet, FirstJetBundle.jet_snd, I.range_eq_univ,
      fderivWithin_univ]
    ext v
    simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]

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

/-- **`firstJetBundleEquiv` identifies the kernels of the two projections to `V`.** The `1`-jet
with only a top component, the continuous linear map `L : TₓM → Vₓ` read as a multilinear map of
one variable, is sent to the first jet of `L`. -/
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
    (toJets_ofTop_last x A).trans (ContinuousMultilinearMap.symmetrize_eq_self fun v σ ↦
      congrArg B (funext fun j ↦ congrArg v (Subsingleton.elim _ _)))
  refine Prod.ext ?_ ?_
  · rw [firstJetBundleEquiv_apply_fst, FirstJetBundle.ofDeriv_fst,
      toJets_ofTop_of_ne_last x A (by decide)]
    rfl
  · rw [firstJetBundleEquiv_apply_snd, FirstJetBundle.ofDeriv_snd, hB]
    ext v
    -- Both sides are `L v` read in the trivialization at `x`.
    rfl

end Equiv

/-! ### Smoothness -/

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
  intro x₀
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  refine (contMDiffAt_const (c := (oneEquiv 𝕜 E F : SymmetricJet 𝕜 E F 1 →L[𝕜]
    F × (E →L[𝕜] F)))).congr_of_eventuallyEq ?_
  have hx₀ := FirstJetBundle.mem_baseSet_self (H := H) F V x₀
  filter_upwards [(FirstJetBundle.isOpen_baseSet F V x₀).mem_nhds hx₀] with y hy
  have hy' := FirstJetBundle.mem_baseSet_self (H := H) F V y
  refine ContinuousLinearMap.ext fun A ↦ ?_
  refine (congrArg (fun T ↦ T A) (VectorBundleCore.inCoordinates_eq (jetBundleCore I F V 1)
    (firstJetBundleCore I F V) (x₀ := x₀) (y₀ := x₀)
    (firstJetBundleEquiv I F V y : JetBundle I F V 1 y →L[𝕜] FirstJetBundle I F V y)
    (by rwa [jetBundleCore_baseSet, jetBundleCore_indexAt])
    (by rwa [firstJetBundleCore_baseSet, firstJetBundleCore_indexAt]))).trans ?_
  simp only [jetBundleCore_indexAt, jetBundleCore_coordChange, firstJetBundleCore_indexAt,
    firstJetBundleCore_coordChange]
  -- The first-jet coordinate change back to the chart at `x₀` undoes the `1`-jet one.
  exact (FirstJetBundle.coordChange_oneEquiv hy' hy _).trans (congrArg (oneEquiv 𝕜 E F)
    ((coordChange_comp_apply hy hy' hy A).trans (coordChange_self_apply hy A)))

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
  intro x₀
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  refine (contMDiffAt_const (c := ((oneEquiv 𝕜 E F).symm : F × (E →L[𝕜] F) →L[𝕜]
    SymmetricJet 𝕜 E F 1))).congr_of_eventuallyEq ?_
  have hx₀ := FirstJetBundle.mem_baseSet_self (H := H) F V x₀
  filter_upwards [(FirstJetBundle.isOpen_baseSet F V x₀).mem_nhds hx₀] with y hy
  have hy' := FirstJetBundle.mem_baseSet_self (H := H) F V y
  refine ContinuousLinearMap.ext fun p ↦ ?_
  refine (congrArg (fun T ↦ T p) (VectorBundleCore.inCoordinates_eq (firstJetBundleCore I F V)
    (jetBundleCore I F V 1) (x₀ := x₀) (y₀ := x₀)
    ((firstJetBundleEquiv I F V y).symm : FirstJetBundle I F V y →L[𝕜] JetBundle I F V 1 y)
    (by rwa [firstJetBundleCore_baseSet, firstJetBundleCore_indexAt])
    (by rwa [jetBundleCore_baseSet, jetBundleCore_indexAt]))).trans ?_
  simp only [jetBundleCore_indexAt, jetBundleCore_coordChange, firstJetBundleCore_indexAt,
    firstJetBundleCore_coordChange]
  -- The `1`-jet coordinate change back to the chart at `x₀` undoes the first-jet one.
  exact (coordChange_oneEquiv_symm hy' hy _).trans (congrArg (oneEquiv 𝕜 E F).symm
    ((FirstJetBundle.coordChange_comp_apply hy hy' hy p).trans
      (FirstJetBundle.coordChange_self_apply hy p)))

end JetBundle

end TauCeti
