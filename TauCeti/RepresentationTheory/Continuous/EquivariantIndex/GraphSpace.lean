/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# The equivariant index of closed operators on a common domain

Let a compact group `G` act on Hilbert spaces `H` and `K` by strongly continuous unitary
representations `π` and `ρ`, let `ι : D →L H` be an injective operator from a Banach space, and let
`A : D →L K`. The partial operator `ι x ↦ A x`, with domain `range ι`
(`LinearMap.domainOperator`), is the form taken by an elliptic operator of order `m` realized in
`L²` with domain the Sobolev space `H^m`. When it is closed and commutes with the actions, it is an
intertwining map from its graph space (`LinearPMap.graphSndIntertwiningMap`), and when it is
Fredholm it has an equivariant index `[ker] - [coker]` in the representation ring of `G`
(`ContIntertwiningMap.equivariantIndex`).

Operators `A'` with the same domain have graph spaces equivalent to that of `A` as
representations (`ContinuousLinearMap.domainOperatorGraphSpaceRepresentationEquiv`), so all of
them can be read as intertwining maps on the single graph space of `A`, through which they are
`A'` composed with a fixed isomorphism onto `D`. This turns the homotopy invariance of the
equivariant index on fixed Hilbert spaces into statements about the operators `A' : D →L K`:

* **Compact perturbations.** If `A' - A` is compact, then `A` and `A'` have the same
  equivariant index
  (`equivariantIndex_graphSndIntertwiningMap_eq_of_isCompactOperator_sub` in
  `ContinuousLinearMap`).
  For elliptic operators this says that perturbations of lower order keep the equivariant index.
* **Continuous families.** Along a family `x ↦ A x` continuous in the norm of `D →L K`, the
  equivariant index is locally constant
  (`ContinuousLinearMap.isLocallyConstant_equivariantIndex_graphSndIntertwiningMap`).
  For elliptic operators of order `m` the norm of `D →L K` is that of operators
  `H^m → L²`, so the equivariant index is constant along homotopies of elliptic operators
  continuous from `H^m` to `L²`.

Precomposing instead with an equivariant isomorphism onto the domain changes the source space but
not the equivariant index: if `B : σ →ⁱL π` is injective with range the domain of a closed
equivariant `f`, then `x ↦ f (B x)` is a bounded intertwining map with the equivariant index of `f`
(`LinearPMap.exists_equivariantIndex_eq_of_range_eq_domain`). For elliptic operators this is the
invariance of the equivariant index under changing the order by an invariant spectral power.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the index of an equivariant elliptic operator depends only on the homotopy class
  of its symbol).
-/

public section

open Filter LinearPMap Topology
open scoped ContRepresentation

namespace LinearPMap

variable {𝕜 G X H K : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup K]
  [NormedSpace 𝕜 K] [CompleteSpace K] {σ : ContRepresentation 𝕜 G X}
  {π : ContRepresentation 𝕜 G H} {ρ : ContRepresentation 𝕜 G K} {f : H →ₗ.[𝕜] K}

/-- **Precomposing with an isomorphism onto the domain keeps the equivariant index.** Let
`f : H →ₗ.[𝕜] K` be a closed operator commuting with `π` and `ρ`, Fredholm on its graph space, and
let `B : σ →ⁱL π` be an injective intertwining map whose range is the domain of `f`. Then
`x ↦ f (B x)` is an intertwining map `T : σ →ⁱL ρ` of Banach spaces, bounded by the closed graph
theorem, and it is Fredholm with the equivariant index of `f`: `B` is an equivalence of `σ` with
the representation on the graph space of `f`, through which `T` is `f`. -/
theorem exists_equivariantIndex_eq_of_range_eq_domain (hcl : f.IsClosed)
    (hf : f.IsEquivariant π ρ) (B : σ →ⁱL π) (hB : Function.Injective B)
    (hBf : B.toContinuousLinearMap.range = f.domain)
    (hF : (graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm)
    (hσ : ∀ x, Continuous fun g ↦ σ g x) (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hρ : ∀ w, Continuous fun g ↦ ρ g w) :
    ∃ T : σ →ⁱL ρ, (∀ x, (B x, T x) ∈ f.graph) ∧
      ∃ hT : T.toContinuousLinearMap.IsFredholm,
        T.equivariantIndex hT hσ hρ = (graphSndIntertwiningMap hf).equivariantIndex hF
          (continuous_graphSpaceRepresentation_apply hf hπ hρ) hρ := by
  have := hcl.completeSpace_graphSpace
  -- `B` is an isomorphism of `X` onto the graph space, since both have the domain of `f` as image
  -- in `H`.
  obtain ⟨e, he⟩ := B.toContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    f.graphFst hB f.graphFst_injective (by rw [hBf, range_graphFst])
  have hfst (x : X) : ((e x : f.graphSpace) : WithLp 2 (H × K)).fst = B x := by
    simpa using DFunLike.congr_fun he x
  let E : σ.Equiv (f.graphSpaceRepresentation π ρ hf) := .mk e fun g ↦ by
    ext1 x
    refine f.graphFst_injective ?_
    simp [hfst, B.isIntertwining]
  refine ⟨(graphSndIntertwiningMap hf).comp E.toContIntertwiningMap, fun x ↦ ?_,
    hF.comp_equiv E.toContinuousLinearEquiv,
    ContIntertwiningMap.equivariantIndex_comp_equiv _ E hF hσ _ hρ⟩
  simpa [E, hfst] using (f.mem_graphSpace_iff).1 (e x).property

end LinearPMap

namespace ContinuousLinearMap

variable {𝕜 G D H K : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup D] [NormedSpace 𝕜 D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup K]
  [InnerProductSpace 𝕜 K] [CompleteSpace K] {π : ContRepresentation 𝕜 G H}
  {ρ : ContRepresentation 𝕜 G K} {ι : D →L[𝕜] H} {hι : Function.Injective ι}
  (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
  (hπu : π.IsUnitary) (hρu : ρ.IsUnitary)

include hπu hρu in
/-- **Compact perturbations on a common domain keep the equivariant index.** Let `A, A' : D →L K`
be such that the partial operators `ι x ↦ A x` and `ι x ↦ A' x`, with domain `range ι`, are closed,
commute with unitary representations `π` and `ρ` of a compact group, and are Fredholm on their
graph spaces. If `A' - A` is compact, they have the same equivariant index. (That `A'` is Fredholm
follows from the other hypotheses; it is assumed only because its equivariant index takes it as an
argument.) -/
theorem equivariantIndex_graphSndIntertwiningMap_eq_of_isCompactOperator_sub
    {A A' : D →L[𝕜] K}
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed)
    (hcl' : (ι.toLinearMap.domainOperator A'.toLinearMap hι).IsClosed)
    (hf : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsEquivariant π ρ)
    (hf' : (ι.toLinearMap.domainOperator A'.toLinearMap hι).IsEquivariant π ρ)
    (hF : (graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm)
    (hF' : (graphSndIntertwiningMap hf').toContinuousLinearMap.IsFredholm)
    (hC : IsCompactOperator (A' - A)) :
    (graphSndIntertwiningMap hf').equivariantIndex hF'
        (continuous_graphSpaceRepresentation_apply hf' hπ hρ) hρ =
      (graphSndIntertwiningMap hf).equivariantIndex hF
        (continuous_graphSpaceRepresentation_apply hf hπ hρ) hρ := by
  have := hcl.completeSpace_graphSpace
  let e := domainOperatorGraphSpaceRepresentationEquiv hcl hcl' hf hf'
  let T := graphSndIntertwiningMap hf
  let T' := (graphSndIntertwiningMap hf').comp e.toContIntertwiningMap
  have hπ₀ := continuous_graphSpaceRepresentation_apply hf hπ hρ
  -- Read on the graph space of `A`, the operators `A` and `A'` are `A` and `A'` composed with the
  -- same isomorphism onto `D`, so their difference is compact.
  have hT :
      T.toContinuousLinearMap = A ∘L ((domainOperatorGraphSpaceEquiv hcl).symm : _ →L[𝕜] D) := by
    ext z
    obtain ⟨x, rfl⟩ := (domainOperatorGraphSpaceEquiv hcl).surjective z
    simp [T]
  have hT' : T'.toContinuousLinearMap =
      A' ∘L ((domainOperatorGraphSpaceEquiv hcl).symm : _ →L[𝕜] D) :=
    toContinuousLinearMap_graphSndIntertwiningMap_comp_domainOperatorGraphSpaceRepresentationEquiv
      hcl hcl' hf hf'
  have hC' : IsCompactOperator (T' - T).toContinuousLinearMap := by
    rw [ContIntertwiningMap.toContinuousLinearMap_sub, hT, hT', ← sub_comp]
    exact hC.comp_clm _
  calc (graphSndIntertwiningMap hf').equivariantIndex hF' _ hρ
      = T'.equivariantIndex (hF'.comp_equiv e.toContinuousLinearEquiv) hπ₀ hρ :=
        (ContIntertwiningMap.equivariantIndex_comp_equiv _ e hF' hπ₀ _ hρ).symm
    _ = (T + (T' - T)).equivariantIndex (hF.add_of_isCompactOperator hC') hπ₀ hρ :=
        ContIntertwiningMap.equivariantIndex_congr (add_sub_cancel T T').symm _ _ hπ₀ hρ
    _ = T.equivariantIndex hF hπ₀ hρ :=
        ContIntertwiningMap.equivariantIndex_add_of_isCompactOperator hπ₀ hρ
          (isUnitary_graphSpaceRepresentation hf hπu hρu) hρu hF hC'

include hπu hρu in
/-- **The equivariant index is locally constant along continuous families on a common domain.**
Let `x ↦ A x` be a family of operators `D →L K`, continuous in operator norm, such that each
partial operator `ι y ↦ A x y`, with domain `range ι`, is closed, commutes with unitary
representations `π` and `ρ` of a compact group, and is Fredholm on its graph space. Then its
equivariant index is a locally constant function of `x`. -/
theorem isLocallyConstant_equivariantIndex_graphSndIntertwiningMap {X : Type*}
    [TopologicalSpace X] {A : X → D →L[𝕜] K} (hA : Continuous A)
    (hcl : ∀ x, (ι.toLinearMap.domainOperator (A x).toLinearMap hι).IsClosed)
    (hf : ∀ x, (ι.toLinearMap.domainOperator (A x).toLinearMap hι).IsEquivariant π ρ)
    (hF : ∀ x, (graphSndIntertwiningMap (hf x)).toContinuousLinearMap.IsFredholm) :
    IsLocallyConstant fun x ↦ (graphSndIntertwiningMap (hf x)).equivariantIndex (hF x)
      (continuous_graphSpaceRepresentation_apply (hf x) hπ hρ) hρ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ ↦ ?_
  have := (hcl x₀).completeSpace_graphSpace
  have hπ₀ := continuous_graphSpaceRepresentation_apply (hf x₀) hπ hρ
  -- Read every `A x` on the graph space of `A x₀`.
  let T : X → (graphSpaceRepresentation _ π ρ (hf x₀)) →ⁱL ρ := fun x ↦
    (graphSndIntertwiningMap (hf x)).comp
      (domainOperatorGraphSpaceRepresentationEquiv (hcl x₀) (hcl x) (hf x₀) (hf x)
        ).toContIntertwiningMap
  have hT (x : X) : (T x).toContinuousLinearMap.IsFredholm :=
    (hF x).comp_equiv (domainOperatorGraphSpaceRepresentationEquiv (hcl x₀) (hcl x) (hf x₀)
      (hf x)).toContinuousLinearEquiv
  have hindex (x : X) {hS : (T x).toContinuousLinearMap.IsFredholm} :
      (T x).equivariantIndex hS hπ₀ hρ =
        (graphSndIntertwiningMap (hf x)).equivariantIndex (hF x)
          (continuous_graphSpaceRepresentation_apply (hf x) hπ hρ) hρ :=
    ContIntertwiningMap.equivariantIndex_comp_equiv _ _ (hF x) hπ₀ _ hρ
  obtain ⟨ε, hε, hball⟩ := ContIntertwiningMap.exists_pos_equivariantIndex_eq_of_norm_sub_lt hπ₀
    hρ (isUnitary_graphSpaceRepresentation (hf x₀) hπu hρu) hρu (T x₀) (hT x₀)
  -- Through the fixed isomorphism of the graph space of `A x₀` onto `D`, `T x` is `A x`, so it
  -- depends continuously on `x`.
  have hTA (x : X) : (T x).toContinuousLinearMap =
      A x ∘L ((domainOperatorGraphSpaceEquiv (hcl x₀)).symm : _ →L[𝕜] D) :=
    toContinuousLinearMap_graphSndIntertwiningMap_comp_domainOperatorGraphSpaceRepresentationEquiv
      (hcl x₀) (hcl x) (hf x₀) (hf x)
  set S := (domainOperatorGraphSpaceEquiv (hcl x₀)).symm.toContinuousLinearMap
  filter_upwards [Metric.tendsto_nhds.1 (hA.tendsto x₀) (ε / (‖S‖ + 1)) (by positivity)] with x hx
  have hlt : ‖(T x).toContinuousLinearMap - (T x₀).toContinuousLinearMap‖ < ε := by
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hx
    rw [hTA, hTA, ← sub_comp]
    calc ‖(A x - A x₀) ∘L S‖ ≤ ‖A x - A x₀‖ * ‖S‖ := opNorm_comp_le _ _
      _ ≤ ‖A x - A x₀‖ * (‖S‖ + 1) := by gcongr; linarith
      _ < ε := hx
  obtain ⟨hTx, heq⟩ := hball (T x) hlt
  rw [← hindex x (hS := hTx), heq, hindex x₀]

end ContinuousLinearMap
