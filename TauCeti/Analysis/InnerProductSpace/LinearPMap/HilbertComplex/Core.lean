/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.GraphSpace
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting

/-!
# Common graph cores from Hodge eigenvectors

For the joint operator `T u = (d₀† u, d₁ u)`, the graph inner product against a Laplacian
eigenvector of eigenvalue `c` is the ambient inner product weighted by `1 + c`.
Thus any total family of such vectors spans a core of `T`. This promotes completeness in
the ambient Hilbert space to simultaneous approximation of the two derivatives, as needed
for Fourier expansions of differential forms. Neither orthogonality of the family nor
the complex relation between the two operators is required.

The graph-space argument uses `LinearPMap.inner_hodgeLaplacian` and follows the orthogonal
complement method of `LinearPMap.denseRange_toGraphSpace_adjointComp_domain`.
-/

public section

open scoped LinearPMap InnerProductSpace

namespace LinearPMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G}

/-- Pairing a graph vector with a vector in the Laplacian domain amounts to moving
both derivatives onto the latter. -/
theorem inner_toGraphSpace_of_mem_graph_hodgeLaplacian (hc₀ : d₀.IsClosable)
    (hd₁ : Dense (d₁.domain : Set F)) (x y : (d₀†.withLpProd 2 d₁).domain) {z : F}
    (hx : ((x : F), z) ∈ (hodgeLaplacian d₀ d₁).graph) :
    ⟪(d₀†.withLpProd 2 d₁).toGraphSpace x, (d₀†.withLpProd 2 d₁).toGraphSpace y⟫_𝕜 =
      ⟪(x : F) + z, (y : F)⟫_𝕜 := by
  have hx' := mem_domain_of_mem_graph hx
  rw [inner_toGraphSpace, withLpProd_apply x, inner_toLp_withLpProd_apply, inner_add_left,
    (image_iff hx').mpr hx, inner_hodgeLaplacian hc₀ hd₁ _
      (withLpProd_domain_le_left y.property) (withLpProd_domain_le_right y.property)]

/-- A total family of Laplacian eigenvectors spans a core for the joint operator
`u ↦ (d₀† u, d₁ u)`. In particular, a single approximating sequence suffices for both
components of the energy. -/
theorem hasCore_withLpProd_of_hodgeLaplacian [CompleteSpace G]
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    {ι : Type*} {v : ι → F} (hv : (Submodule.span 𝕜 (Set.range v)).topologicalClosure = ⊤)
    (he : ∀ i, ∃ c : 𝕜, (v i, c • v i) ∈ (hodgeLaplacian d₀ d₁).graph) :
    (d₀†.withLpProd 2 d₁).HasCore (Submodule.span 𝕜 (Set.range v)) := by
  let T := d₀†.withLpProd 2 d₁
  have hc : T.IsClosed := (adjoint_isClosed hd₀).withLpProd hc₁
  let : CompleteSpace T.graphSpace := hc.completeSpace_graphSpace
  have hle : Submodule.span 𝕜 (Set.range v) ≤ T.domain := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨_, h⟩ := he i
    have hi := mem_domain_of_mem_graph h
    exact mem_withLpProd_domain.mpr ⟨hodgeLaplacian_domain_le_adjoint_domain hi,
      hodgeLaplacian_domain_le_domain hi⟩
  have hd : Dense (T.domain : Set F) :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr hv).mono hle
  have hc₀ := isClosable_of_dense_adjoint_domain hd₀ (hd.mono withLpProd_domain_le_left)
  have hd₁ : Dense (d₁.domain : Set F) := hd.mono withLpProd_domain_le_right
  let J := T.toGraphSpace.toLinearMap.comp (Submodule.inclusion hle)
  suffices DenseRange J from hc.hasCore_of_denseRange_toGraphSpace hle this
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  refine (Submodule.topologicalClosure_eq_top_iff (𝕜 := 𝕜) (E := T.graphSpace)
    (K := J.range)).mpr ?_
  rw [Submodule.eq_bot_iff]
  intro g hg
  obtain ⟨y, rfl⟩ := T.toGraphSpace.surjective g
  suffices (y : F) = 0 by
    have hy : y = 0 := Subtype.ext this
    rw [hy, _root_.map_zero]
  apply (Submodule.dense_iff_topologicalClosure_eq_top.mpr hv).eq_zero_of_mem_orthogonal
  refine Submodule.mem_orthogonal_span_range_iff.mpr fun i ↦ ?_
  obtain ⟨c, hi⟩ := he i
  have hvi := Submodule.subset_span (R := 𝕜) (Set.mem_range_self (f := v) i)
  let x : T.domain := ⟨v i, hle hvi⟩
  have hxy : ⟪T.toGraphSpace x, T.toGraphSpace y⟫_𝕜 = 0 :=
    hg _ (LinearMap.mem_range_self J ⟨v i, hvi⟩)
  have hpair (w : T.domain) :
      ⟪T.toGraphSpace x, T.toGraphSpace w⟫_𝕜 = starRingEnd 𝕜 (1 + c) * ⟪v i, (w : F)⟫_𝕜 := by
    rw [inner_toGraphSpace_of_mem_graph_hodgeLaplacian hc₀ hd₁ x w hi,
      ← inner_smul_left, add_smul, one_smul]
  rw [hpair] at hxy
  rcases mul_eq_zero.mp hxy with hz | hz
  · -- If the weight vanishes, the graph vector itself must be zero.
    have hzero : T.toGraphSpace x = 0 :=
      inner_self_eq_zero.mp (by rw [hpair, hz, zero_mul])
    have hx : x = 0 := T.toGraphSpace.map_eq_zero_iff.mp hzero
    have hvi' : v i = 0 := congrArg Subtype.val hx
    rw [hvi', inner_zero_left]
  · exact hz

end LinearPMap
