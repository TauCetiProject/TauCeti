/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.Reductive
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Ascent.Basic
import TauCeti.Geometry.Lie.RealReductive.Matrix
import TauCeti.Topology.Algebra.PointTopology.RealComponents

/-!
# Real and complex points of reductive groups are real reductive

Let `G` be a linearly reductive group of finite type over a field `k`, for instance a connected
reductive group over a field of characteristic zero
(`TauCeti.reductiveCommHopfAlgProperty.linearlyReductive`).

* For a homomorphism `k → ℝ`, the topological group `G(ℝ)`, with any Lie group structure, is real
  reductive (`TauCeti.Lie.isRealReductive_realPoints`).
* For a homomorphism `k → ℂ`, the topological group `G(ℂ)`, with any real Lie group structure, is
  real reductive (`TauCeti.Lie.isRealReductive_complexPoints`).

A closed immersion into `GLₙ` embeds the group of points as a closed subgroup of `GLₙ(ℝ)` or
`GLₙ(ℂ)`. By the theorem of Mostow a conjugate of this subgroup is stable under the conjugate
transpose, so the statements follow from `TauCeti.Lie.isRealReductive_of_isClosedEmbedding`.

## References

* G. D. Mostow, *Self-adjoint groups*, Ann. of Math. 62 (1955), 44–55.
* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, §1.
-/

public section

open Matrix.GeneralLinearGroup WithConv
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.Lie

open PointTopology GeneralLinear

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HE : Type*} [TopologicalSpace HE] {I : ModelWithCorners ℝ E HE}
  {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- A Lie group with finitely many components and a closed embedding into `GL(m, 𝕜)` is real
reductive if a conjugate of its image is stable under the conjugate transpose. -/
private theorem isRealReductive_of_conj_smul_range {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m]
    [DecidableEq m] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HE G] [LieGroup I ∞ G]
    [Finite (ConnectedComponents G)] {f : G →* Matrix.GeneralLinearGroup m 𝕜}
    (hf : Topology.IsClosedEmbedding f) {a : Matrix.GeneralLinearGroup m 𝕜}
    (ha : ∀ g ∈ MulAut.conj a • f.range, star g ∈ MulAut.conj a • f.range) :
    IsRealReductive I G := by
  have hrange : ((MulAut.conj a).toMonoidHom.comp f).range = MulAut.conj a • f.range :=
    (MonoidHom.map_range _ f).symm
  refine isRealReductive_of_isClosedEmbedding (f := (MulAut.conj a).toMonoidHom.comp f)
    (((Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)).isClosedEmbedding.comp hf) ?_
  rwa [hrange]

/-- **The real points of a linearly reductive group are a real reductive group.** Let `G` be a
linearly reductive group of finite type over a field `k` with a homomorphism to `ℝ`. For any Lie
group structure on the topological group `G(ℝ)`, it is real reductive. -/
theorem isRealReductive_realPoints [Algebra k ℝ]
    [ChartedSpace HE (WithConv (H →ₐ[k] ℝ))] [LieGroup I ∞ (WithConv (H →ₐ[k] ℝ))]
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    IsRealReductive I (WithConv (H →ₐ[k] ℝ)) := by
  obtain ⟨e⟩ : Nonempty (ClosedImmersion ℝ (ℝ ⊗[k] H)) := inferInstance
  obtain ⟨a, ha⟩ := e.exists_isSelfAdjointLinearGroup_conj_smul_range_onPoints (hH.baseChange ℝ)
  let b : WithConv (H →ₐ[k] ℝ) ≃ₜ* WithConv (ℝ ⊗[k] H →ₐ[ℝ] ℝ) :=
    baseChangePointsContinuousMulEquiv
  have hrange : ((e.onPoints ℝ).comp b.toMulEquiv.toMonoidHom).range = (e.onPoints ℝ).range :=
    MonoidHom.range_comp_of_surjective _ _ b.surjective
  exact isRealReductive_of_conj_smul_range (f := (e.onPoints ℝ).comp b.toMulEquiv.toMonoidHom)
    ((e.isClosedEmbedding_onPoints ℝ).comp b.toHomeomorph.isClosedEmbedding)
    (a := a) (by rw [hrange]; exact ha.star_mem)

/-- **The complex points of a linearly reductive group are a real reductive group.** Let `G` be a
linearly reductive group of finite type over a field `k` with a homomorphism to `ℂ`. For any real
Lie group structure on the topological group `G(ℂ)`, it is real reductive. -/
theorem isRealReductive_complexPoints [Algebra k ℂ]
    [ChartedSpace HE (WithConv (H →ₐ[k] ℂ))] [LieGroup I ∞ (WithConv (H →ₐ[k] ℂ))]
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    IsRealReductive I (WithConv (H →ₐ[k] ℂ)) := by
  obtain ⟨e⟩ : Nonempty (ClosedImmersion k H) := inferInstance
  obtain ⟨a, ha⟩ := e.exists_forall_star_mem_conj_smul_range_onPoints_complex hH
  exact isRealReductive_of_conj_smul_range (e.isClosedEmbedding_onPoints ℂ) ha

end TauCeti.Lie
