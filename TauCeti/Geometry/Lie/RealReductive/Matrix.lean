/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Adjoint
public import TauCeti.Analysis.Matrix.Cartan.Closed.GeneralLinear
public import TauCeti.Analysis.Matrix.Cartan.Closed.Symplectic
public import TauCeti.Geometry.Lie.RealReductive.Basic
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Analysis.Matrix.Cartan.Closed.Conjugation
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Classical
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Matrix.Realify

/-!
# Real reductive matrix groups

Let `𝕜` be `ℝ` or `ℂ`. A closed subgroup `H ≤ GL(m, 𝕜)`, stable under the conjugate transpose and
with finitely many connected components, is a real reductive Lie group, for any real Lie group
structure on the topological group `H` (`TauCeti.Lie.isRealReductive_of_star_mem`), such as the one
of the closed-subgroup theorem. More generally this holds for a Lie group with finitely many
connected components and a closed embedding into `GL(m, 𝕜)` whose image is stable under the
conjugate transpose (`TauCeti.Lie.isRealReductive_of_isClosedEmbedding`), or has a conjugate with
this property (`TauCeti.Lie.isRealReductive_of_isClosedEmbedding_of_conj`). The groups `GL(n, ℝ)`
and, through its realification, `GL(n, ℂ)` are real reductive for any real Lie group structure
(`TauCeti.Lie.isRealReductive_generalLinearGroup`). Two cases are written out:

* **`GL(n, ℝ)`**, with its Lie group structure as the group of units of the matrix algebra. For the
  datum `TauCeti.Lie.CartanInvolution.generalLinear n`, the Cartan involution is `θ g = (gᵀ)⁻¹`, its
  fixed subgroup `K` is `O(n)`, and `𝔭 = ker (dθ + 1)` consists of the symmetric matrices, so the
  global Cartan decomposition is the polar decomposition.
* **`Sp(2n, ℝ)`**, which is self-adjoint (`Subgroup.isSelfAdjointLinearGroup_GLSymplecticFin`), so
  it is real reductive by `Subgroup.IsSelfAdjointLinearGroup.isRealReductive`. For the datum
  `TauCeti.Lie.CartanInvolution.symplectic`, the Cartan involution is `θ g = (gᵀ)⁻¹` and its fixed
  subgroup is the realification of `U(n)`. The same group also has the datum
  `TauCeti.Lie.CartanInvolution.symplecticAdjoint` of its adjoint model, a double cover
  `Sp(2n, ℝ) → Ad(Sp(2n, ℝ))` whose covering homomorphism is not injective; for `n = 1` the group
  is `SL₂(ℝ)`. Its involution is again `θ g = (gᵀ)⁻¹`
  (`TauCeti.Lie.CartanInvolution.coe_symplecticAdjoint_θ`) and fixes the kernel `{±1}`: the other
  lift `g ↦ -(gᵀ)⁻¹` of the involution of the adjoint group is not a homomorphism.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 3.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

open scoped ContDiff Manifold Matrix.Norms.L2Operator Pointwise

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HE : Type*} [TopologicalSpace HE] {I : ModelWithCorners ℝ E HE}

/-- **A Lie group with a closed embedding onto a star-stable matrix group is real reductive**: let
`𝕜` be `ℝ` or `ℂ`, and let `f : G → GL(m, 𝕜)` be a homomorphism from a real Lie group with finitely
many components which is a closed embedding. If the image of `f` is stable under the conjugate
transpose, then `G` is real reductive. -/
theorem isRealReductive_of_isClosedEmbedding {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m]
    [DecidableEq m] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HE G] [LieGroup I ∞ G]
    [Finite (ConnectedComponents G)] {f : G →* GL m 𝕜} (hf : Topology.IsClosedEmbedding f)
    (hstar : ∀ g ∈ f.range, star g ∈ f.range) : IsRealReductive I G := by
  have hF := (isClosedEmbedding_realify m 𝕜).comp hf
  rw [← MonoidHom.coe_comp] at hF
  let F : G →ₜ* GL (m ⊕ m) ℝ := ⟨(realify m 𝕜).comp f, hF.continuous⟩
  have hfin : Finite (ConnectedComponents f.range) :=
    (hf.continuous.subtype_mk _).finite_connectedComponents_of_surjective f.rangeRestrict_surjective
  have h := Subgroup.isSelfAdjointLinearGroup_map_realify hf.isClosed_range hstar hfin
  rw [MonoidHom.map_range] at h
  exact isRealReductive_iff_nonempty_finiteCartanMatrixModel.2
    ⟨h.finiteCartanMatrixModel.congr (F.equivRangeOfIsEmbedding hF.isEmbedding).symm⟩

/-- **A Lie group with a closed embedding onto a conjugate of a star-stable matrix group is real
reductive**: let `𝕜` be `ℝ` or `ℂ`, and let `f : G → GL(m, 𝕜)` be a homomorphism from a real Lie
group with finitely many components which is a closed embedding. If a conjugate of the image of `f`
is stable under the conjugate transpose, then `G` is real reductive. -/
theorem isRealReductive_of_isClosedEmbedding_of_conj {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m]
    [DecidableEq m] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HE G] [LieGroup I ∞ G]
    [Finite (ConnectedComponents G)] {f : G →* GL m 𝕜}
    (hf : Topology.IsClosedEmbedding f) {a : GL m 𝕜}
    (ha : ∀ g ∈ MulAut.conj a • f.range, star g ∈ MulAut.conj a • f.range) :
    IsRealReductive I G := by
  have hconj : ⇑((MulAut.conj a : GL m 𝕜 →* GL m 𝕜).comp f) =
      (ContinuousAut.conj a).toHomeomorph ∘ f := by
    ext1
    simp
  refine isRealReductive_of_isClosedEmbedding (f := (MulAut.conj a : GL m 𝕜 →* GL m 𝕜).comp f) ?_ ?_
  · rw [hconj]
    exact (Homeomorph.isClosedEmbedding _).comp hf
  · rwa [MonoidHom.range_comp, map_conj_eq_conj_smul]

/-- **A star-stable matrix Lie group with finitely many components is real reductive**: for `𝕜 = ℝ`
or `ℂ`, let `H ≤ GL(m, 𝕜)` be a subgroup which is a real Lie group for its subspace topology, or
equivalently is closed. If `H` is stable under the conjugate transpose and has finitely many
components, it is real reductive. -/
theorem isRealReductive_of_star_mem [FiniteDimensional ℝ E] {𝕜 : Type*} [RCLike 𝕜] {m : Type*}
    [Fintype m] [DecidableEq m] {H : Subgroup (GL m 𝕜)} [ChartedSpace HE H] [LieGroup I ∞ H]
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    IsRealReductive I H := by
  -- a Lie group is locally compact, so `H` is closed
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace HE H
  refine isRealReductive_of_isClosedEmbedding (f := H.subtype) ?_ (by simpa using hstar)
  rw [Subgroup.coe_subtype]
  exact H.isClosed_of_weaklyLocallyCompactSpace.isClosedEmbedding_subtypeVal

namespace CartanInvolution

section GeneralLinear

variable (n : ℕ)

/-- The Cartan involution datum of `GL(n, ℝ)`, with `θ g = (gᵀ)⁻¹`. -/
def generalLinear : CartanInvolution 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) :=
  ofModel _ (FiniteCartanMatrixModel.generalLinear n)

/-- The Cartan involution of `GL(n, ℝ)` is the transpose-inverse. -/
@[simp]
theorem generalLinear_θ_apply (g : GL (Fin n) ℝ) : (generalLinear n).θ g = (star g)⁻¹ :=
  (ofModel_θ_apply _ g).trans <|
    FiniteCartanMatrixModel.generalLinear_cartanInvolution_apply n g

/-- The fixed subgroup of the Cartan involution of `GL(n, ℝ)` is the orthogonal group `O(n)`. -/
@[simp]
theorem fixedSubgroup_generalLinear :
    (generalLinear n).fixedSubgroup = unitarySubgroup (GL (Fin n) ℝ) := by
  rw [fixedSubgroup_eq_compactSubgroup, generalLinear, ofModel_model,
    FiniteCartanMatrixModel.generalLinear_compactSubgroup]

/-- For `GL(n, ℝ)`, `𝔭 = ker (dθ + 1)` consists of the symmetric matrices. -/
theorem mem_cartanP_differential_generalLinear_iff
    {X : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)} :
    X ∈ (generalLinear n).differential.cartanP ↔ (unitsLieAlgebraEquiv X).IsSymm := by
  have h : (FiniteCartanMatrixModel.generalLinear n).lieHom 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) X =
      unitsLieAlgebraEquiv X := by
    refine eq_of_forall_exp_smul_eq fun t ↦ ?_
    rw [FiniteCartanMatrixModel.exp_smul_lieHom, FiniteCartanMatrixModel.val_generalLinear_π,
      lieExp_eq_expUnit, expUnit_coe, map_smul]
  rw [mem_cartanP_differential_iff_isSelfAdjoint, generalLinear, ofModel_model,
    ← Matrix.isHermitian_iff_isSymm, ← Matrix.isHermitian_iff_isSelfAdjoint]
  exact iff_of_eq (congrArg Matrix.IsHermitian h)

end GeneralLinear

section Symplectic

variable (I) (n : ℕ) [ChartedSpace HE (GLSymplecticFin n ℝ)] [LieGroup I ∞ (GLSymplecticFin n ℝ)]

/-- The Cartan involution datum of the real symplectic group `Sp(2n, ℝ)`, with `θ g = (gᵀ)⁻¹`, for
any Lie group structure on it. -/
def symplectic : CartanInvolution I (GLSymplecticFin n ℝ) :=
  ofModel I (FiniteCartanMatrixModel.symplectic n)

/-- The Cartan involution of `Sp(2n, ℝ)` is the transpose-inverse. -/
@[simp]
theorem coe_symplectic_θ_apply (g : GLSymplecticFin n ℝ) :
    ((symplectic I n).θ g : GL (Fin (n + n)) ℝ) = (star (g : GL (Fin (n + n)) ℝ))⁻¹ := by
  rw [symplectic, ofModel_θ_apply, FiniteCartanMatrixModel.symplectic_def,
    FiniteCartanMatrixModel.ofSubgroup_cartanInvolution, Subgroup.coe_restrictStarInv_apply]

/-- **The fixed subgroup of the Cartan involution of `Sp(2n, ℝ)` is `U(n)`**: as a subgroup of
`GL(2n, ℝ)`, it is the reindexed realification of `U(n)`. -/
@[simp]
theorem map_subtype_fixedSubgroup_symplectic :
    (symplectic I n).fixedSubgroup.map (GLSymplecticFin n ℝ).subtype =
      ((unitarySubgroup (GL (Fin n) ℂ)).map (Matrix.GeneralLinearGroup.realify (Fin n) ℂ)).map
        ((finSumFinEquiv (m := n) (n := n)).reindexGL ℝ :
          GL (Fin n ⊕ Fin n) ℝ →* GL (Fin (n + n)) ℝ) := by
  rw [fixedSubgroup_eq_compactSubgroup, symplectic, ofModel_model,
    FiniteCartanMatrixModel.map_subtype_compactSubgroup_symplectic]

end Symplectic

section SymplecticAdjoint

variable (I) (l : Type*) [Fintype l] [DecidableEq l] [ChartedSpace HE (GLSymplectic l ℝ)]
  [LieGroup I ∞ (GLSymplectic l ℝ)]

/-- The Cartan involution datum of the real symplectic group given by its adjoint model
`Ad : Sp(2n, ℝ) → Ad(Sp(2n, ℝ))`, whose kernel is `{±1}`. -/
def symplecticAdjoint : CartanInvolution I (GLSymplectic l ℝ) :=
  ofModel I (FiniteCartanMatrixModel.symplecticAdjoint l)

/-- The Cartan involution given by the adjoint model of `Sp(2n, ℝ)` is the symplectic
transpose-inverse. -/
@[simp]
theorem coe_symplecticAdjoint_θ :
    ⇑(symplecticAdjoint I l).θ = GLSymplectic.cartanInvolution := by
  ext1 g
  rw [symplecticAdjoint, ofModel_θ_apply,
    FiniteCartanMatrixModel.symplecticAdjoint_cartanInvolution]

/-- The fixed subgroup given by the adjoint model of `Sp(2n, ℝ)` is `Sp(2n, ℝ) ∩ O(2n)`. -/
@[simp]
theorem fixedSubgroup_symplecticAdjoint :
    (symplecticAdjoint I l).fixedSubgroup =
      (GLOrthogonal (l ⊕ l) ℝ).subgroupOf (GLSymplectic l ℝ) := by
  rw [fixedSubgroup_eq_compactSubgroup, symplecticAdjoint, ofModel_model,
    FiniteCartanMatrixModel.compactSubgroup_symplecticAdjoint]

end SymplecticAdjoint

end CartanInvolution

/-- **`GL(n, ℝ)` and `GL(n, ℂ)` are real reductive**, for any real Lie group structure on them. -/
theorem isRealReductive_generalLinearGroup (𝕜 : Type*) [RCLike 𝕜] (n : Type*) [Fintype n]
    [DecidableEq n] [ChartedSpace HE (GL n 𝕜)] [LieGroup I ∞ (GL n 𝕜)] :
    IsRealReductive I (GL n 𝕜) :=
  isRealReductive_iff_nonempty_finiteCartanMatrixModel.2
    ⟨FiniteCartanMatrixModel.generalLinearRealify n 𝕜⟩

end TauCeti.Lie
