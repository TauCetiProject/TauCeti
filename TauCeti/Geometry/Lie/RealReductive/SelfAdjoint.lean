/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Polar
public import TauCeti.Geometry.Lie.RealReductive.TraceForm
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
public import TauCeti.Geometry.Lie.Subgroup.Units.Inclusion
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Geometry.Lie.Adjoint.Units.StarInverse
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Self-adjoint linear groups are real reductive

Let `G ≤ GL m ℝ` be a self-adjoint linear group (`Subgroup.IsSelfAdjointLinearGroup`): closed,
stable under transposition and with finitely many connected components. This file proves that `G`,
with any Lie group structure on the topological group `G`, is a real reductive Lie group
(`Subgroup.IsSelfAdjointLinearGroup.isRealReductive`), and that the structures of the two theories
agree. The Lie algebra `𝔤` of `G` is read in matrices through the differential of the inclusion
`G → GL m ℝ` (`Subgroup.lieInclusion`), written `dι` below. For the Cartan involution datum
`Subgroup.IsSelfAdjointLinearGroup.cartanInvolution`:

* the Cartan involution is `θ g = (gᵀ)⁻¹`, and `dι (dθ X) = -(dι X)ᵀ`;
* its fixed subgroup is `K = G ∩ O(m)`;
* `𝔨 = ker (dθ - 1)` consists of the `X` with `dι X` skew-symmetric, and `𝔭 = ker (dθ + 1)` of
  those with `dι X` symmetric;
* the Cartan decomposition `K × 𝔭 ≃ₜ G` of the real reductive group `G` is the polar decomposition
  of matrices in `G`, `Subgroup.cartanHomeomorphOfIsClosed`.

The trace form `(X, Y) ↦ tr (dι X * dι Y)` completes this to a reductive Cartan datum
(`Subgroup.IsSelfAdjointLinearGroup.reductiveCartanDatum`), a case of
`TauCeti.Lie.ReductiveCartanDatum.ofTraceForm`. It is also the datum which
`TauCeti.Lie.CartanInvolution.reductiveCartanDatum` constructs from the model of `G`
(`Subgroup.IsSelfAdjointLinearGroup.reductiveCartanDatum_cartanInvolution`), since the matrices of
the model are those of `G` with the coordinates renumbered.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §2.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Ch. 2 §2.1.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup TauCeti TauCeti.Lie

open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace Subgroup.IsSelfAdjointLinearGroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  (hG : G.IsSelfAdjointLinearGroup)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H G] [LieGroup I ∞ G]

/-- **The Cartan involution datum of a self-adjoint linear group**, for any Lie group structure on
it. Its involution is `θ g = (gᵀ)⁻¹`
(`Subgroup.IsSelfAdjointLinearGroup.coe_cartanInvolution_θ_apply`). -/
def cartanInvolution : CartanInvolution I G :=
  .ofModel I hG.finiteCartanMatrixModel

/-- The model of the Cartan involution datum of a self-adjoint linear group. -/
@[simp]
theorem cartanInvolution_model :
    (hG.cartanInvolution I).model = hG.finiteCartanMatrixModel :=
  CartanInvolution.ofModel_model _

/-- The Cartan involution of a self-adjoint linear group is the transpose-inverse. -/
@[simp]
theorem coe_cartanInvolution_θ_apply (g : G) :
    ((hG.cartanInvolution I).θ g : GL m ℝ) = (star (g : GL m ℝ))⁻¹ := by
  apply ((Fintype.equivFin m).reindexGL ℝ).injective
  rw [map_inv, ← Equiv.star_reindexGL, cartanInvolution, CartanInvolution.ofModel_θ_apply,
    ← coe_finiteCartanMatrixModel_π_apply hG, ← coe_finiteCartanMatrixModel_π_apply hG]
  exact (congrArg Subtype.val (hG.finiteCartanMatrixModel.map_cartanInvolution g)).trans
    (coe_restrictStarInv_apply _ _)

/-- The Cartan involution of a self-adjoint linear group is `Subgroup.restrictStarInv`. -/
theorem cartanInvolution_θ_apply (g : G) :
    (hG.cartanInvolution I).θ g = G.restrictStarInv hG.star_mem g :=
  Subtype.ext <| by rw [coe_cartanInvolution_θ_apply, coe_restrictStarInv_apply]

/-- **A self-adjoint linear group is real reductive**, for any Lie group structure on it. -/
theorem isRealReductive (hG : G.IsSelfAdjointLinearGroup) : IsRealReductive I G :=
  isRealReductive_iff_nonempty_cartanInvolution.2 ⟨hG.cartanInvolution I⟩

/-- **The two maximal compact subgroups agree**: the fixed subgroup of the Cartan involution is
`G ∩ O(m)`. -/
@[simp]
theorem fixedSubgroup_cartanInvolution :
    (hG.cartanInvolution I).fixedSubgroup = (unitarySubgroup (GL m ℝ)).subgroupOf G := by
  ext g
  rw [CartanInvolution.mem_fixedSubgroup, cartanInvolution_θ_apply, restrictStarInv_eq_self_iff]

/-! ### The Lie algebra -/

/-- The inclusion `G → GL m ℝ` carries the Cartan involution to the transpose-inverse. -/
private theorem subgroupSubtype_cartanInvolution_θ (g : G) :
    ContinuousMonoidHom.subgroupSubtype G ((hG.cartanInvolution I).θ g) =
      (star (ContinuousMonoidHom.subgroupSubtype G g))⁻¹ := by
  simp only [ContinuousMonoidHom.subgroupSubtype_apply, coe_cartanInvolution_θ_apply]

variable [FiniteDimensional ℝ E]

private theorem unitsLieMap_subgroupSubtype_injective :
    Function.Injective ((ContinuousMonoidHom.subgroupSubtype G).unitsLieMap I) := by
  rw [← lieInclusion_eq_unitsLieMap]
  exact lieInclusion_injective

/-- The matrix of `X` in the model of `G`, whose coordinates are numbered by `Fintype.equivFin m`,
is the matrix `dι X` with its coordinates renumbered. -/
theorem lieHom_finiteCartanMatrixModel_apply (X : LeftInvariantDerivation I G) :
    hG.finiteCartanMatrixModel.lieHom I X =
      reindexAlgEquiv ℝ ℝ (Fintype.equivFin m) (G.lieInclusion I X) := by
  have h (g : G) : (hG.finiteCartanMatrixModel.toGL g).val =
      reindexAlgEquiv ℝ ℝ (Fintype.equivFin m) (g : GL m ℝ).val := by
    rw [FiniteCartanMatrixModel.toGL_apply]
    refine (congrArg Units.val (hG.coe_finiteCartanMatrixModel_π_apply g)).trans ?_
    rw [Equiv.coe_reindexGL, coe_reindexAlgEquiv, reindex_apply]
  rw [FiniteCartanMatrixModel.lieHom_eq_unitsLieMap, lieInclusion_eq_unitsLieMap]
  exact ContinuousMonoidHom.unitsLieMap_eq_apply_of_forall_eq
    (f := ContinuousMonoidHom.subgroupSubtype G)
    (reindexAlgEquiv ℝ ℝ (Fintype.equivFin m)).toAlgHom h X

/-- The differential of the Cartan involution is `X ↦ -Xᵀ` in matrices. -/
@[simp]
theorem lieInclusion_differential_cartanInvolution (X : LeftInvariantDerivation I G) :
    G.lieInclusion I ((hG.cartanInvolution I).differential X) = -(G.lieInclusion I X)ᵀ := by
  rw [lieInclusion_eq_unitsLieMap, ← conjTranspose_eq_transpose_of_trivial]
  exact ContinuousMonoidHom.unitsLieMap_lieEquiv (hG.subgroupSubtype_cartanInvolution_θ I) X

/-- `X` is in `𝔭 = ker (dθ + 1)` exactly when its matrix is symmetric. -/
theorem mem_cartanP_differential_cartanInvolution_iff {X : LeftInvariantDerivation I G} :
    X ∈ (hG.cartanInvolution I).differential.cartanP ↔ (G.lieInclusion I X).IsSymm := by
  rw [lieInclusion_eq_unitsLieMap, ← isHermitian_iff_isSymm, isHermitian_iff_isSelfAdjoint]
  exact ContinuousMonoidHom.mem_cartanP_lieEquiv_iff (hG.subgroupSubtype_cartanInvolution_θ I)
    (unitsLieMap_subgroupSubtype_injective I)

/-- `X` is in `𝔨 = ker (dθ - 1)` exactly when its matrix is skew-symmetric. -/
theorem mem_fixedSubalgebra_differential_cartanInvolution_iff {X : LeftInvariantDerivation I G} :
    X ∈ (hG.cartanInvolution I).differential.toLieHom.fixedSubalgebra ↔
      (G.lieInclusion I X)ᵀ = -G.lieInclusion I X := by
  rw [lieInclusion_eq_unitsLieMap, ← conjTranspose_eq_transpose_of_trivial]
  exact ContinuousMonoidHom.mem_fixedSubalgebra_lieEquiv_iff
    (hG.subgroupSubtype_cartanInvolution_θ I) (unitsLieMap_subgroupSubtype_injective I)

/-! ### The polar decomposition -/

/-- The coordinates of `g` in the two decompositions, compared as a pair. -/
private theorem cartanHomeomorphOfIsClosed_symm_eq (g : G) :
    ∃ q : G.unitaryPart × G.hermitianLieSubmodule,
      (G.cartanHomeomorphOfIsClosed hG.isClosed hG.star_mem hG.finite_connectedComponents).symm g
        = q ∧
      ((q.1 : unitaryGroup m ℝ) : Matrix m m ℝ) =
        ((((hG.cartanInvolution I).cartanHomeomorph.symm g).1 : G) : GL m ℝ) ∧
      (q.2 : Matrix m m ℝ) =
        G.lieInclusion I ((hG.cartanInvolution I).cartanHomeomorph.symm g).2 := by
  set p := (hG.cartanInvolution I).cartanHomeomorph.symm g with hp
  have hk : ((p.1 : G) : GL m ℝ) ∈ unitarySubgroup (GL m ℝ) := by
    simpa only [fixedSubgroup_cartanInvolution, mem_subgroupOf] using p.1.property
  let u : unitary (Matrix m m ℝ) :=
    ⟨((p.1 : G) : GL m ℝ), mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hk⟩
  have hu : Unitary.toUnits u = ((p.1 : G) : GL m ℝ) := Units.ext (Unitary.val_toUnits_apply u)
  have hX : IsSelfAdjoint (G.lieInclusion I p.2) :=
    isHermitian_iff_isSelfAdjoint.1 <| isHermitian_iff_isSymm.2 <|
      (hG.mem_cartanP_differential_cartanInvolution_iff I).1 p.2.property
  refine ⟨(⟨u, mem_unitaryPart.2 (hu ▸ (p.1 : G).property)⟩, ⟨G.lieInclusion I p.2,
    mem_hermitianLieSubmodule.2 ⟨hX, lieInclusion_mem_linearLieSubalgebra _⟩⟩), ?_, rfl, rfl⟩
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext (Units.ext ?_)
  rw [val_cartanHomeomorphOfIsClosed_apply, exp_lieInclusion, ← Units.val_mul, ← coe_mul,
    ← CartanInvolution.cartanHomeomorph_apply, hp, Homeomorph.apply_symm_apply]

/-- **The two polar decompositions agree, compact factor**: the `K`-coordinate of `g` in the Cartan
decomposition of the real reductive group `G` is its orthogonal polar factor. -/
theorem coe_cartanHomeomorph_cartanInvolution_symm_apply_fst (g : G) :
    ((((hG.cartanInvolution I).cartanHomeomorph.symm g).1 : G) : GL m ℝ).val =
      ((G.cartanHomeomorphOfIsClosed hG.isClosed hG.star_mem
        hG.finite_connectedComponents).symm g).1.val := by
  obtain ⟨q, hq, h, -⟩ := hG.cartanHomeomorphOfIsClosed_symm_eq I g
  rw [hq, ← h]

/-- **The two polar decompositions agree, vector factor**: the matrix of the `𝔭`-coordinate of `g`
in the Cartan decomposition of the real reductive group `G` is the symmetric matrix `X` in its polar
decomposition `g = k * exp X`. -/
theorem lieInclusion_cartanHomeomorph_cartanInvolution_symm_apply_snd (g : G) :
    G.lieInclusion I ((hG.cartanInvolution I).cartanHomeomorph.symm g).2 =
      ((G.cartanHomeomorphOfIsClosed hG.isClosed hG.star_mem
        hG.finite_connectedComponents).symm g).2 := by
  obtain ⟨q, hq, -, h⟩ := hG.cartanHomeomorphOfIsClosed_symm_eq I g
  rw [hq, ← h]

/-! ### The trace form -/

/-- **The reductive Cartan datum of a self-adjoint linear group**: its Cartan involution datum with
the trace form `B (X, Y) = tr (X Y)`. -/
def reductiveCartanDatum : ReductiveCartanDatum I G :=
  .ofTraceForm (hG.cartanInvolution I) (ContinuousMonoidHom.subgroupSubtype G)
    (unitsLieMap_subgroupSubtype_injective I) (hG.subgroupSubtype_cartanInvolution_θ I)

/-- Forgetting the form of the reductive Cartan datum gives the Cartan involution datum. -/
@[simp]
theorem toCartanInvolution_reductiveCartanDatum :
    (hG.reductiveCartanDatum I).toCartanInvolution = hG.cartanInvolution I :=
  ReductiveCartanDatum.toCartanInvolution_ofTraceForm ..

/-- The form of the reductive Cartan datum is the trace form of matrices. -/
@[simp]
theorem form_reductiveCartanDatum_apply (X Y : LeftInvariantDerivation I G) :
    (hG.reductiveCartanDatum I).form X Y =
      (G.lieInclusion I X * G.lieInclusion I Y).trace := by
  rw [lieInclusion_eq_unitsLieMap]
  exact ReductiveCartanDatum.form_ofTraceForm_apply ..

/-- The inner product of the reductive Cartan datum is `⟪X, Y⟫ = tr (X Yᵀ)`. -/
theorem innerForm_reductiveCartanDatum_apply (X Y : LeftInvariantDerivation I G) :
    (hG.reductiveCartanDatum I).innerForm X Y =
      (G.lieInclusion I X * (G.lieInclusion I Y)ᵀ).trace := by
  rw [lieInclusion_eq_unitsLieMap]
  exact ReductiveCartanDatum.innerForm_ofTraceForm_apply ..

/-- **The two trace forms agree**: the reductive Cartan datum which the general theory constructs
from the model of `G` is the one given by the matrices of `G`. -/
@[simp]
theorem reductiveCartanDatum_cartanInvolution :
    (hG.cartanInvolution I).reductiveCartanDatum = hG.reductiveCartanDatum I := by
  refine ReductiveCartanDatum.ext (by simp) (LinearMap.ext₂ fun X Y ↦ ?_)
  rw [CartanInvolution.form_reductiveCartanDatum_apply, cartanInvolution_model,
    form_reductiveCartanDatum_apply]
  have htrace (A B : Matrix m m ℝ) :
      (reindexAlgEquiv ℝ ℝ (Fintype.equivFin m) A *
        reindexAlgEquiv ℝ ℝ (Fintype.equivFin m) B).trace = (A * B).trace := by
    rw [← map_mul, coe_reindexAlgEquiv, trace_reindex_self]
  exact (congrArg₂ (fun A B ↦ (A * B).trace) (hG.lieHom_finiteCartanMatrixModel_apply I X)
    (hG.lieHom_finiteCartanMatrixModel_apply I Y)).trans (htrace _ _)

end Subgroup.IsSelfAdjointLinearGroup
