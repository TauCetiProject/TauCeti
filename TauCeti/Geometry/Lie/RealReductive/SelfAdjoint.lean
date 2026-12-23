/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.Geometry.Lie.RealReductive.Polar
public import TauCeti.Geometry.Lie.Subgroup.Inclusion
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Positive
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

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
(`Subgroup.IsSelfAdjointLinearGroup.reductiveCartanDatum`).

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

/-- A self-adjoint linear group has a global matrix-cover model: it is isomorphic to its
conjugate in `GL (Fin N) ℝ` by an enumeration of the coordinates. The body is exposed so that the
dependent field `N` reduces to `Fintype.card m`, which lets
`Subgroup.IsSelfAdjointLinearGroup.coe_finiteCartanMatrixModel_π_apply` be stated. -/
@[expose]
def finiteCartanMatrixModel : FiniteCartanMatrixModel G :=
  have hG' := hG.map_reindexGL (Fintype.equivFin m)
  .ofContinuousMulEquiv
    ((reindexContinuousMulEquiv ℝ (Fintype.equivFin m)).ofSubgroups G
      (G.map ((Fintype.equivFin m).reindexGL ℝ : GL m ℝ →* GL (Fin (Fintype.card m)) ℝ))
      (congrArg G.map (MonoidHom.ext fun g ↦ congrFun (coe_reindexContinuousMulEquiv _) g)))
    hG'.isClosed hG'.star_mem hG'.finite_connectedComponents

/-- The covering homomorphism of the model of `G` renumbers the coordinates by
`Fintype.equivFin m`. -/
theorem coe_finiteCartanMatrixModel_π_apply (g : G) :
    (hG.finiteCartanMatrixModel.π g).val =
      (Fintype.equivFin m).reindexGL ℝ g :=
  (ContinuousMulEquiv.coe_ofSubgroups_apply _ _ _).trans
    (congrFun (coe_reindexContinuousMulEquiv _) _)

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

variable [FiniteDimensional ℝ E]

/-- The differential of the Cartan involution is `X ↦ -Xᵀ` in matrices. -/
@[simp]
theorem lieInclusion_differential_cartanInvolution (X : LeftInvariantDerivation I G) :
    G.lieInclusion I ((hG.cartanInvolution I).differential X) = -(G.lieInclusion I X)ᵀ := by
  refine eq_of_forall_exp_smul_eq fun t ↦ ?_
  rw [exp_smul_lieInclusion, ← map_smul, ← CartanInvolution.θ_lieExp,
    coe_cartanInvolution_θ_apply, Matrix.coe_units_inv, Units.coe_star, ← exp_smul_lieInclusion,
    smul_neg, Matrix.exp_neg, ← transpose_smul, Matrix.exp_transpose, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- `X` is in `𝔭 = ker (dθ + 1)` exactly when its matrix is symmetric. -/
theorem mem_cartanP_differential_cartanInvolution_iff {X : LeftInvariantDerivation I G} :
    X ∈ (hG.cartanInvolution I).differential.cartanP ↔ (G.lieInclusion I X).IsSymm := by
  rw [LieEquiv.mem_cartanP, ← lieInclusion_injective.eq_iff,
    lieInclusion_differential_cartanInvolution, map_neg, neg_inj, IsSymm]

/-- `X` is in `𝔨 = ker (dθ - 1)` exactly when its matrix is skew-symmetric. -/
theorem mem_fixedSubalgebra_differential_cartanInvolution_iff {X : LeftInvariantDerivation I G} :
    X ∈ (hG.cartanInvolution I).differential.toLieHom.fixedSubalgebra ↔
      (G.lieInclusion I X)ᵀ = -G.lieInclusion I X := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, ← lieInclusion_injective.eq_iff,
    lieInclusion_differential_cartanInvolution, neg_eq_iff_eq_neg]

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

variable (G) in
/-- The trace form `(X, Y) ↦ tr (dι X * dι Y)` on the Lie algebra of `G`. -/
private def traceFormLieInclusion : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G) :=
  (traceBilinForm ℝ m).compl₁₂ (G.lieInclusion I).toLinearMap (G.lieInclusion I).toLinearMap

private theorem traceFormLieInclusion_apply (X Y : LeftInvariantDerivation I G) :
    traceFormLieInclusion G I X Y = (G.lieInclusion I X * G.lieInclusion I Y).trace :=
  traceBilinForm_apply _ _

/-- **The reductive Cartan datum of a self-adjoint linear group**: its Cartan involution datum with
the trace form `B (X, Y) = tr (X Y)`. -/
def reductiveCartanDatum : ReductiveCartanDatum I G where
  toCartanInvolution := hG.cartanInvolution I
  form := traceFormLieInclusion G I
  isSymm_form := (traceBilinForm_isSymm ℝ m).compl₁₂ _
  form_Ad g X Y := by
    rw [traceFormLieInclusion_apply, traceFormLieInclusion_apply, lieInclusion_Ad, lieInclusion_Ad,
      ← trace_units_conj (g : GL m ℝ) (G.lieInclusion I X * G.lieInclusion I Y)]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  form_differential X Y := by
    rw [traceFormLieInclusion_apply, traceFormLieInclusion_apply,
      lieInclusion_differential_cartanInvolution, lieInclusion_differential_cartanInvolution,
      neg_mul_neg, ← transpose_mul, trace_transpose, trace_mul_comm]
  form_apply_self_neg_of_mem_fixedSubalgebra hX h0 := by
    rw [traceFormLieInclusion_apply]
    exact trace_mul_self_neg_of_transpose_eq_neg
      ((hG.mem_fixedSubalgebra_differential_cartanInvolution_iff I).1 hX)
      ((map_ne_zero_iff _ lieInclusion_injective).2 h0)
  form_apply_self_pos_of_mem_cartanP hX h0 := by
    rw [traceFormLieInclusion_apply]
    exact IsSymm.trace_mul_self_pos
      ((hG.mem_cartanP_differential_cartanInvolution_iff I).1 hX)
      ((map_ne_zero_iff _ lieInclusion_injective).2 h0)

/-- Forgetting the form of the reductive Cartan datum gives the Cartan involution datum. -/
@[simp]
theorem toCartanInvolution_reductiveCartanDatum :
    (hG.reductiveCartanDatum I).toCartanInvolution = hG.cartanInvolution I :=
  (rfl)

/-- The form of the reductive Cartan datum is the trace form of matrices. -/
@[simp]
theorem form_reductiveCartanDatum_apply (X Y : LeftInvariantDerivation I G) :
    (hG.reductiveCartanDatum I).form X Y =
      (G.lieInclusion I X * G.lieInclusion I Y).trace :=
  traceFormLieInclusion_apply I X Y

/-- The inner product of the reductive Cartan datum is `⟪X, Y⟫ = tr (X Yᵀ)`. -/
theorem innerForm_reductiveCartanDatum_apply (X Y : LeftInvariantDerivation I G) :
    (hG.reductiveCartanDatum I).innerForm X Y =
      (G.lieInclusion I X * (G.lieInclusion I Y)ᵀ).trace := by
  rw [ReductiveCartanDatum.innerForm_apply, form_reductiveCartanDatum_apply]
  simp

end Subgroup.IsSelfAdjointLinearGroup
