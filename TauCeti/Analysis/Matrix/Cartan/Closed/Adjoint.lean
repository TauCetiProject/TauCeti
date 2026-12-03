/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.Polar.GLSymplectic
public import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Adjoint.Matrix
public import TauCeti.Topology.Algebra.SymplecticGroup
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# The adjoint model of the real symplectic group

The real symplectic group `G = Sp(2n, ℝ)` (`TauCeti.GLSymplectic l ℝ`, with `n = card l`) acts on
its Lie algebra `sp l ℝ` by `Ad(A) X = A X A⁻¹` (`TauCeti.GLSymplectic.adjointAction`). This file
makes the image `Ad(G)` a global matrix-cover model of `G`
(`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`), with covering homomorphism
`Ad : G → Ad(G)` and finite central kernel `{±1}`. It is the adjoint model of a connected
semisimple group with finite centre, written out for `Sp(2n, ℝ)`.

The matrices are taken in a basis of `sp l ℝ` that is orthonormal for the Cartan metric
`⟪X, Y⟫ = -κ(X, θ Y) = (2 n + 2) trace (X Yᵀ)` (`LieAlgebra.Symplectic.cartanBasis`), where `κ` is
the Killing form and `θ X = -Xᵀ` the Cartan involution. The resulting homomorphism
`TauCeti.GLSymplectic.adjointMatrix : G →* GL(N, ℝ)`, `N = dim sp l ℝ`, defined with its algebraic
properties in `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Adjoint.Matrix`,
satisfies:

* **transpose stability**: the Cartan-adjoint of `Ad(A)` is `Ad(Aᵀ)`, so the transpose of the
  matrix of `Ad(A)` is the matrix of `Ad(Aᵀ)`
  (`TauCeti.GLSymplectic.transpose_coe_adjointMatrix`), and `Ad(G)` is stable under the transpose;
* **properness**: `A Aᵀ = Ad(A)(J) Jᵀ` for the standard alternating matrix `J ∈ sp l ℝ`, so the
  entries of `A` are bounded by a continuous function of `Ad(A)`, and `adjointMatrix` is a proper
  map (`TauCeti.GLSymplectic.isProperMap_adjointMatrix`). Hence `Ad(G)` is closed in `GL(N, ℝ)`
  and `Ad : G → Ad(G)` is a quotient map;
* **the kernel**: `Ad(A) = 1` exactly when `A = ±1`
  (`TauCeti.GLSymplectic.ker_adjointMatrix`,
  `TauCeti.GLSymplectic.mem_ker_adjointAction_iff_eq_one_or_eq_neg_one`), a finite central
  subgroup, so `Ad : G → Ad(G)` is a covering map
  (`TauCeti.GLSymplectic.isCoveringMap_rangeRestrict_adjointMatrix`);
* **connectedness**: `Ad(G)` is path connected, as the image of the path-connected `G`.

The maximal compact subgroup of the model is `K = Ad⁻¹(Ad(G) ∩ O(N))`. Since `Ad(A)` is orthogonal
for the Cartan metric exactly when `A` is an orthogonal matrix
(`TauCeti.GLSymplectic.forall_killingForm_adjointAction_cartanInvolution_adjointAction_eq_iff`),
`K` is `Sp(2n, ℝ) ∩ O(2n)`, the realified unitary group `U(n)`
(`TauCeti.FiniteCartanMatrixModel.compactSubgroup_symplecticAdjoint`). Through the model, the
global Cartan decomposition of `FiniteCartanMatrixModel` applies to `Sp(2n, ℝ)` with its
adjoint image as matrix group, a finite central cover that is not the identity.

In the matrix group itself, the orthogonal elements of `Ad(G)` are the adjoint matrices of
`Sp(2n, ℝ) ∩ O(2n)` (`TauCeti.GLSymplectic.range_adjointMatrix_inf_unitarySubgroup`).

The generic constructions of the model agree with the direct ones on `Sp(2n, ℝ)`:

* **the Cartan automorphism** of the model, the lift of `h ↦ (hᵀ)⁻¹` along `Ad` fixing `K`
  pointwise, is the symplectic inverse transpose `A ↦ (Aᵀ)⁻¹ = J A J⁻¹`
  (`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint_cartanInvolution`), by the uniqueness of
  such lifts, since `Ad(Aᵀ)` is the transpose of `Ad(A)`;
* **the Cartan coordinates** of the model are the polar factors of `A`. Write
  `A = k * exp~ Y` with `k ∈ K` and `Y ∈ 𝔭_H`. The Cartan automorphism inverts
  `F = exp~ (Y / 2)`, so the matrix `F` is symmetric and `exp~ Y = F F = Fᵀ F` is positive
  semidefinite (`TauCeti.FiniteCartanMatrixModel.nonneg_coe_coverExp_symplecticAdjoint`). As `k`
  is orthogonal, `A = k * exp~ Y` is the right polar decomposition of the matrix `A`: `k` is the
  orthogonal polar factor `TauCeti.GLSymplectic.polarUnitary A`, the unitary coordinate of the
  direct Cartan decomposition `TauCeti.GLSymplectic.cartanHomeomorph`
  (`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint_cartanHomeomorph_symm_apply_fst`), and
  `exp~ Y` is the positive polar factor `√(Aᵀ A)`, whose logarithm is the symmetric coordinate of
  the direct decomposition (`coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`, in
  the namespace `TauCeti.FiniteCartanMatrixModel`).

So the adjoint model, whose covering homomorphism has the nontrivial kernel `{±1}`, recovers the
direct polar decomposition and Cartan involution of `Sp(2n, ℝ)`, and its maximal compact subgroup
is the realified unitary group of the direct trace-growth proof
(`TauCeti.GLSymplectic.maximal_isCompact_unitarySubgroup`).

## Main definitions

* `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint l`: the adjoint model of `Sp(2n, ℝ)`.

## Main results

* `TauCeti.GLSymplectic.isProperMap_adjointMatrix`: `Ad` is a proper map into `GL(N, ℝ)`.
* `TauCeti.GLSymplectic.isCoveringMap_rangeRestrict_adjointMatrix`: `Ad` is a covering map onto
  its image.
* `TauCeti.FiniteCartanMatrixModel.compactSubgroup_symplecticAdjoint`: the compact subgroup of the
  adjoint model is `Sp(2n, ℝ) ∩ O(2n)`.
* `TauCeti.GLSymplectic.range_adjointMatrix_inf_unitarySubgroup`: the orthogonal elements of
  `Ad(Sp(2n, ℝ))` are the adjoint matrices of `Sp(2n, ℝ) ∩ O(2n)`.
* `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint_cartanInvolution`: the Cartan automorphism of
  the adjoint model is the symplectic inverse transpose.
* `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint_cartanHomeomorph_symm_apply_fst`,
  `TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`:
  the Cartan coordinates of `A` in the adjoint model are its orthogonal polar factor and the
  element of `𝔭_H` whose lifted exponential is its positive polar factor `√(Aᵀ A)`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Sections 1–2 (Cartan involutions and the Cartan decomposition
  through the adjoint representation, Proposition 6.28 and Theorem 6.31).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : Type*} [Fintype l] [DecidableEq l]

namespace TauCeti.GLSymplectic

open LieAlgebra.Symplectic (sp cartanBasis J_mem_sp twistedKillingForm_cartanInvolution_apply)

/-! ### Topology -/

/-- The matrix entries of `Ad(A)` depend continuously on `A`. -/
private theorem continuous_coe_adjointMatrix :
    Continuous fun A : GLSymplectic l ℝ ↦
      (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) := by
  have hA : Continuous fun A : GLSymplectic l ℝ ↦ ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) :=
    Units.continuous_val.comp continuous_subtypeVal
  have hAinv : Continuous fun A : GLSymplectic l ℝ ↦
      (((A : GL (l ⊕ l) ℝ)⁻¹ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) :=
    Units.continuous_coe_inv.comp continuous_subtypeVal
  refine continuous_matrix fun i j ↦ ?_
  simp only [coe_adjointMatrix_apply, twistedKillingForm_cartanInvolution_apply,
    coe_adjointAction_apply]
  exact continuous_const.mul
    (((hA.matrix_mul continuous_const).matrix_mul hAinv).matrix_mul continuous_const).matrix_trace

/-- **`Ad : Sp(2n, ℝ) → GL(N, ℝ)` is continuous.** -/
theorem continuous_adjointMatrix : Continuous (adjointMatrix l) :=
  Units.continuous_iff.2 ⟨continuous_coe_adjointMatrix,
    (continuous_coe_adjointMatrix.comp continuous_inv).congr fun A ↦ by
      rw [Function.comp_apply, map_inv]⟩

/-- **`Ad : Sp(2n, ℝ) → GL(N, ℝ)` is a proper map.** The identity `A Aᵀ = Ad(A)(J) Jᵀ` bounds the
entries of `A` by a continuous function of `Ad(A)`, so the preimage of a compact set is a closed
subset of a compact box of symplectic matrices. -/
theorem isProperMap_adjointMatrix : IsProperMap (adjointMatrix l) := by
  -- `GL(N, ℝ)` is locally compact, so properness is compactness of preimages of compact sets.
  have : LocallyCompactSpace (Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin _ → Fin _ → ℝ))
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_adjointMatrix, fun C hC ↦ ?_⟩
  -- The matrix `Ad(A)(J)`, read off from the matrix of `Ad(A)`.
  set Φ : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ →
      Matrix (l ⊕ l) (l ⊕ l) ℝ := fun M ↦
    ∑ i, (M *ᵥ (cartanBasis l).repr ⟨J l ℝ, J_mem_sp⟩) i • (cartanBasis l i : Matrix _ _ ℝ)
  have hΦ (A : GLSymplectic l ℝ) :
      Φ (adjointMatrix l A) =
        (adjointAction l ℝ A ⟨J l ℝ, J_mem_sp⟩ : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    simp only [Φ]
    rw [coe_adjointMatrix, LinearMap.toMatrix_mulVec_repr, LinearEquiv.coe_toLinearMap]
    conv_rhs => rw [← (cartanBasis l).sum_repr (adjointAction l ℝ A ⟨J l ℝ, J_mem_sp⟩)]
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul]
  have hcont : Continuous fun M : GL (Fin (finrank ℝ (sp l ℝ))) ℝ ↦
      (Φ (M : Matrix _ _ ℝ) * (J l ℝ)ᵀ).trace :=
    ((continuous_finsetSum _ fun i _ ↦
      ((_root_.continuous_apply i).comp (Units.continuous_val.matrix_mulVec continuous_const)).smul
        continuous_const).matrix_mul continuous_const).matrix_trace
  obtain ⟨r, hr⟩ := hC.bddAbove_image hcont.continuousOn
  -- The preimage of `C` lies in the box of matrices with entries in `[-√r, √r]`.
  have hbox : IsCompact (Set.univ.pi fun _ : l ⊕ l ↦ Set.univ.pi fun _ : l ⊕ l ↦
      Set.Icc (-√r) √r : Set (Matrix (l ⊕ l) (l ⊕ l) ℝ)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine ((isClosedEmbedding_coe l ℝ).isCompact_preimage hbox).of_isClosed_subset
    (hC.isClosed.preimage continuous_adjointMatrix) fun A hA ↦ ?_
  refine Set.mem_univ_pi.2 fun k ↦ Set.mem_univ_pi.2 fun m ↦ ?_
  rw [Set.mem_Icc, ← abs_le]
  -- `A k m ^ 2 ≤ trace (A Aᵀ) = trace (Ad(A)(J) Jᵀ) ≤ r`.
  have hentry := mul_self_le_trace_transpose_mul_self
    ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ m k
  rw [transpose_transpose, transpose_apply, mul_transpose_eq_adjointAction_J_mul, ← hΦ] at hentry
  exact Real.abs_le_sqrt ((sq _).trans_le (hentry.trans (hr (Set.mem_image_of_mem _ hA))))

/-- **`Ad(Sp(2n, ℝ))` is a closed subgroup of `GL(N, ℝ)`.** -/
theorem isClosed_range_adjointMatrix :
    IsClosed ((adjointMatrix l).range : Set (GL (Fin (finrank ℝ (sp l ℝ))) ℝ)) := by
  rw [MonoidHom.coe_range]
  exact isProperMap_adjointMatrix.isClosed_range

/-- The kernel of `Ad`, the subgroup `{±1}`, is finite. -/
theorem finite_ker_adjointMatrix : ((adjointMatrix l).ker : Set (GLSymplectic l ℝ)).Finite := by
  have hinj : Function.Injective fun A : GLSymplectic l ℝ ↦
      ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) :=
    Units.val_injective.comp Subtype.val_injective
  refine ((Set.toFinite ({1, -1} : Set (Matrix (l ⊕ l) (l ⊕ l) ℝ))).preimage
    hinj.injOn).subset fun A hA ↦ ?_
  rw [SetLike.mem_coe, ker_adjointMatrix, mem_ker_adjointAction_iff_eq_one_or_eq_neg_one] at hA
  simpa using hA

/-- The kernel of `Ad` is central: it consists of scalar matrices. -/
theorem ker_adjointMatrix_le_center :
    (adjointMatrix l).ker ≤ Subgroup.center (GLSymplectic l ℝ) := by
  intro A hA
  rw [ker_adjointMatrix] at hA
  obtain ⟨c, hc, -⟩ := (mem_ker_adjointAction_iff A).1 hA
  rw [Subgroup.mem_center_iff]
  intro B
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, hc]
  exact (scalar_commute c (fun r ↦ Commute.all c r) _).eq.symm

/-- **`Ad : Sp(2n, ℝ) → Ad(Sp(2n, ℝ))` is a covering map.** It is proper and surjective, hence a
quotient map, and its kernel `{±1}` is finite, hence discrete. -/
theorem isCoveringMap_rangeRestrict_adjointMatrix :
    IsCoveringMap (adjointMatrix l).rangeRestrict := by
  have hcont : Continuous (adjointMatrix l).rangeRestrict :=
    continuous_adjointMatrix.subtype_mk _
  have hproper : IsProperMap (adjointMatrix l).rangeRestrict :=
    isProperMap_of_comp_of_inj hcont continuous_subtypeVal isProperMap_adjointMatrix
      Subtype.val_injective
  have hq := hproper.isClosedMap.isQuotientMap hcont (adjointMatrix l).rangeRestrict_surjective
  refine (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom ?_).isCoveringMap
  rw [MonoidHom.ker_rangeRestrict]
  exact finite_ker_adjointMatrix.isDiscrete

/-- `Ad(Sp(2n, ℝ))` is path connected, as the continuous image of `Sp(2n, ℝ)`. -/
instance instPathConnectedSpaceRangeAdjointMatrix :
    PathConnectedSpace (adjointMatrix l).range :=
  (adjointMatrix l).rangeRestrict_surjective.pathConnectedSpace
    (continuous_adjointMatrix.subtype_mk _)

/-! ### The compact part of the adjoint image -/

/-- **The compact part of the adjoint matrix group is `Ad(U(n))`**: the orthogonal matrices of
`Ad(Sp(2n, ℝ))` are the adjoint matrices of the orthogonal symplectic matrices, the realified
unitary group. -/
theorem range_adjointMatrix_inf_unitarySubgroup :
    (adjointMatrix l).range ⊓ unitarySubgroup (GL (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      ((GLOrthogonal (l ⊕ l) ℝ).subgroupOf (GLSymplectic l ℝ)).map (adjointMatrix l) := by
  ext g
  simp only [Subgroup.mem_inf, MonoidHom.mem_range, Subgroup.mem_map, Subgroup.mem_subgroupOf,
    ← GLOrthogonal.eq_unitarySubgroup]
  constructor
  · rintro ⟨⟨A, rfl⟩, hA⟩
    exact ⟨A, (adjointMatrix_mem_GLOrthogonal_iff A).1 hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨A, rfl⟩, (adjointMatrix_mem_GLOrthogonal_iff A).2 hA⟩

end TauCeti.GLSymplectic

namespace TauCeti.FiniteCartanMatrixModel

open GLSymplectic
open LieAlgebra.Symplectic (sp)

variable (l) in
/-- **The adjoint model of `Sp(2n, ℝ)`**: the symplectic group is a finite central cover of its
adjoint image `Ad(Sp(2n, ℝ))`, a closed, transpose-stable, connected subgroup of `GL(N, ℝ)` for
the Cartan-orthonormal basis of `sp l ℝ`, with covering homomorphism `Ad` and kernel `{±1}`. The
body is exposed so that the size `(symplecticAdjoint l).N` reduces to `finrank ℝ (sp l ℝ)` and the
covering homomorphism to `Ad`, as for `TauCeti.FiniteCartanMatrixModel.symplectic`. -/
@[expose] def symplecticAdjoint : FiniteCartanMatrixModel (GLSymplectic l ℝ) where
  N := finrank ℝ (sp l ℝ)
  H := (adjointMatrix l).range
  isClosed := isClosed_range_adjointMatrix
  star_mem _ := star_mem_range_adjointMatrix
  finite_connectedComponents := inferInstance
  π := (adjointMatrix l).rangeRestrict
  isCoveringMap := isCoveringMap_rangeRestrict_adjointMatrix
  surjective := (adjointMatrix l).rangeRestrict_surjective
  finite_ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact finite_ker_adjointMatrix.to_subtype
  ker_le_center := by
    rw [MonoidHom.ker_rangeRestrict]
    exact ker_adjointMatrix_le_center

/-- The matrix group of the adjoint model is `Ad(Sp(2n, ℝ))`. -/
@[simp]
theorem symplecticAdjoint_H : (symplecticAdjoint l).H = (adjointMatrix l).range :=
  (rfl)

/-- The covering homomorphism of the adjoint model is `Ad`. -/
@[simp]
theorem coe_π_symplecticAdjoint_apply (A : GLSymplectic l ℝ) :
    ((symplecticAdjoint l).π A : GL (Fin (symplecticAdjoint l).N) ℝ) = adjointMatrix l A :=
  (rfl)

/-- **The maximal compact subgroup of the adjoint model is `U(n)`**: the compact subgroup
`K = Ad⁻¹(Ad(Sp(2n, ℝ)) ∩ O(N))` of `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint` is
`Sp(2n, ℝ) ∩ O(2n)`, the realified unitary group (`TauCeti.GLSymplectic.inf_unitarySubgroup`). -/
@[simp]
theorem compactSubgroup_symplecticAdjoint :
    (symplecticAdjoint l).compactSubgroup =
      (GLOrthogonal (l ⊕ l) ℝ).subgroupOf (GLSymplectic l ℝ) := by
  ext A
  rw [Subgroup.mem_subgroupOf, ← adjointMatrix_mem_GLOrthogonal_iff,
    GLOrthogonal.eq_unitarySubgroup, mem_compactSubgroup_iff]
  -- The size of the model is `finrank ℝ (sp l ℝ)` and its covering homomorphism is `Ad`, by
  -- definition (`coe_π_symplecticAdjoint_apply`).
  exact Iff.rfl

/-! ### Comparison with the direct Cartan decomposition -/

/-- **The Cartan automorphism of the adjoint model is the symplectic inverse transpose**: the
generic Cartan automorphism of `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, the lift of
`h ↦ (hᵀ)⁻¹` along `Ad` fixing `K = Sp(2n, ℝ) ∩ O(2n)` pointwise, is
`TauCeti.GLSymplectic.cartanInvolution`, `A ↦ (Aᵀ)⁻¹ = J A J⁻¹`. -/
@[simp]
theorem symplecticAdjoint_cartanInvolution :
    (symplecticAdjoint l).cartanInvolution = GLSymplectic.cartanInvolution := by
  refine MulEquiv.ext fun A ↦ congrFun ((symplecticAdjoint l).eq_cartanInvolution
    (θ := GLSymplectic.cartanInvolution) ?_ (fun A ↦ ?_) (fun k hk ↦ ?_)).symm A
  · -- `θ` is conjugation by `J`
    have h : (GLSymplectic.cartanInvolution : GLSymplectic l ℝ → GLSymplectic l ℝ) =
        fun A ↦ symJ l ℝ * A * (symJ l ℝ)⁻¹ :=
      funext cartanInvolution_apply
    rw [h]
    fun_prop
  · -- `Ad(θ A) = (Ad(A)ᵀ)⁻¹`, since `Ad(A)ᵀ = Ad((θ A)⁻¹)`
    have hstar : star (adjointMatrix l A) = adjointMatrix l (GLSymplectic.cartanInvolution A)⁻¹ :=
      Units.ext (by rw [Units.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, transpose_coe_adjointMatrix])
    refine Subtype.ext ?_
    rw [Subgroup.coe_restrictStarInv_apply]
    change adjointMatrix l (GLSymplectic.cartanInvolution A) = (star (adjointMatrix l A))⁻¹
    rw [hstar, map_inv, inv_inv]
  · -- the elements of `K` are orthogonal, so fixed by the inverse transpose
    rw [compactSubgroup_symplecticAdjoint, Subgroup.mem_subgroupOf,
      GLOrthogonal.mem_iff_inverseTranspose_eq] at hk
    exact Subtype.ext ((coe_cartanInvolution k).trans hk)

open scoped MatrixOrder in
/-- In the adjoint model, the lifted exponential `exp~ Y` of every `Y ∈ 𝔭_H` is a positive
semidefinite symplectic matrix: it is the square `F F` of `F = exp~ (Y / 2)`, which is symmetric
because the Cartan automorphism `A ↦ (Aᵀ)⁻¹` inverts it. -/
theorem nonneg_coe_coverExp_symplecticAdjoint (Y : (symplecticAdjoint l).H.hermitianLieSubmodule) :
    0 ≤ ((((symplecticAdjoint l).coverExp Y : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) :
      Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
  set F := (symplecticAdjoint l).coverExp ((2 : ℝ)⁻¹ • Y) with hF
  have hY : (symplecticAdjoint l).coverExp Y = F * F := by
    rw [hF, ← coverExp_add_smul, ← two_mul, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_smul]
  -- `θ F = F⁻¹`, so `Fᵀ = ((θ F)⁻¹ : Matrix) = F`
  have hθ : GLSymplectic.cartanInvolution F = F⁻¹ := by
    rw [hF, ← symplecticAdjoint_cartanInvolution, cartanInvolution_coverExp]
  have hFt : ((F : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = (F : GL (l ⊕ l) ℝ) := by
    rw [← coe_cartanInvolution_inv, hθ, Subgroup.coe_inv, inv_inv]
  have hstar : star ((F : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) = (F : GL (l ⊕ l) ℝ) := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hFt]
  rw [hY, Subgroup.coe_mul, Units.val_mul]
  nth_rw 1 [← hstar]
  exact star_mul_self_nonneg _

open scoped MatrixOrder in
/-- The Cartan factorization `A = k * exp~ Y` of the adjoint model is the right polar decomposition
of the matrix `A`: `k` is the orthogonal polar factor and `exp~ Y = √(Aᵀ A)`. -/
private theorem symplecticAdjoint_cartanHomeomorph_symm_polar (A : GLSymplectic l ℝ) :
    Units.polarUnitary (A : GL (l ⊕ l) ℝ) =
        (((((symplecticAdjoint l).cartanHomeomorph.symm A).1 : GLSymplectic l ℝ) :
          GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∧
      CFC.sqrt (star ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
          ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)) =
        ((((symplecticAdjoint l).coverExp ((symplecticAdjoint l).cartanHomeomorph.symm A).2 :
          GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
  set p := (symplecticAdjoint l).cartanHomeomorph.symm A with hp
  -- the compact coordinate is an orthogonal matrix
  have hk : (((p.1 : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∈
      unitary (Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    have hK {k : GLSymplectic l ℝ} (h : k ∈ (symplecticAdjoint l).compactSubgroup) :
        ((k : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∈ unitary (Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
      rw [compactSubgroup_symplecticAdjoint, Subgroup.mem_subgroupOf,
        GLOrthogonal.eq_unitarySubgroup] at h
      simpa [mem_unitarySubgroup_iff, Units.unitary_eq] using h
    exact hK p.1.property
  have hA : (((p.1 : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
      ((((symplecticAdjoint l).coverExp p.2 : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) :
        Matrix (l ⊕ l) (l ⊕ l) ℝ) = ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, ← cartanHomeomorph_apply, hp,
      Homeomorph.apply_symm_apply]
  have h := (Units.mul_eq_iff_polarUnitary_eq_and_sqrt_star_mul_eq (A : GL (l ⊕ l) ℝ)
    (nonneg_coe_coverExp_symplecticAdjoint p.2) (v := ⟨_, hk⟩)).1 hA
  exact ⟨congrArg Subtype.val h.1, h.2⟩

/-- **The compact coordinate of the adjoint model is the orthogonal polar factor**: in the Cartan
decomposition `K × 𝔭_H ≃ₜ Sp(2n, ℝ)` of `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, the
`K`-coordinate of `A` is the orthogonal polar factor `TauCeti.GLSymplectic.polarUnitary A`, the
unitary coordinate of the direct Cartan decomposition
(`TauCeti.GLSymplectic.unitaryGroupEquivSymplecticInfOrthogonal_cartanHomeomorph_symm_apply_fst`).
-/
theorem symplecticAdjoint_cartanHomeomorph_symm_apply_fst (A : GLSymplectic l ℝ) :
    (((symplecticAdjoint l).cartanHomeomorph.symm A).1 : GLSymplectic l ℝ) =
      Subgroup.inclusion inf_le_left (polarUnitary A) :=
  Subtype.ext (Units.ext ((symplecticAdjoint_cartanHomeomorph_symm_polar A).1.symm.trans
    (coe_polarUnitary A).symm))

open scoped MatrixOrder in
/-- **The symmetric coordinate of the adjoint model exponentiates to the positive polar factor**:
for the `𝔭_H`-coordinate `Y` of `A` in the Cartan decomposition of
`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, the lifted exponential `exp~ Y` is the positive
polar factor `√(Aᵀ A)` of `A`, the exponential of the symmetric coordinate of the direct Cartan
decomposition (`TauCeti.GLSymplectic.coe_cartanHomeomorph_symm_apply_snd`). -/
theorem coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd (A : GLSymplectic l ℝ) :
    ((((symplecticAdjoint l).coverExp ((symplecticAdjoint l).cartanHomeomorph.symm A).2 :
      GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      CFC.sqrt (star ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
        ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)) :=
  (symplecticAdjoint_cartanHomeomorph_symm_polar A).2.symm


end TauCeti.FiniteCartanMatrixModel
