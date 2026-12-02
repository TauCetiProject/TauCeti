/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
public import TauCeti.LinearAlgebra.BilinearForm.OrthonormalBasis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Adjoint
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
`TauCeti.GLSymplectic.adjointMatrix : G →* GL(N, ℝ)`, `N = dim sp l ℝ`, satisfies:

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

## Main definitions

* `LieAlgebra.Symplectic.cartanBasis l`: an orthonormal basis of `sp l ℝ` for the Cartan metric.
* `TauCeti.GLSymplectic.adjointMatrix l`: the adjoint action `Ad : Sp(2n, ℝ) →* GL(N, ℝ)` in that
  basis.
* `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint l`: the adjoint model of `Sp(2n, ℝ)`.

## Main results

* `TauCeti.GLSymplectic.transpose_coe_adjointMatrix`: `Ad(A)ᵀ = Ad(Aᵀ)`.
* `TauCeti.GLSymplectic.isProperMap_adjointMatrix`: `Ad` is a proper map into `GL(N, ℝ)`.
* `TauCeti.GLSymplectic.isCoveringMap_rangeRestrict_adjointMatrix`: `Ad` is a covering map onto
  its image.
* `TauCeti.FiniteCartanMatrixModel.compactSubgroup_symplecticAdjoint`: the compact subgroup of the
  adjoint model is `Sp(2n, ℝ) ∩ O(2n)`.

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

namespace LieAlgebra.Symplectic

variable (l) in
/-- **An orthonormal basis of `sp l ℝ` for its Cartan metric** `⟪X, Y⟫ = -κ(X, θ Y)`, which is
`(2 n + 2) trace (X Yᵀ)` (`LieAlgebra.Symplectic.twistedKillingForm_cartanInvolution_apply`). -/
def cartanBasis : Basis (Fin (finrank ℝ (sp l ℝ))) ℝ (sp l ℝ) :=
  (LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one
    (isCartanInvolution_cartanInvolution (l := l)).isSymm_twistedKillingForm
    isCartanInvolution_cartanInvolution.posDef_twistedKillingForm).choose

/-- The Cartan metric has the identity matrix in `cartanBasis`. -/
theorem toMatrix₂_cartanBasis :
    LinearMap.toMatrix₂ (cartanBasis l) (cartanBasis l)
      (cartanInvolution l ℝ).twistedKillingForm = 1 :=
  (LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one
    (isCartanInvolution_cartanInvolution (l := l)).isSymm_twistedKillingForm
    isCartanInvolution_cartanInvolution.posDef_twistedKillingForm).choose_spec

end LieAlgebra.Symplectic

namespace TauCeti.GLSymplectic

open LieAlgebra.Symplectic (sp cartanBasis toMatrix₂_cartanBasis
  twistedKillingForm_cartanInvolution_apply)

/-! ### The adjoint action as matrices -/

variable (l) in
/-- **The adjoint action of `Sp(2n, ℝ)` as matrices**: `A ↦ Ad(A)`, `Ad(A) X = A X A⁻¹`, written
in the Cartan-orthonormal basis `LieAlgebra.Symplectic.cartanBasis` of `sp l ℝ`. -/
def adjointMatrix : GLSymplectic l ℝ →* GL (Fin (finrank ℝ (sp l ℝ))) ℝ :=
  (Units.map (LinearMap.toMatrixAlgEquiv (cartanBasis l)).toRingEquiv.toMonoidHom).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (sp l ℝ)).symm.toMonoidHom.comp
      (adjointAction l ℝ))

/-- The matrix of `adjointMatrix l A` is the matrix of `Ad(A)` in `cartanBasis`. -/
theorem coe_adjointMatrix (A : GLSymplectic l ℝ) :
    (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      LinearMap.toMatrix (cartanBasis l) (cartanBasis l) (adjointAction l ℝ A) :=
  (rfl)

/-- The entries of `adjointMatrix l A` are the Cartan-metric pairings
`⟪Ad(A) (b j), b i⟫` with the basis vectors. -/
theorem coe_adjointMatrix_apply (A : GLSymplectic l ℝ) (i j : Fin (finrank ℝ (sp l ℝ))) :
    (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) i j =
      (LieAlgebra.Symplectic.cartanInvolution l ℝ).twistedKillingForm
        (adjointAction l ℝ A (cartanBasis l j)) (cartanBasis l i) := by
  rw [coe_adjointMatrix, LinearMap.toMatrix_apply,
    LinearMap.BilinForm.repr_apply_eq_apply_basis toMatrix₂_cartanBasis, LinearEquiv.coe_coe]

/-- The kernel of `adjointMatrix` is the kernel of the adjoint action, the matrices `c • 1` with
`c ^ 2 = 1` (`TauCeti.GLSymplectic.mem_ker_adjointAction_iff`). -/
theorem ker_adjointMatrix : (adjointMatrix l).ker = (adjointAction l ℝ).ker := by
  ext A
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff, coe_adjointMatrix, Units.val_one,
    ← LinearMap.toMatrix_one (cartanBasis l), (LinearMap.toMatrix _ _).injective.eq_iff,
    LinearMap.ext_iff, LinearEquiv.ext_iff]
  simp

/-- **The Cartan-adjoint of `Ad(A)` is `Ad(Aᵀ)`**, where `Aᵀ = (θ A)⁻¹`:
`⟪Ad(A) X, Y⟫ = ⟪X, Ad(Aᵀ) Y⟫` for the Cartan metric `⟪X, Y⟫ = (2 n + 2) trace (X Yᵀ)`. -/
theorem isAdjointPair_adjointAction (A : GLSymplectic l ℝ) :
    LinearMap.IsAdjointPair (LieAlgebra.Symplectic.cartanInvolution l ℝ).twistedKillingForm
      (LieAlgebra.Symplectic.cartanInvolution l ℝ).twistedKillingForm
      (adjointAction l ℝ A) (adjointAction l ℝ (GLSymplectic.cartanInvolution A)⁻¹) := by
  intro X Y
  rw [twistedKillingForm_cartanInvolution_apply, twistedKillingForm_cartanInvolution_apply,
    coe_adjointAction_apply, coe_adjointAction_apply, Subgroup.coe_inv, inv_inv,
    coe_cartanInvolution_inv, coe_cartanInvolution, coe_inverseTranspose]
  -- `trace (A X A⁻¹ Yᵀ) = trace (X (Aᵀ Y A⁻ᵀ)ᵀ)` by cyclicity of the trace.
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **The adjoint matrices are transpose stable**: the transpose of the matrix of `Ad(A)` in the
Cartan-orthonormal basis is the matrix of `Ad(Aᵀ)`, where `Aᵀ = (θ A)⁻¹`. -/
theorem transpose_coe_adjointMatrix (A : GLSymplectic l ℝ) :
    (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ)ᵀ =
      (adjointMatrix l (GLSymplectic.cartanInvolution A)⁻¹ :
        Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) := by
  rw [coe_adjointMatrix, coe_adjointMatrix]
  exact (isAdjointPair_adjointAction A).transpose_toMatrix toMatrix₂_cartanBasis

/-- **`Ad(A)` is orthogonal exactly when `A` is.** The matrix of `Ad(A)` in the Cartan-orthonormal
basis is orthogonal, that is `Ad(A)` preserves the Cartan metric, exactly when `A` is an orthogonal
matrix. -/
theorem adjointMatrix_mem_GLOrthogonal_iff (A : GLSymplectic l ℝ) :
    adjointMatrix l A ∈ GLOrthogonal (Fin (finrank ℝ (sp l ℝ))) ℝ ↔
      (A : GL (l ⊕ l) ℝ) ∈ GLOrthogonal (l ⊕ l) ℝ := by
  rw [GLOrthogonal.mem_iff, transpose_coe_adjointMatrix, ← Units.val_mul, ← map_mul,
    Units.val_eq_one, ← MonoidHom.mem_ker, ker_adjointMatrix,
    cartanInvolution_inv_mul_mem_ker_adjointAction_iff]

/-- The image `Ad(Sp(2n, ℝ))` is stable under the transpose. -/
theorem star_mem_range_adjointMatrix {g : GL (Fin (finrank ℝ (sp l ℝ))) ℝ}
    (hg : g ∈ (adjointMatrix l).range) : star g ∈ (adjointMatrix l).range := by
  obtain ⟨A, rfl⟩ := hg
  refine ⟨(GLSymplectic.cartanInvolution A)⁻¹, Units.ext ?_⟩
  rw [Units.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    transpose_coe_adjointMatrix]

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

variable (l) in
/-- The standard alternating matrix `J` as an element of `sp l R`. -/
private def spJ (R : Type*) [CommRing R] : sp l R :=
  ⟨J l R, by
    simpa only [Matrix.mul_one] using
      LieAlgebra.Symplectic.J_mul_mem_sp (l := l) (R := R) isSymm_one⟩

/-- `A Aᵀ = Ad(A)(J) Jᵀ` for a symplectic matrix `A`, where `J ∈ sp l R` is the standard
alternating matrix: `A J A⁻¹ Jᵀ = A J (-J Aᵀ J) (-J) = A Aᵀ`. -/
private theorem mul_transpose_eq_adjointAction_J_mul {R : Type*} [CommRing R]
    (A : GLSymplectic l R) :
    ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * ((A : GL (l ⊕ l) R) : Matrix _ _ R)ᵀ =
      (adjointAction l R A (spJ l R) : Matrix (l ⊕ l) (l ⊕ l) R) * (J l R)ᵀ := by
  rw [coe_adjointAction_apply, spJ, coe_units_inv,
    SymplecticGroup.inv_eq_symplectic_inv _ (mem_iff_mem_symplecticGroup.mp A.property)]
  simp [J_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (J l R) (J l R), J_squared]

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
    ∑ i, (M *ᵥ (cartanBasis l).repr (spJ l ℝ)) i • (cartanBasis l i : Matrix _ _ ℝ)
  have hΦ (A : GLSymplectic l ℝ) :
      Φ (adjointMatrix l A) = (adjointAction l ℝ A (spJ l ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    simp only [Φ]
    rw [coe_adjointMatrix, LinearMap.toMatrix_mulVec_repr, LinearEquiv.coe_coe]
    conv_rhs => rw [← (cartanBasis l).sum_repr (adjointAction l ℝ A (spJ l ℝ))]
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
theorem compactSubgroup_symplecticAdjoint :
    (symplecticAdjoint l).compactSubgroup =
      (GLOrthogonal (l ⊕ l) ℝ).subgroupOf (GLSymplectic l ℝ) := by
  ext A
  rw [Subgroup.mem_subgroupOf, ← adjointMatrix_mem_GLOrthogonal_iff,
    GLOrthogonal.eq_unitarySubgroup, mem_compactSubgroup_iff]
  -- The size of the model is `finrank ℝ (sp l ℝ)` and its covering homomorphism is `Ad`, by
  -- definition (`coe_π_symplecticAdjoint_apply`).
  exact Iff.rfl

end TauCeti.FiniteCartanMatrixModel
