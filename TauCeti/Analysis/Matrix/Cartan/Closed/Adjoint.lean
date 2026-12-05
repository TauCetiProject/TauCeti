/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.Cartan.AdMatrix
public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.Cartan.Realify.Basic
public import TauCeti.Analysis.Matrix.Polar.GLSymplectic
public import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Adjoint.Matrix
public import TauCeti.Geometry.Lie.Subgroup.Symplectic
public import TauCeti.Topology.Algebra.SymplecticGroup
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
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

The generic constructions of the model agree with the direct ones on `Sp(2n, ℝ)`:

* **the Cartan automorphism** of the model, the lift of `h ↦ (hᵀ)⁻¹` along `Ad` fixing `K`
  pointwise, is the symplectic inverse transpose `A ↦ (Aᵀ)⁻¹ = J A J⁻¹`
  (`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint_cartanInvolution`), by the uniqueness of
  such lifts, since `Ad(Aᵀ)` is the transpose of `Ad(A)`;
* **the Cartan coordinates** of the model are the polar factors of `A`. Write
  `A = k * exp~ Y` with `k ∈ K` and `Y ∈ 𝔭_H`. The Cartan automorphism inverts
  `F = exp~ (Y / 2)`, so the matrix `F` is symmetric and `exp~ Y = F F = Fᵀ F` is positive
  semidefinite (`TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_nonneg`). As `k`
  is orthogonal, `A = k * exp~ Y` is the right polar decomposition of the matrix `A`: `k` is the
  orthogonal polar factor `TauCeti.GLSymplectic.polarUnitary A`, the unitary coordinate of the
  direct Cartan decomposition `TauCeti.GLSymplectic.cartanHomeomorph`
  (`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst`), and
  `exp~ Y` is the positive polar factor `√(Aᵀ A)`, whose logarithm is the symmetric coordinate of
  the direct decomposition (`coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`, in
  the namespace `TauCeti.FiniteCartanMatrixModel`);
* **the symmetric coordinate** `Y` itself is `ad X`, for the symmetric coordinate `X` of the
  direct decomposition `A = realify U * exp X`. The matrix of `Ad(exp X)` in the Cartan-orthonormal
  basis is the exponential of the matrix of `ad X` (`LieAlgebra.Symplectic.adMatrix`):
  `Ad(exp X) = exp(ad X)` (`TauCeti.GLSymplectic.coe_adjointMatrix_expOfMemSp`). In coordinates,
  `ad X` is intertwined with the commutator `Y ↦ X Y - Y X` on all matrices, whose exponential is
  conjugation by `exp X` (`TauCeti.Lie.exp_continuousCommutator_apply`). For a symmetric `X` the
  matrix of `ad X` is symmetric, so it lies in `𝔭_H`
  (`TauCeti.FiniteCartanMatrixModel.adMatrix_mem_hermitianLieSubmodule`), and its lifted
  exponential is `exp X` (`TauCeti.FiniteCartanMatrixModel.coverExp_symplecticAdjoint_adMatrix`),
  by the uniqueness of continuous lifts of `t ↦ exp(t ad X)` along `Ad`. Hence
  `A = k * exp X = k * exp~ (ad X)`, and `Y = ad X`
  (`coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`, in the namespace
  `TauCeti.FiniteCartanMatrixModel`).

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
* `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint_cartanInvolution`: the Cartan automorphism of
  the adjoint model is the symplectic inverse transpose.
* `TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst`,
  `TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`:
  the Cartan coordinates of `A` in the adjoint model are its orthogonal polar factor and the
  element of `𝔭_H` whose lifted exponential is its positive polar factor `√(Aᵀ A)`.
* `TauCeti.GLSymplectic.coe_adjointMatrix_expOfMemSp`: `Ad(exp X) = exp(ad X)` as matrices.
* `TauCeti.FiniteCartanMatrixModel.coverExp_symplecticAdjoint_adMatrix`: for a symmetric `X`, the
  lifted exponential of `ad X` is `exp X`.
* `TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`: the
  `𝔭_H`-coordinate of `A` in the adjoint model is `ad X` for the symmetric coordinate `X` of the
  direct Cartan decomposition.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Sections 1–2 (Cartan involutions and the Cartan decomposition
  through the adjoint representation, Proposition 6.28 and Theorem 6.31).
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, Graduate Texts in
  Mathematics 222, Springer, 2015, Chapter 3 (the identity `Ad(exp X) = exp(ad X)` for matrix Lie
  groups).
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

/-! ### The adjoint matrix of an exponential -/

open LieAlgebra.Symplectic (adMatrix adMatrix_mulVec_repr) in
open NormedSpace in
/-- **`Ad(exp X) = exp(ad X)`**: for `X` in the symplectic Lie algebra `sp l ℝ`, the matrix of
`Ad(exp X)` in the Cartan-orthonormal basis is the matrix exponential of the matrix of `ad X`
(`LieAlgebra.Symplectic.adMatrix`). -/
theorem coe_adjointMatrix_expOfMemSp (X : Matrix (l ⊕ l) (l ⊕ l) ℝ) (hX : X ∈ sp l ℝ) :
    (adjointMatrix l (expOfMemSp X hX) :
      Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      exp (adMatrix l ⟨X, hX⟩) := by
  -- the exponential of `X` is taken for the `L∞` operator norm on matrices
  let : NormedRing (Matrix (l ⊕ l) (l ⊕ l) ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (l ⊕ l) (l ⊕ l) ℝ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix (l ⊕ l) (l ⊕ l) ℝ) := Matrix.linftyOpCompleteSpace
  -- `A` is `ad X` in the coordinates `e` of `cartanBasis`
  set e := (cartanBasis l).equivFun
  set A : (Fin (finrank ℝ (sp l ℝ)) → ℝ) →L[ℝ] (Fin (finrank ℝ (sp l ℝ)) → ℝ) :=
    LinearMap.toContinuousLinearMap (adMatrix l ⟨X, hX⟩).mulVecLin
  -- reading coordinates as matrices intertwines `A` with the commutator `Y ↦ X Y - Y X`, so it
  -- carries `exp A` to conjugation by `exp X`
  have key (Y : sp l ℝ) : ((e.symm (exp A (e Y)) : sp l ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      exp X * Y * exp (-X) := by
    have h := TauCeti.Lie.apply_exp_apply_eq_exp_mul_mul_exp_neg
      (LinearMap.toContinuousLinearMap ((sp l ℝ).toSubmodule.subtype ∘ₗ e.symm.toLinearMap))
      (A := A) (x := X) ?_ (e Y)
    · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Submodule.subtype_apply] at h
      -- `h` is the goal, with the exponential of `X` read in the `L∞` operator topology
      exact h
    · intro v
      obtain ⟨Y, rfl⟩ := e.surjective v
      have hA : A (e Y) = e ⁅(⟨X, hX⟩ : sp l ℝ), Y⁆ := adMatrix_mulVec_repr ⟨X, hX⟩ Y
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Submodule.subtype_apply, hA]
      rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  -- the matrix of `exp A` is the exponential of the matrix `adMatrix X` of `A`
  have hexp (w : Fin (finrank ℝ (sp l ℝ)) → ℝ) : exp (adMatrix l ⟨X, hX⟩) *ᵥ w = exp A w := by
    have h := ContinuousLinearMap.toMatrix_exp (Pi.basisFun ℝ (Fin (finrank ℝ (sp l ℝ)))) A
    rw [LinearMap.toMatrix_eq_toMatrix'] at h
    simp only [A, LinearMap.coe_toContinuousLinearMap, Matrix.toMatrix'_mulVecLin] at h
    rw [← h, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  obtain ⟨Y, rfl⟩ := e.surjective v
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    hexp, coe_adjointMatrix]
  apply e.symm.injective
  apply Subtype.ext
  rw [key]
  simp [e, LinearMap.toMatrix_mulVec_repr, coe_adjointAction_apply, coe_expOfMemSp,
    Matrix.exp_neg]

open LieAlgebra.Symplectic (adMatrix) in
open NormedSpace in
/-- `Ad(exp (t X)) = exp (t ad X)` as matrices, for `X` in the symplectic Lie algebra. -/
theorem coe_adjointMatrix_expOfMemSp_smul {X : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hX : X ∈ sp l ℝ)
    (t : ℝ) :
    (adjointMatrix l (expOfMemSp (t • X) ((sp l ℝ).toSubmodule.smul_mem t hX)) :
      Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      exp (t • adMatrix l ⟨X, hX⟩) := by
  rw [← map_smul]
  exact coe_adjointMatrix_expOfMemSp (t • X) _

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
    have h : adjointMatrix l (GLSymplectic.cartanInvolution A) = (star (adjointMatrix l A))⁻¹ := by
      rw [hstar, map_inv, inv_inv]
    refine Subtype.ext ?_
    rw [Subgroup.coe_restrictStarInv_apply, coe_π_symplecticAdjoint_apply,
      coe_π_symplecticAdjoint_apply]
    -- `h` up to the size `(symplecticAdjoint l).N`, which is `finrank ℝ (sp l ℝ)` by definition
    exact h
  · -- the elements of `K` are orthogonal, so fixed by the inverse transpose
    rw [compactSubgroup_symplecticAdjoint, Subgroup.mem_subgroupOf,
      GLOrthogonal.mem_iff_inverseTranspose_eq] at hk
    exact Subtype.ext ((coe_cartanInvolution k).trans hk)

/-- The symplectic inverse transpose sends the lifted exponential `exp~ X` of the adjoint model to
`(exp~ X)⁻¹`. -/
@[simp]
theorem cartanInvolution_coverExp_symplecticAdjoint
    (X : (symplecticAdjoint l).H.hermitianLieSubmodule) :
    GLSymplectic.cartanInvolution ((symplecticAdjoint l).coverExp X) =
      ((symplecticAdjoint l).coverExp X)⁻¹ := by
  rw [← symplecticAdjoint_cartanInvolution, cartanInvolution_coverExp]

/-- The symplectic inverse transpose sends `k * exp~ X` to `k * (exp~ X)⁻¹` in the adjoint model,
for `k ∈ K`. -/
@[simp]
theorem cartanInvolution_mul_coverExp_symplecticAdjoint
    (k : (symplecticAdjoint l).compactSubgroup)
    (X : (symplecticAdjoint l).H.hermitianLieSubmodule) :
    GLSymplectic.cartanInvolution ((k : GLSymplectic l ℝ) * (symplecticAdjoint l).coverExp X) =
      k * ((symplecticAdjoint l).coverExp X)⁻¹ := by
  rw [← symplecticAdjoint_cartanInvolution, cartanInvolution_mul_coverExp]

open scoped MatrixOrder in
/-- In the adjoint model, the lifted exponential `exp~ Y` of every `Y ∈ 𝔭_H` is a positive
semidefinite matrix. -/
theorem coe_coverExp_symplecticAdjoint_nonneg (Y : (symplecticAdjoint l).H.hermitianLieSubmodule) :
    0 ≤ ((((symplecticAdjoint l).coverExp Y : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) :
      Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
  -- `exp~ Y = F F` for `F = exp~ (Y / 2)`, and `F` is symmetric because the Cartan automorphism
  -- `A ↦ (Aᵀ)⁻¹` inverts it
  set F := (symplecticAdjoint l).coverExp ((2 : ℝ)⁻¹ • Y) with hF
  have hY : (symplecticAdjoint l).coverExp Y = F * F := by
    rw [hF, ← coverExp_add_smul, ← two_mul, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_smul]
  -- `θ F = F⁻¹`, so `Fᵀ = ((θ F)⁻¹ : Matrix) = F`
  have hθ : GLSymplectic.cartanInvolution F = F⁻¹ := by
    rw [hF, cartanInvolution_coverExp_symplecticAdjoint]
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
    -- forget that `p.1` lives in `K`, so that `K` can be rewritten to `Sp(2n, ℝ) ∩ O(2n)`
    have h := p.1.property
    generalize (p.1 : GLSymplectic l ℝ) = k at h ⊢
    rwa [compactSubgroup_symplecticAdjoint, Subgroup.mem_subgroupOf,
      GLOrthogonal.eq_unitarySubgroup, mem_unitarySubgroup_iff, Units.unitary_eq,
      Submonoid.mem_comap, Units.coeHom_apply] at h
  have hA : (((p.1 : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
      ((((symplecticAdjoint l).coverExp p.2 : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) :
        Matrix (l ⊕ l) (l ⊕ l) ℝ) = ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, ← cartanHomeomorph_apply, hp,
      Homeomorph.apply_symm_apply]
  have h := (Units.mul_eq_iff_polarUnitary_eq_and_sqrt_star_mul_eq (A : GL (l ⊕ l) ℝ)
    (coe_coverExp_symplecticAdjoint_nonneg p.2) (v := ⟨_, hk⟩)).1 hA
  exact ⟨congrArg Subtype.val h.1, h.2⟩

/-- **The compact coordinate of the adjoint model is the orthogonal polar factor**: in the Cartan
decomposition `K × 𝔭_H ≃ₜ Sp(2n, ℝ)` of `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, the
`K`-coordinate of `A` is the orthogonal polar factor `TauCeti.GLSymplectic.polarUnitary A`, the
unitary coordinate of the direct Cartan decomposition
(`TauCeti.GLSymplectic.unitaryGroupEquivSymplecticInfOrthogonal_cartanHomeomorph_symm_apply_fst`).
-/
theorem coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst (A : GLSymplectic l ℝ) :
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

/-! ### The symmetric coordinate of the adjoint model -/

open LieAlgebra.Symplectic (adMatrix isHermitian_adMatrix)

/-- For a symmetric `X` in the symplectic Lie algebra, the matrix of `ad X` lies in the
symmetric part `𝔭_H` of the Lie algebra of the adjoint model `H = Ad(Sp(2n, ℝ))`: it is symmetric,
and `exp(t ad X) = Ad(exp(t X))` lies in `H` for every `t`. -/
theorem adMatrix_mem_hermitianLieSubmodule {X : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hX : X ∈ sp l ℝ)
    (hXh : X.IsHermitian) :
    adMatrix l ⟨X, hX⟩ ∈ (symplecticAdjoint l).H.hermitianLieSubmodule := by
  -- the size `(symplecticAdjoint l).N` of the model is `finrank ℝ (sp l ℝ)` by definition, so the
  -- membership is applied, not rewritten
  refine (Subgroup.mem_hermitianLieSubmodule_iff (symplecticAdjoint l).isClosed).2
    ⟨isHermitian_adMatrix hXh, fun t ↦ ⟨adjointMatrix l (expOfMemSp (t • X)
      ((sp l ℝ).toSubmodule.smul_mem t hX)), ⟨_, rfl⟩, ?_⟩⟩
  exact coe_adjointMatrix_expOfMemSp_smul hX t

/-- **The lifted exponential of `ad X` is `exp X`**: for a symmetric `X` in the symplectic Lie
algebra, the lift `exp~` of the exponential of `𝔭_H` along `Ad` in the adjoint model sends the
matrix of `ad X` to `exp X`. -/
theorem coverExp_symplecticAdjoint_adMatrix {X : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hX : X ∈ sp l ℝ)
    (hXh : X.IsHermitian) :
    (symplecticAdjoint l).coverExp ⟨adMatrix l ⟨X, hX⟩, adMatrix_mem_hermitianLieSubmodule hX hXh⟩ =
      expOfMemSp X hX := by
  set Y : (symplecticAdjoint l).H.hermitianLieSubmodule :=
    ⟨adMatrix l ⟨X, hX⟩, adMatrix_mem_hermitianLieSubmodule hX hXh⟩
  -- `t ↦ exp~ (t Y)` and `t ↦ exp (t X)` are continuous lifts of `t ↦ exp (t ad X)` along `Ad`,
  -- equal at `t = 0`
  have h := (symplecticAdjoint l).isCoveringMap.eq_of_comp_eq
    (g₁ := fun t : ℝ ↦ (symplecticAdjoint l).coverExp (t • Y))
    (g₂ := fun t : ℝ ↦ expOfMemSp (t • X) ((sp l ℝ).toSubmodule.smul_mem t hX))
    ((symplecticAdjoint l).continuous_coverExp.comp (continuous_id.smul continuous_const))
    (continuous_expOfMemSp (continuous_id.smul continuous_const) _) ?_ 0 (by
      refine Subtype.ext (Units.ext ?_)
      simp)
  · simpa using congrFun h 1
  · funext t
    refine Subtype.ext (Units.ext ?_)
    rw [Function.comp_apply, Function.comp_apply, val_map_coverExp, coe_π_symplecticAdjoint_apply]
    -- the size `(symplecticAdjoint l).N` of the model is `finrank ℝ (sp l ℝ)` by definition
    exact (coe_adjointMatrix_expOfMemSp_smul hX t).symm

/-- **The symmetric coordinate of the adjoint model is `ad` of the direct one**: in the Cartan
decomposition `K × 𝔭_H ≃ₜ Sp(2n, ℝ)` of `TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, the
`𝔭_H`-coordinate of `A` is the matrix of `ad X` for the symmetric coordinate `X` of the direct
Cartan decomposition `A = realify U * exp X` (`TauCeti.GLSymplectic.cartanHomeomorph`). -/
theorem coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd (A : GLSymplectic l ℝ) :
    (((symplecticAdjoint l).cartanHomeomorph.symm A).2 :
      Matrix (Fin (symplecticAdjoint l).N) (Fin (symplecticAdjoint l).N) ℝ) =
      adMatrix l ⟨(((GLSymplectic.cartanHomeomorph l).symm A).2 : Matrix (l ⊕ l) (l ⊕ l) ℝ),
        ((GLSymplectic.cartanHomeomorph l).symm A).2.property⟩ := by
  set p := (GLSymplectic.cartanHomeomorph l).symm A with hp
  have hXh : ((p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)) :
      Matrix (l ⊕ l) (l ⊕ l) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.2 (p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)).property
  suffices h : (symplecticAdjoint l).cartanHomeomorph.symm A =
      (((symplecticAdjoint l).cartanHomeomorph.symm A).1,
        ⟨adMatrix l ⟨_, p.2.property⟩, adMatrix_mem_hermitianLieSubmodule p.2.property hXh⟩) by
    rw [h]
  -- `A = k * exp X` with `k` its orthogonal polar factor, which is the compact coordinate
  rw [Homeomorph.symm_apply_eq, cartanHomeomorph_apply,
    coverExp_symplecticAdjoint_adMatrix p.2.property hXh,
    coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst]
  have hA : GLSymplectic.cartanHomeomorph l p = A := by rw [hp, Homeomorph.apply_symm_apply]
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inclusion, coe_polarUnitary,
    coe_expOfMemSp, ← realify_cartanHomeomorph_symm_apply_fst, ← hp]
  exact hA ▸ GLSymplectic.val_cartanHomeomorph_apply p

end TauCeti.FiniteCartanMatrixModel
