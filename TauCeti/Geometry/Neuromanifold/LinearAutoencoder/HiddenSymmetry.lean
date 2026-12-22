/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.Neuromanifold.MLP.Symmetry
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.Geometry.Neuromanifold.MLP.Linear
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization
-- The widths of `MLPSpec.linear` are not exposed. Unfolding them identifies the weight matrices
-- of `MLPSpec.linear ![n, p, n]` with encoder and decoder matrices of the stated sizes.
import all TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Hidden-neuron symmetries of a linear autoencoder are not enough

Read the linear autoencoder with input and output dimension `n` and hidden width `p` as the
multilayer perceptron `MLPSpec.linear ![n, p, n]` of depth two, whose hidden activation is the
identity. A bias-free weight tuple `w` has the encoder `encoderWeight w = w 0`, a `p × n` matrix,
and the decoder `decoderWeight w = w 1`, an `n × p` matrix, and realizes `x ↦ B A x` for
`A = encoderWeight w` and `B = decoderWeight w`. Since the identity is the monomial activation
`t ↦ t ^ 1`, the hidden-neuron symmetries with exponent `1` (permutations and invertible
rescalings of the hidden neurons) preserve the realization.

For the identity activation every invertible `p × p` matrix `C` acts on the fibres, by
`(A, B) ↦ (C A, B C⁻¹)`, and not only the monomial ones. This file proves that the hidden-neuron
symmetries do not account for all of this action: for `p ≥ 2` they fail to exhaust the fibre
through every weight tuple with nonzero encoder, while for `p ≤ 1` they exhaust the fibre through
every weight tuple whose product `decoderWeight w * encoderWeight w` has rank `p`.

## Main results

* `realizeWeights_linear_eq_iff`: two weight tuples realize the same map exactly when their
  products `decoderWeight w * encoderWeight w` agree.
* `linearWeights_ext`, `encoderDecoderEquiv`: a weight tuple is determined by its encoder and
  decoder, and every pair of matrices of the right sizes is the encoder and decoder of a weight
  tuple.
* `not_identifiableAt_hiddenSymmetrySetoid_of_two_le`: for `p ≥ 2`, at every weight tuple with
  nonzero encoder, the realization is not identifiable modulo the hidden-neuron symmetries.
* `identifiableAt_hiddenSymmetrySetoid_of_le_one`: for `p ≤ 1`, at every weight tuple whose
  product has rank `p`, the realization is identifiable modulo the hidden-neuron symmetries.
* `identifiableAt_hiddenSymmetrySetoid_iff`: for `n ≥ 1`, at a weight tuple whose product has
  the largest possible rank `min p n`, the realization is identifiable modulo the hidden-neuron
  symmetries exactly when `p ≤ 1`.

The proof of the obstruction uses the set of lines spanned by the rows of the encoder. The
hidden-neuron symmetries permute the rows of the encoder and multiply them by units, so they
preserve this set. For `p ≥ 2` and a nonzero encoder `A`, some invertible `C` changes it: if
`A` has a zero row, `C` adds a nonzero row to every zero row; if the rows of `A` are linearly
dependent and nonzero, `C` replaces a row by a vanishing combination of rows; if they are
independent, `C` adds the second row to the first, which gives a line spanned by no row of `A`.
For `p = 1` the two factorizations of a product of rank one differ by an invertible scalar
(`Matrix.exists_unit_eq_mul_of_rank_factorization`), which is a rescaling of the hidden neuron.

## References

* Giovanni Luca Marchetti, Vahid Shahverdi, Stefano Mereta, Matthew Trager, and Kathlén Kohn,
  *Algebra Unveils Deep Learning — An Invitation to Neuroalgebraic Geometry*,
  [arXiv:2501.18915v2](https://arxiv.org/abs/2501.18915v2), §4.3, p. 7: for the identity
  activation every invertible matrix acts on the fibres, not only the permutations and
  rescalings of hidden neurons.
-/

public section

open Matrix

namespace TauCeti.Neuromanifold

variable {K : Type*} {n p : ℕ}

/-- The encoder of a bias-free weight tuple of `MLPSpec.linear ![n, p, n]`: its first weight
matrix, of size `p × n`. -/
def encoderWeight (w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights) :
    Matrix (Fin p) (Fin n) K :=
  w 0

/-- The decoder of a bias-free weight tuple of `MLPSpec.linear ![n, p, n]`: its second weight
matrix, of size `n × p`. -/
def decoderWeight (w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights) :
    Matrix (Fin n) (Fin p) K :=
  w 1

/-- A bias-free weight tuple of `MLPSpec.linear ![n, p, n]` is determined by its encoder and its
decoder. -/
theorem linearWeights_ext {v w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights}
    (h₀ : encoderWeight v = encoderWeight w) (h₁ : decoderWeight v = decoderWeight w) :
    v = w :=
  -- The encoder and decoder are, by definition, the weights at `0` and `1`.
  funext fun i => by fin_cases i; exacts [h₀, h₁]

/-- The weight tuple with given encoder and decoder. -/
private def mkWeights (A : Matrix (Fin p) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights
  | 0 => A
  | 1 => B

variable (K n p) in
/-- The bias-free weight tuples of `MLPSpec.linear ![n, p, n]` are the pairs of an encoder and a
decoder. -/
def encoderDecoderEquiv : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights ≃
    Matrix (Fin p) (Fin n) K × Matrix (Fin n) (Fin p) K where
  toFun w := (encoderWeight w, decoderWeight w)
  invFun q := mkWeights q.1 q.2
  -- The encoder and decoder of `mkWeights A B` are `A` and `B` by definition.
  left_inv _ := linearWeights_ext rfl rfl
  right_inv _ := rfl

/-- The pair attached to a weight tuple is its encoder and its decoder. -/
@[simp]
theorem encoderDecoderEquiv_apply (w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights) :
    encoderDecoderEquiv K n p w = (encoderWeight w, decoderWeight w) :=
  (rfl)

/-- The weight tuple with encoder `q.1` and decoder `q.2` has encoder `q.1`. -/
@[simp]
theorem encoderWeight_encoderDecoderEquiv_symm
    (q : Matrix (Fin p) (Fin n) K × Matrix (Fin n) (Fin p) K) :
    encoderWeight ((encoderDecoderEquiv K n p).symm q) = q.1 :=
  -- Both sides unfold to the first branch of `mkWeights`.
  (rfl)

/-- The weight tuple with encoder `q.1` and decoder `q.2` has decoder `q.2`. -/
@[simp]
theorem decoderWeight_encoderDecoderEquiv_symm
    (q : Matrix (Fin p) (Fin n) K × Matrix (Fin n) (Fin p) K) :
    decoderWeight ((encoderDecoderEquiv K n p).symm q) = q.2 :=
  -- Both sides unfold to the second branch of `mkWeights`.
  (rfl)

/-- The bias-free realization of `MLPSpec.linear ![n, p, n]` is multiplication by the product of
the decoder and the encoder. -/
private theorem realizeWeights_linear_eq_mulVec [Semiring K]
    (w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights) :
    (MLPSpec.linear ![n, p, n] : MLPSpec K 2).realizeWeights w =
      (decoderWeight w * encoderWeight w).mulVec := by
  rw [MLPSpec.realizeWeights_linear]
  have h₁ := (MLPSpec.linear ![n, p, n] : MLPSpec K 2).weightProduct_succ w 1
  have h₀ := (MLPSpec.linear ![n, p, n] : MLPSpec K 2).weightProduct_succ w 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, MLPSpec.weightProduct_zero,
    Matrix.mul_one] at h₀
  simp only [Fin.succ_one_eq_two, Fin.castSucc_one, h₀] at h₁
  -- `Fin.last 2` is the numeral `2`, and the encoder and decoder are `w 0` and `w 1`.
  exact congrArg Matrix.mulVec h₁

/-- Two bias-free weight tuples of `MLPSpec.linear ![n, p, n]` realize the same map exactly when
the products of their decoders and encoders agree. -/
theorem realizeWeights_linear_eq_iff [Semiring K]
    {v w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights} :
    (MLPSpec.linear ![n, p, n] : MLPSpec K 2).realizeWeights v =
        (MLPSpec.linear ![n, p, n] : MLPSpec K 2).realizeWeights w ↔
      decoderWeight v * encoderWeight v = decoderWeight w * encoderWeight w := by
  rw [realizeWeights_linear_eq_mulVec, realizeWeights_linear_eq_mulVec]
  exact mulVec_injective.eq_iff

/-- A permutation of the hidden neurons permutes the rows of the encoder. -/
private theorem encoderWeight_permuteHidden (σ : Equiv.Perm (Fin p))
    (w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights) :
    encoderWeight ((MLPSpec.linear ![n, p, n] : MLPSpec K 2).permuteHidden 0 σ w) =
      (encoderWeight w).submatrix σ id :=
  -- The ascription is checked by `rfl`: the widths of `MLPSpec.linear ![n, p, n]` unfold to
  -- `![n, p, n]`, and `Fin.castSucc 0` in `Fin 2` reduces to `0`. Rewriting cannot replace it,
  -- because the index types of the matrices on the two sides agree only after this unfolding.
  (MLPSpec.permuteHidden_apply_castSucc (MLPSpec.linear ![n, p, n] : MLPSpec K 2) 0 σ w :)

/-- The set of lines spanned by the rows of a matrix; it contains `⊥` exactly when some row is
zero. -/
private def rowLines [Semiring K] {m : Type*} (A : Matrix m (Fin n) K) :
    Set (Submodule K (Fin n → K)) :=
  Set.range fun i => K ∙ A i

/-- Permuting the rows of a matrix does not change the set of lines they span. -/
private theorem rowLines_submatrix [Semiring K] {m : Type*} (A : Matrix m (Fin n) K)
    (σ : Equiv.Perm m) :
    rowLines (A.submatrix σ id) = rowLines A :=
  -- Row `i` of `A.submatrix σ id` is row `σ i` of `A`, by definition of `submatrix`.
  σ.surjective.range_comp fun i => K ∙ A i

/-- Multiplying the rows of a matrix by units does not change the set of lines they span. -/
private theorem rowLines_diagonal_mul [Semiring K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m (Fin n) K) (c : m → Kˣ) :
    rowLines (diagonal (fun i => (c i : K)) * A) = rowLines A := by
  refine congrArg Set.range (funext fun i => ?_)
  rw [show (diagonal (fun i => (c i : K)) * A) i = (c i : K) • A i from
    funext fun j => diagonal_mul .., Submodule.span_singleton_smul_eq (c i).isUnit]

section CommSemiring

variable [CommSemiring K]

/-- A rescaling of the hidden neurons multiplies the encoder on the left by a diagonal matrix. -/
private theorem encoderWeight_scaleHidden (e : ℕ) (c : Fin p → Kˣ)
    (w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights) :
    encoderWeight ((MLPSpec.linear ![n, p, n] : MLPSpec K 2).scaleHidden 0 e c w) =
      diagonal (fun j => (c j : K)) * encoderWeight w :=
  -- The ascription is checked by `rfl`: the widths of `MLPSpec.linear ![n, p, n]` unfold to
  -- `![n, p, n]`, and `Fin.castSucc 0` in `Fin 2` reduces to `0`. Rewriting cannot replace it,
  -- because the index types of the matrices on the two sides agree only after this unfolding.
  (MLPSpec.scaleHidden_apply_castSucc (MLPSpec.linear ![n, p, n] : MLPSpec K 2) 0 e c w :)

/-- A rescaling of the hidden neurons multiplies the decoder on the right by a diagonal
matrix. -/
private theorem decoderWeight_scaleHidden (e : ℕ) (c : Fin p → Kˣ)
    (w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights) :
    decoderWeight ((MLPSpec.linear ![n, p, n] : MLPSpec K 2).scaleHidden 0 e c w) =
      decoderWeight w * diagonal (fun j => (((c j)⁻¹ ^ e : Kˣ) : K)) :=
  -- The ascription is checked by `rfl`: the widths of `MLPSpec.linear ![n, p, n]` unfold to
  -- `![n, p, n]`, and `Fin.succ 0` in `Fin 2` reduces to `1`. Rewriting cannot replace it,
  -- because the index types of the matrices on the two sides agree only after this unfolding.
  (MLPSpec.scaleHidden_apply_succ (MLPSpec.linear ![n, p, n] : MLPSpec K 2) 0 e c w :)

/-- The hidden-neuron symmetries preserve the set of lines spanned by the rows of the
encoder. -/
private theorem hiddenSymmetrySetoid_le_ker_rowLines :
    (MLPSpec.linear ![n, p, n] : MLPSpec K 2).hiddenSymmetrySetoid (fun _ => 1) ≤
      Setoid.ker fun w => rowLines (encoderWeight w) := by
  refine (MLPSpec.hiddenSymmetrySetoid_le_iff _ _).2 ⟨fun i σ w => ?_, fun i c w => ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    have h := encoderWeight_permuteHidden (n := n) (p := p) σ w
    rw [Setoid.ker_def, h]
    exact (rowLines_submatrix _ σ).symm
  · obtain rfl := Subsingleton.elim i 0
    have h := encoderWeight_scaleHidden (n := n) (p := p) 1 c w
    rw [Setoid.ker_def, h]
    exact (rowLines_diagonal_mul _ c).symm

end CommSemiring

section Field

variable [Field K]

/-- For at least two rows and a nonzero matrix `A`, some invertible matrix `C` changes the set
of lines spanned by the rows. -/
private theorem exists_rowLines_mul_ne {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial m]
    {A : Matrix m (Fin n) K} (hA : A ≠ 0) :
    ∃ C : GL m K, rowLines ((C : Matrix m m K) * A) ≠ rowLines A := by
  classical
  by_cases hz : ∃ i, A i = 0
  · -- Add a nonzero row `k` to every zero row: afterwards no row is zero.
    obtain ⟨i₀, hi₀⟩ := hz
    obtain ⟨k, hk⟩ : ∃ k, A k ≠ 0 := by
      by_contra! h
      exact hA (funext h)
    obtain ⟨C, hC⟩ := isUnit_one_add_vecMulVec (u := fun i => if A i = 0 then (1 : K) else 0)
      (v := Pi.single k 1) (by simp [hk])
    refine ⟨C, fun h => ?_⟩
    obtain ⟨i, hi⟩ : ⊥ ∈ rowLines ((C : Matrix m m K) * A) := h ▸ ⟨i₀, by simp [hi₀]⟩
    rw [Submodule.span_singleton_eq_bot, hC, one_add_vecMulVec_mul_apply] at hi
    by_cases h0 : A i = 0 <;> simp [h0, hk, Matrix.row] at hi
  push Not at hz
  by_cases hinj : Function.Injective fun x : m → K => x ᵥ* A
  · -- Independent rows: add row `i₁` to row `i₀`; the new line is spanned by no row of `A`.
    obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne m
    obtain ⟨C, hC⟩ := isUnit_one_add_vecMulVec (u := Pi.single i₀ (1 : K)) (v := Pi.single i₁ 1)
      (by simp [hne])
    refine ⟨C, fun h => ?_⟩
    obtain ⟨i, hi⟩ : K ∙ (A i₀ + A i₁) ∈ rowLines A :=
      h ▸ ⟨i₀, by simp [hC, one_add_vecMulVec_mul_apply, single_vecMul, row]⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hi ▸ Submodule.mem_span_singleton_self _)
    have hsingle := hinj (show Pi.single i c ᵥ* A = (Pi.single i₀ 1 + Pi.single i₁ 1) ᵥ* A by
      simp [add_vecMul, single_vecMul, row, hc])
    have h₀ := congrFun hsingle i₀
    have h₁ := congrFun hsingle i₁
    simp only [Pi.add_apply, Pi.single_apply] at h₀ h₁
    grind
  · -- Dependent nonzero rows: replace a row by a vanishing combination of the rows.
    obtain ⟨g, hg, hg0⟩ : ∃ g : m → K, g ᵥ* A = 0 ∧ g ≠ 0 := by
      by_contra! h
      exact hinj ((injective_iff_map_eq_zero (vecMulLinear A)).2 h)
    obtain ⟨k, hk⟩ : ∃ k, g k ≠ 0 := Function.ne_iff.1 hg0
    obtain ⟨C, hC⟩ := isUnit_one_add_vecMulVec (u := Pi.single k 1)
      (v := (g k)⁻¹ • g - Pi.single k 1) (by simp [hk])
    refine ⟨C, fun h => ?_⟩
    obtain ⟨i, hi⟩ : ⊥ ∈ rowLines A := h ▸ ⟨k, by
      simp [hC, one_add_vecMulVec_mul_apply, sub_vecMul, smul_vecMul, hg, single_vecMul, row]⟩
    exact hz i (Submodule.span_singleton_eq_bot.1 hi)

/-- For hidden width `p ≥ 2`, the bias-free realization of `MLPSpec.linear ![n, p, n]` is not
identifiable modulo the hidden-neuron symmetries at any weight tuple with nonzero encoder: some
`(C A, B C⁻¹)` with `C` invertible lies in the fibre but not in the symmetry class. -/
theorem not_identifiableAt_hiddenSymmetrySetoid_of_two_le (hp : 2 ≤ p)
    {w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights} (hw : encoderWeight w ≠ 0) :
    ¬ IdentifiableAt (MLPSpec.linear ![n, p, n] : MLPSpec K 2).realizeWeights
      ((MLPSpec.linear ![n, p, n] : MLPSpec K 2).hiddenSymmetrySetoid fun _ => 1) w := by
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.2 hp
  obtain ⟨C, hC⟩ := exists_rowLines_mul_ne hw
  intro h
  have hv : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).realizeWeights
      ((encoderDecoderEquiv K n p).symm ((C : Matrix (Fin p) (Fin p) K) * encoderWeight w,
        decoderWeight w * ((C⁻¹ : GL (Fin p) K) : Matrix (Fin p) (Fin p) K))) =
      (MLPSpec.linear ![n, p, n] : MLPSpec K 2).realizeWeights w := by
    rw [realizeWeights_linear_eq_iff, encoderWeight_encoderDecoderEquiv_symm,
      decoderWeight_encoderDecoderEquiv_symm,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ (C : Matrix (Fin p) (Fin p) K), ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have := hiddenSymmetrySetoid_le_ker_rowLines ((identifiableAt_iff.1 h _).1 hv)
  rw [Setoid.ker_def, encoderWeight_encoderDecoderEquiv_symm] at this
  exact hC this

/-- For hidden width `p ≤ 1`, the bias-free realization of `MLPSpec.linear ![n, p, n]` is
identifiable modulo the hidden-neuron symmetries at every weight tuple whose product
`decoderWeight w * encoderWeight w` has rank `p`: for `p = 0` the weight space is a point, and
for `p = 1` two factorizations of a rank-one product differ by a rescaling of the hidden
neuron. -/
theorem identifiableAt_hiddenSymmetrySetoid_of_le_one (hp : p ≤ 1)
    {w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights}
    (hw : (decoderWeight w * encoderWeight w).rank = p) :
    IdentifiableAt (MLPSpec.linear ![n, p, n] : MLPSpec K 2).realizeWeights
      ((MLPSpec.linear ![n, p, n] : MLPSpec K 2).hiddenSymmetrySetoid fun _ => 1) w := by
  rw [identifiableAt_iff_fiber_subset (MLPSpec.hiddenSymmetrySetoid_le_parameterSetoid _
    fun _ t => (pow_one t).symm)]
  intro v hv
  have hBA := realizeWeights_linear_eq_iff.1 ((mem_fiber _ _ _).1 hv)
  rw [Set.mem_ofPred_eq]
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · rw [linearWeights_ext (v := v) (w := w) (Subsingleton.elim _ _) (Subsingleton.elim _ _)]
  obtain ⟨g, hB, hA⟩ := exists_unit_eq_mul_of_rank_factorization (ι := Fin 1)
    (by rw [hw, Fintype.card_fin]) rfl hBA.symm
  -- `c` is the scalar `g⁻¹ 0 0`, and a `1 × 1` matrix `M` is the diagonal matrix with entry `e M`.
  let e : Matrix (Fin 1) (Fin 1) K ≃+* K := uniqueRingEquiv
  let c : Kˣ := Units.map (e : Matrix (Fin 1) (Fin 1) K →* K) g⁻¹
  have he (M : Matrix (Fin 1) (Fin 1) K) : diagonal (fun _ => e M) = M := by
    ext i j
    rw [Subsingleton.elim j i, diagonal_apply_eq, Subsingleton.elim i default]
    exact uniqueRingEquiv_apply M
  have hdiag : diagonal (fun _ : Fin 1 => (c : K)) = (g⁻¹ : (Matrix (Fin 1) (Fin 1) K)ˣ).val :=
    he _
  have hdiag' : diagonal (fun _ : Fin 1 => ((c⁻¹ ^ 1 : Kˣ) : K)) = g.val := by
    rw [pow_one, ← map_inv, inv_inv]
    exact he _
  have hvw : v = (MLPSpec.linear ![n, 1, n] : MLPSpec K 2).scaleHidden 0 1 (fun _ => c) w :=
    linearWeights_ext (hA.trans (by rw [← hdiag]; exact (encoderWeight_scaleHidden 1 _ w).symm))
      (hB.trans (by rw [← hdiag']; exact (decoderWeight_scaleHidden 1 _ w).symm))
  rw [hvw]
  exact Setoid.symm' _ (MLPSpec.hiddenSymmetrySetoid_scaleHidden _ _ 0 (fun _ => c) w)

/-- For input dimension `n ≥ 1` and a weight tuple of `MLPSpec.linear ![n, p, n]` whose product
`decoderWeight w * encoderWeight w` has the largest possible rank `min p n`, the bias-free
realization is identifiable modulo the hidden-neuron symmetries (permutations and rescalings of
the hidden neurons, exponent `1`) exactly when the hidden width is `p ≤ 1`. -/
theorem identifiableAt_hiddenSymmetrySetoid_iff (hn : 1 ≤ n)
    (w : (MLPSpec.linear ![n, p, n] : MLPSpec K 2).Weights)
    (hw : (decoderWeight w * encoderWeight w).rank = min p n) :
    IdentifiableAt (MLPSpec.linear ![n, p, n] : MLPSpec K 2).realizeWeights
        ((MLPSpec.linear ![n, p, n] : MLPSpec K 2).hiddenSymmetrySetoid fun _ => 1) w ↔
      p ≤ 1 := by
  refine ⟨fun h => ?_, fun hp => identifiableAt_hiddenSymmetrySetoid_of_le_one hp
    (hw.trans (min_eq_left (hp.trans hn)))⟩
  by_contra hp
  refine not_identifiableAt_hiddenSymmetrySetoid_of_two_le (by omega) (fun h0 => ?_) h
  rw [h0, Matrix.mul_zero, rank_zero] at hw
  omega

end Field

end TauCeti.Neuromanifold
