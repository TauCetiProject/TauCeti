/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.Unitary
import Mathlib.Data.Matrix.Basis
import TauCeti.Algebra.Lie.IndefiniteUnitary
import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The Killing form, centre and derived algebra of `𝔲(n)`

Let `𝔲(n) = TauCeti.unitaryLieAlgebra ι` be the real Lie algebra of skew-Hermitian `n × n` complex
matrices, `n = card ι`, the Lie algebra of the unitary group `U(n)`. This file computes the
Lie-algebra data that the decomposition of a compact connected Lie group into a torus and a
compact semisimple factor reads off, for `G = U(n)`:

* the centre of `𝔲(n)` is the line `iℝ · 1` of imaginary scalar matrices
  (`TauCeti.mem_center_unitaryLieAlgebra_iff`);
* the derived algebra `[𝔲(n), 𝔲(n)]` is `𝔰𝔲(n)`, the trace-free skew-Hermitian matrices
  (`TauCeti.mem_derivedSeries_one_unitaryLieAlgebra_iff`), and `𝔲(n)` is the direct sum of the two
  (`TauCeti.isCompl_center_derivedSeries_one_unitaryLieAlgebra`);
* the Killing form is `κ(X, Y) = Re (2 n tr(X Y) - 2 tr X tr Y)`
  (`TauCeti.killingForm_unitaryLieAlgebra_apply`);
* it is negative semidefinite (`TauCeti.killingForm_unitaryLieAlgebra_self_nonpos`), with kernel
  exactly the centre (`TauCeti.killingForm_unitaryLieAlgebra_self_eq_zero_iff`): it vanishes at
  `X = i · 1`, where `2 n tr(X²) - 2 (tr X)² = -2 n² + 2 n² = 0`, and is negative at every
  noncentral `X` (`TauCeti.killingForm_unitaryLieAlgebra_self_neg`);
* under the trace pairing `⟨H, X⟩ = -i tr(H X)` (`TauCeti.unitaryTracePairing`), the centre and
  `𝔰𝔲(n)` are orthogonal: a Hermitian `H` pairs to zero with the centre exactly when it is
  traceless (`TauCeti.unitaryTracePairing_mem_dualAnnihilator_center_iff`), and with `𝔰𝔲(n)`
  exactly when it is a real scalar `c · 1`
  (`TauCeti.unitaryTracePairing_mem_dualAnnihilator_derivedSeries_iff`). For the latter, if
  `⟨H, ·⟩` vanishes on `𝔰𝔲(n)`, then `⟨H, [X, Y]⟩ = ⟨[H, X], Y⟩ = 0` for all `X, Y ∈ 𝔲(n)`, where
  `[H, X]` is Hermitian, so `i H` is central.

Reindexing along `ι ≃ ι ⊕ ∅` identifies `𝔲(n)` with the indefinite unitary Lie algebra `𝔲(n, 0)`,
whose Killing form is `TauCeti.killingForm_indefiniteUnitaryLieAlgebra_apply`. Its trace-free part
`𝔰𝔲(n, 0)` has nondegenerate Killing form, hence is perfect
(`TauCeti.derivedSeries_one_eq_top_of_isKilling`), which gives `𝔰𝔲(n) ⊆ [𝔲(n), 𝔲(n)]`; the
reverse inclusion holds because commutators are trace-free.

The sign of the Killing form comes from the positive-definite invariant form `Re tr(X Yᴴ)`
(`LieSubalgebra.reTraceForm`) on `𝔲(n)`: for such a form, `ad X` is skew-adjoint, so
`tr((ad X)²) ≤ 0` with equality exactly when `ad X = 0`
(`LinearMap.BilinForm.killingForm_self_nonpos_of_posDef`,
`LinearMap.BilinForm.killingForm_self_eq_zero_iff_of_posDef`). The centre is computed directly: a
matrix commuting with every skew-Hermitian matrix commutes with every matrix, since every matrix is
`-i (i ℜ M) + i ℑ M` with `i ℜ M` and `i ℑ M` skew-Hermitian
(`TauCeti.commute_of_forall_mem_skewAdjoint_commute`), so it is scalar
(`Matrix.mem_range_scalar_of_commute_single`), and a skew-Hermitian scalar is imaginary.

Compactness of `U(n)` is what makes the Killing form semidefinite: on the Lie algebra `𝔰𝔩(2, ℝ)` of
the noncompact `SL(2, ℝ)`, the Killing form is positive at `diag(1, -1)`.

## Main results

* `TauCeti.lieInvariant_reTraceForm_unitaryLieAlgebra`: the trace form `Re tr(X Yᴴ)` is invariant.
* `TauCeti.killingForm_unitaryLieAlgebra_apply`: the Killing form of `𝔲(n)`.
* `TauCeti.mem_center_unitaryLieAlgebra_iff`: the centre of `𝔲(n)` is `iℝ · 1`.
* `TauCeti.mem_derivedSeries_one_unitaryLieAlgebra_iff`: the derived algebra of `𝔲(n)` is `𝔰𝔲(n)`.
* `TauCeti.isCompl_center_derivedSeries_one_unitaryLieAlgebra`: `𝔲(n) = iℝ · 1 ⊕ 𝔰𝔲(n)`.
* `TauCeti.killingForm_unitaryLieAlgebra_self_nonpos`,
  `TauCeti.killingForm_unitaryLieAlgebra_self_eq_zero_iff`,
  `TauCeti.killingForm_unitaryLieAlgebra_self_neg`: the Killing form of `𝔲(n)` is negative
  semidefinite with kernel the centre.
* `TauCeti.unitaryTracePairing_mem_dualAnnihilator_center_iff`,
  `TauCeti.unitaryTracePairing_mem_dualAnnihilator_derivedSeries_iff`: the covectors vanishing on
  the centre are the traceless Hermitian matrices, and those vanishing on `𝔰𝔲(n)` are the real
  scalars.

## References

* E. Meinrenken, *Lie groups and Lie algebras*, lecture notes, Proposition 8.33.
* T. Bröcker, T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter I.
-/

public section

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal Matrix Complex

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reindexing along `ι ≃ ι ⊕ Empty`, as an isomorphism of real algebras. -/
private def reindexSumEmpty : Matrix ι ι ℂ ≃ₐ[ℝ] Matrix (ι ⊕ Empty) (ι ⊕ Empty) ℂ :=
  reindexAlgEquiv ℝ ℂ (Equiv.sumEmpty ι Empty).symm

private theorem map_unitaryLieAlgebra :
    (unitaryLieAlgebra ι).map (reindexSumEmpty (ι := ι)).toLieEquiv.toLieHom =
      indefiniteUnitaryLieAlgebra ι Empty := by
  ext Y
  simp only [LieSubalgebra.mem_map, mem_indefiniteUnitaryLieAlgebra_iff,
    indefiniteDiagonal_of_isEmpty, Matrix.mul_one, Matrix.one_mul]
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [mem_unitaryLieAlgebra_iff] at hX
    simp [reindexSumEmpty, hX, submatrix_neg]
  · intro hY
    refine ⟨reindexSumEmpty.symm Y, ?_, by simp⟩
    rw [mem_unitaryLieAlgebra_iff]
    simp [reindexSumEmpty, hY, submatrix_neg]

/-- `𝔲(n)` is `𝔲(n, 0)`. -/
private def unitaryLieAlgebraEquivIndefinite :
    unitaryLieAlgebra ι ≃ₗ⁅ℝ⁆ indefiniteUnitaryLieAlgebra ι Empty :=
  (reindexSumEmpty (ι := ι)).toLieEquiv.ofSubalgebras _ _ map_unitaryLieAlgebra

omit [DecidableEq ι] in
private theorem trace_reindexSumEmpty (X : Matrix ι ι ℂ) :
    (reindexSumEmpty X).trace = X.trace := by
  simp [reindexSumEmpty, Matrix.trace, Fintype.sum_sum_type]

/-- **The Killing form of `𝔲(n)`** is the real part of that of `𝔤𝔩_n(ℂ)`:
`κ(X, Y) = Re (2 n tr(X Y) - 2 tr X tr Y)` for `n = card ι`. -/
theorem killingForm_unitaryLieAlgebra_apply (X Y : unitaryLieAlgebra ι) :
    killingForm ℝ (unitaryLieAlgebra ι) X Y =
      (2 * Fintype.card ι * ((X : Matrix ι ι ℂ) * Y).trace -
        2 * (X : Matrix ι ι ℂ).trace * (Y : Matrix ι ι ℂ).trace).re := by
  rw [← killingForm_of_equiv_apply unitaryLieAlgebraEquivIndefinite,
    killingForm_indefiniteUnitaryLieAlgebra_apply]
  simp only [unitaryLieAlgebraEquivIndefinite, LieEquiv.ofSubalgebras_apply,
    AlgEquiv.toLieEquiv_apply, ← map_mul, trace_reindexSumEmpty, Fintype.card_sum,
    Fintype.card_empty, add_zero]

/-! ### The centre -/

/-- A scalar matrix of `𝔲(n)` is central. -/
private theorem mem_center_of_coe_eq_smul_one {X : unitaryLieAlgebra ι} {c : ℂ}
    (h : (X : Matrix ι ι ℂ) = c • 1) : X ∈ center ℝ (unitaryLieAlgebra ι) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro Y
  ext1
  simp [LieSubalgebra.coe_bracket, Ring.lie_def, h]

/-- **The centre of `𝔲(n)`** is the line `iℝ · 1` of imaginary scalar matrices. -/
theorem mem_center_unitaryLieAlgebra_iff {X : unitaryLieAlgebra ι} :
    X ∈ center ℝ (unitaryLieAlgebra ι) ↔ ∃ t : ℝ, (X : Matrix ι ι ℂ) = (t * I) • 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ mem_center_of_coe_eq_smul_one ht⟩
  rw [LieModule.mem_maxTrivSubmodule] at h
  have hc (Y : Matrix ι ι ℂ) (hY : Y ∈ skewAdjoint (Matrix ι ι ℂ)) : Commute Y X := by
    have := congrArg Subtype.val (h ⟨Y, mem_unitaryLieAlgebra_iff.2 (skewAdjoint.mem_iff.1 hY)⟩)
    exact (by simpa [LieSubalgebra.coe_bracket, Ring.lie_def, sub_eq_zero] using this :
      Y * X = X * Y)
  obtain ⟨c, hcX⟩ := mem_range_scalar_of_commute_single fun _ _ _ ↦
    commute_of_forall_mem_skewAdjoint_commute hc _
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hX := congrFun (congrFun (mem_unitaryLieAlgebra_iff.1 X.property) i) i
  rw [← hcX] at hX
  simp only [conjTranspose_apply, scalar_apply, diagonal_apply_eq] at hX
  refine ⟨c.im, ?_⟩
  rw [← hcX, scalar_apply, ← smul_one_eq_diagonal]
  congr 1
  apply Complex.ext <;> simp [Complex.ext_iff] at hX ⊢
  linarith

/-! ### The derived algebra -/

/-- **The derived algebra of `𝔲(n)`** is `𝔰𝔲(n)`, the trace-free matrices of `𝔲(n)`. -/
theorem mem_derivedSeries_one_unitaryLieAlgebra_iff {X : unitaryLieAlgebra ι} :
    X ∈ derivedSeries ℝ (unitaryLieAlgebra ι) 1 ↔ (X : Matrix ι ι ℂ).trace = 0 := by
  constructor
  · intro hX
    rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
      coe_derivedSeries_one_eq] at hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      rw [LieSubalgebra.coe_bracket]
      exact matrix_trace_commutator_zero _ _ _ _
    | zero => simp
    | add x y _ _ hx hy => simp [trace_add, hx, hy]
    | smul r x _ hx => simp [trace_smul, hx]
  · intro h
    let f : specialIndefiniteUnitaryLieAlgebra ι Empty →ₗ⁅ℝ⁆ unitaryLieAlgebra ι :=
      unitaryLieAlgebraEquivIndefinite.symm.toLieHom.comp
        (LieSubalgebra.inclusion (specialIndefiniteUnitaryLieAlgebra_le (p := ι) (q := Empty)))
    let Y : specialIndefiniteUnitaryLieAlgebra ι Empty :=
      ⟨unitaryLieAlgebraEquivIndefinite X, mem_specialIndefiniteUnitaryLieAlgebra_iff.2
        ⟨(unitaryLieAlgebraEquivIndefinite X).property, by
          simpa [unitaryLieAlgebraEquivIndefinite, trace_reindexSumEmpty] using h⟩⟩
    have hY : Y ∈ derivedSeries ℝ (specialIndefiniteUnitaryLieAlgebra ι Empty) 1 := by
      rw [derivedSeries_one_eq_top_of_isKilling]
      exact LieSubmodule.mem_top _
    have hfY : f Y = X := by
      simp [f, Y, LieSubalgebra.inclusion_apply]
    exact hfY ▸ LieIdeal.derivedSeries_map_le (f := f) 1 (LieIdeal.mem_map hY)

/-! ### The sign of the Killing form -/

/-- **The trace form `Re tr(X Yᴴ)` is invariant on `𝔲(n)`**, since `ad X` has adjoint
`ad Xᴴ = -ad X`. -/
theorem lieInvariant_reTraceForm_unitaryLieAlgebra :
    (unitaryLieAlgebra ι).reTraceForm.lieInvariant (unitaryLieAlgebra ι) := by
  intro X Y Z
  have hX : (X : Matrix ι ι ℂ)ᴴ ∈ unitaryLieAlgebra ι := by
    rw [conjTranspose_coe_unitaryLieAlgebra]
    exact neg_mem X.property
  have h := (unitaryLieAlgebra ι).isAdjointPair_reTraceForm_ad X hX Y Z
  rwa [show (⟨_, hX⟩ : unitaryLieAlgebra ι) = -X from
    Subtype.ext (conjTranspose_coe_unitaryLieAlgebra X), ad_apply, ad_apply, neg_lie,
    map_neg] at h

/-- **The Killing form of `𝔲(n)` is negative semidefinite.** -/
theorem killingForm_unitaryLieAlgebra_self_nonpos (X : unitaryLieAlgebra ι) :
    killingForm ℝ (unitaryLieAlgebra ι) X X ≤ 0 :=
  LinearMap.BilinForm.killingForm_self_nonpos_of_posDef _
    (unitaryLieAlgebra ι).isSymm_reTraceForm
    (unitaryLieAlgebra ι).posDef_reTraceForm lieInvariant_reTraceForm_unitaryLieAlgebra X

/-- **The kernel of the Killing form of `𝔲(n)` is its centre**: `κ(X, X) = 0` exactly when `X`
lies in the centre `iℝ · 1` (`TauCeti.mem_center_unitaryLieAlgebra_iff`). -/
@[simp]
theorem killingForm_unitaryLieAlgebra_self_eq_zero_iff {X : unitaryLieAlgebra ι} :
    killingForm ℝ (unitaryLieAlgebra ι) X X = 0 ↔ X ∈ center ℝ (unitaryLieAlgebra ι) :=
  LinearMap.BilinForm.killingForm_self_eq_zero_iff_of_posDef _
    (unitaryLieAlgebra ι).isSymm_reTraceForm
    (unitaryLieAlgebra ι).posDef_reTraceForm lieInvariant_reTraceForm_unitaryLieAlgebra X

/-- The Killing form of `𝔲(n)` is strictly negative off the centre. -/
theorem killingForm_unitaryLieAlgebra_self_neg {X : unitaryLieAlgebra ι}
    (hX : X ∉ center ℝ (unitaryLieAlgebra ι)) : killingForm ℝ (unitaryLieAlgebra ι) X X < 0 :=
  LinearMap.BilinForm.killingForm_self_neg_of_posDef_of_notMem_center _
    (unitaryLieAlgebra ι).isSymm_reTraceForm
    (unitaryLieAlgebra ι).posDef_reTraceForm lieInvariant_reTraceForm_unitaryLieAlgebra X hX

/-- **`𝔲(n) = 𝔷 ⊕ [𝔲(n), 𝔲(n)]`**: the centre `iℝ · 1` and the derived algebra `𝔰𝔲(n)` of `𝔲(n)`
are complementary. -/
theorem isCompl_center_derivedSeries_one_unitaryLieAlgebra :
    IsCompl (center ℝ (unitaryLieAlgebra ι)) (derivedSeries ℝ (unitaryLieAlgebra ι) 1) :=
  LinearMap.BilinForm.isCompl_center_derivedSeries_one_of_anisotropic _
    (unitaryLieAlgebra ι).isSymm_reTraceForm.isRefl
    (unitaryLieAlgebra ι).posDef_reTraceForm.anisotropic
    lieInvariant_reTraceForm_unitaryLieAlgebra

/-! ### The centre and the derived algebra under the trace pairing -/

/-- **The trace pairing with a central element**: for `X = i s · 1` in the centre of `𝔲(n)`,
`⟨H, X⟩ = -i tr(H (i s · 1)) = s tr H`. -/
theorem unitaryTracePairing_apply_of_coe_eq_smul_one (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ))
    {X : unitaryLieAlgebra ι} {s : ℝ} (hX : (X : Matrix ι ι ℂ) = ((s : ℂ) * I) • 1) :
    unitaryTracePairing ι H X = s * ((H : Matrix ι ι ℂ).trace).re := by
  rw [unitaryTracePairing_apply, hX, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul,
    show -I * ((s : ℂ) * I * (H : Matrix ι ι ℂ).trace) = s * (H : Matrix ι ι ℂ).trace by
      linear_combination (-(s : ℂ) * (H : Matrix ι ι ℂ).trace) * I_sq, re_ofReal_mul]

/-- **The covectors vanishing on the centre are the traceless Hermitian matrices.** A Hermitian
matrix `H` pairs to zero with the centre `iℝ · 1` of `𝔲(n)` exactly when `tr H = 0`. So under the
trace pairing the dual of `𝔰𝔲(n)` is the space of traceless Hermitian matrices. -/
theorem unitaryTracePairing_mem_dualAnnihilator_center_iff
    (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    unitaryTracePairing ι H ∈ (center ℝ (unitaryLieAlgebra ι)).toSubmodule.dualAnnihilator ↔
      (H : Matrix ι ι ℂ).trace = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h ↦ ?_, fun h X hX ↦ ?_⟩
  · -- Pair with the central element `i · 1`.
    have hI : (((1 : ℝ) : ℂ) * I) • (1 : Matrix ι ι ℂ) ∈ unitaryLieAlgebra ι := by
      simp [mem_unitaryLieAlgebra_iff]
    have h1 := h ⟨_, hI⟩ (mem_center_of_coe_eq_smul_one rfl)
    rw [unitaryTracePairing_apply_of_coe_eq_smul_one H rfl, one_mul] at h1
    -- The trace of the Hermitian matrix `H` is real.
    have hstar : star (H : Matrix ι ι ℂ).trace = (H : Matrix ι ι ℂ).trace := by
      rw [← trace_conjTranspose,
        (H.property : IsSelfAdjoint (H : Matrix ι ι ℂ)).isHermitian.eq]
    exact Complex.ext h1 (conj_eq_iff_im.mp hstar)
  · obtain ⟨s, hs⟩ := mem_center_unitaryLieAlgebra_iff.mp hX
    rw [unitaryTracePairing_apply_of_coe_eq_smul_one H hs, h, zero_re, mul_zero]

/-- **The covectors vanishing on `𝔰𝔲(n)` are the real scalar matrices.** A Hermitian matrix `H`
pairs to zero with every element of the derived algebra `[𝔲(n), 𝔲(n)] = 𝔰𝔲(n)` exactly when
`H = c · 1` for a real number `c`. So the centre `iℝ · 1` of `𝔲(n)`, read through the trace pairing
as the line `ℝ · 1`, is orthogonal to `𝔰𝔲(n)`, and nothing else is. -/
theorem unitaryTracePairing_mem_dualAnnihilator_derivedSeries_iff
    (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    unitaryTracePairing ι H ∈
        (derivedSeries ℝ (unitaryLieAlgebra ι) 1).toSubmodule.dualAnnihilator ↔
      ∃ c : ℝ, (H : Matrix ι ι ℂ) = (c : ℂ) • 1 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ X hX ↦ ?_⟩
  · -- For `X ∈ 𝔲(n)`, `⟨[H, X], Y⟩ = ⟨H, [X, Y]⟩ = 0` for every `Y`, so `[H, X] = 0`.
    have hH : (H : Matrix ι ι ℂ)ᴴ = H :=
      (H.property : IsSelfAdjoint (H : Matrix ι ι ℂ)).isHermitian.eq
    have hcomm (X : unitaryLieAlgebra ι) : (H : Matrix ι ι ℂ) * X = X * H := by
      -- `[H, X]` is Hermitian, since `Xᴴ = -X`.
      have hK : IsSelfAdjoint ((H : Matrix ι ι ℂ) * X - X * H) := by
        simp only [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_mul, hH,
          conjTranspose_coe_unitaryLieAlgebra, Matrix.neg_mul, Matrix.mul_neg]
        abel
      let K : selfAdjoint.submodule ℝ (Matrix ι ι ℂ) := ⟨_, hK⟩
      have hK0 : unitaryTracePairing ι K = 0 := by
        ext Y
        have hY := h ⁅X, Y⁆ (lie_mem_derivedSeries_one X Y)
        rw [unitaryTracePairing_apply] at hY
        simp only [LieSubalgebra.coe_bracket, Ring.lie_def] at hY
        rw [LinearMap.zero_apply, unitaryTracePairing_apply, ← hY]
        -- `tr((H X - X H) Y) = tr(H (X Y - Y X))`, by cyclicity of the trace.
        congr 2
        simp only [K, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.mul_assoc]
        rw [trace_mul_comm (X : Matrix ι ι ℂ), Matrix.mul_assoc]
      exact sub_eq_zero.mp
        (congrArg Subtype.val ((map_eq_zero_iff _ unitaryTracePairing_injective).mp hK0))
    -- So `i H` is central in `𝔲(n)`, hence `i H = i c · 1` for a real `c`.
    have hiH : (unitaryLieAlgebraEquivSelfAdjoint ι).symm H ∈ center ℝ (unitaryLieAlgebra ι) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro Y
      ext1
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, hcomm Y]
    obtain ⟨c, hc⟩ := mem_center_unitaryLieAlgebra_iff.mp hiH
    rw [coe_unitaryLieAlgebraEquivSelfAdjoint_symm_apply] at hc
    refine ⟨c, (smul_right_inj I_ne_zero).mp ?_⟩
    rw [hc, smul_smul, mul_comm]
  · rw [unitaryTracePairing_apply, hc, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      (mem_derivedSeries_one_unitaryLieAlgebra_iff).mp hX, smul_zero, mul_zero, zero_re]

end TauCeti
