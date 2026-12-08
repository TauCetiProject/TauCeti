/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.JetInverse
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Gram
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeightVector
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Denominator

/-!
# Integrality of the branching product with a small denominator

For the branching from `GL_{N+1}` to `GL_N × GL_1`, the columns of a Young diagram that lose a box
to the new row, each shortened by that box, form a diagram `γ`, and the columns that keep their box
form a diagram `κ`. Expanding the branching vector along the new row leaves, in the `N × n` matrix
of variables, the product of the highest-weight bideterminant of `γ` with its rows permuted and the
highest-weight bideterminant of `κ`. This polynomial lies in the dual Weyl module of `ν`, where
`ν.rowLen = γ.rowLen + κ.rowLen`, so the hook number of `ν` times it is the Gram polynomial of an
integral vector. This file shows that a possibly smaller multiplier suffices: the hook number of
the diagram formed by the columns of `ν` of height at least `q`, as soon as every column of `κ` has
height at least `q` and the permutation `σ` of the rows satisfies `a ≤ σ a + 1` for every row `a`.
The columns of height below `q` then do not count in the bound `(L ^ L) ^ 3`.

## Main results

* `TauCeti.DualWeylModule.exists_gramPoly_eq_hookNumber_smul_mvPolynomialMulLeft_mul`: for a
  splitting `ν = β + α`, `γ = β + γ'` satisfying a weight inequality, the hook number of `α`
  times the product is the Gram polynomial of an integral vector.
* `TauCeti.DualWeylModule.exists_gramPoly_eq_smul_mvPolynomialMulLeft_mul`: if every column of
  `κ` has height at least `q` and the permutation satisfies `a ≤ σ a + 1`, some
  integer `0 < c ≤ (L ^ L) ^ 3`, where `L` bounds the number of cells of `ν` in its columns of
  height at least `q`, makes `c` times the product the Gram polynomial of an integral vector.

## Provenance

Ported from `New.GL.exists_smul_weylKernel_mul_weylKernel_eq_toPoly` and
`New.GL.exists_smul_weylKernel_mul_eq_toPoly` (with the auxiliary
`New.GL.exists_hookNumber_smul_eq_of_comulMatrix_mulVec_eq`, `New.GL.exists_add_eq_of_add_eq` and
`New.GL.diagramWeight_add_le_of_ne_zero`) in `src/Lib/GLn/Branching/NormBound.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis,
Apache 2.0) at commit `bc0e48a9c6`, which descends from `grh-lean`
(https://github.com/lsernau/grh-lean). There the statements are over products of general linear
groups in the multi-coloured model; here they are stated for one `GL_N` in the semistandard
tableau model, with the short and long columns split by `YoungDiagram.ofRowLensFin`.
-/

public section

open Matrix Finset

namespace TauCeti

namespace DualWeylModule

variable {N n : ℕ}

/-- The hook number of `ν = γ + κ` times the product of the Gram polynomials of the permuted
highest-weight vector of `γ` and of the highest-weight vector of `κ` is the Gram polynomial of an
integral vector `ζ`, and `ζ` has weight `a ↦ γ.rowLen (σ a) + κ.rowLen a`. -/
private theorem exists_gramPoly_eq_hookNumber_smul_gramPoly_mul {γ κ ν : YoungDiagram}
    [DecidableEq (BoundedSSYT N γ)] [DecidableEq (BoundedSSYT N κ)]
    (hγκ : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i) (hνN : ν.colLen 0 ≤ N)
    (hνn : ν.colLen 0 ≤ n) (hγN : γ.colLen 0 ≤ N) (hγn : γ.colLen 0 ≤ n) (hκN : κ.colLen 0 ≤ N)
    (hκn : κ.colLen 0 ≤ n) (σ : Equiv.Perm (Fin N)) :
    ∃ ζ : BoundedSSYT N ν → ℤ,
      gramPoly ℤ N ν hνn ζ = hookNumber ℤ ν hνN hνn •
        (gramPoly ℤ N γ hγn (schurMatrix γ (σ.permMatrix ℤ) *ᵥ
            Pi.single (BoundedSSYT.highestWeight γ hγN) 1) *
          gramPoly ℤ N κ hκn (Pi.single (BoundedSSYT.highestWeight κ hκN) 1)) ∧
      ∀ x : Fin N → ℤ, schurMatrix ν (diagonal x) *ᵥ ζ =
        (∏ a, x a ^ (γ.rowLen (σ a) + κ.rowLen a)) • ζ := by
  classical
  -- The highest-weight basis vectors are weight vectors.
  have hhw (μ : YoungDiagram) [DecidableEq (BoundedSSYT N μ)] (hN : μ.colLen 0 ≤ N)
      (x : Fin N → ℤ) : schurMatrix μ (diagonal x) *ᵥ Pi.single (BoundedSSYT.highestWeight μ hN) 1 =
        (∏ a, x a ^ μ.rowLen a) • Pi.single (BoundedSSYT.highestWeight μ hN) 1 := by
    simpa using schurMatrix_mulVec_evalVector_one_of_blockTriangular (R := ℤ) (μ := μ) hN
      (Matrix.blockTriangular_diagonal x)
  set eγ : BoundedSSYT N γ → ℤ :=
    schurMatrix γ (σ.permMatrix ℤ) *ᵥ Pi.single (BoundedSSYT.highestWeight γ hγN) 1
  set eκ : BoundedSSYT N κ → ℤ := Pi.single (BoundedSSYT.highestWeight κ hκN) 1
  -- The product lies in the dual Weyl module of `ν`, so the hook number of `ν` makes it integral.
  have hmem : gramPoly ℤ N γ hγn eγ * gramPoly ℤ N κ hκn eκ ∈
      dualWeylModule ℤ N fun s : Fin n ↦ ν.rowLen s := by
    have := SetLike.mul_mem_graded (gramPoly_mem_dualWeylModule hγn eγ)
      (gramPoly_mem_dualWeylModule (N := N) hκn eκ)
    convert this using 2
    funext s
    simp [hγκ]
  obtain ⟨ζ, hζ⟩ := exists_sum_gramMatrix_mulVec_smul_bideterminant_eq_smul
    (gramMatrix_mul_jetPairingMatrix hνN hνn) hνn hmem
  rw [← gramPoly_apply] at hζ
  refine ⟨ζ, hζ, fun x ↦ (schurMatrix_mulVec_eq_smul_iff_gramPoly hνn (diagonal x) ζ _).mpr ?_⟩
  -- `ζ` is a weight vector since both factors are.
  have hwt : schurMatrix γ (diagonal x) *ᵥ eγ = (∏ a, x a ^ γ.rowLen (σ a)) • eγ :=
    schurMatrix_diagonal_mulVec_schurMatrix_permMatrix_mulVec (hhw γ hγN) σ x
  rw [hζ, map_smul, map_mul, ← gramPoly_schurMatrix_mulVec, ← gramPoly_schurMatrix_mulVec,
    hwt, hhw κ hκN, map_smul, map_smul, smul_mul_smul_comm, smul_comm]
  simp only [pow_add, Finset.prod_mul_distrib, eκ]

/-- Cancelling the factor of `β`. Let `ν = β + α` and `γ = β + γ'`, and write `e_μ` for the image
of the highest-weight basis vector of `μ` under the Schur matrix of `σ.permMatrix`. If the Gram
polynomial of `ζ` is the hook number of `ν` times `P_γ(e_γ) * G` and the multiplication matrix sends
`ζ` to the pure tensor of `e_β` and `b`, then the Gram polynomial of `b` is the hook number of `ν`
times `P_{γ'}(e_{γ'}) * G`. -/
private theorem gramPoly_eq_hookNumber_smul_of_mulMatrix_mulVec_eq {β α γ γ' ν : YoungDiagram}
    [DecidableEq (BoundedSSYT N β)] [DecidableEq (BoundedSSYT N γ)]
    [DecidableEq (BoundedSSYT N γ')] (hν : ∀ i, ν.rowLen i = β.rowLen i + α.rowLen i)
    (hγ : ∀ i, γ.rowLen i = β.rowLen i + γ'.rowLen i) (hνN : ν.colLen 0 ≤ N)
    (hνn : ν.colLen 0 ≤ n) (hγN : γ.colLen 0 ≤ N) (hγn : γ.colLen 0 ≤ n) (hβN : β.colLen 0 ≤ N)
    (hαn : α.colLen 0 ≤ n) (hγ'N : γ'.colLen 0 ≤ N) (hγ'n : γ'.colLen 0 ≤ n)
    (σ : Equiv.Perm (Fin N)) {G : MvPolynomial (Fin N × Fin n) ℤ} {ζ : BoundedSSYT N ν → ℤ}
    {b : BoundedSSYT N α → ℤ}
    (hζ : gramPoly ℤ N ν hνn ζ = hookNumber ℤ ν hνN hνn •
      (gramPoly ℤ N γ hγn (schurMatrix γ (σ.permMatrix ℤ) *ᵥ
        Pi.single (BoundedSSYT.highestWeight γ hγN) 1) * G))
    (hb : mulMatrix ℤ N hν *ᵥ ζ = fun p ↦ (schurMatrix β (σ.permMatrix ℤ) *ᵥ
      Pi.single (BoundedSSYT.highestWeight β hβN) 1) p.1 * b p.2) :
    gramPoly ℤ N α hαn b = hookNumber ℤ ν hνN hνn •
      (gramPoly ℤ N γ' hγ'n (schurMatrix γ' (σ.permMatrix ℤ) *ᵥ
        Pi.single (BoundedSSYT.highestWeight γ' hγ'N) 1) * G) := by
  have hβn := (YoungDiagram.colLen_le_of_rowLen_eq_add_left hν 0).trans hνn
  have hsplit := gramPoly_eq_mul_of_mulMatrix_mulVec_eq hγ hγn
    (mulMatrix_mulVec_schurMatrix_mulVec_single_highestWeight hγ hγN (σ.permMatrix ℤ))
  -- The factor of `β` is nonzero, since the Schur matrix of `σ⁻¹` moves it back.
  have he_ne : schurMatrix β (σ.permMatrix ℤ) *ᵥ
      Pi.single (BoundedSSYT.highestWeight β hβN) (1 : ℤ) ≠ 0 := fun h0 ↦ by
    have h := schurMatrix_permMatrix_inv_mulVec_schurMatrix_permMatrix_mulVec σ
      (Pi.single (BoundedSSYT.highestWeight β hβN) (1 : ℤ))
    rw [h0, mulVec_zero] at h
    simpa using congrFun h (BoundedSSYT.highestWeight β hβN)
  have hK : gramPoly ℤ N β hβn (schurMatrix β (σ.permMatrix ℤ) *ᵥ
      Pi.single (BoundedSSYT.highestWeight β hβN) 1) ≠ 0 := fun h0 ↦
    he_ne (gramPoly_injective hβn (h0.trans (map_zero _).symm))
  refine mul_left_cancel₀ hK ?_
  rw [← gramPoly_eq_mul_of_mulMatrix_mulVec_eq hν hνn hb, hζ, hsplit, mul_smul_comm, mul_assoc]

/-- Clearing the denominator through the multiplication matrix. Let `ν = β + α`. If the Gram
polynomial of `ζ` is the hook number of `ν` times `F`, the multiplication matrix sends `ζ` to the
pure tensor of `u` and `b`, and the Gram polynomial of `b` is the hook number of `ν` times a
polynomial, then the hook number of `α` times `F` is the Gram polynomial of an integral vector. -/
private theorem exists_gramPoly_eq_hookNumber_smul_of_mulMatrix_mulVec_eq {β α ν : YoungDiagram}
    (hν : ∀ i, ν.rowLen i = β.rowLen i + α.rowLen i) (hνN : ν.colLen 0 ≤ N)
    (hνn : ν.colLen 0 ≤ n) (hαN : α.colLen 0 ≤ N) (hαn : α.colLen 0 ≤ n)
    {F H : MvPolynomial (Fin N × Fin n) ℤ} {ζ : BoundedSSYT N ν → ℤ} {u : BoundedSSYT N β → ℤ}
    {b : BoundedSSYT N α → ℤ} (hζ : gramPoly ℤ N ν hνn ζ = hookNumber ℤ ν hνN hνn • F)
    (hb : mulMatrix ℤ N hν *ᵥ ζ = fun p ↦ u p.1 * b p.2)
    (hbH : gramPoly ℤ N α hαn b = hookNumber ℤ ν hνN hνn • H) :
    ∃ η : BoundedSSYT N ν → ℤ, gramPoly ℤ N ν hνn η = hookNumber ℤ α hαN hαn • F := by
  classical
  -- Pairing with the basis: the hook number of `α` times `b` is the hook number of `ν` times an
  -- integral vector `a₀`.
  set a₀ : BoundedSSYT N α → ℤ := fun U ↦ MvPolynomial.jetPairing H
    (bideterminant ℤ α hαn (ssytFilling U) : MvPowerSeries (Fin N × Fin n) ℤ)
  have hcoef : hookNumber ℤ α hαN hαn • b = hookNumber ℤ ν hνN hνn • a₀ := by
    funext U
    have := jetPairing_gramPoly_bideterminant hαN hαn b U
    rw [hbH, map_smul, LinearMap.smul_apply] at this
    simpa [a₀, smul_eq_mul] using this.symm
  -- A left inverse of the multiplication matrix recovers an integral vector.
  obtain ⟨L, hL⟩ := exists_mul_mulMatrix_eq_one (R := ℤ) (N := N) hν
  refine ⟨L *ᵥ fun p ↦ u p.1 * a₀ p.2, ?_⟩
  have hkey : hookNumber ℤ ν hνN hνn • (L *ᵥ fun p ↦ u p.1 * a₀ p.2) =
      hookNumber ℤ α hαN hαn • ζ := by
    rw [← mulVec_smul, ← one_mulVec ζ, ← hL, ← mulVec_mulVec, hb, ← mulVec_smul]
    congr 1
    funext p
    have hp := congrFun hcoef p.2
    simp only [Pi.smul_apply, smul_eq_mul] at hp ⊢
    linear_combination (-(u p.1)) * hp
  refine smul_right_injective _ (hookNumber_ne_zero (R := ℤ) hνN hνn) ?_
  -- Beta-reduce the goal `(c • ·) a = (c • ·) b` given by `smul_right_injective`.
  dsimp only
  rw [← map_smul, hkey, map_smul, hζ, smul_comm]

/-- **Integrality of a product of two extremal bideterminants, with a small denominator.** Let
`ν = β + α = γ + κ` and `γ = β + γ'` (as sums of row lengths), let `σ` be a permutation of the
`N` rows, and suppose that every letter `a` with `β.rowLen (σ a) ≠ 0` satisfies
`β.rowLen (σ a) + α.rowLen 0 ≤ γ.rowLen (σ a) + κ.rowLen a`. Then the hook number of `α` times
the product of the highest-weight bideterminant of `γ` with rows permuted by `σ` and the
highest-weight bideterminant of `κ` is the Gram polynomial of an integral vector for `ν`. -/
theorem exists_gramPoly_eq_hookNumber_smul_mvPolynomialMulLeft_mul
    {β α γ γ' κ ν : YoungDiagram}
    (hν : ∀ i, ν.rowLen i = β.rowLen i + α.rowLen i)
    (hγ : ∀ i, γ.rowLen i = β.rowLen i + γ'.rowLen i)
    (hγκ : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i)
    (hνN : ν.colLen 0 ≤ N) (hνn : ν.colLen 0 ≤ n) (σ : Equiv.Perm (Fin N))
    (hw : ∀ a, β.rowLen (σ a) ≠ 0 → β.rowLen (σ a) + α.rowLen 0 ≤ γ.rowLen (σ a) + κ.rowLen a) :
    ∃ η : BoundedSSYT N ν → ℤ, gramPoly ℤ N ν hνn η =
      hookNumber ℤ α ((YoungDiagram.colLen_le_of_rowLen_eq_add_right hν 0).trans hνN)
          ((YoungDiagram.colLen_le_of_rowLen_eq_add_right hν 0).trans hνn) •
        (mvPolynomialMulLeft (σ.permMatrix ℤ)ᵀ (bideterminant ℤ γ
            ((YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn)
            (ssytFilling (BoundedSSYT.highestWeight γ
              ((YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνN)))) *
          bideterminant ℤ κ ((YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn)
            (ssytFilling (BoundedSSYT.highestWeight κ
              ((YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνN)))) := by
  classical
  have hβN := (YoungDiagram.colLen_le_of_rowLen_eq_add_left hν 0).trans hνN
  have hαN := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hν 0).trans hνN
  have hαn := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hν 0).trans hνn
  have hγN := (YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνN
  have hγn := (YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn
  have hκN := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνN
  have hκn := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn
  have hγ'N := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hγ 0).trans hγN
  have hγ'n := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hγ 0).trans hγn
  obtain ⟨ζ, hζ, hζw⟩ :=
    exists_gramPoly_eq_hookNumber_smul_gramPoly_mul hγκ hνN hνn hγN hγn hκN hκn σ
  -- The multiplication matrix splits off the permuted highest-weight vector of `β`.
  obtain ⟨b, hb⟩ := exists_mulMatrix_mulVec_eq_schurMatrix_permMatrix_mulVec_single hν hβN σ hζw hw
  simpa only [gramPoly_schurMatrix_mulVec, gramPoly_single_highestWeight] using
    exists_gramPoly_eq_hookNumber_smul_of_mulMatrix_mulVec_eq hν hνN hνn hαN hαn hζ hb
      (gramPoly_eq_hookNumber_smul_of_mulMatrix_mulVec_eq hν hγ hνN hνn hγN hγn hβN hαn hγ'N
        hγ'n σ hζ hb)

/-- Splitting off the long columns. With `A = ν.rowLen (q - 1)`, the first `A` columns of `ν`, which
are its columns of height at least `q`, form a diagram `α`, its other columns form `β`, and the
columns of `γ` of height at least `q` form `γ'`. If every column of `κ` has height at least `q` and
`a ≤ σ a + 1` for every row `a`, these satisfy the hypotheses of
`exists_gramPoly_eq_hookNumber_smul_mvPolynomialMulLeft_mul`. -/
private theorem exists_rowLen_eq_add_of_le_add_one {γ κ ν : YoungDiagram}
    (hγκ : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i) (hνN : ν.colLen 0 ≤ N) {q : ℕ}
    (hq : ∀ i < q, κ.rowLen i = κ.rowLen 0) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ a : Fin N, (a : ℕ) ≤ σ a + 1) :
    ∃ β α γ' : YoungDiagram, (∀ i, ν.rowLen i = β.rowLen i + α.rowLen i) ∧
      (∀ i, γ.rowLen i = β.rowLen i + γ'.rowLen i) ∧
      (∀ a : Fin N, β.rowLen (σ a) ≠ 0 →
        β.rowLen (σ a) + α.rowLen 0 ≤ γ.rowLen (σ a) + κ.rowLen a) ∧
      ∀ i, α.rowLen i = min (ν.rowLen i) (ν.rowLen (q - 1)) := by
  have hγN := (YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνN
  have hrow {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N) {i : ℕ} (hi : N ≤ i) : μ.rowLen i = 0 :=
    YoungDiagram.rowLen_eq_zero_iff.mpr (hμ.trans hi)
  -- The rows of `ofRowLensFin` of the restriction of `g` are given by `g` if `g` vanishes past `N`.
  have hrowLen {g : ℕ → ℕ} (hg : Antitone fun i : Fin N ↦ g i) (hg0 : ∀ i, N ≤ i → g i = 0)
      (i : ℕ) : (YoungDiagram.ofRowLensFin _ hg).rowLen i = g i := by
    by_cases hi : i < N
    · exact YoungDiagram.rowLen_ofRowLensFin _ hg ⟨i, hi⟩
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hg (not_lt.mp hi), hg0 i (not_lt.mp hi)]
  set A := ν.rowLen (q - 1)
  set A' := γ.rowLen (q - 1)
  let α := YoungDiagram.ofRowLensFin (fun i : Fin N ↦ min (ν.rowLen i) A)
    fun i j hij ↦ min_le_min_right _ (ν.rowLen_anti _ _ hij)
  let β := YoungDiagram.ofRowLensFin (fun i : Fin N ↦ ν.rowLen i - A)
    fun i j hij ↦ Nat.sub_le_sub_right (ν.rowLen_anti _ _ hij) _
  let γ' := YoungDiagram.ofRowLensFin (fun i : Fin N ↦ min (γ.rowLen i) A')
    fun i j hij ↦ min_le_min_right _ (γ.rowLen_anti _ _ hij)
  have hα (i : ℕ) : α.rowLen i = min (ν.rowLen i) A :=
    hrowLen (g := fun i ↦ min (ν.rowLen i) A) _ (fun i hi ↦ by simp [hrow hνN hi]) i
  have hβ (i : ℕ) : β.rowLen i = ν.rowLen i - A :=
    hrowLen (g := fun i ↦ ν.rowLen i - A) _ (fun i hi ↦ by simp [hrow hνN hi]) i
  have hγ' (i : ℕ) : γ'.rowLen i = min (γ.rowLen i) A' :=
    hrowLen (g := fun i ↦ min (γ.rowLen i) A') _ (fun i hi ↦ by simp [hrow hγN hi]) i
  have hκA : κ.rowLen (q - 1) = κ.rowLen 0 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [Nat.zero_sub]
    · exact hq _ (Nat.sub_lt hq0 one_pos)
  refine ⟨β, α, γ', fun i ↦ by rw [hα, hβ]; omega, fun i ↦ ?_, fun a ha ↦ ?_, hα⟩
  · rw [hβ, hγ', hγκ]
    by_cases hi : i < q
    · have h1 := γ.rowLen_anti i (q - 1) (by omega)
      have h2 := hγκ (q - 1)
      have h3 := hq i hi
      omega
    · have h1 := γ.rowLen_anti (q - 1) i (by omega)
      have h2 := ν.rowLen_anti (q - 1) i (by omega)
      have h3 := hγκ i
      omega
  · rw [hβ] at ha ⊢
    rw [hα]
    -- A nonzero row of `β` lies above row `q - 1`, so the rows `σ a` and `a` lie above row `q`.
    have hlt : (σ a : ℕ) < q - 1 := by
      by_contra hle
      exact ha (Nat.sub_eq_zero_of_le (ν.rowLen_anti _ _ (not_lt.mp hle)))
    have h1 := hq a (by have := hσ a; omega)
    have h2 := hq (σ a) (by omega)
    have h3 := hγκ (σ a)
    have h4 := ν.rowLen_anti 0 (q - 1) (Nat.zero_le _)
    omega

/-- **Integrality of the shifted branching product with a denominator that ignores short
columns.** Let `ν = γ + κ` (as sums of row lengths) have at most `N` rows, let every nonempty
column of `κ` have height at least `q`, and let `σ` be a permutation of the rows with
`a ≤ σ a + 1` for every row `a`. Then some integer `0 < c` satisfies
`c ≤ (L ^ L) ^ 3` whenever the columns of `ν` of height at least `q` have at most `L` cells, and
`c` times the product of the highest-weight bideterminant of `γ` with rows permuted by `σ` and the
highest-weight bideterminant of `κ` is the Gram polynomial of an integral vector for `ν`. -/
theorem exists_gramPoly_eq_smul_mvPolynomialMulLeft_mul {γ κ ν : YoungDiagram}
    (hγκ : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i)
    (hνN : ν.colLen 0 ≤ N) (hνn : ν.colLen 0 ≤ n) {q : ℕ}
    (hq : ∀ i < q, κ.rowLen i = κ.rowLen 0) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ a : Fin N, (a : ℕ) ≤ σ a + 1) :
    ∃ c : ℤ, 0 < c ∧
      (∀ L : ℕ, (ν.cells.filter fun x ↦ q ≤ ν.colLen x.2).card ≤ L → c ≤ ((L : ℤ) ^ L) ^ 3) ∧
      ∃ η : BoundedSSYT N ν → ℤ, gramPoly ℤ N ν hνn η =
        c • (mvPolynomialMulLeft (σ.permMatrix ℤ)ᵀ (bideterminant ℤ γ
            ((YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn)
            (ssytFilling (BoundedSSYT.highestWeight γ
              ((YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνN)))) *
          bideterminant ℤ κ ((YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn)
            (ssytFilling (BoundedSSYT.highestWeight κ
              ((YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνN)))) := by
  obtain ⟨β, α, γ', hν, hγ, hw, hα⟩ := exists_rowLen_eq_add_of_le_add_one hγκ hνN hq σ hσ
  obtain ⟨η, hη⟩ := exists_gramPoly_eq_hookNumber_smul_mvPolynomialMulLeft_mul hν hγ hγκ hνN hνn
    σ hw
  have hαN := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hν 0).trans hνN
  have hαn := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hν 0).trans hνn
  set A := ν.rowLen (q - 1)
  -- The cells of `α` are those of `ν` in its first `A` columns, which are the columns of height at
  -- least `q`.
  have hcol : ∀ x ∈ ν.cells, q ≤ ν.colLen x.2 ↔ x.2 < A := fun x hx ↦ by
    have hx' := YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hx)
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
    omega
  have hcard : α.card = (ν.cells.filter fun x ↦ q ≤ ν.colLen x.2).card := by
    rw [α.card_eq_sum_range_rowLen hαN, Finset.filter_congr hcol, ν.card_filter_cells _ hνN]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hα, show (Finset.range (ν.rowLen i)).filter (· < A) = Finset.range (min (ν.rowLen i) A) by
      ext j
      simp [lt_min_iff], Finset.card_range]
  refine ⟨hookNumber ℤ α hαN hαn, ?_, fun L hL ↦ ?_, η, hη⟩
  · rw [hookNumber_def]
    exact jetPairing_bideterminant_highestWeight_pos ℤ α hαN hαn
  · rw [hookNumber_def]
    exact jetPairing_bideterminant_self_le_pow_three ℤ α hαn _ (hcard.trans_le hL)

end DualWeylModule

end TauCeti
