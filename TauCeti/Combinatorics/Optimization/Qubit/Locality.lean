/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.Optimization.Qubit.QAOA
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Locality of QAOA for graph cuts

In the quantum approximate optimization algorithm (QAOA) for `TauCeti.cutSize G` of a simple graph
`G`, each layer propagates operator support by at most one graph step. At depth `p = θ.length`,
`(qaoaUnitary (cutSize G) θ)ᴴ * A * qaoaUnitary (cutSize G) θ` for an operator `A` supported on
`L` is supported on the closed `p`-ball around `L` and depends only on edges with an endpoint at
extended distance strictly less than `p` from `L`.

An operator `A : Matrix (ι → Bool) (ι → Bool) ℂ` is **supported on** `L : Set ι`
(`TauCeti.SupportedOn L A`) when it commutes with `X_w` and `Z_w` for every `w ∉ L`, equivalently
acting as the identity outside `L` (`TauCeti.supportedOn_iff`). Conjugating by the mixing unitary
preserves `SupportedOn L` (`TauCeti.SupportedOn.conj_exp_mixer`), while conjugating by the phase
unitary of a cut weight enlarges the support to the one-step neighborhood of `L`
(`TauCeti.SupportedOn.conj_exp_diagHam_cutWeight`). Specializing to `TauCeti.edgeTerm u v` yields
`TauCeti.qaoaMean_cutSize_edgeTerm_congr`.

## Main definitions

* `TauCeti.cutSize G x`: edges of `G` across `x`; `TauCeti.edgeTerm u v x`: `1` if `x u ≠ x v`,
  else `0`.
* `TauCeti.SupportedOn L A`: support on `L` via commutation with `X_w` and `Z_w` for `w ∉ L`.

## Main results

* `TauCeti.cutSize_eq_sum_edgeFinset`, `TauCeti.qaoaMean_cutSize_eq_sum_edgeFinset`,
  `TauCeti.qaoaMean_edgeTerm_self`, `TauCeti.qaoaMean_edgeTerm_nil_of_ne`,
  `TauCeti.qaoaMean_cutSize_nil`: edge decomposition and depth-zero expectations.
* `TauCeti.supportedOn_iff`, `TauCeti.SupportedOn.commute_diagHam`,
  `TauCeti.conj_exp_mixer_eq_conj_exp_sum`, `TauCeti.SupportedOn.conj_exp_mixer`: entrywise
  support and mixer-conjugation invariance.
* `TauCeti.SupportedOn.conj_exp_diagHam_cutWeight`, `TauCeti.conj_exp_diagHam_cutWeight_congr`,
  `TauCeti.SupportedOn.conj_qaoaUnitary_cutSize`, `TauCeti.conj_qaoaUnitary_cutSize_congr`,
  `TauCeti.qaoaMean_cutSize_congr`, `TauCeti.qaoaMean_cutSize_edgeTerm_congr`: light-cone bound
  and QAOA locality for graph cuts at arbitrary depth.

## References

* E. Farhi, J. Goldstone and S. Gutmann, *A quantum approximate optimization algorithm*,
  arXiv:1411.4028, 2014, Section II, equations (13)–(17).
-/

noncomputable section

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*}

/-! ### Graph cuts and edge terms -/

/-- The **cut size** of a configuration `x : ι → Bool` in a simple graph `G`: the number of edges
of `G` with one endpoint on each side of `x`. -/
def cutSize [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj] (x : ι → Bool) : ℝ :=
  cutWeight (G.adjMatrix ℝ) x

theorem cutSize_def [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj] (x : ι → Bool) :
    cutSize G x = cutWeight (G.adjMatrix ℝ) x := (rfl)

@[simp]
theorem cutSize_bot [Fintype ι] (x : ι → Bool) : cutSize (⊥ : SimpleGraph ι) x = 0 := by
  simp [cutSize_def]

/-- Complementing every bit preserves the cut size of a simple graph. -/
theorem cutSize_not [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj] (x : ι → Bool) :
    cutSize G (fun i ↦ !x i) = cutSize G x := G.isSymm_adjMatrix.cutWeight_not x

/-- `cutSize G x` counts the edges of `G` between `{i | x i = true}` and its complement. -/
theorem cutSize_eq_card_between [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (x : ι → Bool) :
    cutSize G x = ((G.between {i | x i = true} {i | x i = true}ᶜ).edgeFinset.card : ℝ) :=
  G.cutWeight_adjMatrix_eq_card_between x

/-- The **cut indicator** of a pair of vertices `u, v`: `1` when `x u ≠ x v` and `0` otherwise. -/
def edgeTerm (u v : ι) (x : ι → Bool) : ℝ := if x u = x v then 0 else 1

theorem edgeTerm_def (u v : ι) (x : ι → Bool) :
    edgeTerm u v x = if x u = x v then 0 else 1 := (rfl)

@[simp]
theorem edgeTerm_self (u : ι) (x : ι → Bool) : edgeTerm u u x = 0 := by simp [edgeTerm_def]

theorem edgeTerm_comm (u v : ι) (x : ι → Bool) : edgeTerm u v x = edgeTerm v u x := by
  simp [edgeTerm_def, eq_comm]

theorem edgeTerm_not (u v : ι) (x : ι → Bool) :
    edgeTerm u v (fun i ↦ !x i) = edgeTerm u v x := by
  cases x u <;> cases x v <;> simp [edgeTerm_def]

/-- The spin formula `edgeTerm u v x = (1 - spin x u * spin x v) / 2`. -/
theorem edgeTerm_eq_one_sub_spin_mul_div_two (u v : ι) (x : ι → Bool) :
    edgeTerm u v x = (1 - spin x u * spin x v) / 2 := by
  cases hu : x u <;> cases hv : x v <;> simp [edgeTerm_def, hu, hv]

/-- Flipping a bit other than `u` and `v` leaves `edgeTerm u v` unchanged. -/
theorem edgeTerm_bitFlip_of_ne [DecidableEq ι] {u v w : ι} (hu : w ≠ u) (hv : w ≠ v)
    (x : ι → Bool) : edgeTerm u v (bitFlip w x) = edgeTerm u v x := by
  simp [edgeTerm_def, bitFlip_apply_of_ne hu.symm, bitFlip_apply_of_ne hv.symm]

/-- The diagonal Hamiltonian of `edgeTerm u v` is `(1 / 2) • (1 - Z_u Z_v)`. -/
theorem diagHam_edgeTerm [Fintype ι] [DecidableEq ι] (u v : ι) :
    diagHam (edgeTerm u v) = (1 / 2 : ℝ) • (1 - pauliZ u * pauliZ v) := by
  have h : edgeTerm u v =
      (1 / 2 : ℝ) • (1 - (fun x : ι → Bool ↦ spin x u) * fun x ↦ spin x v) := by
    ext x; rw [edgeTerm_eq_one_sub_spin_mul_div_two]; simp [div_eq_inv_mul]
  rw [h, map_smul, map_sub, map_one, map_mul, pauliZ_def, pauliZ_def]

/-- `cutSize G x` is half the sum of `edgeTerm a b x` over all ordered adjacent pairs `(a, b)`. -/
theorem cutSize_eq_half_sum_edgeTerm [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (x : ι → Bool) :
    cutSize G x = (1 / 2 : ℝ) * ∑ a, ∑ b, if G.Adj a b then edgeTerm a b x else 0 := by
  rw [cutSize_def, G.isSymm_adjMatrix.cutWeight_eq_const_sub_ising]
  simp only [ising_def, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, sum_const_zero,
    add_zero, SimpleGraph.adjMatrix_apply, edgeTerm_eq_one_sub_spin_mul_div_two, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring

/-- `cutSize G x` is the sum of `edgeTerm` over the edges of `G`. -/
theorem cutSize_eq_sum_edgeFinset [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (x : ι → Bool) :
    cutSize G x =
      ∑ e ∈ G.edgeFinset, e.lift ⟨fun a b ↦ edgeTerm a b x, fun a b ↦ edgeTerm_comm a b x⟩ := by
  classical
  rw [cutSize_eq_card_between]
  let B := G.between {i | x i = true} {i | x i = true}ᶜ
  have hsub : B.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono G.between_le
  have hterm (e : Sym2 ι) (he : e ∈ G.edgeFinset) :
      e.lift ⟨fun a b ↦ edgeTerm a b x, fun a b ↦ edgeTerm_comm a b x⟩ =
        if e ∈ B.edgeFinset then (1 : ℝ) else 0 := by
    induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp he
      simp only [Sym2.lift_mk, edgeTerm_def, SimpleGraph.mem_edgeFinset, B]
      cases ha : x a <;> cases hb : x b <;> simp [SimpleGraph.between, hab, ha, hb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
    Finset.sum_const, nsmul_eq_mul, mul_one]

theorem qaoaMean_edgeTerm_comm [Fintype ι] [DecidableEq ι] (C : (ι → Bool) → ℝ) (u v : ι)
    (θ : List (ℝ × ℝ)) : qaoaMean C (edgeTerm u v) θ = qaoaMean C (edgeTerm v u) θ :=
  congrArg (qaoaMean C · θ) (funext (edgeTerm_comm u v))

/-- The QAOA expectation of `cutSize G` is the sum of `edgeTerm` expectations over edges. -/
theorem qaoaMean_cutSize_eq_sum_edgeFinset [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (C : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    qaoaMean C (cutSize G) θ = ∑ e ∈ G.edgeFinset,
      e.lift ⟨fun a b ↦ qaoaMean C (edgeTerm a b) θ, fun a b ↦ qaoaMean_edgeTerm_comm C a b θ⟩ := by
  have hcut : cutSize G = ∑ e ∈ G.edgeFinset,
      e.lift ⟨edgeTerm, fun a b ↦ funext (edgeTerm_comm a b)⟩ := by
    ext x; rw [cutSize_eq_sum_edgeFinset, Finset.sum_apply]
    exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ a b => rfl
  rw [hcut, qaoaMean_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ a b => rfl

/-- The expectation of the diagonal edge term `edgeTerm u u` is always `0`. -/
@[simp]
theorem qaoaMean_edgeTerm_self [Fintype ι] [DecidableEq ι] (C : (ι → Bool) → ℝ) (u : ι)
    (θ : List (ℝ × ℝ)) : qaoaMean C (edgeTerm u u) θ = 0 := by simp [qaoaMean_def]

private theorem sum_spin_mul_spin_of_ne [Fintype ι] [DecidableEq ι] {u v : ι} (huv : u ≠ v) :
    ∑ x : ι → Bool, spin x u * spin x v = 0 := by
  have h := star_mixerEigenbasis_dotProduct ({u} : Finset ι) {v}
  simp only [dotProduct, Pi.star_apply, mixerEigenbasis_apply, Finset.prod_singleton,
    Complex.star_def, Complex.conj_ofReal, Finset.singleton_inj, huv, ↓reduceIte] at h
  exact_mod_cast h

/-- At depth `0`, the expectation of `edgeTerm u v` is `1 / 2` for every `u ≠ v`. -/
theorem qaoaMean_edgeTerm_nil_of_ne [Fintype ι] [DecidableEq ι] (C : (ι → Bool) → ℝ) {u v : ι}
    (huv : u ≠ v) : qaoaMean C (edgeTerm u v) [] = 1 / 2 := by
  rw [qaoaMean_nil]
  have hsum : ∑ x : ι → Bool, edgeTerm u v x = (2 : ℝ) ^ Fintype.card ι / 2 := by
    simp only [edgeTerm_eq_one_sub_spin_mul_div_two, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      mul_one, sum_spin_mul_spin_of_ne huv, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum, div_div, mul_comm, ← div_div, div_self (by positivity)]

/-- At depth `0`, the expectation of `cutSize G` is half the number of edges of `G`. -/
theorem qaoaMean_cutSize_nil [Fintype ι] [DecidableEq ι] (C : (ι → Bool) → ℝ) (G : SimpleGraph ι)
    [DecidableRel G.Adj] : qaoaMean C (cutSize G) [] = (G.edgeFinset.card : ℝ) / 2 := by
  rw [qaoaMean_cutSize_eq_sum_edgeFinset]
  have hterm : ∀ e ∈ G.edgeFinset, e.lift ⟨fun a b ↦ qaoaMean C (edgeTerm a b) [],
      fun a b ↦ qaoaMean_edgeTerm_comm C a b []⟩ = (1 / 2 : ℝ) := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b => exact qaoaMean_edgeTerm_nil_of_ne C (G.mem_edgeFinset.mp he).ne
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Operators supported on a set of qubits -/

section Support

variable [Fintype ι] [DecidableEq ι]

/-- An operator on the qubits `ι` is **supported on** `L : Set ι` when it commutes with both
Pauli operators `X_w` and `Z_w` for every `w ∉ L`, equivalently acting as the identity outside `L`.
-/
def SupportedOn (L : Set ι) (A : Matrix (ι → Bool) (ι → Bool) ℂ) : Prop :=
  ∀ w ∉ L, Commute A (pauliX w) ∧ Commute A (pauliZ w)

theorem SupportedOn.commute_pauliX {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn L A) {w : ι} (hw : w ∉ L) : Commute A (pauliX w) := (hA w hw).left

theorem SupportedOn.commute_pauliZ {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn L A) {w : ι} (hw : w ∉ L) : Commute A (pauliZ w) := (hA w hw).right

theorem SupportedOn.mono {L₁ L₂ : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hL : L₁ ⊆ L₂)
    (hA : SupportedOn L₁ A) : SupportedOn L₂ A := fun w hw ↦ hA w (fun h ↦ hw (hL h))

/-- Commuting with `Z_w` means `A x y = 0` whenever `x` and `y` differ at bit `w`. -/
theorem commute_pauliZ_iff (A : Matrix (ι → Bool) (ι → Bool) ℂ) (w : ι) :
    Commute A (pauliZ w) ↔ ∀ x y, x w ≠ y w → A x y = 0 := by
  rw [show Commute A (pauliZ w) ↔ Commute (pauliZ w) A from ⟨Commute.symm, Commute.symm⟩,
    pauliZ_def, diagHam_eq_diagonal, commute_diagonal_iff]
  have h (x y : ι → Bool) : (spin x w : ℂ) ≠ spin y w ↔ x w ≠ y w := by
    cases hx : x w <;> cases hy : y w <;> norm_num [hx, hy]
  simp_rw [h]

/-- Commuting with `X_w` means `A` is invariant under flipping bit `w` in both row and column. -/
theorem commute_pauliX_iff (A : Matrix (ι → Bool) (ι → Bool) ℂ) (w : ι) :
    Commute A (pauliX w) ↔ ∀ x y, A (bitFlip w x) (bitFlip w y) = A x y := by
  rw [Commute, SemiconjBy, pauliX_def, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    bitFlip_symm, ← Matrix.ext_iff]
  simp only [submatrix_apply, id_eq]
  exact ⟨fun h x y ↦ by simpa [bitFlip_bitFlip] using (h x (bitFlip w y)).symm,
    fun h x y ↦ by simpa [bitFlip_bitFlip] using (h x (bitFlip w y)).symm⟩

/-- Entrywise characterization of `SupportedOn L A`. -/
theorem supportedOn_iff (L : Set ι) (A : Matrix (ι → Bool) (ι → Bool) ℂ) :
    SupportedOn L A ↔
      ∀ w ∉ L, (∀ x y, A (bitFlip w x) (bitFlip w y) = A x y) ∧
        (∀ x y, x w ≠ y w → A x y = 0) :=
  forall₂_congr fun w _ ↦ and_congr (commute_pauliX_iff A w) (commute_pauliZ_iff A w)

theorem supportedOn_zero (L : Set ι) : SupportedOn L (0 : Matrix (ι → Bool) (ι → Bool) ℂ) :=
  fun _ _ ↦ ⟨Commute.zero_left _, Commute.zero_left _⟩

theorem supportedOn_one (L : Set ι) : SupportedOn L (1 : Matrix (ι → Bool) (ι → Bool) ℂ) :=
  fun _ _ ↦ ⟨Commute.one_left _, Commute.one_left _⟩

theorem SupportedOn.add {L : Set ι} {A B : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A)
    (hB : SupportedOn L B) : SupportedOn L (A + B) :=
  fun _ hw ↦ ⟨(hA.commute_pauliX hw).add_left (hB.commute_pauliX hw),
    (hA.commute_pauliZ hw).add_left (hB.commute_pauliZ hw)⟩

theorem SupportedOn.sub {L : Set ι} {A B : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A)
    (hB : SupportedOn L B) : SupportedOn L (A - B) :=
  fun _ hw ↦ ⟨(hA.commute_pauliX hw).sub_left (hB.commute_pauliX hw),
    (hA.commute_pauliZ hw).sub_left (hB.commute_pauliZ hw)⟩

theorem SupportedOn.neg {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A) :
    SupportedOn L (-A) :=
  fun _ hw ↦ ⟨(hA.commute_pauliX hw).neg_left, (hA.commute_pauliZ hw).neg_left⟩

theorem SupportedOn.smul {R : Type*} [SMul R (Matrix (ι → Bool) (ι → Bool) ℂ)]
    [IsScalarTower R (Matrix (ι → Bool) (ι → Bool) ℂ) (Matrix (ι → Bool) (ι → Bool) ℂ)]
    [SMulCommClass R (Matrix (ι → Bool) (ι → Bool) ℂ) (Matrix (ι → Bool) (ι → Bool) ℂ)]
    {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A) (c : R) :
    SupportedOn L (c • A) :=
  fun _ hw ↦ ⟨(hA.commute_pauliX hw).smul_left c, (hA.commute_pauliZ hw).smul_left c⟩

theorem SupportedOn.mul {L : Set ι} {A B : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A)
    (hB : SupportedOn L B) : SupportedOn L (A * B) :=
  fun _ hw ↦ ⟨(hA.commute_pauliX hw).mul_left (hB.commute_pauliX hw),
    (hA.commute_pauliZ hw).mul_left (hB.commute_pauliZ hw)⟩

theorem supportedOn_sum {κ : Type*} {L : Set ι} (s : Finset κ)
    {f : κ → Matrix (ι → Bool) (ι → Bool) ℂ} (hf : ∀ k ∈ s, SupportedOn L (f k)) :
    SupportedOn L (∑ k ∈ s, f k) :=
  fun _ hw ↦ ⟨Commute.sum_left _ _ _ fun k hk ↦ (hf k hk).commute_pauliX hw,
    Commute.sum_left _ _ _ fun k hk ↦ (hf k hk).commute_pauliZ hw⟩

theorem SupportedOn.conjTranspose {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn L A) : SupportedOn L Aᴴ := fun w hw ↦
  ⟨(isHermitian_pauliX w).eq ▸ (hA.commute_pauliX hw).star_star,
    (isHermitian_pauliZ w).eq ▸ (hA.commute_pauliZ hw).star_star⟩

/-- The exponential of an operator supported on `L` is supported on `L`. -/
theorem SupportedOn.exp {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A) :
    SupportedOn L (NormedSpace.exp A) :=
  fun _ hw ↦ ⟨(hA.commute_pauliX hw).exp_left, (hA.commute_pauliZ hw).exp_left⟩

theorem supportedOn_pauliX {L : Set ι} {i : ι} (hi : i ∈ L) : SupportedOn L (pauliX i) :=
  fun w hw ↦ ⟨commute_pauliX i w, commute_pauliX_pauliZ (by rintro rfl; exact hw hi)⟩

theorem supportedOn_pauliZ {L : Set ι} {i : ι} (hi : i ∈ L) : SupportedOn L (pauliZ i) :=
  fun w hw ↦ ⟨(commute_pauliX_pauliZ (by rintro rfl; exact hw hi)).symm, commute_pauliZ i w⟩

/-- A diagonal Hamiltonian invariant under flipping bits outside `L` is supported on `L`. -/
theorem supportedOn_diagHam {L : Set ι} {C : (ι → Bool) → ℝ}
    (hC : ∀ w ∉ L, ∀ x, C (bitFlip w x) = C x) : SupportedOn L (diagHam C) := fun w hw ↦
  ⟨by rw [Commute, SemiconjBy, pauliX_mul_diagHam, show C ∘ bitFlip w = C from funext (hC w hw)],
    by rw [pauliZ_def]; exact commute_diagHam C _⟩

/-- `diagHam (edgeTerm u v)` is supported on any set containing both `u` and `v`. -/
theorem supportedOn_diagHam_edgeTerm {L : Set ι} {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    SupportedOn L (diagHam (edgeTerm u v)) :=
  supportedOn_diagHam fun _ hw x ↦
    edgeTerm_bitFlip_of_ne (by rintro rfl; exact hw hu) (by rintro rfl; exact hw hv) x

/-- An operator supported on `L` commutes with `diagHam C` whenever `C` depends only on bits
outside `L`. -/
theorem SupportedOn.commute_diagHam {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn L A) {C : (ι → Bool) → ℝ}
    (hC : ∀ x y, (∀ k ∉ L, x k = y k) → C x = C y) :
    Commute A (diagHam C) := by
  refine Commute.symm ?_
  rw [diagHam_eq_diagonal, commute_diagonal_iff]
  intro x y hne
  by_contra hAxy
  exact hne (congrArg _ (hC x y fun k hk ↦
    by_contra fun hxy ↦ hAxy ((commute_pauliZ_iff A k).mp (hA.commute_pauliZ hk) x y hxy)))

/-- An operator supported on `L` commutes with `exp (z • X_w)` for every `w ∉ L`. -/
theorem SupportedOn.commute_exp_pauliX {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn L A) {w : ι} (hw : w ∉ L) (z : ℂ) :
    Commute A (NormedSpace.exp (z • pauliX w)) :=
  ((hA.commute_pauliX hw).smul_right z).exp_right

/-- An operator supported on `L` commutes with `exp (z • (Z_a * Z_b))` when `a, b ∉ L`. -/
theorem SupportedOn.commute_exp_pauliZ_mul_pauliZ {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn L A) {a b : ι} (ha : a ∉ L) (hb : b ∉ L) (z : ℂ) :
    Commute A (NormedSpace.exp (z • (pauliZ a * pauliZ b))) :=
  (((hA.commute_pauliZ ha).mul_right (hA.commute_pauliZ hb)).smul_right z).exp_right

end Support

/-! ### Light-cone propagation under QAOA layers -/

section WeightSplit

private def weightLocal (w : Matrix ι ι ℝ) (L : Set ι) : Matrix ι ι ℝ :=
  open Classical in Matrix.of fun i j ↦ if i ∈ L ∨ j ∈ L then w i j else 0

private def weightFar (w : Matrix ι ι ℝ) (L : Set ι) : Matrix ι ι ℝ :=
  open Classical in Matrix.of fun i j ↦ if i ∉ L ∧ j ∉ L then w i j else 0

private theorem weightLocal_add_weightFar (w : Matrix ι ι ℝ) (L : Set ι) :
    weightLocal w L + weightFar w L = w := by
  classical
  ext i j; simp only [Matrix.add_apply, weightLocal, weightFar, Matrix.of_apply]
  by_cases hi : i ∈ L <;> by_cases hj : j ∈ L <;> simp [hi, hj]

end WeightSplit

section LightCone

variable [Fintype ι] [DecidableEq ι]

private theorem conj_exp_add_of_commute {H₁ H₂ A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hH₁ : H₁.IsHermitian) (hcomm : Commute H₁ H₂) (hA : Commute A H₁) (t : ℝ) :
    (NormedSpace.exp (-(t * Complex.I) • (H₁ + H₂)))ᴴ * A *
        NormedSpace.exp (-(t * Complex.I) • (H₁ + H₂)) =
      (NormedSpace.exp (-(t * Complex.I) • H₂))ᴴ * A *
        NormedSpace.exp (-(t * Complex.I) • H₂) := by
  set U₁ := NormedSpace.exp (-(t * Complex.I) • H₁)
  set U₂ := NormedSpace.exp (-(t * Complex.I) • H₂)
  rw [smul_add, Matrix.exp_add_of_commute _ _ ((hcomm.smul_left _).smul_right _)]
  have hc : U₁ᴴ * A * U₁ = A :=
    (commute_unitary_iff_star_left_conjugate (hH₁.exp_neg_mul_I_smul_mem_unitary t)).mp
      (hA.smul_right _).exp_right.symm
  calc (U₁ * U₂)ᴴ * A * (U₁ * U₂) = U₂ᴴ * (U₁ᴴ * A * U₁) * U₂ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = U₂ᴴ * A * U₂ := by rw [hc]

/-- Conjugating an operator supported on `L` by the full mixing unitary depends only on `L`. -/
theorem conj_exp_mixer_eq_conj_exp_sum {L : Finset ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn (L : Set ι) A) (β : ℝ) :
    (NormedSpace.exp (-(β * Complex.I) • mixer ι))ᴴ * A *
        NormedSpace.exp (-(β * Complex.I) • mixer ι) =
      (NormedSpace.exp (-(β * Complex.I) • ∑ i ∈ L, pauliX i))ᴴ * A *
        NormedSpace.exp (-(β * Complex.I) • ∑ i ∈ L, pauliX i) := by
  rw [show mixer ι = (∑ i ∈ Lᶜ, pauliX i) + ∑ i ∈ L, pauliX i by
    rw [mixer_def, add_comm]; exact (Finset.sum_add_sum_compl L pauliX).symm]
  exact conj_exp_add_of_commute
    (by simp only [IsHermitian, conjTranspose_sum, (isHermitian_pauliX _).eq])
    (Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ commute_pauliX i j)
    (Commute.sum_right _ _ _ fun i hi ↦ hA.commute_pauliX (Finset.mem_compl.mp hi)) β

/-- Conjugating an operator supported on `L` by the mixing unitary preserves support on `L`. -/
theorem SupportedOn.conj_exp_mixer {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn L A) (β : ℝ) :
    SupportedOn L ((NormedSpace.exp (-(β * Complex.I) • mixer ι))ᴴ * A *
      NormedSpace.exp (-(β * Complex.I) • mixer ι)) := by
  classical
  rw [conj_exp_mixer_eq_conj_exp_sum (L := L.toFinset) (by simpa using hA) β]
  have hU : SupportedOn L (NormedSpace.exp (-(β * Complex.I) • ∑ i ∈ L.toFinset, pauliX i)) :=
    ((supportedOn_sum L.toFinset fun i hi ↦
      supportedOn_pauliX (Set.mem_toFinset.mp hi)).smul _).exp
  exact (hU.conjTranspose.mul hA).mul hU

private theorem commute_diagHam_cutWeight_weightFar (w : Matrix ι ι ℝ) {L : Set ι}
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A) :
    Commute A (diagHam (cutWeight (weightFar w L))) := by
  classical
  refine hA.commute_diagHam fun x y hxy ↦ ?_
  rw [cutWeight_def, cutWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i ∉ L ∧ j ∉ L
  · simp [weightFar, hij, bit_def, hxy i hij.left, hxy j hij.right]
  · simp [weightFar, hij]

private theorem supportedOn_diagHam_cutWeight_weightLocal (w : Matrix ι ι ℝ) (L : Set ι) :
    SupportedOn (L ∪ {b | ∃ a ∈ L, w a b ≠ 0 ∨ w b a ≠ 0})
      (diagHam (cutWeight (weightLocal w L))) := by
  classical
  refine supportedOn_diagHam fun k hk x ↦ ?_
  rw [cutWeight_def, cutWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hkL : k ∉ L := fun h ↦ hk (Or.inl h)
  have hwk : ∀ a ∈ L, w a k = 0 ∧ w k a = 0 := fun a ha ↦ by
    by_contra h
    exact hk (Or.inr ⟨a, ha, not_and_or.mp h⟩)
  by_cases hi : i = k
  · subst hi; simp only [weightLocal, Matrix.of_apply, hkL, false_or]
    split_ifs with hj
    · simp [(hwk j hj).right]
    · simp
  · by_cases hj : j = k
    · subst hj; simp only [weightLocal, Matrix.of_apply, hkL, or_false]
      split_ifs with hiL
      · simp [(hwk i hiL).left]
      · simp
    · simp [bit_def, bitFlip_apply_of_ne hi, bitFlip_apply_of_ne hj]

private theorem conj_exp_diagHam_cutWeight_eq_weightLocal (w : Matrix ι ι ℝ) {L : Set ι}
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A) (γ : ℝ) :
    (NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight w)))ᴴ * A *
        NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight w)) =
      (NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight (weightLocal w L))))ᴴ * A *
        NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight (weightLocal w L))) := by
  rw [show diagHam (cutWeight w) =
      diagHam (cutWeight (weightFar w L)) + diagHam (cutWeight (weightLocal w L)) by
    rw [← map_add, add_comm]; congr 1; ext x
    rw [Pi.add_apply, ← cutWeight_add, weightLocal_add_weightFar]]
  exact conj_exp_add_of_commute (isHermitian_diagHam _) (commute_diagHam _ _)
    (commute_diagHam_cutWeight_weightFar w hA) γ

/-- Conjugating an operator supported on `L` by the phase unitary of a cut weight `w` enlarges its
support at most to `L ∪ {b | ∃ a ∈ L, w a b ≠ 0 ∨ w b a ≠ 0}`. -/
theorem SupportedOn.conj_exp_diagHam_cutWeight (w : Matrix ι ι ℝ) {L : Set ι}
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A) (γ : ℝ) :
    SupportedOn (L ∪ {b | ∃ a ∈ L, w a b ≠ 0 ∨ w b a ≠ 0})
      ((NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight w)))ᴴ * A *
        NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight w))) := by
  rw [conj_exp_diagHam_cutWeight_eq_weightLocal w hA γ]
  have hU := ((supportedOn_diagHam_cutWeight_weightLocal w L).smul (-(γ * Complex.I))).exp
  exact (hU.conjTranspose.mul (hA.mono Set.subset_union_left)).mul hU

/-- If two weight matrices agree on all pairs with an endpoint in `L`, then conjugating an operator
supported on `L` by their phase unitaries gives the same operator. -/
theorem conj_exp_diagHam_cutWeight_congr {w w' : Matrix ι ι ℝ} {L : Set ι}
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A)
    (hww' : ∀ a b, a ∈ L ∨ b ∈ L → w a b = w' a b) (γ : ℝ) :
    (NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight w)))ᴴ * A *
        NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight w)) =
      (NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight w')))ᴴ * A *
        NormedSpace.exp (-(γ * Complex.I) • diagHam (cutWeight w')) := by
  have hloc : weightLocal w L = weightLocal w' L := by
    classical
    ext i j; simp only [weightLocal, Matrix.of_apply]
    split_ifs with hij
    · exact hww' i j hij
    · rfl
  rw [conj_exp_diagHam_cutWeight_eq_weightLocal w hA γ,
    conj_exp_diagHam_cutWeight_eq_weightLocal w' hA γ, hloc]

/-- One QAOA layer for a cut weight `w` enlarges the support of an operator from `L` to
`L ∪ {b | ∃ x ∈ L, w x b ≠ 0 ∨ w b x ≠ 0}`. -/
theorem SupportedOn.conj_qaoaLayer_cutWeight (w : Matrix ι ι ℝ) {L : Set ι}
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A) (a : ℝ × ℝ) :
    SupportedOn (L ∪ {b | ∃ x ∈ L, w x b ≠ 0 ∨ w b x ≠ 0})
      ((qaoaLayer (cutWeight w) a)ᴴ * A * qaoaLayer (cutWeight w) a) := by
  rcases a with ⟨γ, β⟩
  simpa [qaoaLayer_def, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    (hA.conj_exp_mixer β).conj_exp_diagHam_cutWeight w γ

/-- If two weight matrices agree on all pairs with an endpoint in `L`, then one QAOA layer acts
identically by conjugation on every operator supported on `L`. -/
theorem conj_qaoaLayer_cutWeight_congr {w w' : Matrix ι ι ℝ} {L : Set ι}
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A)
    (hww' : ∀ u v, u ∈ L ∨ v ∈ L → w u v = w' u v) (a : ℝ × ℝ) :
    (qaoaLayer (cutWeight w) a)ᴴ * A * qaoaLayer (cutWeight w) a =
      (qaoaLayer (cutWeight w') a)ᴴ * A * qaoaLayer (cutWeight w') a := by
  rcases a with ⟨γ, β⟩
  simpa [qaoaLayer_def, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    conj_exp_diagHam_cutWeight_congr (hA.conj_exp_mixer β) hww' γ

/-- One QAOA layer for `cutSize G` enlarges the support of an operator from `L` to its closed
neighborhood `L ∪ {b | ∃ x ∈ L, G.Adj x b}`. -/
theorem SupportedOn.conj_qaoaLayer_cutSize (G : SimpleGraph ι) [DecidableRel G.Adj] {L : Set ι}
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A) (a : ℝ × ℝ) :
    SupportedOn (L ∪ {b | ∃ x ∈ L, G.Adj x b})
      ((qaoaLayer (cutSize G) a)ᴴ * A * qaoaLayer (cutSize G) a) := by
  refine (hA.conj_qaoaLayer_cutWeight (G.adjMatrix ℝ) a).mono ?_
  rintro b (hbL | ⟨x, hxL, hne | hne⟩)
  · exact Or.inl hbL
  · exact Or.inr ⟨x, hxL, by simpa using hne⟩
  · exact Or.inr ⟨x, hxL, (G.adj_comm x b).mpr (by simpa using hne)⟩

/-- If `G` and `G'` agree on all edges incident to `L`, then one QAOA layer acts identically by
conjugation on every operator supported on `L`. -/
theorem conj_qaoaLayer_cutSize_congr (G : SimpleGraph ι) [DecidableRel G.Adj]
    (G' : SimpleGraph ι) [DecidableRel G'.Adj] {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn L A) (h : ∀ u v, u ∈ L → (G.Adj u v ↔ G'.Adj u v)) (a : ℝ × ℝ) :
    (qaoaLayer (cutSize G) a)ᴴ * A * qaoaLayer (cutSize G) a =
      (qaoaLayer (cutSize G') a)ᴴ * A * qaoaLayer (cutSize G') a :=
  conj_qaoaLayer_cutWeight_congr hA (fun u v huv ↦ huv.elim
    (fun hu ↦ by simp [h u v hu])
    (fun hv ↦ by simp [G.adj_comm u v, G'.adj_comm u v, h v u hv])) a

end LightCone

/-! ### Multi-layer light cone and QAOA locality for cuts -/

private theorem exists_edist_le_one_of_mem_nhd (G : SimpleGraph ι) {L : Set ι} {y : ι}
    (hy : y ∈ L ∪ {b | ∃ x ∈ L, G.Adj x b}) : ∃ x ∈ L, G.edist x y ≤ 1 :=
  hy.elim (fun hyL ↦ ⟨y, hyL, by simp⟩) fun ⟨x, hxL, hxy⟩ ↦
    ⟨x, hxL, by rw [G.edist_eq_one_iff_adj.mpr hxy]⟩

section Locality

variable [Fintype ι] [DecidableEq ι]

private theorem ofReal_qaoaMean_eq_conj (C D : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    (qaoaMean C D θ : ℂ) =
      star (plusState ι) ⬝ᵥ
        ((qaoaUnitary C θ)ᴴ * diagHam D * qaoaUnitary C θ) *ᵥ plusState ι := by
  rw [ofReal_qaoaMean, qaoaState_def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Light-cone bound for QAOA on graph cuts.** After `p = θ.length` layers, conjugating an
operator supported on `L` by `qaoaUnitary (cutSize G) θ` produces an operator supported on the
closed `p`-ball around `L` in `G`. -/
theorem SupportedOn.conj_qaoaUnitary_cutSize (G : SimpleGraph ι) [DecidableRel G.Adj]
    {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : SupportedOn L A) (θ : List (ℝ × ℝ)) :
    SupportedOn {w | ∃ x ∈ L, G.edist x w ≤ θ.length}
      ((qaoaUnitary (cutSize G) θ)ᴴ * A * qaoaUnitary (cutSize G) θ) := by
  induction θ using List.reverseRecOn generalizing L A with
  | nil =>
    simp only [qaoaUnitary_nil, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      List.length_nil, Nat.cast_zero]
    exact hA.mono fun w hw ↦ ⟨w, hw, by simp⟩
  | append_singleton θ a ih =>
    have hstep : SupportedOn {w | ∃ y ∈ L ∪ {b | ∃ x ∈ L, G.Adj x b}, G.edist y w ≤ θ.length}
        ((qaoaUnitary (cutSize G) (θ ++ [a]))ᴴ * A * qaoaUnitary (cutSize G) (θ ++ [a])) := by
      simpa [qaoaUnitary_append, qaoaUnitary_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        using ih (hA.conj_qaoaLayer_cutSize G a)
    refine hstep.mono ?_; rintro w ⟨y, hy, hyw⟩
    obtain ⟨x, hxL, hxy⟩ := exists_edist_le_one_of_mem_nhd G hy
    exact ⟨x, hxL, (G.edist_triangle.trans (add_le_add hxy hyw)).trans_eq (by simp [add_comm])⟩

/-- **Heisenberg-picture locality for QAOA on graph cuts.** If `G` and `G'` agree on every pair
`(a, b)` with `a` at extended distance strictly less than `θ.length` from `L` in `G`, then
conjugating any operator supported on `L` by `qaoaUnitary (cutSize G) θ` and by
`qaoaUnitary (cutSize G') θ` produces the same operator. -/
theorem conj_qaoaUnitary_cutSize_congr (G : SimpleGraph ι) [DecidableRel G.Adj]
    (G' : SimpleGraph ι) [DecidableRel G'.Adj] {L : Set ι} {A : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hA : SupportedOn L A) (θ : List (ℝ × ℝ))
    (hG : ∀ a b, (∃ x ∈ L, G.edist x a < θ.length) → (G.Adj a b ↔ G'.Adj a b)) :
    (qaoaUnitary (cutSize G) θ)ᴴ * A * qaoaUnitary (cutSize G) θ =
      (qaoaUnitary (cutSize G') θ)ᴴ * A * qaoaUnitary (cutSize G') θ := by
  induction θ using List.reverseRecOn generalizing L A with
  | nil => simp
  | append_singleton θ p ih =>
    have hG_nhd : ∀ a b, (∃ y ∈ L ∪ {c | ∃ x ∈ L, G.Adj x c}, G.edist y a < θ.length) →
        (G.Adj a b ↔ G'.Adj a b) := by
      rintro a b ⟨y, hy, hya⟩
      obtain ⟨x, hxL, hxy⟩ := exists_edist_le_one_of_mem_nhd G hy
      refine hG a b ⟨x, hxL, (G.edist_triangle.trans (add_le_add hxy le_rfl)).trans_lt ?_⟩
      calc (1 : ℕ∞) + G.edist y a < 1 + (θ.length : ℕ∞) :=
            WithTop.add_lt_add_left (ENat.natCast_ne_top 1) hya
        _ = ((θ ++ [p]).length : ℕ∞) := by simp [add_comm]
    have hstep := (ih (hA.conj_qaoaLayer_cutSize G p) hG_nhd).trans
      (by rw [conj_qaoaLayer_cutSize_congr G G' hA (fun a b ha ↦ hG a b ⟨a, ha, by simp⟩) p])
    simpa [qaoaUnitary_append, qaoaUnitary_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      using hstep

/-- **Locality for general local observables in cut-size QAOA.** If `D` depends only on `L` and
`G, G'` agree on all pairs incident to vertices within extended distance `< θ.length` of `L` in
`G`, then `D` has the same QAOA expectation in `G` and in `G'`. -/
theorem qaoaMean_cutSize_congr (G : SimpleGraph ι) [DecidableRel G.Adj] (G' : SimpleGraph ι)
    [DecidableRel G'.Adj] {L : Set ι} {D : (ι → Bool) → ℝ}
    (hD : ∀ w ∉ L, ∀ x, D (bitFlip w x) = D x) (θ : List (ℝ × ℝ))
    (h : ∀ a b, (∃ x ∈ L, G.edist x a < θ.length) → (G.Adj a b ↔ G'.Adj a b)) :
    qaoaMean (cutSize G) D θ = qaoaMean (cutSize G') D θ := by
  apply Complex.ofReal_injective
  rw [ofReal_qaoaMean_eq_conj, ofReal_qaoaMean_eq_conj,
    conj_qaoaUnitary_cutSize_congr G G' (supportedOn_diagHam hD) θ h]

/-- **QAOA locality for graph cuts.** At depth `p = θ.length`, the expectation of `edgeTerm u v`
depends only on the edges incident to a vertex at extended distance strictly less than `p` from `u`
or from `v`. -/
theorem qaoaMean_cutSize_edgeTerm_congr (G : SimpleGraph ι) [DecidableRel G.Adj]
    (G' : SimpleGraph ι) [DecidableRel G'.Adj] (u v : ι) (θ : List (ℝ × ℝ))
    (h : ∀ a b, (G.edist u a < θ.length ∨ G.edist v a < θ.length) → (G.Adj a b ↔ G'.Adj a b)) :
    qaoaMean (cutSize G) (edgeTerm u v) θ = qaoaMean (cutSize G') (edgeTerm u v) θ := by
  refine qaoaMean_cutSize_congr G G' (L := {u, v})
    (fun _ hw x ↦ edgeTerm_bitFlip_of_ne
      (by rintro rfl; exact hw (by simp)) (by rintro rfl; exact hw (by simp)) x) θ ?_
  rintro a b ⟨_, rfl | rfl, hxa⟩
  · exact h a b (Or.inl hxa)
  · exact h a b (Or.inr hxa)

end Locality

/-! ### Concrete checks and sharpness examples -/

section Examples

/-- Depth `0` gives `1 / 2` for distinct vertices and `0` on the diagonal. -/
example (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] :
    qaoaMean (cutSize G) (edgeTerm 0 1) [] = 1 / 2 ∧
      qaoaMean (cutSize G) (edgeTerm 0 0) [] = 0 :=
  ⟨qaoaMean_edgeTerm_nil_of_ne (cutSize G) (by decide),
    qaoaMean_edgeTerm_self (cutSize G) 0 []⟩

/-- Path `0 - 1 - 2` with an isolated fourth vertex `3`. -/
private def path4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

/-- `path4Graph` plus the far edge `0 - 3` (both endpoints at distance `≥ 1` from `{1, 2}`). -/
private def path4AddFarGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3)

/-- `path4Graph` plus the near edge `1 - 3` (endpoint `1` at distance `0 < 1` from `1`). -/
private def path4AddNearGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3)

private instance : DecidableRel path4Graph.Adj := fun _ _ ↦ by unfold path4Graph; infer_instance
private instance : DecidableRel path4AddFarGraph.Adj := fun _ _ ↦ by
  unfold path4AddFarGraph; infer_instance
private instance : DecidableRel path4AddNearGraph.Adj := fun _ _ ↦ by
  unfold path4AddNearGraph; infer_instance

/-- At depth `1`, adding the far edge `0 - 3` does not change the expectation of `edgeTerm 1 2`. -/
example (γ β : ℝ) :
    qaoaMean (cutSize path4Graph) (edgeTerm 1 2) [(γ, β)] =
      qaoaMean (cutSize path4AddFarGraph) (edgeTerm 1 2) [(γ, β)] := by
  refine qaoaMean_cutSize_edgeTerm_congr path4Graph path4AddFarGraph 1 2 [(γ, β)] fun a b h ↦ ?_
  simp only [List.length_singleton, Nat.cast_one] at h
  rcases h with h | h <;>
    rw [← path4Graph.edist_eq_zero_iff.mp (Order.lt_one_iff.mp h)] <;>
    simp [path4Graph, path4AddFarGraph]

private theorem conj_exp_mixer_pauliZ_mul_eq [Fintype ι] [DecidableEq ι] {u v : ι} (huv : u ≠ v)
    (β : ℝ) :
    (NormedSpace.exp (-(β * Complex.I) • mixer ι))ᴴ * (pauliZ u * pauliZ v) *
        NormedSpace.exp (-(β * Complex.I) • mixer ι) =
      (pauliZ u * pauliZ v) * (NormedSpace.exp (-(((2 * β : ℝ) : ℂ) * Complex.I) • pauliX u) *
        NormedSpace.exp (-(((2 * β : ℝ) : ℂ) * Complex.I) • pauliX v)) := by
  rw [conj_exp_mixer_eq_conj_exp_sum
    ((supportedOn_pauliZ (L := (({u, v} : Finset ι) : Set ι)) (by simp)).mul
      (supportedOn_pauliZ (by simp))) β, Finset.sum_pair huv]
  set S := pauliX u + pauliX v
  have hH : (-(β * Complex.I) • S)ᴴ = (β * Complex.I) • S := by
    rw [conjTranspose_smul, show Sᴴ = S by simp [S, (isHermitian_pauliX _).eq]]
    simp [Complex.conj_ofReal]
  have hanti : ((β * Complex.I) • S) * (pauliZ u * pauliZ v) =
      (pauliZ u * pauliZ v) * (-(β * Complex.I) • S) := by
    have h1 : pauliX u * (pauliZ u * pauliZ v) = -(pauliZ u * pauliZ v * pauliX u) := by
      rw [← Matrix.mul_assoc, pauliX_mul_pauliZ_self, Matrix.neg_mul, Matrix.mul_assoc,
        (commute_pauliX_pauliZ huv).eq, Matrix.mul_assoc]
    have h2 : pauliX v * (pauliZ u * pauliZ v) = -(pauliZ u * pauliZ v * pauliX v) := by
      rw [← Matrix.mul_assoc, (commute_pauliX_pauliZ huv.symm).eq, Matrix.mul_assoc,
        pauliX_mul_pauliZ_self, Matrix.mul_neg, Matrix.mul_assoc]
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, h1, h2, neg_smul,
      Matrix.mul_neg]; rw [← neg_add, smul_neg]
  rw [← Matrix.exp_conjTranspose, hH, Matrix.exp_mul_eq_mul_exp_of_mul_eq_mul hanti,
    Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (((Commute.refl S).smul_left _).smul_right _),
    ← add_smul, show -(β * Complex.I) + -(β * Complex.I) = -(((2 * β : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, smul_add,
    Matrix.exp_add_of_commute _ _ (((commute_pauliX u v).smul_left _).smul_right _)]

private theorem conj_exp_mixer_pauliZ_mul_pi_div_eight [Fintype ι] [DecidableEq ι] {u v : ι}
    (huv : u ≠ v) :
    (NormedSpace.exp (-((Real.pi / 8 : ℝ) * Complex.I) • mixer ι))ᴴ * (pauliZ u * pauliZ v) *
        NormedSpace.exp (-((Real.pi / 8 : ℝ) * Complex.I) • mixer ι) =
      (1 / 2 : ℂ) • (pauliZ u * pauliZ v * (1 : Equiv.Perm (ι → Bool)).permMatrix ℂ) -
        (Complex.I / 2) • (pauliZ u * pauliZ v * (bitFlip v).permMatrix ℂ) -
        (Complex.I / 2) • (pauliZ u * pauliZ v * (bitFlip u).permMatrix ℂ) -
        (1 / 2 : ℂ) • (pauliZ u * pauliZ v * (bitFlip u * bitFlip v).permMatrix ℂ) := by
  rw [conj_exp_mixer_pauliZ_mul_eq huv (Real.pi / 8), show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
    exp_neg_mul_I_smul_pauliX, exp_neg_mul_I_smul_pauliX, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (((√2 / 2 : ℝ) : ℂ)) * (((√2 / 2 : ℝ) : ℂ)) = 1 / 2 := by
    have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt zero_le_two
    push_cast; linear_combination (1 / 4 : ℂ) * h2
  simp only [sub_mul, mul_sub, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.permMatrix_one, Matrix.permMatrix_mul, ← pauliX_def, hsq,
    show (((√2 / 2 : ℝ) : ℂ) * Complex.I) * (((√2 / 2 : ℝ) : ℂ) * Complex.I) = -(1 / 2) by
      linear_combination Complex.I ^ 2 * hsq + (1 / 2 : ℂ) * Complex.I_mul_I,
    show (((√2 / 2 : ℝ) : ℂ)) * (((√2 / 2 : ℝ) : ℂ) * Complex.I) = Complex.I / 2 by
      linear_combination Complex.I * hsq,
    show (((√2 / 2 : ℝ) : ℂ) * Complex.I) * (((√2 / 2 : ℝ) : ℂ)) = Complex.I / 2 by
      linear_combination Complex.I * hsq,
    neg_smul, sub_neg_eq_add, (commute_pauliX u v).eq, Matrix.mul_assoc]; abel

private theorem phase_expect_pauliZ_mul_perm [Fintype ι] [DecidableEq ι] (C : (ι → Bool) → ℝ)
    (γ : ℝ) (u v : ι) (σ : Equiv.Perm (ι → Bool)) :
    star (plusState ι) ⬝ᵥ ((NormedSpace.exp (-(γ * Complex.I) • diagHam C))ᴴ *
        (pauliZ u * pauliZ v * σ.permMatrix ℂ) * NormedSpace.exp (-(γ * Complex.I) • diagHam C)) *ᵥ
        plusState ι = (((2 : ℂ) ^ Fintype.card ι)⁻¹) * ∑ x : ι → Bool,
          Complex.exp ((γ : ℂ) * Complex.I * ((C x - C (σ x) : ℝ) : ℂ)) * spin x u * spin x v := by
  have hP : (NormedSpace.exp (-(γ * Complex.I) • diagHam C))ᴴ =
      diagonal fun x ↦ Complex.exp ((γ : ℂ) * Complex.I * C x) := by
    rw [exp_smul_diagHam, diagonal_conjTranspose]
    congr 1; ext x; simp [← Complex.exp_conj, Complex.conj_ofReal]
  have h2 (x : ι → Bool) : star (plusState ι x) * plusState ι (σ x) =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ := by
    rw [plusState_apply (σ x), ← plusState_apply x, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, norm_plusState_apply_sq]; push_cast; rfl
  rw [hP, exp_smul_diagHam, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Pi.star_apply, Matrix.mulVec_diagonal, pauliZ_mulVec, Matrix.permMatrix_mulVec,
    Function.comp_apply, Complex.ofReal_sub, mul_sub]
  rw [← h2 x, ← show Complex.exp ((γ : ℂ) * Complex.I * C x) *
      Complex.exp (-(γ * Complex.I) * C (σ x)) =
        Complex.exp ((γ : ℂ) * Complex.I * C x - (γ : ℂ) * Complex.I * C (σ x)) by
      rw [← Complex.exp_add]; congr 1; ring]; ring

private theorem ofReal_qaoaMean_edgeTerm_pi_div_eight [Fintype ι] [DecidableEq ι]
    (C : (ι → Bool) → ℝ) {u v : ι} (huv : u ≠ v) (γ : ℝ) :
    (qaoaMean C (edgeTerm u v) [(γ, Real.pi / 8)] : ℂ) = 1 / 2 +
      Complex.I / (4 * (2 : ℂ) ^ Fintype.card ι) * (∑ x : ι → Bool,
          Complex.exp ((γ : ℂ) * Complex.I * ((C x - C (bitFlip v x) : ℝ) : ℂ)) *
            spin x u * spin x v +
        ∑ x : ι → Bool, Complex.exp ((γ : ℂ) * Complex.I * ((C x - C (bitFlip u x) : ℝ) : ℂ)) *
          spin x u * spin x v) +
      1 / (4 * (2 : ℂ) ^ Fintype.card ι) * ∑ x : ι → Bool,
        Complex.exp ((γ : ℂ) * Complex.I * ((C x - C (bitFlip u (bitFlip v x)) : ℝ) : ℂ)) *
          spin x u * spin x v := by
  rw [ofReal_qaoaMean_eq_conj, qaoaUnitary_cons, qaoaUnitary_nil, Matrix.one_mul]
  set P := NormedSpace.exp (-(γ * Complex.I) • diagHam C)
  set M := NormedSpace.exp (-((Real.pi / 8 : ℝ) * Complex.I) • mixer ι)
  set L := qaoaLayer C (γ, Real.pi / 8)
  have h1 : Lᴴ * diagHam (edgeTerm u v) * L =
      (1 / 2 : ℂ) • (1 - Pᴴ * (Mᴴ * (pauliZ u * pauliZ v) * M) * P) := by
    have hMP : Lᴴ * L = 1 := Unitary.star_mul_self_of_mem (qaoaLayer_mem_unitary C (γ, Real.pi / 8))
    rw [diagHam_edgeTerm, show ((1 / 2 : ℝ) • (1 - pauliZ u * pauliZ v) :
        Matrix (ι → Bool) (ι → Bool) ℂ) = (1 / 2 : ℂ) • (1 - pauliZ u * pauliZ v) by
        rw [← Complex.coe_smul]; norm_num,
      Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, Matrix.mul_one, hMP]
    congr 2; simp [L, qaoaLayer_def, P, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_sub,
    star_plusState_dotProduct_plusState, conj_exp_mixer_pauliZ_mul_pi_div_eight huv]
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, sub_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_smul, P, phase_expect_pauliZ_mul_perm, Equiv.Perm.coe_one, id_eq,
    sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Equiv.Perm.coe_mul,
    Function.comp_apply]
  rw [show ∑ x : ι → Bool, (spin x u : ℂ) * (spin x v : ℂ) = 0 by
    exact_mod_cast sum_spin_mul_spin_of_ne huv]
  simp only [smul_eq_mul, mul_zero, zero_sub]; ring

private theorem sum_fin4_bool {M : Type*} [AddCommMonoid M] (f : (Fin 4 → Bool) → M) :
    ∑ x : Fin 4 → Bool, f x =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, f ![b0, b1, b2, b3] := by
  rw [Fintype.sum_piFinSucc]
  simp_rw [Fintype.sum_finThreeArrow]
  rfl

private theorem bitFlip_fin4 (k : Fin 4) (b0 b1 b2 b3 : Bool) :
    bitFlip k ![b0, b1, b2, b3] = match k with
      | 0 => ![!b0, b1, b2, b3] | 1 => ![b0, !b1, b2, b3]
      | 2 => ![b0, b1, !b2, b3] | 3 => ![b0, b1, b2, !b3] := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp

private theorem cutSize_path4Graph (b0 b1 b2 b3 : Bool) :
    cutSize path4Graph ![b0, b1, b2, b3] =
      edgeTerm 0 1 ![b0, b1, b2, b3] + edgeTerm 1 2 ![b0, b1, b2, b3] := by
  rw [cutSize_eq_half_sum_edgeTerm]
  simp only [Fin.sum_univ_four, path4Graph, SimpleGraph.fromRel_adj, edgeTerm_comm]; norm_num; ring

private theorem cutSize_path4AddNearGraph (b0 b1 b2 b3 : Bool) :
    cutSize path4AddNearGraph ![b0, b1, b2, b3] =
      edgeTerm 0 1 ![b0, b1, b2, b3] + edgeTerm 1 2 ![b0, b1, b2, b3] +
        edgeTerm 1 3 ![b0, b1, b2, b3] := by
  rw [cutSize_eq_half_sum_edgeTerm]
  simp only [Fin.sum_univ_four, path4AddNearGraph, SimpleGraph.fromRel_adj, edgeTerm_comm]
  norm_num; ring

/-- **Sharpness of the distance bound.** At depth `1`, adding the near edge `1 - 3` (whose endpoint
`1` is at distance `0 < 1` from `1`) strictly changes the expectation of `edgeTerm 1 2` from
`1 / 2 + 3 * √3 / 16` to `1 / 2 + 5 * √3 / 32` at `(γ, β) = (π / 3, π / 8)`. -/
example :
    qaoaMean (cutSize path4Graph) (edgeTerm 1 2) [(Real.pi / 3, Real.pi / 8)] ≠
      qaoaMean (cutSize path4AddNearGraph) (edgeTerm 1 2) [(Real.pi / 3, Real.pi / 8)] := by
  have he1 : (Complex.exp (-((Real.pi : ℂ) / 3 * Complex.I)) -
      Complex.exp ((Real.pi : ℂ) / 3 * Complex.I)) * Complex.I = (√3 : ℝ) := by
    have h := (Complex.two_sin (x := ((Real.pi / 3 : ℝ) : ℂ))).symm
    rw [← Complex.ofReal_sin, Real.sin_pi_div_three, neg_mul] at h
    push_cast at h; linear_combination h
  have he2 : (Complex.exp (-((Real.pi : ℂ) / 3 * Complex.I * 2)) -
      Complex.exp ((Real.pi : ℂ) / 3 * Complex.I * 2)) * Complex.I = (√3 : ℝ) := by
    have h := (Complex.two_sin (x := ((2 * Real.pi / 3 : ℝ) : ℂ))).symm
    have h2 : ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 3 * Complex.I * 2 := by
      push_cast; ring
    rw [neg_mul, h2, ← Complex.ofReal_sin, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three] at h
    push_cast at h; linear_combination h
  have he3 : (Complex.exp (-((Real.pi : ℂ) / 3 * Complex.I * 3)) -
      Complex.exp ((Real.pi : ℂ) / 3 * Complex.I * 3)) * Complex.I = 0 := by
    have h := (Complex.two_sin (x := (Real.pi : ℂ))).symm
    rw [neg_mul, show (Real.pi : ℂ) * Complex.I = (Real.pi : ℂ) / 3 * Complex.I * 3 by ring,
      Complex.sin_pi, mul_zero] at h
    exact h
  have h1 : qaoaMean (cutSize path4Graph) (edgeTerm 1 2) [(Real.pi / 3, Real.pi / 8)] =
      1 / 2 + 3 * √3 / 16 := by
    apply Complex.ofReal_injective
    rw [ofReal_qaoaMean_edgeTerm_pi_div_eight (cutSize path4Graph) (by decide)]
    simp only [sum_fin4_bool, Fintype.sum_bool, Fintype.card_fin, bitFlip_fin4, cutSize_path4Graph,
      edgeTerm_def, spin_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    linear_combination (1 / 8 : ℂ) * he1 + (1 / 16 : ℂ) * he2
  have h2 : qaoaMean (cutSize path4AddNearGraph) (edgeTerm 1 2) [(Real.pi / 3, Real.pi / 8)] =
      1 / 2 + 5 * √3 / 32 := by
    apply Complex.ofReal_injective
    rw [ofReal_qaoaMean_edgeTerm_pi_div_eight (cutSize path4AddNearGraph) (by decide)]
    simp only [sum_fin4_bool, Fintype.sum_bool, Fintype.card_fin, bitFlip_fin4,
      cutSize_path4AddNearGraph, edgeTerm_def, spin_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
    linear_combination (5 / 32 : ℂ) * he1 + (1 / 32 : ℂ) * he3
  rw [h1, h2]; have : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num); linarith

end Examples

end TauCeti
