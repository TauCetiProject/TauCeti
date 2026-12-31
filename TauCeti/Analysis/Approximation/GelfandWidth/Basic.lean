/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Gelfand widths and compressive widths

For a set `K` in a real seminormed space `E` and `m : ℕ`:

* the **Gelfand `m`-width** `d^m(K) = TauCeti.gelfandWidth K m` is the infimum, over the
  subspaces `L` of codimension at most `m` (`Module.rank ℝ (E ⧸ L) ≤ m`), of the largest norm of
  a point of `K ∩ L`;
* the **compressive `m`-width** `E^m(K) = TauCeti.compressiveWidth K m` is the least worst-case
  error `sup_{x ∈ K} ‖x - Δ (A x)‖` of a measurement and reconstruction scheme, over all linear
  measurement maps `A : E →ₗ[ℝ] Fin m → ℝ` and all reconstruction maps `Δ : (Fin m → ℝ) → E`.

Both take values in `ℝ≥0∞` and are defined with the extended norm, so that a supremum over an
empty set is `0` and one over an unbounded set is `⊤`. The subspaces `L` need not be closed and
the measurement maps `A` need not be continuous.

## Main results

* `TauCeti.gelfandWidth_zero`: `d^0(K)` is the supremum of the norm over `K`, and
  `TauCeti.compressiveWidth_zero`: `E^0(K)` is the least worst-case error of a constant.
* `TauCeti.gelfandWidth_eq_zero_of_rank_le`: widths vanish at or above the ambient rank.
* `TauCeti.gelfandWidth_le_compressiveWidth`: `d^m(K) ≤ E^m(K)` for a symmetric set `K = -K`.
* `TauCeti.compressiveWidth_le_mul_iSup_of_sub_mem`: `E^m(K) ≤ a * ⨆ x ∈ K ∩ L, ‖x‖ₑ` when
  `K - K ⊆ a • K`, for every subspace `L` of codimension at most `m`.
* `TauCeti.compressiveWidth_le_mul_gelfandWidth_of_sub_mem`: `E^m(K) ≤ a * d^m(K)` when
  `K - K ⊆ a • K`, and `TauCeti.compressiveWidth_le_mul_gelfandWidth`, its form for a symmetric
  set with `K + K ⊆ a • K`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, Definitions 10.1 and 10.2, pp. 311–312, and
  Theorem 10.4, p. 313.
* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008, Lemma 4.3,
  p. 109, and Theorem 4.4, p. 111.
-/

public section

noncomputable section

open scoped ENNReal NNReal Pointwise

namespace TauCeti

section Module

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {K K' : Set E} {m n : ℕ}

/-- The **Gelfand `m`-width** `d^m(K)`: the infimum over the subspaces `L` of codimension at most
`m` of the supremum of `‖x‖ₑ` over `x ∈ K ∩ L`. The supremum over an empty set is `0`. -/
def gelfandWidth (K : Set E) (m : ℕ) : ℝ≥0∞ :=
  ⨅ (L : Submodule ℝ E) (_ : Module.rank ℝ (E ⧸ L) ≤ m), ⨆ x ∈ K ∩ (L : Set E), ‖x‖ₑ

/-- The defining formula of `TauCeti.gelfandWidth`. -/
theorem gelfandWidth_def (K : Set E) (m : ℕ) :
    gelfandWidth K m =
      ⨅ (L : Submodule ℝ E) (_ : Module.rank ℝ (E ⧸ L) ≤ m), ⨆ x ∈ K ∩ (L : Set E), ‖x‖ₑ :=
  (rfl)

/-- The **compressive `m`-width** `E^m(K)`: the infimum over the linear maps
`A : E →ₗ[ℝ] Fin m → ℝ` and all maps `Δ : (Fin m → ℝ) → E` of the supremum of `‖x - Δ (A x)‖ₑ`
over `x ∈ K`. The supremum over an empty set is `0`. -/
def compressiveWidth (K : Set E) (m : ℕ) : ℝ≥0∞ :=
  ⨅ (A : E →ₗ[ℝ] (Fin m → ℝ)) (Δ : (Fin m → ℝ) → E), ⨆ x ∈ K, ‖x - Δ (A x)‖ₑ

/-- The defining formula of `TauCeti.compressiveWidth`. -/
theorem compressiveWidth_def (K : Set E) (m : ℕ) :
    compressiveWidth K m =
      ⨅ (A : E →ₗ[ℝ] (Fin m → ℝ)) (Δ : (Fin m → ℝ) → E), ⨆ x ∈ K, ‖x - Δ (A x)‖ₑ :=
  (rfl)

/-- The Gelfand width is at most the largest norm on `K ∩ L`, for every subspace `L` of
codimension at most `m`. -/
theorem gelfandWidth_le {L : Submodule ℝ E} (hL : Module.rank ℝ (E ⧸ L) ≤ m) :
    gelfandWidth K m ≤ ⨆ x ∈ K ∩ (L : Set E), ‖x‖ₑ :=
  iInf₂_le L hL

/-- A lower bound for the Gelfand width is a lower bound for the largest norm on `K ∩ L`, for
every subspace `L` of codimension at most `m`. -/
theorem le_gelfandWidth_iff {c : ℝ≥0∞} :
    c ≤ gelfandWidth K m ↔ ∀ L : Submodule ℝ E, Module.rank ℝ (E ⧸ L) ≤ m →
      c ≤ ⨆ x ∈ K ∩ (L : Set E), ‖x‖ₑ :=
  le_iInf₂_iff

/-- A strict upper bound on the Gelfand width yields a subspace `L` of codimension at most `m`
whose largest norm on `K ∩ L` is below that bound. -/
theorem gelfandWidth_lt_iff {c : ℝ≥0∞} :
    gelfandWidth K m < c ↔ ∃ L : Submodule ℝ E, Module.rank ℝ (E ⧸ L) ≤ m ∧
      (⨆ x ∈ K ∩ (L : Set E), ‖x‖ₑ) < c := by
  simp only [gelfandWidth_def, iInf_lt_iff, exists_prop]

/-- The compressive width is at most the worst-case error of every scheme `(A, Δ)`. -/
theorem compressiveWidth_le (A : E →ₗ[ℝ] (Fin m → ℝ)) (Δ : (Fin m → ℝ) → E) :
    compressiveWidth K m ≤ ⨆ x ∈ K, ‖x - Δ (A x)‖ₑ :=
  (iInf_le _ A).trans (iInf_le _ Δ)

/-- A lower bound for the compressive width is a lower bound for the worst-case error of every
scheme `(A, Δ)`. -/
theorem le_compressiveWidth_iff {c : ℝ≥0∞} :
    c ≤ compressiveWidth K m ↔ ∀ (A : E →ₗ[ℝ] (Fin m → ℝ)) (Δ : (Fin m → ℝ) → E),
      c ≤ ⨆ x ∈ K, ‖x - Δ (A x)‖ₑ :=
  le_iInf₂_iff

/-- A strict upper bound on the compressive width yields a measurement and reconstruction
scheme whose worst-case error on `K` is below that bound. -/
theorem compressiveWidth_lt_iff {c : ℝ≥0∞} :
    compressiveWidth K m < c ↔
      ∃ (A : E →ₗ[ℝ] (Fin m → ℝ)) (Δ : (Fin m → ℝ) → E),
        (⨆ x ∈ K, ‖x - Δ (A x)‖ₑ) < c := by
  simp only [compressiveWidth_def, iInf_lt_iff]

/-- The Gelfand width is monotone in the set. -/
theorem gelfandWidth_mono (h : K ⊆ K') (m : ℕ) : gelfandWidth K m ≤ gelfandWidth K' m :=
  iInf₂_mono fun _ _ ↦ biSup_mono fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- The Gelfand width is nonincreasing in the codimension bound. -/
theorem gelfandWidth_anti (K : Set E) (h : m ≤ n) : gelfandWidth K n ≤ gelfandWidth K m :=
  le_gelfandWidth_iff.mpr fun _ hL ↦ gelfandWidth_le (hL.trans (Nat.cast_le.mpr h))

/-- The compressive width is monotone in the set. -/
theorem compressiveWidth_mono (h : K ⊆ K') (m : ℕ) :
    compressiveWidth K m ≤ compressiveWidth K' m :=
  iInf₂_mono fun _ _ ↦ biSup_mono fun _ hx ↦ h hx

/-- The compressive width is nonincreasing in the number of measurements. -/
theorem compressiveWidth_anti (K : Set E) (h : m ≤ n) :
    compressiveWidth K n ≤ compressiveWidth K m := by
  refine le_compressiveWidth_iff.mpr fun A Δ ↦ ?_
  let B := (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h)).comp A
  have hB (x : E) : B x ∘ Fin.castLE h = A x := by
    ext i
    simp [B, Function.ExtendByZero.linearMap, (Fin.castLE_injective h).extend_apply]
  simpa only [hB] using compressiveWidth_le (K := K) B (fun y ↦ Δ (y ∘ Fin.castLE h))

/-- The Gelfand widths of the empty set are `0`. -/
@[simp]
theorem gelfandWidth_empty (m : ℕ) : gelfandWidth (∅ : Set E) m = 0 :=
  nonpos_iff_eq_zero.mp <| (gelfandWidth_le (L := ⊤) (by simp)).trans (by simp)

/-- The `m`th Gelfand width of `K` is zero when `m` is at least the rank of `E`. -/
theorem gelfandWidth_eq_zero_of_rank_le (K : Set E) (h : Module.rank ℝ E ≤ m) :
    gelfandWidth K m = 0 := by
  refine nonpos_iff_eq_zero.mp ((gelfandWidth_le (L := ⊥) ((rank_quotient_le _).trans h)).trans ?_)
  exact iSup₂_le fun x hx ↦ by simp [(Submodule.mem_bot ℝ).mp hx.2]

/-- The compressive widths of the empty set are `0`. -/
@[simp]
theorem compressiveWidth_empty (m : ℕ) : compressiveWidth (∅ : Set E) m = 0 :=
  nonpos_iff_eq_zero.mp <| (compressiveWidth_le 0 0).trans (by simp)

/-- The Gelfand `0`-width is the supremum of the norm over the set: the only subspace of
codimension `0` is the whole space. -/
@[simp]
theorem gelfandWidth_zero (K : Set E) : gelfandWidth K 0 = ⨆ x ∈ K, ‖x‖ₑ := by
  refine le_antisymm ((gelfandWidth_le (L := ⊤) (by simp)).trans (by simp)) ?_
  refine le_gelfandWidth_iff.mpr fun L hL ↦ ?_
  have hL' : Module.rank ℝ (E ⧸ L) = 0 := nonpos_iff_eq_zero.mp (by simpa using hL)
  obtain rfl : L = ⊤ := Submodule.Quotient.subsingleton_iff.mp (rank_zero_iff.mp hL')
  simp

/-- With no measurements, the compressive width is the least worst-case error of constant
reconstruction. -/
@[simp]
theorem compressiveWidth_zero (K : Set E) :
    compressiveWidth K 0 = ⨅ c : E, ⨆ x ∈ K, ‖x - c‖ₑ := by
  refine le_antisymm (le_iInf fun c ↦ compressiveWidth_le 0 (fun _ ↦ c)) ?_
  refine le_compressiveWidth_iff.mpr fun A Δ ↦ ?_
  have hA (x : E) : A x = 0 := Subsingleton.elim _ _
  simpa only [hA] using (iInf_le (fun c : E ↦ ⨆ x ∈ K, ‖x - c‖ₑ) (Δ 0))

end Module

section NormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- **The Gelfand width is at most the compressive width** of a symmetric set: two points `x` and
`-x` of `K` in the kernel of the measurement map have the same measurements, so one of them is
reconstructed with error at least `‖x‖`. -/
theorem gelfandWidth_le_compressiveWidth (hK : ∀ x ∈ K, -x ∈ K) (m : ℕ) :
    gelfandWidth K m ≤ compressiveWidth K m := by
  refine le_compressiveWidth_iff.mpr fun A Δ ↦ ?_
  have hA : Module.rank ℝ (E ⧸ LinearMap.ker A) ≤ m := by
    simpa using A.lift_rank_quotient_ker_le
  refine (gelfandWidth_le hA).trans (iSup₂_le fun x hx ↦ ?_)
  have hAx : A x = 0 := LinearMap.mem_ker.mp hx.2
  have h1 : ‖x - Δ 0‖ₑ ≤ ⨆ y ∈ K, ‖y - Δ (A y)‖ₑ :=
    hAx ▸ le_iSup₂ (f := fun y _ ↦ ‖y - Δ (A y)‖ₑ) x hx.1
  have h2 : ‖-x - Δ 0‖ₑ ≤ ⨆ y ∈ K, ‖y - Δ (A y)‖ₑ := by
    have h := le_iSup₂ (f := fun y _ ↦ ‖y - Δ (A y)‖ₑ) (-x) (hK x hx.1)
    rwa [map_neg, hAx, neg_zero] at h
  have h : 2 * ‖x‖ₑ ≤ 2 * ⨆ y ∈ K, ‖y - Δ (A y)‖ₑ :=
    calc 2 * ‖x‖ₑ = ‖(x - Δ 0) - (-x - Δ 0)‖ₑ := by
          simp [sub_sub_sub_cancel_right, ← two_smul ℝ x, eNorm_smul,
            Real.eNorm_eq_ofReal zero_le_two]
      _ ≤ ‖x - Δ 0‖ₑ + ‖-x - Δ 0‖ₑ := eNorm_sub_le
      _ ≤ 2 * ⨆ y ∈ K, ‖y - Δ (A y)‖ₑ := (add_le_add h1 h2).trans_eq (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h

/-- If `K - K ⊆ a • K`, every linear measurement map admits a reconstruction whose
worst-case error on `K` is at most `a` times the largest norm on `K ∩ ker A`.
Reconstruct by choosing a point of `K` with the given measurements whenever one exists. -/
theorem _root_.LinearMap.exists_reconstruction_le_mul_iSup_of_sub_mem {F : Type*}
    [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) (a : ℝ≥0) (hKa : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ (a : ℝ) • K) :
    ∃ Δ : F → E, (⨆ x ∈ K, ‖x - Δ (A x)‖ₑ) ≤
      a * ⨆ x ∈ K ∩ (LinearMap.ker A : Set E), ‖x‖ₑ := by
  classical
  refine ⟨fun y ↦ if h : ∃ z ∈ K, A z = y then h.choose else 0, iSup₂_le fun x hx ↦ ?_⟩
  have h : ∃ z ∈ K, A z = A x := ⟨x, hx, rfl⟩
  simp only [dite_eq_left h]
  obtain ⟨hzK, hz⟩ := h.choose_spec
  obtain ⟨k, hk, hkx'⟩ := Set.mem_smul_set.mp (hKa x hx _ hzK)
  rw [← hkx']
  simp only [eNorm_smul, Real.eNorm_eq_ofReal a.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · refine mul_le_mul_right (le_iSup₂ (f := fun x _ ↦ ‖x‖ₑ) k ⟨hk, ?_⟩) _
    have hmem : (a : ℝ) • k ∈ LinearMap.ker A := by
      rw [hkx', LinearMap.mem_ker, map_sub, hz, sub_self]
    exact (Submodule.smul_mem_iff _ (NNReal.coe_ne_zero.mpr ha)).mp hmem

/-- If `K - K ⊆ a • K`, the compressive width of `K` is at most `a` times the largest norm on
`K ∩ L`, for every subspace `L` of codimension at most `m`: take a measurement map with kernel
`L` and reconstruct any point of `K` with the given measurements. -/
theorem compressiveWidth_le_mul_iSup_of_sub_mem (a : ℝ≥0)
    (hKa : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ (a : ℝ) • K) {m : ℕ} {L : Submodule ℝ E}
    (hL : Module.rank ℝ (E ⧸ L) ≤ m) :
    compressiveWidth K m ≤ a * ⨆ x ∈ K ∩ (L : Set E), ‖x‖ₑ := by
  obtain ⟨A, rfl⟩ := L.exists_linearMap_ker_eq_of_lift_rank_quotient_le
    (N := Fin m → ℝ) (by simpa using hL)
  obtain ⟨Δ, hΔ⟩ := A.exists_reconstruction_le_mul_iSup_of_sub_mem a hKa
  exact (compressiveWidth_le A Δ).trans hΔ

/-- **The compressive width is at most `a` times the Gelfand width** of a set `K` with
`K - K ⊆ a • K`. -/
theorem compressiveWidth_le_mul_gelfandWidth_of_sub_mem (a : ℝ≥0)
    (hKa : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ (a : ℝ) • K) (m : ℕ) :
    compressiveWidth K m ≤ a * gelfandWidth K m := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using compressiveWidth_le_mul_iSup_of_sub_mem 0 hKa (m := m) (L := ⊤) (by simp)
  · simp only [gelfandWidth_def, ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr ha)
      ENNReal.coe_ne_top]
    exact le_iInf₂ fun L hL ↦ compressiveWidth_le_mul_iSup_of_sub_mem a hKa hL

/-- **The compressive width is at most `a` times the Gelfand width** of a symmetric set `K` with
`K + K ⊆ a • K`. -/
theorem compressiveWidth_le_mul_gelfandWidth (hK : ∀ x ∈ K, -x ∈ K) (a : ℝ≥0)
    (hKa : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ (a : ℝ) • K) (m : ℕ) :
    compressiveWidth K m ≤ a * gelfandWidth K m :=
  compressiveWidth_le_mul_gelfandWidth_of_sub_mem a
    (fun x hx y hy ↦ sub_eq_add_neg x y ▸ hKa x hx (-y) (hK y hy)) m

end NormedSpace

end TauCeti
