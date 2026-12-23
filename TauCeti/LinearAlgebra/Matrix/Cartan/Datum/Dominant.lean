/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer

/-!
# Dominant weights of a Cartan datum

A Cartan datum with finitely many simple coroots has weights whose pairings with all simple
coroots are as large as we like. No assumption on the lattices or on the Cartan type is needed: the
coroots are linearly independent and the pairing is perfect, so no nonzero integral combination of
the functions `λ ↦ ⟨λ, hᵢ⟩` vanishes, and the vectors `(⟨λ, hᵢ⟩)ᵢ` span `ℚ^ι`.

## Main results

* `TauCeti.CartanDatum.exists_forall_le_coweight`: for every `N` there is a weight `λ` with
  `⟨λ, hᵢ⟩ ≥ N` for all `i`.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The vectors `(⟨λ, hᵢ⟩)ᵢ`, `λ ∈ X`, span `ℚ^ι`. -/
private theorem span_coweight_eq_top [Finite ι] :
    Submodule.span ℚ (Set.range fun (lam : X) (i : ι) => (D.coweight lam i : ℚ)) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  by_contra h
  obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let c : ι → ℚ := fun i => g (Pi.single i 1)
  have hgc (v : ι → ℚ) : g v = ∑ i, v i * c i := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [c]
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  choose z hz using hb
  have hz0 : ∑ i, z i • D.coroot i = 0 := by
    refine (LinearMap.IsPerfPair.bijective_right D.pairing).injective (LinearMap.ext fun lam => ?_)
    have h0 : g (fun i => (D.coweight lam i : ℚ)) = 0 :=
      hker (Submodule.subset_span ⟨lam, rfl⟩)
    rw [hgc] at h0
    have h1 : ((∑ i, D.coweight lam i * z i : ℤ) : ℚ) = 0 := by
      have h2 := congrArg (((b : ℤ) : ℚ) * ·) h0
      simp only [mul_zero, Finset.mul_sum] at h2
      rw [← h2, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (z i : ℚ) = ((b : ℤ) : ℚ) * c i := by
        simpa [zsmul_eq_mul] using hz i
      rw [Int.cast_mul, hi]
      ring
    simpa [D.coweight_def, mul_comm] using (Int.cast_eq_zero (α := ℚ)).mp h1
  have hz' := Fintype.linearIndependent_iff.mp D.linearIndependent_coroot z hz0
  refine hg (LinearMap.ext fun v => ?_)
  rw [hgc, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := hz i
  rw [hz' i, map_zero, eq_comm, smul_eq_zero] at hi
  rw [hi.resolve_left (nonZeroDivisors.coe_ne_zero b), mul_zero]

/-- Some positive multiple of a vector in the span of the `(⟨λ, hᵢ⟩)ᵢ` is of that form. -/
private theorem exists_coweight_eq_mul {v : ι → ℚ} (hv : v ∈ Submodule.span ℚ
    (Set.range fun (lam : X) (i : ι) => (D.coweight lam i : ℚ))) :
    ∃ n : ℕ, 0 < n ∧ ∃ lam : X, ∀ i, (D.coweight lam i : ℚ) = n * v i := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨lam, rfl⟩ := hv; exact ⟨1, one_pos, lam, by simp⟩
  | zero => exact ⟨1, one_pos, 0, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨n, hn, lam, hlam⟩ := hv
    obtain ⟨m, hm, mu, hmu⟩ := hw
    refine ⟨n * m, Nat.mul_pos hn hm, m • lam + n • mu, fun i => ?_⟩
    simp only [coweight_add, coweight_nsmul, nsmul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, hlam, hmu, Pi.add_apply, Nat.cast_mul]
    ring
  | smul r v _ hv =>
    obtain ⟨n, hn, lam, hlam⟩ := hv
    refine ⟨n * r.den, Nat.mul_pos hn r.den_pos, r.num • lam, fun i => ?_⟩
    simp only [coweight_zsmul, smul_eq_mul, Int.cast_mul, hlam, Pi.smul_apply, Nat.cast_mul]
    have hr := Rat.mul_den_eq_num r
    rw [← hr]
    ring

/-- **There are arbitrarily large dominant weights**: if there are finitely many simple coroots,
then for every `N` some weight `λ` has `⟨λ, hᵢ⟩ ≥ N` for all `i`. -/
theorem exists_forall_le_coweight [Finite ι] (N : ℕ) :
    ∃ lam : X, ∀ i, (N : ℤ) ≤ D.coweight lam i := by
  obtain ⟨n, hn, lam, hlam⟩ := D.exists_coweight_eq_mul (v := fun _ => 1)
    (by rw [D.span_coweight_eq_top]; exact Submodule.mem_top)
  refine ⟨N • lam, fun i => ?_⟩
  have hi : D.coweight lam i = n := by exact_mod_cast (hlam i).trans (mul_one _)
  rw [coweight_nsmul, hi, nsmul_eq_mul]
  exact_mod_cast Nat.le_mul_of_pos_right N hn

end TauCeti.CartanDatum
