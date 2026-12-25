/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# The sign of the canonical bilinear form on two roots

For a finite root pairing over a linearly ordered commutative ring, the canonical bilinear form
`RootPairing.RootForm` of two roots `αᵢ`, `αⱼ` has the same sign as the pairing `⟨αᵢ, αⱼ^∨⟩`.
Mathlib records this for the form `RootPairing.posRootForm` restricted to the span of the roots
and for `RootPairing.pairingIn`; this file states it for `RootPairing.RootForm` and
`RootPairing.pairing` themselves, with no integrality hypothesis.

## Main results

* `RootPairing.zero_lt_rootForm_root_root_iff`: `0 < B(αᵢ, αⱼ) ↔ 0 < ⟨αᵢ, αⱼ^∨⟩`.
* `RootPairing.rootForm_root_root_le_zero_iff`: `B(αᵢ, αⱼ) ≤ 0 ↔ ⟨αᵢ, αⱼ^∨⟩ ≤ 0`.
* `RootPairing.rootForm_root_self_mul_coroot'`: `B(αₖ, αₖ) ⟨x, αₖ^∨⟩ = 2 B(αₖ, x)`, the pointwise
  form of Mathlib's `RootPairing.rootForm_self_smul_coroot`, and
  `RootPairing.two_mul_corootForm_coroot_apply`, the corresponding identity for the coroot form.
* `RootPairing.sum_smul_root_eq_zero_of_forall_mul_coroot'_nonpos`: a combination `x = ∑ᵢ cᵢ αᵢ`
  of roots with `cᵢ ⟨x, αᵢ^∨⟩ ≤ 0` for all `i` vanishes.
* `RootPairing.corootForm_comm`, `RootPairing.zero_le_corootForm`: the coroot form is symmetric and
  positive semidefinite.
* `RootPairing.coroot_add_coroot_mem_or_eq_zero`: the sum of two coroots at an obtuse angle for the
  coroot form is a coroot or zero.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) {i j : ι}

/-- The canonical bilinear form of two roots is positive exactly when their pairing is. -/
lemma zero_lt_rootForm_root_root_iff :
    0 < P.RootForm (P.root i) (P.root j) ↔ 0 < P.pairing i j := by
  have h₁ := P.algebraMap_posRootForm_posForm R (P.rootSpanMem R i) (P.rootSpanMem R j)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h₁
  rw [← h₁, ← pairingIn_eq_pairing]
  exact (P.posRootForm R).zero_lt_apply_root_root_iff i j

/-- The canonical bilinear form of two roots is nonpositive exactly when their pairing is. -/
lemma rootForm_root_root_le_zero_iff :
    P.RootForm (P.root i) (P.root j) ≤ 0 ↔ P.pairing i j ≤ 0 := by
  rw [← not_iff_not, not_le, not_le, zero_lt_rootForm_root_root_iff]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- For the canonical bilinear form, `B(αₖ, αₖ) ⟨x, αₖ^∨⟩ = 2 B(αₖ, x)`. This is the pointwise
form of `RootPairing.rootForm_self_smul_coroot`. -/
lemma rootForm_root_self_mul_coroot' (k : ι) (x : M) :
    P.RootForm (P.root k) (P.root k) * P.coroot' k x = 2 * P.RootForm (P.root k) x := by
  simpa [two_mul, toLinearMap_apply_apply_Polarization, -Polarization_apply] using
    congrArg (P.toLinearMap x) (P.rootForm_self_smul_coroot k)

omit [Fintype ι] in
/-- **Anisotropy in coordinates.** A combination `x = ∑ᵢ cᵢ αᵢ` of roots with `cᵢ ⟨x, αᵢ^∨⟩ ≤ 0`
for all `i` vanishes: up to positive factors these numbers are the summands of `B(x, x)`. -/
theorem sum_smul_root_eq_zero_of_forall_mul_coroot'_nonpos [Finite ι] {s : Finset ι} {c : ι → R}
    (h : ∀ i ∈ s, c i * P.coroot' i (∑ j ∈ s, c j • P.root j) ≤ 0) :
    ∑ j ∈ s, c j • P.root j = 0 := by
  have := Fintype.ofFinite ι
  set x := ∑ j ∈ s, c j • P.root j with hx
  refine P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
    (sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    ((P.zero_le_rootForm x).antisymm' ?_)
  have hsum (y : M) : P.RootForm x y = ∑ j ∈ s, c j * P.RootForm (P.root j) y := by
    simp [hx, LinearMap.sum_apply]
  have h2 : 2 * P.RootForm x x =
      ∑ j ∈ s, P.RootForm (P.root j) (P.root j) * (c j * P.coroot' j x) := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, ← rootForm_root_self_mul_coroot', mul_left_comm]
  exact nonpos_of_mul_nonpos_right (h2.trans_le (Finset.sum_nonpos fun j hj ↦
    mul_nonpos_of_nonneg_of_nonpos (P.zero_le_rootForm _) (h j hj))) two_pos

/-! ### The coroot form -/

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The coroot form is symmetric: `RootPairing.rootForm_symmetric` for the flipped pairing. -/
lemma corootForm_comm (x y : N) : P.CorootForm x y = P.CorootForm y x :=
  P.flip.rootForm_symmetric.eq x y

/-- The coroot form is positive semidefinite: `RootPairing.zero_le_rootForm` for the flipped
pairing. -/
lemma zero_le_corootForm (x : N) : 0 ≤ P.CorootForm x x :=
  P.flip.zero_le_rootForm x

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The coroot form `B` computes a root functional:
`2 B(αₖ^∨, v) = B(αₖ^∨, αₖ^∨) ⟨αₖ, v⟩`. -/
lemma two_mul_corootForm_coroot_apply (k : ι) (v : N) :
    2 * P.CorootForm (P.coroot k) v =
      P.CorootForm (P.coroot k) (P.coroot k) * P.root' k v := by
  have := congr(P.toLinearMap $(P.corootForm_self_smul_root k) v)
  rw [map_smul, map_nsmul, toLinearMap_apply_CoPolarization] at this
  simpa [two_mul, mul_comm] using this.symm

/-- If two coroots make an obtuse angle for the coroot form, their sum is a coroot or zero. -/
theorem coroot_add_coroot_mem_or_eq_zero [P.IsCrystallographic] {c d : N}
    (hc : c ∈ Set.range P.coroot) (hd : d ∈ Set.range P.coroot) (h : P.CorootForm c d < 0) :
    c + d ∈ Set.range P.coroot ∨ c + d = 0 := by
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hd
  refine or_iff_not_imp_right.mpr fun h0 ↦ ?_
  have h1 := P.two_mul_corootForm_coroot_apply i (P.coroot j)
  rw [root'_coroot_eq_pairing] at h1
  have h2 : P.pairing i j < 0 := by
    by_contra! hij
    linarith [mul_nonneg (P.zero_le_corootForm (P.coroot i)) hij]
  have h3 : P.flip.pairingIn ℤ j i < 0 := by
    have : ((P.flip.pairingIn ℤ j i : ℤ) : R) = P.pairing i j := by
      simpa using P.flip.algebraMap_pairingIn ℤ j i
    exact_mod_cast this ▸ h2
  rw [add_comm]
  refine P.flip.root_add_root_mem_of_pairingIn_neg h3 fun h4 ↦ h0 ?_
  simp only [flip_root] at h4
  rw [h4, add_neg_cancel]

end RootPairing
