/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.Determinant
public import TauCeti.RingTheory.StableRange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.Surjective
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.StableRange.Relative

/-!
# Surjective stability for relative `K₁`

Let `I` be a two-sided ideal of a ring `R` of Bass stable range at most `s`. This file proves that
every class of the relative group `K₁(R, I) = GL_∞(R, I) / E_∞(R, I)` is the class of an invertible
matrix of any given size `m ≥ s` which is congruent to the identity modulo `I`. For `I = R` this is
Bass's surjective stability theorem for `K₁(R)`.

In stable range one, every class is the class of a unit `u ≡ 1 mod I`. Over a commutative ring
`SK₁(R, I)` is then trivial and the relative determinant identifies `K₁(R, I)` with the group of
these units.

## The proof

Let `g` be an invertible matrix of size `n + 1 > s` congruent to the identity modulo `I`, and let
`(a, d)` be its first row, with last entry `d ∈ I`. Relative shortening gives `c` with entries in
`I` such that `w = a + d c` is unimodular, and `w ≡ e₀`. There is then a column `b ≡ e₀` with
`w b = 1`, and the elementary matrix `E = L(c) U(b (1 - d)) L(-w)` takes `(a, d)` to `(0, 1)`. Here
`U` and `L` denote block unipotent matrices. The matrix `E` is not congruent to the identity, but
its factors are congruent to those of `W = U(e₀) L(-e₀)`, which takes `(e₀, 0)` to `(0, 1)`. So
`W⁻¹ g E` has the class of `W⁻¹ g W`, hence of `g`, and its last row is `(0, 1)`. It is therefore
the product of a matrix `h ⊕ 1` with `h` of size `n` and of a block unipotent matrix, both
congruent to the identity.

## Main results

* `TauCeti.idealAlgebraicK1.exists_mk_of_eq_of_hasStableRangeLE`: surjective stability for
  `K₁(R, I)`.
* `TauCeti.idealAlgebraicK1.ofUnits_surjective_of_hasStableRangeLE_one`: in stable range one, every
  class of `K₁(R, I)` is the class of a unit.
* `TauCeti.specialIdealAlgebraicK1_eq_bot_of_hasStableRangeLE_one`: over a commutative ring of
  stable range one, `SK₁(R, I)` is trivial.

## References

* H. Bass, *Algebraic K-Theory*, W. A. Benjamin (1968), Chapter V, §4.
* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §7, Theorem 7.5.
-/

public section

noncomputable section

open Matrix TwoSidedIdeal

namespace TauCeti

open StableGeneralLinearGroup

variable {R : Type*} [Ring R] {I : TwoSidedIdeal R}

namespace idealAlgebraicK1

/-- Block unipotent words `L(c) U(y) L(z)` and `U(y') L(z')` with `c ≡ 0`, `y ≡ y'` and `z ≡ z'`
modulo `I` differ by an element of `E_∞(R, I)`. -/
private theorem inv_mul_mem_relativeElementarySubgroup {n k N : ℕ} (e : Fin n ⊕ Fin k ≃ Fin N)
    {c z z' : Matrix (Fin k) (Fin n) R} {y y' : Matrix (Fin n) (Fin k) R}
    (hc : ∀ i j, c i j ∈ I) (hy : ∀ i j, (y - y') i j ∈ I) (hz : ∀ i j, (z - z') i j ∈ I) :
    ofEquiv R e ((upperBlockGL y' * lowerBlockGL z')⁻¹ *
      (lowerBlockGL c * upperBlockGL y * lowerBlockGL z)) ∈ relativeElementarySubgroup I := by
  -- `L(c)`, `U(y - y')` and `L(z - z')` die in the quotient by `E_∞(R, I)`.
  have h₁ := (QuotientGroup.eq_one_iff _).2
    (ofEquiv_lowerBlockGL_mem_relativeElementarySubgroup e hc)
  have h₂ := (QuotientGroup.eq_one_iff _).2
    (ofEquiv_upperBlockGL_mem_relativeElementarySubgroup e hy)
  have h₃ := (QuotientGroup.eq_one_iff _).2
    (ofEquiv_lowerBlockGL_mem_relativeElementarySubgroup e hz)
  rw [map_mul, map_inv, ← QuotientGroup.eq, ← sub_add_cancel y y', ← sub_add_cancel z z',
    upperBlockGL_add, lowerBlockGL_add]
  simp only [map_mul, QuotientGroup.mk_mul, h₁, h₂, h₃, one_mul]

/-- An invertible matrix of size `n + 1` which is congruent to the identity modulo `I` and has last
row `(0, 1)` has the class in `K₁(R, I)` of an invertible matrix of size `n`. -/
private theorem exists_mk_of_eq_of_row_eq {n : ℕ} {g : GL (Fin n ⊕ Fin 1) R}
    (hg : ofEquiv R finSumFinEquiv g ∈ congruenceSubgroup I)
    (hrow : (g : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R).row (.inr 0) =
      Sum.elim (0 : Fin n → R) (fun _ : Fin 1 ↦ 1)) :
    ∃ (h : GL (Fin n) R) (hh : of R n h ∈ congruenceSubgroup I),
      mk I ⟨_, hh⟩ = mk I ⟨_, hg⟩ := by
  have hg' := (ofEquiv_mem_congruenceSubgroup_iff _).1 hg
  have h₂₁ : (g : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R).toBlocks₂₁ = 0 := by
    ext i j
    rw [Subsingleton.elim i 0]
    exact congrFun hrow (.inl j)
  have h₂₂ : (g : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R).toBlocks₂₂ = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact congrFun hrow (.inr 0)
  -- `g = (h ⊕ 1) U(h⁻¹ Y)`, where `Y` is the upper right block.
  have hfac := g.eq_fromBlocksGL_mul_upperBlockGL h₂₁ h₂₂
  have hh : of R n (g.toBlocks₁₁GL h₂₁ h₂₂) ∈ congruenceSubgroup I :=
    of_mem_congruenceSubgroup_iff.2 fun i j ↦ by
      simpa [toBlocks₁₁, Matrix.one_apply] using hg' (.inl i) (.inl j)
  have hY := ofEquiv_upperBlockGL_mem_relativeElementarySubgroup (I := I)
    (finSumFinEquiv (m := n) (n := 1)) fun i j ↦ mem_asIdeal.1 <|
      mul_apply_mem_left (I := I.asIdeal)
        (A := (g : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R).toBlocks₁₂)
        (fun i j ↦ by simpa [toBlocks₁₂] using hg' (.inl i) (.inr j))
        (↑(g.toBlocks₁₁GL h₂₁ h₂₂)⁻¹ : Matrix (Fin n) (Fin n) R) i j
  refine ⟨g.toBlocks₁₁GL h₂₁ h₂₂, hh, mk_eq_mk_iff.2 ?_⟩
  rw [← inv_mul_eq_iff_eq_mul] at hfac
  have hof : of R n (g.toBlocks₁₁GL h₂₁ h₂₂) =
      ofEquiv R finSumFinEquiv (fromBlocksGL (g.toBlocks₁₁GL h₂₁ h₂₂, (1 : GL (Fin 1) R))) := by
    rw [ofEquiv_apply, ← stabilizeGL_eq_reindexGL_fromBlocksGL, of_stabilizeGL]
  dsimp only
  rwa [hof, ← map_inv, ← map_mul, hfac]

/-- **Normalised right inverses.** A unimodular row `w` with `w₀ ≡ 1` modulo `I` has a right inverse
congruent to `e₀`. -/
private theorem exists_dotProduct_eq_one_of_sub_mem {n : ℕ} [NeZero n] {w : Fin n → R}
    (hw : Module.IsUnimodular R w) (h₀ : w 0 - 1 ∈ I) :
    ∃ b : Fin n → R, (∀ i, b i - (Pi.single 0 1 : Fin n → R) i ∈ I) ∧ w ⬝ᵥ b = 1 := by
  obtain ⟨b, hb⟩ := Module.isUnimodular_pi_iff.1 hw
  refine ⟨fun i ↦ (Pi.single 0 1 : Fin n → R) i + b i * (1 - w 0), fun i ↦ ?_, ?_⟩
  · simpa using I.mul_mem_left (b i) _ (by simpa using neg_mem h₀ : 1 - w 0 ∈ I)
  · simp only [dotProduct, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, hb]
    simp [Pi.single_apply]

/-- **Row reduction modulo `I`.** A unimodular row `(a, d)` congruent to `(e₀, 0)` modulo `I` is
taken to `(0, 1)` by an elementary matrix `E`, and `(e₀, 0)` by an elementary matrix `W` such that
`W⁻¹ E` lies in `E_∞(R, I)`. -/
private theorem exists_vecMul_eq_of_sub_mem {n s : ℕ} [NeZero n] (hR : HasStableRangeLE R s)
    (hs : s ≤ n) {a : Fin n → R} {d : R}
    (hu : Module.IsUnimodular R (Sum.elim a fun _ : Fin 1 ↦ d))
    (ha : ∀ i, a i - (Pi.single 0 1 : Fin n → R) i ∈ I) (hd : d ∈ I) :
    ∃ W E : GL (Fin n ⊕ Fin 1) R, ofEquiv R finSumFinEquiv (W⁻¹ * E) ∈
        relativeElementarySubgroup I ∧
      Sum.elim (Pi.single 0 1 : Fin n → R) (fun _ : Fin 1 ↦ (0 : R)) ᵥ* (W : Matrix _ _ R) =
        Sum.elim (0 : Fin n → R) (fun _ : Fin 1 ↦ 1) ∧
      Sum.elim a (fun _ : Fin 1 ↦ d) ᵥ* (E : Matrix _ _ R) =
        Sum.elim (0 : Fin n → R) (fun _ : Fin 1 ↦ 1) := by
  have hu' : Module.IsUnimodular R (Fin.snoc (α := fun _ ↦ R) a d) := by
    obtain ⟨b, hb⟩ := Module.isUnimodular_pi_iff.1 hu
    refine Module.isUnimodular_pi_iff.2
      ⟨Fin.snoc (α := fun _ ↦ R) (fun i ↦ b (.inl i)) (b (.inr 0)), ?_⟩
    simpa [Fin.sum_univ_castSucc, Fintype.sum_sum_type] using hb
  -- Shorten `(a, d)` to `w = a + d c` with `c ≡ 0`, and take a right inverse `b ≡ e₀` of `w`.
  obtain ⟨c, hc', hw'⟩ := hR.exists_isUnimodular_add_mul_mem hs (I := I.asIdeal) hu'
    (by simpa using hd)
  have hc (i) : c i ∈ I := mem_asIdeal.1 (hc' i)
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hw'
  obtain ⟨b, hb, hw⟩ := exists_dotProduct_eq_one_of_sub_mem (I := I) hw' <| by
    simpa [add_sub_right_comm] using add_mem (ha 0) (I.mul_mem_right _ (c 0) hd)
  refine ⟨upperBlockGL (replicateCol (Fin 1) (Pi.single 0 1)) *
      lowerBlockGL (replicateRow (Fin 1) (-Pi.single 0 1)), _, ?_, ?_,
    sumElim_vecMul_lowerBlockGL_mul_upperBlockGL_mul_lowerBlockGL hw⟩
  · refine inv_mul_mem_relativeElementarySubgroup _ (fun _ j ↦ hc j) (fun i _ ↦ ?_) fun _ j ↦ ?_
    · simpa [mul_sub, sub_right_comm] using sub_mem (hb i) (I.mul_mem_left (b i) _ hd)
    · convert neg_mem (add_mem (ha j) (I.mul_mem_right _ (c j) hd)) using 1
      simp only [Matrix.sub_apply, replicateRow_apply, Pi.neg_apply]
      abel
  · -- the case `a = b = e₀`, `c = 0`, `d = 0` of the reduction of `(a, d)`
    simpa [← Pi.neg_def] using
      sumElim_vecMul_lowerBlockGL_mul_upperBlockGL_mul_lowerBlockGL (κ := Fin 1)
        (a := (Pi.single 0 1 : Fin n → R)) (b := Pi.single 0 1) (c := 0) (d := 0) (by simp)

/-- One step of surjective stability: an invertible matrix of size `n + 1` congruent to the identity
modulo `I` has the class in `K₁(R, I)` of one of size `n`, when `n` is at least the stable range. -/
private theorem exists_mk_of_eq_succ {n s : ℕ} (hR : HasStableRangeLE R s) (hs : s ≤ n)
    {g : GL (Fin n ⊕ Fin 1) R} (hg : ofEquiv R finSumFinEquiv g ∈ congruenceSubgroup I) :
    ∃ (h : GL (Fin n) R) (hh : of R n h ∈ congruenceSubgroup I),
      mk I ⟨_, hh⟩ = mk I ⟨_, hg⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- a ring of stable range zero is trivial
    have := hasStableRangeLE_zero_iff.1 (Nat.le_zero.1 hs ▸ hR)
    refine ⟨1, by simp, congrArg (mk I) (Subtype.ext ?_)⟩
    simp [show g = 1 from Units.ext (Subsingleton.elim _ _)]
  have : NeZero n := ⟨hn.ne'⟩
  have hg' := (ofEquiv_mem_congruenceSubgroup_iff _).1 hg
  have hrow : (g : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R).row (.inl 0) =
      Sum.elim (fun j ↦ g (.inl 0) (.inl j)) (fun _ : Fin 1 ↦ g (.inl 0) (.inr 0)) := by
    ext (j | j)
    · simp
    · simp [Subsingleton.elim j 0]
  obtain ⟨W, E, hWE, hW, hE⟩ := exists_vecMul_eq_of_sub_mem (I := I) hR hs
    (by rw [← hrow]; exact g.isUnimodular_apply (.inl 0))
    (fun i ↦ by simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hg' (.inl 0) (.inl i))
    (by simpa using hg' (.inl 0) (.inr 0))
  -- `W⁻¹ g E` is congruent to the identity, being the product of `W⁻¹ g W` and `W⁻¹ E`.
  have hH : ofEquiv R finSumFinEquiv (W⁻¹ * g * E) ∈ congruenceSubgroup I := by
    rw [show W⁻¹ * g * E = W⁻¹ * g * W * (W⁻¹ * E) by group, map_mul]
    refine mul_mem ?_ (relativeElementarySubgroup_le_congruenceSubgroup hWE)
    simpa using (inferInstance : (congruenceSubgroup I).Normal).conj_mem _ hg
      (ofEquiv R finSumFinEquiv W⁻¹)
  -- Its last row is `(0, 1) W⁻¹ g E = (e₀, 0) g E = (a, d) E = (0, 1)`.
  have hWinv : Sum.elim (0 : Fin n → R) (fun _ : Fin 1 ↦ 1) ᵥ* (↑W⁻¹ : Matrix _ _ R) =
      Sum.elim (Pi.single 0 1 : Fin n → R) (fun _ : Fin 1 ↦ (0 : R)) := by
    rw [← hW, vecMul_vecMul, Units.mul_inv, vecMul_one]
  have hsingle₀ : Sum.elim (Pi.single 0 1 : Fin n → R) (fun _ : Fin 1 ↦ (0 : R)) =
      Pi.single (.inl 0) 1 :=
    Sum.elim_single_zero 0 1
  have hsingle₁ : Sum.elim (0 : Fin n → R) (fun _ : Fin 1 ↦ 1) = Pi.single (.inr 0) 1 := by
    ext (j | j) <;> simp [Pi.single_apply, eq_iff_true_of_subsingleton]
  have hHrow : ((W⁻¹ * g * E : GL (Fin n ⊕ Fin 1) R) :
      Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R).row (.inr 0) =
      Sum.elim (0 : Fin n → R) (fun _ : Fin 1 ↦ 1) := by
    rw [← single_one_vecMul, ← hsingle₁, Units.val_mul, Units.val_mul, ← vecMul_vecMul,
      ← vecMul_vecMul, hWinv, hsingle₀, single_one_vecMul, hrow, hE]
  obtain ⟨h, hh, hmk⟩ := exists_mk_of_eq_of_row_eq hH hHrow
  refine ⟨h, hh, hmk.trans ?_⟩
  rw [← mk_mul_mul_inv hg (ofEquiv R finSumFinEquiv W⁻¹), mk_eq_mk_iff]
  have : (W⁻¹ * g * E)⁻¹ * (W⁻¹ * g * W) = (W⁻¹ * E)⁻¹ := by group
  simp only [← map_mul, ← map_inv, inv_inv, this]
  rw [map_inv]
  exact inv_mem hWE

/-- **Surjective stability for relative `K₁`.** If `R` has Bass stable range at most `s` and
`s ≤ m`, every class of `K₁(R, I)` is the class of an invertible `m × m` matrix congruent to the
identity modulo `I`. -/
theorem exists_mk_of_eq_of_hasStableRangeLE {s m : ℕ} (hR : HasStableRangeLE R s) (hs : s ≤ m)
    (x : idealAlgebraicK1 I) :
    ∃ (u : GL (Fin m) R) (hu : of R m u ∈ congruenceSubgroup I), mk I ⟨_, hu⟩ = x := by
  suffices H : ∀ (k : ℕ) (g : GL (Fin (m + k)) R) (hg : of R (m + k) g ∈ congruenceSubgroup I),
      ∃ (u : GL (Fin m) R) (hu : of R m u ∈ congruenceSubgroup I),
        mk I ⟨_, hu⟩ = mk I ⟨_, hg⟩ by
    obtain ⟨n, u, hu, rfl⟩ := exists_mk_of x
    simpa using H n (stabilizeGL R (Nat.le_add_left n m) u) (by rwa [of_stabilizeGL])
  intro k
  induction k with
  | zero => exact fun g hg ↦ ⟨g, hg, rfl⟩
  | succ k ih =>
    rw [← Nat.add_assoc]
    intro g hg
    have hg' : of R (m + k + 1) g =
        ofEquiv R finSumFinEquiv (finSumFinEquiv.symm.reindexGL R g) := by simp
    simp only [hg'] at hg ⊢
    obtain ⟨h, hh, hgh⟩ := exists_mk_of_eq_succ hR (hs.trans (Nat.le_add_right m k)) hg
    obtain ⟨u, hu, huh⟩ := ih h hh
    exact ⟨u, hu, huh.trans hgh⟩

/-- Over a ring of Bass stable range at most one, every class of `K₁(R, I)` is the class of a unit
`u ≡ 1 mod I`. -/
theorem ofUnits_surjective_of_hasStableRangeLE_one (hR : HasStableRangeLE R 1) :
    Function.Surjective (ofUnits I) := by
  intro x
  obtain ⟨u, hu, rfl⟩ := exists_mk_of_eq_of_hasStableRangeLE hR le_rfl x
  obtain ⟨a, rfl⟩ := GeneralLinearGroup.scalar_surjective u
  exact ⟨⟨a, of_scalar_mem_congruenceSubgroup_iff.1 hu⟩, ofUnits_apply _⟩

end idealAlgebraicK1

/-- Over a commutative ring of Bass stable range at most one, `SK₁(A, I)` is trivial. -/
theorem specialIdealAlgebraicK1_eq_bot_of_hasStableRangeLE_one {A : Type*} [CommRing A]
    {I : TwoSidedIdeal A} (hA : HasStableRangeLE A 1) : specialIdealAlgebraicK1 I = ⊥ :=
  specialIdealAlgebraicK1_eq_bot_iff_ofUnits_surjective.2
    (idealAlgebraicK1.ofUnits_surjective_of_hasStableRangeLE_one hA)

end TauCeti
