/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import TauCeti.GroupTheory.FreeGroup.ConjugateBasis
import TauCeti.GroupTheory.FreeGroup.PingPong
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Free groups of countable rank are linear over `ℤ`

The matrices `A = [[1, 2], [0, 1]]` and `B = [[1, 0], [2, 1]]` freely generate a free subgroup of
rank two of `SL(2, ℤ)` (Sanov). The proof is ping-pong on `ℤ²`: every nonzero power of `A` maps
the cone `{|x| < |y|}` into the cone `{|y| < |x|}`, and every nonzero power of `B` does the
reverse. In Mathlib's vocabulary, `A` and `B` are the transvections
`Matrix.SpecialLinearGroup.transvection` with parameter `2` at the positions `(0, 1)` and
`(1, 0)`.

The conjugates `Bᵏ A B⁻ᵏ`, for an indexed family of exponents `k : ι → ℤ`, freely generate a free
subgroup (meaning their `FreeGroup.lift` is injective) if and only if `k` is injective. Hence every
free group of countable rank embeds in `SL(2, ℤ)`.

Linearity over the Noetherian ring `ℤ` is the input from which equational Noetherianity of free
groups of finite rank follows, through the Hilbert basis theorem.

## Main results

* `TauCeti.injective_freeGroup_lift_transvection_of_two_le_abs`: Sanov's theorem, in the general
  form over a linearly ordered commutative ring: the transvections with parameters `c`, `d`,
  `2 ≤ |c|`, `2 ≤ |d|`, freely generate a free subgroup of `SL(2, R)`.
* `TauCeti.injective_freeGroup_lift_conj_transvection_iff_of_two_le_abs`: the conjugates
  `Bᵏ⁽ⁱ⁾ A B⁻ᵏ⁽ⁱ⁾` freely generate a free subgroup of `SL(2, R)` (have injective `FreeGroup.lift`)
  if and only if `k` is injective.
* `TauCeti.injective_freeGroup_lift_transvection_two`: Sanov's theorem, `A` and `B` freely
  generate a free subgroup of `SL(2, ℤ)`.
* `TauCeti.injective_freeGroup_lift_conj_transvection_two_iff`: the conjugates `Bᵏ⁽ⁱ⁾ A B⁻ᵏ⁽ⁱ⁾`
  freely generate a free subgroup of `SL(2, ℤ)` if and only if `k` is injective.
* `TauCeti.exists_injective_freeGroup_SL`: every free group of countable rank embeds in
  `SL(2, ℤ)`.

## References

* I. N. Sanov, *A property of a representation of a free group*, Doklady Akad. Nauk SSSR 57
  (1947), 657–659.
* P. de la Harpe, *Topics in geometric group theory*, University of Chicago Press, 2000,
  §II.B.
* G. Baumslag, A. Myasnikov, V. Remeslennikov, *Algebraic geometry over groups I. Algebraic sets
  and ideal theory*, J. Algebra 219 (1999), §2.2 (free groups are linear, hence equationally
  Noetherian).
-/

public section

open scoped Pointwise MatrixGroups

open Matrix.SpecialLinearGroup

namespace TauCeti

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A nonzero power of the transvection with parameter `c`, `2 ≤ |c|`, at `(i, j)` maps the cone
`{|v i| < |v j|}` of `R²` into the opposite cone `{|v j| < |v i|}`. -/
private lemma transvection_zpow_smul_subset {i j : Fin 2} (hij : i ≠ j) {c : R} (hc : 2 ≤ |c|)
    {n : ℤ} (hn : n ≠ 0) :
    transvection hij c ^ n • {v : Fin 2 → R | |v i| < |v j|} ⊆
      {v : Fin 2 → R | |v j| < |v i|} := by
  rintro _ ⟨v, hv, rfl⟩
  simp only [Set.mem_ofPred_eq] at hv ⊢
  -- The `n`-th power is the transvection with parameter `n * c`, which adds `n * c * v j` to
  -- the `i`-th coordinate and leaves the `j`-th coordinate unchanged.
  rw [transvection_zpow, transvection_smul_apply_self, transvection_smul_apply_of_ne _ _ _ hij.symm,
    zsmul_eq_mul]
  have hn' : (1 : R) ≤ |(n : R)| := by exact_mod_cast Int.one_le_abs hn
  have h2 : 2 * |v j| ≤ |n * c * v j| := by
    rw [abs_mul, abs_mul]
    have h4 : 2 ≤ |(n : R)| * |c| := by nlinarith [abs_nonneg c]
    nlinarith [abs_nonneg (v j)]
  have h3 : |n * c * v j| ≤ |v i + n * c * v j| + |-v i| := by
    simpa using abs_add_le (v i + n * c * v j) (-v i)
  rw [abs_neg] at h3
  linarith

variable (R) in
omit [IsStrictOrderedRing R] in
/-- The cone `{|v 1| < |v 0|}` of `R²` meets the opposite cone in no point. -/
private lemma disjoint_cones :
    Disjoint {v : Fin 2 → R | |v 1| < |v 0|} {v : Fin 2 → R | |v 0| < |v 1|} :=
  Set.disjoint_left.mpr fun _ h h' => by
    simp only [Set.mem_ofPred_eq] at h h'
    exact lt_asymm h h'

/-- **Sanov's theorem**, in the general form over a linearly ordered commutative ring `R`: for
`c, d : R` with `2 ≤ |c|` and `2 ≤ |d|`, the matrices `[[1, c], [0, 1]]` and `[[1, 0], [d, 1]]`
freely generate a free subgroup of rank two of `SL(2, R)`. -/
theorem injective_freeGroup_lift_transvection_of_two_le_abs {c d : R} (hc : 2 ≤ |c|)
    (hd : 2 ≤ |d|) :
    Function.Injective (FreeGroup.lift ![transvection (zero_ne_one : (0 : Fin 2) ≠ 1) c,
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) d]) :=
  FreeGroup.injective_lift_of_ping_pong_pair ⟨![1, 0], by simp⟩ (disjoint_cones R)
    (fun _ hn => transvection_zpow_smul_subset _ hc hn)
    (fun _ hn => transvection_zpow_smul_subset _ hd hn)

/-- For a family of exponents `k : ι → ℤ`, the conjugates `Bᵏ⁽ⁱ⁾ A B⁻ᵏ⁽ⁱ⁾` of
`A = [[1, c], [0, 1]]` by powers of `B = [[1, 0], [d, 1]]`, with `2 ≤ |c|` and `2 ≤ |d|`, freely
generate a free subgroup of `SL(2, R)` (that is, their `FreeGroup.lift` is injective) if and only
if `k` is injective. -/
theorem injective_freeGroup_lift_conj_transvection_iff_of_two_le_abs {ι : Type*} {k : ι → ℤ}
    {c d : R} (hc : 2 ≤ |c|) (hd : 2 ≤ |d|) :
    Function.Injective (FreeGroup.lift fun i =>
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) d ^ k i *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) c *
          (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) d ^ k i)⁻¹) ↔
      Function.Injective k :=
  injective_freeGroup_lift_conj_zpow_iff
    (injective_freeGroup_lift_transvection_of_two_le_abs hc hd)

/-- **Sanov's theorem.** The matrices `[[1, 2], [0, 1]]` and `[[1, 0], [2, 1]]` freely generate
a free subgroup of rank two of `SL(2, ℤ)`. This is the case `R = ℤ`, `c = d = 2` of
`injective_freeGroup_lift_transvection_of_two_le_abs`. -/
theorem injective_freeGroup_lift_transvection_two :
    Function.Injective (FreeGroup.lift ![transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ),
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)]) :=
  injective_freeGroup_lift_transvection_of_two_le_abs (by norm_num) (by norm_num)

/-- For a family of exponents `k : ι → ℤ`, the conjugates `Bᵏ⁽ⁱ⁾ A B⁻ᵏ⁽ⁱ⁾` of
`A = [[1, 2], [0, 1]]` by powers of `B = [[1, 0], [2, 1]]` freely generate a free subgroup of
`SL(2, ℤ)` (that is, their `FreeGroup.lift` is injective) if and only if `k` is injective. This is
the case `R = ℤ`, `c = d = 2` of `injective_freeGroup_lift_conj_transvection_iff_of_two_le_abs`. -/
theorem injective_freeGroup_lift_conj_transvection_two_iff {ι : Type*} {k : ι → ℤ} :
    Function.Injective (FreeGroup.lift fun i =>
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ) ^ k i *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ) *
          (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ) ^ k i)⁻¹) ↔
      Function.Injective k :=
  injective_freeGroup_lift_conj_transvection_iff_of_two_le_abs (by norm_num) (by norm_num)

/-- **Free groups of countable rank are linear over `ℤ`.** Every free group on a countable basis
embeds in `SL(2, ℤ)`. -/
theorem exists_injective_freeGroup_SL (ι : Type*) [Countable ι] :
    ∃ f : FreeGroup ι →* SL(2, ℤ), Function.Injective f := by
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat ι
  exact ⟨_, injective_freeGroup_lift_conj_transvection_two_iff.2 (Nat.cast_injective.comp hk)⟩

end TauCeti
