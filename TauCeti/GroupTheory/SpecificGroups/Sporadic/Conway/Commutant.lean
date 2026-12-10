/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.MinimalVectors

/-!
# The commutant of the stabilizer of a minimal vector in `Co₀`

Let `Λ ⊆ ℚ²⁴` be the Leech lattice, with its form `B`, and let `v` be a minimal vector of `Λ`,
a vector of norm `4`. The stabilizer `H` of `v` in `Co₀ = Aut(Λ)` is classically the second
Conway group `Co₂`. This file determines the commutant of `H` on `ℚ²⁴`: a rational endomorphism
commutes with every element of `H` exactly when it has the form

```text
x ↦ a x + b B(x, v) v,
```

a combination of the identity and the orthogonal projection onto `v`. There are two
consequences.

* The bilinear forms on `ℚ²⁴` invariant under `H` are the combinations of `B` and of
  `(x, y) ↦ B(x, v) B(y, v)`. Both are symmetric, so there is no nonzero invariant alternating
  form, and the invariant symmetric forms are spanned by these two. The symmetric forms make up
  the representation `300_x` of Höhn and Seysen, and this is the part of their Lemma 2.1 about
  it: the vectors of `300_x` fixed by the centralizer of a short involution are spanned by `1`
  and `λ_r ⊗ λ_r`. That centralizer acts on `300_x` through the stabilizer of the pair
  `{v, -v}`, which contains `H`.
* The subspaces of `ℚ²⁴` invariant under `H` are `0`, the line `ℚ v`, its orthogonal complement
  and `ℚ²⁴`. So `ℚ²⁴ = ℚ v ⊕ v^⊥` with `H` acting irreducibly on `v^⊥`, of dimension `23`.

The stabilizer is not introduced as a subgroup: the statements quantify over the isometries `g`
of `Λ` with `g v = v`. Its identification with the model `TauCeti.Sporadic.Co2` is not proved
here.

## The argument

Since `Co₀` is transitive on the minimal vectors
(`TauCeti.Sporadic.Co0.exists_apply_eq_of_mem_vectorsOfNorm_four`), it suffices to treat
`v = (4, 4, 0, …, 0) / 2 = 2 (e₀ + e₁)`. Let `A` commute with its stabilizer.

* The coordinate permutations in the automorphism group of the Golay code fixing `0` and `1`
  fix `v`, and that group is 5-transitive. The sign changes at Golay codewords vanishing at `0`
  and `1` fix `v` too. Commuting with these forces `A eᵢ = d eᵢ` for `i ≠ 0, 1` and
  `A e₀ = α e₀ + β e₁`, and commuting with a Golay automorphism exchanging `0` and `1` gives
  `A e₁ = β e₀ + α e₁`.
* With `ξ` Conway's isometry of the standard sextet, negated on the tetrad `{0, 1, 2, 3}`, and
  `σ` a Golay automorphism carrying `(0, 1, 2, 3)` to `(2, 3, 0, 1)`, the isometry `π_σ ξ` fixes
  `v`. Commuting with it gives `α - β = d`, so `A x = d x + (β / 2) (x₀ + x₁) v`.

The invariant bilinear forms are the forms `B(A ·, ·)` with `A` in the commutant, the form `B`
being nondegenerate and invariant. For an invariant subspace `W`, the form `B` being positive
definite, the projection onto `W` along its orthogonal complement lies in the commutant, and an
idempotent `a + b B(·, v) v` is one of `0`, `B(·, v) v / 4`, `1 - B(·, v) v / 4` and `1`.

## Main declarations

* `TauCeti.Sporadic.Co0.forall_apply_comm_iff_of_mem_vectorsOfNorm_four`: the commutant of the
  stabilizer of a minimal vector.
* `TauCeti.Sporadic.Co0.forall_apply_apply_eq_iff_of_mem_vectorsOfNorm_four`: the bilinear forms
  invariant under the stabilizer of a minimal vector.
* `TauCeti.Sporadic.Co0.eq_bot_or_eq_span_singleton_or_eq_orthogonal_or_eq_top_of_forall_apply_mem`:
  the subspaces invariant under the stabilizer of a minimal vector.

## References

* G. Höhn and M. Seysen, *The Order of the Monster Finite Simple Group*, arXiv:2508.01037,
  Lemma 2.1.
* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice BinaryGolay MulAction Matrix

namespace Co0

/-! ### The monomial part of the stabilizer -/

variable {A : Module.End ℚ (Fin 24 → ℚ)}

/-- The matrix of an endomorphism commuting with a coordinate permutation is invariant under
the permutation. -/
private theorem apply_single_perm_of_comm
    {σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup}
    (h : ∀ x, A (coordPermHom σ x) = coordPermHom σ (A x)) (i j : Fin 24) :
    A (Pi.single ((σ : Equiv.Perm (Fin 24)) j) 1) ((σ : Equiv.Perm (Fin 24)) i) =
      A (Pi.single j 1) i := by
  rw [← coordPermHom_single, h, coordPermHom_apply, Equiv.symm_apply_apply]

/-- An entry of the matrix of an endomorphism commuting with a sign change vanishes when the
sign change has different signs at its two indices. -/
private theorem apply_single_eq_zero_of_comm {c : Multiplicative BinaryGolay.code.toAddSubgroup}
    (h : ∀ x, A (signChangeHom c x) = signChangeHom c (A x)) {i j : Fin 24}
    (hij : (c.toAdd : Fin 24 → ZMod 2) i ≠ (c.toAdd : Fin 24 → ZMod 2) j) :
    A (Pi.single j 1) i = 0 := by
  have h' := congrFun (h (Pi.single j 1)) i
  rw [signChangeHom_single, signChangeHom_apply] at h'
  by_cases hi : (c.toAdd : Fin 24 → ZMod 2) i = 0 <;>
    by_cases hj : (c.toAdd : Fin 24 → ZMod 2) j = 0
  · exact absurd (hi.trans hj.symm) hij
  · rw [ite_eq_right hj, ite_eq_left hi, Pi.single_neg, map_neg, Pi.neg_apply] at h'
    linarith
  · rw [ite_eq_left hj, ite_eq_right hi] at h'
    linarith
  · exact absurd (((c.toAdd : Fin 24 → ZMod 2) i).eq_zero_or_eq_one.resolve_left hi |>.trans
      (((c.toAdd : Fin 24 → ZMod 2) j).eq_zero_or_eq_one.resolve_left hj).symm) hij

/-- The automorphism group of the Golay code carries any `n ≤ 5` distinct coordinates to any
other `n` distinct coordinates. -/
private theorem exists_permutationAut_apply_eq {n : ℕ} (hn : n ≤ 5) (p q : Fin n ↪ Fin 24) :
    ∃ σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup,
      ∀ k, (σ : Equiv.Perm (Fin 24)) (p k) = q k := by
  have : IsMultiplyPretransitive (AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup)
      (Fin 24) n := isMultiplyPretransitive_of_le (n := 5) hn (by simp)
  obtain ⟨σ, hσ⟩ := exists_smul_eq (AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup) p q
  refine ⟨σ, fun k ↦ ?_⟩
  have h := DFunLike.congr_fun hσ k
  rwa [smul_apply, Subgroup.smul_def, Equiv.Perm.smul_def] at h

/-- A Golay automorphism fixing the coordinates `0` and `1` and carrying `2` to a given
coordinate other than `0` and `1`. -/
private theorem exists_permutationAut_apply_two_eq {i : Fin 24} (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    ∃ σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup,
      (σ : Equiv.Perm (Fin 24)) 0 = 0 ∧ (σ : Equiv.Perm (Fin 24)) 1 = 1 ∧
        (σ : Equiv.Perm (Fin 24)) 2 = i := by
  have hinj : Function.Injective ![0, 1, i] := by
    have hi0' := hi0.symm
    have hi1' := hi1.symm
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨σ, hσ⟩ := exists_permutationAut_apply_eq (n := 3) (by norm_num)
    ⟨![0, 1, 2], by decide⟩ ⟨![0, 1, i], hinj⟩
  exact ⟨σ, hσ 0, hσ 1, hσ 2⟩

/-- A Golay automorphism fixing the coordinates `0` and `1` and carrying `2` and `3` to two
given distinct coordinates other than `0` and `1`. -/
private theorem exists_permutationAut_apply_two_eq_apply_three_eq {i k : Fin 24} (hi0 : i ≠ 0)
    (hi1 : i ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hki : k ≠ i) :
    ∃ σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup,
      (σ : Equiv.Perm (Fin 24)) 0 = 0 ∧ (σ : Equiv.Perm (Fin 24)) 1 = 1 ∧
        (σ : Equiv.Perm (Fin 24)) 2 = i ∧ (σ : Equiv.Perm (Fin 24)) 3 = k := by
  have hinj : Function.Injective ![0, 1, i, k] := by
    have hi0' := hi0.symm
    have hi1' := hi1.symm
    have hk0' := hk0.symm
    have hk1' := hk1.symm
    have hki' := hki.symm
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨σ, hσ⟩ := exists_permutationAut_apply_eq (n := 4) (by norm_num)
    ⟨![0, 1, 2, 3], by decide⟩ ⟨![0, 1, i, k], hinj⟩
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3⟩

/-- A Golay codeword vanishing at the coordinates `0`, `1` and `3` and not at `2`: the third row
of the generator matrix. -/
private theorem exists_code_apply :
    ∃ c : Multiplicative BinaryGolay.code.toAddSubgroup,
      (c.toAdd : Fin 24 → ZMod 2) 0 = 0 ∧ (c.toAdd : Fin 24 → ZMod 2) 1 = 0 ∧
        (c.toAdd : Fin 24 → ZMod 2) 2 = 1 ∧ (c.toAdd : Fin 24 → ZMod 2) 3 = 0 := by
  have h : ∀ k : Fin 12, (Pi.single 2 1 ᵥ* generator) (Fin.castAdd 12 k) =
      (Pi.single 2 1 : Fin 12 → ZMod 2) k := fun k ↦ by
    rw [vecMul_generator, Fin.append_left]
  exact ⟨Multiplicative.ofAdd ⟨Pi.single 2 1 ᵥ* generator,
    code_def ▸ Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩⟩, (h 0).trans (by decide),
    (h 1).trans (by decide), (h 2).trans (by decide), (h 3).trans (by decide)⟩

/-! ### The commutant of the monomial part -/

/-- The hypothesis of this section: `A` commutes with every isometry of the Leech lattice fixing
the minimal vector `(4, 4, 0, …, 0) / 2`. -/
private abbrev CommutesWithStabilizer (A : Module.End ℚ (Fin 24 → ℚ)) : Prop :=
  ∀ g : Co0, g ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) =
      (2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) → ∀ x, A (g x) = g (A x)

/-- A coordinate permutation fixing `0` and `1` fixes `(4, 4, 0, …, 0) / 2`. -/
private theorem comm_coordPermHom (hA : CommutesWithStabilizer A)
    {σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup}
    (h0 : (σ : Equiv.Perm (Fin 24)) 0 = 0) (h1 : (σ : Equiv.Perm (Fin 24)) 1 = 1)
    (x : Fin 24 → ℚ) : A (coordPermHom σ x) = coordPermHom σ (A x) :=
  hA _ (by rw [map_smul, map_add, coordPermHom_single, coordPermHom_single, h0, h1]) x

/-- The sign change at a Golay codeword vanishing at `0` and `1` fixes `(4, 4, 0, …, 0) / 2`. -/
private theorem comm_signChangeHom (hA : CommutesWithStabilizer A)
    {c : Multiplicative BinaryGolay.code.toAddSubgroup}
    (h0 : (c.toAdd : Fin 24 → ZMod 2) 0 = 0) (h1 : (c.toAdd : Fin 24 → ZMod 2) 1 = 0)
    (x : Fin 24 → ℚ) : A (signChangeHom c x) = signChangeHom c (A x) :=
  hA _ (by rw [map_smul, map_add, signChangeHom_single, signChangeHom_single, ite_eq_left h0,
    ite_eq_left h1]) x

/-- The columns of `A` away from `0` and `1`: `A eᵢ = d eᵢ` with `d` the entry at `(2, 2)`. -/
private theorem apply_single_of_ne (hA : CommutesWithStabilizer A) {i : Fin 24} (hi0 : i ≠ 0)
    (hi1 : i ≠ 1) : A (Pi.single i 1) = A (Pi.single 2 1) 2 • Pi.single i 1 := by
  obtain ⟨c, hc0, hc1, hc2, hc3⟩ := exists_code_apply
  have hc := comm_signChangeHom hA hc0 hc1
  -- A Golay automorphism `σ` fixing `0` and `1` with `σ 2 = i` carries the column `2` to the
  -- column `i`.
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_permutationAut_apply_two_eq hi0 hi1
  have hσ (k : Fin 24) := apply_single_perm_of_comm (comm_coordPermHom hA hσ0 hσ1) k 2
  rw [hσ2] at hσ
  funext k
  rw [Pi.smul_apply, smul_eq_mul]
  obtain rfl | hki := eq_or_ne k i
  · have h := hσ 2
    rw [hσ2] at h
    rw [h, Pi.single_eq_same, mul_one]
  rw [Pi.single_eq_of_ne hki, mul_zero]
  obtain rfl | hk0 := eq_or_ne k 0
  · have h := hσ 0
    rw [hσ0] at h
    rw [h, apply_single_eq_zero_of_comm hc (by rw [hc0, hc2]; decide)]
  obtain rfl | hk1 := eq_or_ne k 1
  · have h := hσ 1
    rw [hσ1] at h
    rw [h, apply_single_eq_zero_of_comm hc (by rw [hc1, hc2]; decide)]
  -- An off-diagonal entry away from `0` and `1`: move `2` to `i` and `3` to `k`.
  obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ :=
    exists_permutationAut_apply_two_eq_apply_three_eq hi0 hi1 hk0 hk1 hki
  have h := apply_single_perm_of_comm (comm_coordPermHom hA hτ0 hτ1) 3 2
  rw [hτ2, hτ3] at h
  rw [h, apply_single_eq_zero_of_comm hc (by rw [hc3, hc2]; decide)]

/-- The column `0` of `A` is supported on the coordinates `0` and `1`. -/
private theorem apply_single_zero (hA : CommutesWithStabilizer A) :
    A (Pi.single 0 1) =
      A (Pi.single 0 1) 0 • Pi.single 0 1 + A (Pi.single 0 1) 1 • Pi.single 1 1 := by
  obtain ⟨c, hc0, hc1, hc2, -⟩ := exists_code_apply
  funext k
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  obtain rfl | hk0 := eq_or_ne k 0
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_one, mul_zero, add_zero]
  obtain rfl | hk1 := eq_or_ne k 1
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_one, mul_zero, zero_add]
  -- A Golay automorphism fixing `0` and `1` carries the entry at `(2, 0)` to the one at `(k, 0)`.
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_permutationAut_apply_two_eq hk0 hk1
  have h := apply_single_perm_of_comm (comm_coordPermHom hA hσ0 hσ1) 2 0
  rw [hσ0, hσ2] at h
  rw [h, apply_single_eq_zero_of_comm (comm_signChangeHom hA hc0 hc1) (by rw [hc0, hc2]; decide),
    Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1, mul_zero, mul_zero, add_zero]

/-- The column `1` of `A` is the column `0` with the coordinates `0` and `1` exchanged. -/
private theorem apply_single_one (hA : CommutesWithStabilizer A) :
    A (Pi.single 1 1) =
      A (Pi.single 0 1) 1 • Pi.single 0 1 + A (Pi.single 0 1) 0 • Pi.single 1 1 := by
  obtain ⟨σ, hσ⟩ := exists_permutationAut_apply_eq (n := 2) (by norm_num)
    ⟨![0, 1], by decide⟩ ⟨![1, 0], by decide⟩
  have hσ0 : (σ : Equiv.Perm (Fin 24)) 0 = 1 := hσ 0
  have hσ1 : (σ : Equiv.Perm (Fin 24)) 1 = 0 := hσ 1
  have h := hA (coordPermHom σ) (by
    rw [map_smul, map_add, coordPermHom_single, coordPermHom_single, hσ0, hσ1, add_comm])
    (Pi.single 0 1)
  rw [coordPermHom_single, hσ0] at h
  rw [h, congrArg (coordPermHom σ) (apply_single_zero hA), map_add, map_smul, map_smul,
    coordPermHom_single, coordPermHom_single, hσ0, hσ1, add_comm]

/-! ### Conway's isometry -/

/-- Conway's isometry of the standard sextet, negated on the tetrad `{0, 1, 2, 3}`, on a
coordinate vector of that tetrad. -/
private theorem sextetIsometry_standardSextet_single {i : Fin 24} (hi : standardSextet i = 0) :
    sextetIsometry isSextet_standardSextet 0 (Pi.single i 1) =
      (1 / 2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) -
        Pi.single i 1 := by
  have hτ : ∀ l : Fin 24, standardSextet l = 0 ↔ l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by
    rw [standardSextet_def]
    decide
  funext l
  rw [sextetIsometry_single, hi]
  by_cases hl : standardSextet l = 0
  · rw [ite_eq_left hl, ite_eq_left hl.symm]
    rcases (hτ l).mp hl with rfl | rfl | rfl | rfl <;> simp
  · have hl' : ¬(l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) := fun h ↦ hl ((hτ l).mpr h)
    have hli : l ≠ i := fun h ↦ hl (h ▸ hi)
    simp only [not_or] at hl'
    rw [ite_eq_right hl, ite_eq_right (Ne.symm hl)]
    simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hl'.1, Pi.single_eq_of_ne hl'.2.1,
      Pi.single_eq_of_ne hl'.2.2.1, Pi.single_eq_of_ne hl'.2.2.2]

/-- Conway's isometry ties the diagonal entry of `A` away from `0` and `1` to its entries at `0`
and `1`. -/
private theorem apply_single_zero_sub (hA : CommutesWithStabilizer A) :
    A (Pi.single 0 1) 0 - A (Pi.single 0 1) 1 = A (Pi.single 2 1) 2 := by
  obtain ⟨σ, hσ⟩ := exists_permutationAut_apply_eq (n := 4) (by norm_num)
    ⟨![0, 1, 2, 3], by decide⟩ ⟨![2, 3, 0, 1], by decide⟩
  have hσ0 : (σ : Equiv.Perm (Fin 24)) 0 = 2 := hσ 0
  have hσ1 : (σ : Equiv.Perm (Fin 24)) 1 = 3 := hσ 1
  have hσ2 : (σ : Equiv.Perm (Fin 24)) 2 = 0 := hσ 2
  have hσ3 : (σ : Equiv.Perm (Fin 24)) 3 = 1 := hσ 3
  have hτ : standardSextet 0 = 0 ∧ standardSextet 1 = 0 ∧ standardSextet 2 = 0 := by
    rw [standardSextet_def]
    decide
  -- The isometry `π_σ ξ` fixes `(4, 4, 0, …, 0) / 2`.
  have hg : (coordPermHom σ * sextetIsometry isSextet_standardSextet 0)
      ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) = (2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) := by
    rw [Isometry.mul_apply, map_smul, map_add, sextetIsometry_standardSextet_single hτ.1,
      sextetIsometry_standardSextet_single hτ.2.1]
    simp only [map_smul, map_add, map_sub, coordPermHom_single, hσ0, hσ1, hσ2, hσ3]
    module
  -- It carries `e₂` to `(e₀ + e₁ + e₂ + e₃) / 2 - e₀`.
  have he : (coordPermHom σ * sextetIsometry isSextet_standardSextet 0) (Pi.single 2 1) =
      (1 / 2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) -
        Pi.single 0 1 := by
    rw [Isometry.mul_apply, sextetIsometry_standardSextet_single hτ.2.2]
    simp only [map_smul, map_add, map_sub, coordPermHom_single, hσ0, hσ1, hσ2, hσ3]
    module
  -- Compare the two sides of the commutation relation at `e₂`, at the coordinate `1`.
  have h := hA _ hg (Pi.single 2 1)
  rw [he, apply_single_of_ne hA (by decide) (by decide), map_smul, he, map_sub, map_smul, map_add,
    map_add, map_add, apply_single_of_ne hA (i := 2) (by decide) (by decide),
    apply_single_of_ne hA (i := 3) (by decide) (by decide), apply_single_zero hA,
    apply_single_one hA] at h
  have h1 := congrFun h 1
  simp only [one_div, Fin.isValue, smul_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ne_eq,
    one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero, Pi.single_eq_same,
    mul_one, zero_add, Fin.reduceEq, add_zero, sub_zero] at h1
  linarith

/-! ### The commutant -/

/-- The pairing with `(4, 4, 0, …, 0) / 2` is the sum of the coordinates at `0` and `1`. -/
private theorem leechLattice_form_basePair (x : Fin 24 → ℚ) :
    leechLattice.form x ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) = x 0 + x 1 := by
  rw [leechLattice_form, ConstructionA.form_apply, dotProduct_smul, dotProduct_add,
    dotProduct_single, dotProduct_single]
  simp only [smul_eq_mul, mul_one]
  ring

/-- An endomorphism with the columns `A e₀ = α e₀ + β e₁`, `A e₁ = β e₀ + α e₁` and
`A eᵢ = (α - β) eᵢ` for `i ≠ 0, 1` is a combination of the identity and the projection onto
`(4, 4, 0, …, 0) / 2`. -/
private theorem apply_eq_of_apply_single {α β d : ℚ} (hd : α - β = d)
    (h0 : A (Pi.single 0 1) = α • Pi.single 0 1 + β • Pi.single 1 1)
    (h1 : A (Pi.single 1 1) = β • Pi.single 0 1 + α • Pi.single 1 1)
    (hi : ∀ i : Fin 24, i ≠ 0 → i ≠ 1 → A (Pi.single i 1) = d • Pi.single i 1)
    (x : Fin 24 → ℚ) :
    A x = d • x +
      (β / 2 * (x 0 + x 1)) • ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 24 → ℚ) := by
  have hA : A = d • LinearMap.id + (β / 2) •
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 24 ↦ ℚ) 0 +
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 24 ↦ ℚ) 1).smulRight
        ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 24 → ℚ) := by
    refine LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_single, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.add_apply, LinearMap.proj_apply, LinearMap.proj_apply]
    obtain rfl | hi0 := eq_or_ne i 0
    · rw [h0, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), ← hd]
      module
    obtain rfl | hi1 := eq_or_ne i 1
    · rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), ← hd]
      module
    · rw [hi i hi0 hi1, Pi.single_eq_of_ne hi0.symm, Pi.single_eq_of_ne hi1.symm]
      module
  rw [hA, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, LinearMap.add_apply, LinearMap.proj_apply, LinearMap.proj_apply,
    smul_smul]

/-- **The commutant of the stabilizer of `(4, 4, 0, …, 0) / 2`**: an endomorphism commuting
with it is a combination of the identity and the projection onto that vector. -/
private theorem exists_forall_apply_eq (hA : CommutesWithStabilizer A) :
    ∃ a b : ℚ, ∀ x, A x = a • x +
      (b * (x 0 + x 1)) • ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 24 → ℚ) :=
  ⟨_, _, apply_eq_of_apply_single (apply_single_zero_sub hA) (apply_single_zero hA)
    (apply_single_one hA) fun _ hi0 hi1 ↦ apply_single_of_ne hA hi0 hi1⟩

/-- The vector `(4, 4, 0, …, 0) / 2` is a minimal vector of the Leech lattice. -/
private theorem exists_mem_vectorsOfNorm_four_coe_eq :
    ∃ v ∈ leechLattice.vectorsOfNorm 4,
      (v : Fin 24 → ℚ) = (2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) := by
  obtain ⟨v, hv, hve⟩ :=
    leechPairVector_mem_image_vectorsOfNorm (show (0 : Fin 24) ≠ 1 by decide) 1 1
  refine ⟨v, hv, hve.trans (funext fun k ↦ ?_)⟩
  by_cases hk : k = 0 <;> by_cases hk' : k = 1 <;> norm_num [leechPairVector_apply, hk, hk']

/-- **The commutant of the stabilizer of a minimal vector in `Co₀`.** A rational endomorphism
`A` of the ambient space of the Leech lattice commutes with every isometry of the lattice fixing
a minimal vector `v` exactly when it is a combination `a + b B(·, v) v` of the identity and the
orthogonal projection onto `v`. -/
theorem forall_apply_comm_iff_of_mem_vectorsOfNorm_four {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    (∀ g : Co0, g (v : Fin 24 → ℚ) = v → ∀ x, A (g x) = g (A x)) ↔
      ∃ a b : ℚ, ∀ x, A x = a • x + (b * leechLattice.form x v) • (v : Fin 24 → ℚ) := by
  constructor
  · intro hA
    obtain ⟨v₀, hv₀, hv₀e⟩ := exists_mem_vectorsOfNorm_four_coe_eq
    obtain ⟨h, hh⟩ := exists_apply_eq_of_mem_vectorsOfNorm_four hv₀ hv
    -- The conjugate `h⁻¹ A h` commutes with the stabilizer of `(4, 4, 0, …, 0) / 2`.
    have hA' : CommutesWithStabilizer
        ((((h⁻¹ : Co0) : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)) : Module.End ℚ (Fin 24 → ℚ)) ∘ₗ A ∘ₗ
          ((h : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)) : Module.End ℚ (Fin 24 → ℚ))) := by
      intro g hg x
      have hgv : (h * g * h⁻¹) (v : Fin 24 → ℚ) = v := by
        rw [Isometry.mul_apply, Isometry.mul_apply, ← hh, Isometry.inv_apply,
          Isometry.symm_apply_apply, hv₀e, hg]
      have h' := hA _ hgv (h x)
      simp only [Isometry.mul_apply, Isometry.inv_apply, Isometry.symm_apply_apply] at h'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Isometry.coe_toLinearEquiv]
      rw [h']
      simp only [Isometry.inv_apply, Isometry.symm_apply_apply]
    obtain ⟨a, b, hab⟩ := exists_forall_apply_eq hA'
    refine ⟨a, b, fun x ↦ ?_⟩
    have hx := congrArg h (hab (h⁻¹ x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Isometry.coe_toLinearEquiv,
      Isometry.inv_apply, Isometry.apply_symm_apply] at hx
    rw [map_add, map_smul, map_smul, Isometry.apply_symm_apply, ← leechLattice_form_basePair,
      ← hv₀e, hh, ← Isometry.map_app h, Isometry.apply_symm_apply, hh] at hx
    exact hx
  · rintro ⟨a, b, hab⟩ g hg x
    rw [hab, hab, map_add, map_smul, map_smul, hg]
    nth_rewrite 1 [← hg]
    rw [Isometry.map_app]

/-! ### Invariant bilinear forms -/

/-- **The bilinear forms invariant under the stabilizer of a minimal vector in `Co₀`.** A
rational bilinear form on the ambient space of the Leech lattice is invariant under every
isometry of the lattice fixing a minimal vector `v` exactly when it is a combination of the form
`B` of the lattice and of `(x, y) ↦ B(x, v) B(y, v)`. -/
theorem forall_apply_apply_eq_iff_of_mem_vectorsOfNorm_four {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) {β : LinearMap.BilinForm ℚ (Fin 24 → ℚ)} :
    (∀ g : Co0, g (v : Fin 24 → ℚ) = v → ∀ x y, β (g x) (g y) = β x y) ↔
      ∃ a b : ℚ, ∀ x y, β x y =
        a * leechLattice.form x y + b * (leechLattice.form x v * leechLattice.form y v) := by
  have hB := leechLattice.form_nondegenerate
  constructor
  · intro hβ
    -- The form `β` is `B(A ·, ·)` for an endomorphism `A`, which commutes with the stabilizer.
    have hA : ∀ x y, leechLattice.form
        ((((leechLattice.form.toDual hB).symm : _ →ₗ[ℚ] _) ∘ₗ β) x) y = β x y := fun x y ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.BilinForm.apply_toDual_symm_apply]
    obtain ⟨a, b, hab⟩ := (forall_apply_comm_iff_of_mem_vectorsOfNorm_four hv).mp fun g hg x ↦ by
      refine eq_of_sub_eq_zero (hB.1 _ fun y ↦ ?_)
      obtain ⟨y, rfl⟩ : ∃ y', g y' = y := ⟨g.symm y, g.apply_symm_apply y⟩
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hA, hβ g hg, Isometry.map_app, hA]
    refine ⟨a, b, fun x y ↦ ?_⟩
    rw [← hA, hab, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, leechLattice.isSymm.eq v y, mul_assoc]
  · rintro ⟨a, b, hab⟩ g hg x y
    rw [hab, hab, Isometry.map_app]
    nth_rewrite 1 2 [← hg]
    rw [Isometry.map_app, Isometry.map_app]

/-! ### Invariant subspaces -/

/-- The coefficients of an idempotent `a + b B(·, v) v` for a vector `v` of norm `4`: both `a`
and its eigenvalue `a + 4 b` at `v` are `0` or `1`. -/
private theorem coeff_of_isIdempotentElem {v : Fin 24 → ℚ} (hv : leechLattice.form v v = 4)
    {P : Module.End ℚ (Fin 24 → ℚ)} (hP : IsIdempotentElem P) {a b : ℚ}
    (hab : ∀ x, P x = a • x + (b * leechLattice.form x v) • v) :
    (a = 0 ∨ a = 1) ∧ (a + 4 * b = 0 ∨ a + 4 * b = 1) := by
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hPP : ∀ x, P (P x) = P x := fun x ↦ LinearMap.congr_fun hP.eq x
  constructor
  · -- Otherwise every vector is a multiple of `v`, but the ambient space has dimension `24`.
    by_contra h
    have ha : a * a - a ≠ 0 := fun h0 ↦
      h ((mul_eq_zero.mp (by linear_combination h0 : a * (a - 1) = 0)).imp id sub_eq_zero.mp)
    have htop : ℚ ∙ v = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have h1 := hPP x
      rw [hab x, hab, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, hv] at h1
      have h2 : (a * a - a) • x = ((1 - 2 * a - 4 * b) * b * leechLattice.form x v) • v := by
        linear_combination (norm := module) h1
      refine Submodule.mem_span_singleton.mpr
        ⟨(a * a - a)⁻¹ * ((1 - 2 * a - 4 * b) * b * leechLattice.form x v), ?_⟩
      rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ ha, one_smul]
    have hrank := finrank_span_singleton (K := ℚ) hv0
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
    norm_num at hrank
  · have h1 := hPP v
    rw [hab v, hv, map_add, map_smul, map_smul, hab v, hv] at h1
    have h2 : ((a + 4 * b) * (a + 4 * b - 1)) • v = 0 := by
      linear_combination (norm := module) h1
    exact (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv0)).imp id fun h ↦ by
      linear_combination h

/-- The projection onto a subspace preserved by the stabilizer of a minimal vector `v`, along
its orthogonal complement, is a combination of the identity and the projection onto `v`: the
form of the Leech lattice is positive definite, so the two subspaces are complementary, and both
are preserved by the stabilizer, so the projection commutes with it. -/
private theorem exists_projection_apply_eq {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) {W : Submodule ℚ (Fin 24 → ℚ)}
    (hW : ∀ g : Co0, g (v : Fin 24 → ℚ) = v → ∀ x ∈ W, g x ∈ W) :
    ∃ (hc : IsCompl W (leechLattice.form.orthogonal W)) (a b : ℚ),
      ∀ x, W.projection _ hc x = a • x + (b * leechLattice.form x v) • (v : Fin 24 → ℚ) := by
  have hc : IsCompl W (leechLattice.form.orthogonal W) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint leechLattice.isSymm.isRefl).mpr
      (Submodule.disjoint_def.mpr fun x hx hx' ↦ by
        by_contra h0
        exact (leechLattice.isPosDef_iff.mp isPosDef_leechLattice x h0).ne' (hx' x hx))
  refine ⟨hc, (forall_apply_comm_iff_of_mem_vectorsOfNorm_four hv).mp fun g hg x ↦ ?_⟩
  have hg' : g⁻¹ (v : Fin 24 → ℚ) = v := by
    rw [Isometry.inv_apply]
    conv_lhs => rw [← hg]
    exact g.symm_apply_apply _
  have hcomm : Commute (W.projection _ hc)
      ((g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)) : Module.End ℚ (Fin 24 → ℚ)) :=
    (LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection hc)).mpr
      ⟨by rw [Submodule.range_projection]; exact fun x hx ↦ hW g hg x hx, by
        rw [Submodule.ker_projection]
        intro u hu w hw
        have h := hu _ (hW g⁻¹ hg' w hw)
        rwa [← Isometry.map_app g, Isometry.inv_apply, Isometry.apply_symm_apply] at h⟩
  exact LinearMap.congr_fun hcomm.eq x

/-- **The subspaces invariant under the stabilizer of a minimal vector in `Co₀`.** A rational
subspace of the ambient space of the Leech lattice preserved by every isometry of the lattice
fixing a minimal vector `v` is `0`, the line `ℚ v`, its orthogonal complement or the whole
space: the stabilizer acts irreducibly on the orthogonal complement of `v`, of dimension `23`. -/
theorem eq_bot_or_eq_span_singleton_or_eq_orthogonal_or_eq_top_of_forall_apply_mem
    {v : leechLattice} (hv : v ∈ leechLattice.vectorsOfNorm 4)
    {W : Submodule ℚ (Fin 24 → ℚ)}
    (hW : ∀ g : Co0, g (v : Fin 24 → ℚ) = v → ∀ x ∈ W, g x ∈ W) :
    W = ⊥ ∨ W = ℚ ∙ (v : Fin 24 → ℚ) ∨
      W = leechLattice.form.orthogonal (ℚ ∙ (v : Fin 24 → ℚ)) ∨ W = ⊤ := by
  have hv4 : leechLattice.form (v : Fin 24 → ℚ) v = 4 := by
    have h := mem_vectorsOfNorm.mp hv
    rwa [norm_def, LinearMap.BilinMap.toQuadraticMap_apply] at h
  have hv0 : (v : Fin 24 → ℚ) ≠ 0 := fun h ↦ by simp [h] at hv4
  obtain ⟨hc, a, b, hab⟩ := exists_projection_apply_eq hv hW
  have hmem : ∀ x, x ∈ W ↔ W.projection _ hc x = x := fun x ↦
    ⟨Submodule.projection_apply_of_mem_left hc, fun h ↦ h ▸ Submodule.projection_apply_mem hc x⟩
  obtain ⟨ha, hc'⟩ := coeff_of_isIdempotentElem hv4 (Submodule.isIdempotentElem_projection hc) hab
  rcases ha with rfl | rfl <;> rcases hc' with hb | hb
  · -- The projection vanishes.
    obtain rfl : b = 0 := by linarith
    exact .inl ((Submodule.eq_bot_iff W).mpr fun x hx ↦ by
      rw [← (hmem x).mp hx, hab, zero_smul, zero_mul, zero_smul, add_zero])
  · -- The projection is the orthogonal projection onto `v`.
    refine .inr (.inl (le_antisymm (fun x hx ↦ ?_) ?_))
    · rw [← (hmem x).mp hx, hab, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ((hmem _).mpr ?_)
      rw [hab, hv4, zero_smul, zero_add, show b * 4 = 1 by linarith, one_smul]
  · -- The projection is the orthogonal projection onto the complement of `v`.
    refine .inr (.inr (.inl (Submodule.ext fun x ↦ ?_)))
    rw [hmem, hab, one_smul, add_eq_left, smul_eq_zero, or_iff_left hv0, mul_eq_zero,
      or_iff_right (by linarith : b ≠ 0), LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
      rw [map_smul, LinearMap.smul_apply, leechLattice.isSymm.eq (v : Fin 24 → ℚ) x, h, smul_zero]
    · rw [leechLattice.isSymm.eq x (v : Fin 24 → ℚ)]
      exact h _ (Submodule.mem_span_singleton_self _)
  · -- The projection is the identity.
    obtain rfl : b = 0 := by linarith
    exact .inr (.inr (.inr (eq_top_iff.mpr fun x _ ↦ (hmem x).mpr (by
      rw [hab, one_smul, zero_mul, zero_smul, add_zero]))))

end Co0

end TauCeti.Sporadic
