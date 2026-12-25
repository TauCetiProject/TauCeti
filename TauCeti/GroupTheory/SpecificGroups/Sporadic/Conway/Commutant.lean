/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.MinimalVectors
public import TauCeti.LinearAlgebra.BilinearForm.TracelessSelfAdjoint
import TauCeti.LinearAlgebra.BilinearForm.SkewAdjoint
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap

/-!
# The stabilizer of a minimal vector in `Co₀`: commutant and symmetric square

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

The file then turns to the largest constituent of `300_x`. Through `A ↦ B(A ·, ·)` the symmetric
bilinear forms on `ℚ²⁴` are the endomorphisms self-adjoint for `B`, on which `H` acts by
conjugation. Those annihilating `v` are the symmetric forms on `v^⊥`, and those of trace zero
among them make up a space `T(v)`, of dimension `275 = 23 · 24 / 2 - 1`.

* The space `T(v)` is not zero and `H` acts irreducibly on it: a subspace of `T(v)` preserved by
  conjugation with `H` is `0` or `T(v)`. This is the constituent `275` of the restriction of
  `300_x` to `H` in Lemma 2.1 of Höhn and Seysen.
* The self-adjoint endomorphisms have dimension `300`, the orthogonal complement `v^⊥` has
  dimension `23`, and `T(v)` has dimension `275`. Every self-adjoint endomorphism is in exactly
  one way a sum `a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T` with `a` and `b` rational, `w`
  in `v^⊥` and `T` in `T(v)`, and conjugation by an isometry `g` fixing `v` carries this sum to
  the sum with the same `a` and `b`, with `g w` and with the conjugate of `T`
  (`LinearMap.BilinForm.prodEquivSelfAdjointSubmodule` and
  `LinearMap.IsOrthogonal.conj_coe_prodEquivSelfAdjointSubmodule_apply`, which are stated for
  a general symmetric form on a space whose dimension is not `1` in the base field and a
  vector that is not isotropic). So the restriction of `300_x`
  to `H` is the sum of two trivial constituents, of `v^⊥` and of `T(v)`, of dimensions `1`, `1`,
  `23` and `275`, as in Lemma 2.1 of Höhn and Seysen.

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

## The argument for the symmetric square

Take `v = 2 (e₀ + e₁)` again, let `W ⊆ T(v)` be preserved by conjugation with `H`, and write
`aᵢⱼ` for the entries of the matrix of `A` in `W`, a symmetric matrix whose columns `0` and `1`
are opposite.

* Conjugation by the sign change at a Golay codeword `c` negates the entries `aᵢⱼ` with
  `cᵢ ≠ cⱼ`. Averaging over the sign changes at the rows `2, …, 11` of the generator matrix,
  which vanish at `0` and `1`, with suitable signs, shows that `W` contains `a₂₃ S`, where `S`
  exchanges `e₂` and `e₃` and annihilates the other coordinate vectors.
* If `a₂₃ = 0` for every `A` in `W`, then `W = 0`. The Golay automorphisms fixing `0` and `1`
  give `aⱼₖ = 0` for distinct `j, k ≠ 0, 1`. The conjugate of `A` by `π_σ ξ` has the entry
  `(a₂₂ + a₃₃ + 2 a₂₃ - 4 a₀₀) / 4` at `(2, 3)`, so `aⱼⱼ + aₖₖ = 4 a₀₀` for distinct
  `j, k ≠ 0, 1`; hence `aⱼⱼ = 2 a₀₀` for `j ≠ 0, 1`, the trace is `46 a₀₀`, and the diagonal
  vanishes. That conjugate has the entry `(a₂₂ + a₃₃ + 2 a₂₃ + 4 a₀₀ - 4 a₀₂ - 4 a₀₃) / 4` at
  `(2, 2)`, so `a₀ⱼ + a₀ₖ = 0` for distinct `j, k ≠ 0, 1` and the row `0` vanishes. The rest
  follows from the symmetry of the matrix and from `A v = 0`.
* So a nonzero `W` contains `S`. The form `(A, C) ↦ tr(A C)` is invariant under conjugation and
  definite on the self-adjoint endomorphisms, so `T(v)` is the sum of `W` and of its orthogonal
  complement `W'` in `T(v)`, which is preserved by `H` too. Were `W` and `W'` both nonzero, `S`
  would lie in both, although `tr(S²) ≠ 0`.

## Main declarations

* `TauCeti.Sporadic.Co0.forall_apply_comm_iff_of_mem_vectorsOfNorm_four`: the commutant of the
  stabilizer of a minimal vector.
* `TauCeti.Sporadic.Co0.forall_apply_comm_iff`: the commutant of `Co₀` consists of the scalars.
* `TauCeti.Sporadic.Co0.forall_apply_apply_eq_iff_of_mem_vectorsOfNorm_four`: the bilinear forms
  invariant under the stabilizer of a minimal vector.
* `TauCeti.Sporadic.Co0.eq_bot_or_eq_span_singleton_or_eq_orthogonal_or_eq_top_of_forall_apply_mem`:
  the subspaces invariant under the stabilizer of a minimal vector.
* `TauCeti.Sporadic.Co0.conj_mem_tracelessSelfAdjointSubmodule_iff`: conjugation by an isometry
  `g` carries the traceless self-adjoint endomorphisms annihilating `v`
  (`LinearMap.BilinForm.tracelessSelfAdjointSubmodule`) to those annihilating `g v`.
* `TauCeti.Sporadic.Co0.eq_bot_or_eq_tracelessSelfAdjointSubmodule_of_forall_conj_mem`: the
  stabilizer of a minimal vector acts irreducibly on them.
* `TauCeti.Sporadic.Co0.tracelessSelfAdjointSubmodule_ne_bot`: they are not all zero.
* `TauCeti.Sporadic.Co0.finrank_selfAdjointSubmodule`,
  `TauCeti.Sporadic.Co0.finrank_orthogonal_span_singleton` and
  `TauCeti.Sporadic.Co0.finrank_tracelessSelfAdjointSubmodule`: the dimensions `300`, `23` and
  `275`.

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
open LinearMap.BilinForm (mem_tracelessSelfAdjointSubmodule_iff)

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
  exact ⟨σ, by simpa using hσ 0, by simpa using hσ 1, by simpa using hσ 2⟩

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
  exact ⟨σ, by simpa using hσ 0, by simpa using hσ 1, by simpa using hσ 2, by simpa using hσ 3⟩

/-- A Golay codeword vanishing at the coordinates `0`, `1` and `3` and not at `2`: the third row
of the generator matrix. -/
private theorem exists_code_apply :
    ∃ c : Multiplicative BinaryGolay.code.toAddSubgroup,
      (c.toAdd : Fin 24 → ZMod 2) 0 = 0 ∧ (c.toAdd : Fin 24 → ZMod 2) 1 = 0 ∧
        (c.toAdd : Fin 24 → ZMod 2) 2 = 1 ∧ (c.toAdd : Fin 24 → ZMod 2) 3 = 0 := by
  have h : ∀ k : Fin 12, (Pi.single 2 1 ᵥ* generator) (Fin.castAdd 12 k) =
      (Pi.single 2 1 : Fin 12 → ZMod 2) k := fun k ↦ by
    rw [vecMul_generator, Fin.append_left]
  refine ⟨Multiplicative.ofAdd ⟨Pi.single 2 1 ᵥ* generator,
    code_def ▸ Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · simpa using h 0
  · simpa using h 1
  · simpa using h 2
  · simpa using h 3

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
  hA _ (by simp only [map_smul, map_add, coordPermHom_single, h0, h1]) x

/-- The sign change at a Golay codeword vanishing at `0` and `1` fixes `(4, 4, 0, …, 0) / 2`. -/
private theorem comm_signChangeHom (hA : CommutesWithStabilizer A)
    {c : Multiplicative BinaryGolay.code.toAddSubgroup}
    (h0 : (c.toAdd : Fin 24 → ZMod 2) 0 = 0) (h1 : (c.toAdd : Fin 24 → ZMod 2) 1 = 0)
    (x : Fin 24 → ℚ) : A (signChangeHom c x) = signChangeHom c (A x) :=
  hA _ (by simp only [map_smul, map_add, signChangeHom_single, h0, h1, ite_true]) x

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
  obtain rfl | hk0 := eq_or_ne k 0
  · simp
  obtain rfl | hk1 := eq_or_ne k 1
  · simp
  -- A Golay automorphism fixing `0` and `1` carries the entry at `(2, 0)` to the one at `(k, 0)`.
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_permutationAut_apply_two_eq hk0 hk1
  have h := apply_single_perm_of_comm (comm_coordPermHom hA hσ0 hσ1) 2 0
  rw [hσ0, hσ2] at h
  rw [h, apply_single_eq_zero_of_comm (comm_signChangeHom hA hc0 hc1) (by rw [hc0, hc2]; decide)]
  simp [hk0, hk1]

/-- The column `1` of `A` is the column `0` with the coordinates `0` and `1` exchanged. -/
private theorem apply_single_one (hA : CommutesWithStabilizer A) :
    A (Pi.single 1 1) =
      A (Pi.single 0 1) 1 • Pi.single 0 1 + A (Pi.single 0 1) 0 • Pi.single 1 1 := by
  obtain ⟨σ, hσ⟩ := exists_permutationAut_apply_eq (n := 2) (by norm_num)
    ⟨![0, 1], by decide⟩ ⟨![1, 0], by decide⟩
  have hσ0 : (σ : Equiv.Perm (Fin 24)) 0 = 1 := by simpa using hσ 0
  have hσ1 : (σ : Equiv.Perm (Fin 24)) 1 = 0 := by simpa using hσ 1
  have h := hA (coordPermHom σ) (by
    simp only [map_smul, map_add, coordPermHom_single, hσ0, hσ1, add_comm]) (Pi.single 0 1)
  rw [coordPermHom_single, hσ0] at h
  rw [h, congrArg (coordPermHom σ) (apply_single_zero hA)]
  simp only [map_add, map_smul, coordPermHom_single, hσ0, hσ1]
  exact add_comm _ _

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

/-- An isometry of the Leech lattice fixing `(4, 4, 0, …, 0) / 2` that is not monomial: the
product `π_σ ξ` of Conway's isometry `ξ` of the standard sextet, negated on the tetrad
`{0, 1, 2, 3}`, and of the coordinate permutation of a Golay automorphism `σ` carrying
`(0, 1, 2, 3)` to `(2, 3, 0, 1)`. It carries `eᵢ` to `(e₀ + e₁ + e₂ + e₃) / 2 - e_{σ i}` for `i`
in the tetrad. -/
private theorem exists_isometry_apply_single :
    ∃ g : Co0,
      g ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) = (2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) ∧
      g (Pi.single 0 1) =
        (1 / 2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) -
          Pi.single 2 1 ∧
      g (Pi.single 1 1) =
        (1 / 2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) -
          Pi.single 3 1 ∧
      g (Pi.single 2 1) =
        (1 / 2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) -
          Pi.single 0 1 ∧
      g (Pi.single 3 1) =
        (1 / 2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) -
          Pi.single 1 1 := by
  obtain ⟨σ, hσ⟩ := exists_permutationAut_apply_eq (n := 4) (by norm_num)
    ⟨![0, 1, 2, 3], by decide⟩ ⟨![2, 3, 0, 1], by decide⟩
  have hσ0 : (σ : Equiv.Perm (Fin 24)) 0 = 2 := by simpa using hσ 0
  have hσ1 : (σ : Equiv.Perm (Fin 24)) 1 = 3 := by simpa using hσ 1
  have hσ2 : (σ : Equiv.Perm (Fin 24)) 2 = 0 := by simpa using hσ 2
  have hσ3 : (σ : Equiv.Perm (Fin 24)) 3 = 1 := by simpa using hσ 3
  have hτ : ∀ i : Fin 4, standardSextet (![0, 1, 2, 3] i) = 0 := by
    rw [standardSextet_def]
    decide
  -- The value of `π_σ ξ` at a coordinate vector of the tetrad.
  have he (i : Fin 4) : (coordPermHom σ * sextetIsometry isSextet_standardSextet 0)
      (Pi.single (![0, 1, 2, 3] i) 1) =
        (1 / 2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) -
          Pi.single ((σ : Equiv.Perm (Fin 24)) (![0, 1, 2, 3] i)) 1 := by
    rw [Isometry.mul_apply, sextetIsometry_standardSextet_single (hτ i)]
    simp only [map_smul, map_add, map_sub, coordPermHom_single, hσ0, hσ1, hσ2, hσ3]
    module
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  have he3 := he 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hσ0, hσ1, hσ2, hσ3]
    at he0 he1 he2 he3
  refine ⟨_, ?_, he0, he1, he2, he3⟩
  rw [map_smul, map_add, he0, he1]
  module

/-- Conway's isometry ties the diagonal entry `d` of `A` away from `0` and `1` to its entries `α`
and `β` at `0` and `1`. -/
private theorem sub_eq_of_apply_single (hA : CommutesWithStabilizer A) {α β d : ℚ}
    (h0 : A (Pi.single 0 1) = α • Pi.single 0 1 + β • Pi.single 1 1)
    (h1 : A (Pi.single 1 1) = β • Pi.single 0 1 + α • Pi.single 1 1)
    (hi : ∀ i : Fin 24, i ≠ 0 → i ≠ 1 → A (Pi.single i 1) = d • Pi.single i 1) : α - β = d := by
  obtain ⟨g, hg, -, -, he, -⟩ := exists_isometry_apply_single
  -- Compare the two sides of the commutation relation at `e₂`, at the coordinate `1`.
  have h := congrFun (hA g hg (Pi.single 2 1)) 1
  rw [he, hi 2 (by decide) (by decide), map_smul, he] at h
  simp [h0, h1, hi 2 (by decide) (by decide), hi 3 (by decide) (by decide)] at h
  linarith

/-! ### The commutant -/

/-- The pairing with `(4, 4, 0, …, 0) / 2` is the sum of the coordinates at `0` and `1`. -/
private theorem leechLattice_form_basePair (x : Fin 24 → ℚ) :
    leechLattice.form x ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) = x 0 + x 1 := by
  simp only [leechLattice_form, ConstructionA.form_apply, dotProduct_smul, dotProduct_add,
    dotProduct_single, smul_eq_mul, mul_one]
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
      (β / 2 * leechLattice.form x ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1))) •
        ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 24 → ℚ) := by
  have hA : A = d • LinearMap.id + (β / 2) •
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 24 ↦ ℚ) 0 +
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 24 ↦ ℚ) 1).smulRight
        ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 24 → ℚ) := by
    refine LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    obtain rfl | hi0 := eq_or_ne i 0
    · rw [h0, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), ← hd]
      module
    obtain rfl | hi1 := eq_or_ne i 1
    · rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), ← hd]
      module
    · rw [hi i hi0 hi1, Pi.single_eq_of_ne hi0.symm, Pi.single_eq_of_ne hi1.symm]
      module
  rw [hA, leechLattice_form_basePair]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply]
  module

/-- **The commutant of the stabilizer of `(4, 4, 0, …, 0) / 2`**: an endomorphism commuting
with it is a combination of the identity and the projection onto that vector. -/
private theorem exists_forall_apply_eq (hA : CommutesWithStabilizer A) :
    ∃ a b : ℚ, ∀ x, A x = a • x +
      (b * leechLattice.form x ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1))) •
        ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 24 → ℚ) := by
  have h0 := apply_single_zero hA
  have h1 := apply_single_one hA
  have hi (i : Fin 24) (hi0 : i ≠ 0) (hi1 : i ≠ 1) := apply_single_of_ne hA hi0 hi1
  exact ⟨_, _, apply_eq_of_apply_single (sub_eq_of_apply_single hA h0 h1 hi) h0 h1 hi⟩

/-- The vector `(4, 4, 0, …, 0) / 2` is a minimal vector of the Leech lattice. -/
private theorem exists_mem_vectorsOfNorm_four_coe_eq :
    ∃ v ∈ leechLattice.vectorsOfNorm 4,
      (v : Fin 24 → ℚ) = (2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) := by
  obtain ⟨v, hv, hve⟩ :=
    leechPairVector_mem_image_vectorsOfNorm (show (0 : Fin 24) ≠ 1 by decide) 1 1
  refine ⟨v, hv, hve.trans (funext fun k ↦ ?_)⟩
  by_cases hk : k = 0 <;> by_cases hk' : k = 1 <;> norm_num [leechPairVector_apply, hk, hk']

/-- The inverse of an isometry fixing a vector fixes it. -/
private theorem inv_apply_eq_self {g : Co0} {v : Fin 24 → ℚ} (h : g v = v) : g⁻¹ v = v :=
  EquivLike.injective g ((g.apply_symm_apply v).trans h.symm)

/-- The conjugate `h g h⁻¹` of an isometry `g` fixing `v` fixes `h v`. -/
private theorem mul_mul_inv_apply_apply {g : Co0} {v : Fin 24 → ℚ} (hg : g v = v) (h : Co0) :
    (h * g * h⁻¹) (h v) = h v := by
  simp only [Isometry.mul_apply, Isometry.inv_apply, Isometry.symm_apply_apply, hg]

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
      have h' := hA _ (hh ▸ mul_mul_inv_apply_apply (hv₀e ▸ hg) h) (h x)
      simp only [Isometry.mul_apply, Isometry.inv_apply, Isometry.symm_apply_apply] at h'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Isometry.coe_toLinearEquiv]
      rw [h']
      simp only [Isometry.inv_apply, Isometry.symm_apply_apply]
    obtain ⟨a, b, hab⟩ := exists_forall_apply_eq hA'
    rw [← hv₀e] at hab
    refine ⟨a, b, fun x ↦ ?_⟩
    -- The isometry `h` carries the pairing with `(4, 4, 0, …, 0) / 2` to the pairing with `v`.
    have hform : leechLattice.form (h.symm x) v₀ = leechLattice.form x v := by
      rw [← hh, ← h.map_app (h.symm x), h.apply_symm_apply]
    -- Apply the formula for `h⁻¹ A h` at `h⁻¹ x`, and carry it back by `h`.
    have hx := congrArg h (hab (h.symm x))
    rw [hform] at hx
    simpa [hh] using hx
  · rintro ⟨a, b, hab⟩ g hg x
    -- The isometry `g` fixes `v`, so it preserves the pairing with `v`.
    have hgv := g.map_app x v
    rw [hg] at hgv
    simp only [hab, map_add, map_smul, hg, hgv]

/-- **The commutant of `Co₀`.** A rational endomorphism of the ambient space of the Leech lattice
commutes with every isometry of the lattice exactly when it is a scalar. -/
theorem forall_apply_comm_iff :
    (∀ (g : Co0) (x : Fin 24 → ℚ), A (g x) = g (A x)) ↔ ∃ a : ℚ, ∀ x, A x = a • x := by
  refine ⟨fun hA ↦ ?_, fun ⟨a, ha⟩ g x ↦ by rw [ha, ha, map_smul]⟩
  obtain ⟨v, hv, -⟩ := exists_mem_vectorsOfNorm_four_coe_eq
  obtain ⟨a, b, hab⟩ := (forall_apply_comm_iff_of_mem_vectorsOfNorm_four hv).mp fun g _ ↦ hA g
  have hvv : leechLattice.form (v : Fin 24 → ℚ) v = 4 := by
    rw [← IntegralLattice.norm_apply, mem_vectorsOfNorm.mp hv]
  suffices hb : b = 0 from ⟨a, fun x ↦ by rw [hab, hb, zero_mul, zero_smul, add_zero]⟩
  by_contra hb
  -- Otherwise every minimal vector is `v` or `-v`, although there are `196560` of them.
  have hsub : leechLattice.vectorsOfNorm 4 ⊆ {v, -v} := fun w hw ↦ by
    obtain ⟨g, hg⟩ := exists_apply_eq_of_mem_vectorsOfNorm_four hv hw
    -- Commuting with `g` at `v` gives `b B(w, v) v = 4 b w`.
    have h := hA g v
    simp only [hab, map_add, map_smul, hg, hvv, add_right_inj, mul_smul, smul_right_inj hb] at h
    have hww : leechLattice.form (w : Fin 24 → ℚ) w = 4 := by
      rw [← IntegralLattice.norm_apply, mem_vectorsOfNorm.mp hw]
    have hc : leechLattice.form (w : Fin 24 → ℚ) v * leechLattice.form (w : Fin 24 → ℚ) v =
        4 * 4 := by
      have h' := congrArg (leechLattice.form (w : Fin 24 → ℚ)) h
      rwa [map_smul, map_smul, hww, smul_eq_mul, smul_eq_mul] at h'
    obtain hc | hc := mul_self_eq_mul_self_iff.mp hc
    · rw [hc] at h
      exact Or.inl (Subtype.ext (smul_right_injective _ (four_ne_zero (α := ℚ)) h.symm))
    · rw [hc, neg_smul, ← smul_neg, ← Submodule.coe_neg] at h
      exact Or.inr (Subtype.ext (smul_right_injective _ (four_ne_zero (α := ℚ)) h.symm))
  have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
  rw [ncard_vectorsOfNorm_four_leechLattice, Set.ncard_singleton] at hle
  omega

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
    rw [← hA, hab, leechLattice.isSymm.eq y v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨a, b, hab⟩ g hg x y
    -- The isometry `g` fixes `v`, so it preserves the pairing with `v`.
    have hgv (z : Fin 24 → ℚ) : leechLattice.form (g z) v = leechLattice.form z v := by
      have h := g.map_app z v
      rwa [hg] at h
    rw [hab, hab, Isometry.map_app, hgv, hgv]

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
      simp only [hab, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hv] at h1
      have h2 : (a * a - a) • x = ((1 - 2 * a - 4 * b) * b * leechLattice.form x v) • v := by
        linear_combination (norm := module) h1
      refine Submodule.mem_span_singleton.mpr
        ⟨(a * a - a)⁻¹ * ((1 - 2 * a - 4 * b) * b * leechLattice.form x v), ?_⟩
      rw [mul_smul, ← h2, inv_smul_smul₀ ha]
    have hrank := finrank_span_singleton (K := ℚ) hv0
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
    norm_num at hrank
  · have h1 := hPP v
    simp only [hab, hv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at h1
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
  have hcomm : Commute (W.projection _ hc)
      ((g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)) : Module.End ℚ (Fin 24 → ℚ)) :=
    (LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection hc)).mpr
      ⟨by rw [Submodule.range_projection]; exact fun x hx ↦ hW g hg x hx, by
        rw [Submodule.ker_projection]
        intro u hu w hw
        have h := hu _ (hW g⁻¹ (inv_apply_eq_self hg) w hw)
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
      rw [← (hmem x).mp hx, hab]
      simp)
  · -- The projection is the orthogonal projection onto `v`.
    refine .inr (.inl (le_antisymm (fun x hx ↦ ?_) ?_))
    · rw [← (hmem x).mp hx, hab, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ((hmem _).mpr ?_)
      rw [hab, hv4, show b * 4 = 1 by linarith]
      simp
  · -- The projection is the orthogonal projection onto the complement of `v`.
    refine .inr (.inr (.inl (Submodule.ext fun x ↦ ?_)))
    have hb0 : b ≠ 0 := by linarith
    rw [hmem, hab, LinearMap.BilinForm.mem_orthogonal_iff]
    simp only [one_smul, add_eq_left, smul_eq_zero, mul_eq_zero, hv0, hb0, or_false, false_or]
    refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
      rw [map_smul, LinearMap.smul_apply, leechLattice.isSymm.eq (v : Fin 24 → ℚ) x, h, smul_zero]
    · rw [leechLattice.isSymm.eq x (v : Fin 24 → ℚ)]
      exact h _ (Submodule.mem_span_singleton_self _)
  · -- The projection is the identity.
    obtain rfl : b = 0 := by linarith
    exact .inr (.inr (.inr (eq_top_iff.mpr fun x _ ↦ (hmem x).mpr (by
      rw [hab]
      simp))))

/-! ### The traceless self-adjoint endomorphisms annihilating a vector -/

/-- The conjugate `g A g⁻¹` of an endomorphism by an isometry of the Leech lattice. -/
private theorem conj_apply (g : Co0) (A : Module.End ℚ (Fin 24 → ℚ)) (x : Fin 24 → ℚ) :
    (g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj A x = g (A (g.symm x)) := by
  rw [LinearEquiv.conj_apply_apply, Isometry.coe_symm, Isometry.coe_toLinearEquiv]

/-- Conjugation by an isometry `g` of the Leech lattice carries the traceless self-adjoint
endomorphisms annihilating `v` to those annihilating `g v`. -/
theorem conj_mem_tracelessSelfAdjointSubmodule_iff (g : Co0) {v : Fin 24 → ℚ} :
    (g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj A ∈
        leechLattice.form.tracelessSelfAdjointSubmodule (g v) ↔
      A ∈ leechLattice.form.tracelessSelfAdjointSubmodule v := by
  have hg : leechLattice.form.IsOrthogonal (g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)) := fun x y ↦ by
    rw [Isometry.coe_toLinearEquiv, g.map_app]
  simpa only [Isometry.coe_toLinearEquiv] using
    hg.conj_mem_tracelessSelfAdjointSubmodule_iff (A := A) (v := v)

/-- Pairing with the coordinate vector `eᵢ` reads off half the coordinate `i`. -/
private theorem leechLattice_form_single (x : Fin 24 → ℚ) (i : Fin 24) :
    leechLattice.form x (Pi.single i 1) = x i / 2 := by
  rw [leechLattice_form, ConstructionA.form_apply, dotProduct_single, mul_one, Nat.cast_ofNat]

/-- The matrix of an endomorphism self-adjoint for the form of the Leech lattice is symmetric. -/
private theorem apply_single_comm (hA : leechLattice.form.IsSelfAdjoint A) (i j : Fin 24) :
    A (Pi.single j 1) i = A (Pi.single i 1) j := by
  have h := hA (Pi.single j 1) (Pi.single i 1)
  rw [leechLattice_form_single, leechLattice.isSymm.eq, leechLattice_form_single] at h
  linarith

/-! ### Conjugation by the monomial part of the stabilizer -/

/-- The matrix of the conjugate of `A` by the inverse of a coordinate permutation `π_σ` is the
matrix of `A` with its rows and columns permuted by `σ`. -/
private theorem conj_coordPermHom_inv_apply_single
    (σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup)
    (A : Module.End ℚ (Fin 24 → ℚ)) (i j : Fin 24) :
    (((coordPermHom σ)⁻¹ : Co0) : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj A (Pi.single j 1) i =
      A (Pi.single ((σ : Equiv.Perm (Fin 24)) j) 1) ((σ : Equiv.Perm (Fin 24)) i) := by
  rw [conj_apply, ← Isometry.inv_apply, inv_inv, coordPermHom_single, ← map_inv,
    coordPermHom_apply]
  simp

/-- The matrix of the conjugate of `A` by a sign change `ε_c` is the matrix of `A` with the
entries negated at which `c` takes different values on the row and the column. -/
private theorem conj_signChangeHom_apply_single
    (c : Multiplicative BinaryGolay.code.toAddSubgroup) (A : Module.End ℚ (Fin 24 → ℚ))
    (i j : Fin 24) :
    (signChangeHom c : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj A (Pi.single j 1) i =
      if (c.toAdd : Fin 24 → ZMod 2) i = (c.toAdd : Fin 24 → ZMod 2) j then A (Pi.single j 1) i
      else -A (Pi.single j 1) i := by
  -- The sign change is an involution, so its inverse multiplies `eⱼ` by the sign of `c` at `j`.
  have hsymm : (signChangeHom c).symm (Pi.single j 1) =
      (if (c.toAdd : Fin 24 → ZMod 2) j = 0 then (1 : ℚ) else -1) • Pi.single j 1 := by
    apply EquivLike.injective (signChangeHom c)
    rw [Isometry.apply_symm_apply, map_smul, signChangeHom_single]
    split_ifs <;> simp [Pi.single_neg]
  rw [conj_apply, hsymm, map_smul, signChangeHom_apply, Pi.smul_apply, smul_eq_mul]
  rcases ((c.toAdd : Fin 24 → ZMod 2) i).eq_zero_or_eq_one with hi | hi <;>
    rcases ((c.toAdd : Fin 24 → ZMod 2) j).eq_zero_or_eq_one with hj | hj <;> simp [hi, hj]

/-- **Isolating matrix entries by sign changes.** Let `W` be a space of endomorphisms preserved
by conjugation with the sign changes at the codewords of a list, each codeword `c` coming with a
value `t`. Then, for `A` in `W`, the space `W` contains the endomorphism whose matrix keeps the
entries of `A` at the positions `(i, j)` with `c i + c j = t` for every pair `(c, t)` of the
list, and vanishes elsewhere. -/
private theorem exists_mem_forall_apply_single_eq_ite
    {W : Submodule ℚ (Module.End ℚ (Fin 24 → ℚ))} (hA : A ∈ W)
    (l : List (Multiplicative BinaryGolay.code.toAddSubgroup × ZMod 2))
    (hl : ∀ p ∈ l, ∀ B ∈ W,
      (signChangeHom p.1 : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj B ∈ W) :
    ∃ B ∈ W, ∀ i j, B (Pi.single j 1) i =
      if ∀ p ∈ l, (p.1.toAdd : Fin 24 → ZMod 2) i + (p.1.toAdd : Fin 24 → ZMod 2) j = p.2
      then A (Pi.single j 1) i else 0 := by
  induction l with
  | nil => exact ⟨A, hA, by simp⟩
  | cons p l ih =>
    obtain ⟨B, hB, hBe⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
    -- Half the sum or the difference of `B` and its conjugate by the sign change at `p.1`.
    refine ⟨(1 / 2 : ℚ) • (B + (if p.2 = 0 then (1 : ℚ) else -1) •
      (signChangeHom p.1 : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj B),
      W.smul_mem _ (W.add_mem hB (W.smul_mem _ (hl p List.mem_cons_self B hB))), fun i j ↦ ?_⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, conj_signChangeHom_apply_single, hBe, List.forall_mem_cons]
    by_cases h : ∀ q ∈ l, (q.1.toAdd : Fin 24 → ZMod 2) i +
        (q.1.toAdd : Fin 24 → ZMod 2) j = q.2
    · simp only [eq_true h, and_true, ite_true]
      rcases ((p.1.toAdd : Fin 24 → ZMod 2) i).eq_zero_or_eq_one with hi | hi <;>
        rcases ((p.1.toAdd : Fin 24 → ZMod 2) j).eq_zero_or_eq_one with hj | hj <;>
        rcases p.2.eq_zero_or_eq_one with ht | ht <;>
        simp [hi, hj, ht, h11, ← two_mul]
    · simp only [eq_false h, and_false, ite_false]
      simp

/-- The rows `2, …, 11` of the generator matrix of the Golay code vanish at the coordinates `0`
and `1`. -/
private theorem generator_apply_zero_one (i : Fin 12) (hi : 2 ≤ i) :
    generator i 0 = 0 ∧ generator i 1 = 0 := by
  revert i
  rw [generator_def, funext₂ block_apply]
  decide +kernel

/-- The rows `2, …, 11` of the generator matrix of the Golay code separate the pair of
coordinates `{2, 3}` from every other pair: the sum of the entries of a row at `k` and `l` is the
sum of its entries at `2` and `3`, for each of these rows, only when `{k, l} = {2, 3}`. -/
private theorem forall_generator_apply_add_eq_iff (k l : Fin 24) :
    (∀ i : Fin 12, 2 ≤ i → generator i k + generator i l = if i = 2 ∨ i = 3 then 1 else 0) ↔
      (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) := by
  revert k l
  rw [generator_def, funext₂ block_apply]
  decide +kernel

/-- The self-adjoint endomorphism exchanging the coordinate vectors `e₂` and `e₃` and
annihilating the others. -/
private noncomputable abbrev swapUnit : Module.End ℚ (Fin 24 → ℚ) :=
  (LinearMap.proj 3 : (Fin 24 → ℚ) →ₗ[ℚ] ℚ).smulRight (Pi.single 2 1 : Fin 24 → ℚ) +
    (LinearMap.proj 2 : (Fin 24 → ℚ) →ₗ[ℚ] ℚ).smulRight (Pi.single 3 1 : Fin 24 → ℚ)

/-- A space of self-adjoint endomorphisms preserved by conjugation with the sign changes at the
Golay codewords vanishing at `0` and `1` contains, with `A`, the part of `A` at the positions
`(2, 3)` and `(3, 2)`. -/
private theorem apply_single_smul_swapUnit_mem {W : Submodule ℚ (Module.End ℚ (Fin 24 → ℚ))}
    (hW : ∀ c : Multiplicative BinaryGolay.code.toAddSubgroup,
      (c.toAdd : Fin 24 → ZMod 2) 0 = 0 → (c.toAdd : Fin 24 → ZMod 2) 1 = 0 → ∀ B ∈ W,
        (signChangeHom c : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj B ∈ W)
    (hA : A ∈ W) (hsa : leechLattice.form.IsSelfAdjoint A) :
    A (Pi.single 3 1) 2 • swapUnit ∈ W := by
  -- The codewords of the rows `2, …, 11` of the generator matrix, with the values to isolate.
  let row (i : Fin 12) : Multiplicative BinaryGolay.code.toAddSubgroup :=
    Multiplicative.ofAdd ⟨generator.row i, code_def ▸ Matrix.row_mem_generatedBy generator i⟩
  obtain ⟨B, hB, hBe⟩ := exists_mem_forall_apply_single_eq_ite hA
    (((List.finRange 12).filter (2 ≤ ·)).map fun i ↦ (row i, if i = 2 ∨ i = 3 then 1 else 0))
    fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi2 : 2 ≤ i := by simpa using hi
      exact hW _ (generator_apply_zero_one i hi2).1 (generator_apply_zero_one i hi2).2
  have hrow (a : Fin 12) (k : Fin 24) : ((row a).toAdd : Fin 24 → ZMod 2) k = generator a k := by
    simp only [row, toAdd_ofAdd, Matrix.row_apply]
  have hB' : B = A (Pi.single 3 1) 2 • swapUnit := by
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring (funext fun i ↦ ?_)
    simp only [LinearMap.comp_apply, LinearMap.coe_single, hBe, List.forall_mem_map,
      List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hrow,
      forall_generator_apply_add_eq_iff]
    by_cases h23 : i = 2 ∧ j = 3
    · simp [h23.1, h23.2]
    by_cases h32 : i = 3 ∧ j = 2
    · simp [h32.1, h32.2, apply_single_comm hsa 3 2]
    · rw [ite_eq_right (not_or.mpr ⟨h23, h32⟩)]
      rw [not_and_or] at h23 h32
      by_cases hj3 : j = 3
      · have hi2 : i ≠ 2 := fun h ↦ h23.elim (· h) (· hj3)
        simp [hj3, hi2]
      by_cases hj2 : j = 2
      · have hi3 : i ≠ 3 := fun h ↦ h32.elim (· h) (· hj2)
        simp [hj2, hi3]
      · simp [Ne.symm hj3, Ne.symm hj2]
  exact hB' ▸ hB

/-! ### The stabilizer of `(4, 4, 0, …, 0) / 2` -/

/-- The space `W` of endomorphisms is preserved by conjugation with the isometries of the Leech
lattice fixing `v`. -/
private abbrev StableUnderStabilizer (v : Fin 24 → ℚ)
    (W : Submodule ℚ (Module.End ℚ (Fin 24 → ℚ))) : Prop :=
  ∀ g : Co0, g v = v → ∀ B ∈ W, (g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj B ∈ W

/-- The columns `0` and `1` of the matrix of an endomorphism annihilating `(4, 4, 0, …, 0) / 2`
are opposite. -/
private theorem apply_single_zero_add_apply_single_one
    (hA : A ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) = 0) (k : Fin 24) :
    A (Pi.single 0 1) k + A (Pi.single 1 1) k = 0 := by
  have h := congrFun hA k
  rw [map_smul, map_add] at h
  simpa using h

variable {W : Submodule ℚ (Module.End ℚ (Fin 24 → ℚ))}

/-- A space of endomorphisms stable under the stabilizer of `(4, 4, 0, …, 0) / 2` contains, with
`A`, the endomorphism whose matrix is that of `A` with its rows and columns permuted by a
permutation fixing `0` and `1` and carrying `2` and `3` to two given distinct coordinates other
than `0` and `1`. -/
private theorem exists_mem_forall_apply_single_eq
    (hW : StableUnderStabilizer ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) W) (hA : A ∈ W)
    {j k : Fin 24} (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkj : k ≠ j) :
    ∃ σ : Equiv.Perm (Fin 24), σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = j ∧ σ 3 = k ∧
      ∃ B ∈ W, ∀ i l, B (Pi.single l 1) i = A (Pi.single (σ l) 1) (σ i) := by
  obtain ⟨σ, h0, h1, h2, h3⟩ :=
    exists_permutationAut_apply_two_eq_apply_three_eq hj0 hj1 hk0 hk1 hkj
  refine ⟨σ, h0, h1, h2, h3, _, hW (coordPermHom σ)⁻¹ (inv_apply_eq_self ?_) A hA,
    fun i l ↦ conj_coordPermHom_inv_apply_single σ A i l⟩
  simp only [map_smul, map_add, coordPermHom_single, h0, h1]

/-- The entries at `(2, 3)` and at `(2, 2)` of the conjugate of a self-adjoint endomorphism
annihilating `(4, 4, 0, …, 0) / 2` by the isometry `π_σ ξ` of
`TauCeti.Sporadic.Co0.exists_isometry_apply_single`, which fixes that vector. -/
private theorem exists_isometry_conj_apply_single :
    ∃ g : Co0,
      g ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) = (2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) ∧
      ∀ A : Module.End ℚ (Fin 24 → ℚ), leechLattice.form.IsSelfAdjoint A →
        A ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) = 0 →
        (g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj A (Pi.single 3 1) 2 =
          (A (Pi.single 2 1) 2 + A (Pi.single 3 1) 3 + 2 * A (Pi.single 3 1) 2 -
            4 * A (Pi.single 0 1) 0) / 4 ∧
        (g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj A (Pi.single 2 1) 2 =
          (A (Pi.single 2 1) 2 + A (Pi.single 3 1) 3 + 2 * A (Pi.single 3 1) 2 +
            4 * A (Pi.single 0 1) 0 - 4 * A (Pi.single 2 1) 0 - 4 * A (Pi.single 3 1) 0) / 4 := by
  obtain ⟨g, hg, he0, he1, he2, he3⟩ := exists_isometry_apply_single
  refine ⟨g, hg, fun A hsa hA ↦ ?_⟩
  -- The preimages of `e₂` and `e₃`.
  have hu2 : g ((1 / 2 : ℚ) • (-Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1)) =
      Pi.single 2 1 := by
    simp only [map_smul, map_add, map_neg, he0, he1, he2, he3]
    module
  have hu3 : g ((1 / 2 : ℚ) • (Pi.single 0 1 - Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1)) =
      Pi.single 3 1 := by
    simp only [map_smul, map_add, map_sub, he0, he1, he2, he3]
    module
  have hs2 := EquivLike.injective g ((g.apply_symm_apply _).trans hu2.symm)
  have hs3 := EquivLike.injective g ((g.apply_symm_apply _).trans hu3.symm)
  -- The coordinate `2` of `g y` is twice the pairing of `y` with the preimage of `e₂`.
  have hc (y : Fin 24 → ℚ) : g y 2 = (-y 0 + y 1 + y 2 + y 3) / 2 := by
    have h := g.map_app y
      ((1 / 2 : ℚ) • (-Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1))
    rw [hu2] at h
    simp only [map_smul, map_add, map_neg, leechLattice_form_single, smul_eq_mul] at h
    linarith
  have hcol := apply_single_zero_add_apply_single_one hA
  have hs := apply_single_comm hsa
  constructor
  · rw [conj_apply, hs3, hc]
    simp only [map_smul, map_add, map_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul]
    linarith [hcol 0, hcol 1, hcol 2, hcol 3, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  · rw [conj_apply, hs2, hc]
    simp only [map_smul, map_add, map_neg, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
      smul_eq_mul]
    linarith [hcol 0, hcol 1, hcol 2, hcol 3, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]

/-- A function on the coordinates whose sums over the pairs of distinct coordinates other than
`0` and `1` all equal `c` takes the value `c / 2` away from `0` and `1`. -/
private theorem apply_eq_half_of_forall_add_eq {f : Fin 24 → ℚ} {c : ℚ}
    (h : ∀ j k : Fin 24, j ≠ 0 → j ≠ 1 → k ≠ 0 → k ≠ 1 → k ≠ j → f j + f k = c) {j : Fin 24}
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) : f j = c / 2 := by
  have h23 := h 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 := h 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 := h 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases hj : j = 2
  · rw [hj]
    linarith
  · linarith [h 2 j (by decide) (by decide) hj0 hj1 hj]

/-! ### Stable subspaces with vanishing entry at `(2, 3)`

In this section `W` is a space of traceless self-adjoint endomorphisms annihilating
`(4, 4, 0, …, 0) / 2`, stable under the stabilizer of that vector, in which every endomorphism
has the entry `0` at `(2, 3)`. Such a space is zero. -/

/-- The entries away from the diagonal and from the rows and columns `0` and `1` vanish. -/
private theorem apply_single_eq_zero_of_ne
    (hW : StableUnderStabilizer ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) W)
    (h23 : ∀ B ∈ W, B (Pi.single 3 1) 2 = 0) (hA : A ∈ W)
    {j k : Fin 24} (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkj : k ≠ j) :
    A (Pi.single k 1) j = 0 := by
  obtain ⟨σ, -, -, h2, h3, B, hB, hBe⟩ :=
    exists_mem_forall_apply_single_eq hW hA hj0 hj1 hk0 hk1 hkj
  have h := h23 B hB
  rwa [hBe, h2, h3] at h

/-- Two diagonal entries away from `0` and `1` add up to four times the entry at `(0, 0)`. -/
private theorem apply_single_add_apply_single
    (hW : StableUnderStabilizer ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) W)
    (hWT : W ≤ leechLattice.form.tracelessSelfAdjointSubmodule
      ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)))
    (h23 : ∀ B ∈ W, B (Pi.single 3 1) 2 = 0) (hA : A ∈ W)
    {j k : Fin 24} (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkj : k ≠ j) :
    A (Pi.single j 1) j + A (Pi.single k 1) k = 4 * A (Pi.single 0 1) 0 := by
  obtain ⟨σ, h0, -, h2, h3, B, hB, hBe⟩ :=
    exists_mem_forall_apply_single_eq hW hA hj0 hj1 hk0 hk1 hkj
  obtain ⟨g, hg, hge⟩ := exists_isometry_conj_apply_single
  obtain ⟨hsa, -, hBv⟩ := mem_tracelessSelfAdjointSubmodule_iff.mp (hWT hB)
  -- The entry at `(2, 3)` of the conjugate of `B` by `g` vanishes, as does that of `B`.
  have h := h23 _ (hW g hg B hB)
  rw [(hge B hsa hBv).1, h23 B hB] at h
  simp only [hBe, h0, h2, h3] at h
  linarith

/-- The diagonal entries vanish: those away from `0` and `1` are all twice the entry at
`(0, 0)`, which is also the entry at `(1, 1)`, and the trace is zero. -/
private theorem apply_single_self_eq_zero
    (hW : StableUnderStabilizer ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) W)
    (hWT : W ≤ leechLattice.form.tracelessSelfAdjointSubmodule
      ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)))
    (h23 : ∀ B ∈ W, B (Pi.single 3 1) 2 = 0) (hA : A ∈ W) (j : Fin 24) :
    A (Pi.single j 1) j = 0 := by
  obtain ⟨hsa, htr, hAv⟩ := mem_tracelessSelfAdjointSubmodule_iff.mp (hWT hA)
  have hcol := apply_single_zero_add_apply_single_one hAv
  have h11 : A (Pi.single 1 1) 1 = A (Pi.single 0 1) 0 := by
    linarith [hcol 0, hcol 1, apply_single_comm hsa 0 1]
  have hd (i : Fin 24) : A (Pi.single i 1) i = 2 * A (Pi.single 0 1) 0 -
      (if i = 0 then A (Pi.single 0 1) 0 else 0) - (if i = 1 then A (Pi.single 0 1) 0 else 0) := by
    by_cases hi0 : i = 0
    · rw [hi0, ite_eq_left rfl, ite_eq_right (show ¬(0 : Fin 24) = 1 by decide)]
      ring
    by_cases hi1 : i = 1
    · rw [hi1, ite_eq_right (show ¬(1 : Fin 24) = 0 by decide), ite_eq_left rfl, h11]
      ring
    · have h := apply_eq_half_of_forall_add_eq (f := fun i ↦ A (Pi.single i 1) i)
        (fun j k ↦ apply_single_add_apply_single hW hWT h23 hA) hi0 hi1
      simp only [hi0, hi1, ite_false]
      linarith
  have h00 : A (Pi.single 0 1) 0 = 0 := by
    rw [LinearMap.trace_eq_sum_apply_single, Finset.sum_congr rfl fun i _ ↦ hd i] at htr
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at htr
    linarith
  rw [hd, h00]
  simp

/-- Two entries of the row `0` away from the columns `0` and `1` are opposite. -/
private theorem apply_single_zero_add_apply_single_zero
    (hW : StableUnderStabilizer ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) W)
    (hWT : W ≤ leechLattice.form.tracelessSelfAdjointSubmodule
      ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)))
    (h23 : ∀ B ∈ W, B (Pi.single 3 1) 2 = 0) (hA : A ∈ W)
    {j k : Fin 24} (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkj : k ≠ j) :
    A (Pi.single j 1) 0 + A (Pi.single k 1) 0 = 0 := by
  obtain ⟨σ, h0, -, h2, h3, B, hB, hBe⟩ :=
    exists_mem_forall_apply_single_eq hW hA hj0 hj1 hk0 hk1 hkj
  obtain ⟨g, hg, hge⟩ := exists_isometry_conj_apply_single
  obtain ⟨hsa, -, hBv⟩ := mem_tracelessSelfAdjointSubmodule_iff.mp (hWT hB)
  -- The entry at `(2, 2)` of the conjugate of `B` by `g` vanishes, as do the diagonal entries
  -- of `B` and its entry at `(2, 3)`.
  have h := apply_single_self_eq_zero hW hWT h23 (hW g hg B hB) 2
  rw [(hge B hsa hBv).2, h23 B hB, apply_single_self_eq_zero hW hWT h23 hB 2,
    apply_single_self_eq_zero hW hWT h23 hB 3, apply_single_self_eq_zero hW hWT h23 hB 0] at h
  simp only [hBe, h0, h2, h3] at h
  linarith

/-- A space of traceless self-adjoint endomorphisms annihilating `(4, 4, 0, …, 0) / 2`, stable
under the stabilizer of that vector, in which every endomorphism has the entry `0` at `(2, 3)`,
is zero. -/
private theorem eq_bot_of_forall_apply_single_eq_zero
    (hW : StableUnderStabilizer ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) W)
    (hWT : W ≤ leechLattice.form.tracelessSelfAdjointSubmodule
      ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)))
    (h23 : ∀ B ∈ W, B (Pi.single 3 1) 2 = 0) : W = ⊥ := by
  refine (Submodule.eq_bot_iff W).mpr fun A hA ↦ ?_
  obtain ⟨hsa, -, hAv⟩ := mem_tracelessSelfAdjointSubmodule_iff.mp (hWT hA)
  have hcol := apply_single_zero_add_apply_single_one hAv
  have hs := apply_single_comm hsa
  have hd := apply_single_self_eq_zero hW hWT h23 hA
  -- The rows `0` and `1` vanish.
  have h0 (j : Fin 24) : A (Pi.single j 1) 0 = 0 := by
    by_cases hj0 : j = 0
    · rw [hj0, hd]
    by_cases hj1 : j = 1
    · rw [hj1]
      linarith [hcol 0, hd 0]
    · have h := apply_eq_half_of_forall_add_eq (f := fun j ↦ A (Pi.single j 1) 0)
        (fun j k ↦ apply_single_zero_add_apply_single_zero hW hWT h23 hA) hj0 hj1
      simpa using h
  have h1 (j : Fin 24) : A (Pi.single j 1) 1 = 0 := by
    linarith [hcol j, hs 0 j, hs 1 j, h0 j]
  refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring (funext fun i ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.zero_apply, Pi.zero_apply]
  by_cases hi0 : i = 0
  · rw [hi0, h0]
  by_cases hi1 : i = 1
  · rw [hi1, h1]
  by_cases hj0 : j = 0
  · rw [hj0, hs, h0]
  by_cases hj1 : j = 1
  · rw [hj1, hs, h1]
  by_cases hji : j = i
  · rw [hji, hd]
  · exact apply_single_eq_zero_of_ne hW h23 hA hi0 hi1 hj0 hj1 hji

/-- A nonzero space of traceless self-adjoint endomorphisms annihilating `(4, 4, 0, …, 0) / 2`,
stable under the stabilizer of that vector, contains the endomorphism exchanging `e₂` and
`e₃`. -/
private theorem swapUnit_mem
    (hW : StableUnderStabilizer ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) W)
    (hWT : W ≤ leechLattice.form.tracelessSelfAdjointSubmodule
      ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)))
    (hne : W ≠ ⊥) : swapUnit ∈ W := by
  by_contra hS
  refine hne (eq_bot_of_forall_apply_single_eq_zero hW hWT fun B hB ↦ ?_)
  by_contra h
  -- The sign changes at the Golay codewords vanishing at `0` and `1` fix `(4, 4, 0, …, 0) / 2`.
  have hmem := apply_single_smul_swapUnit_mem (fun c h0 h1 ↦ hW _ (by
    simp only [map_smul, map_add, signChangeHom_single, h0, h1, ite_true])) hB
    (mem_tracelessSelfAdjointSubmodule_iff.mp (hWT hB)).1
  exact hS ((W.smul_mem_iff h).mp hmem)

/-- The endomorphism exchanging `e₂` and `e₃` is a nonzero traceless self-adjoint endomorphism
annihilating `(4, 4, 0, …, 0) / 2`. -/
private theorem swapUnit_mem_tracelessSelfAdjointSubmodule :
    swapUnit ∈ leechLattice.form.tracelessSelfAdjointSubmodule
        ((2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1)) ∧
      swapUnit ≠ 0 := by
  refine ⟨mem_tracelessSelfAdjointSubmodule_iff.mpr ⟨fun x y ↦ ?_, ?_, ?_⟩, fun h ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      leechLattice_form, ConstructionA.form_apply, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, single_dotProduct, dotProduct_single, smul_eq_mul,
      one_mul, mul_one]
    ring
  · rw [LinearMap.trace_eq_sum_apply_single]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h2 : i = 2 <;> by_cases h3 : i = 3 <;> simp_all
  · simp
  · simpa using congrFun (LinearMap.congr_fun h (Pi.single 2 1)) 3

/-! ### Irreducibility -/

/-- For a minimal vector `v` of the Leech lattice, a nonzero traceless self-adjoint
endomorphism annihilating `v` that lies in every nonzero space of such endomorphisms stable
under the stabilizer of `v`: a conjugate of the endomorphism exchanging `e₂` and `e₃`. -/
private theorem exists_ne_zero_forall_mem {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    ∃ L ∈ leechLattice.form.tracelessSelfAdjointSubmodule (v : Fin 24 → ℚ), L ≠ 0 ∧
      ∀ W : Submodule ℚ (Module.End ℚ (Fin 24 → ℚ)),
        StableUnderStabilizer (v : Fin 24 → ℚ) W →
        W ≤ leechLattice.form.tracelessSelfAdjointSubmodule (v : Fin 24 → ℚ) → W ≠ ⊥ → L ∈ W := by
  obtain ⟨v₀, hv₀, hv₀e⟩ := exists_mem_vectorsOfNorm_four_coe_eq
  obtain ⟨h, hh⟩ := exists_apply_eq_of_mem_vectorsOfNorm_four hv₀ hv
  rw [hv₀e] at hh
  refine ⟨(h : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj swapUnit, ?_, ?_, fun W hW hWT hne ↦ ?_⟩
  · rw [← hh, conj_mem_tracelessSelfAdjointSubmodule_iff]
    exact swapUnit_mem_tracelessSelfAdjointSubmodule.1
  · exact fun h0 ↦ swapUnit_mem_tracelessSelfAdjointSubmodule.2
      ((LinearEquiv.map_eq_zero_iff _).mp h0)
  -- The endomorphisms whose conjugates by `h` lie in `W` make up a nonzero space of traceless
  -- self-adjoint endomorphisms annihilating `(4, 4, 0, …, 0) / 2`, stable under its stabilizer.
  refine swapUnit_mem (W := W.comap
    ((h : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj :
      Module.End ℚ (Fin 24 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 24 → ℚ))) (fun g hg B hB ↦ ?_)
    (fun B hB ↦ ?_) ?_
  · have hB' := hW (h * g * h⁻¹) (hh ▸ mul_mul_inv_apply_apply hg h) _ hB
    simpa [Isometry.toLinearEquiv_mul, Isometry.toLinearEquiv_inv, ← LinearEquiv.conj_trans]
      using hB'
  · have hB' := hWT hB
    rwa [← hh, LinearEquiv.coe_toLinearMap, conj_mem_tracelessSelfAdjointSubmodule_iff] at hB'
  · obtain ⟨C, hC, hC0⟩ := (Submodule.ne_bot_iff W).mp hne
    refine (Submodule.ne_bot_iff _).mpr
      ⟨(h : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).symm.conj C, ?_,
        (LinearEquiv.map_ne_zero_iff _).mpr hC0⟩
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.conj_conj_symm]
    exact hC

/-- The trace form `(A, B) ↦ tr(A B)` on the endomorphisms of the ambient space of the Leech
lattice. -/
private noncomputable abbrev traceForm : LinearMap.BilinForm ℚ (Module.End ℚ (Fin 24 → ℚ)) :=
  (LinearMap.mul ℚ (Module.End ℚ (Fin 24 → ℚ))).compr₂ (LinearMap.trace ℚ (Fin 24 → ℚ))

/-- The value of the trace form. -/
private theorem traceForm_apply (A B : Module.End ℚ (Fin 24 → ℚ)) :
    traceForm A B = LinearMap.trace ℚ (Fin 24 → ℚ) (A * B) :=
  rfl

/-- The trace form is symmetric, so reflexive. -/
private theorem traceForm_isRefl : traceForm.IsRefl :=
  LinearMap.IsSymm.isRefl ⟨fun A B ↦ LinearMap.trace_mul_comm ℚ A B⟩

/-- The trace form is definite on the self-adjoint endomorphisms, the form of the Leech lattice
being positive definite. -/
private theorem eq_zero_of_trace_mul_self_eq_zero (hA : leechLattice.form.IsSelfAdjoint A)
    (h : LinearMap.trace ℚ (Fin 24 → ℚ) (A * A) = 0) : A = 0 :=
  (LinearMap.BilinForm.trace_mul_eq_zero_iff_of_isAdjointPair leechLattice.form
    leechLattice.isSymm (fun x hx ↦ leechLattice.isPosDef_iff.mp isPosDef_leechLattice x hx)
    hA).mp h

/-- The orthogonal complement for the trace form, inside the traceless self-adjoint
endomorphisms annihilating `v`, of a space stable under the stabilizer of `v` is stable. -/
private theorem stableUnderStabilizer_orthogonal_inf {v : Fin 24 → ℚ}
    (hW : StableUnderStabilizer v W) :
    StableUnderStabilizer v
      (traceForm.orthogonal W ⊓ leechLattice.form.tracelessSelfAdjointSubmodule v) := by
  intro g hg C hC
  refine Submodule.mem_inf.mpr ⟨fun D hD ↦ ?_, ?_⟩
  · -- Conjugation preserves the trace form, and `g⁻¹ D g` lies in `W`.
    have h := hC.1 _ (hW g⁻¹ (inv_apply_eq_self hg) D hD)
    rw [traceForm_apply, ← LinearMap.trace_conj' _ (g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ))] at h
    simpa [Isometry.toLinearEquiv_inv, Module.End.mul_eq_comp, LinearEquiv.conj_comp] using h
  · have h := (conj_mem_tracelessSelfAdjointSubmodule_iff g).mpr hC.2
    rwa [hg] at h

/-- **Irreducibility of the traceless symmetric square of the complement of a minimal vector.**
Let `v` be a minimal vector of the Leech lattice. A space of traceless self-adjoint
endomorphisms annihilating `v` that is preserved by conjugation with every isometry of the
lattice fixing `v` is zero or consists of all of these endomorphisms. -/
theorem eq_bot_or_eq_tracelessSelfAdjointSubmodule_of_forall_conj_mem {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4)
    (hWT : W ≤ leechLattice.form.tracelessSelfAdjointSubmodule (v : Fin 24 → ℚ))
    (hW : ∀ g : Co0, g (v : Fin 24 → ℚ) = v → ∀ A ∈ W,
      (g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj A ∈ W) :
    W = ⊥ ∨ W = leechLattice.form.tracelessSelfAdjointSubmodule (v : Fin 24 → ℚ) := by
  obtain ⟨L, hLT, hL0, hL⟩ := exists_ne_zero_forall_mem hv
  -- The trace form is definite on `W`, so `W` and its orthogonal complement are complementary.
  have hcompl := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := W)
    traceForm_isRefl).mpr (Submodule.disjoint_def.mpr fun C hC hC' ↦
      eq_zero_of_trace_mul_self_eq_zero (mem_tracelessSelfAdjointSubmodule_iff.mp (hWT hC)).1
        (hC' C hC))
  have hsup : W ⊔ traceForm.orthogonal W ⊓
        leechLattice.form.tracelessSelfAdjointSubmodule (v : Fin 24 → ℚ) =
      leechLattice.form.tracelessSelfAdjointSubmodule (v : Fin 24 → ℚ) := by
    rw [← sup_inf_assoc_of_le _ hWT, hcompl.sup_eq_top, top_inf_eq]
  by_cases hne : W = ⊥
  · exact Or.inl hne
  -- Otherwise the complement of `W` is zero: it is stable, and were it nonzero, the
  -- endomorphism `L` would lie in `W` and be orthogonal to `W`.
  have hbot : traceForm.orthogonal W ⊓
      leechLattice.form.tracelessSelfAdjointSubmodule (v : Fin 24 → ℚ) = ⊥ := by
    by_contra hne'
    have hLW' := hL _ (stableUnderStabilizer_orthogonal_inf hW) inf_le_right hne'
    exact hL0 (eq_zero_of_trace_mul_self_eq_zero (mem_tracelessSelfAdjointSubmodule_iff.mp hLT).1
      (hLW'.1 L (hL W hW hWT hne)))
  rw [hbot, sup_bot_eq] at hsup
  exact Or.inr hsup

/-- The space of traceless self-adjoint endomorphisms annihilating a minimal vector of the Leech
lattice is not zero. -/
theorem tracelessSelfAdjointSubmodule_ne_bot {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    leechLattice.form.tracelessSelfAdjointSubmodule (v : Fin 24 → ℚ) ≠ ⊥ := by
  obtain ⟨L, hLT, hL0, -⟩ := exists_ne_zero_forall_mem hv
  exact (Submodule.ne_bot_iff _).mpr ⟨L, hLT, hL0⟩

/-! ### The dimensions of the constituents of the symmetric square -/

/-- The endomorphisms of the ambient space of the Leech lattice that are self-adjoint for its
form make up a space of dimension `300 = 24 · 25 / 2`: the symmetric square of the ambient
space, the representation `300_x` of Höhn and Seysen. -/
theorem finrank_selfAdjointSubmodule :
    Module.finrank ℚ leechLattice.form.selfAdjointSubmodule = 300 := by
  rw [LinearMap.BilinForm.finrank_selfAdjointSubmodule leechLattice.isSymm
    leechLattice.form_nondegenerate, Module.finrank_fin_fun]

/-- The orthogonal complement of a nonzero vector of the ambient space of the Leech lattice has
dimension `23`. -/
theorem finrank_orthogonal_span_singleton {v : Fin 24 → ℚ} (hv : v ≠ 0) :
    Module.finrank ℚ (leechLattice.form.orthogonal (ℚ ∙ v)) = 23 := by
  rw [LinearMap.BilinForm.finrank_orthogonal leechLattice.form_nondegenerate,
    finrank_span_singleton hv, Module.finrank_fin_fun]

/-- **The dimension of the traceless symmetric square of the complement of a vector.** For a
nonzero vector `v` of the ambient space of the Leech lattice, the traceless self-adjoint
endomorphisms annihilating `v` make up a space of dimension `275 = 300 - 25`. For a minimal
vector `v` this space is the constituent `275` of the restriction of `300_x` to the stabilizer
of `v`, in Lemma 2.1 of Höhn and Seysen. -/
theorem finrank_tracelessSelfAdjointSubmodule {v : Fin 24 → ℚ} (hv : v ≠ 0) :
    Module.finrank ℚ (leechLattice.form.tracelessSelfAdjointSubmodule v) = 275 := by
  rw [LinearMap.BilinForm.finrank_tracelessSelfAdjointSubmodule leechLattice.isSymm
    leechLattice.form_nondegenerate
    (leechLattice.isPosDef_iff.mp isPosDef_leechLattice v hv).ne' (by simp),
    Module.finrank_fin_fun]

end Co0

end TauCeti.Sporadic
