/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Homotopy
public import TauCeti.Algebra.Homology.DG.Twisted.Transpose

/-!
# Transposes of continuation cocycles through a bimodule

Let `N` be a differential graded `(𝒜, ℬ)`-bimodule and `N'` a differential graded
`(ℬ', 𝒜')`-bimodule. A **reversal** from `N` to `N'` over maps `rA : A → A'` and `rB : B → B'`
(`TauCeti.DGBimoduleCat.IsReversal`) is a linear map `ρ : N → N'` of degree `0` which commutes with
the differentials and exchanges the two actions with the Koszul sign:

`ρ (a • n) = (-1) ^ (|a| |n|) • ρ n • rA a`,  `ρ (n • b) = (-1) ^ (|b| |n|) • rB b • ρ n`.

The example in view is the reversal of paths, from the chains of the Moore paths from `a` to `b` to
the chains of those from `b` to `a`, over the reversal of loops.

Let the twisting cocycles `mP'` and `mQ'`, over `𝒜'` and `ℬ'`, be the transposes of `mP` and `mQ`
read through `rA` and `rB` (`TauCeti.TwistingCocycle.IsTranspose`). A reversal then carries a
continuation cocycle `ν` through `N` from `mP` to `mQ` to a continuation cocycle through `N'` from
`mQ'` to `mP'`, with entries `(-1) ^ ((ind x - ind y) choose 2) • ρ (ν x y)`, and a parametrized
cocycle between two such cocycles to one between their transposes. This is the version through a
bimodule of `TauCeti.ContinuationCocycle.transpose` and `TauCeti.ParametrizedCocycle.transpose`.

If `ρ` has a left inverse which is also a reversal, two continuation cocycles are joined by a
parametrized cocycle as soon as their transposes are.

## Main definitions

* `TauCeti.DGBimoduleCat.IsReversal`: a linear map of DG bimodules exchanging the two actions.
* `TauCeti.BimoduleContinuationCocycle.transpose`, `TauCeti.BimoduleParametrizedCocycle.transpose`:
  the transposes.

## Main results

* `TauCeti.BimoduleContinuationCocycle.transpose_transpose`,
  `TauCeti.BimoduleParametrizedCocycle.transpose_transpose_h`: transposing twice returns the
  original cocycle.
* `TauCeti.BimoduleContinuationCocycle.nonempty_bimoduleParametrizedCocycle_of_transpose`: a
  parametrized cocycle between the transposes gives one between the cocycles.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 7 and 9.
-/

public section

open MulOpposite

namespace TauCeti

open InternalGrading

universe uR uA uB uA' uB' uN uN' uP

variable {R : Type uR} [CommRing R]
  {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
  {A' : Type uA'} [Ring A'] [Algebra R A'] {𝒜' : ℤ → Submodule R A'} [GradedAlgebra 𝒜']
  {dA' : A' →ₗ[R] A'}
  {B : Type uB} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}
  {B' : Type uB'} [Ring B'] [Algebra R B'] {ℬ' : ℤ → Submodule R B'} [GradedAlgebra ℬ']
  {dB' : B' →ₗ[R] B'}
  {P : Type uP} [Fintype P] {ind ind' : P → ℤ} {Q : Type uP} [Fintype Q] {indQ indQ' : Q → ℤ}

variable {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hA' : IsDGAlgebra 𝒜' dA'}
  {hB' : IsDGAlgebra ℬ' dB'}

/-- A linear map `ρ : N → N'` from a DG `(𝒜, ℬ)`-bimodule to a DG `(ℬ', 𝒜')`-bimodule **is a
reversal** over the maps `rA : A → A'` and `rB : B → B'`: it has degree `0`, it commutes with the
differentials, and it exchanges the left and right actions, with the Koszul sign. -/
structure DGBimoduleCat.IsReversal {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
    {N' : DGBimoduleCat.{uR, uB', uA', uN'} hB' hA'} (rA : A → A') (rB : B → B')
    (ρ : N →ₗ[R] N') : Prop where
  /-- A reversal preserves degrees. -/
  map_mem : ∀ {q : ℤ} {n : N}, n ∈ N.grading q → ρ n ∈ N'.grading q
  /-- A reversal commutes with the differentials. -/
  map_differential : ∀ n, ρ (N.differential n) = N'.differential (ρ n)
  /-- A reversal turns the left action into the right action. -/
  map_smul_of_mem : ∀ {p q : ℤ} {a : A} {n : N}, a ∈ 𝒜 p → n ∈ N.grading q →
    ρ (a • n) = (p * q).negOnePow • (op (rA a) • ρ n)
  /-- A reversal turns the right action into the left action. -/
  map_op_smul_of_mem : ∀ {p q : ℤ} {b : B} {n : N}, b ∈ ℬ p → n ∈ N.grading q →
    ρ (op b • n) = (p * q).negOnePow • (rB b • ρ n)

variable {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB} {N' : DGBimoduleCat.{uR, uB', uA', uN'} hB' hA'}
  {rA : A → A'} {rB : B → B'} {ρ : N →ₗ[R] N'} (hρ : DGBimoduleCat.IsReversal rA rB ρ)
  {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {mP' : TwistingCocycle 𝒜' dA' P ind'} {mQ' : TwistingCocycle ℬ' dB' Q indQ'}
  (hP : mP.IsTranspose rA mP') (hQ : mQ.IsTranspose rB mQ')

/-! ### The transposed summands -/

include hρ in
/-- **A reversed right action, with the transpose sign.** For an entry `b` of degree `k - j + 1`
and an element `n` of degree `j - i + c`, the transpose sign of `i - k` times `ρ (n • b)` is the
transposed entry `-(-1) ^ ((j - k) choose 2) • rB b` acting on the left on
`(-1) ^ ((i - j) choose 2) • ρ n`, up to the sign `(-1) ^ (i - j + c (j - k + 1) + 1)`. Since
`(u + v choose 2) = (u choose 2) + (v choose 2) + u v`, the transpose signs absorb the Koszul sign
of the reversal, up to the degree offset `c`. -/
private theorem transposeSign_smul_map_op_smul {i j k c : ℤ} {b : B} {n : N}
    (hb : b ∈ ℬ (k - j + 1)) (hn : n ∈ N.grading (j - i + c)) :
    (quadraticExponent (i - k)).negOnePow • ρ (op b • n) =
      (i - j + c * (j - k + 1) + 1).negOnePow •
        (-((quadraticExponent (j - k)).negOnePow • rB b) •
          (quadraticExponent (i - j)).negOnePow • ρ n) := by
  rw [hρ.map_op_smul_of_mem hb hn, neg_smul, smul_assoc, smul_comm (rB b), smul_smul,
    ← Units.neg_smul, smul_smul, smul_smul, show i - k = (i - j) + (j - k) by ring,
    quadraticExponent_add]
  congr 1
  simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_iff]
  exact ⟨(i - j) * (j - k) - (i - j) - c * (j - k) - 1, by ring⟩

include hρ in
/-- **A reversed left action, with the transpose sign.** For an entry `a` of degree `j - i + 1` and
an element `n` of degree `k - j + c`, the transpose sign of `i - k` times `ρ (a • n)` is the
transposed entry `-(-1) ^ ((i - j) choose 2) • rA a` acting on the right on
`(-1) ^ ((j - k) choose 2) • ρ n`, up to the sign `(-1) ^ (j - k + c (i - j + 1) + 1)`. -/
private theorem transposeSign_smul_map_smul {i j k c : ℤ} {a : A} {n : N}
    (ha : a ∈ 𝒜 (j - i + 1)) (hn : n ∈ N.grading (k - j + c)) :
    (quadraticExponent (i - k)).negOnePow • ρ (a • n) =
      (j - k + c * (i - j + 1) + 1).negOnePow •
        (op (-((quadraticExponent (i - j)).negOnePow • rA a)) •
          (quadraticExponent (j - k)).negOnePow • ρ n) := by
  rw [hρ.map_smul_of_mem ha hn, op_neg, op_smul, neg_smul, smul_assoc, smul_comm (op (rA a)),
    smul_smul, ← Units.neg_smul, smul_smul, smul_smul, show i - k = (i - j) + (j - k) by ring,
    quadraticExponent_add]
  congr 1
  simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_iff]
  exact ⟨(i - j) * (j - k) - (j - k) - (i - j) * c - 1, by ring⟩

/-! ### The transpose of a continuation cocycle -/

namespace BimoduleContinuationCocycle

/-- **The transpose of a continuation cocycle through a bimodule**: a reversal `ρ : N → N'` carries
a continuation cocycle `ν` through `N` from `mP` to `mQ` to the continuation cocycle through `N'`,
between the transposed twisting cocycles and in the opposite direction, with entries
`νᵀ y x = (-1) ^ ((ind x - ind y) choose 2) • ρ (ν x y)`. -/
def transpose (ν : BimoduleContinuationCocycle mP mQ N) :
    BimoduleContinuationCocycle mQ' mP' N' where
  ν y x := (quadraticExponent (ind x - indQ y)).negOnePow • ρ (ν.ν x y)
  mem_graded y x := Submodule.smul_of_tower_mem _ _ (by
    rw [hP.ind_eq, hQ.ind_eq, neg_sub_neg]
    exact hρ.map_mem (ν.mem_graded x y))
  continuation y x := by
    rw [LinearMapClass.map_smul_of_tower, ← hρ.map_differential, ν.continuation x y, map_add,
      map_sum, map_sum, smul_add, Finset.smul_sum, Finset.smul_sum, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ ?_
    · -- The summand through `z : Q`, from `ν x z • mQ z y`.
      rw [map_zsmul_unit, smul_comm, transposeSign_smul_map_op_smul hρ (mQ.mem_graded z y)
        (c := 0) (by rw [add_zero]; exact ν.mem_graded x z), ← hQ.m_eq, smul_smul,
        ← Int.negOnePow_add, Int.negOnePow_even _ ⟨ind x - indQ z, by ring⟩, one_smul]
    · -- The summand through `z : P`, from `mP x z • ν z y`.
      rw [transposeSign_smul_map_smul hρ (mP.mem_graded x z) (c := 0)
        (by rw [add_zero]; exact ν.mem_graded z y), ← hP.m_eq, hP.ind_eq, hQ.ind_eq]
      congr 1
      rw [Int.negOnePow_eq_iff]
      exact ⟨1, by ring⟩

/-- The entries of the transpose of a continuation cocycle through a bimodule. -/
@[simp]
theorem transpose_ν (ν : BimoduleContinuationCocycle mP mQ N) (y : Q) (x : P) :
    (ν.transpose hρ hP hQ).ν y x =
      (quadraticExponent (ind x - indQ y)).negOnePow • ρ (ν.ν x y) :=
  (rfl)

/-- **Transposing twice returns the original cocycle**, for a reversal `ρ` with a left inverse `ρ'`
which is a reversal over linear left inverses of the maps of algebras: the two transpose signs
cancel. -/
theorem transpose_transpose {rA' : A' →ₗ[R] A} {rB' : B' →ₗ[R] B} {ρ' : N' →ₗ[R] N}
    (hρ' : DGBimoduleCat.IsReversal rB' rA' ρ') (hA'A : Function.LeftInverse rA' rA)
    (hB'B : Function.LeftInverse rB' rB) (hρρ : Function.LeftInverse ρ' ρ)
    (ν : BimoduleContinuationCocycle mP mQ N) :
    (ν.transpose hρ hP hQ).transpose hρ' (hQ.symm hB'B) (hP.symm hA'A) = ν := by
  ext x y
  rw [transpose_ν, transpose_ν, map_zsmul_unit, hρρ, hP.ind_eq, hQ.ind_eq, neg_sub_neg,
    smul_smul, Int.units_mul_self, one_smul]

end BimoduleContinuationCocycle

/-! ### The transpose of a parametrized cocycle -/

namespace BimoduleParametrizedCocycle

variable {ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N}

/-- **The transpose of a parametrized cocycle through a bimodule**: a reversal `ρ : N → N'` carries
a parametrized cocycle `η` from `ν₀` to `ν₁` to the parametrized cocycle from `ν₀ᵀ` to `ν₁ᵀ` with
entries `ηᵀ y x = (-1) ^ ((ind x - ind y) choose 2) • ρ (η x y)`. -/
def transpose (η : BimoduleParametrizedCocycle ν₀ ν₁) :
    BimoduleParametrizedCocycle (ν₀.transpose hρ hP hQ) (ν₁.transpose hρ hP hQ) where
  h y x := (quadraticExponent (ind x - indQ y)).negOnePow • ρ (η.h x y)
  mem_graded y x := Submodule.smul_of_tower_mem _ _ (by
    rw [hP.ind_eq, hQ.ind_eq, neg_sub_neg]
    exact hρ.map_mem (η.mem_graded x y))
  parametrized y x := by
    rw [LinearMapClass.map_smul_of_tower, ← hρ.map_differential, η.parametrized x y, map_add,
      map_add, map_sub, map_sum, map_sum, smul_add, smul_add, smul_sub, Finset.smul_sum,
      Finset.smul_sum, add_right_comm]
    -- The difference of the transposed continuation cocycles matches on the nose; compare the sums.
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
      refine Finset.sum_congr rfl fun z _ ↦ ?_
    · -- The summand through `z : Q`, from `η x z • mQ z y`.
      rw [map_zsmul_unit, smul_comm, transposeSign_smul_map_op_smul hρ (mQ.mem_graded z y)
        (c := -1) (by rw [← sub_eq_add_neg]; exact η.mem_graded x z), ← hQ.m_eq, smul_smul,
        ← Int.negOnePow_add, hQ.ind_eq, hQ.ind_eq]
      congr 1
      rw [Int.negOnePow_eq_iff]
      exact ⟨ind x - 2 * indQ z + indQ y, by ring⟩
    · -- The summand through `z : P`, from `mP x z • η z y`.
      rw [map_zsmul_unit, smul_comm, transposeSign_smul_map_smul hρ (mP.mem_graded x z)
        (c := -1) (by rw [← sub_eq_add_neg]; exact η.mem_graded z y), ← hP.m_eq, smul_smul,
        ← Int.negOnePow_add, hP.ind_eq, hQ.ind_eq]
      congr 1
      rw [Int.negOnePow_eq_iff]
      exact ⟨0, by ring⟩

/-- The entries of the transpose of a parametrized cocycle through a bimodule. -/
@[simp]
theorem transpose_h (η : BimoduleParametrizedCocycle ν₀ ν₁) (y : Q) (x : P) :
    (η.transpose hρ hP hQ).h y x = (quadraticExponent (ind x - indQ y)).negOnePow • ρ (η.h x y) :=
  (rfl)

/-- **Transposing twice returns the original entries** of a parametrized cocycle, for a reversal `ρ`
with a left inverse `ρ'` which is a reversal over linear left inverses of the maps of algebras. -/
theorem transpose_transpose_h {rA' : A' →ₗ[R] A} {rB' : B' →ₗ[R] B} {ρ' : N' →ₗ[R] N}
    (hρ' : DGBimoduleCat.IsReversal rB' rA' ρ') (hA'A : Function.LeftInverse rA' rA)
    (hB'B : Function.LeftInverse rB' rB) (hρρ : Function.LeftInverse ρ' ρ)
    (η : BimoduleParametrizedCocycle ν₀ ν₁) (x : P) (y : Q) :
    ((η.transpose hρ hP hQ).transpose hρ' (hQ.symm hB'B) (hP.symm hA'A)).h x y = η.h x y := by
  rw [transpose_h, transpose_h, map_zsmul_unit, hρρ, hP.ind_eq, hQ.ind_eq, neg_sub_neg,
    smul_smul, Int.units_mul_self, one_smul]

end BimoduleParametrizedCocycle

include hρ hP hQ in
/-- **Parametrized cocycles are detected on the transposes.** Let `ρ : N → N'` be a reversal with a
left inverse `ρ'` which is a reversal over linear left inverses of the maps of algebras. Two
continuation cocycles through `N` whose transposes are joined by a parametrized cocycle are joined
by a parametrized cocycle: the transpose of the transpose is the original cocycle. -/
theorem BimoduleContinuationCocycle.nonempty_bimoduleParametrizedCocycle_of_transpose
    {rA' : A' →ₗ[R] A} {rB' : B' →ₗ[R] B} {ρ' : N' →ₗ[R] N}
    (hρ' : DGBimoduleCat.IsReversal rB' rA' ρ') (hA'A : Function.LeftInverse rA' rA)
    (hB'B : Function.LeftInverse rB' rB) (hρρ : Function.LeftInverse ρ' ρ)
    {ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N}
    (h : Nonempty (BimoduleParametrizedCocycle (ν₀.transpose hρ hP hQ)
      (ν₁.transpose hρ hP hQ))) :
    Nonempty (BimoduleParametrizedCocycle ν₀ ν₁) := by
  obtain ⟨η⟩ := h
  have η' := η.transpose hρ' (hQ.symm hB'B) (hP.symm hA'A)
  rw [transpose_transpose hρ hP hQ hρ' hA'A hB'B hρρ,
    transpose_transpose hρ hP hQ hρ' hA'A hB'B hρρ] at η'
  exact ⟨η'⟩

end TauCeti
