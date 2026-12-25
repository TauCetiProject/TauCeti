/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Homotopy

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

* `TauCeti.TwistingCocycle.IsTranspose`: a twisting cocycle is the transpose of another one, read
  through a map of the algebras.
* `TauCeti.DGBimoduleCat.IsReversal`: a linear map of DG bimodules exchanging the two actions.
* `TauCeti.BimoduleContinuationCocycle.transpose`, `TauCeti.BimoduleParametrizedCocycle.transpose`:
  the transposes.

## Main results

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

/-- A twisting cocycle `m'` over `𝒜'` **is the transpose** of the twisting cocycle `m` over `𝒜`,
read through the map `r : A → A'`: it is graded by minus the grading of `m`, and its entry from `y`
to `x` is `-(-1) ^ ((ind x - ind y) choose 2) • r (m x y)`. -/
structure TwistingCocycle.IsTranspose (r : A → A') (m : TwistingCocycle 𝒜 dA P ind)
    (m' : TwistingCocycle 𝒜' dA' P ind') : Prop where
  /-- The transpose is graded by minus the grading. -/
  ind_eq : ∀ x, ind' x = -ind x
  /-- The entries of the transpose. -/
  m_eq : ∀ x y, m'.m y x = -((quadraticExponent (ind x - ind y)).negOnePow • r (m.m x y))

omit [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] in
/-- **Being a transpose is symmetric**: if `m'` is the transpose of `m` through `r`, then `m` is the
transpose of `m'` through every linear left inverse of `r`. -/
theorem TwistingCocycle.IsTranspose.symm {r : A → A'} {m : TwistingCocycle 𝒜 dA P ind}
    {m' : TwistingCocycle 𝒜' dA' P ind'} (h : m.IsTranspose r m') {r' : A' →ₗ[R] A}
    (hr : Function.LeftInverse r' r) : m'.IsTranspose r' m where
  ind_eq x := by rw [h.ind_eq, neg_neg]
  m_eq y x := by
    rw [h.m_eq, map_neg, map_zsmul_unit, hr, h.ind_eq, h.ind_eq, neg_sub_neg, smul_neg, neg_neg,
      smul_smul, Int.units_mul_self, one_smul]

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

/-- The transpose sign of `a + b` is the product of those of `a` and `b`, up to the Koszul sign
`(-1) ^ (a * b)`, which is absorbed when it is compared with other signs. -/
private theorem quadraticExponent_sign {a b e e' : ℤ} (h : Even (a * b + e - e')) :
    (quadraticExponent (a + b)).negOnePow * e.negOnePow =
      e'.negOnePow * ((quadraticExponent a).negOnePow * (quadraticExponent b).negOnePow) := by
  rw [quadraticExponent_add]
  simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  convert h using 1
  ring

variable {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB} {N' : DGBimoduleCat.{uR, uB', uA', uN'} hB' hA'}
  {rA : A → A'} {rB : B → B'} {ρ : N →ₗ[R] N'} (hρ : DGBimoduleCat.IsReversal rA rB ρ)
  {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {mP' : TwistingCocycle 𝒜' dA' P ind'} {mQ' : TwistingCocycle ℬ' dB' Q indQ'}
  (hP : mP.IsTranspose rA mP') (hQ : mQ.IsTranspose rB mQ')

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
      rw [map_zsmul_unit, hρ.map_op_smul_of_mem (mQ.mem_graded z y) (ν.mem_graded x z), hQ.m_eq,
        neg_smul, smul_comm (_ • rB _), smul_assoc, smul_smul, smul_smul, smul_smul,
        ← Units.neg_smul, ← sub_add_sub_cancel (ind x) (indQ z) (indQ y), mul_assoc,
        ← Int.negOnePow_add, quadraticExponent_sign (e' := 1) ⟨(ind x - indQ z) *
          (indQ z - indQ y) - 1, by ring⟩]
      simp
    · -- The summand through `z : P`, from `mP x z • ν z y`.
      rw [hρ.map_smul_of_mem (mP.mem_graded x z) (ν.mem_graded z y), hP.m_eq, hP.ind_eq, hQ.ind_eq,
        op_neg, neg_smul, op_smul, smul_comm (_ • op (rA _)), smul_assoc, smul_neg, smul_smul,
        smul_smul, smul_smul, ← Units.neg_smul, ← sub_add_sub_cancel (ind x) (ind z) (indQ y),
        quadraticExponent_sign (e' := ind z - indQ y) ⟨(ind x - ind z) * (ind z - indQ y) -
          (ind z - indQ y), by ring⟩, neg_sub_neg, Int.negOnePow_sub _ 1]
      simp [mul_comm, mul_left_comm]

/-- The entries of the transpose of a continuation cocycle through a bimodule. -/
@[simp]
theorem transpose_ν (ν : BimoduleContinuationCocycle mP mQ N) (y : Q) (x : P) :
    (ν.transpose hρ hP hQ).ν y x =
      (quadraticExponent (ind x - indQ y)).negOnePow • ρ (ν.ν x y) :=
  (rfl)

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
      rw [map_zsmul_unit, hρ.map_op_smul_of_mem (mQ.mem_graded z y) (η.mem_graded x z), hQ.m_eq,
        hQ.ind_eq, hQ.ind_eq, neg_smul, smul_comm (_ • rB _), smul_assoc, smul_neg, smul_smul,
        smul_smul, smul_smul, smul_smul, ← Units.neg_smul,
        ← sub_add_sub_cancel (ind x) (indQ z) (indQ y), mul_assoc, ← Int.negOnePow_add,
        quadraticExponent_sign (e' := indQ z - indQ y - 1) ⟨(ind x - indQ z) * (indQ z - indQ y),
          by ring⟩, neg_sub_neg, Int.negOnePow_sub _ 1]
      simp [mul_assoc]
    · -- The summand through `z : P`, from `mP x z • η z y`.
      rw [map_zsmul_unit, hρ.map_smul_of_mem (mP.mem_graded x z) (η.mem_graded z y), hP.m_eq,
        hP.ind_eq, hQ.ind_eq, op_neg, neg_smul, op_smul, smul_comm (_ • op (rA _)), smul_assoc,
        smul_neg, smul_smul, smul_smul, smul_smul, smul_smul, ← Units.neg_smul,
        ← sub_add_sub_cancel (ind x) (ind z) (indQ y), mul_assoc, ← Int.negOnePow_add,
        quadraticExponent_sign (e' := ind z - indQ y - 1)
          ⟨(ind x - ind z) * (ind z - indQ y) + (ind x - ind z) - (ind z - indQ y), by ring⟩,
        neg_sub_neg, Int.negOnePow_sub _ 1]
      simp [mul_comm, mul_left_comm]

/-- The entries of the transpose of a parametrized cocycle through a bimodule. -/
@[simp]
theorem transpose_h (η : BimoduleParametrizedCocycle ν₀ ν₁) (y : Q) (x : P) :
    (η.transpose hρ hP hQ).h y x = (quadraticExponent (ind x - indQ y)).negOnePow • ρ (η.h x y) :=
  (rfl)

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
  have htt (ν : BimoduleContinuationCocycle mP mQ N) :
      (ν.transpose hρ hP hQ).transpose hρ' (hQ.symm hB'B) (hP.symm hA'A) = ν := by
    ext x y
    rw [transpose_ν, transpose_ν, map_zsmul_unit, hρρ, hP.ind_eq, hQ.ind_eq, neg_sub_neg,
      smul_smul, Int.units_mul_self, one_smul]
  obtain ⟨η⟩ := h
  have η' := η.transpose hρ' (hQ.symm hB'B) (hP.symm hA'A)
  rw [htt, htt] at η'
  exact ⟨η'⟩

end TauCeti
