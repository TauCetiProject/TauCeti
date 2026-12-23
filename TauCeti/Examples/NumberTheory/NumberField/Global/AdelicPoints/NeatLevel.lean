/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.NeatPoint
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel.OnePrime

/-!
# Examples of neat and non-neat levels

* For the additive group `𝔾ₐ = Spec K[X]`, every rational point is unipotent, so every level of
  `𝔾ₐ(𝔸_{K,f})`, for instance the compact open integral adeles, is a neat level.
* For `GL₁`, the whole group `GL₁(𝔸_{K,f})` is not a neat level over any field `L` in which
  `2 ≠ 0`: its arithmetic group at `x = 1` is all of `GL₁(K)`, which contains `-1`, a point of
  order two with eigenvalue `-1`.
* The principal level `K(3) ≤ GL₂(𝔸_{ℚ,f})` is neat, by the congruence criterion at `p = 3`.
* The principal level `K(4) ≤ GLₙ(𝔸_{K,f})` is neat as soon as `2` is nonzero in `K` and lies in
  some prime `v` of `R`, whatever the ramification of `v` over `2`.
* The principal level `K(2) ≤ GLₙ(𝔸_{K,f})` is not neat over any field `L` in which
  `2 ≠ 0`, for `n ≥ 1`: it contains `-1`. So the bound `3 ≤ p ^ e` in the criterion cannot be
  lowered to `2 ≤ p ^ e`.
-/

public section

open IsDedekindDomain TauCeti TauCeti.AdelicPoints

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (L : Type*) [Field L] [Algebra K L]

-- Every level of the additive group is neat.
example (U : Subgroup (FiniteAdelicPoints R K (SymmetricAlgebra K K))) : IsNeatLevel L U :=
  isNeatLevel_of_forall_isUnipotentPoint (AdditiveGroup.isUnipotentPoint K) U

-- The whole of `GL₁(𝔸_{K,f})` is not a neat level: `Γ_{1,⊤} = GL₁(K)` contains `-1`.
example [NeZero (2 : L)] :
    ¬IsNeatLevel L
      (⊤ : Subgroup (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K 1))) :=
  fun h ↦ GeneralLinear.not_isNeatPoint_diagGL_of_eq_neg_one (d := ![-1]) (i := 0) rfl
    (isNeatLevel_iff.mp h 1 _ (by simp))

-- `K(3) ≤ GL₂(𝔸_{ℚ,f})` is neat.
example (L : Type*) [Field L] [Algebra ℚ L] :
    IsNeatLevel L ((FiniteAdeleRing.principalLevel ℚ (Fin 2) (Ideal.span {(3 : ℤ)})).comap
      (GeneralLinear.pointsMulEquiv (R := ℚ) 2).toMonoidHom) :=
  isNeatLevel_comap_principalLevel L 2 (e := 1) Nat.prime_three
    (v := .ofPrime (Ideal.prime_span_singleton_iff.mpr Int.prime_three))
    (Ideal.mem_span_singleton_self _) (by simp) (by simp) (by simp)

-- `K(4)` is neat, also when `2` is ramified at `v`.
example (n : ℕ) {v : HeightOneSpectrum R} (hv : (2 : R) ∈ v.asIdeal) (hK : (2 : K) ≠ 0) :
    IsNeatLevel L ((FiniteAdeleRing.principalLevel K (Fin n) (Ideal.span {(4 : R)})).comap
      (GeneralLinear.pointsMulEquiv (R := K) n).toMonoidHom) :=
  isNeatLevel_comap_principalLevel L n (v := v) (e := 2) Nat.prime_two (mod_cast hv)
    (mod_cast hK) (by simp) (by norm_num)

-- `K(2)` is not neat: `-1 = 1 + 2 • (-1)` lies in it.
example [NeZero (2 : L)] (n : ℕ) [NeZero n] :
    ¬IsNeatLevel L ((FiniteAdeleRing.principalLevel K (Fin n) (Ideal.span {(2 : R)})).comap
      (GeneralLinear.pointsMulEquiv (R := K) n).toMonoidHom) := by
  refine fun h ↦ GeneralLinear.not_isNeatPoint_diagGL_of_eq_neg_one (k := K) (d := fun _ ↦ -1)
    (i := (0 : Fin n)) rfl (isNeatLevel_iff.mp h 1 _ ?_)
  -- The diagonal image of `-1 ∈ GLₙ(K)` is that of `-1 ∈ GLₙ(R)`.
  have hmem := FiniteAdeleRing.map_algebraMap_mem_principalLevel (K := K) (ι := Fin n)
    (N := Ideal.span {(2 : R)}) (g := -1) fun i j ↦ by
      rcases eq_or_ne i j with rfl | hij
      · simpa [Ideal.mem_span_singleton] using ⟨-1, by ring⟩
      · simp [hij]
  rw [levelArithmetic_one, Subgroup.mem_comap, Subgroup.mem_comap]
  convert hmem using 1
  ext i j
  rcases eq_or_ne i j with rfl | hij <;> simp [finiteDiagonal_def, *]
