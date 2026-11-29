module

public import TauCeti.NumberTheory.MulChar.ThetaChar
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal

/-!
# Green's cuspidal functions `τ_P` and label characters `Ξ_c`

For a finite field `k`, a field extension `K / k`, a multiplicative character `T : MulChar K ℂ`,
and a polynomial `P : k[X]` of degree `d`, we define total extensions of Green's cuspidal function
`τ_P` and the label-character homomorphism `Ξ_c`:

* `greenTau T P` is `(-1)^d` times the rank-`d` part of `greenCuspidal K θ_x`, where
  `x = chosenRoot K P` and `θ_x = T.thetaChar (|k|^d - 1) x`. This realizes the roadmap function
  `τ_P` of §4.4 when `K` is algebraically closed, `T` is injective on `Kˣ`, and `P` is monic
  irreducible with `P.coeff 0 ≠ 0`.
* `labelChar T : k[X] →* HallAlgebra k` multiplies `greenTau T P` over the monic irreducible
  factors `P` of `c ≠ 0` (and sends `0 ↦ 0`). This realizes the label character `Ξ_c` of §5.3 when
  `c` is a monic squarefree polynomial with `c.coeff 0 ≠ 0`.

## Main definitions

* `TauCeti.HallAlgebra.chosenRoot`: a chosen root of `P : k[X]` in `K` (arbitrary if none exists).
* `TauCeti.HallAlgebra.greenTau`: total extension of Green's cuspidal class function
  `τ_P : HallAlgebra k`.
* `TauCeti.HallAlgebra.labelChar`: total extension of the multiplicative map
  `k[X] →* HallAlgebra k` sending `c ≠ 0` to the product of `greenTau T P` over the monic
  irreducible factors `P` of `c` (and `0 ↦ 0`).

## Main results

* `TauCeti.HallAlgebra.aeval_chosenRoot`: if `P` has a root in `K`, then `chosenRoot K P` is one.
* `TauCeti.HallAlgebra.aeval_chosenRoot_of_isAlgClosed`: over an algebraically closed field `K`,
  `chosenRoot K P` is a root of any polynomial `P` of nonzero degree.
* `TauCeti.HallAlgebra.chosenRoot_X_sub_C`: `chosenRoot K (X - C a) = algebraMap k K a`.
* `TauCeti.HallAlgebra.chosenRoot_normalize` and `TauCeti.HallAlgebra.greenTau_normalize`:
  invariance of `chosenRoot` and `greenTau` under `normalize`.
* `TauCeti.HallAlgebra.greenTau_apply` and `TauCeti.HallAlgebra.greenTau_eq_zero_of_dim_ne`:
  pointwise formula and rank support of `greenTau T P`.
* `TauCeti.HallAlgebra.isCuspidal_greenTau`: `greenTau T P` is cuspidal.
* `TauCeti.HallAlgebra.labelChar_zero` and `TauCeti.HallAlgebra.labelChar_eq_greenTau`:
  evaluation of `labelChar T` at `0` and at any irreducible polynomial `P`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/LocalGL/Green/TauFunctions.lean`
(`New.chosenRoot`, `New.aeval_chosenRoot`, `New.chosenRoot_X_sub_C`, `New.greenTau`,
`New.labelChar`, `New.labelChar_eq_greenTau`, `New.isCuspidal_greenTau`,
`New.greenTau_eq_zero_of_dim_ne`).
-/

public section

namespace TauCeti.HallAlgebra

open Polynomial UniqueFactorizationMonoid SimilarityClass

section ChosenRoot

variable {k : Type*} [Field k] (K : Type*) [Field K] [Algebra k K]

/-- A chosen root of `P : k[X]` in `K` (arbitrary if `P` has no root in `K`). -/
noncomputable def chosenRoot (P : k[X]) : K :=
  Classical.epsilon fun x : K ↦ Polynomial.aeval x P = 0

/-- If `P : k[X]` has a root in `K`, then `chosenRoot K P` is a root of `P`. -/
theorem aeval_chosenRoot {P : k[X]} (h : ∃ x : K, Polynomial.aeval x P = 0) :
    Polynomial.aeval (chosenRoot K P) P = 0 :=
  Classical.epsilon_spec h

/-- Over an algebraically closed field `K`, `chosenRoot K P` is a root of any polynomial `P : k[X]`
of nonzero degree. -/
theorem aeval_chosenRoot_of_isAlgClosed [IsAlgClosed K] {P : k[X]} (hP : P.natDegree ≠ 0) :
    Polynomial.aeval (chosenRoot K P) P = 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hdeg : (P.map (algebraMap k K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap k K).injective,
      Polynomial.degree_eq_natDegree hP0]
    exact_mod_cast hP
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P.map (algebraMap k K)) hdeg
  exact aeval_chosenRoot K ⟨x, by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]⟩

/-- The chosen root of `X - C a` in `K` is `algebraMap k K a`. -/
@[simp]
theorem chosenRoot_X_sub_C (a : k) : chosenRoot K (X - C a) = algebraMap k K a := by
  have h_root : Polynomial.aeval (chosenRoot K (X - C a)) (X - C a) = 0 :=
    aeval_chosenRoot K ⟨algebraMap k K a, by simp⟩
  simpa [sub_eq_zero] using h_root

/-- Multiplying a polynomial by a nonzero scalar does not change `chosenRoot`. -/
@[simp]
theorem chosenRoot_C_mul {a : k} (ha : a ≠ 0) (P : k[X]) :
    chosenRoot K (C a * P) = chosenRoot K P := by
  unfold chosenRoot
  congr 1
  ext x
  simp [ha]

/-- Normalizing a polynomial does not change `chosenRoot`. -/
@[simp]
theorem chosenRoot_normalize [DecidableEq k] (P : k[X]) :
    chosenRoot K (normalize P) = chosenRoot K P := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hP, mul_comm]
    exact chosenRoot_C_mul K (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP)) P

end ChosenRoot

section GreenTau

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- Total extension of Green's cuspidal function `τ_P`: `(-1)^d` times the rank-`d` part of
`greenCuspidal K θ_x`, where `d = P.natDegree`, `x = chosenRoot K P`, and
`θ_x = T.thetaChar (Nat.card k ^ d - 1) x`. Realizes §4.4 when `K` is algebraically closed, `T`
is injective on `Kˣ`, and `P` is monic irreducible with `P.coeff 0 ≠ 0`. -/
noncomputable def greenTau (T : MulChar K ℂ) (P : k[X]) : HallAlgebra k :=
  (-1 : ℂ) ^ P.natDegree •
    (greenCuspidal K (T.thetaChar (Nat.card k ^ P.natDegree - 1) (chosenRoot K P))).rankPart
      P.natDegree

/-- Pointwise evaluation of `greenTau T P` on a similarity class `c`. -/
@[simp]
theorem greenTau_apply (T : MulChar K ℂ) (P : k[X]) (c : SimilarityClass k) :
    greenTau T P c = if c.dim = P.natDegree then
      (-1 : ℂ) ^ P.natDegree *
        greenCuspidal K (T.thetaChar (Nat.card k ^ P.natDegree - 1) (chosenRoot K P)) c
    else 0 := by
  simp [greenTau, rankPart_apply]

/-- Normalizing a polynomial does not change `greenTau`. -/
@[simp]
theorem greenTau_normalize [DecidableEq k] (T : MulChar K ℂ) (P : k[X]) :
    greenTau T (normalize P) = greenTau T P := by
  have hdeg : (normalize P).natDegree = P.natDegree := by
    by_cases hP : P = 0
    · simp [hP]
    · rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hP, mul_comm,
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP))]
  simp [greenTau, hdeg]

/-- `greenTau T P` vanishes on all similarity classes of dimension different from `P.natDegree`. -/
theorem greenTau_eq_zero_of_dim_ne (T : MulChar K ℂ) (P : k[X]) {c : SimilarityClass k}
    (hc : c.dim ≠ P.natDegree) : greenTau T P c = 0 := by
  simp [hc]

end GreenTau

section GreenTauFintype

variable {k K : Type*} [Field k] [Fintype k] [Field K] [Algebra k K]

/-- Green's function `τ_P` is cuspidal for every polynomial `P : k[X]` and character
`T : MulChar K ℂ`. -/
theorem isCuspidal_greenTau (T : MulChar K ℂ) (P : k[X]) : (greenTau T P).IsCuspidal := by
  refine isCuspidal_iff.2 fun a b ha hb ↦ ?_
  have : Finite ((Fin b.dim → k) →ₗ[k] Fin a.dim → k) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ := Fintype.ofFinite ((Fin b.dim → k) →ₗ[k] Fin a.dim → k)
  rw [← ofEnd_rep a, ← ofEnd_rep b, blockAverage_ofEnd]
  have h_cusp := (isCuspidal_greenCuspidal K
    (T.thetaChar (Nat.card k ^ P.natDegree - 1) (chosenRoot K P))).blockAverage_eq_zero ha hb
  rw [← ofEnd_rep a, ← ofEnd_rep b, blockAverage_ofEnd] at h_cusp
  simp only [greenTau_apply, dim_ofEnd, Module.finrank_prod, Module.finrank_fin_fun]
  by_cases hdim : a.dim + b.dim = P.natDegree
  · simp only [hdim, ↓reduceIte, ← Finset.mul_expect, h_cusp, mul_zero]
  · simp [hdim]

end GreenTauFintype

section LabelChar

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- Total extension of the multiplicative label-character map `c ↦ Ξ_c : k[X] →* HallAlgebra k`,
sending a nonzero polynomial `c` to the product of `greenTau T P` over its monic irreducible
factors `P` (with multiplicity), and `0 ↦ 0`. Realizes §5.3 when `K` is algebraically closed, `T`
is injective on `Kˣ`, and `c` is monic squarefree with `c.coeff 0 ≠ 0`. -/
noncomputable def labelChar (T : MulChar K ℂ) : k[X] →* HallAlgebra k where
  toFun c :=
    open scoped Classical in
    if c = 0 then 0 else ((normalizedFactors c).map (greenTau T)).prod
  map_one' := by classical simp
  map_mul' c d := by
    classical
    by_cases hc : c = 0
    · simp [hc]
    by_cases hd : d = 0
    · simp [hd]
    simp [hc, hd, normalizedFactors_mul hc hd]

@[simp]
theorem labelChar_zero (T : MulChar K ℂ) : labelChar T (0 : k[X]) = 0 := by
  classical simp [labelChar]

/-- On any irreducible polynomial `P : k[X]`, `labelChar T P` equals `greenTau T P`. -/
@[simp]
theorem labelChar_eq_greenTau (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P) :
    labelChar T P = greenTau T P := by
  classical
  simp [labelChar, normalizedFactors_irreducible hP, hP.ne_zero]

end LabelChar

end TauCeti.HallAlgebra

end
