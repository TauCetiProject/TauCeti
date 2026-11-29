module

public import TauCeti.NumberTheory.MulChar.ThetaChar
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal


/-!
# Green's cuspidal functions `τ_P` and label characters `Ξ_c`

For a finite field `k`, a field extension `K / k`, a multiplicative character `T : MulChar K ℂ`,
and a polynomial `P : k[X]` of degree `d`, Green's cuspidal function `τ_P` is defined as
`(-1)^d` times the rank-`d` part of `greenCuspidal K θ_x`, where `x = chosenRoot K P` is a root
of `P` in `K` and `θ_x = T.thetaChar (|k|^d - 1) x`.

Taking the parabolic-induction product over the monic irreducible factors of a nonzero polynomial
`c : k[X]` yields the monoid homomorphism `labelChar T : k[X] →* HallAlgebra k`.

## Main definitions

* `TauCeti.HallAlgebra.chosenRoot`: a chosen root of `P : k[X]` in `K`.
* `TauCeti.HallAlgebra.greenTau`: Green's cuspidal class function `τ_P : HallAlgebra k`.
* `TauCeti.HallAlgebra.labelChar`: the multiplicative map `k[X] →* HallAlgebra k` sending `c ≠ 0`
  to the product of `greenTau T P` over the monic irreducible factors `P` of `c` (and `0 ↦ 0`).

## Main results

* `TauCeti.HallAlgebra.aeval_chosenRoot`: for `P` of nonzero degree over an algebraically closed
  field `K`, `chosenRoot K P` is a root of `P`.
* `TauCeti.HallAlgebra.chosenRoot_X_sub_C`: `chosenRoot K (X - C a) = algebraMap k K a`.
* `TauCeti.HallAlgebra.greenTau_apply`: pointwise formula for `greenTau T P c`.
* `TauCeti.HallAlgebra.greenTau_eq_zero_of_dim_ne`: `greenTau T P` is supported in rank
  `P.natDegree`.
* `TauCeti.HallAlgebra.isCuspidal_greenTau`: `greenTau T P` is cuspidal.
* `TauCeti.HallAlgebra.labelChar_zero` and `TauCeti.HallAlgebra.labelChar_eq_greenTau`:
  evaluation of `labelChar T` at `0` and at monic irreducible polynomials.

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

/-- Over an algebraically closed field `K`, `chosenRoot K P` is a root of any polynomial `P : k[X]`
of nonzero degree. -/
theorem aeval_chosenRoot [IsAlgClosed K] {P : k[X]} (hP : P.natDegree ≠ 0) :
    Polynomial.aeval (chosenRoot K P) P = 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hdeg : (P.map (algebraMap k K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap k K).injective,
      Polynomial.degree_eq_natDegree hP0]
    exact_mod_cast hP
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P.map (algebraMap k K)) hdeg
  exact Classical.epsilon_spec (p := fun y : K ↦ Polynomial.aeval y P = 0)
    ⟨x, by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]⟩

/-- The chosen root of `X - C a` in `K` is `algebraMap k K a`. -/
@[simp]
theorem chosenRoot_X_sub_C (a : k) : chosenRoot K (X - C a) = algebraMap k K a := by
  have h_root : Polynomial.aeval (chosenRoot K (X - C a)) (X - C a) = 0 :=
    Classical.epsilon_spec (p := fun y : K ↦ Polynomial.aeval y (X - C a) = 0)
      ⟨algebraMap k K a, by simp⟩
  simpa [sub_eq_zero] using h_root

end ChosenRoot

section GreenTau

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- Green's cuspidal function `τ_P`: `(-1)^d` times the rank-`d` part of `greenCuspidal K θ_x`,
where `d = P.natDegree`, `x = chosenRoot K P`, and `θ_x = T.thetaChar (Nat.card k ^ d - 1) x`. -/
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

/-- The multiplicative map `c ↦ Ξ_c : k[X] →* HallAlgebra k`, sending a nonzero polynomial `c` to
the product of `greenTau T P` over its monic irreducible factors `P` (with multiplicity), and
`0 ↦ 0`. -/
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

/-- On a monic irreducible polynomial `P : k[X]`, `labelChar T P` equals `greenTau T P`. -/
@[simp]
theorem labelChar_eq_greenTau (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    (hP_monic : P.Monic) : labelChar T P = greenTau T P := by
  classical
  simp [labelChar, normalizedFactors_irreducible hP, hP_monic.normalize_eq_self, hP.ne_zero]

end LabelChar

end TauCeti.HallAlgebra

end
