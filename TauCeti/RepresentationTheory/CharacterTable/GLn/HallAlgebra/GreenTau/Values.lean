/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Values
import TauCeti.RingTheory.Polynomial.Nilpotent

/-!
# Values of Green's cuspidal functions `τ_P` at primary classes

Let `k` be a finite field with `q` elements, `K ⊇ k` a field and `T : MulChar K ℂ`. Let `P ∈ k[X]`
be irreducible of degree `n` with a root `x ∈ K`, and `θ = T.thetaChar (q ^ n - 1) x`. Green's
cuspidal function `τ_P = TauCeti.HallAlgebra.greenTau T P` is `(-1) ^ n` times the part of degree
`n` of `C_θ = TauCeti.HallAlgebra.greenCuspidal K θ`, so Green's formula for `C_θ`
(`TauCeti.HallAlgebra.greenCuspidal_ofEnd_of_isNilpotent_aeval`) gives the values of `τ_P` on
`GL_n(k)`. Let `f` be irreducible of degree `d` and `g` an endomorphism of a space `V` of dimension
`n` with `f(g)` nilpotent, so that `g` is *primary*. Then

`τ_P(g) = (-1) ^ (n - 1) (∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α θ(α)`, with `ℓ = dim_k ker f(g) / d`,

the sum running over the roots `α` of `f` in `K`, with multiplicity. When `g = s u` is the Jordan
decomposition of an automorphism, with `f(s) = 0`, then `f(g)` is nilpotent
(`Commute.isNilpotent_aeval_mul`), the kernel of `f(g)` is the fixed space of the unipotent part
`u` (`Commute.ker_aeval_mul_eq_ker_sub_one`), and `ℓ` is the number of Jordan blocks
of `u` in the centraliser `GL_{n/d}(𝔽_{q ^ d})` of `s`.

At the other classes `τ_P` vanishes, being cuspidal
(`TauCeti.HallAlgebra.IsCuspidal.exists_charpoly_eq_pow`). The roots `α` of `f` in `K` are the
`z ^ (q ^ j)`, `j < d`, for any one root `z` (`TauCeti.FiniteField.aroots_eq_map_pow_card_pow`).

## Main results

* `TauCeti.HallAlgebra.greenTau_ofEnd_of_isNilpotent_aeval`: Green's formula for `τ_P(g)` when
  `f(g)` is nilpotent for an irreducible `f`.
* `TauCeti.HallAlgebra.greenTau_ofEnd_mul_of_isNilpotent_sub_one`: the value of `τ_P` at `s u`,
  for `s` invertible and annihilated by an irreducible polynomial and `u` unipotent commuting with
  `s`, through the fixed space of `u`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of
  Math. 103 (1976), 103–161, for these values as those of `(-1) ^ (n - 1) R_T^G(θ)` for the Coxeter
  torus `T`.
-/

public section

open Module Polynomial TauCeti.SimilarityClass

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k] {V : Type*} [AddCommGroup V] [Module k V]
  [Module.Finite k V] (K : Type*) [Field K] [Algebra k K]

/-- Green's formula for `τ_P`. Let `P` be irreducible with a root `x ∈ K`, of degree `n = dim_k V`,
let `f` be irreducible of degree `d`, and let `g` be an endomorphism of `V` with `f(g)` nilpotent.
Then `τ_P(g) = (-1) ^ (n - 1) (∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α θ(α)`, where
`θ = T.thetaChar (q ^ n - 1) x`, `ℓ = dim_k ker f(g) / d` and `α` runs over the roots of `f` in
`K`, with multiplicity. -/
theorem greenTau_ofEnd_of_isNilpotent_aeval (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) (hV : finrank k V = P.natDegree) {g : End k V} {f : k[X]}
    (hf : Irreducible f) (hg : IsNilpotent (aeval g f)) :
    greenTau T P (ofEnd g) = (-1) ^ (P.natDegree - 1) *
      (∏ i ∈ Finset.Ico 1 (finrank k (LinearMap.ker (aeval g f)) / f.natDegree),
          (1 - (Nat.card k : ℂ) ^ (f.natDegree * i))) *
        ((f.aroots K).map (T.thetaChar (Nat.card k ^ P.natDegree - 1) x)).sum := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (hV ▸ hP.natDegree_pos)
  have hdim : (ofEnd g).dim = P.natDegree := by rw [dim_ofEnd, hV]
  rw [greenTau_eq T hP hx, smul_apply, rankPart_apply, ite_eq_left_iff.2 fun h ↦ (h hdim).elim,
    greenCuspidal_ofEnd_of_isNilpotent_aeval K _ hf hg]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hP.natDegree_pos.ne'
  rw [hn, Nat.add_sub_cancel, pow_succ]
  ring

/-- **The values of Green's cuspidal function `τ_P`.** Let `P` be irreducible with a root `x ∈ K`,
of degree `n = dim_k V`, and `θ = T.thetaChar (q ^ n - 1) x`. Let `s` be an automorphism
annihilated by an irreducible `f` of degree `d`, and `u` a unipotent endomorphism commuting with
`s`. Then `τ_P(s u) = (-1) ^ (n - 1) (∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α θ(α)`, where
`ℓ = dim_k ker (u - 1) / d` is the number of Jordan blocks of `u` over `k[X]/(f)` and `α` runs
over the roots of `f` in `K`. -/
theorem greenTau_ofEnd_mul_of_isNilpotent_sub_one (T : MulChar K ℂ) {P : k[X]}
    (hP : Irreducible P) {x : K} (hx : aeval x P = 0) (hV : finrank k V = P.natDegree) {f : k[X]}
    (hf : Irreducible f) {s u : End k V} (hsu : Commute s u) (hs : IsUnit s)
    (hfs : aeval s f = 0) (hu : IsNilpotent (u - 1)) :
    greenTau T P (ofEnd (s * u)) = (-1) ^ (P.natDegree - 1) *
      (∏ i ∈ Finset.Ico 1 (finrank k (LinearMap.ker (u - 1)) / f.natDegree),
          (1 - (Nat.card k : ℂ) ^ (f.natDegree * i))) *
        ((f.aroots K).map (T.thetaChar (Nat.card k ^ P.natDegree - 1) x)).sum := by
  -- `f` is separable, so `f′(s)` is a unit.
  have hd : IsUnit (aeval s (derivative f)) :=
    isUnit_aeval_of_isCoprime hfs (PerfectField.separable_of_irreducible hf)
  rw [greenTau_ofEnd_of_isNilpotent_aeval K T hP hx hV hf (hsu.isNilpotent_aeval_mul hfs hu),
    hsu.ker_aeval_mul_eq_ker_sub_one hs hfs hd hu]

end TauCeti.HallAlgebra
