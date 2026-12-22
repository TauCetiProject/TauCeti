/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.DifferentialIdeal
public import TauCeti.RingTheory.MvPolynomial.Ideal.Wustholz
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Derivation.DualFamily

/-!
# Cosets of algebraic subgroups of the additive group times the torus

The multiplicity estimate in the rank argument of Waldschmidt's proof (W00 §9.2.3) takes place on
`G = 𝔾ₐᵐ × 𝔾ₘ`, written on the ambient polynomial ring `K[z₀, …, z_{m-1}, Y]` with torus
coordinate `Y` (the variable `none`), along the invariant derivation `D = ∂/∂z₀ + Y ∂/∂Y`
(`TauCeti.waldschmidtDerivation`) in the direction `(e₀, 1)`. Over an algebraically closed
field `K` of characteristic zero, its algebraic subgroups are the products `U × μ_N` of a
subspace `U ⊆ Kᵐ` and the group of `N`-th roots of unity, with the convention `μ₀ = 𝔾ₘ`
(W00, Proposition 5.6, for one torus factor; this classification is not proved here). This file
treats the ideals defining their cosets: for a commutative ring `R`, a submodule `U ⊆ Rᵐ`,
`u ∈ Rᵐ` and `a ∈ R`,

`J(u, a) = (L(z) - L(u) : L ∈ U^⊥) + (Y^N - a^N)`

(`Submodule.waldschmidtCosetIdeal`). Over a field `K`, its zero locus in `Kᵐ × K` is the set of
`(z, y)` with `z - u ∈ U` and `y^N = a^N` (`Submodule.waldschmidtCosetIdeal_le_ker_eval_iff`); for
`N = 0` this is `(u + U) × 𝔸¹`, the closure of `(u + U) × 𝔾ₘ`. When `K` is moreover
algebraically closed of characteristic zero and `a ≠ 0`, `J(u, a)` is the vanishing ideal of the
coset `(u, a) · (U × μ_N)` (not proved here), and intersections of these ideals are the ideals
`J = I(Σ + G*)` of the finite unions of translates of an algebraic subgroup `G*` to which
Wüstholz's lemma (W00, Theorem 8.18) is applied. Pullback by translation by a grid point
`(s · y, α^s)` (`TauCeti.waldschmidtTranslate`) maps `J(u, a)` onto `J(u - s · y, α^(-s) a)`.

The generators have constant derivatives along `D` modulo the ideal: `D (L - L(u)) = L(e₀)`, and
`D (Y^N - a^N) = N Y^N ≡ N a^N`. Hence, over a field of characteristic zero and when `a ≠ 0`,
there is `Q ∈ J` with `D Q ≡ 1 mod J` exactly when `(e₀, 1)` is not tangent to `U × μ_N`, that is
`e₀ ∉ U` or `N ≠ 0` (W00, Lemma 8.14 for the single direction `W = K (e₀, 1)`, so that `ℓ = 1` in
this case and `ℓ = 0` otherwise). Ideals of distinct cosets are comaximal, so the dual element
passes to the intersection of the ideals of finitely many cosets (W00, Lemma 8.15). Feeding it into
`TauCeti.MvPolynomial.choose_mul_multiWeightHilbertFunction_le` gives W00, inequality (8.20)
for these ideals: for weights `w` on the variables such that every variable has positive weight
for some index, if `(e₀, 1)` is not tangent to `G*` and the derivatives `D^k x`, `k ≤ S₀`, of
every element `x` of an ideal `A` lie in `J`, then `(S₀ + 1) H(J; T) ≤ H(A; T + S₀ C)` for every
multidegree `T`, with `C` independent of `T`. When `(e₀, 1)` is tangent to `G*`, so `ℓ = 0`,
the corresponding inequality `H(J; T) ≤ H(A; T)` for ideals `A ≤ J` is the antitonicity
`TauCeti.MvPolynomial.multiWeightHilbertFunction_le_of_le` of the Hilbert function, under the
same positivity hypothesis on the weights.

The computation of the Hilbert function of `J`, the stabilizer argument producing `G*`, and the
remaining steps of the zero estimate are not treated here.

## Main definitions

* `Module.Dual.waldschmidtLinearPolynomial`: the linear polynomial `L(z)` of a linear form `L`
  on `Rᵐ`.
* `Submodule.waldschmidtCosetIdeal`: the ideal of the coset `(u, a) · (U × μ_N)`.

## Main results

* `Submodule.mem_waldschmidtCosetIdeal_iff`: the members of the coset ideal.
* `Submodule.waldschmidtCosetIdeal_le_ker_eval_iff`: the zero locus of the coset ideal over a
  field.
* `Submodule.map_waldschmidtTranslate_waldschmidtCosetIdeal`: translation by a grid point
  `(s · y, α^s)` permutes the coset ideals.
* `Submodule.waldschmidtCosetIdeal_eq_iff`, `Submodule.isCoprime_waldschmidtCosetIdeal_iff`:
  over a field, ideals of cosets agree exactly when the cosets do, and are otherwise comaximal.
* `TauCeti.exists_waldschmidtDerivation_sub_one_mem_waldschmidtCosetIdeal_iff`: W00, Lemma 8.14
  for the direction `(e₀, 1)`.
* `TauCeti.exists_waldschmidtDerivation_sub_one_mem_iInf_waldschmidtCosetIdeal`: W00,
  Lemma 8.15 for finitely many cosets.
* `TauCeti.exists_add_one_mul_multiWeightHilbertFunction_iInf_waldschmidtCosetIdeal_le`: W00,
  inequality (8.20) in the proof of Theorem 8.18, for these ideals.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §5.1, Proposition 5.6, and §8.3.2–§8.3.3, Lemmas 8.13–8.15 and Theorem 8.18 (chapters by
  D. Roy), and §9.2.3, Proposition 9.16.
-/

public section

open MvPolynomial Module TauCeti

namespace Module.Dual

variable {n : ℕ}

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The linear polynomial `L(z) = ∑ᵢ L(eᵢ) zᵢ` of a linear form `L` on `Rᵐ`, in the ambient
polynomial ring of the additive group times the torus. -/
noncomputable def waldschmidtLinearPolynomial (L : Dual R (Fin (n + 1) → R)) :
    MvPolynomial (Option (Fin (n + 1))) R :=
  ∑ i, L (Pi.single i 1) • X (some i)

/-- The defining formula `L(z) = ∑ᵢ L(eᵢ) zᵢ` of the linear polynomial of `L`. -/
theorem waldschmidtLinearPolynomial_def (L : Dual R (Fin (n + 1) → R)) :
    L.waldschmidtLinearPolynomial = ∑ i, L (Pi.single i 1) • X (some i) :=
  (rfl)

/-- Evaluating the linear polynomial of `L` at a point gives the value of `L` at its additive
coordinates. -/
@[simp]
theorem eval_waldschmidtLinearPolynomial (L : Dual R (Fin (n + 1) → R))
    (x : Option (Fin (n + 1)) → R) :
    MvPolynomial.eval x L.waldschmidtLinearPolynomial = L fun i ↦ x (some i) := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' (fun i ↦ x (some i))]
  simp [waldschmidtLinearPolynomial_def, smul_eval, mul_comm]

/-- The invariant direction `(e₀, 1)` differentiates the linear polynomial of `L` to the constant
`L(e₀)`. -/
@[simp]
theorem waldschmidtDerivation_waldschmidtLinearPolynomial (L : Dual R (Fin (n + 1) → R)) :
    waldschmidtDerivation L.waldschmidtLinearPolynomial = C (L (Pi.single 0 1)) := by
  simp [waldschmidtLinearPolynomial_def, waldschmidtDerivation_X_some, smul_eq_C_mul]

end CommSemiring

/-- Pullback by translation by `(s · y, α^s)` adds the constant `L(s · y)` to the linear
polynomial of `L`. -/
@[simp]
theorem waldschmidtTranslate_waldschmidtLinearPolynomial {R : Type*} [CommRing R]
    (α : Fin (n + 1) → Rˣ) (b : Fin (n + 1) → R) (s : Fin (n + 1) → ℤ)
    (L : Dual R (Fin (n + 1) → R)) :
    waldschmidtTranslate α b s L.waldschmidtLinearPolynomial =
      L.waldschmidtLinearPolynomial + C (L (waldschmidtPoint b s)) := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' (waldschmidtPoint b s)]
  simp [waldschmidtLinearPolynomial_def, smul_eq_C_mul, mul_comm, add_mul,
    Finset.sum_add_distrib]

end Module.Dual

namespace Submodule

variable {n : ℕ}

section CommRing

variable {R : Type*} [CommRing R]

/-- The ideal defining the coset `(u, a) · (U × μ_N)` of the algebraic subgroup `U × μ_N` of
`𝔾ₐᵐ × 𝔾ₘ` (for `a` a unit), where `μ_N` is the group of `N`-th roots of unity and `μ₀ = 𝔾ₘ`:
it is generated by the polynomials `L(z) - L(u)` for the linear forms `L` vanishing on `U`, and
by `Y^N - a^N`. Over a field, its zero locus is the set of `(z, y)` with `z - u ∈ U` and
`y^N = a^N` (`Submodule.waldschmidtCosetIdeal_le_ker_eval_iff`). -/
noncomputable def waldschmidtCosetIdeal (U : Submodule R (Fin (n + 1) → R)) (N : ℕ)
    (u : Fin (n + 1) → R) (a : R) : Ideal (MvPolynomial (Option (Fin (n + 1))) R) :=
  Ideal.span (insert (X none ^ N - C (a ^ N))
    ((fun L : Dual R _ ↦ L.waldschmidtLinearPolynomial - C (L u)) '' U.dualAnnihilator))

variable {U : Submodule R (Fin (n + 1) → R)} {N : ℕ} {u : Fin (n + 1) → R} {a : R}

variable (U N u a) in
/-- The coset ideal is spanned by `Y^N - a^N` and the polynomials `L(z) - L(u)` for the linear
forms `L` vanishing on `U`. -/
theorem waldschmidtCosetIdeal_def :
    U.waldschmidtCosetIdeal N u a = Ideal.span (insert (X none ^ N - C (a ^ N))
      ((fun L : Dual R _ ↦ L.waldschmidtLinearPolynomial - C (L u)) '' U.dualAnnihilator)) :=
  (rfl)

/-- A polynomial lies in the coset ideal exactly when it is a multiple of `Y^N - a^N` plus a
combination of the polynomials `L(z) - L(u)` for the linear forms `L` vanishing on `U`. -/
theorem mem_waldschmidtCosetIdeal_iff {x : MvPolynomial (Option (Fin (n + 1))) R} :
    x ∈ U.waldschmidtCosetIdeal N u a ↔ ∃ f, ∃ g ∈ Ideal.span
      ((fun L : Dual R _ ↦ L.waldschmidtLinearPolynomial - C (L u)) '' U.dualAnnihilator),
        x = f * (X none ^ N - C (a ^ N)) + g := by
  rw [waldschmidtCosetIdeal_def, Ideal.mem_span_insert]

/-- The coset ideal contains `L(z) - L(u)` for every linear form `L` vanishing on `U`. -/
theorem waldschmidtLinearPolynomial_sub_C_mem_waldschmidtCosetIdeal
    {L : Dual R (Fin (n + 1) → R)} (hL : L ∈ U.dualAnnihilator) :
    L.waldschmidtLinearPolynomial - C (L u) ∈ U.waldschmidtCosetIdeal N u a :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨L, hL, rfl⟩)

/-- The coset ideal contains `Y^N - a^N`. -/
theorem X_none_pow_sub_C_mem_waldschmidtCosetIdeal :
    X none ^ N - C (a ^ N) ∈ U.waldschmidtCosetIdeal N u a :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- An ideal contains the coset ideal exactly when it contains its generators. -/
theorem waldschmidtCosetIdeal_le_iff {I : Ideal (MvPolynomial (Option (Fin (n + 1))) R)} :
    U.waldschmidtCosetIdeal N u a ≤ I ↔
      (∀ L ∈ U.dualAnnihilator, L.waldschmidtLinearPolynomial - C (L u) ∈ I) ∧
        X none ^ N - C (a ^ N) ∈ I := by
  rw [waldschmidtCosetIdeal_def, Ideal.span_le, Set.insert_subset_iff, Set.image_subset_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun L hL ↦ h₂ hL, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, fun L hL ↦ h₁ L hL⟩⟩

/-- The ideal of a coset is proper: it vanishes at `(u, a)`. -/
theorem waldschmidtCosetIdeal_ne_top [Nontrivial R] : U.waldschmidtCosetIdeal N u a ≠ ⊤ :=
  ne_top_of_le_ne_top (RingHom.ker_ne_top (eval fun i ↦ i.elim a u))
    (waldschmidtCosetIdeal_le_iff.mpr ⟨fun L _ ↦ by simp, by simp⟩)

/-- The ideals of two cosets agree when the cosets do. -/
theorem waldschmidtCosetIdeal_eq_of_sub_mem {u' : Fin (n + 1) → R} {a' : R} (hu : u - u' ∈ U)
    (ha : a ^ N = a' ^ N) : U.waldschmidtCosetIdeal N u a = U.waldschmidtCosetIdeal N u' a' := by
  have h (L) (hL : L ∈ U.dualAnnihilator) : L u = L u' := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.mem_dualAnnihilator L).mp hL _ hu
  rw [waldschmidtCosetIdeal_def, waldschmidtCosetIdeal_def, ha,
    Set.image_congr fun L hL ↦ by rw [h L hL]]

/-- Pullback by translation by `γ(s) = (s · y, α^s)` maps the ideal of the coset
`(u, a) · (U × μ_N)` onto the ideal of its translate `(u - s · y, α^(-s) a) · (U × μ_N)` by `-γ(s)`.
-/
theorem map_waldschmidtTranslate_waldschmidtCosetIdeal (α : Fin (n + 1) → Rˣ)
    (b : Fin (n + 1) → R) (s : Fin (n + 1) → ℤ) :
    (U.waldschmidtCosetIdeal N u a).map (waldschmidtTranslate α b s) =
      U.waldschmidtCosetIdeal N (u - waldschmidtPoint b s) (↑(∏ j, α j ^ s j)⁻¹ * a) := by
  have hc := (∏ j, α j ^ s j).isUnit
  -- the image of `Y^N - a^N` is `α^(sN) (Y^N - (α^(-s) a)^N)`
  have hY : waldschmidtTranslate α b s (X none ^ N - C (a ^ N)) =
      C ((↑(∏ j, α j ^ s j) : R) ^ N) * (X none ^ N - C ((↑(∏ j, α j ^ s j)⁻¹ * a) ^ N)) := by
    have key := congrArg (C (σ := Option (Fin (n + 1))))
      (show (↑(∏ j, α j ^ s j) : R) ^ N * (↑(∏ j, α j ^ s j)⁻¹ * a) ^ N = a ^ N by
        rw [← mul_pow, ← mul_assoc, Units.mul_inv, one_mul])
    simp only [map_sub, map_pow, map_mul, waldschmidtTranslate_X_none, algHom_C,
      algebraMap_eq] at key ⊢
    linear_combination key
  rw [waldschmidtCosetIdeal_def, waldschmidtCosetIdeal_def, Ideal.map_span, Set.image_insert_eq,
    Set.image_image, Ideal.span_insert, Ideal.span_insert]
  simp only [RingHom.coe_coe]
  rw [hY, Ideal.span_singleton_mul_left_unit ((hc.pow N).map C)]
  congr 3
  funext L
  rw [map_sub, Dual.waldschmidtTranslate_waldschmidtLinearPolynomial, algHom_C, algebraMap_eq,
    map_sub, C_sub]
  ring

/-- If `(e₀, 1)` is tangent to `U × 𝔾ₘ`, that is `e₀ ∈ U`, the invariant direction maps the
ideal of every coset of `U × 𝔾ₘ` into itself. -/
theorem waldschmidtDerivation_mem_waldschmidtCosetIdeal (he : Pi.single 0 1 ∈ U)
    {x : MvPolynomial (Option (Fin (n + 1))) R} (hx : x ∈ U.waldschmidtCosetIdeal 0 u a) :
    waldschmidtDerivation x ∈ U.waldschmidtCosetIdeal 0 u a := by
  rw [waldschmidtCosetIdeal_def] at hx ⊢
  refine waldschmidtDerivation.apply_mem_of_mem_span le_rfl ?_ hx
  rintro y (rfl | ⟨L, hL, rfl⟩)
  · simp
  · simp [(Submodule.mem_dualAnnihilator L).mp hL _ he]

end CommRing

section Field

variable {K : Type*} [Field K] {U : Submodule K (Fin (n + 1) → K)} {N : ℕ}
  {u : Fin (n + 1) → K} {a : K}

/-- The zero locus of the ideal of `(u, a) · (U × μ_N)`: a point `(z, y)` is a zero exactly when
`z - u ∈ U` and `y^N = a^N`. -/
theorem waldschmidtCosetIdeal_le_ker_eval_iff (x : Option (Fin (n + 1)) → K) :
    U.waldschmidtCosetIdeal N u a ≤ RingHom.ker (eval x) ↔
      (fun i ↦ x (some i)) - u ∈ U ∧ x none ^ N = a ^ N := by
  simp only [waldschmidtCosetIdeal_le_iff, RingHom.mem_ker, map_sub,
    Dual.eval_waldschmidtLinearPolynomial, eval_C, map_pow, eval_X, sub_eq_zero]
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  simp [sub_eq_zero]

/-- The ideals of two distinct cosets are comaximal. -/
theorem isCoprime_waldschmidtCosetIdeal {u' : Fin (n + 1) → K} {a' : K}
    (h : u - u' ∉ U ∨ a ^ N ≠ a' ^ N) :
    IsCoprime (U.waldschmidtCosetIdeal N u a) (U.waldschmidtCosetIdeal N u' a') := by
  rw [Ideal.isCoprime_iff_sup_eq]
  -- a nonzero constant lies in the sum of the two ideals
  suffices ∃ c : K, c ≠ 0 ∧
      C c ∈ U.waldschmidtCosetIdeal N u a ⊔ U.waldschmidtCosetIdeal N u' a' by
    obtain ⟨c, hc, hmem⟩ := this
    exact Ideal.eq_top_of_isUnit_mem _ hmem (hc.isUnit.map C)
  rcases h with hu | ha
  · rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hu
    push Not at hu
    obtain ⟨L, hL, hLu⟩ := hu
    refine ⟨L u' - L u, by rwa [ne_eq, sub_eq_zero, eq_comm, ← sub_eq_zero, ← map_sub], ?_⟩
    have := Ideal.sub_mem _
      (Ideal.mem_sup_left (waldschmidtLinearPolynomial_sub_C_mem_waldschmidtCosetIdeal
        (N := N) (a := a) hL))
      (Ideal.mem_sup_right (S := U.waldschmidtCosetIdeal N u a)
        (waldschmidtLinearPolynomial_sub_C_mem_waldschmidtCosetIdeal (N := N) (u := u') (a := a')
          hL))
    simpa [C_sub] using this
  · refine ⟨a' ^ N - a ^ N, sub_ne_zero.mpr (Ne.symm ha), ?_⟩
    have := Ideal.sub_mem _
      (Ideal.mem_sup_left (X_none_pow_sub_C_mem_waldschmidtCosetIdeal (U := U) (u := u) (a := a)))
      (Ideal.mem_sup_right (S := U.waldschmidtCosetIdeal N u a)
        (X_none_pow_sub_C_mem_waldschmidtCosetIdeal (U := U) (N := N) (u := u') (a := a')))
    simpa [C_sub] using this

/-- The ideals of two cosets agree exactly when the cosets do. -/
theorem waldschmidtCosetIdeal_eq_iff {u' : Fin (n + 1) → K} {a' : K} :
    U.waldschmidtCosetIdeal N u a = U.waldschmidtCosetIdeal N u' a' ↔
      u - u' ∈ U ∧ a ^ N = a' ^ N := by
  refine ⟨fun h ↦ ?_, fun h ↦ waldschmidtCosetIdeal_eq_of_sub_mem h.1 h.2⟩
  by_contra hne
  have := isCoprime_waldschmidtCosetIdeal (U := U) (N := N) (u := u) (a := a) (u' := u')
    (a' := a') (not_and_or.mp hne)
  rw [Ideal.isCoprime_iff_sup_eq, h, sup_idem] at this
  exact waldschmidtCosetIdeal_ne_top this

/-- The ideals of two cosets are comaximal exactly when they are distinct. -/
theorem isCoprime_waldschmidtCosetIdeal_iff {u' : Fin (n + 1) → K} {a' : K} :
    IsCoprime (U.waldschmidtCosetIdeal N u a) (U.waldschmidtCosetIdeal N u' a') ↔
      U.waldschmidtCosetIdeal N u a ≠ U.waldschmidtCosetIdeal N u' a' := by
  refine ⟨fun h heq ↦ ?_, fun h ↦ isCoprime_waldschmidtCosetIdeal ?_⟩
  · rw [Ideal.isCoprime_iff_sup_eq, heq, sup_idem] at h
    exact waldschmidtCosetIdeal_ne_top h
  · rw [ne_eq, waldschmidtCosetIdeal_eq_iff] at h
    exact not_and_or.mp h

end Field

end Submodule

namespace TauCeti

variable {n : ℕ} {K : Type*} [Field K] {U : Submodule K (Fin (n + 1) → K)} {N : ℕ}
  {u : Fin (n + 1) → K} {a : K}

/-- **The dual element of a coset ideal** (W00, Lemma 8.14 for the direction `W = K (e₀, 1)`).
In characteristic zero, for `a ≠ 0`, the ideal `J` of the coset `(u, a) · (U × μ_N)` contains
`Q` with `D Q ≡ 1 mod J` exactly when `(e₀, 1)` is not tangent to `U × μ_N`, that is when
`e₀ ∉ U` or `N ≠ 0`. -/
theorem exists_waldschmidtDerivation_sub_one_mem_waldschmidtCosetIdeal_iff [CharZero K]
    (ha : a ≠ 0) :
    (∃ Q ∈ U.waldschmidtCosetIdeal N u a,
        waldschmidtDerivation Q - 1 ∈ U.waldschmidtCosetIdeal N u a) ↔
      Pi.single 0 1 ∉ U ∨ N ≠ 0 := by
  constructor
  · rintro ⟨Q, hQ, hDQ⟩
    by_contra! h
    obtain ⟨he, rfl⟩ := h
    have h1 := Ideal.sub_mem _ (Submodule.waldschmidtDerivation_mem_waldschmidtCosetIdeal he hQ) hDQ
    rw [sub_sub_cancel] at h1
    exact Submodule.waldschmidtCosetIdeal_ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · rintro (he | hN)
    · -- a linear form vanishing on `U` with value `1` at `e₀`
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at he
      push Not at he
      obtain ⟨L, hL, hLe⟩ := he
      refine ⟨((L (Pi.single 0 1))⁻¹ • L).waldschmidtLinearPolynomial -
          C (((L (Pi.single 0 1))⁻¹ • L) u),
        Submodule.waldschmidtLinearPolynomial_sub_C_mem_waldschmidtCosetIdeal
          (Submodule.smul_mem _ _ hL), ?_⟩
      simp [hLe]
    · -- a multiple of `Y^N - a^N`
      have hb : a ^ N ≠ 0 := pow_ne_zero _ ha
      refine ⟨C ((N : K) * a ^ N)⁻¹ * (X none ^ N - C (a ^ N)),
        Ideal.mul_mem_left _ _ Submodule.X_none_pow_sub_C_mem_waldschmidtCosetIdeal, ?_⟩
      -- `D Q - 1 = a^{-N} (Y^N - a^N)`
      have hD : waldschmidtDerivation (n := n)
            (C ((N : K) * a ^ N)⁻¹ * (X none ^ N - C (a ^ N))) - 1 =
          C (a ^ N)⁻¹ * (X none ^ N - C (a ^ N)) := by
        have hc : ((N : K) * a ^ N)⁻¹ * N = (a ^ N)⁻¹ := by
          rw [mul_inv_rev, inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr hN)]
        rw [Derivation.leibniz, map_sub, waldschmidtDerivation_X_none_pow, derivation_C,
          derivation_C]
        simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
        rw [← mul_assoc, ← C_mul, hc, mul_sub, ← C_mul, inv_mul_cancel₀ hb, C_1]
      rw [hD]
      exact Ideal.mul_mem_left _ _ Submodule.X_none_pow_sub_C_mem_waldschmidtCosetIdeal

/-- **The dual element for finitely many cosets** (W00, Lemma 8.15 for the direction
`W = K (e₀, 1)`). In characteristic zero, if `(e₀, 1)` is not tangent to `U × μ_N`, then the
intersection `J` of the ideals of finitely many cosets `(u_k, a_k) · (U × μ_N)` with `a_k ≠ 0`
contains `Q` with `D Q ≡ 1 mod J`. -/
theorem exists_waldschmidtDerivation_sub_one_mem_iInf_waldschmidtCosetIdeal [CharZero K]
    {ι : Type*} [Finite ι] {u : ι → Fin (n + 1) → K} {a : ι → K} (ha : ∀ k, a k ≠ 0)
    (hUN : Pi.single 0 1 ∉ U ∨ N ≠ 0) :
    ∃ Q ∈ ⨅ k, U.waldschmidtCosetIdeal N (u k) (a k),
      waldschmidtDerivation Q - 1 ∈ ⨅ k, U.waldschmidtCosetIdeal N (u k) (a k) := by
  set J := fun k ↦ U.waldschmidtCosetIdeal N (u k) (a k)
  choose P hP hDP using fun k ↦
    (exists_waldschmidtDerivation_sub_one_mem_waldschmidtCosetIdeal_iff (U := U) (N := N)
      (u := u k) (ha k)).mpr hUN
  -- the distinct ideals among the `J k` are pairwise comaximal, with the same intersection
  have hJ : Pairwise (Function.onFun IsCoprime fun I : Set.range J ↦ I.val) := by
    rintro ⟨_, k, rfl⟩ ⟨_, l, rfl⟩ hkl
    exact Submodule.isCoprime_waldschmidtCosetIdeal_iff.mpr fun h ↦ hkl (Subtype.ext h)
  have hP' (I : Set.range J) : P (Set.rangeSplitting J I) ∈ (I : Ideal _) :=
    Set.apply_rangeSplitting J I ▸ hP _
  have hDP' (I : Set.range J) :
      waldschmidtDerivation (P (Set.rangeSplitting J I)) - 1 ∈ (I : Ideal _) :=
    Set.apply_rangeSplitting J I ▸ hDP _
  obtain ⟨Q, hQ, hDQ⟩ := Derivation.exists_dual_family_iInf (ι := Unit)
    (fun _ ↦ waldschmidtDerivation) hJ (P := fun I _ ↦ P (Set.rangeSplitting J I))
    (fun I _ ↦ hP' I) (fun I _ _ ↦ by simpa using hDP' I)
  have hinf : ⨅ I : Set.range J, (I : Ideal _) = ⨅ k, J k := iInf_range' id J
  rw [hinf] at hQ hDQ
  exact ⟨Q (), hQ (), by simpa using hDQ () ()⟩

/-- **Wüstholz's dimension count for cosets** (W00, inequality (8.20) in the proof of
Theorem 8.18, for the direction `W = K (e₀, 1)` on `𝔾ₐᵐ × 𝔾ₘ`). Let `w` be weights on the
variables, each variable having a positive weight for some `k`, and let `J` be the intersection
of the ideals of finitely many cosets `(u_k, a_k) · (U × μ_N)` with `a_k ≠ 0`, where
`(e₀, 1)` is not tangent to `U × μ_N` (`e₀ ∉ U` or `N ≠ 0`). If the derivatives `D^k x`,
`k ≤ S₀`, of every element `x` of an ideal `A` lie in `J`, there is a multidegree `C` with
`(S₀ + 1) · H(J; T) ≤ H(A; T + S₀ C)` for every multidegree `T`. -/
theorem exists_add_one_mul_multiWeightHilbertFunction_iInf_waldschmidtCosetIdeal_le [CharZero K]
    {κ : Type*} {w : κ → Option (Fin (n + 1)) → ℕ} (hw : ∀ i, ∃ k, w k i ≠ 0)
    {ι : Type*} [Finite ι] {u : ι → Fin (n + 1) → K} {a : ι → K} (ha : ∀ k, a k ≠ 0)
    (hUN : Pi.single 0 1 ∉ U ∨ N ≠ 0) {A : Ideal (MvPolynomial (Option (Fin (n + 1))) K)}
    {S₀ : ℕ} (hA : ∀ x ∈ A, ∀ k ≤ S₀,
      waldschmidtDerivation^[k] x ∈ ⨅ k, U.waldschmidtCosetIdeal N (u k) (a k)) :
    ∃ C : κ → ℕ, ∀ T : κ → ℕ,
      (S₀ + 1) * MvPolynomial.multiWeightHilbertFunction w
          (⨅ k, U.waldschmidtCosetIdeal N (u k) (a k)) T ≤
        MvPolynomial.multiWeightHilbertFunction w A (T + S₀ • C) := by
  obtain ⟨Q, hQ, hDQ⟩ :=
    exists_waldschmidtDerivation_sub_one_mem_iInf_waldschmidtCosetIdeal ha hUN
  obtain ⟨C, hC⟩ := MvPolynomial.exists_mem_multiWeightFiltration (R := K) w Q
  refine ⟨C, fun T ↦ ?_⟩
  have := MvPolynomial.choose_mul_multiWeightHilbertFunction_le hw
    (fun _ : Unit ↦ waldschmidtDerivation) (Q := fun _ ↦ Q) (fun _ ↦ hQ)
    (fun _ _ ↦ by simpa using hDQ) (fun _ ↦ hC) (I := A) (S₀ := S₀) (fun l hl x hx ↦ ?_) T
  · simpa using this
  · rw [List.map_const', List.prod_replicate, pow_apply_eq_iterate]
    simpa using hA x hx l.length hl

end TauCeti
