/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Subalgebra
public import TauCeti.Algebra.Vertex.Borcherds.Field
public import TauCeti.Algebra.Vertex.Smear
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Vector fields acting on a vertex algebra

Let `A` be a formal vertex algebra on `V` and let `D p`, for `p : ℕ`, be endomorphisms of `V`. Think
of `D p` as the action of the vector field `tᵖ d/dt` of the formal disc, regular at the origin.
A state `a` is **covariant** for `D` if, for every `p`,

`[D p, Y(a, z)] = ∑_{i + j = p} (p choose i) zʲ Y(D i a, z)`,

that is `[D p, a₍ₖ₎] = ∑_{i + j = p} (p choose i) (D i a)₍ₖ₊ⱼ₎` for all `k`. In terms of the
operators `Lₙ = -D (n + 1)` of the vector fields `-tⁿ⁺¹ d/dt`, `n ≥ -1`, this is the formula

`[Lₙ, Y(a, z)] = ∑_{m ≥ -1} (n + 1 choose m + 1) z^{n - m} Y(Lₘ a, z)`

by which the Lie algebra of vector fields on the formal disc acts on a quasi-conformal vertex
algebra. For `p = 0` it says that `D 0` is a derivation of all modes, `[D 0, a₍ₖ₎] = (D 0 a)₍ₖ₎`,
which for `D 0 = -T` is translation covariance.

The main result is that when every `D p` kills the vacuum, the covariant states form a vertex
subalgebra (`TauCeti.FormalVertexAxioms.vectorFieldCovariantSubalgebra`). For the product
`a₍ₙ₎ b` of covariant states, `[D p, Y(a₍ₙ₎ b, z)]` is computed from `[D p, Y(a, z)]` and
`[D p, Y(b, z)]`, since `D p` is a derivation of `n`-th products of fields
(`VertexOperator.lie_ncoeff_nthProduct_eq_add`). The power `zʲ` multiplying the left factor is
expanded by `(zʲ A)₍ₙ₎ B = ∑_{i + l = j} (j choose i) zˡ (A₍ₙ₊ᵢ₎ B)`
(`VertexOperator.nthProduct_single_smul_left`), and the two resulting sums over the triples
`α + β + γ = p` agree because both coefficients are the multinomial coefficient `p! / (α! β! γ!)`.
No other property of the operators `D p` is used: they need not satisfy the commutation relations
of vector fields.

Consequently covariance need only be checked on a generating set
(`TauCeti.FormalVertexAxioms.lie_ncoeff_field_of_adjoin_eq_top`). A state whose field transforms as
a one-form, `[D p, a₍ₖ₎] = k a₍ₖ₊ₚ₋₁₎`, as the currents of an affine vertex algebra do, is covariant
(`TauCeti.FormalVertexAxioms.mem_vectorFieldCovariantSubalgebra_of_lie_ncoeff`).

## Main definitions

* `TauCeti.FormalVertexAxioms.vectorFieldCovariantSubalgebra`: the vertex subalgebra of covariant
  states.

## Main results

* `TauCeti.FormalVertexAxioms.mem_vectorFieldCovariantSubalgebra_iff`: its membership condition.
* `TauCeti.FormalVertexAxioms.mem_vectorFieldCovariantSubalgebra_of_lie_ncoeff`: fields
  transforming as one-forms are covariant.
* `TauCeti.FormalVertexAxioms.lie_ncoeff_field_of_adjoin_eq_top`: covariance of a generating set
  implies covariance of every state.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §6.3, for the action of
  vector fields on quasi-conformal vertex algebras and the formula above.
* V. Kac, *Vertex Algebras for Beginners*, 2nd ed., §4.8, for the residue calculus of the products
  of fields.
-/

public section

noncomputable section

open scoped LaurentSeries VertexOperator
open Finset VertexOperator

namespace TauCeti

namespace FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Reindexing a sum over the triples `α + β + γ = p` weighted by the multinomial coefficient
`p! / (α! β! γ!)`, written once as `(p choose α + β) (α + β choose α)` and once as
`(p choose α) (β + γ choose β)`. -/
private theorem sum_antidiagonal_sum_antidiagonal_choose {M : Type*} [AddCommMonoid M] (p : ℕ)
    (T : ℕ → ℕ → ℕ → M) :
    ∑ P ∈ antidiagonal p, ∑ Q ∈ antidiagonal P.1, (p.choose P.1 * P.1.choose Q.1) • T Q.1 Q.2 P.2 =
      ∑ P ∈ antidiagonal p, ∑ Q ∈ antidiagonal P.2,
        (p.choose P.1 * P.2.choose Q.1) • T P.1 Q.1 Q.2 := by
  have h := Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst p
    fun α β γ ↦ (p.choose (α + β) * (α + β).choose α) • T α β γ
  refine (sum_congr rfl fun P _ ↦ sum_congr rfl fun Q hQ ↦ ?_).trans
    (h.trans (sum_congr rfl fun P hP ↦ sum_congr rfl fun Q hQ ↦ ?_))
  · rw [← mem_antidiagonal.1 hQ]
  · have hP := mem_antidiagonal.1 hP
    have hQ := mem_antidiagonal.1 hQ
    rw [Nat.choose_mul (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      show p - P.1 = P.2 by omega]

variable (A : FormalVertexAxioms R V) (D : ℕ → Module.End R V)

/-- The field `∑_{i + j = p} (p choose i) zʲ Y(D i a, z)`, which is `[D p, Y(a, z)]` when `a` is
covariant. -/
private def covariantField (p : ℕ) (a : V) : VertexOperator R V :=
  ∑ ij ∈ antidiagonal p,
    p.choose ij.1 • (HahnSeries.single (ij.2 : ℤ) 1 : R⸨X⸩) • A.field (D ij.1 a)

private theorem ncoeff_covariantField (p : ℕ) (a : V) (k : ℤ) :
    (covariantField A D p a)[[k]] =
      ∑ ij ∈ antidiagonal p, p.choose ij.1 • (A.field (D ij.1 a))[[k + ij.2]] := by
  simp only [covariantField, map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply,
    ncoeff_single_smul, one_smul]

variable [HasUniqueDiv V]

/-- `D i (a₍ₙ₎ b)` for a covariant state `a`, in terms of fields. -/
private theorem field_apply_ncoeff_field_apply {a : V}
    (ha : ∀ (p : ℕ) (k : ℤ), ⁅D p, (A.field a)[[k]]⁆ =
      ∑ ij ∈ antidiagonal p, p.choose ij.1 • (A.field (D ij.1 a))[[k + ij.2]])
    (b : V) (n : ℤ) (i : ℕ) :
    A.field (D i (((A.field a)[[n]]) b)) =
      ∑ q ∈ antidiagonal i,
          i.choose q.1 • nthProduct (n + q.2) (A.field (D q.1 a)) (A.field b) +
        nthProduct n (A.field a) (A.field (D i b)) := by
  have h := LinearMap.congr_fun (ha i n) b
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    sub_eq_iff_eq_add] at h
  rw [h, map_add, A.field_ncoeff_apply, LinearMap.sum_apply, map_sum]
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  rw [LinearMap.smul_apply, map_nsmul, A.field_ncoeff_apply]

/-- The products of covariant states are covariant: the field identity behind
`TauCeti.FormalVertexAxioms.vectorFieldCovariantSubalgebra`. -/
private theorem nthProduct_covariantField_add {a b : V}
    (ha : ∀ (p : ℕ) (k : ℤ), ⁅D p, (A.field a)[[k]]⁆ =
      ∑ ij ∈ antidiagonal p, p.choose ij.1 • (A.field (D ij.1 a))[[k + ij.2]])
    (n : ℤ) (p : ℕ) :
    nthProduct n (covariantField A D p a) (A.field b) +
        nthProduct n (A.field a) (covariantField A D p b) =
      covariantField A D p (((A.field a)[[n]]) b) := by
  -- Expand both sides into a sum over the triples `α + β + γ = p` and a sum over `i + j = p`.
  have hL : nthProduct n (covariantField A D p a) (A.field b) =
      ∑ P ∈ antidiagonal p, ∑ Q ∈ antidiagonal P.2, (p.choose P.1 * P.2.choose Q.1) •
        (HahnSeries.single (Q.2 : ℤ) 1 : R⸨X⸩) •
          nthProduct (n + Q.1) (A.field (D P.1 a)) (A.field b) := by
    simp only [covariantField, map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply,
      nthProduct_single_smul_left, smul_sum, mul_smul]
  have hR : covariantField A D p (((A.field a)[[n]]) b) =
      (∑ P ∈ antidiagonal p, ∑ Q ∈ antidiagonal P.1, (p.choose P.1 * P.1.choose Q.1) •
        (HahnSeries.single (P.2 : ℤ) 1 : R⸨X⸩) •
          nthProduct (n + Q.2) (A.field (D Q.1 a)) (A.field b)) +
        ∑ P ∈ antidiagonal p, p.choose P.1 • (HahnSeries.single (P.2 : ℤ) 1 : R⸨X⸩) •
          nthProduct n (A.field a) (A.field (D P.1 b)) := by
    simp only [covariantField, field_apply_ncoeff_field_apply A D ha, smul_add, smul_sum,
      sum_add_distrib, mul_smul, smul_comm (HahnSeries.single _ _ : R⸨X⸩) (Nat.choose _ _)]
  have hM : nthProduct n (A.field a) (covariantField A D p b) =
      ∑ P ∈ antidiagonal p, p.choose P.1 • (HahnSeries.single (P.2 : ℤ) 1 : R⸨X⸩) •
        nthProduct n (A.field a) (A.field (D P.1 b)) := by
    simp only [covariantField, map_sum, map_nsmul, nthProduct_smul_right]
  rw [hL, hM, hR, sum_antidiagonal_sum_antidiagonal_choose p
    fun α β γ ↦ (HahnSeries.single (γ : ℤ) 1 : R⸨X⸩) •
      nthProduct (n + β) (A.field (D α a)) (A.field b)]

/-- The **vector field covariant states** for operators `D p` of `V`, to be thought of as the
action of the vector fields `tᵖ d/dt`: the states `a` with

`[D p, Y(a, z)] = ∑_{i + j = p} (p choose i) zʲ Y(D i a, z)`

for every `p`, in modes `[D p, a₍ₖ₎] = ∑_{i + j = p} (p choose i) (D i a)₍ₖ₊ⱼ₎`. When every `D p`
kills the vacuum they form a vertex subalgebra. -/
def vectorFieldCovariantSubalgebra (hD : ∀ p, D p A.vacuum = 0) : A.VertexSubalgebra where
  carrier := {a | ∀ (p : ℕ) (k : ℤ), ⁅D p, (A.field a)[[k]]⁆ =
    ∑ ij ∈ antidiagonal p, p.choose ij.1 • (A.field (D ij.1 a))[[k + ij.2]]}
  add_mem' {a b} ha hb p k := by
    have e (X Y : Module.End R V) : ⁅D p, X + Y⁆ = ⁅D p, X⁆ + ⁅D p, Y⁆ := by
      simp only [Ring.lie_def, mul_add, add_mul]
      abel
    rw [map_add, map_add, Pi.add_apply, e, ha p k, hb p k, ← sum_add_distrib]
    simp only [map_add, Pi.add_apply, nsmul_add]
  zero_mem' p k := by simp [Ring.lie_def]
  smul_mem' r a ha p k := by
    have e (X : Module.End R V) : ⁅D p, r • X⁆ = r • ⁅D p, X⁆ := by
      simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [map_smul, map_smul, Pi.smul_apply, e, ha p k, smul_sum]
    simp only [map_smul, Pi.smul_apply, smul_comm r]
  vacuum_mem' p k := by
    simp only [field_vacuum, hD, map_zero, Pi.zero_apply, nsmul_zero, sum_const_zero]
    by_cases hk : k = -1 <;> simp [hk, Ring.lie_def]
  ncoeff_field_apply_mem' {a b} n ha hb p k := by
    have hcov {c : V} (hc : ∀ (p : ℕ) (k : ℤ), ⁅D p, (A.field c)[[k]]⁆ =
        ∑ ij ∈ antidiagonal p, p.choose ij.1 • (A.field (D ij.1 c))[[k + ij.2]]) (k : ℤ) :
        ⁅D p, (A.field c)[[k]]⁆ = (covariantField A D p c)[[k]] := by
      rw [ncoeff_covariantField, hc]
    rw [← ncoeff_covariantField, A.field_ncoeff_apply,
      lie_ncoeff_nthProduct_eq_add (hcov ha) (hcov hb), ← Pi.add_apply (ncoeff _), ← map_add,
      nthProduct_covariantField_add A D ha]

variable {A D}

/-- The membership condition of the covariant states:
`[D p, a₍ₖ₎] = ∑_{i + j = p} (p choose i) (D i a)₍ₖ₊ⱼ₎` for all `p` and `k`. -/
@[simp]
theorem mem_vectorFieldCovariantSubalgebra_iff {hD : ∀ p, D p A.vacuum = 0} {a : V} :
    a ∈ vectorFieldCovariantSubalgebra A D hD ↔ ∀ (p : ℕ) (k : ℤ), ⁅D p, (A.field a)[[k]]⁆ =
      ∑ ij ∈ antidiagonal p, p.choose ij.1 • (A.field (D ij.1 a))[[k + ij.2]] :=
  Iff.rfl

/-- **Fields transforming as one-forms are covariant.** If `[D p, a₍ₖ₎] = k a₍ₖ₊ₚ₋₁₎` for all `p`
and `k`, as for the field `a(z) dz` of a one-form under the vector field `tᵖ d/dt`, then `a` is
covariant; here `D 0 a = -T a`, `D 1 a = -a` and `D i a = 0` for `i ≥ 2`. -/
theorem mem_vectorFieldCovariantSubalgebra_of_lie_ncoeff (hD : ∀ p, D p A.vacuum = 0) {a : V}
    (ha : ∀ (p : ℕ) (k : ℤ), ⁅D p, (A.field a)[[k]]⁆ = k • (A.field a)[[k + p - 1]]) :
    a ∈ vectorFieldCovariantSubalgebra A D hD := by
  -- `D i a = D i (a₍₋₁₎|0⟩) = [D i, a₍₋₁₎] |0⟩ = -a₍ᵢ₋₂₎|0⟩`.
  have hDa (i : ℕ) : D i a = -((A.field a)[[(i : ℤ) - 2]]) A.vacuum := by
    have h := LinearMap.congr_fun (ha i (-1)) A.vacuum
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hD,
      map_zero, sub_zero, A.ncoeff_neg_one_field_apply_vacuum, LinearMap.smul_apply] at h
    rw [h, show (-1 : ℤ) + i - 1 = i - 2 by ring, neg_smul, one_smul]
  have h₀ (k : ℤ) : (A.field (D 0 a))[[k]] = k • (A.field a)[[k - 1]] := by
    rw [hDa, Nat.cast_zero, zero_sub, ← A.translation_apply, map_neg, map_neg, Pi.neg_apply,
      A.ncoeff_field_translation, neg_smul, neg_neg]
  have h₁ (k : ℤ) : (A.field (D 1 a))[[k]] = -(A.field a)[[k]] := by
    rw [hDa, show ((1 : ℕ) : ℤ) - 2 = -1 by norm_num, A.ncoeff_neg_one_field_apply_vacuum, map_neg,
      map_neg, Pi.neg_apply]
  have h₂ (i : ℕ) (hi : 2 ≤ i) : D i a = 0 := by
    rw [hDa, A.ncoeff_field_apply_vacuum_of_nonneg _ _ (by omega), neg_zero]
  intro p k
  rw [ha]
  cases p with
  | zero => simp [h₀]
  | succ q =>
    rw [Finset.Nat.sum_antidiagonal_succ, sum_eq_single (0, q) (fun ij hij hne ↦ ?_) (by simp)]
    · simp only [Nat.choose_zero_right, one_smul, h₀, zero_add, Nat.choose_one_right, h₁,
        smul_neg]
      rw [show k + ((q + 1 : ℕ) : ℤ) - 1 = k + q by push_cast; ring,
        show k + ((q + 1 : ℕ) : ℤ) = k + q + 1 by push_cast; ring,
        ← Nat.cast_smul_eq_nsmul ℤ, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      push_cast
      ring
    · have hi : ij.1 ≠ 0 := fun hi ↦ hne (Prod.ext hi (by have := mem_antidiagonal.1 hij; omega))
      rw [h₂ _ (by omega), map_zero, map_zero, Pi.zero_apply, smul_zero]

/-- **Covariance is checked on generators.** If the states `s` generate `A`, every `D p` kills the
vacuum and every `a ∈ s` is covariant, then every state `a` is covariant:
`[D p, a₍ₖ₎] = ∑_{i + j = p} (p choose i) (D i a)₍ₖ₊ⱼ₎`. -/
theorem lie_ncoeff_field_of_adjoin_eq_top {s : Set V} (hs : VertexSubalgebra.adjoin A s = ⊤)
    (hD : ∀ p, D p A.vacuum = 0)
    (h : ∀ a ∈ s, ∀ (p : ℕ) (k : ℤ), ⁅D p, (A.field a)[[k]]⁆ =
      ∑ ij ∈ antidiagonal p, p.choose ij.1 • (A.field (D ij.1 a))[[k + ij.2]])
    (a : V) (p : ℕ) (k : ℤ) :
    ⁅D p, (A.field a)[[k]]⁆ =
      ∑ ij ∈ antidiagonal p, p.choose ij.1 • (A.field (D ij.1 a))[[k + ij.2]] := by
  have hle : VertexSubalgebra.adjoin A s ≤ vectorFieldCovariantSubalgebra A D hD :=
    VertexSubalgebra.adjoin_le h
  rw [hs] at hle
  exact hle (VertexSubalgebra.mem_top a) p k

end FormalVertexAxioms

end TauCeti
