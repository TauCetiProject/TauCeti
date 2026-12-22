/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.RatFunc
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.RatFunc.Specialization
import TauCeti.Algebra.Module.Lattice
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.LaurentRegular

/-!
# Laurent approximation in rational-function lattices

Write `A₀` for the rational functions regular at zero and `A` for the Laurent polynomials
inside `K(X)`. Every rational function is a Laurent polynomial modulo `Xⁿ A₀`, for any integer
`n`. More generally, if an `A`-submodule `Q` and an `A₀`-submodule `L` both span a `K(X)`-vector
space `V`, then `V = Q + Xⁿ L` for every integer `n`. No finite-dimensionality or freeness is
needed for this approximation statement. The same holds for the ring `A_∞` of rational functions
regular at infinity in place of `A₀`.

This approximation property is used to lift vectors when comparing the intersections of
Laurent forms and lattices in balanced triples.

The scalar approximation uses the finite Laurent expansion at the rational place `X = 0`.
The vector-space statement applies it to scalar multiples of generators of `Q`, after moving
each generator into `L` by a power of `X`. The statements at infinity follow from those at zero by
the substitution `X ↦ X⁻¹`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §2.2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., §IV.2, for local expansions.
-/

public section

open scoped LaurentPolynomial

open TauCeti TauCeti.RationalSpecialization TauCeti.RatFunc

namespace RatFunc

variable {K : Type*} [Field K]

/-- Every rational function has a Laurent-polynomial approximation to arbitrary integer order
at zero: `K(X) = K[X, X⁻¹] + Xⁿ A₀`. -/
theorem exists_sub_laurentToRatFunc_eq_X_zpow_mul (f : RatFunc K) (n : ℤ) :
    ∃ p : K[T;T⁻¹], ∃ r : regularSubring (0 : K),
      f - laurentToRatFunc K p = RatFunc.X ^ n * (r : RatFunc K) := by
  classical
  let P := Place.adicOfIrreducible (Polynomial.irreducible_X (R := K))
  have hP : P.degree = 1 := by simp [P, Place.degree_adicOfIrreducible]
  have ht : P.ord RatFunc.X = 1 := Place.ord_adicOfIrreducible_X_self
  let p : K[T;T⁻¹] := ∑ j ∈ Finset.Ico (P.ord f) n,
    LaurentPolynomial.C (P.laurentCoeff hP ht j f) * LaurentPolynomial.T j
  have hp : f - laurentToRatFunc K p ∈ P.filtration n := by
    simpa [p] using P.sub_sum_laurentCoeff_mem_filtration hP ht n f
  have hr : RatFunc.X ^ (-n) * (f - laurentToRatFunc K p) ∈ regularSubring (0 : K) := by
    rw [mem_regularSubring_zero_iff_mem_integers]
    exact P.mul_mem_integers_of_mem_filtration (by rw [P.ord_zpow, ht, mul_one]) hp
  refine ⟨p, ⟨_, hr⟩, ?_⟩
  simp [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero n (RatFunc.X_ne_zero (K := K)))]

/-- Every rational function becomes regular at infinity after multiplication by a power of
`X⁻¹`. -/
theorem exists_X_inv_pow_mul_mem_integers_infty (f : RatFunc K) :
    ∃ n : ℕ, (RatFunc.X : RatFunc K)⁻¹ ^ n * f ∈ (Place.infty K).integers := by
  obtain ⟨n, hn⟩ := exists_X_pow_mul_mem_regularSubring (branchPointAut K (Equiv.swap 0 2) f)
  refine ⟨n, branchPointAut_swap_zero_two_mem_regularSubring_zero_iff.1 ?_⟩
  simpa using hn

/-- Every rational function has a Laurent-polynomial approximation to arbitrary integer order
at infinity: `K(X) = K[X, X⁻¹] + Xⁿ A_∞`. -/
theorem exists_sub_laurentToRatFunc_eq_X_zpow_mul_infty (f : RatFunc K) (n : ℤ) :
    ∃ p : K[T;T⁻¹], ∃ r : (Place.infty K).integers,
      f - laurentToRatFunc K p = RatFunc.X ^ n * (r : RatFunc K) := by
  obtain ⟨p, r, h⟩ :=
    exists_sub_laurentToRatFunc_eq_X_zpow_mul (branchPointAut K (Equiv.swap 0 2) f) (-n)
  refine ⟨LaurentPolynomial.invert p, ⟨branchPointAut K (Equiv.swap 0 2) r,
    branchPointAut_swap_zero_two_mem_integers_infty_iff.2 r.property⟩, ?_⟩
  simpa using congrArg (branchPointAut K (Equiv.swap 0 2)) h

end RatFunc

namespace Submodule

/-- Let `Q` and `L` be submodules over subrings `A` and `O` of a field `F`, with `Q` spanning `V`.
If every scalar lies in `A + uⁿ O` for all `n`, and every vector is moved into `L` by a power of
`u`, then every vector lies in `Q + uⁿ L` for all `n`. -/
private theorem exists_sub_eq_zpow_smul {A O F V : Type*} [CommRing A] [CommRing O] [Field F]
    [Algebra A F] [Algebra O F] [AddCommGroup V] [Module F V] [Module A V] [Module O V]
    [IsScalarTower A F V] [IsScalarTower O F V] {u : F} (hu : u ≠ 0)
    (happrox : ∀ (f : F) (n : ℤ), ∃ a : A, ∃ r : O,
      f - algebraMap A F a = u ^ n * algebraMap O F r)
    (Q : Submodule A V) (L : Submodule O V) (hQ : Submodule.span F (Q : Set V) = ⊤)
    (hL : ∀ v : V, ∃ m : ℤ, u ^ m • v ∈ L) (v : V) (n : ℤ) :
    ∃ a ∈ Q, ∃ w ∈ L, v - a = u ^ n • w := by
  have hv : v ∈ Submodule.span F (Q : Set V) := by rw [hQ]; trivial
  -- Include an arbitrary coefficient in the induction motive so that scalar multiplication
  -- preserves the approximation property without requiring `Q` to be a vector subspace.
  have h : ∀ c : F, ∀ n : ℤ, ∃ a ∈ Q, ∃ w ∈ L, c • v - a = u ^ n • w := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      intro c n
      obtain ⟨m, hm⟩ := hL x
      obtain ⟨p, r, hp⟩ := happrox c (n + m)
      refine ⟨p • x, Q.smul_mem p hx, r • (u ^ m • x), L.smul_mem r hm, ?_⟩
      rw [← algebraMap_smul F p x, ← algebraMap_smul F r (u ^ m • x), ← sub_smul, hp, smul_smul,
        smul_smul, zpow_add₀ hu]
      congr 1
      ring
    | zero => intro c n; exact ⟨0, Q.zero_mem, 0, L.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      intro c n
      obtain ⟨a, ha, w, hw, hwa⟩ := hx c n
      obtain ⟨b, hb, z, hz, hzb⟩ := hy c n
      refine ⟨a + b, Q.add_mem ha hb, w + z, L.add_mem hw hz, ?_⟩
      rw [smul_add, smul_add, ← hwa, ← hzb]
      abel
    | smul d x _ hx =>
      intro c n
      simpa only [smul_smul] using hx (c * d) n
  simpa only [one_smul] using h 1 n

variable {K : Type*} [Field K]

variable {V : Type*} [AddCommGroup V] [Module (RatFunc K) V]

/-- If an `A₀`-submodule spans the ambient rational-function vector space, every vector can be
moved into it by a nonnegative power of `X`. -/
theorem exists_ratFunc_X_pow_smul_mem (L : Submodule (regularSubring (0 : K)) V)
    (hL : Submodule.span (RatFunc K) (L : Set V) = ⊤) (v : V) :
    ∃ n : ℕ, (RatFunc.X : RatFunc K) ^ n • v ∈ L := by
  obtain ⟨c, hc, hcv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem (RatFunc K) L hL v
  obtain ⟨n, hn⟩ := RatFunc.exists_X_pow_mul_mem_regularSubring (c : RatFunc K)⁻¹
  refine ⟨n, ?_⟩
  have hc' : (c : RatFunc K) ≠ 0 := Subtype.coe_ne_coe.mpr hc
  have := L.smul_mem (⟨_, hn⟩ : regularSubring (0 : K)) hcv
  simpa only [Subring.smul_def, smul_smul, mul_assoc, inv_mul_cancel₀ hc', mul_one] using this

/-- If a Laurent-polynomial submodule `Q` and an `A₀`-submodule `L` both span `V`, then every
vector lies in `Q + Xⁿ L` for every integer `n`. Neither submodule needs to be finitely
generated. -/
theorem exists_sub_eq_ratFunc_X_zpow_smul
    (Q : Submodule (laurentToRatFunc K).range V)
    (L : Submodule (regularSubring (0 : K)) V)
    (hQ : Submodule.span (RatFunc K) (Q : Set V) = ⊤)
    (hL : Submodule.span (RatFunc K) (L : Set V) = ⊤) (v : V) (n : ℤ) :
    ∃ a ∈ Q, ∃ w ∈ L, v - a = (RatFunc.X : RatFunc K) ^ n • w := by
  refine exists_sub_eq_zpow_smul RatFunc.X_ne_zero (fun f n => ?_) Q L hQ
    (fun v => (L.exists_ratFunc_X_pow_smul_mem hL v).imp' (↑) fun m hm => by
      rwa [zpow_natCast]) v n
  obtain ⟨p, r, h⟩ := f.exists_sub_laurentToRatFunc_eq_X_zpow_mul n
  exact ⟨⟨_, p, rfl⟩, r, h⟩

/-- If an `A_∞`-submodule spans the ambient rational-function vector space, every vector can be
moved into it by a power of `X⁻¹`. -/
theorem exists_ratFunc_X_inv_pow_smul_mem (L : Submodule (Place.infty K).integers V)
    (hL : Submodule.span (RatFunc K) (L : Set V) = ⊤) (v : V) :
    ∃ n : ℕ, (RatFunc.X : RatFunc K)⁻¹ ^ n • v ∈ L := by
  obtain ⟨c, hc, hcv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem (RatFunc K) L hL v
  obtain ⟨n, hn⟩ := RatFunc.exists_X_inv_pow_mul_mem_integers_infty (c : RatFunc K)⁻¹
  refine ⟨n, ?_⟩
  have hc' : (c : RatFunc K) ≠ 0 := Subtype.coe_ne_coe.mpr hc
  have := L.smul_mem (⟨_, hn⟩ : (Place.infty K).integers) hcv
  rwa [← algebraMap_smul (RatFunc K) c v, ← algebraMap_smul (RatFunc K), smul_smul,
    show algebraMap _ (RatFunc K) (⟨_, hn⟩ : (Place.infty K).integers) *
      algebraMap _ (RatFunc K) c = (RatFunc.X : RatFunc K)⁻¹ ^ n from
      inv_mul_cancel_right₀ hc' _] at this

/-- If a Laurent-polynomial submodule `Q` and an `A_∞`-submodule `L` both span `V`, then every
vector lies in `Q + Xⁿ L` for every integer `n`. Neither submodule needs to be finitely
generated. -/
theorem exists_sub_eq_ratFunc_X_zpow_smul_infty
    (Q : Submodule (laurentToRatFunc K).range V)
    (L : Submodule (Place.infty K).integers V)
    (hQ : Submodule.span (RatFunc K) (Q : Set V) = ⊤)
    (hL : Submodule.span (RatFunc K) (L : Set V) = ⊤) (v : V) (n : ℤ) :
    ∃ a ∈ Q, ∃ w ∈ L, v - a = (RatFunc.X : RatFunc K) ^ n • w := by
  refine exists_sub_eq_zpow_smul RatFunc.X_ne_zero (fun f n => ?_) Q L hQ
    (fun v => (L.exists_ratFunc_X_inv_pow_smul_mem hL v).imp' (fun m : ℕ => -(m : ℤ)) fun m hm => by
      rwa [zpow_neg, zpow_natCast, ← inv_pow]) v n
  obtain ⟨p, r, h⟩ := f.exists_sub_laurentToRatFunc_eq_X_zpow_mul_infty n
  exact ⟨⟨_, p, rfl⟩, r, h⟩

end Submodule
