/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Algebra.LinearRecurrence.Basic
public import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial
import Mathlib.Data.Finsupp.Indicator
import TauCeti.Algebra.LinearRecurrence.NatShift
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom

/-!
# Closed form of a linear recurrence

Let `E` be a linear recurrence over a field `K` of characteristic zero whose characteristic
polynomial splits and has nonzero constant term. Every solution `u` of `E` is an exponential
polynomial in the characteristic roots: there are polynomials `P θ`, one for each distinct root
`θ`, with `deg (P θ)` smaller than the multiplicity of `θ`, such that
`u n = ∑ θ, (P θ).eval n * θ ^ n` for every `n`. Over `ℂ`, or any algebraically closed field of
characteristic zero, the splitting hypothesis is automatic.

Repeated roots genuinely need polynomial coefficients: `n ↦ n` solves the recurrence with
characteristic polynomial `(X - 1) ^ 2`. The constant-term hypothesis cannot be dropped either:
for the characteristic polynomial `X ^ 2`, the sequence that is `1` at `n = 1` and `0` elsewhere
is a solution, but every `(P 0).eval n * 0 ^ n` vanishes at `n = 1`.

When the characteristic polynomial splits with distinct roots, the coefficients are constants:
the solutions are the simple exponential sums `∑ θ, g θ * θ ^ n`. This case needs neither
characteristic zero nor a nonzero constant term, since the geometric sequences `n ↦ θ ^ n` of the
distinct roots are linearly independent (`TauCeti.linearIndependent_geometric`), and there are
`E.order` of them. This is the form used to study the zeros of a solution through unit equations.

The solutions of `E` are the sequences annihilated by its characteristic polynomial, evaluated at
the forward shift (`LinearRecurrence.isSolution_iff_aeval_charPoly_apply`). The closed form with
polynomial coefficients is therefore proved for the sequences annihilated by a product
`∏ θ ∈ s, (X - θ) ^ m θ` with nonzero `θ`, by a dimension count. The families of polynomials `P θ`,
for `θ ∈ s`, with `deg (P θ) < m θ` form the space `Π θ : s, degreeLT K (m θ)`, of dimension
`∑ θ ∈ s, m θ`. The linear map that sends such a family to the sequence
`n ↦ ∑ θ ∈ s, (P θ).eval n * θ ^ n` takes values in the space of annihilated sequences, and it is
injective by the uniqueness theorem `TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero`. The space of
annihilated sequences is the solution space of the recurrence with this characteristic polynomial,
so it has the same dimension, and the map is onto.

## Main results

* `LinearRecurrence.isSolution_iff_aeval_charPoly_apply`: `u` solves `E` iff
  `E.charPoly` evaluated at the forward shift sends `u` to zero.
* `LinearRecurrence.isSolution_eval_mul_pow`: `n ↦ p.eval n * θ ^ n` solves `E` whenever
  `p.degree` is less than the multiplicity of `θ` as a root of `E.charPoly`.
* `LinearRecurrence.exists_eq_sum_eval_mul_pow`: the closed form of a solution.
* `LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow`: the solutions of `E` are
  exactly these exponential polynomials.
* `TauCeti.aeval_funLeft_succ_prod_X_sub_C_pow_eq_zero_iff_exists_eq_sum_eval_mul_pow`: for
  nonzero `θ`, in characteristic zero, the sequences annihilated by `∏ θ ∈ s, (X - θ) ^ m θ`,
  evaluated at the forward shift, are exactly the exponential polynomials with bases `θ ∈ s` and
  coefficient polynomials of degree less than `m θ`.
* `LinearRecurrence.exists_eq_sum_mul_pow`, `LinearRecurrence.isSolution_iff_exists_eq_sum_mul_pow`:
  the closed form with constant coefficients when the characteristic polynomial splits with
  distinct roots, over any field.
* `LinearRecurrence.IsSolution.exists_eq_sum_mul_zpow`: the simple closed form in a splitting
  extension, with the nonzero characteristic roots viewed as units.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), §8.4, Theorem 8.17.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Theorem 4.1.1,
  pp. 535–536.
* The statement of
  `TauCeti.aeval_funLeft_succ_prod_X_sub_C_pow_eq_zero_iff_exists_eq_sum_eval_mul_pow` is adapted
  from AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: it is the equivalence of the recurrence and the closed
  form in `tfae_mk_mul_eq_satisfiesRecurrence_expPolySum` in
  `EnumerativeCombinatorics/RationalSeries/ExpPolySum.lean`.
-/

public section

open Polynomial

namespace LinearRecurrence

section CommRing

variable {R : Type*} [CommRing R] (E : LinearRecurrence R)

/-- A sequence solves `E` exactly when the characteristic polynomial of `E`, evaluated at the
forward shift `u ↦ (n ↦ u (n + 1))`, annihilates it. -/
theorem isSolution_iff_aeval_charPoly_apply {u : ℕ → R} :
    E.IsSolution u ↔ aeval (LinearMap.funLeft R R Nat.succ) E.charPoly u = 0 := by
  have h (n : ℕ) : aeval (LinearMap.funLeft R R Nat.succ) E.charPoly u n =
      u (n + E.order) - ∑ i, E.coeffs i * u (n + i) := by
    simp [charPoly, ← C_mul_X_pow_eq_monomial, Finset.sum_apply, LinearMap.sum_apply,
      Module.algebraMap_end_apply]
  simp only [IsSolution, funext_iff, Pi.zero_apply, h, sub_eq_zero]

/-- If `p.degree` is less than the multiplicity of `θ` as a root of the characteristic
polynomial, then `n ↦ p.eval n * θ ^ n` solves `E`. This holds over every commutative ring,
including at `θ = 0`. -/
theorem isSolution_eval_mul_pow {p : R[X]} {θ : R}
    (hp : p.degree < E.charPoly.rootMultiplicity θ) :
    E.IsSolution fun n ↦ p.eval (n : R) * θ ^ n := by
  rw [isSolution_iff_aeval_charPoly_apply]
  exact aeval_funLeft_succ_eval_mul_pow_eq_zero hp (E.charPoly.pow_rootMultiplicity_dvd θ)

end CommRing

section Field

variable {K : Type*} [Field K] (E : LinearRecurrence K)

/-! ### Simple recurrences -/

/-- **Closed form of a simple recurrence.** If the characteristic polynomial of `E` splits with
distinct roots, every solution of `E` is `∑ θ, g θ * θ ^ n` over the characteristic roots `θ`,
with constant coefficients `g θ` that vanish off the root set. A root `θ = 0` contributes the
sequence `0 ^ n`. -/
theorem exists_eq_sum_mul_pow [DecidableEq K] (hsplit : E.charPoly.Splits)
    (hnodup : E.charPoly.roots.Nodup) {u : ℕ → K} (hu : E.IsSolution u) :
    ∃ g : K → K, (∀ θ ∉ E.charPoly.roots, g θ = 0) ∧
      ∀ n : ℕ, u n = ∑ θ ∈ E.charPoly.roots.toFinset, g θ * θ ^ n := by
  set s := E.charPoly.roots.toFinset
  -- The geometric sequences of the distinct characteristic roots are solutions.
  let v (θ : s) : E.solSpace :=
    ⟨fun n ↦ (θ : K) ^ n, (E.is_sol_iff_mem_solSpace _).mp <|
      (E.geom_sol_iff_root_charPoly _).mpr (isRoot_of_mem_roots (Multiset.mem_toFinset.mp θ.prop))⟩
  -- Distinct bases give independent geometric sequences.
  have hli : LinearIndependent K v := by
    apply LinearIndependent.of_comp E.solSpace.subtype
    simpa only [Function.comp_def, Submodule.subtype_apply, v, Submodule.coe_mk] using
      (TauCeti.linearIndependent_geometric (a := (Subtype.val : s → K)) Subtype.val_injective)
  -- Their number is `E.order`, the dimension of the solution space, so they form a basis.
  have hcard : Fintype.card s = Module.finrank K E.solSpace := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
      E.finrank_solSpace_eq_natDegree_charPoly]
  have := Module.Finite.of_basis E.basis
  let b := basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  let w : E.solSpace := ⟨u, (E.is_sol_iff_mem_solSpace u).mp hu⟩
  let c := b.repr w
  refine ⟨Finsupp.indicator s (fun θ hθ ↦ c ⟨θ, hθ⟩), ?_, fun n ↦ ?_⟩
  · intro θ hθ
    exact Finsupp.indicator_of_notMem (hθ ∘ Multiset.mem_toFinset.mp) _
  · have hn := congrArg (fun x : E.solSpace ↦ (x : ℕ → K) n) (b.sum_repr w)
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank', Submodule.coe_sum,
      Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, v, w, smul_eq_mul] at hn
    rw [← hn, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun θ _ ↦ by rw [Finsupp.indicator_of_mem θ.property]

/-- The solutions of a linear recurrence whose characteristic polynomial splits with distinct
roots are exactly the sums `∑ θ, g θ * θ ^ n` over the characteristic roots `θ`, with
coefficients extended by zero off the root set. -/
theorem isSolution_iff_exists_eq_sum_mul_pow [DecidableEq K] (hsplit : E.charPoly.Splits)
    (hnodup : E.charPoly.roots.Nodup) {u : ℕ → K} :
    E.IsSolution u ↔ ∃ g : K → K, (∀ θ ∉ E.charPoly.roots, g θ = 0) ∧
      ∀ n : ℕ, u n = ∑ θ ∈ E.charPoly.roots.toFinset, g θ * θ ^ n := by
  refine ⟨E.exists_eq_sum_mul_pow hsplit hnodup, ?_⟩
  rintro ⟨g, -, hu⟩
  rw [funext hu]
  exact E.isSolution_sum_mul_pow _ (fun _ hθ ↦ isRoot_of_mem_roots (Multiset.mem_toFinset.mp hθ)) g

/-- In any field extension where the separable characteristic polynomial splits, a solution
is a simple exponential sum indexed by its roots. If the constant term is nonzero, the bases
are the characteristic roots viewed as units, so the sum also makes sense at integer indices. -/
theorem IsSolution.exists_eq_sum_mul_zpow {L : Type*} [Field L] [Algebra K L]
    {E : LinearRecurrence K} {u : ℕ → K} (hu : E.IsSolution u)
    (hsplit : (E.charPoly.map (algebraMap K L)).Splits) (hsep : E.charPoly.Separable)
    (h0 : E.charPoly.coeff 0 ≠ 0) :
    ∃ (a : E.charPoly.rootSet L → L) (α : E.charPoly.rootSet L → Lˣ),
      (∀ i, (α i : L) = (i : L)) ∧
      ∀ n : ℕ, algebraMap K L (u n) = ∑ i, a i * (α i : L) ^ (n : ℤ) := by
  classical
  let f := algebraMap K L
  let E' := E.map f
  have hc : E'.charPoly = E.charPoly.map f := E.charPoly_map f
  obtain ⟨a, -, heq⟩ := E'.exists_eq_sum_mul_pow (hc.symm ▸ hsplit)
    (nodup_roots (hc ▸ hsep.map (f := f))) (hu.map f)
  have hne (i : E.charPoly.rootSet L) : (i : L) ≠ 0 := by
    intro hi
    apply (map_ne_zero f).mpr h0
    simpa only [hi, ← coeff_zero_eq_aeval_zero'] using aeval_eq_zero_of_mem_rootSet i.property
  let α (i : E.charPoly.rootSet L) : Lˣ := Units.mk0 i (hne i)
  have hα (i : E.charPoly.rootSet L) : (α i : L) = (i : L) := Units.val_mk0 (hne i)
  have hmem (x : L) : x ∈ E'.charPoly.roots.toFinset ↔ x ∈ E.charPoly.rootSet L := by
    rw [rootSet_def, aroots_def, ← hc, Finset.mem_coe]
  refine ⟨fun i ↦ a i, α, hα, fun n ↦ ?_⟩
  simpa only [Function.comp_apply, Finset.sum_subtype _ hmem, hα, zpow_natCast] using heq n

/-! ### Repeated roots -/

/-- The exponential polynomials of the closed form, with the coefficient polynomial at each
root `θ ∈ s` taken of degree less than `m θ`, as a linear map into sequences. -/
private noncomputable def expPolyMap (s : Finset K) (m : K → ℕ) :
    (Π θ : s, degreeLT K (m θ)) →ₗ[K] ℕ → K :=
  ∑ θ : s, LinearMap.pi (fun n : ℕ ↦ (θ : K) ^ n • leval (n : K)) ∘ₗ
    (degreeLT K (m θ)).subtype ∘ₗ LinearMap.proj θ

private theorem expPolyMap_apply (s : Finset K) (m : K → ℕ) (g : Π θ : s, degreeLT K (m θ))
    (n : ℕ) :
    expPolyMap s m g n = ∑ θ : s, (g θ : K[X]).eval (n : K) * (θ : K) ^ n := by
  simp [expPolyMap, LinearMap.sum_apply, Finset.sum_apply, mul_comm]

/-- `expPolyMap` with its coefficient family extended by zero outside `s`. -/
private theorem sum_indicator_eval_mul_pow (s : Finset K) (m : K → ℕ)
    (g : Π θ : s, degreeLT K (m θ)) (n : ℕ) :
    ∑ θ ∈ s, (Finsupp.indicator s (fun θ hθ ↦ (g ⟨θ, hθ⟩ : K[X])) θ).eval (n : K) * θ ^ n =
      expPolyMap s m g n := by
  rw [expPolyMap_apply, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [Finsupp.indicator_of_mem θ.property]

variable [CharZero K]

/-- Over nonzero bases, `expPolyMap` is injective: an exponential polynomial determines its
coefficient polynomials. -/
private theorem expPolyMap_injective {s : Finset K} (m : K → ℕ) (hs : ∀ θ ∈ s, θ ≠ 0) :
    Function.Injective (expPolyMap s m) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have hz (n : ℕ) :
      ∑ θ ∈ s, (Finsupp.indicator s (fun θ hθ ↦ (g ⟨θ, hθ⟩ : K[X])) θ).eval (n : K) *
        θ ^ n = 0 := by
    rw [sum_indicator_eval_mul_pow, hg, Pi.zero_apply]
  funext θ
  have := TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero hs hz θ θ.property
  rw [Finsupp.indicator_of_mem θ.property] at this
  exact Subtype.ext this

/-- **Sequences annihilated by a product of linear factors in the shift.** Over a field of
characteristic zero, let `s` be a finite set of nonzero elements. The polynomial
`∏ θ ∈ s, (X - θ) ^ m θ`, evaluated at the forward shift, annihilates `u` if and only if `u` is an
exponential polynomial `u n = ∑ θ ∈ s, (P θ).eval n * θ ^ n` with `deg (P θ) < m θ`. -/
theorem _root_.TauCeti.aeval_funLeft_succ_prod_X_sub_C_pow_eq_zero_iff_exists_eq_sum_eval_mul_pow
    {s : Finset K} (hs : ∀ θ ∈ s, θ ≠ 0) {m : K → ℕ} {u : ℕ → K} :
    aeval (LinearMap.funLeft K K Nat.succ) (∏ θ ∈ s, (X - C θ) ^ m θ) u = 0 ↔
      ∃ P : K → K[X], (∀ θ ∈ s, (P θ).degree < m θ) ∧
        ∀ n : ℕ, u n = ∑ θ ∈ s, (P θ).eval (n : K) * θ ^ n := by
  have hdvd : ∀ θ ∈ s, (X - C θ) ^ m θ ∣ ∏ θ ∈ s, (X - C θ) ^ m θ := fun θ hθ ↦
    Finset.dvd_prod_of_mem (fun θ ↦ (X - C θ) ^ m θ) hθ
  refine ⟨fun hu ↦ ?_, fun ⟨P, hP, hu⟩ ↦ funext hu ▸
    TauCeti.aeval_funLeft_succ_sum_eval_mul_pow_eq_zero hP hdvd⟩
  -- The sequences annihilated by the product are the solutions of a linear recurrence `E`.
  obtain ⟨E, -, hE⟩ := exists_charPoly_eq_of_monic (monic_prod_X_sub_C_pow s (fun θ ↦ θ) m)
  -- The exponential polynomials of the closed form are solutions of `E`.
  have hmem (g : Π θ : s, degreeLT K (m θ)) : expPolyMap s m g ∈ E.solSpace := by
    rw [funext (expPolyMap_apply s m g), ← E.is_sol_iff_mem_solSpace,
      isSolution_iff_aeval_charPoly_apply, hE]
    exact TauCeti.aeval_funLeft_succ_sum_eval_mul_pow_eq_zero
      (fun θ _ ↦ mem_degreeLT.mp (g θ).property) fun θ _ ↦ hdvd θ θ.property
  let Φ := (expPolyMap s m).codRestrict E.solSpace hmem
  -- They are independent, since the bases are nonzero.
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_codRestrict_iff hmem).mpr (expPolyMap_injective m hs)
  -- Both spaces have dimension `∑ θ, m θ`, so every solution is attained.
  have := Module.Finite.of_basis E.basis
  have (θ : s) : Module.Finite K (degreeLT K (m θ)) := .equiv (degreeLTEquiv K (m θ)).symm
  have hdim : Module.finrank K (Π θ : s, degreeLT K (m θ)) = Module.finrank K E.solSpace := by
    rw [Module.finrank_pi_fintype, E.finrank_solSpace_eq_natDegree_charPoly, hE,
      natDegree_prod_X_sub_C_pow, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun θ _ ↦ by
      rw [(degreeLTEquiv K (m θ)).finrank_eq, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    ⟨u, (E.is_sol_iff_mem_solSpace u).mp (E.isSolution_iff_aeval_charPoly_apply.2 (hE ▸ hu))⟩
  refine ⟨Finsupp.indicator s (fun θ hθ ↦ (g ⟨θ, hθ⟩ : K[X])), fun θ hθ ↦ ?_, fun n ↦ ?_⟩
  · simpa only [Finsupp.indicator_of_mem hθ] using mem_degreeLT.mp (g ⟨θ, hθ⟩).property
  · have := congrArg (fun v : E.solSpace ↦ (v : ℕ → K) n) hg
    simp only [Φ, LinearMap.codRestrict_apply] at this
    simpa only [sum_indicator_eval_mul_pow] using this.symm

variable [DecidableEq K]

/-- The solutions of a linear recurrence whose characteristic polynomial splits and has nonzero
constant term are exactly the exponential polynomials `∑ θ, (P θ).eval n * θ ^ n` over the
distinct characteristic roots `θ` with `deg (P θ)` less than the multiplicity of `θ`. -/
theorem isSolution_iff_exists_eq_sum_eval_mul_pow (hsplit : E.charPoly.Splits)
    (h0 : E.charPoly.coeff 0 ≠ 0) {u : ℕ → K} :
    E.IsSolution u ↔ ∃ P : K → K[X],
      (∀ θ ∈ E.charPoly.roots, (P θ).degree < E.charPoly.rootMultiplicity θ) ∧
        ∀ n : ℕ, u n = ∑ θ ∈ E.charPoly.roots.toFinset, (P θ).eval (n : K) * θ ^ n := by
  have hprod : E.charPoly = ∏ θ ∈ E.charPoly.roots.toFinset,
      (X - C θ) ^ E.charPoly.rootMultiplicity θ := by
    rw [← prod_multiset_root_eq_finset_root]
    exact hsplit.eq_prod_roots_of_monic E.charPoly_monic
  have hne : ∀ θ ∈ E.charPoly.roots.toFinset, θ ≠ 0 := fun θ hθ ↦
    ne_zero_of_dvd_ne_zero h0 (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hθ)).dvd_coeff_zero
  have h := TauCeti.aeval_funLeft_succ_prod_X_sub_C_pow_eq_zero_iff_exists_eq_sum_eval_mul_pow hne
    (m := fun θ ↦ E.charPoly.rootMultiplicity θ) (u := u)
  rw [← hprod] at h
  simpa only [isSolution_iff_aeval_charPoly_apply, Multiset.mem_toFinset] using h

/-- **Closed form of a linear recurrence.** If the characteristic polynomial of `E` splits and
has nonzero constant term, every solution of `E` is `∑ θ, (P θ).eval n * θ ^ n` over the
distinct characteristic roots `θ`, with `deg (P θ)` less than the multiplicity of `θ`.
Over an algebraically closed field the splitting hypothesis is `IsAlgClosed.splits`. -/
theorem exists_eq_sum_eval_mul_pow (hsplit : E.charPoly.Splits) (h0 : E.charPoly.coeff 0 ≠ 0)
    {u : ℕ → K} (hu : E.IsSolution u) :
    ∃ P : K → K[X],
      (∀ θ ∈ E.charPoly.roots, (P θ).degree < E.charPoly.rootMultiplicity θ) ∧
        ∀ n : ℕ, u n = ∑ θ ∈ E.charPoly.roots.toFinset, (P θ).eval (n : K) * θ ^ n :=
  (E.isSolution_iff_exists_eq_sum_eval_mul_pow hsplit h0).1 hu

end Field

end LinearRecurrence
