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

For the polynomial-coefficient closed form, the proof is a dimension count. The characteristic
polynomial evaluated at the forward shift annihilates exactly the solutions
(`LinearRecurrence.isSolution_iff_aeval_charPoly_apply`), so each `n ↦ p.eval n * θ ^ n` with
`deg p` below the multiplicity of `θ` is a solution
(`LinearRecurrence.isSolution_eval_mul_pow`). These sequences form a space of dimension
`∑ θ, mult θ = E.order`, mapped injectively into the solution space by the uniqueness theorem
`TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero`. Since the solution space also has dimension
`E.order`, the map is onto.

## Main results

* `LinearRecurrence.isSolution_iff_aeval_charPoly_apply`: `u` solves `E` iff
  `E.charPoly` evaluated at the forward shift sends `u` to zero.
* `LinearRecurrence.isSolution_eval_mul_pow`: `n ↦ p.eval n * θ ^ n` solves `E` whenever
  `p.degree` is less than the multiplicity of `θ` as a root of `E.charPoly`.
* `LinearRecurrence.exists_eq_sum_eval_mul_pow`: the closed form of a solution.
* `LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow`: the solutions of `E` are
  exactly these exponential polynomials.
* `LinearRecurrence.exists_eq_sum_mul_pow`, `LinearRecurrence.isSolution_iff_exists_eq_sum_mul_pow`:
  the closed form with constant coefficients when the characteristic polynomial splits with
  distinct roots, over any field.
* `LinearRecurrence.IsSolution.exists_eq_sum_mul_zpow`: the simple closed form in a splitting
  extension, with the nonzero characteristic roots viewed as units.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), §8.4, Theorem 8.17.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Theorem 4.1.1,
  pp. 535–536.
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
  have hpow (k n : ℕ) : ((LinearMap.funLeft R R Nat.succ) ^ k) u n = u (n + k) := by
    induction k generalizing n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.funLeft_apply, ih]
      congr 1
      omega
  have h (n : ℕ) : aeval (LinearMap.funLeft R R Nat.succ) E.charPoly u n =
      u (n + E.order) - ∑ i, E.coeffs i * u (n + i) := by
    simp [charPoly, ← C_mul_X_pow_eq_monomial, Finset.sum_apply, LinearMap.sum_apply,
      Module.algebraMap_end_apply, hpow]
  simp only [IsSolution, funext_iff, Pi.zero_apply, h, sub_eq_zero]

/-- If `p.degree` is less than the multiplicity of `θ` as a root of the characteristic
polynomial, then `n ↦ p.eval n * θ ^ n` solves `E`. This holds over every commutative ring,
including at `θ = 0`. -/
theorem isSolution_eval_mul_pow {p : R[X]} {θ : R}
    (hp : p.degree < E.charPoly.rootMultiplicity θ) :
    E.IsSolution fun n ↦ p.eval (n : R) * θ ^ n := by
  obtain ⟨q, hq⟩ := E.charPoly.pow_rootMultiplicity_dvd θ
  have hker := Module.End.mem_genEigenspace_nat.mp (eval_mul_pow_mem_genEigenspace θ hp)
  rw [LinearMap.mem_ker] at hker
  rw [isSolution_iff_aeval_charPoly_apply, hq, mul_comm, map_mul, mul_apply_eq_comp,
    map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, hker, map_zero]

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

variable [DecidableEq K]

/-- **Closed form of a linear recurrence.** If the characteristic polynomial of `E` splits and
has nonzero constant term, every solution of `E` is `∑ θ, (P θ).eval n * θ ^ n` over the
distinct characteristic roots `θ`, with `deg (P θ)` less than the multiplicity of `θ`.
Over an algebraically closed field the splitting hypothesis is `IsAlgClosed.splits`. -/
theorem exists_eq_sum_eval_mul_pow (hsplit : E.charPoly.Splits) (h0 : E.charPoly.coeff 0 ≠ 0)
    {u : ℕ → K} (hu : E.IsSolution u) :
    ∃ P : K → K[X],
      (∀ θ ∈ E.charPoly.roots, (P θ).degree < E.charPoly.rootMultiplicity θ) ∧
        ∀ n : ℕ, u n = ∑ θ ∈ E.charPoly.roots.toFinset, (P θ).eval (n : K) * θ ^ n := by
  set s := E.charPoly.roots.toFinset
  set m : K → ℕ := fun θ ↦ E.charPoly.rootMultiplicity θ
  -- The exponential polynomials of the closed form are solutions of `E`.
  have hmem (g : Π θ : s, degreeLT K (m θ)) : expPolyMap s m g ∈ E.solSpace := by
    have : expPolyMap s m g = ∑ θ : s, fun n : ℕ ↦ (g θ : K[X]).eval (n : K) * (θ : K) ^ n := by
      ext n
      simp [expPolyMap_apply, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun θ _ ↦ E.isSolution_eval_mul_pow (mem_degreeLT.mp (g θ).property)
  let Φ := (expPolyMap s m).codRestrict E.solSpace hmem
  -- They are independent, since the characteristic roots are nonzero.
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_codRestrict_iff hmem).mpr <|
      expPolyMap_injective m fun θ hθ ↦
        ne_zero_of_dvd_ne_zero h0 (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hθ)).dvd_coeff_zero
  -- Both spaces have dimension `E.order = ∑ θ, mult θ`, so every solution is attained.
  have := Module.Finite.of_basis E.basis
  have (θ : s) : Module.Finite K (degreeLT K (m θ)) := .equiv (degreeLTEquiv K (m θ)).symm
  have hdim : Module.finrank K (Π θ : s, degreeLT K (m θ)) = Module.finrank K E.solSpace := by
    rw [Module.finrank_pi_fintype, E.finrank_solSpace_eq_natDegree_charPoly,
      hsplit.natDegree_eq_card_roots,
      ← Multiset.toFinset_sum_count_eq, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [(degreeLTEquiv K (m θ)).finrank_eq, Module.finrank_fin_fun, count_roots]
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    ⟨u, (E.is_sol_iff_mem_solSpace u).mp hu⟩
  refine ⟨Finsupp.indicator s (fun θ hθ ↦ (g ⟨θ, hθ⟩ : K[X])), fun θ hθ ↦ ?_, fun n ↦ ?_⟩
  · have hθs : θ ∈ s := Multiset.mem_toFinset.mpr hθ
    simpa only [Finsupp.indicator_of_mem hθs] using mem_degreeLT.mp (g ⟨θ, hθs⟩).property
  · have := congrArg (fun v : E.solSpace ↦ (v : ℕ → K) n) hg
    simp only [Φ, LinearMap.codRestrict_apply] at this
    simpa only [sum_indicator_eval_mul_pow] using this.symm

/-- The solutions of a linear recurrence whose characteristic polynomial splits and has nonzero
constant term are exactly the exponential polynomials `∑ θ, (P θ).eval n * θ ^ n` over the
distinct characteristic roots `θ` with `deg (P θ)` less than the multiplicity of `θ`. -/
theorem isSolution_iff_exists_eq_sum_eval_mul_pow (hsplit : E.charPoly.Splits)
    (h0 : E.charPoly.coeff 0 ≠ 0) {u : ℕ → K} :
    E.IsSolution u ↔ ∃ P : K → K[X],
      (∀ θ ∈ E.charPoly.roots, (P θ).degree < E.charPoly.rootMultiplicity θ) ∧
        ∀ n : ℕ, u n = ∑ θ ∈ E.charPoly.roots.toFinset, (P θ).eval (n : K) * θ ^ n := by
  refine ⟨E.exists_eq_sum_eval_mul_pow hsplit h0, ?_⟩
  rintro ⟨P, hP, hu⟩
  have : u = ∑ θ ∈ E.charPoly.roots.toFinset, fun n : ℕ ↦ (P θ).eval (n : K) * θ ^ n := by
    ext n
    simp [hu n, Finset.sum_apply]
  rw [E.is_sol_iff_mem_solSpace, this]
  exact Submodule.sum_mem _ fun θ hθ ↦
    E.isSolution_eval_mul_pow (hP θ (Multiset.mem_toFinset.mp hθ))

end Field

end LinearRecurrence
