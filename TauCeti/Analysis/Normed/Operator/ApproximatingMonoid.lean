/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Algebra.UniformMulAction
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.Monoid

/-!
# Approximating monoids for joint eigenvalues of contractive operators

Given an index type `α` with a filter `l`, a family of finite index types `κ : α → Type*`, and
coefficients `c : ∀ a, κ a → R` in a uniform semiring `R`, a submonoid
`N : Submonoid (R × ((Σ a, κ a) → R))` is an *approximating monoid*
(`TauCeti.IsApproximatingMonoid l c N`) if `N` is closed and the weighted sums
`∑ i : κ a, c a i * p.val.snd ⟨a, i⟩` converge uniformly over `p : N` to `p.val.fst` along `l`.

## Main definitions and results

* `TauCeti.IsApproximatingMonoid`: predicate asserting that a submonoid of `R × ((Σ a, κ a) → R)`
  is closed and has first coordinate uniformly approximated by weighted sums of the remaining
  coordinates along `l`.
* `TauCeti.tendstoUniformly_eval_of_tendstoUniformly`: uniform approximation on a submonoid passes
  to evaluation of any multivariate polynomial `B : MvPolynomial ι R`.
* `TauCeti.exists_isApproximatingMonoid_of_forall_norm_sub_le`: if a nonzero function `f : ι → K`
  over a normed field `K` lies in the uniform closure of `Submodule.span K S`, then there exist
  `s`, `c`, an approximating monoid `N` along `Filter.atBot` on `Set.Ioi (0 : ℝ)`, and a family
  `y : (Σ η, Fin (s η)) → S` such that every joint eigenvalue system `(t, φ)` of a sup-norm
  contractive `K`-linear endomorphism `T` of `ι → K` with `T f = t • f` and `T (y i) = φ i • y i`
  belongs to `N`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean`
(`New.IsApproximatingMonoid`, `New.exists_isApproximatingMonoid_of_mem_uniformClosure`,
`New.IsApproximatingMonoid.tendstoUniformly_eval`).
-/

public section

open Filter Finset MvPolynomial Submodule

namespace TauCeti

/-- A submonoid `N` of `R × ((Σ a, κ a) → R)` is an *approximating monoid* for the filter `l` and
coefficients `c` if `N` is closed in the product topology and `∑ i : κ a, c a i * p.val.snd ⟨a, i⟩`
converges uniformly over `p : N` to `p.val.fst` along `l`. -/
structure IsApproximatingMonoid {α : Type*} {κ : α → Type*} [∀ a, Fintype (κ a)]
    {R : Type*} [Semiring R] [UniformSpace R] (l : Filter α)
    (c : ∀ a, κ a → R) (N : Submonoid (R × ((Σ a, κ a) → R))) : Prop where
  /-- The submonoid `N` is closed in the product topology. -/
  isClosed : IsClosed (N : Set (R × ((Σ a, κ a) → R)))
  /-- The weighted sums converge uniformly on `N` to the first coordinate along `l`. -/
  tendstoUniformly :
    TendstoUniformly (fun a (p : N) ↦ ∑ i : κ a, c a i * p.val.snd ⟨a, i⟩)
      (fun p : N ↦ p.val.fst) l

/-- Uniform approximation of the first coordinate of a submonoid `N` by weighted sums of the
remaining coordinates passes to evaluation of any multivariate polynomial `B : MvPolynomial ι R`. -/
theorem tendstoUniformly_eval_of_tendstoUniformly {α ι P R : Type*} {κ : α → Type*}
    [∀ a, Fintype (κ a)] [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [UniformContinuousConstSMul R R] {l : Filter α} {c : ∀ a, κ a → R}
    {N : Submonoid (R × ((Σ a, κ a) → R))}
    (h_unif : TendstoUniformly (fun a (p : N) ↦ ∑ i : κ a, c a i * p.val.snd ⟨a, i⟩)
      (fun p : N ↦ p.val.fst) l)
    (B : MvPolynomial ι R) (f : P → ι → N) :
    TendstoUniformly
      (fun a (p : P) ↦ ∑ i : κ a, c a i * B.eval fun x : ι ↦ (f p x).val.snd ⟨a, i⟩)
      (fun p : P ↦ B.eval fun x : ι ↦ (f p x).val.fst) l := by
  induction B using MvPolynomial.induction_on' with
  | monomial m r =>
    have h_prod : TendstoUniformly
        (fun a (p : P) ↦ ∑ i : κ a, c a i * (m.prod fun x e ↦ f p x ^ e).val.snd ⟨a, i⟩)
        (fun p : P ↦ (m.prod fun x e ↦ f p x ^ e).val.fst) l :=
      h_unif.comp fun p ↦ m.prod fun x e ↦ f p x ^ e
    have h_scaled := (uniformContinuous_mul_left' r).comp_tendstoUniformly h_prod
    have h_lhs (a : α) (p : P) :
        r * ∑ i : κ a, c a i * (m.prod fun x e ↦ f p x ^ e).val.snd ⟨a, i⟩ =
          ∑ i : κ a, c a i * (monomial m r).eval fun x : ι ↦ (f p x).val.snd ⟨a, i⟩ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [eval_monomial, mul_left_comm]
      congr 2
      simp [Finsupp.prod, Prod.snd_prod]
    have h_rhs (p : P) :
        r * (m.prod fun x e ↦ f p x ^ e).val.fst =
          (monomial m r).eval fun x : ι ↦ (f p x).val.fst := by
      rw [eval_monomial]
      congr 1
      simp [Finsupp.prod, Prod.fst_prod]
    simpa only [Function.comp_def, h_lhs, h_rhs] using h_scaled
  | add B B' hB hB' =>
    simpa only [map_add, mul_add, sum_add_distrib, Pi.add_def] using hB.add hB'

/-- Let `S` be a set of functions `ι → K` over a normed field `K`, and let `f ≠ 0` lie in the
uniform closure of `Submodule.span K S`. Then there exist `s : Set.Ioi (0 : ℝ) → ℕ`, coefficients
`c η i : K`, an approximating monoid `N` along `Filter.atBot`, and elements `y (η, i) ∈ S` such
that every joint eigenvalue system `(t, φ)` of a sup-norm contractive `K`-linear endomorphism `T`
of `ι → K` with `T f = t • f` and `T (y i) = φ i • y i` belongs to `N`. -/
theorem exists_isApproximatingMonoid_of_forall_norm_sub_le {ι K : Type*} [NormedField K]
    {S : Set (ι → K)} {f : ι → K} (hf : f ≠ 0)
    (hf_approx : ∀ ε > (0 : ℝ), ∃ g ∈ Submodule.span K S, ∀ x : ι, ‖f x - g x‖ ≤ ε) :
    ∃ (s : Set.Ioi (0 : ℝ) → ℕ) (c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K)
        (N : Submonoid (K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K))),
      IsApproximatingMonoid atBot c N ∧
      ∃ y : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → S,
        ∀ p : K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K),
          (∃ T : Module.End K (ι → K),
            (∀ (g : ι → K) (r : ℝ), (∀ x : ι, ‖g x‖ ≤ r) → ∀ x : ι, ‖T g x‖ ≤ r) ∧
            T f = p.fst • f ∧
            ∀ i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)), T (y i) = p.snd i • y i) →
          p ∈ N := by
  obtain ⟨z, hz : f z ≠ 0⟩ := Function.ne_iff.mp hf
  have h_approx (η : Set.Ioi (0 : ℝ)) : ∃ (m : ℕ) (a : Fin m → K) (y : Fin m → S),
      ∀ w : ι, ‖((f z)⁻¹ • f - ∑ j, a j • (y j).val) w‖ ≤ η := by
    obtain ⟨g, hg_mem, hg_le⟩ :=
      hf_approx (‖f z‖ * η.val) (mul_pos (norm_pos_iff.mpr hz) η.prop)
    obtain ⟨m, a, y, hy_eq⟩ := Submodule.mem_span_set'.mp (smul_mem _ (f z)⁻¹ hg_mem)
    refine ⟨m, a, y, fun w ↦ ?_⟩
    rw [hy_eq]
    have h_norm : ‖((f z)⁻¹ • f - (f z)⁻¹ • g) w‖ = ‖f z‖⁻¹ * ‖f w - g w‖ := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, norm_inv]
    rw [h_norm]
    exact (mul_le_mul_of_nonneg_left (hg_le w) (inv_nonneg.mpr (norm_nonneg _))).trans
      (by rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)])
  choose s a y hy using h_approx
  let N : Submonoid (K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K)) :=
    { carrier := {p | ∃ T : Module.End K (ι → K),
        (∀ (g : ι → K) (r : ℝ), (∀ x : ι, ‖g x‖ ≤ r) → ∀ x : ι, ‖T g x‖ ≤ r) ∧
        T f = p.fst • f ∧ ∀ i, T (y i.fst i.snd) = p.snd i • y i.fst i.snd}
      mul_mem' := by
        rintro p p' ⟨T, hT_le, hT_f, hT_y⟩ ⟨T', hT'_le, hT'_f, hT'_y⟩
        exact ⟨T' * T, fun g r hg x ↦ hT'_le _ _ (hT_le g r hg) x,
          by simp [hT_f, hT'_f, mul_smul], fun i ↦ by simp [hT_y, hT'_y, mul_smul]⟩
      one_mem' := ⟨1, fun _ _ hg x ↦ hg x, by simp, fun _ ↦ by simp⟩ }
  have h_dist (η : Set.Ioi (0 : ℝ)) :
      ∀ p ∈ N, dist p.fst (∑ j, a η j * (y η j).val z * p.snd ⟨η, j⟩) ≤ η := by
    rintro p ⟨T, hT, hTf, hTy⟩
    have h_bound : ‖T ((f z)⁻¹ • f - ∑ j, a η j • (y η j).val) z‖ ≤ η := hT _ _ (hy η) z
    have h_eval : T ((f z)⁻¹ • f - ∑ j, a η j • (y η j).val) z =
        p.fst - ∑ j, a η j * (y η j).val z * p.snd ⟨η, j⟩ := by
      simp only [map_sub, map_smul, map_sum, hTf, hTy ⟨η, _⟩, Pi.sub_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      rw [mul_left_comm, inv_mul_cancel₀ hz, mul_one]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (p.snd ⟨η, j⟩), ← mul_assoc]
    rwa [h_eval, ← dist_eq_norm] at h_bound
  refine ⟨s, fun η j ↦ a η j * (y η j).val z, N.topologicalClosure,
    ⟨isClosed_closure, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩, fun i ↦ y i.fst i.snd,
    fun _ hp ↦ subset_closure hp⟩
  filter_upwards [eventually_lt_atBot (⟨ε, hε⟩ : Set.Ioi (0 : ℝ))] with η hη p
  exact (le_on_closure (h_dist η) (by fun_prop) (by fun_prop) p.prop).trans_lt hη

end TauCeti
