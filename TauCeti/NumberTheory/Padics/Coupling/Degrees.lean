/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Data.Finsupp.Order

/-!
# Selected multidegrees and degree allocation for theta couplings

A coupling monomial consumes `q` degrees at its source and one degree at its partner.
The multiplicities determine a source multidegree `couplingSourceDegree` and a partner
multidegree `couplingPartnerDegree`. The sharp coefficient uses `couplingPairDegree` to
place them in two separate copies of the variables. Identifying those copies adds the
two multidegrees, giving the total cost used in the allocation bounds below.

When the couplings form a matching with disjoint source and partner sets, the available
multidegree bounds each multiplicity independently. For a near pair of long places both
available degrees lie between `b` and `2b`, so the source alone limits the multiplicity
of a coupling with exponent `q = p^e ≥ 2`.

The three selected multidegrees generalize `New.powerDegree`, `New.partnerDegree` and
`New.pairExponent` in `grh/src/New/Derivatives/Sharpness/Couplings.lean` of lsernau/grh-lean
at `72fead1` to arbitrary source and partner maps and natural number weights.

The near-pair allocation is from `New.Data.powerDegree_add_partnerDegree_le_of_isNearPair` in
`grh/src/New/Derivatives/Sharpness/Cases.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

namespace TauCeti

section Selected

open Finsupp Function

variable {ι σ : Type*} [Fintype ι]

/-- The multidegree spent at the sources of the couplings. Each occurrence of coupling
`i` contributes `q i` at its source, with `q i = p ^ e i` for a selected exponent `e i`. -/
noncomputable def couplingSourceDegree (src : ι → σ) (q j : ι → ℕ) : σ →₀ ℕ :=
  ∑ i, j i • single (src i) (q i)

/-- Expand the source multidegree as a sum of pure powers with multiplicities. -/
theorem couplingSourceDegree_def (src : ι → σ) (q j : ι → ℕ) :
    couplingSourceDegree src q j = ∑ i, j i • single (src i) (q i) := by
  rfl

/-- The multidegree spent at the partners. Each occurrence of coupling `i` contributes
one at its partner `dst i`. -/
noncomputable def couplingPartnerDegree (dst : ι → σ) (j : ι → ℕ) : σ →₀ ℕ :=
  ∑ i, j i • single (dst i) 1

/-- Expand the partner multidegree as a sum of coordinate vectors with multiplicities. -/
theorem couplingPartnerDegree_def (dst : ι → σ) (j : ι → ℕ) :
    couplingPartnerDegree dst j = ∑ i, j i • single (dst i) 1 := by
  rfl

/-- The selected two-copy multidegree puts the sources in copy zero and the partners
in copy one, even when a variable occurs both as a source and as a partner. -/
noncomputable def couplingPairDegree (src dst : ι → σ) (q j : ι → ℕ) : (σ × Fin 2) →₀ ℕ :=
  (couplingSourceDegree src q j).embDomain (Embedding.sectL σ (0 : Fin 2)) +
    (couplingPartnerDegree dst j).embDomain (Embedding.sectL σ 1)

/-- Split the two-copy multidegree into the embeddings of its two blocks. -/
theorem couplingPairDegree_def (src dst : ι → σ) (q j : ι → ℕ) :
    couplingPairDegree src dst q j =
      (couplingSourceDegree src q j).embDomain (Embedding.sectL σ (0 : Fin 2)) +
        (couplingPartnerDegree dst j).embDomain (Embedding.sectL σ 1) := by
  rfl

/-- In one copy of the variables the selected degrees add to the sum of the individual
coupling costs, as in the disjoint allocation bounds. -/
theorem couplingSourceDegree_add_couplingPartnerDegree (src dst : ι → σ) (q j : ι → ℕ) :
    couplingSourceDegree src q j + couplingPartnerDegree dst j =
      ∑ i, (single (src i) (q i * j i) + single (dst i) (j i)) := by
  simp only [couplingSourceDegree_def, couplingPartnerDegree_def, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finset.sum_add_distrib, mul_comm]

/-- The two copies of `couplingPairDegree` add up, in one copy of the variables, to the source
degree plus the partner degree. -/
theorem mapDomain_fst_couplingPairDegree (src dst : ι → σ) (q j : ι → ℕ) :
    (couplingPairDegree src dst q j).mapDomain Prod.fst =
      couplingSourceDegree src q j + couplingPartnerDegree dst j := by
  rw [couplingPairDegree_def, mapDomain_add, embDomain_eq_mapDomain, embDomain_eq_mapDomain,
    ← mapDomain_comp, ← mapDomain_comp]
  have h (k : Fin 2) : Prod.fst ∘ (Embedding.sectL σ k : σ → σ × Fin 2) = id :=
    funext fun _ ↦ by simp [Embedding.sectL_apply]
  rw [h, h, mapDomain_id, mapDomain_id]

/-- The partner degree has total degree `∑ j i`. -/
@[simp]
theorem degree_couplingPartnerDegree (dst : ι → σ) (j : ι → ℕ) :
    (couplingPartnerDegree dst j).degree = ∑ i, j i := by
  simp [couplingPartnerDegree_def, map_sum, Finsupp.degree_single]

/-- The source degree has total degree `∑ j i q i`. -/
@[simp]
theorem degree_couplingSourceDegree (src : ι → σ) (q j : ι → ℕ) :
    (couplingSourceDegree src q j).degree = ∑ i, j i * q i := by
  simp [couplingSourceDegree_def, map_sum, Finsupp.degree_single]

/-- If every selected exponent is positive, the source degree of couplings of costs `p ^ e i` is
at least `p` times the total multiplicity. -/
theorem mul_sum_le_degree_couplingSourceDegree (src : ι → σ) {p : ℕ} {e : ι → ℕ}
    (he : ∀ i, e i ≠ 0) (j : ι → ℕ) :
    p * ∑ i, j i ≤ (couplingSourceDegree src (fun i ↦ p ^ e i) j).degree := by
  rw [degree_couplingSourceDegree, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (he i) p)

end Selected

/-- The value of the source plus partner degree of the couplings `z_τ ^ p * z_(pr τ)` of all
places, with multiplicities `j`, at `(τ, b)`: `p j τ + j (σ⁻¹ τ)` with `σ = pr`. -/
theorem couplingDegree_apply_of_bijective {Φ B : Type*} [Fintype Φ] [DecidableEq B]
    {pr : Φ → Φ} (hbij : Function.Bijective pr) (p : ℕ) (b : B) (j : Φ → ℕ) (x : Φ × B) :
    (couplingSourceDegree (fun i : (Finset.univ : Finset Φ) ↦ ((i : Φ), b)) (fun _ ↦ p ^ 1)
        (fun i ↦ j i) +
      couplingPartnerDegree (fun i : (Finset.univ : Finset Φ) ↦ (pr i, b)) (fun i ↦ j i)) x =
      if x.2 = b then p * j x.1 + j ((Equiv.ofBijective _ hbij).symm x.1) else 0 := by
  classical
  obtain ⟨τ, c⟩ := x
  have hσ (i : Φ) : τ = pr i ↔ i = (Equiv.ofBijective _ hbij).symm τ := by
    rw [eq_comm, Equiv.eq_symm_apply, Equiv.ofBijective_apply]
  by_cases hc : c = b
  · subst hc
    simp [couplingSourceDegree_def, couplingPartnerDegree_def, Finsupp.single_apply, hσ,
      Finset.sum_ite_eq', mul_comm]
  · simp [couplingSourceDegree_def, couplingPartnerDegree_def, hc]

/-- For disjoint couplings the total multidegree fits exactly when each multiplicity
fits both its source and its partner. The costs `q i` count degrees at the source. -/
theorem sum_couplingDegrees_le_iff {ι σ : Type*} [Fintype ι] (src dst : ι ↪ σ)
    (hdisj : Disjoint (Set.range src) (Set.range dst)) (q j : ι → ℕ) (l : σ →₀ ℕ) :
    (∑ i, (Finsupp.single (src i) (q i * j i) + Finsupp.single (dst i) (j i))) ≤ l ↔
      ∀ i, q i * j i ≤ l (src i) ∧ j i ≤ l (dst i) := by
  have hinj : (Sum.elim src dst).Injective :=
    src.injective.sumElim dst.injective fun i k h ↦
      Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨k, h.symm⟩
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib,
    Sum.forall, forall_and] using
    Finsupp.sum_single_le_iff_of_injective hinj (Sum.elim (fun i ↦ q i * j i) j)
      (l := l) (fun _ ↦ Nat.zero_le _)

/-- For disjoint near pairs, use each coupling `z_src^q * z_dst` as many times as
its source degree permits. The partner has room for all of those copies: the source
degree is at most `2b`, the partner degree at least `b`, and `q` is at least two. -/
theorem sum_couplingDegrees_le_of_bounds {ι σ : Type*} [Fintype ι] (src dst : ι ↪ σ)
    (hdisj : Disjoint (Set.range src) (Set.range dst)) (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (l : σ →₀ ℕ) {b : ℕ} (hsrc : ∀ i, l (src i) ≤ 2 * b) (hdst : ∀ i, b ≤ l (dst i)) :
    (∑ i, (Finsupp.single (src i) (q i * (l (src i) / q i)) +
      Finsupp.single (dst i) (l (src i) / q i))) ≤ l := by
  refine (sum_couplingDegrees_le_iff src dst hdisj _ _ l).2 fun i ↦ ⟨Nat.mul_div_le _ _, ?_⟩
  exact Nat.div_le_of_le_mul ((hsrc i).trans (Nat.mul_le_mul (hq i) (hdst i)))

end TauCeti
