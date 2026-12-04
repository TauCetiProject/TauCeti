/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Limits of Hodge–Tate jumps under uniform trace readouts

When a scalar invariant is uniformly read out from trace functionals by ultrametric combinations
with coefficients of norm at most `1` and a uniform factor `t`, uniform convergence of weighted
traces forces convergence of the weighted invariants:

* `TendstoUniformly.tendsto_sum_mul_of_isUltrametricDist`: general ultrametric readout limit
  across an isometric ring homomorphism `γ : K →+* E` into an ultrametric seminormed ring `E`.
* `PadicComplex.tendsto_hodgeTateJump_of_cyclotomic_twist`: specialization to `hodgeTateJump` via
  `hodgeTateJump_twist_of_cyclotomic`.
* `PadicComplex.rel_hodgeTateJump_of_cyclotomic_twist`: transfer of multiset relations `(R', R₀)`
  on Hodge–Tate jumps across a family of embeddings `γ : α → (K →+* ℂ_[p])`.
* `PadicComplex.hasHodgeTateJumps_of_tendsto_hodgeTateJump`: constancy of `HasHodgeTateJumps`
  along weighted limits with weights summing to `1`.

## References

* L. Berger, *Limites de représentations cristallines*, Compositio Math. 140 (2004), 1473–1498;
  T. Liu, *Torsion p-adic Galois representations and a conjecture of Fontaine*, Ann. Sci. ENS 40
  (2007), 633–674; P. Wake and C. Wang-Erickson, *Deformation conditions for pseudorepresentations*,
  Forum Math. Sigma 7 (2019).
* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Limit/TraceLimit.lean`
  (`New.GaloisRep.IsTraceLimit.tendsto_jump`, `New.GaloisRep.IsTraceLimit.jumpsRelAt`).
-/

public section

open Filter Topology

/-- If `c` and `c_approx η i` are read out along an isometric ring homomorphism `γ : K →+* E` into
an ultrametric seminormed commutative ring `E` by `t * ∑ s, z η s * γ (tr (y η s))` with a uniform
factor `t : E` and `‖z η s‖ ≤ 1`, then uniform convergence `∑ i, a η i * tr_approx η i → tr` along
`F` implies `∑ i, a η i * c_approx η i → c` along `F`. -/
theorem TendstoUniformly.tendsto_sum_mul_of_isUltrametricDist
    {K E A I : Type*} [SeminormedCommRing K] [SeminormedCommRing E] [IsUltrametricDist E]
    {ι S : I → Type*} [∀ η, Fintype (ι η)] [∀ η, Fintype (S η)]
    {F : Filter I} {γ : K →+* E} (hγ : ∀ x : K, ‖γ x‖ = ‖x‖)
    {a : (η : I) → ι η → K} {tr : A → K} {tr_approx : (η : I) → ι η → A → K}
    (h_conv : TendstoUniformly (fun η y ↦ ∑ i : ι η, a η i * tr_approx η i y) tr F)
    {c : K} {c_approx : (η : I) → ι η → K}
    (t : E) (y : (η : I) → S η → A) (z : (η : I) → S η → E)
    (hz : ∀ᶠ η in F, ∀ s : S η, ‖z η s‖ ≤ 1)
    (hc : ∀ᶠ η in F, γ c = t * ∑ s : S η, z η s * γ (tr (y η s)))
    (hc_approx : ∀ᶠ η in F, ∀ i : ι η,
      γ (c_approx η i) = t * ∑ s : S η, z η s * γ (tr_approx η i (y η s))) :
    Tendsto (fun η : I ↦ ∑ i : ι η, a η i * c_approx η i) F (nhds c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε ‖t‖
  filter_upwards [Metric.tendstoUniformly_iff.mp h_conv δ hδ, hz, hc, hc_approx]
    with η hη hζη hcη hc_approxη
  have hdiff : dist (∑ i : ι η, a η i * c_approx η i) c =
      ‖t * ∑ s : S η, z η s * γ (tr (y η s) - ∑ i : ι η, a η i * tr_approx η i (y η s))‖ := by
    rw [dist_eq_norm', ← hγ, map_sub, map_sum, hcη]
    congr 1
    simp only [map_mul, hc_approxη, Finset.mul_sum, map_sub, map_sum, mul_sub, ← mul_assoc,
      mul_left_comm (γ (a η _)) t]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  refine (norm_mul_le t _).trans_lt ((mul_le_mul_of_nonneg_left
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun s _ ↦ ?_)
    (norm_nonneg t)).trans_lt hδε)
  refine (norm_mul_le (z η s) _).trans ?_
  rw [hγ, ← dist_eq_norm]
  exact (mul_le_mul (hζη s) (hη (y η s)).le dist_nonneg zero_le_one).trans_eq (one_mul δ)

namespace PadicComplex

section CyclotomicTwistLimit

variable {p : ℕ} [Fact p.Prime] {Γ K A I V : Type*} [Monoid Γ] [SeminormedCommRing K]
  [AddCommMonoid V] [Module K V] {ι : I → Type*} [∀ η, Fintype (ι η)]
  {W : (η : I) → ι η → Type*} [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module K (W η i)]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {F : Filter I}
  {r r' : Representation K Γ V} {ρ ρ' : (η : I) → (i : ι η) → Representation K Γ (W η i)}
  {a : (η : I) → ι η → K} {tr : A → K} {tr_approx : (η : I) → ι η → A → K}

/-- Weighted Hodge–Tate jumps converge along `F` when cyclotomic twists `r'` and `ρ' η i` (by a
scalar `b : Γ → K` matching `twist c` near `1`) have their shifted jumps at `w - c` uniformly read
out along an isometric `γ : K →+* ℂ_[p]` from uniformly convergent weighted traces. -/
theorem tendsto_hodgeTateJump_of_cyclotomic_twist {S : I → Type*} [∀ η, Fintype (S η)]
    {γ : K →+* ℂ_[p]} (hγ : ∀ x : K, ‖γ x‖ = ‖x‖) (b : Γ → K) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (b g) = twist c (j g).toRingEquiv)
    (h_twist_r : ∀ x : V, ∀ᶠ g in comap j (𝓝 1), r' g x = b g • r g x)
    (h_twist_ρ : ∀ η i (x : W η i), ∀ᶠ g in comap j (𝓝 1), ρ' η i g x = b g • ρ η i g x)
    (h_conv : TendstoUniformly (fun η y ↦ ∑ i : ι η, a η i * tr_approx η i y) tr F)
    (w : ℤ) (t : ℂ_[p]) (y : (η : I) → S η → A) (z : (η : I) → S η → ℂ_[p])
    (hz : ∀ᶠ η in F, ∀ s : S η, ‖z η s‖ ≤ 1)
    (hc : ∀ᶠ η in F,
      (hodgeTateJump j r' γ (w - c) : ℂ_[p]) = t * ∑ s : S η, z η s * γ (tr (y η s)))
    (hc_approx : ∀ᶠ η in F, ∀ i : ι η,
      (hodgeTateJump j (ρ' η i) γ (w - c) : ℂ_[p]) =
        t * ∑ s : S η, z η s * γ (tr_approx η i (y η s))) :
    Tendsto (fun η : I ↦ ∑ i : ι η, a η i * (hodgeTateJump j (ρ η i) γ w : K)) F
      (nhds (hodgeTateJump j r γ w : K)) := by
  have hr_eq := hodgeTateJump_twist_of_cyclotomic b c h_char h_twist_r w
  have hρ_eq := fun η i ↦ hodgeTateJump_twist_of_cyclotomic b c h_char (h_twist_ρ η i) w
  exact h_conv.tendsto_sum_mul_of_isUltrametricDist hγ t y z hz
    (hc.mono fun η hη ↦ by simpa only [hr_eq, map_natCast] using hη)
    (hc_approx.mono fun η hη i ↦ by simpa only [hρ_eq η i, map_natCast] using hη i)

/-- Relation transfer for Hodge–Tate jumps across embeddings `γ : α → (K →+* ℂ_[p])`: if the jumps
of each `ρ η i` are `R'`-related to `J' η i`, the cyclotomic-twisted jumps admit uniform trace
readouts, and `(R', R₀)` passes to weighted limits along `F`, then the jumps of `r` are
`R₀`-related to `J`. -/
theorem rel_hodgeTateJump_of_cyclotomic_twist {α : Type*} {γ : α → (K →+* ℂ_[p])}
    (hγ : ∀ τ (x : K), ‖γ τ x‖ = ‖x‖) (b : Γ → K) (c : ℤ)
    (h_char : ∀ τ, ∀ᶠ g in comap j (𝓝 1), γ τ (b g) = twist c (j g).toRingEquiv)
    (h_twist_r : ∀ x : V, ∀ᶠ g in comap j (𝓝 1), r' g x = b g • r g x)
    (h_twist_ρ : ∀ η i (x : W η i), ∀ᶠ g in comap j (𝓝 1), ρ' η i g x = b g • ρ η i g x)
    (h_conv : TendstoUniformly (fun η y ↦ ∑ i : ι η, a η i * tr_approx η i y) tr F)
    {S : α → ℤ → I → Type*} [∀ τ u η, Fintype (S τ u η)]
    (t : α → ℤ → ℂ_[p]) (y : ∀ τ u (η : I), S τ u η → A) (z : ∀ τ u (η : I), S τ u η → ℂ_[p])
    (hz : ∀ τ u, ∀ᶠ η in F, ∀ s : S τ u η, ‖z τ u η s‖ ≤ 1)
    (hc : ∀ τ u, ∀ᶠ η in F, (hodgeTateJump j r' (γ τ) (u - c) : ℂ_[p]) =
      t τ u * ∑ s : S τ u η, z τ u η s * γ τ (tr (y τ u η s)))
    (hc_approx : ∀ τ u, ∀ᶠ η in F, ∀ i : ι η, (hodgeTateJump j (ρ' η i) (γ τ) (u - c) : ℂ_[p]) =
      t τ u * ∑ s : S τ u η, z τ u η s * γ τ (tr_approx η i (y τ u η s)))
    {R₀ R' : ℕ → ℕ → Prop} {J : α → Multiset ℤ} {J' : (η : I) → ι η → α → Multiset ℤ}
    (h_jump : ∀ η i τ u, R' ((J' η i τ).count u) (hodgeTateJump j (ρ η i) (γ τ) u))
    (h_rel : ∀ (τ : α) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ η i, R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * (x η i : K)) F (nhds (n : K)) →
      R₀ ((J τ).count u) n) :
    ∀ τ u, R₀ ((J τ).count u) (hodgeTateJump j r (γ τ) u) :=
  fun τ u ↦ h_rel τ u _ _ (fun η i ↦ h_jump η i τ u)
    (tendsto_hodgeTateJump_of_cyclotomic_twist (hγ τ) b c (h_char τ) h_twist_r h_twist_ρ h_conv
      u (t τ u) (y τ u) (z τ u) (hz τ u) (hc τ u) (hc_approx τ u))

end CyclotomicTwistLimit

/-- If every `ρ η i` has Hodge–Tate jump multiset `J`, the weights `∑ i, a η i` converge to `1`
along a nontrivial filter `F`, and weighted jumps converge to those of `r` in a Hausdorff
characteristic-zero topological semiring `K`, then `r` has Hodge–Tate jump multiset `J`. -/
theorem hasHodgeTateJumps_of_tendsto_hodgeTateJump
    {p : ℕ} [Fact p.Prime] {Γ K I V : Type*} [Monoid Γ]
    [CommSemiring K] [TopologicalSpace K] [T2Space K] [ContinuousMul K] [CharZero K]
    [AddCommMonoid V] [Module K V] {ι : I → Type*} [∀ η, Fintype (ι η)]
    {W : (η : I) → ι η → Type*} [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module K (W η i)]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {F : Filter I} [F.NeBot] {γ : K →+* ℂ_[p]}
    {r : Representation K Γ V} {ρ : (η : I) → (i : ι η) → Representation K Γ (W η i)}
    {a : (η : I) → ι η → K} {J : Multiset ℤ} (hJ : ∀ η i, HasHodgeTateJumps j (ρ η i) γ J)
    (ha : Tendsto (fun η : I ↦ ∑ i : ι η, a η i) F (nhds (1 : K)))
    (h_tendsto : ∀ w : ℤ,
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * (hodgeTateJump j (ρ η i) γ w : K)) F
        (nhds (hodgeTateJump j r γ w : K))) :
    HasHodgeTateJumps j r γ J := by
  rw [hasHodgeTateJumps_iff]
  intro w
  have h_const : Tendsto (fun η : I ↦ ∑ i : ι η, a η i * (hodgeTateJump j (ρ η i) γ w : K)) F
      (nhds (J.count w : K)) := by
    have h1 : (fun η : I ↦ ∑ i : ι η, a η i * (hodgeTateJump j (ρ η i) γ w : K)) =
        fun η : I ↦ (∑ i : ι η, a η i) * (J.count w : K) := by
      funext η
      simp_rw [(hasHodgeTateJumps_iff (j := j) (ρ := ρ η _) (γ := γ) (J := J)).mp (hJ η _) w,
        ← Finset.sum_mul]
    rw [h1]
    simpa only [one_mul] using ha.mul_const (J.count w : K)
  exact Nat.cast_injective (tendsto_nhds_unique (h_tendsto w) h_const)

end PadicComplex
