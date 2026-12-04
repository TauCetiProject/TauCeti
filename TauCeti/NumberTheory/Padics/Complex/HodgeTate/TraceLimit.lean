/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Hodge–Tate jump bounds, twists, and uniform trace limits

Local Hodge–Tate jump results for uniform limits of trace combinations: character-twisted
monoid-algebra homomorphisms (`twistMonoidAlgebraHom`), uniform finiteness of jumps across all
`γ : K →ₐ[O] ℂ_[p]` via a lattice quotient (`finite_setOf_exists_hodgeTateJump_ne_zero`), shifting
jumps into `[0, 2d]` by a common cyclotomic twist (`hodgeTateJump_mem_Icc_of_cyclotomic_twist`,
`exists_common_hodgeTateJump_bound`), and passage of jump multiplicities and jump relations to
uniform trace limits (`tendsto_of_uniform_trace_sum_formula`, `jumpsRel_of_tendsto_hodgeTateJump`).

## References
* L. Berger, *Limites de représentations cristallines*, Compositio Math. **140** (2004), 1473–1498.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Limit/TraceLimit.lean` (`tateTwistHom`, `viaGroupRing_tateTwistHom`,
  `finite_setOf_jump_ne_zero`, `isCrystallineUpTo_tateTwistHom`, `tendsto_jump`, `jumpsRelAt`).
-/

public section
open Filter Topology
namespace PadicComplex

section TwistMonoidAlgebra
variable {Γ G O : Type*} [Monoid Γ] [Monoid G] [CommSemiring O]

/-- Twisting `ι : Γ →* G` by `χ : Γ →* O` gives `g ↦ χ g • [ι g]` into `MonoidAlgebra O G`. -/
noncomputable def twistMonoidAlgebraHom (ι : Γ →* G) (χ : Γ →* O) : Γ →* MonoidAlgebra O G where
  toFun g := MonoidAlgebra.single (ι g) (χ g)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' g₁ g₂ := by simp [MonoidAlgebra.single_mul_single]

@[simp]
theorem twistMonoidAlgebraHom_apply (ι : Γ →* G) (χ : Γ →* O) (g : Γ) :
    twistMonoidAlgebraHom ι χ g = MonoidAlgebra.single (ι g) (χ g) := by rfl

/-- The `O`-algebra lift of `ρ : G →* A` on `twistMonoidAlgebraHom ι χ g` is `χ g • ρ (ι g)`. -/
theorem lift_twistMonoidAlgebraHom {A : Type*} [Semiring A] [Algebra O A]
    (ι : Γ →* G) (χ : Γ →* O) (ρ : G →* A) (g : Γ) :
    MonoidAlgebra.lift O A G ρ (twistMonoidAlgebraHom ι χ g) = χ g • ρ (ι g) := by
  simp [twistMonoidAlgebraHom, MonoidAlgebra.lift_single, Algebra.smul_def]
end TwistMonoidAlgebra
section UniformJumpBounds
variable {p : ℕ} [Fact p.Prime] {Γ O K L V : Type*} [Monoid Γ] [CommSemiring O] [CommSemiring K]
  [Algebra O K] [AddCommMonoid L] [Module O L] [AddCommMonoid V] [Module O V] [Module K V]
  [IsScalarTower O K V] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- If every vector of `V` lies in the image of an eventually equivariant `O`-linear map from a
finite-rank lattice `ρL`, then `hodgeTateJump j ρL γ₀ k = 0` forces `hodgeTateJump j ρ γ k = 0`. -/
theorem hodgeTateJump_eq_zero_of_lattice_factor {γ₀ : O →+* ℂ_[p]} {γ : K →+* ℂ_[p]}
    [RingHomCompTriple (algebraMap O K) γ γ₀] {ρL : Representation O Γ L}
    {ρ : Representation K Γ V} (hj : Set.range j ∈ 𝓝 1) [Module.Finite ℂ_[p] (L →ₛₗ[γ₀] ℂ_[p])]
    (hfac : ∀ v : V, ∃ u : L →ₗ[O] V,
      (∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)) ∧ v ∈ Set.range u)
    {k : ℤ} (hk : hodgeTateJump j ρL γ₀ k = 0) : hodgeTateJump j ρ γ k = 0 := by
  have : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρL γ₀ k) := finite_hodgeTateMaps hj k
  have hbotL : hodgeTateMaps j ρL γ₀ k = ⊥ := (hodgeTateJump_eq_zero_iff k).mp hk
  have hbotV : hodgeTateMaps j ρ γ k = ⊥ := eq_bot_iff.mpr fun f hf ↦ LinearMap.ext fun v ↦ by
    obtain ⟨u, hu_eq, y, rfl⟩ := hfac v
    let uₛ : L →ₛₗ[algebraMap O K] V :=
      { toFun := u, map_add' := u.map_add, map_smul' := fun r x ↦ by simp [algebraMap_smul] }
    have hpull : (hodgeTateMaps.pull k uₛ hu_eq ⟨f, hf⟩).val = 0 :=
      (Submodule.mem_bot (PadicAlgCl p)).mp <|
        hbotL ▸ (hodgeTateMaps.pull k uₛ hu_eq ⟨f, hf⟩).property
    simpa [uₛ] using LinearMap.congr_fun hpull y
  rw [hodgeTateJump_def, hbotV, finrank_bot]

/-- Under lattice factorization, the jumps of `ρ` across all `γ : K →ₐ[O] ℂ_[p]` are finite. -/
theorem finite_setOf_exists_hodgeTateJump_ne_zero [Algebra O ℂ_[p]] {ρL : Representation O Γ L}
    {ρ : Representation K Γ V} (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (L →ₛₗ[algebraMap O ℂ_[p]] ℂ_[p])]
    (hfac : ∀ v : V, ∃ u : L →ₗ[O] V,
      (∀ y : L, ∀ᶠ g in comap j (𝓝 1), u (ρL g y) = ρ g (u y)) ∧ v ∈ Set.range u) :
    {k : ℤ | ∃ γ : K →ₐ[O] ℂ_[p], hodgeTateJump j ρ γ.toRingHom k ≠ 0}.Finite := by
  refine (finite_support_hodgeTateJump (ρ := ρL) (γ := algebraMap O ℂ_[p]) hj).subset ?_
  rintro k ⟨γ, hk⟩
  have : RingHomCompTriple (algebraMap O K) γ.toRingHom (algebraMap O ℂ_[p]) :=
    ⟨γ.comp_algebraMap_of_tower O⟩
  exact fun h0 ↦ hk (hodgeTateJump_eq_zero_of_lattice_factor hj hfac h0)
end UniformJumpBounds
section TwistRangeAndCommonBound
variable {p : ℕ} [Fact p.Prime] {Γ K V : Type*} [Monoid Γ] [CommSemiring K] [AddCommMonoid V]
  [Module K V] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- Twisting `ρ` by `χ ^ (-d)` shifts every Hodge–Tate jump with `k.natAbs ≤ d` into `[0, 2d]`. -/
theorem hodgeTateJump_mem_Icc_of_cyclotomic_twist {ρ ρ' : Representation K Γ V} {γ : K →+* ℂ_[p]}
    {d : ℕ} (a : Γ → K) (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist (-d : ℤ) (j g).toRingEquiv)
    (h_twist : ∀ x : V, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x)
    (h_bound : ∀ k : ℤ, hodgeTateJump j ρ γ k ≠ 0 → k.natAbs ≤ d)
    {k : ℤ} (hk : hodgeTateJump j ρ' γ k ≠ 0) : 0 ≤ k ∧ k ≤ 2 * (d : ℤ) := by
  have h := hodgeTateJump_twist_of_cyclotomic (j := j) (ρ := ρ) (ρ' := ρ') (γ := γ)
    a (-d : ℤ) h_char h_twist (k - d)
  rw [sub_neg_eq_add, sub_add_cancel] at h
  have habs := h_bound (k - d) (h ▸ hk); omega

/-- A limit `r` with finitely many jumps across `K →ₐ[O] ℂ_[p]` and a family `ρ η i` that is
either finite or uniformly jump-bounded admit a common bound `d : ℕ` on `k.natAbs`. -/
theorem exists_common_hodgeTateJump_bound {O I : Type*} {ι : I → Type*}
    {W : (η : I) → ι η → Type*} [CommSemiring O] [Algebra O K] [Algebra O ℂ_[p]]
    [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module K (W η i)] [∀ η, Finite (ι η)]
    {r : Representation K Γ V} {ρ : (η : I) → (i : ι η) → Representation K Γ (W η i)}
    (hr : {k : ℤ | ∃ γ : K →ₐ[O] ℂ_[p], hodgeTateJump j r γ.toRingHom k ≠ 0}.Finite)
    (hρ : (Finite I ∧ ∀ η i,
        {k : ℤ | ∃ γ : K →ₐ[O] ℂ_[p], hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite) ∨
      ∃ S : Set ℤ, S.Finite ∧ ∀ η i (γ : K →ₐ[O] ℂ_[p]) (k : ℤ),
        hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0 → k ∈ S) :
    ∃ d : ℕ, (∀ (γ : K →ₐ[O] ℂ_[p]) (k : ℤ), hodgeTateJump j r γ.toRingHom k ≠ 0 → k.natAbs ≤ d) ∧
      (∀ η i (γ : K →ₐ[O] ℂ_[p]) (k : ℤ),
        hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0 → k.natAbs ≤ d) := by
  have hfin : {k : ℤ | ∃ (η : I) (i : ι η) (γ : K →ₐ[O] ℂ_[p]),
      hodgeTateJump j (ρ η i) γ.toRingHom k ≠ 0}.Finite := by
    rcases hρ with ⟨_, hfin⟩ | ⟨S, hS, hsub⟩
    · simpa [Set.iUnion_ofPred] using Set.finite_iUnion fun η ↦ Set.finite_iUnion fun i ↦ hfin η i
    · exact hS.subset fun k ⟨η, i, γ, hk⟩ ↦ hsub η i γ k hk
  obtain ⟨d, hd⟩ := ((hr.union hfin).image Int.natAbs).bddAbove
  exact ⟨d, fun γ k hk ↦ hd ⟨k, Or.inl ⟨γ, hk⟩, rfl⟩,
    fun η i γ k hk ↦ hd ⟨k, Or.inr ⟨η, i, γ, hk⟩, rfl⟩⟩
end TwistRangeAndCommonBound
section JumpTraceLimit
/-- Uniform trace convergence on `Y` plus a uniform bounded-denominator trace-sum formula in an
ultrametric normed ring `L` via an isometric `γ : K →+* L` implies `∑ a θ i * μ_ρ θ i → μ_r`. -/
theorem tendsto_of_uniform_trace_sum_formula {K L I Y : Type*} {ι S : I → Type*}
    [NormedCommRing K] [NormedCommRing L] [IsUltrametricDist L]
    [∀ θ, Fintype (ι θ)] [∀ θ, Fintype (S θ)] {F : Filter I} {γ : K →+* L}
    (hγ : ∀ x : K, ‖γ x‖ = ‖x‖) {a : (θ : I) → ι θ → K} {tr_r : Y → K}
    {tr_ρ : (θ : I) → ι θ → Y → K} {μ_r : K} {μ_ρ : (θ : I) → ι θ → K}
    (h_unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ θ in F, ∀ y : Y, ‖tr_r y - ∑ i : ι θ, a θ i * tr_ρ θ i y‖ ≤ ε)
    (t : L) (y : (θ : I) → S θ → Y) (z : (θ : I) → S θ → L) (hz : ∀ θ s, ‖z θ s‖ ≤ 1)
    (h_r : ∀ θ, γ μ_r = t * ∑ s : S θ, z θ s * γ (tr_r (y θ s)))
    (h_ρ : ∀ θ i, γ (μ_ρ θ i) = t * ∑ s : S θ, z θ s * γ (tr_ρ θ i (y θ s))) :
    Tendsto (fun θ : I ↦ ∑ i : ι θ, a θ i * μ_ρ θ i) F (nhds μ_r) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set δ : ℝ := ε / (‖t‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδε : ‖t‖ * δ < ε := by
    have hne : ‖t‖ + 1 ≠ 0 := by positivity
    simpa [δ, mul_div_cancel₀ _ hne] using mul_lt_mul_of_pos_right (lt_add_one ‖t‖) hδ
  filter_upwards [h_unif δ hδ] with θ hθ
  have h_eq : γ (μ_r - ∑ i : ι θ, a θ i * μ_ρ θ i) =
      t * ∑ s : S θ, z θ s * γ (tr_r (y θ s) - ∑ i : ι θ, a θ i * tr_ρ θ i (y θ s)) := by
    simp only [map_sub, map_sum, map_mul, h_r θ, h_ρ θ, Finset.mul_sum, mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [dist_eq_norm, norm_sub_rev, ← hγ, h_eq]
  refine (norm_mul_le t _).trans_lt <| (mul_le_mul_of_nonneg_left
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun s _ ↦ (norm_mul_le _ _).trans
      ((mul_le_mul (hz θ s) ((hγ _).trans_le (hθ (y θ s))) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul δ))) (norm_nonneg t)).trans_lt hδε

/-- Passage of jump relations `R`, `R'` on multisets `J`, `J' θ i` to a trace limit `r`. -/
theorem jumpsRel_of_tendsto_hodgeTateJump {p : ℕ} [Fact p.Prime] {Γ K I V : Type*} {ι : I → Type*}
    {W : (θ : I) → ι θ → Type*} [Monoid Γ] [CommSemiring K] [TopologicalSpace K]
    [AddCommMonoid V] [Module K V] [∀ θ i, AddCommMonoid (W θ i)] [∀ θ i, Module K (W θ i)]
    [∀ θ, Fintype (ι θ)] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {F : Filter I}
    {γ : K →+* ℂ_[p]} {a : (θ : I) → ι θ → K} {r : Representation K Γ V}
    {ρ : (θ : I) → (i : ι θ) → Representation K Γ (W θ i)}
    {R R' : ℕ → ℕ → Prop} {J : Multiset ℤ} {J' : (θ : I) → ι θ → Multiset ℤ}
    (h_jump : ∀ θ i u, R' ((J' θ i).count u) (hodgeTateJump j (ρ θ i) γ u))
    (h_tendsto : ∀ u : ℤ, Tendsto (fun θ ↦ ∑ i : ι θ, a θ i * (hodgeTateJump j (ρ θ i) γ u : K))
      F (nhds (hodgeTateJump j r γ u : K)))
    (h_rel : ∀ (u : ℤ) (x : (θ : I) → ι θ → ℕ) (n : ℕ), (∀ θ i, R' ((J' θ i).count u) (x θ i)) →
      Tendsto (fun θ ↦ ∑ i : ι θ, a θ i * (x θ i : K)) F (nhds (n : K)) → R (J.count u) n)
    (u : ℤ) : R (J.count u) (hodgeTateJump j r γ u) :=
  h_rel u (fun θ i ↦ hodgeTateJump j (ρ θ i) γ u) (hodgeTateJump j r γ u)
    (fun θ i ↦ h_jump θ i u) (h_tendsto u)
end JumpTraceLimit
end PadicComplex
