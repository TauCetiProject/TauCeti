/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RepresentationTheory.Continuous.SemilinearRep.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Ultra.Pi
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.OrbitSum

/-!
# Finite-rank maps on extensions of semilinear representations

Let `K/ℚ_p` be finite and let a Banach representation `E` surject onto a
finite-dimensional semilinear `ℂ_p`-representation `W` with kernel `V`. For an equivariant
continuous linear map `η : E → ℂ_p` with `η(E) ≠ η(V)`, the image `η(E)` must be
infinite-dimensional over `ℚ_p`. The theorem
`TauCeti.PadicComplex.not_finiteDimensional_range_of_ne_map_ker` gives this step of
Fontaine's fundamental theorem for extensions of a line without a dimension bound on `V`.

In fact, for a compact operator `η`, the image of `V` is dense in the image of `E`.
For each `w ∈ W`, lift an integral multiple of `w` and sum its translates by a small
Frobenius element. An orbit sum of one on the scalars makes the projection close
to `w`. Compactness makes the image under `η` close to zero when the number of terms
is a large power of `p`.

## References

* J.-M. Fontaine, *Presque C_p-représentations*, Documenta Mathematica, Extra Volume
  Kato (2003), Théorème 4.1.
-/

public section

open Filter Topology Finset UniformSpace.Completion

namespace TauCeti.PadicComplex

variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]

/-- Arbitrarily near the identity of `G_K` there are elements all of whose powers stay
in the given neighbourhood and admit integral orbit sums of one of any positive length. -/
theorem exists_forall_pow_mem_and_sum_smul_eq_one {U : Set Gal(PadicAlgCl p/K)} (hU : U ∈ 𝓝 1) :
    ∃ σ : Gal(PadicAlgCl p/K), (∀ i : ℕ, σ ^ i ∈ U) ∧ ∀ n : ℕ, 0 < n →
      ∃ a : ℂ_[p], ‖a‖ ≤ 1 ∧ ∑ i ∈ range n, (σ ^ i) • a = 1 := by
  obtain ⟨L, hL, hLU⟩ := (krullTopology_mem_nhds_one_iff K (PadicAlgCl p) _).mp hU
  let M := L.restrictScalars ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := FiniteDimensional.trans ℚ_[p] K L
  obtain ⟨f, φ, hf, hφ, hF, -⟩ := M.exists_isFrob_and_fixingSubgroup_subset_closure
  let τ := M.fixingSubgroupEquiv ⟨φ, hφ⟩
  let σ := τ.restrictScalars K
  refine ⟨σ, fun i => hLU (L.fixingSubgroup.pow_mem (L.restrictScalars_mem_fixingSubgroup τ) i),
    fun n hn => ?_⟩
  obtain ⟨x, hx, -, hs⟩ := PadicAlgCl.exists_norm_le_one_sum_pow_apply_eq_one hf hF hn
  refine ⟨x, by rwa [norm_coe], ?_⟩
  have hpow (i : ℕ) : (σ ^ i) • (x : ℂ_[p]) = ((φ ^ i) x : ℂ_[p]) := by
    simp [algEquiv_smul_coe, σ, τ, AlgEquiv.coe_pow]
  simp_rw [hpow]
  -- The function underlying the completion ring homomorphism is the coercion.
  simpa only [map_sum, map_one] using! congrArg coeRingHom hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
  {ρ : Gal(PadicAlgCl p/K) → E → E} {η : E →L[ℚ_[p]] ℂ_[p]}

omit [FiniteDimensional ℚ_[p] K] in
private theorem eventually_norm_smul_sub_le (hc : IsCompactOperator η)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ : Gal(PadicAlgCl p/K) in 𝓝 1, ∀ y : E, ‖y‖ ≤ R → ‖σ • η y - η y‖ ≤ ε := by
  have h := hc.isCompact_closure_image_closedBall R
  have hnear : ∀ᶠ σ : Gal(PadicAlgCl p/K) in 𝓝 1, ∀ z ∈ closure (η '' Metric.closedBall 0 R),
      ‖σ • z - z‖ < ε := by
    refine h.eventually_forall_of_forall_eventually fun z _ => ?_
    have hcont : Continuous fun u : Gal(PadicAlgCl p/K) × ℂ_[p] => ‖u.1 • u.2 - u.2‖ := by fun_prop
    exact (hcont.tendsto (1, z)).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hnear] with σ hσ y hy
  exact (hσ (η y) (subset_closure ⟨y, by simpa using hy, rfl⟩)).le

private theorem exists_small_orbit_sum (hc : IsCompactOperator η)
    (hη : ∀ σ x, η (ρ σ x) = σ • η x) {R ε : ℝ} (hε : 0 < ε)
    {U : Set Gal(PadicAlgCl p/K)} (hU : U ∈ 𝓝 1) :
    ∃ (σ : Gal(PadicAlgCl p/K)) (n : ℕ) (a : ℂ_[p]), (∀ i : ℕ, σ ^ i ∈ U) ∧ ‖a‖ ≤ 1 ∧
      (∑ i ∈ range n, (σ ^ i) • a) = 1 ∧
      ∀ y : E, ‖y‖ ≤ R → ‖η (∑ i ∈ range n, ρ (σ ^ i) y)‖ ≤ ε := by
  obtain ⟨σ, hσ, hs⟩ := exists_forall_pow_mem_and_sum_smul_eq_one
    (inter_mem hU (eventually_norm_smul_sub_le (K := K) hc R hε))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one
    (p := p))).mul_const (‖η‖ * R)
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (by simpa using hε))).exists
  obtain ⟨a, ha, hsum⟩ := hs (p ^ k) (pow_pos hp.out.pos k)
  refine ⟨σ, p ^ k, a, fun i => (hσ i).1, ha, hsum, fun y hy => ?_⟩
  -- The translates are uniformly close to the constant family with sum p^k • η y.
  have hmain : ‖∑ _i ∈ range (p ^ k), η y‖ ≤ ε := by
    rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow, norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (η.le_opNorm_of_le hy)
      (by positivity)).trans hk.le
  rw [map_sum]
  apply IsUltrametricDist.norm_le_of_norm_sub_le hmain
  rw [← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun i _ => ?_
  rw [hη]
  exact (hσ i).2 y hy

variable [CompleteSpace E] {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
  [TopologicalSpace W] {ρW : SemilinearRep Gal(PadicAlgCl p/K) ℂ_[p] W} {q : E →+ W}

private theorem exists_approx_lift {D : Type*} [NormedAddCommGroup D] [IsUltrametricDist D]
    [NormedSpace ℂ_[p] D] [NormedSpace ℚ_[p] D] [CompleteSpace D]
    (b : W ≃ₗ[ℂ_[p]] D) (hb : Continuous b) (π : E →L[ℚ_[p]] D)
    (hπ : ∀ y, π y = b (q y)) (hsurj : Function.Surjective π)
    (heq : ∀ σ y, q (ρ σ y) = ρW.act σ (q y))
    (hc : IsCompactOperator η) (hη : ∀ σ y, η (ρ σ y) = σ • η y)
    (x : E) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ z : E, ‖η z‖ ≤ ε ∧ ‖π z - π x‖ ≤ δ := by
  obtain ⟨C, hC, hlift⟩ := π.exists_preimage_norm_le hsurj
  have hnear : ∀ᶠ σ in 𝓝 (1 : Gal(PadicAlgCl p/K)), ‖b (ρW.act σ (q x)) - π x‖ ≤ δ := by
    have ht := ((hb.comp (ρW.continuous_orbit (q x))).sub
      (continuous_const (y := π x))).norm.tendsto 1
    exact (ht.eventually (gt_mem_nhds (by simpa [hπ, ρW.act_one_apply] using hδ))).mono
      fun _ h => h.le
  obtain ⟨σ, n, a, hσ, ha, hsum, hsmall⟩ :=
    exists_small_orbit_sum hc hη (R := C * ‖π x‖) hε hnear
  obtain ⟨y, hy, hy'⟩ := hlift (a • π x)
  have hqy : q y = a • q x := b.injective (by rw [map_smul, ← hπ, ← hπ, hy])
  rw [norm_smul] at hy'
  refine ⟨∑ i ∈ range n, ρ (σ ^ i) y, hsmall y (hy'.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ha) hC.le)), ?_⟩
  -- Replace each translate of q x by q x, with error at most δ per term.
  have hsum' : (∑ i ∈ range n, ((σ ^ i) • a) • π x) = π x := by
    rw [← Finset.sum_smul, hsum, one_smul]
  rw [map_sum, ← hsum', ← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun i _ => ?_
  rw [hπ, heq, hqy, ρW.act_smul, map_smul, ← smul_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [IsIsometricSMul.norm_smul]; exact ha)).trans (hσ i)

variable [FiniteDimensional ℂ_[p] W] [IsModuleTopology ℂ_[p] W]

/-- For a compact equivariant operator on a Banach extension of a semilinear
representation, every value is approximable by values on the kernel of the projection.
Only the actions on the two targets need to be continuous. -/
theorem mem_closure_image_ker_of_isCompactOperator
    (hq : Continuous q) (hs : Function.Surjective q)
    (heq : ∀ σ y, q (ρ σ y) = ρW.act σ (q y))
    (hc : IsCompactOperator η) (hη : ∀ σ y, η (ρ σ y) = σ • η y) (x : E) :
    η x ∈ closure (η '' (q.ker : Set E)) := by
  -- Give the quotient its coordinate sup norm for the open mapping theorem.
  let b := (Module.finBasis ℂ_[p] W).equivFun
  have hb : Continuous b := IsModuleTopology.continuous_of_linearMap b.toLinearMap
  let f := b.toLinearMap.toAddMonoidHom.comp q
  have hf : Continuous f := hb.comp hq
  -- Continuity extends rational linearity of the additive map to ℚ_p.
  let π : E →L[ℚ_[p]] (Fin (Module.finrank ℂ_[p] W) → ℂ_[p]) :=
    { f with
      cont := hf
      map_smul' := fun c y => congrFun ((Padic.denseRange_ratCast p).equalizer
        (hf.comp (continuous_id.smul (continuous_const (y := y))))
        (continuous_id.smul (continuous_const (y := f y)))
        (funext fun r => map_ratCast_smul f ℚ_[p] ℚ_[p] r y)) c }
  have hπ (y : E) : π y = b (q y) := rfl
  have hsurj : Function.Surjective π := b.surjective.comp hs
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  -- Lift the projection error to a correction with small image.
  have hopen := π.isOpenMap hsurj
  have hnb := hopen.image_mem_nhds (x := 0)
    (η.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε)))
  rw [map_zero, map_zero] at hnb
  obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnb
  obtain ⟨z, hz, hz'⟩ := exists_approx_lift b hb π hπ hsurj heq hc hη x (half_pos hε) hδ
  obtain ⟨u, hu, hu'⟩ := hd (a := π z - π x) (by simpa using hz')
  have huη : ‖η u‖ < ε / 2 := by simpa using hu
  have hker : x - (z - u) ∈ q.ker := by
    apply AddMonoidHom.mem_ker.mpr
    apply b.injective
    rw [← hπ, map_zero, map_sub, map_sub, hu']
    abel
  refine ⟨_, ⟨_, hker, rfl⟩, ?_⟩
  rw [dist_eq_norm, map_sub, sub_sub_cancel, map_sub]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add_of_le_of_lt hz huη).trans_eq (add_halves ε))

/-- **Infinite-dimensional image in a fundamental extension.** If `η(E) ≠ η(V)`
for the kernel `V` of the semilinear quotient, then `η` has infinite rank over `ℚ_p`.
This works for any finite-dimensional semilinear quotient and any kernel. -/
theorem not_finiteDimensional_range_of_ne_map_ker
    (hq : Continuous q) (hs : Function.Surjective q)
    (heq : ∀ σ y, q (ρ σ y) = ρW.act σ (q y))
    (hη : ∀ σ y, η (ρ σ y) = σ • η y)
    {V : Submodule ℚ_[p] E} (hV : q.ker = V.toAddSubgroup)
    (hne : LinearMap.range η.toLinearMap ≠ V.map η.toLinearMap) :
    ¬ FiniteDimensional ℚ_[p] (LinearMap.range η.toLinearMap) := by
  intro hfin
  have hle := LinearMap.map_le_range (p := V) (f := η.toLinearMap)
  have : FiniteDimensional ℚ_[p] (V.map η.toLinearMap) :=
    Submodule.finiteDimensional_of_le hle
  have hc : IsCompactOperator η := LinearMap.HasFiniteRange.isCompactOperator Submodule.FG.of_finite
  apply hne
  refine le_antisymm ?_ hle
  rintro _ ⟨x, rfl⟩
  have hx := mem_closure_image_ker_of_isCompactOperator hq hs heq hc hη x
  rw [hV] at hx
  exact (V.map η.toLinearMap).isClosed_of_finiteDimensional.closure_subset hx

end TauCeti.PadicComplex
