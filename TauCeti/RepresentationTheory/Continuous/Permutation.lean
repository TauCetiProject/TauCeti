/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Amenable
import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.GroupTheory.GroupAction.Orbit.HasSum
import TauCeti.MeasureTheory.Function.LpSeminorm.DiscreteCount
import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.HilbertBasis

/-!
# Spectral gap for permutation representations

A discrete group without Følner sets has a uniform spectral gap on all its quasi-regular
representations with finite point stabilizers, even when their orders are unbounded. On each
orbit, pulling back to the group multiplies both sides of the regular representation's gap
inequality by the same stabilizer order. The estimate therefore survives summation over orbits.

* `TauCeti.exists_mul_tsum_norm_sq_le_sum_of_not_hasFoelnerSets` gives one finite test set and
  constant for square-summable functions supported on points with finite stabilizer.
* `TauCeti.not_hasAlmostInvariantVectors_lpKoopman_count` applies this to counting measure.
* `ContRepresentation.hasSpectralGap_of_permuted_hilbertBasis` allows fixed basis vectors as
  well. This is the form needed for the Bernoulli shift: the constant basis vector is fixed,
  whereas nonconstant cylinder basis vectors have nonempty finite support in the group.

See Anantharaman and Popa, *An Introduction to II₁ Factors*, Lemma 15.1.9. The regular
representation estimate used here comes from the discrete converse to Reiter's criterion,
`MeasureTheory.Measure.hasFoelnerSets_of_hasAlmostInvariantVectors_count_leftRegular`.
-/

public section

open MeasureTheory MeasureTheory.Measure MulAction
open scoped InnerProductSpace

variable {G X E : Type*} [Group G] [MulAction G X] [NormedAddCommGroup E]

namespace TauCeti

/-- The gap estimate on one orbit, expressed as nonnegativity of the sum of the pointwise
energy minus the prescribed lower bound. -/
private theorem orbit_energy_nonneg [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableMul G] {F : Finset G} {c : ℝ}
    (hgap : ∀ v : Lp ℝ 2 (Measure.count : Measure G),
      c * ‖v‖ ^ 2 ≤ ∑ g ∈ F, ‖Measure.count.leftRegular ℝ ℝ 2 g v - v‖ ^ 2)
    {f : X → E} (hf : Summable fun y ↦ ‖f y‖ ^ 2) (x : X) [Finite (stabilizer G x)]
    {s : ℝ} (hs : HasSum ((fun y ↦ (∑ g ∈ F, ‖f (g⁻¹ • y) - f y‖ ^ 2) - c * ‖f y‖ ^ 2) ∘
      (Subtype.val : orbit G x → X)) s) : 0 ≤ s := by
  -- Taking pointwise norms preserves the mass and can only decrease displacement.
  have hnorm : Summable (fun g : G ↦ ‖f (g • x)‖ ^ 2) :=
    (hf.subtype (· ∈ orbit G x)).hasSum.comp_smul_of_finite_stabilizer.summable
  have hlp : MemLp (fun g : G ↦ ‖f (g • x)‖) 2 Measure.count :=
    (memLp_count_iff_memℓp (by simp)).mpr (memℓp_two_iff_summable_sq.mpr hnorm)
  let v := hlp.toLp _
  have hv : ∀ k : G, v k = ‖f (k • x)‖ := ae_count_iff.mp hlp.coeFn_toLp
  let ρ := (Measure.count : Measure G).leftRegular ℝ ℝ 2
  have henergy := hasSum_sum (s := F) fun g _ ↦ L2.hasSum_norm_sq_apply (ρ g v - v)
  have hgroup := hs.comp_smul_of_finite_stabilizer
  rw [nsmul_eq_mul] at hgroup
  have hpos : 0 < (Nat.card (stabilizer G x) : ℝ) := by exact_mod_cast Nat.card_pos
  refine nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (hgap v)).trans
    (hasSum_le (fun k ↦ ?_) (henergy.sub ((L2.hasSum_norm_sq_apply v).mul_left c)) hgroup)) hpos
  rw [hv, Real.norm_of_nonneg (norm_nonneg _)]
  refine sub_le_sub (Finset.sum_le_sum fun g _ ↦ ?_) le_rfl
  have hρ : ρ g v k = v (g⁻¹ * k) :=
    ae_count_iff.mp (Measure.coeFn_leftRegular (𝕜 := ℝ) Measure.count 2 g v) k
  rw [ae_count_iff.mp (Lp.coeFn_sub (ρ g v) v) k, Pi.sub_apply, hρ, hv, hv, mul_smul,
    Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

/-- **Uniform gap on permutation actions.** For a group without Følner sets, one finite set and
one positive constant work on every `G`-set for square-summable functions vanishing at all points
with infinite stabilizer. The values can lie in any normed additive commutative group. -/
theorem exists_mul_tsum_norm_sq_le_sum_of_not_hasFoelnerSets (hG : ¬HasFoelnerSets G) :
    ∃ (F : Finset G) (c : ℝ), 0 < c ∧ ∀ {X : Type*} [MulAction G X] {E : Type*}
      [NormedAddCommGroup E] (f : X → E), Summable (fun x ↦ ‖f x‖ ^ 2) →
      (∀ x, f x ≠ 0 → Finite (stabilizer G x)) →
      c * ∑' x, ‖f x‖ ^ 2 ≤ ∑ g ∈ F, ∑' x, ‖f (g⁻¹ • x) - f x‖ ^ 2 := by
  let : MeasurableSpace G := ⊤
  obtain ⟨F, c, hc, hgap⟩ := (ContRepresentation.not_hasAlmostInvariantVectors_iff
    ((Measure.count : Measure G).leftRegular ℝ ℝ 2)).mp
      (mt Measure.hasFoelnerSets_of_hasAlmostInvariantVectors_count_leftRegular hG)
  refine ⟨F, c, hc, ?_⟩
  intro X _ E _ f hf hstab
  have hmove (g : G) : Summable fun x ↦ ‖f (g⁻¹ • x) - f x‖ ^ 2 := by
    have hlp : Memℓp f 2 := memℓp_gen (by simpa using hf)
    simpa using (((hlp.comp_equiv (toPerm g⁻¹)).sub hlp).summable (by simp))
  -- Regroup the difference of the two sides. In each nonzero orbit we may choose
  -- the representative in the support, where we know the stabilizer is finite.
  have hd := (hasSum_sum (s := F) fun g _ ↦ (hmove g).hasSum).sub (hf.hasSum.mul_left c)
  refine sub_nonneg.mp ((hd.tsum_fiberwise (Quotient.mk'' : X → orbitRel.Quotient G X)).nonneg
    fun (ω : orbitRel.Quotient G X) ↦ ?_)
  by_cases h : ∃ x ∈ ω.orbit, f x ≠ 0
  · obtain ⟨x, hx, hfx⟩ := h
    have := hstab x hfx
    have heq : (Quotient.mk'' : X → orbitRel.Quotient G X) ⁻¹' {ω} = orbit G x := by
      rw [← orbitRel.Quotient.mem_orbit.mp hx]
      ext y
      exact Quotient.eq''
    rw [heq]
    exact orbit_energy_nonneg hgap hf x (hd.summable.subtype _).hasSum
  · push Not at h
    refine tsum_nonneg fun x ↦ ?_
    rw [h x (orbitRel.Quotient.mem_orbit.mpr x.property), norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- An action with finite point stabilizers of a group without Følner sets has no almost
invariant unit vectors on counting-measure `L²`, including with vector-valued coefficients. -/
theorem not_hasAlmostInvariantVectors_lpKoopman_count {𝕜 : Type*} [NormedRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [MeasurableSpace X] {hμ : ∀ g : G,
      MeasurePreserving (g • ·) (Measure.count : Measure X) Measure.count}
    (hG : ¬HasFoelnerSets G) (hstab : ∀ x : X, Finite (stabilizer G x)) :
    ¬(lpKoopman 𝕜 E 2 Measure.count hμ).HasAlmostInvariantVectors := by
  obtain ⟨F, c, hc, hgap⟩ := exists_mul_tsum_norm_sq_le_sum_of_not_hasFoelnerSets hG
  intro h
  obtain ⟨v, hv, hsmall⟩ := h.exists_sum_norm_sq_lt F hc
  have hle := hgap v (L2.summable_norm_sq_apply v) (fun x _ ↦ hstab x)
  rw [← L2.norm_sq_eq_tsum_apply, hv, one_pow, mul_one] at hle
  refine hsmall.not_ge (hle.trans_eq ?_)
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [L2.norm_sq_eq_tsum_apply]
  refine tsum_congr fun x ↦ ?_
  rw [ae_count_iff.mp (Lp.coeFn_sub _ _) x, Pi.sub_apply,
    ae_count_iff.mp (coeFn_lpKoopman g v) x]

end TauCeti

namespace ContRepresentation

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A representation permuting a Hilbert basis is automatically unitary. -/
theorem isUnitary_of_permuted_hilbertBasis (ρ : ContRepresentation 𝕜 G H)
    (b : HilbertBasis X 𝕜 H) (hperm : ∀ (g : G) x, ρ g (b x) = b (g • x)) :
    ρ.IsUnitary := by
  classical
  refine (isUnitary_iff_inner_map_map_hilbertBasis ρ b).mpr fun g x y ↦ ?_
  simp [hperm, orthonormal_iff_ite.mp b.orthonormal]

/-- **Spectral gap for a permuted Hilbert basis.** If the group has no Følner sets and each
basis index is fixed or has finite stabilizer, then the representation has spectral gap.
There is no bound on stabilizer orders and no restriction on the dimension of the fixed space. -/
theorem hasSpectralGap_of_permuted_hilbertBasis (ρ : ContRepresentation 𝕜 G H)
    (b : HilbertBasis X 𝕜 H) (hperm : ∀ (g : G) x, ρ g (b x) = b (g • x))
    (hG : ¬TauCeti.HasFoelnerSets G)
    (hstab : ∀ x : X, x ∉ fixedPoints G X → Finite (stabilizer G x)) :
    ρ.HasSpectralGap := by
  have hρ := ρ.isUnitary_of_permuted_hilbertBasis b hperm
  obtain ⟨F, c, hc, hgap⟩ := TauCeti.exists_mul_tsum_norm_sq_le_sum_of_not_hasFoelnerSets hG
  refine (hasSpectralGap_def ρ).mpr ⟨F, c⁻¹, inv_pos.mpr hc, fun v hv ↦ ?_⟩
  have hsupport (x : X) (hx : ⟪b x, v⟫_𝕜 ≠ 0) : Finite (stabilizer G x) := by
    refine hstab x fun hfix ↦ hx ((ρ.invariants.mem_orthogonal v).mp hv _ ?_)
    exact (mem_invariants _).mpr fun g ↦ (hperm g x).trans (congrArg b (hfix g))
  rw [le_inv_mul_iff₀ hc, ← b.tsum_norm_inner_sq v]
  refine (hgap (fun x ↦ ⟪b x, v⟫_𝕜) (b.summable_norm_inner_sq v) hsupport).trans_eq ?_
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← b.tsum_norm_inner_sq (ρ g v - v)]
  simp only [inner_sub_right, hρ.inner_map_right, hperm]

end ContRepresentation
