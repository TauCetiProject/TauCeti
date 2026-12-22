/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Trace
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Equivalence
import TauCeti.Analysis.InnerProductSpace.Projection.Alternating
import TauCeti.Analysis.VonNeumannAlgebra.Projection.StrongConvergence

/-!
# Null projections of normal traces and faithfulness on factors

For a normal trace `τ` on a concrete von Neumann algebra `M`
(`VonNeumannAlgebra.NormalTrace`), this file evaluates `τ` on projections of `M`
(`VonNeumannAlgebra.Projection.toNonneg`) and shows that the positive elements on which `τ`
vanishes are exactly those supported under one central projection `z` of `M`
(`VonNeumannAlgebra.NormalTrace.exists_isCentralProjection_apply_eq_zero_iff`). On a factor the
only central projections are `0` and `1`, so a normal trace on a factor is faithful exactly when
it is nonzero (`VonNeumannAlgebra.NormalTrace.faithful_iff_ne_zero`). This is the faithfulness
input of the trace theory of finite factors: a normal tracial state on a factor vanishes at no
nonzero positive element.

The values of `τ` on projections are monotone under Murray–von Neumann subequivalence, since
`τ (v⋆ v) = τ (v v⋆)`. With Kaplansky's parallelogram law `p ⊔ q - p ∼ q - p ⊓ q` this makes `τ`
subadditive on joins of projections, and normality extends this to countable subadditivity
`τ (sSup S) ≤ ∑' p : S, τ p` over arbitrary sets `S` of projections. Hence the join `z` of all
projections of trace zero has trace zero. It is central: for `x ∈ M`, the final projection of
`x z` is equivalent to its initial projection, which lies under `z`, so it has trace zero and lies
under `z` too. This gives `z x z = x z` for every `x ∈ M`, and so `z x = x z`.

Finally a positive element `x` of trace zero is supported under `z`. Rescale `x` to a positive
contraction `b` and put `t = 1 - b`. The operators `1 - tⁿ = b (1 + t + ⋯ + tⁿ⁻¹)` lie under
`n b`, so they have trace zero, and they increase strongly to the projection onto `(ker b)ᗮ`, the
support of `x`, because the powers of the positive contraction `t` decrease strongly to the
projection onto its fixed vectors `ker b`. By normality the support of `x` has trace zero.

## Main declarations

* `VonNeumannAlgebra.NormalTrace.apply_le_of_projectionSubequivalent`,
  `VonNeumannAlgebra.NormalTrace.apply_eq_of_projectionEquivalent`: the trace of a projection
  only depends on its Murray–von Neumann class and is monotone under subequivalence.
* `VonNeumannAlgebra.NormalTrace.apply_sup_le`,
  `VonNeumannAlgebra.NormalTrace.apply_sSup_le_tsum`,
  `VonNeumannAlgebra.NormalTrace.apply_iSup_le_tsum`: subadditivity on joins of projections.
* `VonNeumannAlgebra.NormalTrace.exists_isCentralProjection_apply_eq_zero_iff`: the null positive
  elements of a normal trace are those supported under a central projection.
* `VonNeumannAlgebra.NormalTrace.faithful_iff_ne_zero`: a normal trace on a factor is faithful if
  and only if it is nonzero.

## References

* M. Takesaki, *Theory of Operator Algebras I*, §V.2.
* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §2.4 and §8.3.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

namespace NormalTrace

variable (τ : NormalTrace M)

/-! ### Traces of projections -/

/-- The trace of a projection is monotone under Murray–von Neumann subequivalence: if
`p ≼ q`, then `τ p ≤ τ q`. -/
theorem apply_le_of_projectionSubequivalent {p q : M.Projection}
    (h : ProjectionSubequivalent M p q) : τ p.toNonneg ≤ τ q.toNonneg := by
  obtain ⟨-, -, v, hvM, -, hvp, hvq⟩ := projectionSubequivalent_iff.1 h
  let w : M.toStarSubalgebra := ⟨v, hvM⟩
  have hp : p.toNonneg = ⟨star w * w, star_mul_self_nonneg w⟩ :=
    Nonneg.ext (Subtype.ext hvp.symm)
  rw [hp, τ.map_star_mul_self w]
  exact τ.monotone hvq

/-- Murray–von Neumann equivalent projections have the same trace. -/
theorem apply_eq_of_projectionEquivalent {p q : M.Projection}
    (h : ProjectionEquivalent M p q) : τ p.toNonneg = τ q.toNonneg :=
  le_antisymm (τ.apply_le_of_projectionSubequivalent h.projectionSubequivalent)
    (τ.apply_le_of_projectionSubequivalent h.symm.projectionSubequivalent)

/-- The trace is subadditive on joins of projections: `τ (p ⊔ q) ≤ τ p + τ q`. By Kaplansky's
parallelogram law `p ⊔ q - p` is equivalent to `q - p ⊓ q ≤ q`. -/
theorem apply_sup_le (p q : M.Projection) :
    τ (p ⊔ q).toNonneg ≤ τ p.toNonneg + τ q.toNonneg := by
  have h := parallelogram_projectionEquivalent p q
  let r : M.Projection := ⟨_, h.isStarProjection_left, h.mem_left⟩
  let s : M.Projection := ⟨_, h.isStarProjection_right, h.mem_right⟩
  have hpq : (p ⊔ q).toNonneg = p.toNonneg + r.toNonneg :=
    Nonneg.ext (Subtype.ext (by simp [r]))
  have hrs : τ r.toNonneg = τ s.toNonneg :=
    τ.apply_eq_of_projectionEquivalent h
  have hsq : τ s.toNonneg ≤ τ q.toNonneg :=
    τ.monotone (sub_le_self _ (p ⊓ q).isStarProjection.nonneg)
  rw [hpq, map_add, hrs]
  gcongr

/-- **Countable subadditivity.** The trace of the join of a set `S` of projections is at most the
sum of their traces. Finite subadditivity passes to the join of `S` by normality, as the finite
joins increase strongly to it. -/
theorem apply_sSup_le_tsum (S : Set M.Projection) :
    τ (sSup S).toNonneg ≤ ∑' p : S, τ (p : M.Projection).toNonneg := by
  classical
  let g (t : Finset S) : M.Projection := t.sup Subtype.val
  have hg : Monotone g := fun _ _ hst ↦ Finset.sup_mono hst
  have hfin (t : Finset S) : τ (g t).toNonneg ≤ ∑ p ∈ t, τ (p : M.Projection).toNonneg :=
    Finset.apply_sup_le_sum (f := fun p : M.Projection ↦ τ p.toNonneg) (s := Subtype.val)
      (by simp) (fun {_ _} ↦ τ.apply_sup_le _ _) t
  have hsup : ⨆ t, g t = sSup S := by
    rw [sSup_eq_iSup', iSup_eq_iSup_finset fun p : S ↦ (p : M.Projection)]
    simp only [g, Finset.sup_eq_iSup]
  have hlim := Projection.tendsto_toPointwiseConvergenceCLM_iSup_of_monotone hg
  rw [← hsup, ← τ.iSup_eq (x := fun t ↦ (g t).toNonneg) (y := (⨆ t, g t).toNonneg)
    (Projection.toNonneg_mono.comp hg) hlim]
  exact iSup_le fun t ↦ (hfin t).trans (sum_le_tsum t)

/-- **Countable subadditivity** for a family of projections: `τ (⨆ i, p i) ≤ ∑' i, τ (p i)`. -/
theorem apply_iSup_le_tsum {ι : Type*} (p : ι → M.Projection) :
    τ (⨆ i, p i).toNonneg ≤ ∑' i, τ (p i).toNonneg := by
  rw [← sSup_range]
  exact (τ.apply_sSup_le_tsum _).trans (tsum_le_tsum_comp_of_surjective
    Set.rangeFactorization_surjective fun q : Set.range p ↦ τ (q : M.Projection).toNonneg)

/-! ### The null central projection -/

/-- The join of all projections of trace zero has trace zero. -/
private theorem apply_sSup_eq_zero :
    τ (sSup {e : M.Projection | τ e.toNonneg = 0}).toNonneg = 0 :=
  nonpos_iff_eq_zero.1 <|
    (τ.apply_sSup_le_tsum _).trans_eq (tsum_eq_zero_iff.2 fun e ↦ e.property)

/-- The join `z` of all projections of trace zero is central: for `x ∈ M` the final projection
of `x z` is equivalent to its initial projection, which lies under `z`, so it has trace zero and
`z x z = x z`. -/
private theorem isCentralProjection_sSup :
    M.IsCentralProjection (sSup {e : M.Projection | τ e.toNonneg = 0} : M.Projection) := by
  set z : M.Projection := sSup {e : M.Projection | τ e.toNonneg = 0}
  have hz := τ.apply_sSup_eq_zero
  have hzM := z.coe_mem
  have hzp := z.isStarProjection
  -- Every `x ∈ M` satisfies `z * (x * z) = x * z`.
  have key {x : H →L[ℂ] H} (hx : x ∈ M) : (z : H →L[ℂ] H) * (x * z) = x * z := by
    set a := x * (z : H →L[ℂ] H)
    have haM : a ∈ M := mul_mem hx hzM
    let i : M.Projection := ⟨_, isStarProjection_starProjection,
      starProjection_orthogonal_ker_mem haM⟩
    let f : M.Projection := ⟨_, isStarProjection_starProjection,
      starProjection_topologicalClosure_range_mem haM⟩
    -- The initial projection `i` of `a = x z` lies under `z`, as `z a⋆ = a⋆`.
    have hiz' : a.kerᗮ.starProjection ≤ (z : H →L[ℂ] H) := by
      rw [Submodule.starProjection_inj.2 (ContinuousLinearMap.orthogonal_ker a),
        ContinuousLinearMap.starProjection_topologicalClosure_range_le_iff hzp,
        ← ContinuousLinearMap.star_eq_adjoint, star_mul, z.star_coe, ← mul_assoc, z.mul_self]
    have hf : τ f.toNonneg = 0 := by
      rw [← τ.apply_eq_of_projectionEquivalent (p := i) (q := f)
        (projectionEquivalent_orthogonal_ker_topologicalClosure_range haM)]
      exact nonpos_iff_eq_zero.1
        (hz ▸ τ.monotone (Projection.toNonneg_mono (Projection.coe_le_coe.1 hiz' : i ≤ z)))
    have hfz : f ≤ z := le_sSup hf
    exact (ContinuousLinearMap.starProjection_topologicalClosure_range_le_iff hzp a).1
      (Projection.coe_le_coe.2 hfz)
  refine (isCentralProjection_iff_forall_commute M z).2 ⟨hzp, hzM, fun x hx ↦ ?_⟩
  -- From `z x⋆ z = x⋆ z`, taking adjoints gives `z x z = z x`.
  have h := congrArg star (key (star_mem hx))
  simp only [star_mul, star_star, z.star_coe, ← mul_assoc] at h
  rw [Commute, SemiconjBy, ← key hx, ← mul_assoc, h]

/-- **Operator Bernoulli inequality.** For an operator `0 ≤ c ≤ 1`,
`1 - (1 - c)ⁿ ≤ n • c`: `n • c - (1 - (1 - c)ⁿ) = ∑_{i < n} c (1 - (1 - c)ⁱ)` is a sum of products
of commuting positive operators. -/
private theorem one_sub_one_sub_pow_le_smul {c : H →L[ℂ] H} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    1 - (1 - c) ^ n ≤ (n : ℝ) • c := by
  set t : H →L[ℂ] H := 1 - c
  have ht0 : 0 ≤ t := sub_nonneg.2 hc1
  have ht1 : t ≤ 1 := sub_le_self _ hc0
  have hgeom : 1 - t ^ n = c * ∑ i ∈ Finset.range n, t ^ i := by
    rw [← mul_neg_geom_sum, sub_sub_cancel]
  have hdiff : (n : ℝ) • c - (1 - t ^ n) = ∑ i ∈ Finset.range n, c * (1 - t ^ i) := by
    simp [hgeom, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul]
  rw [← sub_nonneg, hdiff]
  refine Finset.sum_nonneg fun i _ ↦ Commute.mul_nonneg hc0 ?_ ?_
  · simpa using sub_nonneg.2 (ContinuousLinearMap.pow_le_pow_of_le_one ht0 ht1 (Nat.zero_le i))
  · exact (Commute.one_right c).sub_right
      (((Commute.one_right c).sub_right (Commute.refl c)).pow_right i)

/-- For a positive contraction `b` of `M` of trace zero, the positive elements `1 - (1 - b)ⁿ` have
trace zero, as `1 - (1 - b)ⁿ ≤ n • b` (`one_sub_one_sub_pow_le_smul`). -/
private theorem apply_eq_zero_of_eq_one_sub_pow {b y : Nonneg M.toStarSubalgebra}
    (hb1 : ((b : M.toStarSubalgebra) : H →L[ℂ] H) ≤ 1) (hb : τ b = 0) {n : ℕ}
    (hy : ((y : M.toStarSubalgebra) : H →L[ℂ] H) =
      1 - (1 - ((b : M.toStarSubalgebra) : H →L[ℂ] H)) ^ n) :
    τ y = 0 := by
  have hnb : 0 ≤ ((n : ℝ≥0) : ℝ) • (b : M.toStarSubalgebra) :=
    smul_nonneg (NNReal.coe_nonneg _) b.val_nonneg
  have hle : y ≤ ⟨_, hnb⟩ := by
    -- Positive elements of `M` are ordered as operators on `H`; `change` states the order of
    -- the underlying operators `y` and `n • b`.
    change ((y : M.toStarSubalgebra) : H →L[ℂ] H) ≤
      (n : ℝ) • ((b : M.toStarSubalgebra) : H →L[ℂ] H)
    rw [hy]
    exact one_sub_one_sub_pow_le_smul b.val_nonneg hb1 n
  refine nonpos_iff_eq_zero.1 ((τ.monotone hle).trans_eq ?_)
  rw [τ.map_nnreal_smul, hb, mul_zero]

/-- For a positive contraction `b` of `M` of trace zero, the projection onto `(ker b)ᗮ` has trace
zero: with `t = 1 - b`, the operators `1 - tⁿ` have trace zero and increase strongly to it, since
the powers `tⁿ` decrease strongly to the projection onto the fixed vectors `ker b` of `t`. -/
private theorem apply_eq_zero_of_eq_starProjection_orthogonal_ker {b : Nonneg M.toStarSubalgebra}
    (hb1 : ((b : M.toStarSubalgebra) : H →L[ℂ] H) ≤ 1) (hb : τ b = 0) {e : M.Projection}
    (he : (e : H →L[ℂ] H) = ((b : M.toStarSubalgebra) : H →L[ℂ] H).kerᗮ.starProjection) :
    τ e.toNonneg = 0 := by
  set c : H →L[ℂ] H := ((b : M.toStarSubalgebra) : H →L[ℂ] H)
  have hcM : c ∈ M := (b : M.toStarSubalgebra).property
  have hc0 : 0 ≤ c := b.val_nonneg
  set t : H →L[ℂ] H := 1 - c
  have ht0 : 0 ≤ t := sub_nonneg.2 hb1
  have ht1 : t ≤ 1 := sub_le_self _ hc0
  have htM : t ∈ M := sub_mem (one_mem M) hcM
  have hy0 (n : ℕ) : 0 ≤ 1 - t ^ n := by
    simpa using sub_nonneg.2 (ContinuousLinearMap.pow_le_pow_of_le_one ht0 ht1 (Nat.zero_le n))
  let y (n : ℕ) : Nonneg M.toStarSubalgebra :=
    ⟨⟨1 - t ^ n, sub_mem (one_mem M) (pow_mem htM n)⟩, hy0 n⟩
  have hlim : Tendsto (fun n ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
      ((y n : M.toStarSubalgebra) : H →L[ℂ] H)) atTop
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        ((e.toNonneg : M.toStarSubalgebra) : H →L[ℂ] H))) := by
    rw [Projection.coe_toNonneg, he]
    have h := (ContinuousLinearMap.tendsto_toPointwiseConvergenceCLM_pow ht0 ht1).const_sub
      (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H 1)
    simp only [← map_sub, t, sub_sub_cancel, ← Submodule.starProjection_orthogonal'] at h
    exact h
  have hmono : Monotone y := fun m n hmn ↦
    sub_le_sub_left (ContinuousLinearMap.pow_le_pow_of_le_one ht0 ht1 hmn) 1
  -- Normality along the sequence, indexed in the universe of `H`.
  rw [← τ.iSup_eq (x := fun n : ULift.{u} ℕ ↦ y (ULift.orderIso n))
    (hmono.comp (ULift.orderIso.{u, 0} (α := ℕ)).monotone)
    (hlim.comp (ULift.orderIso.{u, 0} (α := ℕ)).tendsto_atTop)]
  simp [τ.apply_eq_zero_of_eq_one_sub_pow hb1 hb (y := y _) rfl]

/-- A positive element `x` of trace zero is supported under a projection `e` of trace zero: for a
rescaling `b` of `x` to a positive contraction, `e` is the projection onto `(ker b)ᗮ`. -/
private theorem exists_projection_apply_eq_zero_mul_eq {x : Nonneg M.toStarSubalgebra}
    (hx : τ x = 0) :
    ∃ e : M.Projection, τ e.toNonneg = 0 ∧
      (e : H →L[ℂ] H) * (x : M.toStarSubalgebra) = (x : M.toStarSubalgebra) := by
  set a : H →L[ℂ] H := ((x : M.toStarSubalgebra) : H →L[ℂ] H)
  have ha0 : 0 ≤ a := x.val_nonneg
  -- Rescale `x` to the positive contraction `b = c • x`.
  set c : ℝ≥0 := (‖a‖₊ + 1)⁻¹
  have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (inv_ne_zero (by positivity))
  let b : Nonneg M.toStarSubalgebra :=
    ⟨(c : ℝ) • (x : M.toStarSubalgebra), smul_nonneg c.coe_nonneg x.val_nonneg⟩
  have hb : ((b : M.toStarSubalgebra) : H →L[ℂ] H) = (c : ℝ) • a := rfl
  have hb0 : 0 ≤ (c : ℝ) • a := smul_nonneg c.coe_nonneg ha0
  have hb1 : ((b : M.toStarSubalgebra) : H →L[ℂ] H) ≤ 1 := by
    refine hb ▸ (CStarAlgebra.norm_le_one_iff_of_nonneg _ hb0).1 ?_
    rw [norm_smul, Real.norm_of_nonneg c.coe_nonneg]
    have : (c : ℝ) * ‖a‖ = ‖a‖ / (‖a‖ + 1) := by simp [c, div_eq_inv_mul]
    rw [this, div_le_one (by positivity)]
    linarith
  refine ⟨⟨_, isStarProjection_starProjection,
    starProjection_orthogonal_ker_mem (b : M.toStarSubalgebra).property⟩,
    τ.apply_eq_zero_of_eq_starProjection_orthogonal_ker hb1
      (by rw [τ.map_nnreal_smul, hx, mul_zero]) rfl, ?_⟩
  -- The projection onto `(ker b)ᗮ` is that onto the closure of the range of `b`, so it fixes `b`.
  have hker : ((c : ℝ) • a).kerᗮ.starProjection =
      ((c : ℝ) • a).range.topologicalClosure.starProjection := by
    rw [Submodule.starProjection_inj.2 (ContinuousLinearMap.orthogonal_ker _),
      ← ContinuousLinearMap.star_eq_adjoint, hb0.isSelfAdjoint.star_eq]
  have heb := (ContinuousLinearMap.starProjection_topologicalClosure_range_le_iff
    isStarProjection_starProjection ((c : ℝ) • a)).1 hker.symm.le
  rw [mul_smul_comm] at heb
  exact smul_right_injective _ hc heb

/-- **The null central projection of a normal trace.** There is a central projection `z` of `M`
such that a positive element `x` of `M` has trace zero exactly when it is supported under `z`,
that is `z x = x`. Here `z` is the largest projection of trace zero. -/
theorem exists_isCentralProjection_apply_eq_zero_iff :
    ∃ z : M.Projection, M.IsCentralProjection z ∧
      ∀ x : Nonneg M.toStarSubalgebra,
        τ x = 0 ↔ (z : H →L[ℂ] H) * (x : M.toStarSubalgebra) = (x : M.toStarSubalgebra) := by
  set z : M.Projection := sSup {e : M.Projection | τ e.toNonneg = 0}
  have hz := τ.apply_sSup_eq_zero
  have hzc := τ.isCentralProjection_sSup
  refine ⟨z, hzc, fun x ↦ ⟨fun hx ↦ ?_, fun hzx ↦ ?_⟩⟩
  · obtain ⟨e, he, hex⟩ := τ.exists_projection_apply_eq_zero_mul_eq hx
    rw [← hex, ← mul_assoc, Projection.le_iff_mul_eq_right.1 (le_sSup he)]
  · -- `x = z x z ≤ ‖x‖ z`, so `τ x ≤ ‖x‖ τ z = 0`.
    set a : H →L[ℂ] H := ((x : M.toStarSubalgebra) : H →L[ℂ] H)
    have ha0 : 0 ≤ a := x.val_nonneg
    have hsa : IsSelfAdjoint a := ha0.isSelfAdjoint
    have hxz : a * z = a := by
      have h := congrArg star hzx
      rwa [star_mul, z.star_coe, hsa.star_eq] at h
    let w : Nonneg M.toStarSubalgebra :=
      ⟨(‖a‖₊ : ℝ) • (z.toNonneg : M.toStarSubalgebra),
        smul_nonneg (NNReal.coe_nonneg _) z.toNonneg.val_nonneg⟩
    have hle : x ≤ w := by
      -- Positive elements of `M` are ordered as operators on `H`; `change` states the order of
      -- the underlying operators `x` and `‖x‖ • z`.
      change a ≤ ‖a‖ • (z : H →L[ℂ] H)
      simpa only [z.star_coe, hzx, hxz, z.mul_self] using
        CStarAlgebra.star_left_conjugate_le_norm_smul (z : H →L[ℂ] H) a hsa
    refine nonpos_iff_eq_zero.1 ((τ.monotone hle).trans_eq ?_)
    rw [τ.map_nnreal_smul, hz, mul_zero]

/-! ### Faithfulness on factors -/

/-- **A nonzero normal trace on a factor is faithful.** The null central projection of the trace
(`VonNeumannAlgebra.NormalTrace.exists_isCentralProjection_apply_eq_zero_iff`) is `0` or `1`;
if it is `1` the trace vanishes, and if it is `0` the trace is faithful. -/
theorem faithful_iff_ne_zero (hM : M.IsFactor) {τ : NormalTrace M} : τ.Faithful ↔ τ ≠ 0 := by
  refine ⟨fun hτ h0 ↦ hM.one_ne_zero ?_, fun hτ ↦ ?_⟩
  · have h1 := τ.faithful_iff.1 hτ 1 (by simp [h0])
    simpa using congrArg (fun y : Nonneg M.toStarSubalgebra ↦
      ((y : M.toStarSubalgebra) : H →L[ℂ] H)) h1
  obtain ⟨z, hz, hzx⟩ := τ.exists_isCentralProjection_apply_eq_zero_iff
  rcases hM.isCentralProjection_iff.1 hz with h | h
  · refine τ.faithful_iff.2 fun x hx ↦ Nonneg.ext ?_
    refine Subtype.ext ?_
    simpa [h, eq_comm] using (hzx x).1 hx
  · exact absurd (NormalTrace.ext fun x ↦ by simp [hzx, h]) hτ

end NormalTrace

end VonNeumannAlgebra
