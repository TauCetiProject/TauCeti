/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Equivalence
import TauCeti.Analysis.VonNeumannAlgebra.Projection.StrongConvergence

/-!
# The Schröder–Bernstein theorem for projections

For projections `p, q` of a concrete von Neumann algebra `M`, Murray–von Neumann subequivalence in
both directions, `p ≼ q` and `q ≼ p`, forces Murray–von Neumann equivalence `p ∼ q`
(`VonNeumannAlgebra.ProjectionSubequivalent.antisymm`). So subequivalence is a partial order on
equivalence classes of projections
(`VonNeumannAlgebra.projectionEquivalent_iff_projectionSubequivalent_and`). The
projections themselves need not be equal: on `ℓ²(ℕ)`, the unilateral shift makes `1` equivalent
to the projection onto the orthogonal complement of the first basis vector.

The theorem reduces to an absorption statement
(`VonNeumannAlgebra.ProjectionEquivalent.of_le_of_le`): if `e ≤ f ≤ p` and `p ∼ e`, then
`p ∼ f`. Let `u ∈ M` be a partial isometry with initial projection `p` and final projection `e`,
and put `d = p - f`. The subspaces `d H, u d H, u² d H, …` are mutually orthogonal, and the
projection `a ∈ M` onto their closed span satisfies `u a u* = a - d`. It is the strong limit of
the increasing projections `a₀ = 0`, `aₙ₊₁ = d + u aₙ u*`. Then `u a` implements `a ∼ a - d`,
and adding the identity on `p - a` gives `p = a + (p - a) ∼ (a - d) + (p - a) = f`.

This is the classical Cantor–Schröder–Bernstein argument, with `u` in the role of the injection
and `a` the union of the images of the part not hit by it.

## Main declarations

* `VonNeumannAlgebra.ProjectionEquivalent.of_le_of_le`: a projection equivalent to one of its
  subprojections is equivalent to every projection in between.
* `VonNeumannAlgebra.ProjectionSubequivalent.antisymm`: the Schröder–Bernstein theorem for
  projections, `p ≼ q` and `q ≼ p` give `p ∼ q`.
* `VonNeumannAlgebra.projectionEquivalent_iff_projectionSubequivalent_and`: `p ∼ q` exactly when
  `p ≼ q` and `q ≼ p`.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras II*, §6.2.
* M. Takesaki, *Theory of Operator Algebras I*, §V.1.
* C. Anantharaman, S. Popa, *An introduction to II₁ factors*, §2.4.
-/

public section

open Filter Topology

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- Conjugating a projection `b ≤ p` by `u ∈ M`, with `star u * u = p` and `p * u = u`, and adding
a projection `d ≤ p` with `d * u = 0` gives a projection of `M` under `p`. -/
private theorem isStarProjection_add_conj {p d u b : H →L[ℂ] H} (hp : IsStarProjection p)
    (hup : star u * u = p) (hpu : p * u = u) (hd : IsStarProjection d) (hdp : d ≤ p)
    (hdu : d * u = 0) (hb : IsStarProjection b) (hbp : b ≤ p) :
    IsStarProjection (d + u * b * star u) ∧ d + u * b * star u ≤ p := by
  have hbp' : b * p = b := (hb.le_iff_mul_eq_left hp).1 hbp
  have hpd : p * d = d := (hd.le_iff_mul_eq_right hp).1 hdp
  have hc : IsStarProjection (u * b * star u) := by
    refine ⟨?_, ?_⟩
    · calc u * b * star u * (u * b * star u)
        _ = u * (b * (star u * u) * b) * star u := by simp only [mul_assoc]
        _ = u * b * star u := by rw [hup, hbp', hb.isIdempotentElem.eq, mul_assoc]
    · simp only [IsSelfAdjoint, star_mul, star_star, hb.isSelfAdjoint.star_eq, mul_assoc]
  have hsum := hd.add hc (by rw [← mul_assoc, ← mul_assoc, hdu, zero_mul, zero_mul])
  refine ⟨hsum, (hsum.le_iff_mul_eq_right hp).2 ?_⟩
  rw [mul_add, hpd, ← mul_assoc, ← mul_assoc, hpu]

/-- Given `u ∈ M` with `star u * u = p` and `p * u = u`, and a projection `d ≤ p` of `M` with
`d * u = 0`, the projection `a` of `M` onto the closed span of `d H, u d H, u² d H, …` lies
between `d` and `p` and satisfies `u * a * star u = a - d`. -/
private theorem exists_conj_eq_sub {p d u : H →L[ℂ] H} (hp : IsStarProjection p) (huM : u ∈ M)
    (hup : star u * u = p) (hpu : p * u = u) (hd : IsStarProjection d) (hdM : d ∈ M)
    (hdp : d ≤ p) (hdu : d * u = 0) :
    ∃ a, IsStarProjection a ∧ a ∈ M ∧ a ≤ p ∧ d ≤ a ∧ u * a * star u = a - d := by
  set g : (H →L[ℂ] H) → H →L[ℂ] H := fun b => d + u * b * star u
  have hstep : ∀ b, IsStarProjection b → b ∈ M → b ≤ p →
      IsStarProjection (g b) ∧ g b ∈ M ∧ g b ≤ p := fun b hb hbM hbp =>
    let h := isStarProjection_add_conj hp hup hpu hd hdp hdu hb hbp
    ⟨h.1, add_mem hdM (mul_mem (mul_mem huM hbM) (star_mem huM)), h.2⟩
  -- The partial sums `aₙ = g^[n] 0 = d + u d u* + ⋯ + uⁿ⁻¹ d u*ⁿ⁻¹` are projections under `p`.
  have hinv : ∀ n, IsStarProjection (g^[n] 0) ∧ g^[n] 0 ∈ M ∧ g^[n] 0 ≤ p := by
    intro n
    induction n with
    | zero => exact ⟨.zero _, zero_mem M, hp.nonneg⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih.1 ih.2.1 ih.2.2
  let P : ℕ → M.Projection := fun n => ⟨g^[n] 0, (hinv n).1, (hinv n).2.1⟩
  have hmono : Monotone P := fun m n hmn => Projection.coe_le_coe.1 <|
    Monotone.monotone_iterate_of_le_map
      (fun _ _ h => add_le_add_right (star_right_conjugate_le_conjugate h u) d)
      (hd.nonneg.trans_eq (by simp)) hmn
  set a : M.Projection := ⨆ n, P n
  have hlim : ∀ ξ, Tendsto (fun n => (g^[n] 0) ξ) atTop (𝓝 ((a : H →L[ℂ] H) ξ)) :=
    Projection.tendsto_iSup_of_monotone hmono
  have hpM : p ∈ M := hup ▸ mul_mem (star_mem huM) huM
  refine ⟨a, a.isStarProjection, a.coe_mem, ?_, ?_, ?_⟩
  · have hP : ∀ n, P n ≤ ⟨p, hp, hpM⟩ := fun n => Projection.coe_le_coe.1 (hinv n).2.2
    exact Projection.coe_le_coe.2 (iSup_le hP)
  · have h1 : g^[1] 0 = d := by simp [g]
    exact h1 ▸ Projection.coe_le_coe.2 (le_iSup P 1)
  · -- Pass to the strong limit in `u * aₙ * star u = aₙ₊₁ - d`.
    ext ξ
    refine tendsto_nhds_unique ((u.continuous.tendsto _).comp (hlim (star u ξ))) ?_
    have hshift := ((tendsto_add_atTop_iff_nat 1).2 (hlim ξ)).sub_const (d ξ)
    refine hshift.congr fun n => ?_
    simp only [Function.iterate_succ_apply', g, Function.comp_apply,
      add_apply, mul_apply_eq_comp, add_sub_cancel_left]

/-- **Absorption of projections.** If a projection `p` is Murray–von Neumann equivalent in `M` to a
subprojection `e`, then `p` is equivalent to every projection `f` of `M` with `e ≤ f ≤ p`. -/
theorem ProjectionEquivalent.of_le_of_le {p e f : H →L[ℂ] H} (h : ProjectionEquivalent M p e)
    (hf : IsStarProjection f) (hfM : f ∈ M) (hef : e ≤ f) (hfp : f ≤ p) :
    ProjectionEquivalent M p f := by
  have hp := h.isStarProjection_left
  have he := h.isStarProjection_right
  have hpM := h.mem_left
  obtain ⟨u, huM, hu, hup, hue⟩ := projectionEquivalent_iff.1 h
  have huPI := ContinuousLinearMap.isPartialIsometry_iff_starMul.1 hu
  -- `u` maps into `e`, hence into `f` and `p`.
  have heu : e * u = u := hue ▸ huPI.mul_star_mul_self
  have hfu : f * u = u := by rw [← heu, ← mul_assoc, (he.le_iff_mul_eq_right hf).1 hef]
  have hpu : p * u = u := by rw [← hfu, ← mul_assoc, (hf.le_iff_mul_eq_right hp).1 hfp]
  set d := p - f
  have hd : IsStarProjection d := (hf.le_iff_isStarProjection_sub hp).1 hfp
  have hdu : d * u = 0 := by rw [sub_mul, hpu, hfu, sub_self]
  have hdp : d ≤ p := sub_le_self p hf.nonneg
  obtain ⟨a, ha, haM, hap, hda, hconj⟩ := exists_conj_eq_sub hp huM hup hpu hd
    (sub_mem hpM hfM) hdp hdu
  have hpa : p * a = a := (ha.le_iff_mul_eq_right hp).1 hap
  have hap' : a * p = a := (ha.le_iff_mul_eq_left hp).1 hap
  have hda' : d * a = d := (hd.le_iff_mul_eq_left ha).1 hda
  -- `u * a` implements `a ∼ a - d`.
  have hinit : star (u * a) * (u * a) = a := by
    rw [star_mul, ha.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star u), hup, hpa,
      ha.isIdempotentElem.eq]
  have hfinal : u * a * star (u * a) = a - d := by
    rw [star_mul, ha.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc u a a,
      ha.isIdempotentElem.eq, hconj]
  have h₁ : ProjectionEquivalent M a (a - d) := by
    simpa only [hinit, hfinal] using
      ProjectionEquivalent.of_isStarProjection_star_mul_self (mul_mem huM haM) (by rwa [hinit])
  -- The identity on `p - a` completes it to `p = a + (p - a) ∼ (a - d) + (p - a) = f`.
  have h₂ : ProjectionEquivalent M (p - a) (p - a) :=
    .refl ((ha.le_iff_isStarProjection_sub hp).1 hap) (sub_mem hpM haM)
  have hsum := h₁.add (by rw [mul_sub, hap', ha.isIdempotentElem.eq, sub_self])
    (by rw [sub_mul, mul_sub, mul_sub, hap', ha.isIdempotentElem.eq, hda',
      (hd.le_iff_mul_eq_left hp).1 hdp, sub_self, sub_self, sub_self]) h₂
  rwa [add_sub_cancel, sub_add_sub_cancel', sub_sub_cancel] at hsum

/-- **Schröder–Bernstein theorem for projections.** If `p ≼ q` and `q ≼ p` in `M`, then `p` and
`q` are Murray–von Neumann equivalent in `M`. -/
theorem ProjectionSubequivalent.antisymm {p q : H →L[ℂ] H} (hpq : ProjectionSubequivalent M p q)
    (hqp : ProjectionSubequivalent M q p) : ProjectionEquivalent M p q := by
  obtain ⟨-, -, q', hq'q, hpq'⟩ := projectionSubequivalent_iff_exists_projectionEquivalent.1 hpq
  obtain ⟨-, -, p', hp'p, hqp'⟩ := projectionSubequivalent_iff_exists_projectionEquivalent.1 hqp
  -- `p ∼ q' ≤ q ∼ p'` gives `p ∼ p''` for some `p'' ≤ p' ≤ p`.
  obtain ⟨p'', hp''p', hq'p''⟩ := hqp'.exists_le_projectionEquivalent_of_le
    hpq'.isStarProjection_right hpq'.mem_right hq'q
  exact ((hpq'.trans hq'p'').of_le_of_le hqp'.isStarProjection_right hqp'.mem_right hp''p'
    hp'p).trans hqp'.symm

/-- Murray–von Neumann equivalence is subequivalence in both directions. -/
theorem projectionEquivalent_iff_projectionSubequivalent_and {p q : H →L[ℂ] H} :
    ProjectionEquivalent M p q ↔ ProjectionSubequivalent M p q ∧ ProjectionSubequivalent M q p :=
  ⟨fun h => ⟨h.projectionSubequivalent, h.symm.projectionSubequivalent⟩,
    fun h => h.1.antisymm h.2⟩

end VonNeumannAlgebra
