/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.StrongConvergence
public import TauCeti.Analysis.VonNeumannAlgebra.Polar
public import TauCeti.Analysis.VonNeumannAlgebra.UltraweakClosure
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Ultraweakly closed ideals of a von Neumann algebra

For a concrete von Neumann algebra `M` and a projection `p ∈ M`, the left ideal `M p` generated
by `p` (`VonNeumannAlgebra.Projection.leftIdeal`) consists of the `x ∈ M` with `x p = x`, and it
is ultraweakly closed. Conversely, every ultraweakly closed left ideal `L` of `M` is of this form
for exactly one projection: the supremum of the projections lying in `L`.

The proof shows first that `L` contains the right support `(ker x)ᗮ.starProjection` of each of its
members `x`. Rescale `x* x` to a positive contraction `b ∈ L`; then `t = 1 - b` is a contraction
whose fixed vectors are exactly `ker x`, so by von Neumann's mean ergodic theorem the averages
`N⁻¹ ∑_{k < N} (1 - t ^ k)` converge strongly to `(ker x)ᗮ.starProjection`. Each of them lies in
`L`, since `1 - t ^ k = (∑_{i < k} t ^ i) b`, and they have norm at most `2`; on bounded sets
strong convergence implies ultraweak convergence, so the limit lies in `L`. Applying this to
`p + q` makes the projections of `L` an upward directed family, which converges strongly to its
supremum `P`, so `P ∈ L`; and every `x ∈ L` satisfies `x = x (ker x)ᗮ.starProjection = x P`.

The correspondence `p ↦ M p` is an order isomorphism between the projections of `M` and its
ultraweakly closed left ideals (`VonNeumannAlgebra.leftIdealOrderIso`). The ideal `M p` is
two-sided exactly when `p` is central, so the ultraweakly closed two-sided ideals correspond to
the central projections (`VonNeumannAlgebra.twoSidedIdealOrderIso`).

Left ideals are Mathlib's `Ideal M`, submodules of `M` over itself acting on the left. An ideal
is ultraweakly closed when its image in the ultraweak copy
`TauCeti.ContinuousLinearMapUltraweak ℂ H H` of the bounded operators is closed.

## Main declarations

* `VonNeumannAlgebra.Projection.leftIdeal`, `VonNeumannAlgebra.Projection.mem_leftIdeal`: the
  left ideal `M p`, consisting of the `x ∈ M` with `x p = x`.
* `VonNeumannAlgebra.Projection.isClosed_leftIdeal`: `M p` is ultraweakly closed.
* `VonNeumannAlgebra.Projection.leftIdeal_le_leftIdeal_iff`: `M p ≤ M q` if and only if `p ≤ q`.
* `VonNeumannAlgebra.starProjection_orthogonal_ker_mem_of_mem`: an ultraweakly closed left ideal
  contains the right support projection of each of its members.
* `VonNeumannAlgebra.existsUnique_eq_leftIdeal`: every ultraweakly closed left ideal is `M p` for a
  unique projection `p`.
* `VonNeumannAlgebra.leftIdealOrderIso`: the order isomorphism between projections of `M` and
  ultraweakly closed left ideals.
* `VonNeumannAlgebra.Projection.isTwoSided_leftIdeal_iff`: `M p` is two-sided if and only if `p`
  is central.
* `VonNeumannAlgebra.existsUnique_isCentralProjection_eq_leftIdeal`: every ultraweakly closed
  two-sided ideal is `M z` for a unique central projection `z`.
* `VonNeumannAlgebra.twoSidedIdealOrderIso`: the order isomorphism between central projections of
  `M` and ultraweakly closed two-sided ideals.

## References

* S. Sakai, *C\*-Algebras and W\*-Algebras*, Springer, 1971, §1.10.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Chapter II, Proposition 3.12.
-/

public section

open Filter TauCeti
open scoped Topology InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- If `ker y ≤ ker u`, then right multiplication by the projection onto `(ker y)ᗮ` fixes `u`. -/
private theorem mul_starProjection_orthogonal_ker_of_ker_le {u y : H →L[ℂ] H}
    (h : y.ker ≤ u.ker) : u * y.kerᗮ.starProjection = u := by
  ext ξ
  have hξ := y.ker.starProjection_add_starProjection_orthogonal ξ
  have h0 : u (y.ker.starProjection ξ) = 0 := h (y.ker.starProjection_apply_mem ξ)
  change u (y.kerᗮ.starProjection ξ) = u ξ
  conv_rhs => rw [← hξ, map_add, h0, zero_add]

/-- The kernel of a sum of two star projections is contained in the kernel of each summand. -/
private theorem ker_add_le_ker_left {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : (p + q).ker ≤ p.ker := by
  intro ξ hξ
  have hnorm : ∀ r : H →L[ℂ] H, IsStarProjection r → ⟪ξ, r ξ⟫_ℂ = (‖r ξ‖ ^ 2 : ℝ) := by
    intro r hr
    calc ⟪ξ, r ξ⟫_ℂ = ⟪ξ, r (r ξ)⟫_ℂ := by rw [← mul_apply_eq_comp, hr.isIdempotentElem.eq]
      _ = ⟪r ξ, r ξ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hr.isSelfAdjoint.star_eq]
      _ = _ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h0 : ⟪ξ, (p + q) ξ⟫_ℂ = 0 := by rw [show (p + q) ξ = 0 from hξ, inner_zero_right]
  rw [add_apply, inner_add_right, hnorm p hp, hnorm q hq] at h0
  have h0' : ‖p ξ‖ ^ 2 + ‖q ξ‖ ^ 2 = 0 := by exact_mod_cast h0
  have hpξ : ‖p ξ‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖q ξ‖]) (sq_nonneg _)
  simpa using hpξ

/-- A member of `M` that is a limit of an eventually norm-bounded net in an ultraweakly closed left
ideal `L`, pointwise on `H`, belongs to `L`. -/
private theorem mem_of_tendsto {L : Ideal M}
    (hL : IsClosed (ContinuousLinearMapUltraweak.ofCLM '' (((↑) : M → H →L[ℂ] H) '' L)))
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → M} (hf : ∀ᶠ i in l, f i ∈ L) {C : ℝ}
    (hC : ∀ᶠ i in l, ‖(f i : H →L[ℂ] H)‖ ≤ C) {x : M}
    (hx : ∀ ξ, Tendsto (fun i ↦ (f i : H →L[ℂ] H) ξ) l (𝓝 ((x : H →L[ℂ] H) ξ))) : x ∈ L := by
  have h : Tendsto (fun i ↦ ContinuousLinearMapUltraweak.ofCLM (f i : H →L[ℂ] H)) l
      (𝓝 (ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H))) := by
    refine (ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le
      (f := fun i ↦ ContinuousLinearMapUltraweak.ofCLM (f i : H →L[ℂ] H))
      (A := ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H)) hC).2 ?_
    refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun ξ η ↦ ?_
    exact tendsto_const_nhds.inner (hx ξ)
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ :=
    hL.mem_of_tendsto h (hf.mono fun i hi ↦ ⟨_, ⟨f i, hi, rfl⟩, rfl⟩)
  rwa [← Subtype.ext (ContinuousLinearMapUltraweak.ofCLM_injective hyx)]

/-- For a contraction `T`, the Cesàro means of `1 - T ^ k` have norm at most `2`. -/
private theorem norm_cesaro_one_sub_pow_le {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (N : ℕ) :
    ‖(N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, (1 - T ^ k)‖ ≤ 2 := by
  have hk : ∀ k, ‖1 - T ^ k‖ ≤ 2 := fun k ↦ by
    have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2 : ‖T ^ k‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using h1
      · exact (norm_pow_le' T hk).trans (pow_le_one₀ (norm_nonneg _) hT)
    linarith [norm_sub_le (1 : H →L[ℂ] H) (T ^ k)]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hN)]
  refine (norm_sum_le _ _).trans ?_
  simpa [mul_comm] using Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hk k

/-- For a contraction `T`, the Cesàro means of `1 - T ^ k` converge strongly to the projection
onto the orthogonal complement of the fixed vectors of `T`, by the mean ergodic theorem. -/
private theorem tendsto_cesaro_one_sub_pow {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (ξ : H) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, (1 - T ^ k)) ξ) atTop
      (𝓝 ((T.eqLocus (1 : H →L[ℂ] H))ᗮ.starProjection ξ)) := by
  have hlim := tendsto_const_nhds (x := ξ) |>.sub
    (T.tendsto_birkhoffAverage_orthogonalProjection hT ξ)
  rw [Submodule.coe_orthogonalProjectionOnto_apply] at hlim
  rw [Submodule.starProjection_orthogonal', sub_apply, one_apply_eq_self]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN', one_smul, sub_apply,
    one_apply_eq_self, smul_apply, sum_apply]
  simp only [birkhoffAverage, birkhoffSum, _root_.id, ← pow_apply_eq_iterate]

/-- **Right supports in ultraweakly closed left ideals.** If `L` is an ultraweakly closed left
ideal of a von Neumann algebra `M` and `x ∈ L`, then the projection onto `(ker x)ᗮ`, the right
support of `x`, belongs to `L`. -/
theorem starProjection_orthogonal_ker_mem_of_mem {L : Ideal M}
    (hL : IsClosed (ContinuousLinearMapUltraweak.ofCLM '' (((↑) : M → H →L[ℂ] H) '' L))) {x : M}
    (hx : x ∈ L) :
    (⟨(x : H →L[ℂ] H).kerᗮ.starProjection, starProjection_orthogonal_ker_mem x.property⟩ : M) ∈
      L := by
  set a : H →L[ℂ] H := star (x : H →L[ℂ] H) * x with ha_def
  set c : ℂ := (((‖a‖ + 1)⁻¹ : ℝ) : ℂ) with hc_def
  set b : M := c • (star x * x)
  set t : M := 1 - b with ht_def
  have hb_coe : (b : H →L[ℂ] H) = c • a := rfl
  have hbL : b ∈ L := Submodule.smul_of_tower_mem _ c (L.mul_mem_left _ hx)
  -- `t = 1 - b` is a contraction, because `b` is a positive contraction.
  have hb0 : 0 ≤ (b : H →L[ℂ] H) := by
    rw [hb_coe, hc_def, Complex.coe_smul]
    exact smul_nonneg (by positivity) (star_mul_self_nonneg _)
  have hb1 : (b : H →L[ℂ] H) ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ hb0, hb_coe, norm_smul, hc_def,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  have ht : ‖(t : H →L[ℂ] H)‖ ≤ 1 := by
    have ht0 : 0 ≤ (t : H →L[ℂ] H) := by simpa [ht_def] using hb1
    rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ ht0]
    simpa [ht_def] using hb0
  -- The fixed vectors of `t` are the vectors killed by `x`.
  have hfix : (t : H →L[ℂ] H).eqLocus (1 : H →L[ℂ] H) = (x : H →L[ℂ] H).ker := by
    have hc : c ≠ 0 := by rw [hc_def]; exact_mod_cast (by positivity : (‖a‖ + 1)⁻¹ ≠ 0)
    ext ξ
    rw [LinearMap.mem_eqLocus, ← (x : H →L[ℂ] H).ker_adjoint_comp_self]
    simp [ht_def, hb_coe, sub_eq_self, hc, ha_def, ContinuousLinearMap.star_eq_adjoint]
  -- The Cesàro means of `1 - t ^ k` lie in `L`, since `1 - t ^ k = (∑_{i < k} t ^ i) b`.
  let s : ℕ → M := fun N ↦ (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, (1 - t ^ k)
  have hs : ∀ N, (s N : H →L[ℂ] H) =
      (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, (1 - (t : H →L[ℂ] H) ^ k) := fun N ↦ by simp [s]
  have hsL : ∀ N, s N ∈ L := fun N ↦ Submodule.smul_of_tower_mem _ _ <| Submodule.sum_mem _
    fun k _ ↦ by
      rw [← geom_sum_mul_neg, ht_def, sub_sub_cancel]
      exact L.mul_mem_left _ hbL
  refine mem_of_tendsto hL (l := atTop) (Eventually.of_forall hsL)
    (Eventually.of_forall fun N ↦ hs N ▸ norm_cesaro_one_sub_pow_le ht N) fun ξ ↦ ?_
  have h := tendsto_cesaro_one_sub_pow ht ξ
  rw [Submodule.starProjection_congr (congrArg (Submodule.orthogonal (𝕜 := ℂ)) hfix)] at h
  simpa only [hs] using h

namespace Projection

/-- The left ideal `M p` generated by a projection `p` of `M`. -/
def leftIdeal (p : M.Projection) : Ideal M :=
  Ideal.span {⟨p, p.coe_mem⟩}

/-- The left ideal `M p` consists of the members `x` of `M` with `x p = x`. -/
theorem mem_leftIdeal {p : M.Projection} {x : M} : x ∈ p.leftIdeal ↔ (x : H →L[ℂ] H) * p = x := by
  rw [leftIdeal, Ideal.mem_span_singleton']
  refine ⟨?_, fun h ↦ ⟨x, Subtype.ext h⟩⟩
  rintro ⟨a, rfl⟩
  simp [mul_assoc]

/-- The generating projection belongs to its left ideal. -/
theorem mem_leftIdeal_self (p : M.Projection) : (⟨p, p.coe_mem⟩ : M) ∈ p.leftIdeal :=
  Ideal.mem_span_singleton_self _

/-- The left ideal generated by the zero projection is `⊥`. -/
@[simp]
theorem leftIdeal_bot : (⊥ : M.Projection).leftIdeal = ⊥ := by
  rw [leftIdeal, Ideal.span_singleton_eq_bot]
  exact Subtype.ext coe_bot

/-- The left ideal generated by the identity is all of `M`. -/
@[simp]
theorem leftIdeal_top : (⊤ : M.Projection).leftIdeal = ⊤ := by
  rw [leftIdeal, show (⟨_, coe_mem ⊤⟩ : M) = 1 from Subtype.ext coe_top]
  exact Ideal.span_singleton_one

/-- `M p ≤ M q` if and only if `p ≤ q`. -/
theorem leftIdeal_le_leftIdeal_iff {p q : M.Projection} : p.leftIdeal ≤ q.leftIdeal ↔ p ≤ q := by
  refine ⟨fun h ↦ le_iff_mul_eq_left.2 (mem_leftIdeal.1 (h p.mem_leftIdeal_self)),
    fun h x hx ↦ mem_leftIdeal.2 ?_⟩
  conv_lhs => rw [← mem_leftIdeal.1 hx]
  rw [mul_assoc, le_iff_mul_eq_left.1 h, mem_leftIdeal.1 hx]

/-- Distinct projections generate distinct left ideals. -/
theorem leftIdeal_injective : Function.Injective (leftIdeal : M.Projection → Ideal M) :=
  fun _ _ h ↦ le_antisymm (leftIdeal_le_leftIdeal_iff.1 h.le) (leftIdeal_le_leftIdeal_iff.1 h.ge)

/-- The left ideal `M p` is ultraweakly closed. -/
theorem isClosed_leftIdeal (p : M.Projection) :
    IsClosed (ContinuousLinearMapUltraweak.ofCLM '' (((↑) : M → H →L[ℂ] H) '' p.leftIdeal)) := by
  have heq : ContinuousLinearMapUltraweak.ofCLM '' (((↑) : M → H →L[ℂ] H) '' p.leftIdeal) =
      ContinuousLinearMapUltraweak.ofCLM '' (M : Set (H →L[ℂ] H)) ∩
        {A | A * ContinuousLinearMapUltraweak.ofCLM (p : H →L[ℂ] H) = A} := by
    ext A
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, x.property, rfl⟩, ContinuousLinearMapUltraweak.toCLM_injective
        (mem_leftIdeal.1 hx)⟩
    · rintro ⟨⟨y, hy, rfl⟩, hA⟩
      refine ⟨y, ⟨⟨y, hy⟩, mem_leftIdeal.2 ?_, rfl⟩, rfl⟩
      exact congrArg ContinuousLinearMapUltraweak.toCLM hA
  rw [heq]
  exact M.isClosed_image_ultraweakOfCLM.inter (isClosed_eq (continuous_mul_const _) continuous_id)

/-- The left ideal `M p` is two-sided if and only if `p` is a central projection. -/
theorem isTwoSided_leftIdeal_iff {p : M.Projection} :
    p.leftIdeal.IsTwoSided ↔ M.IsCentralProjection p := by
  refine ⟨fun h ↦ (isCentralProjection_iff_forall_commute M p).2
    ⟨p.isStarProjection, p.coe_mem, fun x hx ↦ ?_⟩, fun hp ↦ ⟨fun b ha ↦ ?_⟩⟩
  · -- `p x` and `p x*` lie in `M p`, so `p x p = p x` and `p x* p = p x*`; take adjoints.
    have h1 := mem_leftIdeal.1 (p.leftIdeal.mul_mem_right ⟨x, hx⟩ p.mem_leftIdeal_self)
    have h2 := mem_leftIdeal.1
      (p.leftIdeal.mul_mem_right ⟨star x, star_mem hx⟩ p.mem_leftIdeal_self)
    simp only [MulMemClass.coe_mul] at h1 h2
    have h3 := congrArg star h2
    simp only [star_mul, star_coe, star_star, ← mul_assoc] at h3
    exact h3.symm.trans h1 |>.symm
  · rw [mem_leftIdeal, MulMemClass.coe_mul, mul_assoc, ← (hp.commute b.property).eq, ← mul_assoc,
      mem_leftIdeal.1 ha]

end Projection

/-- **Ultraweakly closed left ideals.** Every ultraweakly closed left ideal `L` of a von Neumann
algebra `M` is `M p` for some projection `p ∈ M`, namely the supremum of the projections in `L`. -/
theorem exists_eq_leftIdeal {L : Ideal M}
    (hL : IsClosed (ContinuousLinearMapUltraweak.ofCLM '' (((↑) : M → H →L[ℂ] H) '' L))) :
    ∃ p : M.Projection, L = p.leftIdeal := by
  let S : Set M.Projection := {p | (⟨p, p.coe_mem⟩ : M) ∈ L}
  -- The right support of a member of `L` is a projection in `S`.
  let rs (x : M) : M.Projection := ⟨(x : H →L[ℂ] H).kerᗮ.starProjection,
    isStarProjection_starProjection, starProjection_orthogonal_ker_mem x.property⟩
  have hrs : ∀ x ∈ L, rs x ∈ S := fun x hx ↦ starProjection_orthogonal_ker_mem_of_mem hL hx
  -- `S` is directed: `p, q ≤ rs (p + q)`, because `ker (p + q) ≤ ker p ⊓ ker q`.
  have hdir : ∀ p ∈ S, ∀ q ∈ S, ∃ r ∈ S, p ≤ r ∧ q ≤ r := by
    intro p hp q hq
    refine ⟨rs (⟨p, p.coe_mem⟩ + ⟨q, q.coe_mem⟩), hrs _ (L.add_mem hp hq),
      Projection.le_iff_mul_eq_left.2 ?_, Projection.le_iff_mul_eq_left.2 ?_⟩
    · exact mul_starProjection_orthogonal_ker_of_ker_le
        (ker_add_le_ker_left p.isStarProjection q.isStarProjection)
    · refine mul_starProjection_orthogonal_ker_of_ker_le (y := (p : H →L[ℂ] H) + (q : H →L[ℂ] H)) ?_
      rw [add_comm]
      exact ker_add_le_ker_left q.isStarProjection p.isStarProjection
  refine ⟨sSup S, le_antisymm (fun x hx ↦ Projection.mem_leftIdeal.2 ?_) ?_⟩
  · -- Every `x ∈ L` satisfies `x = x (rs x) = x (rs x) (sSup S) = x (sSup S)`.
    have hx1 : (x : H →L[ℂ] H) * rs x = x :=
      mul_starProjection_orthogonal_ker_of_ker_le le_rfl
    conv_lhs => rw [← hx1]
    rw [mul_assoc, Projection.le_iff_mul_eq_left.1 (le_sSup (hrs x hx)), hx1]
  · -- `sSup S` is the strong limit of the directed family `S`, bounded in norm by `1`.
    rw [Projection.leftIdeal, Ideal.span_singleton_le_iff_mem]
    have h0 : (⟨((⊥ : M.Projection) : H →L[ℂ] H), Projection.coe_mem _⟩ : M) = 0 :=
      Subtype.ext Projection.coe_bot
    have : Nonempty S := ⟨⟨⊥, show _ ∈ L from h0 ▸ L.zero_mem⟩⟩
    have : IsDirected S (· ≤ ·) := ⟨fun p q ↦
      let ⟨r, hr, hpr, hqr⟩ := hdir p p.property q q.property
      ⟨⟨r, hr⟩, hpr, hqr⟩⟩
    have hlim := Projection.tendsto_iSup_of_monotone (p := fun i : S ↦ (i : M.Projection))
      fun _ _ h ↦ h
    rw [← sSup_eq_iSup'] at hlim
    exact mem_of_tendsto hL (f := fun i : S ↦ (⟨(i : M.Projection), Projection.coe_mem _⟩ : M))
      (Eventually.of_forall fun i ↦ i.property)
      (Eventually.of_forall fun i ↦ (i : M.Projection).isStarProjection.norm_le) hlim

/-- **Ultraweakly closed left ideals.** Every ultraweakly closed left ideal of a von Neumann
algebra `M` is `M p` for a unique projection `p ∈ M`. -/
theorem existsUnique_eq_leftIdeal {L : Ideal M}
    (hL : IsClosed (ContinuousLinearMapUltraweak.ofCLM '' (((↑) : M → H →L[ℂ] H) '' L))) :
    ∃! p : M.Projection, L = p.leftIdeal :=
  let ⟨p, hp⟩ := exists_eq_leftIdeal hL
  ⟨p, hp, fun _ hq ↦ Projection.leftIdeal_injective (hq.symm.trans hp)⟩

variable (M) in
/-- The projections of a von Neumann algebra `M` are order isomorphic to its ultraweakly closed
left ideals, by `p ↦ M p`. -/
noncomputable def leftIdealOrderIso : M.Projection ≃o
    {L : Ideal M //
      IsClosed (ContinuousLinearMapUltraweak.ofCLM '' (((↑) : M → H →L[ℂ] H) '' L))} :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun p ↦ ⟨p.leftIdeal, p.isClosed_leftIdeal⟩)
      fun _ _ ↦ Projection.leftIdeal_le_leftIdeal_iff)
    fun L ↦ let ⟨p, hp⟩ := exists_eq_leftIdeal L.property; ⟨p, Subtype.ext hp.symm⟩

@[simp]
theorem coe_leftIdealOrderIso_apply (p : M.Projection) :
    (leftIdealOrderIso M p : Ideal M) = p.leftIdeal :=
  (rfl)

/-- **Ultraweakly closed two-sided ideals.** Every ultraweakly closed two-sided ideal of a von
Neumann algebra `M` is `M z` for a unique central projection `z`. -/
theorem existsUnique_isCentralProjection_eq_leftIdeal {L : Ideal M} [L.IsTwoSided]
    (hL : IsClosed (ContinuousLinearMapUltraweak.ofCLM '' (((↑) : M → H →L[ℂ] H) '' L))) :
    ∃! z : M.Projection, M.IsCentralProjection z ∧ L = z.leftIdeal := by
  obtain ⟨z, hz, hz_uniq⟩ := existsUnique_eq_leftIdeal hL
  refine ⟨z, ⟨Projection.isTwoSided_leftIdeal_iff.1 (hz ▸ inferInstance), hz⟩,
    fun w hw ↦ hz_uniq w hw.2⟩

variable (M) in
/-- The central projections of a von Neumann algebra `M` are order isomorphic to its ultraweakly
closed two-sided ideals, by `z ↦ M z`. -/
noncomputable def twoSidedIdealOrderIso :
    {z : M.Projection // M.IsCentralProjection z} ≃o
      {L : Ideal M //
        IsClosed (ContinuousLinearMapUltraweak.ofCLM '' (((↑) : M → H →L[ℂ] H) '' L)) ∧
          L.IsTwoSided} :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun z ↦ ⟨z.val.leftIdeal, z.val.isClosed_leftIdeal,
        Projection.isTwoSided_leftIdeal_iff.2 z.property⟩)
      fun _ _ ↦ Projection.leftIdeal_le_leftIdeal_iff)
    fun L ↦
      haveI := L.property.2
      let ⟨z, hz, _⟩ := existsUnique_isCentralProjection_eq_leftIdeal L.property.1
      ⟨⟨z, hz.1⟩, Subtype.ext hz.2.symm⟩

@[simp]
theorem coe_twoSidedIdealOrderIso_apply (z : {z : M.Projection // M.IsCentralProjection z}) :
    (twoSidedIdealOrderIso M z : Ideal M) = z.val.leftIdeal :=
  (rfl)

end VonNeumannAlgebra
