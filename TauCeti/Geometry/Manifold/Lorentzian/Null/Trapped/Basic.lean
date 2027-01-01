/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.NormalPlane
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Expansion

/-!
# Trapped, marginally trapped and untrapped surfaces

Let `F : S → M` be a spacelike immersion of codimension two into a manifold with a Lorentzian metric
`g`, a time orientation `τ` and a covariant derivative `∇`, usually the Levi-Civita connection. The
*null expansions* of `F` at `y` are the values of its expansion `θ`
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.normalExpansion`) on the future-directed null normal
vectors at `y`. These vectors form two rays, and `θ` is linear, so on each ray its sign is constant.
At `y` the surface is

* *trapped* if `θ` is negative on both rays;
* *marginally trapped* if `θ` is zero on one ray and negative on the other;
* *untrapped* if `θ` is positive on one ray and negative on the other.

Each condition includes that `F` is spacelike of codimension two at `y`: `dim S + 2 = dim M`, and
the induced form is positive definite at `y`. Otherwise there may be no future-directed null normal
vector, as for a spacelike hypersurface, and a condition on all of them would be empty.

These definitions do not mention an order of the two rays or a normalization of the vectors. For a
normalized pair `p`, `q` of null normals, `θ(p) θ(q) = -g(H, H)` with the trace `H` of the second
fundamental form. Hence the surface is trapped, marginally trapped or untrapped at `y` exactly when
`-H` is future-directed timelike, future-directed null, or spacelike and nonzero. The remaining
cases are `H = 0` and those in which `H` itself is future-directed causal; the latter are the first
two conditions for the opposite time orientation.

Some authors call a surface marginally trapped as soon as the expansion of one ray vanishes, without
a condition on the other.

## Main definitions

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`:

* `IsTrappedAt`, `IsMarginallyTrappedAt`, `IsUntrappedAt`: the three conditions at a point.

## Main results

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`:

* `IsNullNormalPair.isTrappedAt_iff`, `IsNullNormalPair.isMarginallyTrappedAt_iff` and
  `IsNullNormalPair.isUntrappedAt_iff`: the conditions in terms of the expansions of a normalized
  pair.
* `IsNullNormalPair.normalExpansion_mul_normalExpansion`: `θ(p) θ(q) = -g(H, H)`.
* `isTrappedAt_iff_isFutureTimelike`, `isMarginallyTrappedAt_iff_isFutureNullNormal` and
  `isUntrappedAt_iff_apply_self_pos`: the conditions in terms of `H`.
* `isTrappedAt_or_isTrappedAt_neg_iff`: the surface is trapped for one of the two opposite time
  orientations exactly when `H` is timelike.
* `isTrappedAt_neg_iff`, `isMarginallyTrappedAt_neg_iff` and `isUntrappedAt_neg_iff`: the conditions
  for the opposite time orientation.
* `IsTrappedAt.not_isMarginallyTrappedAt`, `IsTrappedAt.not_isUntrappedAt` and
  `IsMarginallyTrappedAt.not_isUntrappedAt`: the three conditions exclude each other.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, §3.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J 2 S] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} (τ : g.TimeOrientation)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (F : S → M) (y : S)

/-! ### The three conditions -/

variable (J) in
/-- A surface `F` is **trapped at `y`** if it is spacelike of codimension two at `y`, and its
expansion in the direction of every future-directed null normal vector at `y` is negative. There are
two rays of such vectors, see `IsNullNormalPair.isTrappedAt_iff`. -/
@[mk_iff]
structure IsTrappedAt : Prop where
  /-- The source has codimension two. -/
  finrank_add_two : finrank ℝ E' + 2 = finrank ℝ E
  /-- The induced form is positive definite at the point. -/
  posDef : (g.val.inducedForm J F y).toQuadraticMap.PosDef
  /-- The expansion is negative on all future-directed null normal vectors. -/
  normalExpansion_neg (v : TangentSpace I (F y)) (hv : τ.IsFutureNullNormal J F y v) :
    g.val.normalExpansion J cov F y v < 0

variable (J) in
/-- A surface `F` is **marginally trapped at `y`** if it is spacelike of codimension two at `y`, and
its expansion is zero in the direction of one future-directed null normal vector at `y`, and
negative in the direction of another. -/
@[mk_iff]
structure IsMarginallyTrappedAt : Prop where
  /-- The source has codimension two. -/
  finrank_add_two : finrank ℝ E' + 2 = finrank ℝ E
  /-- The induced form is positive definite at the point. -/
  posDef : (g.val.inducedForm J F y).toQuadraticMap.PosDef
  /-- The expansion is zero on one future-directed null normal vector and negative on another. -/
  exists_normalExpansion : ∃ v w, τ.IsFutureNullNormal J F y v ∧ τ.IsFutureNullNormal J F y w ∧
    g.val.normalExpansion J cov F y v = 0 ∧ g.val.normalExpansion J cov F y w < 0

variable (J) in
/-- A surface `F` is **untrapped at `y`** if it is spacelike of codimension two at `y`, and its
expansion is positive in the direction of one future-directed null normal vector at `y`, and
negative in the direction of another. -/
@[mk_iff]
structure IsUntrappedAt : Prop where
  /-- The source has codimension two. -/
  finrank_add_two : finrank ℝ E' + 2 = finrank ℝ E
  /-- The induced form is positive definite at the point. -/
  posDef : (g.val.inducedForm J F y).toQuadraticMap.PosDef
  /-- The expansion is positive on one future-directed null normal vector and negative on
  another. -/
  exists_normalExpansion : ∃ v w, τ.IsFutureNullNormal J F y v ∧ τ.IsFutureNullNormal J F y w ∧
    0 < g.val.normalExpansion J cov F y v ∧ g.val.normalExpansion J cov F y w < 0

variable {τ cov F y}

/-- A surface is not both trapped and marginally trapped at a point. -/
theorem IsTrappedAt.not_isMarginallyTrappedAt (h : τ.IsTrappedAt J cov F y) :
    ¬τ.IsMarginallyTrappedAt J cov F y :=
  fun ⟨_, _, v, _, hv, _, hv0, _⟩ ↦ (h.normalExpansion_neg v hv).ne hv0

/-- A surface is not both trapped and untrapped at a point. -/
theorem IsTrappedAt.not_isUntrappedAt (h : τ.IsTrappedAt J cov F y) :
    ¬τ.IsUntrappedAt J cov F y :=
  fun ⟨_, _, v, _, hv, _, hv0, _⟩ ↦ (h.normalExpansion_neg v hv).not_gt hv0

/-! ### The opposite time orientation -/

/-- A surface is trapped for the opposite time orientation exactly when it is spacelike of
codimension two and its expansion is positive on all future-directed null normal vectors. -/
theorem isTrappedAt_neg_iff : (-τ).IsTrappedAt J cov F y ↔
    finrank ℝ E' + 2 = finrank ℝ E ∧ (g.val.inducedForm J F y).toQuadraticMap.PosDef ∧
      ∀ v, τ.IsFutureNullNormal J F y v → 0 < g.val.normalExpansion J cov F y v := by
  rw [isTrappedAt_iff, (Equiv.neg (TangentSpace I (F y))).forall_congr_left]
  simp [isFutureNullNormal_neg_iff]

/-- A surface is marginally trapped for the opposite time orientation exactly when it is spacelike
of codimension two and its expansion is zero on one future-directed null normal vector and positive
on another. -/
theorem isMarginallyTrappedAt_neg_iff : (-τ).IsMarginallyTrappedAt J cov F y ↔
    finrank ℝ E' + 2 = finrank ℝ E ∧ (g.val.inducedForm J F y).toQuadraticMap.PosDef ∧
      ∃ v w, τ.IsFutureNullNormal J F y v ∧ τ.IsFutureNullNormal J F y w ∧
        g.val.normalExpansion J cov F y v = 0 ∧ 0 < g.val.normalExpansion J cov F y w := by
  rw [isMarginallyTrappedAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, w, hv, hw, hv0, hw0⟩
    exact ⟨-v, -w, isFutureNullNormal_neg_iff.1 hv, isFutureNullNormal_neg_iff.1 hw,
      by simpa using hv0, by simpa using hw0⟩
  · rintro ⟨v, w, hv, hw, hv0, hw0⟩
    exact ⟨-v, -w, isFutureNullNormal_neg_iff.2 (by rwa [neg_neg]),
      isFutureNullNormal_neg_iff.2 (by rwa [neg_neg]), by simpa using hv0, by simpa using hw0⟩

/-- Whether a surface is untrapped does not depend on the choice between two opposite time
orientations. -/
@[simp]
theorem isUntrappedAt_neg_iff : (-τ).IsUntrappedAt J cov F y ↔ τ.IsUntrappedAt J cov F y := by
  have key {σ : g.TimeOrientation} (h : σ.IsUntrappedAt J cov F y) :
      (-σ).IsUntrappedAt J cov F y := by
    obtain ⟨hdim, hpos, v, w, hv, hw, hv0, hw0⟩ := h
    exact ⟨hdim, hpos, -w, -v, isFutureNullNormal_neg_iff.2 (by rwa [neg_neg]),
      isFutureNullNormal_neg_iff.2 (by rwa [neg_neg]), by simpa using hw0, by simpa using hv0⟩
  exact ⟨fun h ↦ neg_neg τ ▸ key h, key⟩

/-! ### In terms of a normalized pair of null normals -/

section CodimTwo

variable (hdim : finrank ℝ E' + 2 = finrank ℝ E)
  (hpos : (g.val.inducedForm J F y).toQuadraticMap.PosDef)
  {p q : TangentSpace I (F y)}
include hdim hpos

namespace IsNullNormalPair

variable (h : τ.IsNullNormalPair J F y p q)
include h

/-- The product of the two null expansions of a normalized pair is minus the square of the trace of
the second fundamental form. -/
theorem normalExpansion_mul_normalExpansion :
    g.val.normalExpansion J cov F y p * g.val.normalExpansion J cov F y q =
      -g (F y) (g.val.traceSecondFundamentalForm J cov F y)
        (g.val.traceSecondFundamentalForm J cov F y) := by
  rw [h.apply_self_eq_neg_mul hdim hpos (g.val.traceSecondFundamentalForm_mem J cov F y),
    ContMDiffNondegenerateMetric.normalExpansion_apply,
    ContMDiffNondegenerateMetric.normalExpansion_apply, val_apply, g.apply_comm _ p,
    g.apply_comm _ q]
  ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J 2 S] in
/-- A linear form on a future-directed null normal vector is a positive multiple of its value on one
of the two vectors of a normalized pair. -/
private theorem exists_pos_apply_eq (θ : TangentSpace I (F y) →L[ℝ] ℝ) {v : TangentSpace I (F y)}
    (hv : τ.IsFutureNullNormal J F y v) : ∃ c : ℝ, 0 < c ∧ (θ v = c * θ p ∨ θ v = c * θ q) := by
  obtain ⟨c, hc, hv⟩ := (h.isFutureNullNormal_iff hdim hpos).1 hv
  exact ⟨c, hc, hv.imp (by rintro rfl; simp) (by rintro rfl; simp)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J 2 S] in
/-- Let `R` and `T` be conditions on real numbers that exclude each other and do not change under
multiplication by positive numbers. A linear form satisfies `R` on one future-directed null normal
vector and `T` on another exactly when it does so on the two vectors of a normalized pair, in one of
the two orders. -/
private theorem exists_isFutureNullNormal_and_iff (θ : TangentSpace I (F y) →L[ℝ] ℝ)
    {R T : ℝ → Prop} (hR : ∀ {c t : ℝ}, 0 < c → (R (c * t) ↔ R t))
    (hT : ∀ {c t : ℝ}, 0 < c → (T (c * t) ↔ T t)) (hRT : ∀ {t : ℝ}, R t → ¬T t) :
    (∃ v w, τ.IsFutureNullNormal J F y v ∧ τ.IsFutureNullNormal J F y w ∧ R (θ v) ∧ T (θ w)) ↔
      R (θ p) ∧ T (θ q) ∨ T (θ p) ∧ R (θ q) := by
  constructor
  · rintro ⟨v, w, hv, hw, hRv, hTw⟩
    obtain ⟨c, hc, hv⟩ := h.exists_pos_apply_eq hdim hpos θ hv
    obtain ⟨d, hd, hw⟩ := h.exists_pos_apply_eq hdim hpos θ hw
    rcases hv with hv | hv <;> rcases hw with hw | hw <;> rw [hv, hR hc] at hRv <;>
      rw [hw, hT hd] at hTw <;> have := hRT hRv <;> tauto
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨p, q, h.left, h.right, h1, h2⟩
    · exact ⟨q, p, h.right, h.left, h2, h1⟩

/-- A surface is trapped exactly when both expansions of a normalized pair of null normals are
negative. -/
theorem isTrappedAt_iff : τ.IsTrappedAt J cov F y ↔
    g.val.normalExpansion J cov F y p < 0 ∧ g.val.normalExpansion J cov F y q < 0 := by
  refine ⟨fun ht ↦ ⟨ht.normalExpansion_neg p h.left, ht.normalExpansion_neg q h.right⟩,
    fun ⟨hp, hq⟩ ↦ ⟨hdim, hpos, fun v hv ↦ ?_⟩⟩
  obtain ⟨c, hc, hv | hv⟩ := h.exists_pos_apply_eq hdim hpos (g.val.normalExpansion J cov F y) hv
  · exact hv ▸ mul_neg_of_pos_of_neg hc hp
  · exact hv ▸ mul_neg_of_pos_of_neg hc hq

/-- A surface is marginally trapped exactly when one expansion of a normalized pair of null normals
is zero and the other is negative. -/
theorem isMarginallyTrappedAt_iff : τ.IsMarginallyTrappedAt J cov F y ↔
    g.val.normalExpansion J cov F y p = 0 ∧ g.val.normalExpansion J cov F y q < 0 ∨
      g.val.normalExpansion J cov F y p < 0 ∧ g.val.normalExpansion J cov F y q = 0 := by
  rw [TimeOrientation.isMarginallyTrappedAt_iff, and_iff_right hdim, and_iff_right hpos]
  exact h.exists_isFutureNullNormal_and_iff hdim hpos _ (R := (· = 0)) (T := (· < 0))
    (fun hc ↦ mul_eq_zero_iff_left hc.ne')
    (fun hc ↦ by rw [← smul_eq_mul, smul_neg_iff_of_pos_left hc]) fun h0 ↦ h0.not_lt

/-- A surface is untrapped exactly when the two expansions of a normalized pair of null normals have
opposite signs. -/
theorem isUntrappedAt_iff : τ.IsUntrappedAt J cov F y ↔
    g.val.normalExpansion J cov F y p * g.val.normalExpansion J cov F y q < 0 := by
  rw [mul_neg_iff, TimeOrientation.isUntrappedAt_iff, and_iff_right hdim, and_iff_right hpos]
  exact h.exists_isFutureNullNormal_and_iff hdim hpos _ (R := (0 < ·)) (T := (· < 0))
    (fun hc ↦ mul_pos_iff_of_pos_left hc)
    (fun hc ↦ by rw [← smul_eq_mul, smul_neg_iff_of_pos_left hc]) fun h0 ↦ h0.not_gt

end IsNullNormalPair

/-! ### In terms of the trace of the second fundamental form -/

omit hdim hpos in
/-- The pairing of `-H` with a vector is its expansion. -/
private theorem apply_neg_traceSecondFundamentalForm (v : TangentSpace I (F y)) :
    g (F y) (-g.val.traceSecondFundamentalForm J cov F y) v =
      g.val.normalExpansion J cov F y v := by
  rw [ContMDiffNondegenerateMetric.normalExpansion_apply, val_apply, map_neg, neg_apply]

/-- A surface is trapped at `y` exactly when minus the trace of its second fundamental form is
future-directed timelike. -/
theorem isTrappedAt_iff_isFutureTimelike : τ.IsTrappedAt J cov F y ↔
    τ.IsFutureTimelike (-g.val.traceSecondFundamentalForm J cov F y) := by
  obtain ⟨p, q, h⟩ := τ.exists_isNullNormalPair hdim hpos
  refine ⟨fun ht ↦ ?_, fun ht ↦ ⟨hdim, hpos, fun v hv ↦ ?_⟩⟩
  · obtain ⟨hp, hq⟩ := (h.isTrappedAt_iff hdim hpos).1 ht
    have hH : (g (F y)).toBilinForm.IsTimelike
        (-g.val.traceSecondFundamentalForm J cov F y) := by
      have h1 := h.normalExpansion_mul_normalExpansion (cov := cov) hdim hpos
      have h2 := mul_pos_of_neg_of_neg hp hq
      rw [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply, map_neg,
        map_neg, neg_apply, neg_neg]
      linarith
    refine isFutureTimelike_iff.2
      ⟨hH, h.isFutureTimelike_add.isFutureCausal_iff.2 ⟨hH.isCausal, ?_⟩⟩
    rw [apply_neg_traceSecondFundamentalForm, map_add]
    exact add_neg hp hq
  · rw [← apply_neg_traceSecondFundamentalForm, g.apply_comm]
    exact hv.isFutureCausal.apply_neg ht

/-- A surface is trapped at `y` for one of the two opposite time orientations exactly when the trace
of its second fundamental form is timelike. -/
theorem isTrappedAt_or_isTrappedAt_neg_iff :
    τ.IsTrappedAt J cov F y ∨ (-τ).IsTrappedAt J cov F y ↔
      g (F y) (g.val.traceSecondFundamentalForm J cov F y)
        (g.val.traceSecondFundamentalForm J cov F y) < 0 := by
  have hself : (g (F y)).toBilinForm.IsTimelike (-g.val.traceSecondFundamentalForm J cov F y) ↔
      g (F y) (g.val.traceSecondFundamentalForm J cov F y)
        (g.val.traceSecondFundamentalForm J cov F y) < 0 := by
    rw [LinearMap.BilinForm.isTimelike_iff]
    simp
  rw [isTrappedAt_iff_isFutureTimelike hdim hpos, isTrappedAt_iff_isFutureTimelike hdim hpos]
  refine ⟨fun h ↦ hself.1 (h.elim (·.isTimelike) (·.isTimelike)), fun h ↦ ?_⟩
  rw [isFutureTimelike_neg_iff_not (hself.2 h)]
  exact em _

/-- A surface is marginally trapped at `y` exactly when minus the trace of its second fundamental
form is a future-directed null vector. -/
theorem isMarginallyTrappedAt_iff_isFutureNullNormal : τ.IsMarginallyTrappedAt J cov F y ↔
    τ.IsFutureNullNormal J F y (-g.val.traceSecondFundamentalForm J cov F y) := by
  obtain ⟨p, q, h⟩ := τ.exists_isNullNormalPair hdim hpos
  have hmul := h.normalExpansion_mul_normalExpansion (cov := cov) hdim hpos
  have hadd : g (F y) (-g.val.traceSecondFundamentalForm J cov F y) (p + q) =
      g.val.normalExpansion J cov F y p + g.val.normalExpansion J cov F y q := by
    rw [apply_neg_traceSecondFundamentalForm, map_add]
  have hself : g (F y) (-g.val.traceSecondFundamentalForm J cov F y)
      (-g.val.traceSecondFundamentalForm J cov F y) =
        -(g.val.normalExpansion J cov F y p * g.val.normalExpansion J cov F y q) := by
    rw [hmul]
    simp
  rw [h.isMarginallyTrappedAt_iff hdim hpos]
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have h0 : g (F y) (-g.val.traceSecondFundamentalForm J cov F y)
        (-g.val.traceSecondFundamentalForm J cov F y) = 0 := by
      rw [hself]
      rcases ht with ht | ht <;> simp [ht]
    have hneg : g (F y) (-g.val.traceSecondFundamentalForm J cov F y) (p + q) < 0 := by
      rw [hadd]
      rcases ht with ht | ht <;> simp [ht]
    refine isFutureNullNormal_iff.2 ⟨neg_mem (g.val.traceSecondFundamentalForm_mem J cov F y), h0,
      h.isFutureTimelike_add.isFutureCausal_iff_apply_self_nonpos.2 ⟨h0.le, hneg⟩⟩
  · have h0 := ht.apply_self
    have hneg := ht.isFutureCausal.apply_neg h.isFutureTimelike_add
    rw [hself, neg_eq_zero, mul_eq_zero] at h0
    rw [hadd] at hneg
    rcases h0 with h0 | h0 <;> rw [h0] at hneg ⊢ <;> simpa using hneg

/-- A surface is untrapped at `y` exactly when the trace of its second fundamental form is spacelike
and nonzero. -/
theorem isUntrappedAt_iff_apply_self_pos : τ.IsUntrappedAt J cov F y ↔
    0 < g (F y) (g.val.traceSecondFundamentalForm J cov F y)
      (g.val.traceSecondFundamentalForm J cov F y) := by
  obtain ⟨p, q, h⟩ := τ.exists_isNullNormalPair hdim hpos
  rw [h.isUntrappedAt_iff hdim hpos, h.normalExpansion_mul_normalExpansion hdim hpos, neg_lt_zero]

end CodimTwo

/-- A surface is not both marginally trapped and untrapped at a point. -/
theorem IsMarginallyTrappedAt.not_isUntrappedAt (h : τ.IsMarginallyTrappedAt J cov F y) :
    ¬τ.IsUntrappedAt J cov F y := by
  have h0 := ((isMarginallyTrappedAt_iff_isFutureNullNormal h.finrank_add_two h.posDef).1
    h).apply_self
  rw [map_neg, map_neg, neg_apply, neg_neg] at h0
  rw [isUntrappedAt_iff_apply_self_pos h.finrank_add_two h.posDef, h0]
  exact lt_irrefl 0

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
