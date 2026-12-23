/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FrameChange
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Holomorphic
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.IsolatedZero
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# The local index of a holomorphic map is its order of vanishing

Orient `ℂ`, regarded as a real manifold of dimension `2`, by a homological orientation `o`
(`TauCeti.HomologicalOrientation ℂ ℂ 2`), and use the same orientation on the source and the target
of a continuous map `f : ℂ → ℂ`, so that no choice of orientation enters. The topological local
index `o.localIndex o f z₀` (`TauCeti.HomologicalOrientation.localIndex`) of a map which is
analytic at `z₀` is the order of vanishing of `f - f z₀` at `z₀`
(`TauCeti.HomologicalOrientation.localIndex_eq_analyticOrderNatAt_sub`). In particular the local
index of a holomorphic map at `z₀` is positive exactly when the map is not constant near `z₀`
(`TauCeti.HomologicalOrientation.localIndex_pos_iff_of_analyticAt`): the zeros of a holomorphic
function which is not locally constant carry positive topological multiplicities, which are the
zero orders. This is
the input that compares the zero orders of a holomorphic section with its topological local
indices, and so with the signed count of the zeros of a transverse section.

At a point where `f` is complex differentiable with nonzero derivative `c`, its real derivative is
multiplication by `c`, of determinant `‖c‖² > 0`, so the local index is `1`
(`TauCeti.HomologicalOrientation.localIndex_eq_one_of_hasDerivAt`). This is not true of every map
with invertible derivative: complex conjugation has local index `-1`
(`TauCeti.HomologicalOrientation.localIndex_conj`), so the statements here depend on `f` being
holomorphic, not only on the orientation being the same on both sides.

A continuous nonvanishing factor does not change the local index: if `f = v * σ` near a zero `z₀`
of `σ`, with `v` continuous and nonzero at `z₀` and `σ` analytic at `z₀`, then by Rouché's principle
(`TauCeti.HomologicalOrientation.localIndex_eq_of_norm_sub_lt`) `f` has the local index of a
monomial `c * (z - z₀) ^ m`, where `m` is the order of `σ`
(`TauCeti.HomologicalOrientation.localIndex_eq_of_eventually_eq_mul_pow`,
`TauCeti.HomologicalOrientation.localIndex_eq_analyticOrderNatAt_of_eventually_eq_mul`). This is
how the zeros of solutions of linear Cauchy–Riemann equations, which the similarity principle writes
in this form, acquire positive multiplicities: such a zero has positive local index unless the map
vanishes identically near it
(`TauCeti.HomologicalOrientation.localIndex_comap_pos_of_eventually_eq_mul`).

The same statements hold for a map `f : M → N` read near a point `x` through open embeddings
`j : M → ℂ` and `k : N → ℂ`, oriented by pulling back `o`, as a map `φ : ℂ → ℂ` with
`φ (j z) = k (f z)` near `x`, such as a holomorphic function on a domain or a map of Riemann
surfaces read in local coordinates
(`TauCeti.HomologicalOrientation.localIndex_comap_eq_analyticOrderNatAt_sub`): the local index
is computed for a map of `ℂ` agreeing with `φ` near `j x`
(`TauCeti.HomologicalOrientation.exists_eventuallyEq_and_localIndex_comap_eq`).

The proof of the general statement counts preimages. Choose a closed disc `D` around `z₀` on which
`f` is analytic, `z₀` is the only solution of `f z = f z₀`, and `f'` vanishes nowhere except
possibly at `z₀`. The local index of `f` at `z₀` is then the number of solutions in the disc of
`f z = w`, for any value `w` close to `f z₀` at whose solutions `f'` does not vanish
(`TauCeti.HomologicalOrientation.localIndex_eq_ncard_of_hasFDerivAt`). For `w ≠ f z₀` these are
the `m` distinct simple solutions of `f z = w` in the disc, with `m` the order of `f - f z₀` at
`z₀` (`TauCeti.localDegree_card`, a Rouché argument).

For a continuous map `g : M → ℂ` on any surface `M`, vanishing at `x`, the power law of the
local index holds with no analyticity: `g ^ m` has `m` times the local index of `g` at `x`
(`TauCeti.HomologicalOrientation.localIndex_pow_of_apply_eq_zero`), by multiplicativity of local
indices under composition with `z ↦ z ^ m`, and so does any map equal near `x` to `u * g ^ m`,
for `m ≠ 0` and `u` continuous and nonzero at `x`
(`TauCeti.HomologicalOrientation.localIndex_eq_mul_localIndex_of_eventually_eq_mul_pow`),
multiplication by `u` being a change of frame of `ℂ` of positive determinant. This is the local
index of a section vanishing to order `m` along the zero set of a defining function `g`.

## Main results

* `TauCeti.HomologicalOrientation.localIndex_eq_one_of_hasDerivAt`: at a point with nonzero
  complex derivative the local index is `1`.
* `TauCeti.HomologicalOrientation.localIndex_eq_analyticOrderNatAt_sub`: the local index of a map
  analytic at `z₀` is the order of vanishing of `f - f z₀` at `z₀`.
* `TauCeti.HomologicalOrientation.localIndex_pos_iff_of_analyticAt`: it is positive exactly when
  `f` is not constant near `z₀`.
* `TauCeti.HomologicalOrientation.localIndex_pow`: `z ↦ z ^ m` has local index `m` at `0`.
* `TauCeti.HomologicalOrientation.localIndex_pow_of_apply_eq_zero`,
  `TauCeti.HomologicalOrientation.localIndex_eq_mul_localIndex_of_eventually_eq_mul_pow`: for
  `g : M → ℂ` vanishing at `x`, `g ^ m` and any map equal near `x` to `u * g ^ m`, with `u`
  continuous and nonzero at `x` and `m ≠ 0`, have `m` times the local index of `g` at `x`.
* `TauCeti.HomologicalOrientation.localIndex_eq_of_eventually_eq_mul_pow`: a map which is near `z₀`
  the power `(z - z₀) ^ m`, `m ≠ 0`, times a factor continuous and nonzero at `z₀` has local index
  `m` at `z₀`.
* `TauCeti.HomologicalOrientation.localIndex_eq_analyticOrderNatAt_of_eventually_eq_mul`: the local
  index at `z₀` of a map which is near `z₀` a holomorphic map `σ` vanishing at `z₀` times a factor
  continuous and nonzero at `z₀` is the order of vanishing of `σ`.
* `TauCeti.HomologicalOrientation.localIndex_conj`: complex conjugation has local index `-1`.
* `TauCeti.HomologicalOrientation.localIndex_comap_eq_one_of_hasDerivAt`,
  `TauCeti.HomologicalOrientation.localIndex_comap_eq_analyticOrderNatAt_sub`,
  `TauCeti.HomologicalOrientation.localIndex_comap_pos_iff_of_analyticAt`,
  `TauCeti.HomologicalOrientation.localIndex_comap_eq_analyticOrderNatAt_of_eventually_eq_mul`: the
  same for maps read through open embeddings into `ℂ`, such as maps between open subsets of `ℂ`.
* `TauCeti.HomologicalOrientation.localIndex_comap_pos_of_eventually_eq_mul`: a zero of such a
  product, read through open embeddings, has positive local index unless the map vanishes
  identically near it.

## References

* L. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill, 1979, Chapter 4, §3.3 (the local
  mapping theorem).
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VIII, §4 (the degree as a
  sum of local indices).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (orientation and the sign of the Jacobian).
-/

public section

noncomputable section

open Complex Filter Metric Module Set Topology

namespace TauCeti

namespace HomologicalOrientation

variable (o : HomologicalOrientation ℂ ℂ 2)

/-- **Local index at a point with nonzero complex derivative is `1`.** If `f` is complex
differentiable at `z` with nonzero derivative `c`, its local index at `z` is `1`: the real
derivative is multiplication by `c`, whose Jacobian determinant `‖c‖²` is positive. -/
theorem localIndex_eq_one_of_hasDerivAt {f : C(ℂ, ℂ)} {c z : ℂ} (hf : HasDerivAt f c z)
    (hc : c ≠ 0) : o.localIndex o f z = 1 :=
  o.localIndex_eq_one_of_hasFDerivAt finrank_real_complex hf.hasFDerivAt
    (smul_left_injective ℂ hc)

/-- **Complex conjugation reverses orientation**: it has local index `-1` at every point, for the
same orientation of `ℂ` on source and target. -/
@[simp]
theorem localIndex_conj (z : ℂ) :
    o.localIndex o ⟨starRingEnd ℂ, continuous_conj⟩ z = -1 := by
  have hdet : (conjCLE : ℂ →L[ℝ] ℂ).det = -1 := by simp [ContinuousLinearMap.det]
  have hderiv : HasFDerivAt (starRingEnd ℂ) (conjCLE : ℂ →L[ℝ] ℂ) z :=
    conjCLE.hasFDerivAt.congr_of_eventuallyEq (.of_forall conjCLE_apply)
  rw [o.localIndex_eq_sign_det finrank_real_complex (f := ⟨starRingEnd ℂ, continuous_conj⟩)
    hderiv (by rw [hdet]; norm_num), hdet]
  simp

/-- The local index of `f` at `z₀` is the order of vanishing of `f - f z₀` at `z₀`, given a closed
disc about `z₀` on which `f` is analytic, `z₀` is the only solution of `f z = f z₀`, and `f'`
vanishes nowhere except possibly at `z₀`. -/
private theorem localIndex_eq_analyticOrderNatAt_sub_of_closedBall {f : C(ℂ, ℂ)} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hfr : AnalyticOnNhd ℂ f (closedBall z₀ r))
    (hisolr : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → f z ≠ f z₀)
    (hderivr : ∀ z ∈ ball z₀ r, z ≠ z₀ → deriv f z ≠ 0) :
    o.localIndex o f z₀ = analyticOrderNatAt (fun z ↦ f z - f z₀) z₀ := by
  -- Values within `δ₁` of `f z₀` have `m` distinct simple preimages in the open disc, and `f` stays
  -- at distance at least `δ₂` from `f z₀` on the circle.
  obtain ⟨δ₁, hδ₁, hcard⟩ := localDegree_card hr hfr hisolr hderivr
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := exists_pos_le_norm_of_mem_sphere (f := fun z ↦ f z - f z₀)
    (f.continuous.continuousOn.sub continuousOn_const) fun z hz ↦ sub_ne_zero.2
      (hisolr z (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr.ne'))
  -- A value `w ≠ f z₀` close to `f z₀`.
  set w : ℂ := f z₀ + ((min δ₁ δ₂ / 2 : ℝ) : ℂ) with hw_def
  have hwnorm : ‖w - f z₀‖ = min δ₁ δ₂ / 2 := by
    rw [hw_def, add_sub_cancel_left, norm_real, Real.norm_of_nonneg
      (half_pos (lt_min hδ₁ hδ₂)).le]
  have hwne : w ≠ f z₀ := fun h ↦ by
    rw [h, sub_self, norm_zero] at hwnorm
    linarith [half_pos (lt_min hδ₁ hδ₂)]
  have hw₁ : ‖w - f z₀‖ < δ₁ := by
    rw [hwnorm]; linarith [min_le_left δ₁ δ₂, half_lt_self (lt_min hδ₁ hδ₂)]
  have hw₂ : ‖w - f z₀‖ < δ₂ := by
    rw [hwnorm]; linarith [min_le_right δ₁ δ₂, half_lt_self (lt_min hδ₁ hδ₂)]
  obtain ⟨-, hncard, -⟩ := hcard w hwne hw₁
  -- The local index counts the solutions of `f z = w` in the disc, at each of which `f` has nonzero
  -- derivative.
  rw [o.localIndex_eq_ncard_of_hasFDerivAt finrank_real_complex hr.le hδ₂le
    (fun z hz hfz ↦ by_contra fun hne ↦ hisolr z (ball_subset_closedBall hz) hne hfz) hw₂
    (f' := fun z ↦ (1 : ℂ →L[ℂ] ℂ).smulRight (deriv f z))
    (fun z hz _ ↦ (hfr z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt.hasFDerivAt)
    (fun z hz hfz ↦ smul_left_injective ℂ (hderivr z hz fun h ↦ hwne (h ▸ hfz).symm)), hncard]

/-- **The local index of a holomorphic map is its order of vanishing.** If `f : ℂ → ℂ` is analytic
at `z₀`, its local index at `z₀`, for the same orientation of `ℂ` on source and target, is the
order of vanishing of `f - f z₀` at `z₀`. Both sides are `0` when `f` is constant near `z₀`. -/
theorem localIndex_eq_analyticOrderNatAt_sub {f : C(ℂ, ℂ)} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) :
    o.localIndex o f z₀ = analyticOrderNatAt (fun z ↦ f z - f z₀) z₀ := by
  rcases hf.eventually_eq_or_eventually_ne analyticAt_const with hconst | hisol
  · -- `f` is constant near `z₀`: `z₀` is not isolated in its fibre, and the order is infinite.
    have htop : analyticOrderAt (fun z ↦ f z - f z₀) z₀ = ⊤ :=
      analyticOrderAt_eq_top.2 (hconst.mono fun _ h ↦ sub_eq_zero.2 h)
    rw [o.localIndex_of_frequently_eq o f
      (eventually_nhdsWithin_of_eventually_nhds hconst).frequently, analyticOrderNatAt, htop,
      ENat.toNat_top, Nat.cast_zero]
  -- A closed disc on which `f` is analytic, `z₀` is the only solution of `f z = f z₀`, and `f'`
  -- vanishes nowhere except possibly at `z₀`.
  obtain ⟨r, ⟨hfr, hisolr, hderivr⟩, hr⟩ :=
    ((hf.eventually_analyticOnNhd_closedBall_and_ne_and_deriv_ne_zero hisol).and
      self_mem_nhdsWithin).exists
  exact localIndex_eq_analyticOrderNatAt_sub_of_closedBall o hr hfr hisolr hderivr

/-- **Positivity of the local index of a holomorphic map.** If `f` is analytic at `z₀`, its local
index at `z₀` is positive if and only if `f` is not constant near `z₀`. -/
theorem localIndex_pos_iff_of_analyticAt {f : C(ℂ, ℂ)} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
    0 < o.localIndex o f z₀ ↔ ¬ EventuallyConst f (𝓝 z₀) := by
  rw [o.localIndex_eq_analyticOrderNatAt_sub hf, Nat.cast_pos, analyticOrderNatAt,
    eventuallyConst_iff_analyticOrderAt_sub_eq_top, Nat.pos_iff_ne_zero, ne_eq,
    ENat.toNat_eq_zero, not_or]
  have hA : AnalyticAt ℂ (fun z ↦ f z - f z₀) z₀ := hf.sub analyticAt_const
  exact and_iff_right (by simp [analyticOrderAt_eq_zero, hA])

/-- The power map `z ↦ z ^ m` has local index `m` at `0`. -/
@[simp]
theorem localIndex_pow (m : ℕ) : o.localIndex o ⟨(· ^ m), continuous_pow m⟩ 0 = m := by
  rw [o.localIndex_eq_analyticOrderNatAt_sub (analyticAt_id.pow m)]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [analyticOrderNatAt]
  · simp only [ContinuousMap.coe_mk]
    rw [analyticOrderNatAt, analyticOrderAt_pow_sub_zero_pow hm, ENat.toNat_natCast]

/-- **The local index of a power times a nonvanishing factor.** If `f` agrees near `z₀` with
`w * (z - z₀) ^ m`, for some `m ≠ 0` and a function `w` continuous and nonzero at `z₀`, then the
local index of `f` at `z₀` is `m`: by Rouché's principle `f` has the local index of the monomial
`w z₀ * (z - z₀) ^ m`. For `m = 0` this fails: `f z = 1 + (z - z₀)` has local index `1`. -/
theorem localIndex_eq_of_eventually_eq_mul_pow {f : C(ℂ, ℂ)} {z₀ : ℂ} {w : ℂ → ℂ} {m : ℕ}
    (hm : m ≠ 0) (hw : ContinuousAt w z₀) (hw₀ : w z₀ ≠ 0)
    (hf : ∀ᶠ z in 𝓝 z₀, f z = w z * (z - z₀) ^ m) : o.localIndex o f z₀ = m := by
  have hf₀ : f z₀ = 0 := by rw [hf.self_of_nhds, sub_self, zero_pow hm, mul_zero]
  -- Near `z₀` the factor `w` stays closer to `w z₀` than to `0`.
  have hwnear : ∀ᶠ z in 𝓝 z₀, ‖w z₀ - w z‖ < ‖w z‖ := by
    filter_upwards [hw.eventually (Metric.ball_mem_nhds (w z₀)
      (half_pos (norm_pos_iff.2 hw₀)))] with z hz
    rw [dist_eq_norm] at hz
    have hz' : ‖w z₀ - w z‖ < ‖w z₀‖ / 2 := by rwa [norm_sub_rev]
    have := norm_sub_norm_le (w z₀) (w z)
    linarith
  -- By Rouché's principle `f` has the local index of the monomial `w z₀ * (z - z₀) ^ m`.
  let g : C(ℂ, ℂ) := ⟨fun z ↦ w z₀ * (z - z₀) ^ m, by fun_prop⟩
  have hg₀ : g z₀ = 0 := by simp [g, hm]
  have hrouche : o.localIndex o f z₀ = o.localIndex o g z₀ := by
    refine o.localIndex_eq_of_norm_sub_lt o finrank_real_complex ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hf.and hwnear),
      self_mem_nhdsWithin] with z ⟨hfz, hwz⟩ hz
    have hpow : 0 < ‖(z - z₀) ^ m‖ := norm_pos_iff.2 (pow_ne_zero _ (sub_ne_zero.2 hz))
    simp only [g, ContinuousMap.coe_mk, hfz, hf₀, sub_zero, ← sub_mul, norm_mul]
    exact mul_lt_mul_of_pos_right hwz hpow
  have hgA : AnalyticAt ℂ g z₀ :=
    (by fun_prop : AnalyticAt ℂ (fun z ↦ w z₀ * (z - z₀) ^ m) z₀)
  rw [hrouche, o.localIndex_eq_analyticOrderNatAt_sub hgA, hg₀]
  have hord : analyticOrderAt (fun z ↦ g z - 0) z₀ = m :=
    (hgA.sub analyticAt_const).analyticOrderAt_eq_natCast.2 ⟨fun _ ↦ w z₀, analyticAt_const, hw₀,
      .of_forall fun z ↦ by simp [g, mul_comm]⟩
  rw [analyticOrderNatAt, hord, ENat.toNat_natCast]

/-- **The local index of a holomorphic map times a nonvanishing factor.** Let `f` agree near `z₀`
with `v * σ`, for a function `v` continuous and nonzero at `z₀` and a function `σ` analytic at `z₀`
with `σ z₀ = 0`. Then the local index of `f` at `z₀` is the order of vanishing of `σ` at `z₀`, a
nonnegative integer. The factor `v` need not be differentiable, so `f` need not be holomorphic:
these are the factorizations given by the similarity principle for solutions of linear
Cauchy–Riemann equations. -/
theorem localIndex_eq_analyticOrderNatAt_of_eventually_eq_mul {f : C(ℂ, ℂ)} {z₀ : ℂ}
    {v σ : ℂ → ℂ} (hv : ContinuousAt v z₀) (hv₀ : v z₀ ≠ 0) (hσ : AnalyticAt ℂ σ z₀)
    (hσ₀ : σ z₀ = 0) (hf : ∀ᶠ z in 𝓝 z₀, f z = v z * σ z) :
    o.localIndex o f z₀ = analyticOrderNatAt σ z₀ := by
  have hf₀ : f z₀ = 0 := by rw [hf.self_of_nhds, hσ₀, mul_zero]
  rcases hσ.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · -- `σ` vanishes near `z₀`, hence so does `f`, and both sides are `0`.
    rw [analyticOrderNatAt, analyticOrderAt_eq_top.2 hzero, ENat.toNat_top, Nat.cast_zero]
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = f z₀ :=
      (eventually_nhdsWithin_of_eventually_nhds (hf.and hzero)).frequently.mono
        fun z hz ↦ by rw [hz.1, hz.2, mul_zero, hf₀]
    exact o.localIndex_of_frequently_eq o f hfreq
  -- Otherwise `σ z = (z - z₀) ^ m * τ z` with `τ z₀ ≠ 0`, where `m ≠ 0` is the order of `σ`.
  have htop : analyticOrderAt σ z₀ ≠ ⊤ := fun h ↦
    (eventually_nhdsWithin_of_eventually_nhds (analyticOrderAt_eq_top.1 h)).and hne
      |>.exists.elim fun _ hz ↦ hz.2 hz.1
  have hm0 : analyticOrderNatAt σ z₀ ≠ 0 := fun h ↦ by
    have h0 : analyticOrderAt σ z₀ = 0 := by
      rw [← Nat.cast_analyticOrderNatAt htop, h, Nat.cast_zero]
    rcases analyticOrderAt_eq_zero.1 h0 with h' | h'
    exacts [h' hσ, h' hσ₀]
  obtain ⟨τ, hτ, hτ₀, hστ⟩ :=
    hσ.analyticOrderAt_eq_natCast.1 (Nat.cast_analyticOrderNatAt htop).symm
  -- So `f = (v * τ) * (z - z₀) ^ m` near `z₀`, with `v * τ` continuous and nonzero at `z₀`.
  refine o.localIndex_eq_of_eventually_eq_mul_pow hm0 (hv.mul hτ.continuousAt)
    (mul_ne_zero hv₀ hτ₀) ?_
  filter_upwards [hf, hστ] with z hfz hσz
  rw [hfz, hσz, smul_eq_mul, Pi.mul_apply]
  ring

/-! ### Maps read through open embeddings into `ℂ` -/

section OpenEmbedding

variable {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [TopologicalSpace N]
  [T2Space N] [ChartedSpace ℂ N] {j : M → ℂ} (hj : IsOpenEmbedding j) {k : N → ℂ}
  (hk : IsOpenEmbedding k) {f : C(M, N)} {φ : ℂ → ℂ} {x : M}

/-- **Local index at a point with nonzero complex derivative, in open coordinates.** Let
`j : M → ℂ` and `k : N → ℂ` be open embeddings, with the orientations pulled back from `o`, and let
`f : M → N` be given near `x` by a map `φ : ℂ → ℂ`, so that `φ (j z) = k (f z)` near `x`. If `φ`
is complex differentiable at `j x` with nonzero derivative, then the local index of `f` at `x` is
`1`. -/
theorem localIndex_comap_eq_one_of_hasDerivAt (hφ : ∀ᶠ z in 𝓝 x, φ (j z) = k (f z)) {c : ℂ}
    (hd : HasDerivAt φ c (j x)) (hc : c ≠ 0) :
    (o.comap hj).localIndex (o.comap hk) f x = 1 := by
  obtain ⟨G, hGφ, h⟩ :=
    o.exists_eventuallyEq_and_localIndex_comap_eq o finrank_real_complex hj hk hφ
  rw [h, o.localIndex_eq_one_of_hasDerivAt (hd.congr_of_eventuallyEq hGφ) hc]

/-- **The local index of a holomorphic map is its order of vanishing, in open coordinates.** Let
`j : M → ℂ` and `k : N → ℂ` be open embeddings, with the orientations pulled back from `o`, and let
`f : M → N` be given near `x` by a map `φ : ℂ → ℂ`, so that `φ (j z) = k (f z)` near `x`. If `φ`
is analytic at `j x`, then the local index of `f` at `x` is the order of vanishing of `φ - φ (j x)`
at `j x`. -/
theorem localIndex_comap_eq_analyticOrderNatAt_sub (hφ : ∀ᶠ z in 𝓝 x, φ (j z) = k (f z))
    (hd : AnalyticAt ℂ φ (j x)) :
    (o.comap hj).localIndex (o.comap hk) f x =
      analyticOrderNatAt (fun z ↦ φ z - φ (j x)) (j x) := by
  obtain ⟨G, hGφ, h⟩ :=
    o.exists_eventuallyEq_and_localIndex_comap_eq o finrank_real_complex hj hk hφ
  have hsub : (fun z ↦ G z - G (j x)) =ᶠ[𝓝 (j x)] fun z ↦ φ z - φ (j x) := by
    filter_upwards [hGφ] with z hz
    rw [hz, hGφ.eq_of_nhds]
  rw [h, o.localIndex_eq_analyticOrderNatAt_sub (hd.congr hGφ.symm), analyticOrderNatAt,
    analyticOrderNatAt, analyticOrderAt_congr hsub]

/-- **Positivity of the local index of a holomorphic map, in open coordinates.** Let `j : M → ℂ`
and `k : N → ℂ` be open embeddings, with the orientations pulled back from `o`, and let `f : M → N`
be given near `x` by a map `φ : ℂ → ℂ`, so that `φ (j z) = k (f z)` near `x`. If `φ` is analytic at
`j x`, then the local index of `f` at `x` is positive if and only if `φ` is not constant near
`j x`. -/
theorem localIndex_comap_pos_iff_of_analyticAt (hφ : ∀ᶠ z in 𝓝 x, φ (j z) = k (f z))
    (hd : AnalyticAt ℂ φ (j x)) :
    0 < (o.comap hj).localIndex (o.comap hk) f x ↔ ¬ EventuallyConst φ (𝓝 (j x)) := by
  obtain ⟨G, hGφ, h⟩ :=
    o.exists_eventuallyEq_and_localIndex_comap_eq o finrank_real_complex hj hk hφ
  rw [h, o.localIndex_pos_iff_of_analyticAt (hd.congr hGφ.symm), hGφ.eventuallyConst_iff]

/-- **The local index of a holomorphic map times a nonvanishing factor, in open coordinates.** Let
`j : M → ℂ` and `k : N → ℂ` be open embeddings, with the orientations pulled back from `o`, and let
`f : M → N` be given near `x` by a map `φ : ℂ → ℂ`, so that `φ (j z) = k (f z)` near `x`. If `φ`
agrees near `j x` with `v * σ`, for `v` continuous and nonzero at `j x` and `σ` analytic at `j x`
with `σ (j x) = 0`, then the local index of `f` at `x` is the order of vanishing of `σ` at `j x`. -/
theorem localIndex_comap_eq_analyticOrderNatAt_of_eventually_eq_mul
    (hφ : ∀ᶠ z in 𝓝 x, φ (j z) = k (f z)) {v σ : ℂ → ℂ} (hv : ContinuousAt v (j x))
    (hv₀ : v (j x) ≠ 0) (hσ : AnalyticAt ℂ σ (j x)) (hσ₀ : σ (j x) = 0)
    (hφvσ : ∀ᶠ z in 𝓝 (j x), φ z = v z * σ z) :
    (o.comap hj).localIndex (o.comap hk) f x = analyticOrderNatAt σ (j x) := by
  obtain ⟨G, hGφ, h⟩ :=
    o.exists_eventuallyEq_and_localIndex_comap_eq o finrank_real_complex hj hk hφ
  rw [h, o.localIndex_eq_analyticOrderNatAt_of_eventually_eq_mul hv hv₀ hσ hσ₀ (hGφ.trans hφvσ)]

/-- **Positivity of the local index of a holomorphic map times a nonvanishing factor, in open
coordinates.** Let `j : M → ℂ` and `k : N → ℂ` be open embeddings, with the orientations pulled back
from `o`, and let `f : M → N` be given near `x` by a map `φ : ℂ → ℂ`, so that `φ (j z) = k (f z)`
near `x`. If `φ` vanishes at `j x`, agrees near `j x` with `v * σ` for `v` continuous and nonzero at
`j x` and `σ` analytic at `j x`, and does not vanish identically near `j x`, then the local index of
`f` at `x` is positive. -/
theorem localIndex_comap_pos_of_eventually_eq_mul (hφ : ∀ᶠ z in 𝓝 x, φ (j z) = k (f z))
    {v σ : ℂ → ℂ} (hv : ContinuousAt v (j x)) (hv₀ : v (j x) ≠ 0) (hσ : AnalyticAt ℂ σ (j x))
    (hφ₀ : φ (j x) = 0) (hne : ∃ᶠ z in 𝓝 (j x), φ z ≠ 0)
    (hφvσ : ∀ᶠ z in 𝓝 (j x), φ z = v z * σ z) :
    0 < (o.comap hj).localIndex (o.comap hk) f x := by
  have hσ₀ : σ (j x) = 0 := by
    have h := hφvσ.self_of_nhds
    rw [hφ₀] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hv₀
  rw [o.localIndex_comap_eq_analyticOrderNatAt_of_eventually_eq_mul hj hk hφ hv hv₀ hσ hσ₀ hφvσ,
    Nat.cast_pos]
  -- The order of `σ` is positive since `σ (j x) = 0`, and finite since otherwise `σ`, hence `φ`,
  -- would vanish near `j x`.
  refine ENat.toNat_pos (hσ.analyticOrderAt_ne_zero.2 hσ₀) fun htop ↦ ?_
  obtain ⟨z, hz, hσz, hφz⟩ :=
    (hne.and_eventually ((analyticOrderAt_eq_top.1 htop).and hφvσ)).exists
  exact hz (by rw [hφz, hσz, mul_zero])

end OpenEmbedding

end HomologicalOrientation

/-! ### Maps from an oriented surface to `ℂ` -/

namespace HomologicalOrientation

section Surface

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] (o : HomologicalOrientation M E 2)
  (oℂ : HomologicalOrientation ℂ ℂ 2)

/-- **The local index of a power.** If `g : M → ℂ` vanishes at `x`, then the local index of
`g ^ m` at `x` is `m` times that of `g`: the power map `z ↦ z ^ m` has local index `m` at the
origin and, for `m ≠ 0`, no other zero. For `m = 0` both sides vanish, `g ^ 0 = 1` being
constant. -/
theorem localIndex_pow_of_apply_eq_zero {g : C(M, ℂ)} {x : M} (hg : g x = 0) (m : ℕ) :
    o.localIndex oℂ (g ^ m) x = m * o.localIndex oℂ g x := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- A constant map has local index `0`, at a point of a surface as at an isolated point.
    rw [Nat.cast_zero, zero_mul]
    by_cases hE : finrank ℝ E = 2
    · have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (R := ℝ) hE
      have : (𝓝[≠] x).NeBot := (chartAt E x).nhdsNE_neBot (mem_chart_source E x)
      exact o.localIndex_of_frequently_eq oℂ _ (Frequently.of_forall fun _ ↦ by simp)
    · exact o.localIndex_eq_zero_of_finrank_ne oℂ hE finrank_real_complex _ x
  have hpow : g ^ m = (⟨(· ^ m), continuous_pow m⟩ : C(ℂ, ℂ)).comp g :=
    ContinuousMap.ext fun _ ↦ by simp
  rw [hpow, o.localIndex_comp oℂ oℂ finrank_real_complex, hg, oℂ.localIndex_pow]
  · -- `z ↦ z ^ m` has no other zero near `0`.
    rw [hg]
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [zero_pow hm] using pow_ne_zero m hz

/-- **The local index of a power times a nonvanishing factor.** If `g : M → ℂ` vanishes at `x`, and
near `x` the map `G : M → ℂ` is `u * g ^ m` for a factor `u` continuous and nonzero at `x`, then
for `m ≠ 0` the local index of `G` at `x` is `m` times that of `g`. This is the local index of a
section vanishing to order `m` along the zero set of a defining function `g`. For `m = 0` it fails,
since `u` itself may have nonzero local index at `x`. -/
theorem localIndex_eq_mul_localIndex_of_eventually_eq_mul_pow {G g : C(M, ℂ)} {u : M → ℂ} {x : M}
    {m : ℕ} (hu : ContinuousAt u x) (hux : u x ≠ 0) (hg : g x = 0) (hm : m ≠ 0)
    (hG : ∀ᶠ p in 𝓝 x, G p = u p * g p ^ m) : o.localIndex oℂ G x = m * o.localIndex oℂ g x := by
  -- Multiplication by `u p` is a change of frame of `ℂ`, of positive determinant at `x`.
  let T : M → ℂ →L[ℝ] ℂ := fun p ↦ u p • ContinuousLinearMap.id ℝ ℂ
  have hdet : 0 < (T x).det := by
    have hT : T x = (u x • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :=
      ContinuousLinearMap.ext fun _ ↦ by simp [T]
    rw [hT]
    exact LinearMap.det_restrictScalars_pos_iff_injective.2 (smul_right_injective ℂ hux)
  rw [o.localIndex_eq_sign_det_mul_of_eventually_eq_apply oℂ finrank_real_complex (F := g ^ m)
      (T := T) (hG.mono fun _ hp ↦ by simp [T, hp]) (hu.smul continuousAt_const)
      hdet.ne' (by simp [hg, zero_pow hm]), sign_pos hdet, SignType.coe_one, one_mul,
    o.localIndex_pow_of_apply_eq_zero oℂ hg m]

end Surface

end HomologicalOrientation

end TauCeti
