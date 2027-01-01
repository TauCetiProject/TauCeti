/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Shift
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Set.UnionLift
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The principal branch of the regularized Gauss hypergeometric function

Euler's integral `Complex.eulerIntegral a b c z` (DLMF 15.6.1) represents Olver's regularized
hypergeometric function `𝐅(a, b; c; z)` where `0 < re b < re c` and `1 - z ∈ slitPlane`. A
*continuation of Euler's integral* (`Complex.IsEulerContinuation`) is a function `G` of
`(a, b, c, z)` that, at every `z` of the cut plane `1 - z ∈ slitPlane`, is entire in `b` and in
`c` and agrees with Euler's integral where `0 < re b < re c`. Continuations exist: the functions
`Complex.eulerIntegralShift p q` (Euler's integral continued by fixed numbers of contiguous shifts)
glue to one (`Complex.exists_isEulerContinuation`). They are unique on the cut plane, by the
identity theorem first in `c` (from real `c > b` for positive real `b`) and then in `b`
(`Complex.IsEulerContinuation.eq`). The principal branch `Complex.regularizedGaussHypergeometric`
is their common value on the cut plane, and `0` off it; `Complex.gaussHypergeometric` is
`Γ(c) 𝐅(a, b; c; z)` (DLMF 15.2.1).

## Main definitions

* `Complex.IsEulerContinuation G`: `G` continues Euler's integral on the cut plane.
* `Complex.regularizedGaussHypergeometric a b c z`: the principal branch of `𝐅(a, b; c; z)`.
* `Complex.gaussHypergeometric a b c z`: the principal branch of `F(a, b; c; z) = Γ(c) 𝐅`.

## Main results

* `Complex.IsEulerContinuation.eq`, `Complex.exists_isEulerContinuation`: uniqueness and
  existence.
* `Complex.regularizedGaussHypergeometric_shift_c`,
  `Complex.regularizedGaussHypergeometric_shift_c_right`,
  `Complex.regularizedGaussHypergeometric_shift_b`,
  `Complex.regularizedGaussHypergeometric_shift_a`:
  the regularized shift relations DLMF 15.5.15 and 15.5.16_5 in both parameter orders.
* `Complex.regularizedGaussHypergeometric_eq_eulerIntegral`: DLMF 15.6.1.
* `Complex.regularizedGaussHypergeometric_eq_regularizedGaussHGFun`: DLMF 15.2.2, the series on
  the unit disk; `Complex.gaussHypergeometric_eq_ordinaryHypergeometric`: DLMF 15.2.1.
* `Complex.regularizedGaussHypergeometric_eventuallyEq_regularizedGaussHGFun`: near a point of the
  open unit disk, `𝐅(a, b; c; ·)` is Mathlib's series.
* `Complex.regularizedGaussHypergeometric_neg_natCast_eq_regularizedGaussHGFun`: the regularized
  DLMF 15.2.4, the terminating polynomial on the whole cut plane;
  `Complex.gaussHypergeometric_neg_natCast_eq_ordinaryHypergeometric`: DLMF 15.2.4.
* `Complex.differentiableOn_regularizedGaussHypergeometric`: joint holomorphy on `ℂ³` times the
  cut plane; `Complex.analyticOnNhd_gaussHypergeometric`: holomorphy of `F` in `z` on the cut
  plane.
* `Complex.gaussHypergeometric_transform_of_eventuallyEq` extends a series transformation near
  zero to the principal branch on a preconnected set.
* `Complex.regularizedGaussHypergeometric_comm`, `Complex.regularizedGaussHypergeometric_conj`:
  symmetry in `a`, `b` and conjugation.

## References

* N. N. Lebedev, *Special Functions and Their Applications*, (9.1.7)–(9.1.8), pp. 240–241,
  and §9.4, pp. 245–246.
* NIST *Digital Library of Mathematical Functions*, §15.2 and 15.6.1,
  <https://dlmf.nist.gov/15.2>, <https://dlmf.nist.gov/15.6.E1>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Hypergeometric/Basic/PrincipalBranch.lean` and `DLMF/Hypergeometric/Basic/CutPlane.lean`,
here built on Tau Ceti's fixed-count continuations `Complex.eulerIntegralShift`.
-/

public section

open Set Filter Topology
open scoped ComplexConjugate

namespace Complex

/-- `G` continues Euler's integral: at every `z` of the cut plane it is entire in `b` and in `c`
(the other arguments fixed), and it equals Euler's integral where `0 < re b < re c`. -/
def IsEulerContinuation (G : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  (∀ a c z, 1 - z ∈ slitPlane → Differentiable ℂ fun b => G a b c z) ∧
  (∀ a b z, 1 - z ∈ slitPlane → Differentiable ℂ fun c => G a b c z) ∧
  (∀ a b c z, 1 - z ∈ slitPlane → 0 < b.re → b.re < c.re → G a b c z = eulerIntegral a b c z)

/-- The two differentiability conditions and integral identity characterizing a continuation. -/
theorem isEulerContinuation_iff (G : ℂ → ℂ → ℂ → ℂ → ℂ) :
    IsEulerContinuation G ↔
      (∀ a c z, 1 - z ∈ slitPlane → Differentiable ℂ fun b => G a b c z) ∧
      (∀ a b z, 1 - z ∈ slitPlane → Differentiable ℂ fun c => G a b c z) ∧
      (∀ a b c z, 1 - z ∈ slitPlane → 0 < b.re → b.re < c.re →
        G a b c z = eulerIntegral a b c z) := (Iff.rfl)

open scoped Classical in
/-- The principal branch of Olver's regularized hypergeometric function `𝐅(a, b; c; z)`
(DLMF 15.2.2), for all complex parameters and `1 - z ∈ slitPlane`: the value of a continuation of
Euler's integral, which exists and is unique on the cut plane
(`Complex.exists_isEulerContinuation`, `Complex.IsEulerContinuation.eq`). The value `0` off the
cut plane is junk. -/
noncomputable def regularizedGaussHypergeometric (a b c z : ℂ) : ℂ :=
  if h : ∃ G, IsEulerContinuation G then
    if 1 - z ∈ slitPlane then h.choose a b c z else 0
  else 0

/-- The principal branch of the Gauss hypergeometric function `F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`
(DLMF 15.2.1); the value `0` at `c ∈ {0, -1, -2, …}` is Mathlib's junk value of `Γ`. -/
noncomputable def gaussHypergeometric (a b c z : ℂ) : ℂ :=
  Gamma c * regularizedGaussHypergeometric a b c z

/-- The defining formula of `Complex.gaussHypergeometric`. -/
theorem gaussHypergeometric_def (a b c z : ℂ) :
    gaussHypergeometric a b c z = Gamma c * regularizedGaussHypergeometric a b c z := (rfl)

/-- A product with `F` is `Γ` of the third parameter times the product with `𝐅`. -/
theorem mul_gaussHypergeometric_eq (p q : ℂ → ℂ) (a b c : ℂ) :
    (fun w => p w * gaussHypergeometric a b c (q w)) =
      fun w => Gamma c * (p w * regularizedGaussHypergeometric a b c (q w)) :=
  funext fun w => by rw [gaussHypergeometric_def, mul_left_comm]

/-! ### Uniqueness -/

/-- **Uniqueness of the continuation**: two continuations of Euler's integral agree on the cut
plane. -/
theorem IsEulerContinuation.eq {G₁ G₂ : ℂ → ℂ → ℂ → ℂ → ℂ} (h₁ : IsEulerContinuation G₁)
    (h₂ : IsEulerContinuation G₂) {a b c z : ℂ} (hz : 1 - z ∈ slitPlane) :
    G₁ a b c z = G₂ a b c z := by
  refine congrFun ((h₁.1 a c z hz).eq_of_ofReal_gt_eq (h₂.1 a c z hz) (a := 0) ?_) b
  intro t ht
  refine congrFun ((h₁.2.1 a t z hz).eq_of_ofReal_gt_eq (h₂.2.1 a t z hz) (a := t) ?_) c
  intro u hu
  exact (h₁.2.2 a t u z hz ht hu).trans (h₂.2.2 a t u z hz ht hu).symm

/-! ### Existence -/

open scoped Classical in
/-- The glued continuation: `Complex.eulerIntegralShift p q` with counts `p`, `q` chosen so that
the point lies in `Complex.eulerIntegralShiftRegion p q`, and `0` off the cut plane. -/
private noncomputable def eulerContinuation (a b c z : ℂ) : ℂ :=
  if hz : 1 - z ∈ slitPlane then
    iUnionLift (fun i : ℕ × ℕ => eulerIntegralShiftRegion i.1 i.2)
      (fun i x => eulerIntegralShift i.1 i.2 x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)
      (fun _ _ _ hx hy => eulerIntegralShift_eq_eulerIntegralShift hx hy)
      {x : ℂ × ℂ × ℂ × ℂ | 1 - x.2.2.2 ∈ slitPlane} (by
        intro x hx
        obtain ⟨p, q, hpq⟩ := exists_mem_eulerIntegralShiftRegion x.1 x.2.1 x.2.2.1 hx
        exact mem_iUnion.mpr ⟨(p, q), hpq⟩)
      ⟨(a, b, c, z), hz⟩
  else 0

/-- The glued continuation agrees with every `eulerIntegralShift p q` on its region. -/
private theorem eulerContinuation_eq {p q : ℕ} {a b c z : ℂ}
    (hx : (a, b, c, z) ∈ eulerIntegralShiftRegion p q) :
    eulerContinuation a b c z = eulerIntegralShift p q a b c z := by
  rw [eulerContinuation, dite_eq_left (mem_eulerIntegralShiftRegion.mp hx).2.2]
  exact iUnionLift_of_mem _ (i := (p, q)) hx

/-- The glued continuation is jointly holomorphic on `ℂ³` times the cut plane. -/
private theorem analyticAt_eulerContinuation {x : ℂ × ℂ × ℂ × ℂ} (hx : 1 - x.2.2.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun y : ℂ × ℂ × ℂ × ℂ => eulerContinuation y.1 y.2.1 y.2.2.1 y.2.2.2) x := by
  obtain ⟨p, q, hpq⟩ := exists_mem_eulerIntegralShiftRegion x.1 x.2.1 x.2.2.1 hx
  refine (analyticOnNhd_eulerIntegralShift p q x hpq).congr ?_
  filter_upwards [(isOpen_eulerIntegralShiftRegion p q).mem_nhds hpq] with y hy
  exact (eulerContinuation_eq hy).symm

/-- The glued continuation continues Euler's integral. -/
private theorem isEulerContinuation_eulerContinuation : IsEulerContinuation eulerContinuation := by
  refine ⟨fun a c z hz b => ?_, fun a b z hz c => ?_, fun a b c z hz hb hbc => ?_⟩
  · exact ((analyticAt_eulerContinuation (x := (a, b, c, z)) hz).comp
      (f := fun b : ℂ => (a, b, c, z)) (by fun_prop)).differentiableAt
  · exact ((analyticAt_eulerContinuation (x := (a, b, c, z)) hz).comp
      (f := fun c : ℂ => (a, b, c, z)) (by fun_prop)).differentiableAt
  · have hx : (a, b, c, z) ∈ eulerIntegralShiftRegion 0 0 := by simpa using ⟨hb, hbc, hz⟩
    rw [eulerContinuation_eq hx, eulerIntegralShift_zero_zero]

/-- **Existence of the continuation**: the functions `Complex.eulerIntegralShift p q` glue to a
continuation of Euler's integral. -/
theorem exists_isEulerContinuation : ∃ G, IsEulerContinuation G :=
  ⟨eulerContinuation, isEulerContinuation_eulerContinuation⟩

/-! ### The principal branch -/

/-- On the cut plane, `𝐅` is the value of any continuation of Euler's integral. -/
theorem IsEulerContinuation.regularizedGaussHypergeometric_eq {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hG : IsEulerContinuation G) {a b c z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z = G a b c z := by
  have h : ∃ G, IsEulerContinuation G := ⟨G, hG⟩
  rw [regularizedGaussHypergeometric, dite_eq_left h, ite_eq_left hz]
  exact h.choose_spec.eq hG hz

/-- Off the cut plane, `𝐅` has the junk value `0`. -/
@[simp] theorem regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane {a b c z : ℂ}
    (hz : 1 - z ∉ slitPlane) : regularizedGaussHypergeometric a b c z = 0 := by
  simp [regularizedGaussHypergeometric, hz]

/-- Off the cut plane, `F` has the junk value `0`. -/
@[simp] theorem gaussHypergeometric_of_one_sub_notMem_slitPlane {a b c z : ℂ}
    (hz : 1 - z ∉ slitPlane) : gaussHypergeometric a b c z = 0 := by
  simp [gaussHypergeometric_def, hz]

/-- At a pole `c = -n` of `Γ(c)`, `F` has the junk value `0`. -/
@[simp] theorem gaussHypergeometric_neg_natCast_lower (a b : ℂ) (n : ℕ) (z : ℂ) :
    gaussHypergeometric a b (-n) z = 0 := by
  simp [gaussHypergeometric_def, Gamma_neg_nat_eq_zero]

/-- At `c = 0`, `F` has the junk value `0`. -/
@[simp] theorem gaussHypergeometric_zero_lower (a b z : ℂ) : gaussHypergeometric a b 0 z = 0 := by
  simp [gaussHypergeometric_def]

/-- On its region, `𝐅` is `Complex.eulerIntegralShift p q`. -/
theorem regularizedGaussHypergeometric_eq_eulerIntegralShift {p q : ℕ} {a b c z : ℂ}
    (hx : (a, b, c, z) ∈ eulerIntegralShiftRegion p q) :
    regularizedGaussHypergeometric a b c z = eulerIntegralShift p q a b c z := by
  rw [isEulerContinuation_eulerContinuation.regularizedGaussHypergeometric_eq
      (mem_eulerIntegralShiftRegion.mp hx).2.2,
    eulerContinuation_eq hx]

/-- `𝐅` continues Euler's integral. -/
theorem isEulerContinuation_regularizedGaussHypergeometric :
    IsEulerContinuation regularizedGaussHypergeometric := by
  obtain ⟨G, hG⟩ := exists_isEulerContinuation
  have h (a b c z : ℂ) (hz : 1 - z ∈ slitPlane) :
      regularizedGaussHypergeometric a b c z = G a b c z :=
    hG.regularizedGaussHypergeometric_eq hz
  refine ⟨fun a c z hz => ?_, fun a b z hz => ?_, fun a b c z hz hb hbc => ?_⟩
  · simpa only [h _ _ _ _ hz] using hG.1 a c z hz
  · simpa only [h _ _ _ _ hz] using hG.2.1 a b z hz
  · rw [h a b c z hz, hG.2.2 a b c z hz hb hbc]

/-- **DLMF 15.6.1**: `𝐅` is Euler's integral where `0 < re b < re c`, on the cut plane. -/
theorem regularizedGaussHypergeometric_eq_eulerIntegral {a b c z : ℂ} (hz : 1 - z ∈ slitPlane)
    (hb : 0 < b.re) (hbc : b.re < c.re) :
    regularizedGaussHypergeometric a b c z = eulerIntegral a b c z :=
  isEulerContinuation_regularizedGaussHypergeometric.2.2 a b c z hz hb hbc

/-- **The shift relation in `c`** (the regularized DLMF 15.5.15):
`𝐅(a, b; c; z) = (c - a) 𝐅(a, b; c + 1; z) + a 𝐅(a + 1, b; c + 1; z)`. Off the cut plane all
terms are `0`. -/
theorem regularizedGaussHypergeometric_shift_c (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      (c - a) * regularizedGaussHypergeometric a b (c + 1) z +
        a * regularizedGaussHypergeometric (a + 1) b (c + 1) z := by
  by_cases hz : 1 - z ∉ slitPlane
  · simp only [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz, mul_zero, add_zero]
  rw [not_not] at hz
  obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c hz
  have hx' : (a, b, c, z) ∈ eulerIntegralShiftRegion p (q + 1) :=
    eulerIntegralShiftRegion_subset le_rfl (by omega) hx
  rw [regularizedGaussHypergeometric_eq_eulerIntegralShift hx', eulerIntegralShift_succ_right,
    regularizedGaussHypergeometric_eq_eulerIntegralShift
      (mem_eulerIntegralShiftRegion_shift_c a hx'),
    regularizedGaussHypergeometric_eq_eulerIntegralShift
      (mem_eulerIntegralShiftRegion_shift_c (a + 1) hx')]

/-- **The shift relation in `b`** (the regularized DLMF 15.5.16_5):
`𝐅(a, b; c; z) = 𝐅(a, b + 1; c; z) - a z 𝐅(a + 1, b + 1; c + 1; z)`. Off the cut plane all terms
are `0`. -/
theorem regularizedGaussHypergeometric_shift_b (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      regularizedGaussHypergeometric a (b + 1) c z -
        a * z * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z := by
  by_cases hz : 1 - z ∉ slitPlane
  · simp only [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz, mul_zero, sub_zero]
  rw [not_not] at hz
  obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c hz
  have hx' : (a, b, c, z) ∈ eulerIntegralShiftRegion (p + 1) (q + 1) :=
    eulerIntegralShiftRegion_subset (Nat.le_succ p) (by omega) hx
  rw [regularizedGaussHypergeometric_eq_eulerIntegralShift hx', eulerIntegralShift_succ_left,
    regularizedGaussHypergeometric_eq_eulerIntegralShift
      (mem_eulerIntegralShiftRegion_shift_b a hx'),
    regularizedGaussHypergeometric_eq_eulerIntegralShift
      (mem_eulerIntegralShiftRegion_shift_bc (a + 1) hx')]

/-- **DLMF 15.2.2**: on the unit disk, `𝐅` is the series `Complex.regularizedGaussHGFun`, for all
parameters. -/
theorem regularizedGaussHypergeometric_eq_regularizedGaussHGFun (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) : regularizedGaussHypergeometric a b c z = regularizedGaussHGFun a b c z := by
  obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c
    (one_sub_mem_slitPlane_of_norm_lt_one hz)
  rw [regularizedGaussHypergeometric_eq_eulerIntegralShift hx,
    eulerIntegralShift_eq_regularizedGaussHGFun (mem_eulerIntegralShiftRegion.mp hx).1
      (mem_eulerIntegralShiftRegion.mp hx).2.1 hz]

/-- `𝐅(a, b; c; ·)` is Mathlib's series `Complex.regularizedGaussHGFun a b c` near every point of
the open unit disk. -/
theorem regularizedGaussHypergeometric_eventuallyEq_regularizedGaussHGFun (a b c : ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    regularizedGaussHypergeometric a b c =ᶠ[𝓝 z] regularizedGaussHGFun a b c := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (mem_ball_zero_iff.mp hw)

/-- The regularized principal branch at zero is the reciprocal gamma function. -/
@[simp] theorem regularizedGaussHypergeometric_zero (a b c : ℂ) :
    regularizedGaussHypergeometric a b c 0 = (Gamma c)⁻¹ := by
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (by simp),
    regularizedGaussHGFun_zero]

/-- **DLMF 15.2.1**: on the unit disk, `F(a, b; c; z)` is Mathlib's `₂F₁` when
`c ∉ {0, -1, -2, …}`. -/
theorem gaussHypergeometric_eq_ordinaryHypergeometric (a b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) : gaussHypergeometric a b c z = ₂F₁ a b c z := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c hz,
    Gamma_mul_regularizedGaussHGFun hc]

/-- For admissible lower parameters the principal branch agrees with the Gauss series
in a neighbourhood of each point of the open unit disk. -/
theorem gaussHypergeometric_eventuallyEq_ordinaryHypergeometric_of_norm_lt_one (a b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    gaussHypergeometric a b c =ᶠ[𝓝 z] ₂F₁ a b c :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono fun _ hw =>
    gaussHypergeometric_eq_ordinaryHypergeometric a b hc hw

/-- `F(a, b; c; 0) = 1` when `c ∉ {0, -1, -2, …}`. -/
@[simp] theorem gaussHypergeometric_zero (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    gaussHypergeometric a b c 0 = 1 := by
  rw [gaussHypergeometric_eq_ordinaryHypergeometric a b hc (by simp), ordinaryHypergeometric_zero]

/-- **Joint holomorphy**: `(a, b, c, z) ↦ 𝐅(a, b; c; z)` is analytic at every point of `ℂ³` times
the cut plane. -/
theorem analyticAt_regularizedGaussHypergeometric {x : ℂ × ℂ × ℂ × ℂ}
    (hx : 1 - x.2.2.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun y : ℂ × ℂ × ℂ × ℂ =>
      regularizedGaussHypergeometric y.1 y.2.1 y.2.2.1 y.2.2.2) x := by
  refine (analyticAt_eulerContinuation hx).congr ?_
  have hU : IsOpen {y : ℂ × ℂ × ℂ × ℂ | 1 - y.2.2.2 ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (isEulerContinuation_eulerContinuation.regularizedGaussHypergeometric_eq hy).symm

/-- For fixed `z`, the regularized Gauss function is differentiable along any differentiable
variation of its three parameters, including when `z` is outside the cut plane. -/
theorem _root_.Differentiable.regularizedGaussHypergeometric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g h : E → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (z : ℂ) :
    Differentiable ℂ fun s => regularizedGaussHypergeometric (f s) (g s) (h s) z := by
  by_cases hz : 1 - z ∈ slitPlane
  · exact fun s => (analyticAt_regularizedGaussHypergeometric (x := (f s, g s, h s, z))
      hz).differentiableAt.comp (f := fun s => (f s, g s, h s, z)) s (by fun_prop)
  · simp only [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz]
    fun_prop

/-- The regularized Gauss function is continuous at `x` along parameters and an argument that are
continuous at `x`, provided the argument lies in the cut plane at `x`. -/
theorem _root_.ContinuousAt.regularizedGaussHypergeometric {X : Type*} [TopologicalSpace X]
    {f g h w : X → ℂ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hh : ContinuousAt h x) (hw : ContinuousAt w x) (hx : 1 - w x ∈ slitPlane) :
    ContinuousAt (fun y => regularizedGaussHypergeometric (f y) (g y) (h y) (w y)) x :=
  (analyticAt_regularizedGaussHypergeometric (x := (f x, g x, h x, w x)) hx).continuousAt.comp
    (f := fun y => (f y, g y, h y, w y)) (hf.prodMk (hg.prodMk (hh.prodMk hw)))

/-- **Joint holomorphy** on `ℂ³` times the cut plane. -/
theorem differentiableOn_regularizedGaussHypergeometric :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ × ℂ =>
      regularizedGaussHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) :=
  fun _ hx => (analyticAt_regularizedGaussHypergeometric hx.2.2.2).differentiableAt
    |>.differentiableWithinAt

/-- `𝐅(a, b; c; ·)` is holomorphic on the cut plane. -/
theorem analyticOnNhd_regularizedGaussHypergeometric (a b c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHypergeometric a b c) {z | 1 - z ∈ slitPlane} :=
  fun z hz => (analyticAt_regularizedGaussHypergeometric (x := (a, b, c, z)) hz).comp
    (f := fun w : ℂ => (a, b, c, w)) (by fun_prop)

/-- `F(a, b; c; ·) = Γ(c) 𝐅(a, b; c; ·)` is holomorphic on the cut plane. -/
theorem analyticOnNhd_gaussHypergeometric (a b c : ℂ) :
    AnalyticOnNhd ℂ (gaussHypergeometric a b c) {z | 1 - z ∈ slitPlane} := by
  rw [show gaussHypergeometric a b c = fun z => Gamma c * regularizedGaussHypergeometric a b c z
    from funext (gaussHypergeometric_def a b c)]
  exact fun z hz => analyticAt_const.mul (analyticOnNhd_regularizedGaussHypergeometric a b c z hz)

/-- A transformation of the ordinary hypergeometric series near zero extends to the principal
branch on a preconnected set containing zero, provided both arguments stay in the cut plane,
the analytic change of variable sends zero into the open unit disk and the prefactor is analytic.
Both lower parameters must avoid the nonpositive integers. -/
theorem gaussHypergeometric_transform_of_eventuallyEq
    {a b c a' b' c' z : ℂ} {U : Set ℂ} {p φ : ℂ → ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hc' : ∀ k : ℕ, c' ≠ -k)
    (hU : IsPreconnected U) (h₀ : 0 ∈ U) (hz : z ∈ U)
    (hcut : ∀ w ∈ U, 1 - w ∈ slitPlane) (hmap : ∀ w ∈ U, 1 - φ w ∈ slitPlane)
    (hp : AnalyticOnNhd ℂ p U) (hφ : AnalyticOnNhd ℂ φ U) (hφ₀ : ‖φ 0‖ < 1)
    (heq : ₂F₁ a b c =ᶠ[𝓝 0] fun w => p w * ₂F₁ a' b' c' (φ w)) :
    gaussHypergeometric a b c z = p z * gaussHypergeometric a' b' c' (φ z) := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := gaussHypergeometric a b c)
    (g := fun w => p w * gaussHypergeometric a' b' c' (φ w))
    (fun w hw => analyticOnNhd_gaussHypergeometric _ _ _ w (hcut w hw))
    (fun w hw => (hp w hw).mul ((analyticOnNhd_gaussHypergeometric _ _ _ _ (hmap w hw)).comp
      (hφ w hw))) hU h₀ ?_ hz
  refine (gaussHypergeometric_eventuallyEq_ordinaryHypergeometric_of_norm_lt_one
    a b hc (z := 0) (by simp)).trans (heq.trans ?_)
  exact ((gaussHypergeometric_eventuallyEq_ordinaryHypergeometric_of_norm_lt_one
    a' b' hc' hφ₀).comp_tendsto (hφ 0 h₀).continuousAt.tendsto).symm.mul_left (f₃ := p)

/-- **The terminating case** (the regularized DLMF 15.2.4): when the first upper parameter is a
nonpositive integer `-n`, `𝐅(-n, b; c; z)` is, on the whole cut plane, the terminating series
`Complex.regularizedGaussHGFun (-n) b c z`, a polynomial in `z` of degree at most `n`. -/
theorem regularizedGaussHypergeometric_neg_natCast_eq_regularizedGaussHGFun (b c : ℂ) (n : ℕ)
    {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric (-n) b c z = regularizedGaussHGFun (-n) b c z := by
  have hpoly : AnalyticOnNhd ℂ (regularizedGaussHGFun (-n) b c) {w | 1 - w ∈ slitPlane} := by
    rw [funext fun w => regularizedGaussHGFun_neg_natCast_eq_sum b c w n]
    exact fun w _ => by fun_prop
  exact eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (analyticOnNhd_regularizedGaussHypergeometric _ _ _) hpoly
    (fun w hw => regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _
      (mem_ball_zero_iff.mp hw)) hz

/-- **The terminating case** (DLMF 15.2.4): when `c ∉ {0, -1, -2, …}` and the first upper
parameter is a nonpositive integer `-n`, `F(-n, b; c; z)` is, on the whole cut plane, the
terminating series `₂F₁(-n, b; c; z)`, a polynomial in `z` of degree at most `n`. -/
theorem gaussHypergeometric_neg_natCast_eq_ordinaryHypergeometric (b : ℂ) {c z : ℂ} (n : ℕ)
    (hc : ∀ k : ℕ, c ≠ -k) (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric (-n) b c z = ₂F₁ (-n : ℂ) b c z := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_neg_natCast_eq_regularizedGaussHGFun
    b c n hz, Gamma_mul_regularizedGaussHGFun hc]

/-- **Symmetry in `a` and `b`**: `𝐅(a, b; c; z) = 𝐅(b, a; c; z)`. -/
theorem regularizedGaussHypergeometric_comm (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z = regularizedGaussHypergeometric b a c z := by
  by_cases hz : 1 - z ∈ slitPlane
  · refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
      (analyticOnNhd_regularizedGaussHypergeometric a b c)
      (analyticOnNhd_regularizedGaussHypergeometric b a c) (fun w hw => ?_) hz
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (mem_ball_zero_iff.mp hw),
      regularizedGaussHypergeometric_eq_regularizedGaussHGFun b a c (mem_ball_zero_iff.mp hw)]
    exact congrFun (regularizedGaussHGFun_symm a b c) w
  · rw [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz,
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz]

/-- The shift relation in `a`, from that in `b` by symmetry (DLMF 15.5.16_5, regularized):
`𝐅(a, b; c; z) = 𝐅(a + 1, b; c; z) - b z 𝐅(a + 1, b + 1; c + 1; z)`. -/
theorem regularizedGaussHypergeometric_shift_a (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z = regularizedGaussHypergeometric (a + 1) b c z -
      b * z * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z := by
  simpa only [regularizedGaussHypergeometric_comm b, regularizedGaussHypergeometric_comm (b + 1)]
    using regularizedGaussHypergeometric_shift_b b a c z

/-- The shift relation in `c` with `b` raised, from that with `a` raised by symmetry (DLMF 15.5.15,
regularized): `𝐅(a, b; c; z) = (c - b) 𝐅(a, b; c + 1; z) + b 𝐅(a, b + 1; c + 1; z)`. -/
theorem regularizedGaussHypergeometric_shift_c_right (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      (c - b) * regularizedGaussHypergeometric a b (c + 1) z +
        b * regularizedGaussHypergeometric a (b + 1) (c + 1) z := by
  simpa only [regularizedGaussHypergeometric_comm b, regularizedGaussHypergeometric_comm (b + 1)]
    using regularizedGaussHypergeometric_shift_c b a c z

/-- **Conjugation**: `𝐅(conj a, conj b; conj c; conj z) = conj 𝐅(a, b; c; z)`. -/
theorem regularizedGaussHypergeometric_conj (a b c z : ℂ) :
    regularizedGaussHypergeometric (conj a) (conj b) (conj c) (conj z) =
      conj (regularizedGaussHypergeometric a b c z) := by
  have hiff (w : ℂ) : 1 - conj w ∈ slitPlane ↔ 1 - w ∈ slitPlane := by
    simpa using conj_mem_slitPlane (z := 1 - w)
  by_cases hz : 1 - z ∈ slitPlane
  · -- `z ↦ conj 𝐅(conj a, conj b; conj c; conj z)` is holomorphic on the cut plane and is
    -- `𝐅(a, b; c; z)` on the unit disk, where both are series
    have hg : AnalyticOnNhd ℂ
        (conj ∘ regularizedGaussHypergeometric (conj a) (conj b) (conj c) ∘ conj)
        {w | 1 - w ∈ slitPlane} := fun w hw =>
      TauCeti.analyticAt_conj_conj_iff.mpr
        (analyticOnNhd_regularizedGaussHypergeometric _ _ _ (conj w) ((hiff w).mpr hw))
    have h := eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
      (analyticOnNhd_regularizedGaussHypergeometric a b c) hg (fun w hw => ?_) hz
    · simp only [Function.comp_apply] at h
      rw [h, conj_conj]
    · have hw' : ‖conj w‖ < 1 := by rwa [norm_conj, ← mem_ball_zero_iff]
      simp only [Function.comp_apply]
      rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ (mem_ball_zero_iff.mp hw),
        regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw',
        regularizedGaussHGFun_conj, conj_conj]
  · rw [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz,
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane (mt (hiff z).mp hz), map_zero]

end Complex
