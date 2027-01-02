/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.Analysis.Complex.Pick.Interpolation
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Positive Pick kernels

A function `f : ℂ → ℂ` is a Schur function if and only if its Pick matrix
`((1 - f (z i) * conj (f (z j))) / (1 - z i * conj (z j)))` is positive semidefinite at every
finite family of points `z i` of the open unit disc. No regularity of `f` is assumed: positivity of
the Pick kernel alone forces `f` to be holomorphic on the disc.

The forward direction is Pick's theorem `TauCeti.exists_isSchurFunction_interpolating_iff`
applied to `f` itself. For the converse, Pick's theorem gives on every finite subset of the disc a
Schur function agreeing with `f` there, and a compactness argument with Montel's theorem
(`TauCeti.montel`) assembles these into one Schur function equal to `f` on the whole disc.

On the upper half-plane the kernel is `(F z - conj (F w)) / (z - conj w)`. It is positive for `F`
holomorphic with nonnegative imaginary part: in Cayley coordinates such an `F` is a Schur function,
and the two kernels differ by a diagonal congruence.

## Main statements

* `TauCeti.isSchurFunction_of_forall_finset_exists_eqOn`: a function that agrees with some Schur
  function on each finite subset of the open unit disc is a Schur function.
* `TauCeti.IsSchurFunction.posSemidef_pickMatrix`: the Pick matrix of a Schur function at finitely
  many points of the open unit disc is positive semidefinite.
* `TauCeti.isSchurFunction_iff_forall_posSemidef_pickMatrix`: a function is a Schur function if
  and only if all its Pick matrices at points of the open unit disc are positive semidefinite.
* `DifferentiableOn.posSemidef_sub_conj_div_sub_conj`: the Pick kernel of a holomorphic function
  with nonnegative imaginary part on the upper half-plane is positive semidefinite there.
* `ContinuousWithinAt.tendsto_sub_conj_div_sub_conj_of_ne` and
  `HasDerivWithinAt.tendsto_sub_conj_div_sub_conj_self` give the vertical boundary limits of this
  kernel at distinct and coincident real points, respectively.

## Implementation notes

Fix a sequence `d` whose range is dense in the disc. For a point `p` of the disc, interpolate `f`
at `p, d 0, …, d (n - 1)` by a Schur function `G n`; a subsequence converges locally uniformly on
the disc (Montel), and its limit is a Schur function equal to `f` at `p` and at every `d k`. Two
such limits, for different points `p`, are continuous and agree on the range of `d`, so they agree
on the disc, and each takes the value of `f` at its own point.

## References

* G. Pick, *Über die Beschränkungen analytischer Funktionen, welche durch vorgegebene
  Funktionswerte bewirkt werden*, Math. Ann. 77 (1916), 7–23.
* D. Sarason, *Generalized interpolation in H∞*, Trans. Amer. Math. Soc. 127 (1967), 179–203,
  §4, for the Pick matrix as a Gram matrix of Szegő kernels.
-/

public section

open Complex Metric Set Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace TauCeti

/-- For a point `p` of the open unit disc and a sequence `d` in it, if `f` agrees with a Schur
function on each finite subset of the disc, then some Schur function agrees with `f` at `p` and
at every `d k`. -/
private lemma exists_isSchurFunction_eq_apply_and_eq_apply_seq {f : ℂ → ℂ}
    (h : ∀ s : Finset ℂ, ↑s ⊆ ball (0 : ℂ) 1 → ∃ g, IsSchurFunction g ∧ EqOn g f s)
    {d : ℕ → ℂ} (hd : ∀ k, d k ∈ ball (0 : ℂ) 1) {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1) :
    ∃ g, IsSchurFunction g ∧ g p = f p ∧ ∀ k, g (d k) = f (d k) := by
  classical
  have hs (n : ℕ) : ↑(insert p ((Finset.range n).image d)) ⊆ ball (0 : ℂ) 1 := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_range, mem_insert_iff,
      mem_image, mem_Iio] at hx
    rcases hx with rfl | ⟨k, -, rfl⟩
    exacts [hp, hd k]
  choose G hG hGf using fun n ↦ h _ (hs n)
  obtain ⟨φ, g, hφ, hgd, hlim⟩ := montel isOpen_ball (fun n ↦ (hG n).differentiableOn)
    (isLocallyBoundedOn_of_forall_norm_le fun n _ hz ↦ (hG n).norm_apply_le_one hz)
  -- At a point of the disc where the subsequence eventually takes the value of `f`, so does `g`.
  have hval {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hev : ∀ᶠ n in atTop, G (φ n) x = f x) :
      g x = f x :=
    tendsto_nhds_unique (hlim.tendsto_at hx) (tendsto_const_nhds.congr' (hev.mono fun _ ↦ Eq.symm))
  refine ⟨g, ⟨hgd, fun z hz ↦ isClosed_closedBall.mem_of_tendsto (hlim.tendsto_at hz)
      (Eventually.of_forall fun n ↦ (hG _).mapsTo hz)⟩,
    hval hp (Eventually.of_forall fun n ↦ hGf _ (Finset.mem_insert_self _ _)),
    fun k ↦ hval (hd k) ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop k] with n hn
  exact hGf _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))

/-- A function that agrees with some Schur function on each finite subset of the open unit disc
is a Schur function. -/
theorem isSchurFunction_of_forall_finset_exists_eqOn {f : ℂ → ℂ}
    (h : ∀ s : Finset ℂ, ↑s ⊆ ball (0 : ℂ) 1 → ∃ g, IsSchurFunction g ∧ EqOn g f s) :
    IsSchurFunction f := by
  have h₀ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨t, htc, htb, hbt⟩ := TopologicalSpace.exists_countable_dense_subset (ball (0 : ℂ) 1)
  obtain ⟨d, rfl⟩ := htc.exists_eq_range (closure_nonempty_iff.mp ⟨0, hbt h₀⟩)
  have hd (k : ℕ) : d k ∈ ball (0 : ℂ) 1 := htb (mem_range_self k)
  obtain ⟨g, hg, -, hgd⟩ := exists_isSchurFunction_eq_apply_and_eq_apply_seq h hd h₀
  refine hg.congr fun p hp ↦ ?_
  obtain ⟨gp, hgp, hgpp, hgpd⟩ := exists_isSchurFunction_eq_apply_and_eq_apply_seq h hd hp
  have heq : EqOn g gp (ball 0 1) :=
    EqOn.of_subset_closure (by rintro _ ⟨k, rfl⟩; rw [hgd, hgpd])
      hg.differentiableOn.continuousOn hgp.differentiableOn.continuousOn htb hbt
  rw [heq hp, hgpp]

/-- The Pick matrix of a Schur function at finitely many points of the open unit disc, not
necessarily distinct, is positive semidefinite. -/
theorem IsSchurFunction.posSemidef_pickMatrix {ι : Type*} [Finite ι] {f : ℂ → ℂ}
    (hf : IsSchurFunction f) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    (pickMatrix z (f ∘ z)).PosSemidef :=
  (exists_isSchurFunction_interpolating_iff hz _).mp ⟨f, hf, fun _ ↦ rfl⟩

/-- **Positive Pick kernels.** A function `f : ℂ → ℂ` is a Schur function if and only if its Pick
matrix at every finite family of points of the open unit disc is positive semidefinite. No
regularity of `f` is assumed. -/
theorem isSchurFunction_iff_forall_posSemidef_pickMatrix (f : ℂ → ℂ) :
    IsSchurFunction f ↔
      ∀ (n : ℕ) (z : Fin n → ℂ), (∀ i, ‖z i‖ < 1) → (pickMatrix z (f ∘ z)).PosSemidef := by
  refine ⟨fun hf _ _ hz ↦ hf.posSemidef_pickMatrix hz,
    fun h ↦ isSchurFunction_of_forall_finset_exists_eqOn fun s hs ↦ ?_⟩
  let z : Fin s.card → ℂ := fun i ↦ s.equivFin.symm i
  have hz (i : Fin s.card) : ‖z i‖ < 1 := mem_ball_zero_iff.mp (hs (s.equivFin.symm i).property)
  obtain ⟨g, hg, hgz⟩ := (exists_isSchurFunction_interpolating_iff hz _).mpr (h _ z hz)
  refine ⟨g, hg, fun x hx ↦ ?_⟩
  simpa [z] using hgz (s.equivFin ⟨x, hx⟩)

/-- **Positivity of the Pick kernel of the upper half-plane.** If `F` is holomorphic on the open
upper half-plane with nonnegative imaginary part there, then for any family of points `z i` of it,
finite or infinite and not necessarily distinct, the matrix
`[(F (z i) - conj (F (z j))) / (z i - conj (z j))]` is positive semidefinite. -/
theorem _root_.DifferentiableOn.posSemidef_sub_conj_div_sub_conj {ι : Type*} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im) {z : ι → ℂ}
    (hz : ∀ i, z i ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (Matrix.of fun i j ↦ (F (z i) - conj (F (z j))) / (z i - conj (z j))).PosSemidef := by
  -- Positivity only concerns finitely many of the points.
  wlog hι : Finite ι generalizing ι
  · exact Matrix.posSemidef_iff_submatrix_finset.2 fun s ↦
      this (z := fun i : s ↦ z i) (fun i ↦ hz i) inferInstance
  classical
  have := Fintype.ofFinite ι
  -- In Cayley coordinates `F` becomes a Schur function `g`.
  set C : ℂ → ℂ := fun w ↦ (w - I) / (w + I) with hC
  set g : ℂ → ℂ := fun w ↦ C (F (I * (1 + w) / (1 - w)))
  have hmaps := bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hg : IsSchurFunction g :=
    ⟨differentiableOn_sub_I_div_add_I_im_nonneg.comp hF.comp_I_mul_one_add_div_one_sub
        fun w hw ↦ him _ (hmaps hw),
      fun w hw ↦ (bijOn_sub_I_div_add_I_im_nonneg.mapsTo (him _ (hmaps hw))).1⟩
  have hzI (i : ι) : z i + I ≠ 0 := add_I_ne_zero_of_im_nonneg (hz i).le
  have hFI (i : ι) : F (z i) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (him _ (hz i))
  have hgz (i : ι) : g (C (z i)) = C (F (z i)) := by
    simp only [g, hC, I_mul_one_add_sub_I_div_add_I_div_one_sub (hzI i)]
  have hker {u v : ℂ} (hu : u + I ≠ 0) (hv : v + I ≠ 0) :
      1 - C u * conj (C v) =
        -2 * I * (u - conj v) / ((u + I) * conj (v + I)) := by
    have hv' : conj (v + I) ≠ 0 := (map_ne_zero _).2 hv
    simp only [hC, map_div₀]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hu hv')]
    simp only [map_add, map_sub, conj_I]
    ring
  have hCz (i : ι) : ‖C (z i)‖ < 1 :=
    mem_ball_zero_iff.1 (bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hz i))
  -- The two kernels differ by the congruence with `diag ((F z + i) / (z + i))`.
  convert (hg.posSemidef_pickMatrix hCz).mul_mul_conjTranspose_same
    (Matrix.diagonal fun i ↦ (F (z i) + I) / (z i + I)) using 1
  ext i j
  have hzj : conj (z j + I) ≠ 0 := (map_ne_zero _).2 (hzI j)
  have hFj : conj (F (z j) + I) ≠ 0 := (map_ne_zero _).2 (hFI j)
  have hzij := sub_conj_ne_zero_of_im_nonneg (hz i).le (hz j)
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    pickMatrix_apply, Matrix.of_apply, Function.comp_apply, hgz, Pi.star_apply]
  rw [hker (hFI i) (hFI j), hker (hzI i) (hzI j), ← starRingEnd_apply, map_div₀]
  field_simp [hzI i, hFI i, I_ne_zero]

variable {F : ℂ → ℂ}

/-- For distinct real points `x` and `y` at which `F` is continuous from the closed upper
half-plane, the Pick kernel `(F z - conj F w) / (z - conj w)` at `z = x + i ε` and `w = y + i ε`
tends to `(F x - conj F y) / (x - y)` as `ε → 0+`. -/
theorem _root_.ContinuousWithinAt.tendsto_sub_conj_div_sub_conj_of_ne {x y : ℝ}
    (hx : ContinuousWithinAt F {z | 0 ≤ z.im} x) (hy : ContinuousWithinAt F {z | 0 ≤ z.im} y)
    (hxy : x ≠ y) :
    Tendsto (fun ε : ℝ ↦ (F (x + ε * I) - conj (F (y + ε * I))) /
      ((x + ε * I : ℂ) - conj (y + ε * I : ℂ))) (𝓝[>] 0)
      (𝓝 ((F x - conj (F y)) / (x - y))) := by
  have hcont {t : ℝ} (ht : ContinuousWithinAt F {z | 0 ≤ z.im} t) :
      Tendsto (fun ε : ℝ ↦ F (t + ε * I)) (𝓝[>] 0) (𝓝 (F t)) :=
    ht.tendsto.comp ((Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos t).mono_right
      (nhdsWithin_mono _ fun z (hz : 0 < z.im) ↦ hz.le))
  have hpt (t : ℝ) : Tendsto (fun ε : ℝ ↦ (t + ε * I : ℂ)) (𝓝[>] 0) (𝓝 (t : ℂ)) :=
    (Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos t).mono_right nhdsWithin_le_nhds
  have hden : (x : ℂ) - conj (y : ℂ) ≠ 0 := by
    rw [conj_ofReal]
    exact sub_ne_zero.2 (ofReal_injective.ne hxy)
  have hlim := ((hcont hx).sub (hcont hy).conj).div ((hpt x).sub (hpt y).conj) hden
  rwa [conj_ofReal] at hlim

/-- If `F` is real at the real point `x` and has derivative `F'` there from the closed upper
half-plane, then the Pick kernel `(F z - conj F z) / (z - conj z)` at `z = x + i ε` tends to the
real part of `F'` as `ε → 0+`. -/
theorem _root_.HasDerivWithinAt.tendsto_sub_conj_div_sub_conj_self {x : ℝ} {F' : ℂ}
    (hx : HasDerivWithinAt F F' {z | 0 ≤ z.im} x) (hx0 : (F x).im = 0) :
    Tendsto (fun ε : ℝ ↦ (F (x + ε * I) - conj (F (x + ε * I))) /
      ((x + ε * I : ℂ) - conj (x + ε * I : ℂ))) (𝓝[>] 0) (𝓝 (F'.re : ℂ)) := by
  have hpt := (Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos x).mono_right
    (nhdsWithin_mono _ (show {z : ℂ | 0 < z.im} ⊆ {z | 0 ≤ z.im} \ {(x : ℂ)} from
      fun z (hz : 0 < z.im) ↦ ⟨hz.le, fun h ↦ hz.ne' (by rw [show z = x from h, ofReal_im])⟩))
  refine ((continuous_ofReal.comp continuous_re).continuousAt.tendsto.comp
    ((hasDerivWithinAt_iff_tendsto_slope.1 hx).comp hpt)).congr fun ε ↦ ?_
  -- Both sides are `Im F z / ε`.
  have hslope : (slope F x (x + ε * I)).re = (F (x + ε * I)).im / ε := by
    rw [slope_def_field, add_sub_cancel_left, ← div_div]
    simp [div_I, hx0]
  simp only [Function.comp_apply, hslope, sub_conj]
  simp [mul_div_mul_right _ _ I_ne_zero, mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

end TauCeti
