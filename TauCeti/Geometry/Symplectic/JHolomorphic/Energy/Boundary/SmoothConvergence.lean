/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.Convergence
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.HalfPlane.Smooth
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.HalfPlane
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.Sobolev.Local.HalfPlane
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Smooth convergence up to the boundary away from bubbling points

Let `J` be a smooth almost complex structure, written as a matrix-valued function
`J : V → (V →L[ℝ] V)` on an open set `W` of a finite-dimensional real inner product space, let
`K ⊆ W` be compact, and let `L ⊆ V` be a subspace of half the dimension of `V` such that `J(p)`
maps `L` into `Lᗮ` for `p ∈ L ∩ W`. A sequence of solutions of `∂ₜu = J(u) ∂ₛu` on
`{0 ≤ im z} ∩ U`, `U ⊆ ℂ` open, regular up to the real axis, with boundary values in `L`, image in
`K` and uniformly bounded energy, has a subsequence converging **with all its derivatives**,
locally uniformly on `({0 ≤ im z} ∩ U) \ Z` for a finite set `Z` of bubbling points, which may lie
on the real axis. The limit is smooth there up to the real axis, solves the same equation, takes
values in `K` and maps the real axis into `L`. The same subsequence keeps energy at least `δ`
concentrating at each point of `Z`. This upgrades the locally uniform convergence of
`TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq_off_finset`
to the `C^∞` convergence that Gromov compactness for discs and strips with totally real boundary
conditions asserts away from the bubbling points, before the bubbles are rescaled.

The derivatives up to the real axis are the derivatives within the closed upper half-plane.

## The argument

The core statement assumes derivative bounds instead of an energy bound: solutions on
`Ω ∩ {0 ≤ im z}`, `Ω` open, whose derivatives are bounded on the compact subsets of
`Ω ∩ {0 ≤ im z}` uniformly in `n`, have a subsequence converging with all its derivatives. They
are weak solutions of the Cauchy–Riemann equation `∂ₛu + J(u) ∂ₜu = 0` on `Ω ∩ {0 ≤ im z}`
(`TauCeti.isWeakCauchyRiemannOn_inter_setOf_im_nonneg_of_contDiffOn`) whose weak derivatives are
bounded in `Lᵖ` on the upper halves of the relatively compact open subsets of `Ω`
(`TauCeti.exists_forall_hasWeakFDerivOn_upperHalf_eLpNorm_le_of_norm_fderivWithin_le`). The
structure `J` is replaced by a smooth map on all of `V` agreeing with `J` near `K`
(`ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact`), hence along the solutions. The boundary
condition is carried by the reflection in `L`, which fixes the boundary values and, as `L` has
half the dimension of `V`, anticommutes with `J(p)` for `p ∈ K ∩ L`
(`Submodule.reflection_apply_eq_neg_apply_reflection`). Smooth compactness up to a totally real
boundary (McDuff–Salamon, Theorem B.4.2 and Remark B.4.3, in the form
`TauCeti.exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_halfPlane`)
then gives the subsequence. The equation passes to the limit pointwise.

Under an energy bound, the subsequence of
`TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq_off_finset` has
derivatives bounded on the compact subsets of `({0 ≤ im z} ∩ U) \ Z`, so the core statement
applies on `Ω = U \ Z`.

When the solutions are already known to converge pointwise, every subsequence has a further
subsequence converging with all its derivatives, necessarily to the same limit, so the whole
sequence converges with all its derivatives. This is the form used for rescaled solutions, which
are only defined on growing domains: their pointwise limit is extracted first, and the
convergence of the derivatives is then checked on each bounded domain separately.

## Main results

* `TauCeti.exists_subseq_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_norm_le`:
  `J`-holomorphic half-discs with boundary on `L`, compact target image and locally bounded
  derivatives have a subsequence converging with all derivatives up to the real axis, to a smooth
  `J`-holomorphic limit with boundary on `L`.
* `TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_subseq_off_finset`:
  bounded-energy `J`-holomorphic half-discs with boundary on `L` and compact target image have a
  subsequence converging with all derivatives up to the real axis off finitely many bubbling
  points, to a smooth `J`-holomorphic limit with boundary on `L`.
* `TauCeti.contDiffOn_and_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_tendsto`:
  `J`-holomorphic half-discs with boundary on `L`, compact target image and uniformly bounded
  derivatives that converge pointwise converge with all derivatives up to the real axis.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 and Appendix B.4.
-/

public section

open Complex Filter MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {J : V → V →L[ℝ] V} {W K : Set V} {L : Submodule ℝ V}

/-! ### Smooth convergence under gradient bounds -/

/-- A smooth `J` on `W ⊇ K` agrees on `K` with a smooth map on all of `V`. When `L` has half the
dimension of `V` and `J(p)` maps `L` into `Lᗮ` for `p ∈ L ∩ W`, this map anticommutes with the
reflection in `L` at the points of `K ∩ L`. -/
private theorem exists_contDiff_eqOn_reflection_apply_eq_neg (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ∞ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hLV : finrank ℝ V = 2 * finrank ℝ L)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0) :
    ∃ J' : V → V →L[ℝ] V, ContDiff ℝ ∞ J' ∧ EqOn J' J K ∧
      ∀ x ∈ K, x ∈ L → ∀ w, L.reflection (J' x w) = -J' x (L.reflection w) := by
  obtain ⟨J', hJ', -, -, -, hJ'K⟩ :=
    ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact (n := ⊤) hJ hK hW hKW
  refine ⟨J', hJ', fun x hx => (hJ'K x hx).eq_of_nhds, fun x hxK hxL w => ?_⟩
  rw [(hJ'K x hxK).eq_of_nhds]
  exact L.reflection_apply_eq_neg_apply_reflection (A := (J x : V →ₗ[ℝ] V)) (hJsq x hxK)
    (fun w hw => (Submodule.mem_orthogonal _ _).2 fun v hv => hJL x ⟨hxL, hKW hxK⟩ v hv w hw) hLV w

/-- A `C¹` solution of `∂ₜu = J(u) ∂ₛu` on `Ω ∩ {0 ≤ im}` with values in a set `K` on which
`J² = -1` is a weak solution of `∂ₛu + J'(u) ∂ₜu = 0` there, for every `J'` agreeing with `J`
on `K`. -/
private theorem isWeakCauchyRiemannOn_of_fderivWithin_apply_I_eq {p : ℝ≥0∞}
    {J' : V → V →L[ℝ] V} (hJ'K : EqOn J' J K) (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    {Ω : Opens ℂ} {u : ℂ → V} (hu : ContDiffOn ℝ 1 u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ y ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, fderivWithin ℝ u {z | 0 ≤ z.im} y I =
      J (u y) (fderivWithin ℝ u {z | 0 ≤ z.im} y 1))
    (huK : MapsTo u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) K) :
    IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (fun _ x => J' x) (fun _ _ => 0) u := by
  refine isWeakCauchyRiemannOn_inter_setOf_im_nonneg_of_contDiffOn hu fun z hz => ?_
  have hzH := Opens.coe_upperHalf_subset Ω hz
  have h := hCR z hzH
  -- Off the real axis the derivative within the half-plane is the derivative.
  rw [fderivWithin_of_mem_nhds (setOfPred_le_im_mem_nhds (Opens.mem_upperHalf.1 hz).2)] at h
  rw [h, hJ'K (huK hzH), hJsq _ (huK hzH)]
  simp

omit [FiniteDimensional ℝ V] in
/-- The equation `∂ₜu = J(u) ∂ₛu` at a point `y` of `{0 ≤ im}` passes to limits of the values and
first derivatives within `{0 ≤ im}` at `y`, when `J` is continuous at the limit value. -/
private theorem fderivWithin_apply_I_eq_of_tendsto {u : ℕ → ℂ → V} {v : ℂ → V} {y : ℂ}
    (hy : 0 ≤ y.im) (h0 : Tendsto (fun n ↦ u n y) atTop (𝓝 (v y)))
    (h1 : Tendsto (fun n ↦ iteratedFDerivWithin ℝ 1 (u n) {z | 0 ≤ z.im} y) atTop
      (𝓝 (iteratedFDerivWithin ℝ 1 v {z | 0 ≤ z.im} y)))
    (hJ : ContinuousAt J (v y))
    (hCR : ∀ n, fderivWithin ℝ (u n) {z | 0 ≤ z.im} y I =
      J (u n y) (fderivWithin ℝ (u n) {z | 0 ≤ z.im} y 1)) :
    fderivWithin ℝ v {z | 0 ≤ z.im} y I = J (v y) (fderivWithin ℝ v {z | 0 ≤ z.im} y 1) := by
  have hd (w : ℂ) : Tendsto (fun n ↦ fderivWithin ℝ (u n) {z | 0 ≤ z.im} y w) atTop
      (𝓝 (fderivWithin ℝ v {z | 0 ≤ z.im} y w)) := by
    simpa only [Function.comp_def,
      iteratedFDerivWithin_one_apply (uniqueDiffOn_setOfPred_le_im 0 y hy)] using
      ((continuous_eval_const fun _ : Fin 1 => w).tendsto _).comp h1
  exact tendsto_nhds_unique (hd I)
    (((isBoundedBilinearMap_apply.continuous.tendsto _).comp
      ((hJ.tendsto.comp h0).prodMk_nhds (hd 1))).congr fun n => (hCR n).symm)

/-- **Smooth compactness up to the boundary under gradient bounds.** Let `J` be smooth on an
open set `W` containing a compact set `K`, with `J(x)² = -1` on `K`, and let `L` be a subspace of
half the dimension of `V` such that `J(p)` maps `L` into `Lᗮ` for every `p ∈ L ∩ W`. Let `Ω ⊆ ℂ`
be open and let `uₙ` be solutions of `∂ₜu = J(u) ∂ₛu` on `Ω ∩ {0 ≤ im z}`, `C¹` up to the real
axis, mapping the real points of `Ω` into `L` and `Ω ∩ {0 ≤ im z}` into `K`, whose derivatives are
bounded on every compact subset of `Ω ∩ {0 ≤ im z}` uniformly in `n`. Then a subsequence
converges with all its derivatives, locally uniformly on `Ω ∩ {0 ≤ im z}`, to a map `v` that is
smooth there up to the real axis, maps `Ω ∩ {0 ≤ im z}` into `K` and the real points of `Ω` into
`L`, and solves `∂ₜv = J(v) ∂ₛv`. Derivatives are taken within the closed upper half-plane. -/
theorem exists_subseq_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_norm_le
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hLV : finrank ℝ V = 2 * finrank ℝ L)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0)
    {Ω : Opens ℂ} {u : ℕ → ℂ → V} (hu : ∀ n, ContDiffOn ℝ 1 (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ n, ∀ y ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, fderivWithin ℝ (u n) {z | 0 ≤ z.im} y I =
      J (u n y) (fderivWithin ℝ (u n) {z | 0 ≤ z.im} y 1))
    (huL : ∀ n, ∀ y ∈ (Ω : Set ℂ), y.im = 0 → u n y ∈ L)
    (huK : ∀ n, MapsTo (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) K)
    (hb : ∀ C, IsCompact C → C ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} →
      ∃ M, ∀ n, ∀ y ∈ C, ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧
      ContDiffOn ℝ ∞ v ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ∧
      MapsTo v ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) K ∧ (∀ y ∈ (Ω : Set ℂ), y.im = 0 → v y ∈ L) ∧
      (∀ y ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, fderivWithin ℝ v {z | 0 ≤ z.im} y I =
        J (v y) (fderivWithin ℝ v {z | 0 ≤ z.im} y 1)) ∧
      ∀ i : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ i (u (φ n)) {z | 0 ≤ z.im})
        (iteratedFDerivWithin ℝ i v {z | 0 ≤ z.im}) atTop ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨J', hJ', hJ'K, hJR⟩ :=
    exists_contDiff_eqOn_reflection_apply_eq_neg hW hJ hK hKW hJsq hLV hJL
  set H : Set ℂ := {z | 0 ≤ z.im} with hH
  have hsH (s : ℝ) : (s : ℂ) ∈ H := by simp [hH]
  -- Smooth compactness for the weak equation of the smooth structure `J'`, with the boundary
  -- condition carried by the reflection in `L`.
  obtain ⟨φ, v, hφ, hv, -, hvR, hconv⟩ :=
    exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_halfPlane
      (p := 3) (by norm_num) (R := L.reflection) L.reflection_involutive
      (J := fun _ _ x => J' x) (η := fun _ _ _ => 0) (J₀ := fun _ x => J' x) (η₀ := fun _ _ => 0)
      (fun _ => hJ'.comp contDiff_snd) (fun _ => contDiff_const)
      (fun _ => tendstoLocallyUniformly_const _) (fun _ => tendstoLocallyUniformly_const _)
      (fun n => ae_restrict_of_forall_mem
        (Ω.isOpen.measurableSet.inter (Complex.isClosed_setOfPred_le_im 0).measurableSet)
        fun z hz => ContinuousLinearMap.ext fun w => by
          simp [hJ'K (huK n hz), hJsq _ (huK n hz)])
      (fun n => isWeakCauchyRiemannOn_of_fderivWithin_apply_I_eq hJ'K hJsq (hu n) (hCR n) (huK n))
      (fun n s hs => L.reflection_mem_subspace_eq_self (huL n s hs (by simp)))
      (fun n s hs w => hJR _ (huK n ⟨hs, hsH s⟩) (huL n s hs (by simp)) w)
      (fun C hC _ => ⟨K, hK, fun n => (huK n).mono_left hC⟩)
      (exists_forall_hasWeakFDerivOn_upperHalf_eLpNorm_le_of_norm_fderivWithin_le hu hb)
  -- Derivatives within `Ω ∩ {0 ≤ im}` are derivatives within `{0 ≤ im}`, as `Ω` is open.
  have hiter (f : ℂ → V) (i : ℕ) : EqOn (iteratedFDerivWithin ℝ i f ((Ω : Set ℂ) ∩ H))
      (iteratedFDerivWithin ℝ i f H) ((Ω : Set ℂ) ∩ H) := fun z hz => by
    rw [inter_comm]
    exact iteratedFDerivWithin_inter_open Ω.isOpen hz.1
  have hconv' (i : ℕ) : TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ i (u (φ n)) H)
      (iteratedFDerivWithin ℝ i v H) atTop ((Ω : Set ℂ) ∩ H) :=
    ((hconv i).congr fun n => hiter _ i).congr_right (hiter v i)
  have hval : TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop ((Ω : Set ℂ) ∩ H) :=
    tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1
      (by simpa only [iteratedFDerivWithin_zero_eq] using hconv' 0)
  have hvK : MapsTo v ((Ω : Set ℂ) ∩ H) K := fun z hz =>
    hK.isClosed.mem_of_tendsto (hval.tendsto_at hz) (Eventually.of_forall fun n => huK _ hz)
  refine ⟨φ, v, hφ, hv, hvK, fun y hy hy0 => ?_, fun y hy =>
    fderivWithin_apply_I_eq_of_tendsto hy.2 (hval.tendsto_at hy) ((hconv' 1).tendsto_at hy)
      (hJ.continuousOn.continuousAt (hW.mem_nhds (hKW (hvK hy)))) fun n => hCR _ y hy, hconv'⟩
  -- The boundary values are fixed by the reflection in `L`.
  have hy' : ((y.re : ℝ) : ℂ) = y := Complex.ext (by simp) (by simp [hy0])
  have hyΩ : ((y.re : ℝ) : ℂ) ∈ Ω := by
    rw [hy']
    exact hy
  simpa [hy'] using (L.reflection_eq_self_iff _).1 (hvR y.re hyΩ)

/-- Under the hypotheses of
`contDiffOn_and_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_tendsto`, every
subsequence has a further subsequence converging with all its derivatives to the pointwise limit
`v`, which is therefore a smooth solution with boundary values in `L` and values in `K`. -/
private theorem exists_subseq_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_tendsto
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hLV : finrank ℝ V = 2 * finrank ℝ L)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℕ → ℂ → V} {v : ℂ → V} {M : ℝ}
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ 1 (u n) (Ω ∩ {z | 0 ≤ z.im}) ∧
      (∀ y ∈ Ω ∩ {z | 0 ≤ z.im}, fderivWithin ℝ (u n) {z | 0 ≤ z.im} y I =
        J (u n y) (fderivWithin ℝ (u n) {z | 0 ≤ z.im} y 1)) ∧
      (∀ y ∈ Ω, y.im = 0 → u n y ∈ L) ∧ MapsTo (u n) (Ω ∩ {z | 0 ≤ z.im}) K ∧
      ∀ y ∈ Ω ∩ {z | 0 ≤ z.im}, ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ M)
    (hv : ∀ y ∈ Ω ∩ {z | 0 ≤ z.im}, Tendsto (fun n ↦ u n y) atTop (𝓝 (v y)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ContDiffOn ℝ ∞ v (Ω ∩ {z | 0 ≤ z.im}) ∧
      MapsTo v (Ω ∩ {z | 0 ≤ z.im}) K ∧ (∀ y ∈ Ω, y.im = 0 → v y ∈ L) ∧
      (∀ y ∈ Ω ∩ {z | 0 ≤ z.im}, fderivWithin ℝ v {z | 0 ≤ z.im} y I =
        J (v y) (fderivWithin ℝ v {z | 0 ≤ z.im} y 1)) ∧
      ∀ i : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ i (u (ψ (χ n))) {z | 0 ≤ z.im})
        (iteratedFDerivWithin ℝ i v {z | 0 ≤ z.im}) atTop (Ω ∩ {z | 0 ≤ z.im}) := by
  set H : Set ℂ := {z | 0 ≤ z.im} with hH
  obtain ⟨N, hN⟩ := (hψ.tendsto_atTop.eventually hu).exists_forall_of_atTop
  have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  obtain ⟨χ, w, hχ, hw, hwK, hwL, hwCR, hconv'⟩ :=
    exists_subseq_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_norm_le
      (Ω := ⟨Ω, hΩ⟩) (u := fun n ↦ u (ψ (n + N))) hW hJ hK hKW hJsq hLV hJL
      (fun n ↦ (hN' n).1) (fun n ↦ (hN' n).2.1) (fun n ↦ (hN' n).2.2.1)
      (fun n ↦ (hN' n).2.2.2.1) fun C _ hC ↦ ⟨M, fun n y hy ↦ (hN' n).2.2.2.2 y (hC hy)⟩
  -- The coercion of the open set `⟨Ω, hΩ⟩` is `Ω` by definition.
  have hconv (i : ℕ) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ i (u (ψ (χ n + N))) H)
      (iteratedFDerivWithin ℝ i w H) atTop (Ω ∩ H) := hconv' i
  have hχN : StrictMono fun n ↦ χ n + N := fun m n hmn ↦ Nat.add_lt_add_right (hχ hmn) N
  -- The limit `w` of the subsequence is the pointwise limit `v`.
  have hval : TendstoLocallyUniformlyOn (fun n ↦ u (ψ (χ n + N))) w atTop (Ω ∩ H) :=
    tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1
      (by simpa only [iteratedFDerivWithin_zero_eq] using hconv 0)
  have hwv : EqOn w v (Ω ∩ H) := fun y hy ↦ tendsto_nhds_unique (hval.tendsto_at hy)
    ((hv y hy).comp (hψ.comp hχN).tendsto_atTop)
  have hwv' : EqOn w v (H ∩ Ω) := fun y hy ↦ hwv ⟨hy.2, hy.1⟩
  have hiter (i : ℕ) : EqOn (iteratedFDerivWithin ℝ i w H) (iteratedFDerivWithin ℝ i v H)
      (Ω ∩ H) := fun y hy ↦
    (iteratedFDerivWithin_inter_open hΩ hy.1).symm.trans
      ((iteratedFDerivWithin_congr hwv' ⟨hy.2, hy.1⟩ i).trans
        (iteratedFDerivWithin_inter_open hΩ hy.1))
  have hderiv : EqOn (fderivWithin ℝ w H) (fderivWithin ℝ v H) (Ω ∩ H) := fun y hy ↦
    (fderivWithin_inter (hΩ.mem_nhds hy.1)).symm.trans
      ((fderivWithin_congr' hwv' ⟨hy.2, hy.1⟩).trans (fderivWithin_inter (hΩ.mem_nhds hy.1)))
  refine ⟨fun n ↦ χ n + N, hχN, hw.congr hwv.symm, fun y hy ↦ hwv hy ▸ hwK hy,
    fun y hy hy0 ↦ ?_, fun y hy ↦ ?_, fun i ↦ (hconv i).congr_right (hiter i)⟩
  · have hyH : y ∈ Ω ∩ H := ⟨hy, by simp [hH, hy0]⟩
    exact hwv hyH ▸ hwL y hy hy0
  · rw [← hderiv hy, ← hwv hy]
    exact hwCR y hy

/-- **Smooth convergence of convergent half-discs.** Let `J` be smooth on an open set `W`
containing a compact set `K`, with `J(x)² = -1` on `K`, and let `L` be a subspace of half the
dimension of `V` such that `J(p)` maps `L` into `Lᗮ` for every `p ∈ L ∩ W`. Let `Ω ⊆ ℂ` be open
and let `uₙ` eventually be solutions of `∂ₜu = J(u) ∂ₛu` on `Ω ∩ {0 ≤ im z}`, `C¹` up to the real
axis, mapping the real points of `Ω` into `L` and `Ω ∩ {0 ≤ im z}` into `K`, with derivatives
bounded by one constant `M` there. If the `uₙ` converge pointwise on `Ω ∩ {0 ≤ im z}` to `v`, then
`v` is smooth there up to the real axis, maps `Ω ∩ {0 ≤ im z}` into `K` and the real points of `Ω`
into `L`, solves `∂ₜv = J(v) ∂ₛv`, and the derivatives of every order of the whole sequence `uₙ`
converge to those of `v`, locally uniformly on `Ω ∩ {0 ≤ im z}`. Derivatives are taken within the
closed upper half-plane. -/
theorem contDiffOn_and_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_tendsto
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hLV : finrank ℝ V = 2 * finrank ℝ L)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℕ → ℂ → V} {v : ℂ → V} {M : ℝ}
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ 1 (u n) (Ω ∩ {z | 0 ≤ z.im}) ∧
      (∀ y ∈ Ω ∩ {z | 0 ≤ z.im}, fderivWithin ℝ (u n) {z | 0 ≤ z.im} y I =
        J (u n y) (fderivWithin ℝ (u n) {z | 0 ≤ z.im} y 1)) ∧
      (∀ y ∈ Ω, y.im = 0 → u n y ∈ L) ∧ MapsTo (u n) (Ω ∩ {z | 0 ≤ z.im}) K ∧
      ∀ y ∈ Ω ∩ {z | 0 ≤ z.im}, ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ M)
    (hv : ∀ y ∈ Ω ∩ {z | 0 ≤ z.im}, Tendsto (fun n ↦ u n y) atTop (𝓝 (v y))) :
    ContDiffOn ℝ ∞ v (Ω ∩ {z | 0 ≤ z.im}) ∧ MapsTo v (Ω ∩ {z | 0 ≤ z.im}) K ∧
      (∀ y ∈ Ω, y.im = 0 → v y ∈ L) ∧
      (∀ y ∈ Ω ∩ {z | 0 ≤ z.im}, fderivWithin ℝ v {z | 0 ≤ z.im} y I =
        J (v y) (fderivWithin ℝ v {z | 0 ≤ z.im} y 1)) ∧
      ∀ i : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ i (u n) {z | 0 ≤ z.im})
        (iteratedFDerivWithin ℝ i v {z | 0 ≤ z.im}) atTop (Ω ∩ {z | 0 ≤ z.im}) := by
  have key {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :=
    exists_subseq_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_tendsto hW hJ hK hKW
      hJsq hLV hJL hΩ hu hv hψ
  obtain ⟨-, -, hv, hvK, hvL, hvCR, -⟩ := key strictMono_id
  refine ⟨hv, hvK, hvL, hvCR, fun i U hU x hx ↦ ?_⟩
  -- The whole sequence converges uniformly on a compact neighbourhood of `x` in `Ω ∩ {0 ≤ im}`:
  -- else a subsequence stays away from `v`, and has no further subsequence converging to `v`.
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.1 hΩ x hx.1
  set C : Set ℂ := closedBall x (δ / 2) ∩ {z | 0 ≤ z.im}
  have hCΩ : C ⊆ Ω ∩ {z | 0 ≤ z.im} := fun y hy ↦
    ⟨hδΩ (closedBall_subset_ball (half_lt_self hδ) hy.1), hy.2⟩
  have hCc : IsCompact C :=
    (isCompact_closedBall x (δ / 2)).inter_right (Complex.isClosed_setOfPred_le_im 0)
  refine ⟨C, mem_of_superset (inter_mem_nhdsWithin _ (closedBall_mem_nhds x (half_pos hδ)))
    fun y hy ↦ ⟨hy.2, hy.1.2⟩, ?_⟩
  by_contra hne
  obtain ⟨ψ, hψ, hψU⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
  obtain ⟨χ, -, -, -, -, -, hconv⟩ := key hψ
  obtain ⟨n, hn⟩ := ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hCc).1
    ((hconv i).mono hCΩ) U hU).exists
  exact hψU (χ n) hn

/-! ### Smooth convergence off bubbling points -/

/-- **Smooth compactness up to the boundary off finitely many bubbling points.** Let `J` be
smooth on an open set `W` containing a compact set `K`, with `J(x)² = -1` on `K`, and let `L` be
a subspace of half the dimension of `V` such that `J(p)` maps `L` into `Lᗮ` for every
`p ∈ L ∩ W`. There is a threshold `δ > 0` with the following property. Let `U ⊆ ℂ` be open and let
`uₖ` be solutions of `∂ₜu = J(u) ∂ₛu` on `{0 ≤ im z} ∩ U`, `C³` up to the real axis, mapping the
axis into `L` and `{0 ≤ im z} ∩ U` into `K`, with integrable energy density and energy
`∫ ‖∂ₛuₖ‖² ≤ E` over `{0 ≤ im z} ∩ U`. Then there are a subsequence `φ`, a finite set
`Z ⊆ {0 ≤ im z} ∩ U` with `#Z * δ ≤ E`, and a map `v` such that:

* along `φ`, every disc about a point of `Z` eventually carries energy at least `δ` in
  `{0 ≤ im z} ∩ U`;
* `v` is smooth on `({0 ≤ im z} ∩ U) \ Z`, maps it into `K`, maps its points on the real axis into
  `L`, and solves `∂ₜv = J(v) ∂ₛv` there;
* the derivatives of every order of `u_{φ n}` converge to those of `v`, locally uniformly on
  `({0 ≤ im z} ∩ U) \ Z`.

Derivatives are taken within the closed upper half-plane. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_subseq_off_finset
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hLV : finrank ℝ V = 2 * finrank ℝ L)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0) :
    ∃ δ > 0, ∀ ⦃U : Set ℂ⦄ ⦃u : ℕ → ℂ → V⦄ ⦃E : ℝ⦄, IsOpen U →
      (∀ k, ContDiffOn ℝ 3 (u k) ({z | 0 ≤ z.im} ∩ U)) →
      (∀ k, ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, fderivWithin ℝ (u k) {z | 0 ≤ z.im} y I =
        J (u k y) (fderivWithin ℝ (u k) {z | 0 ≤ z.im} y 1)) →
      (∀ k, ∀ y ∈ U, y.im = 0 → u k y ∈ L) →
      (∀ k, MapsTo (u k) ({z | 0 ≤ z.im} ∩ U) K) →
      (∀ k, IntegrableOn (fun y ↦ ‖fderivWithin ℝ (u k) {z | 0 ≤ z.im} y 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ U)) →
      (∀ k, ∫ y in {z : ℂ | 0 ≤ z.im} ∩ U, ‖fderivWithin ℝ (u k) {z | 0 ≤ z.im} y 1‖ ^ 2 ≤ E) →
      ∃ (φ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → V), StrictMono φ ∧
        ↑Z ⊆ {z : ℂ | 0 ≤ z.im} ∩ U ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ ({z : ℂ | 0 ≤ z.im} ∩ U),
          ‖fderivWithin ℝ (u (φ n)) {z | 0 ≤ z.im} y 1‖ ^ 2) ∧
        ContDiffOn ℝ ∞ v (({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z) ∧
        MapsTo v (({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z) K ∧
        (∀ y ∈ ({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z, y.im = 0 → v y ∈ L) ∧
        (∀ y ∈ ({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z, fderivWithin ℝ v {z | 0 ≤ z.im} y I =
          J (v y) (fderivWithin ℝ v {z | 0 ≤ z.im} y 1)) ∧
        ∀ i : ℕ, TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ i (u (φ n)) {z | 0 ≤ z.im})
          (iteratedFDerivWithin ℝ i v {z | 0 ≤ z.im}) atTop (({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z) := by
  obtain ⟨δ, hδ, hδprop⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq_off_finset hW
      (hJ.of_le (by simp)) hK hKW hJsq L.isClosed_of_finiteDimensional hJL
  refine ⟨δ, hδ, fun U u E hU hu hCR huL huK hint hE => ?_⟩
  obtain ⟨ψ, Z, -, hψ, hZ, hZE, hconc, hb, -⟩ := hδprop hU hu hCR huL huK hint hE
  -- Off the bubbling points the derivatives are bounded, on the open set `Ω = U \ Z`.
  set Ω : Opens ℂ := ⟨U \ ↑Z, hU.sdiff Z.finite_toSet.isClosed⟩
  have hΩH : (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} = ({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z := by
    ext z
    simp only [Ω, Opens.coe_mk, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hΩHU : (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ {z | 0 ≤ z.im} ∩ U := hΩH ▸ sdiff_subset
  obtain ⟨χ, v, hχ, hv, hvK, hvL, hvCR, hconv⟩ :=
    exists_subseq_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_norm_le (Ω := Ω)
      (u := fun n => u (ψ n)) hW hJ hK hKW hJsq hLV hJL
      (fun n => ((hu (ψ n)).of_le (by norm_num)).mono hΩHU) (fun n y hy => hCR _ y (hΩHU hy))
      (fun n y hy => huL _ y hy.1) (fun n => (huK (ψ n)).mono_left hΩHU)
      fun C hCc hC => hb C hCc (hΩH ▸ hC)
  refine ⟨ψ ∘ χ, Z, v, hψ.comp hχ, hZ, hZE,
    fun z hz ε hε => hχ.tendsto_atTop.eventually (hconc z hz ε hε), hΩH ▸ hv, hΩH ▸ hvK,
    fun y hy => hvL y ⟨hy.1.2, hy.2⟩, fun y hy => hvCR y (hΩH ▸ hy), fun i => hΩH ▸ hconv i⟩

end TauCeti
