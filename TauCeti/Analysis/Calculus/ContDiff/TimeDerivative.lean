/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ContDiff.Uncurry
import TauCeti.Analysis.Calculus.MeanValue.Puncture

/-!
# Joint smoothness from spatial jets and time derivatives

Let `𝕜` be a real or complex normed field, let `S ⊆ 𝕜` and `U ⊆ E` be open,
and let `f j : 𝕜 → E → F`, `j : ℕ`, be a
sequence of time-dependent maps in which each is the time derivative of the previous one, jet by
jet: for every order `m`, the spatial derivative `D^m (f j t) x` is differentiable in `t` with
derivative `D^m (f (j + 1) t) x`. If moreover the spatial slices are smooth on `U` and all these
spatial derivatives are jointly continuous in `(t, x)` on `S × U`, then `(t, x) ↦ f 0 t x` is
jointly smooth on `S × U` (`contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv`). The finite-order
statement requires spatial regularity `C^(n - j)` for `j ≤ n`, continuity of jets for
`j + m ≤ n`, and their time derivatives only for `j + m < n`
(`contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv_of_le`).

This is a converse to the joint continuity of the spatial jets of a jointly smooth family. Its use
is to recognize a curve `t ↦ f t` in a space of smooth maps or sections, differentiable to all
orders for the topology of compact convergence of all derivatives, as a jointly smooth family:
for such a curve the hypotheses are the continuity and the differentiability of the curve, read
through the continuous linear maps `f ↦ D^m f x`.

The proof increases the joint regularity of all spatial jets simultaneously. At each step,
the partial derivatives of the `q`-th jet of `f j` are the `q`-th jet of `f (j + 1)` in time
and the `(q + 1)`-th jet of `f j` in space.

On an open set of times over a real or complex normed field,
`IsOpen.contDiffOn_succ_iteratedFDeriv_of_hasDerivAt` gains one order of joint regularity of a
spatial jet from its time derivative and the next spatial jet. On an open real time domain,
suppose the spatial slices are smooth and all spatial jets are jointly continuous. If every
finite order of joint regularity of the jets passes to their prescribed time derivatives, the
jets are jointly smooth even when the derivatives are given only away from a single time
(`IsOpen.contDiffOn_iteratedFDeriv_of_hasDerivAt_iteratedFDeriv_of_ne`). At that time, continuity
gives the proposed derivative by `Filter.Eventually.hasDerivAt_of_nhdsNE`. The zeroth-jet
equivalence recovers joint smoothness of the family.

## References

* John Morgan and Gang Tian, *Ricci Flow and the Poincaré Conjecture*,
  Clay Mathematics Monographs 3, 2007.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Set Function Filter Topology
open scoped ContDiff

namespace TauCeti

universe u v

/-- One order of joint regularity follows from the same order of regularity of both
partial derivatives, expressed as the time derivative and the next spatial derivative.
The current spatial jet need only be differentiable in space. -/
theorem _root_.IsOpen.contDiffOn_succ_iteratedFDeriv_of_hasDerivAt
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : Set E} {J : Set 𝕜} (hU : IsOpen U) (hJ : IsOpen J)
    {f : 𝕜 → E → F} {q : ℕ} {k : ℕ∞} {Q : 𝕜 → E → E [×q]→L[𝕜] F}
    (hspatial : ∀ t ∈ J, DifferentiableOn 𝕜 (iteratedFDeriv 𝕜 q (f t)) U)
    (htime : ∀ t ∈ J, ∀ x ∈ U, HasDerivAt (fun s ↦ iteratedFDeriv 𝕜 q (f s) x) (Q t x) t)
    (hQ : ContDiffOn 𝕜 k (uncurry Q) (J ×ˢ U))
    (hnext : ContDiffOn 𝕜 k (fun p : 𝕜 × E ↦ iteratedFDeriv 𝕜 (q + 1) (f p.1) p.2)
      (J ×ˢ U)) :
    ContDiffOn 𝕜 ((k : ℕ∞ω) + 1) (fun p : 𝕜 × E ↦ iteratedFDeriv 𝕜 q (f p.1) p.2)
      (J ×ˢ U) := by
  let spaceMap : (E [×(q + 1)]→L[𝕜] F) ≃ₗᵢ[𝕜] (E →L[𝕜] (E [×q]→L[𝕜] F)) :=
    continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (q + 1) ↦ E) F
  let dx := fun t x ↦ spaceMap (iteratedFDeriv 𝕜 (q + 1) (f t) x)
  -- Specify both spaces to select the same module instances as the spatial jets.
  have hs : ContDiff 𝕜 k spaceMap := LinearIsometryEquiv.contDiff (𝕜 := 𝕜) (n := k)
    (E := E [×(q + 1)]→L[𝕜] F) (F := E →L[𝕜] (E [×q]→L[𝕜] F)) spaceMap
  have hdx : ContDiffOn 𝕜 k (uncurry dx) (J ×ˢ U) := hs.comp_contDiffOn hnext
  have hspace (t : 𝕜) (ht : t ∈ J) (x : E) (hx : x ∈ U) :
      HasFDerivAt (iteratedFDeriv 𝕜 q (f t)) (dx t x) x := by
    simpa only [fderiv_iteratedFDeriv, Function.comp_apply, dx, spaceMap] using
      ((hspatial t ht).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  exact hJ.contDiffOn_uncurry_succ_of_hasDerivAt_of_hasFDerivAt hU htime hspace hQ hdx

section RCLike

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {U : Set E} {S : Set 𝕜}

/-- **Joint smoothness from spatial jets and time derivatives**, at finite order `n`. Let
`f j : 𝕜 → E → F` be maps which are `C^(n - j)` in space on the open set `U` for `j ≤ n`.
Their spatial jets of order `m` are jointly continuous on `S × U` for `j + m ≤ n`, and for
`j + m < n` the jets of `f j t` have time derivative the jets of `f (j + 1) t` on `S`.
Then `(t, x) ↦ f 0 t x` is `C^n` on `S × U`. -/
theorem contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv_of_le (hU : IsOpen U) (hS : IsOpen S)
    (n : ℕ) {f : ℕ → 𝕜 → E → F}
    (hf : ∀ j, j ≤ n → ∀ t ∈ S, ContDiffOn 𝕜 (↑(n - j) : ℕ∞ω) (f j t) U)
    (hcont : ∀ j m, j + m ≤ n →
      ContinuousOn (fun p : 𝕜 × E ↦ iteratedFDeriv 𝕜 m (f j p.1) p.2) (S ×ˢ U))
    (hderiv : ∀ j m, j + m < n → ∀ t ∈ S, ∀ x ∈ U,
      HasDerivAt (fun s ↦ iteratedFDeriv 𝕜 m (f j s) x) (iteratedFDeriv 𝕜 m (f (j + 1) t) x) t) :
    ContDiffOn 𝕜 n (uncurry (f 0)) (S ×ˢ U) := by
  have hfinite (k : ℕ) : ∀ j q : ℕ, j + q + k ≤ n → ContDiffOn 𝕜 k
      (fun p : 𝕜 × E ↦ iteratedFDeriv 𝕜 q (f j p.1) p.2) (S ×ˢ U) := by
    induction k with
    | zero =>
      intro j q hq
      simpa only [Nat.cast_zero] using contDiffOn_zero.mpr (hcont j q (by omega))
    | succ k ih =>
      intro j q hq
      have hqj : q < n - j := by omega
      simpa only [Nat.cast_add, Nat.cast_one, WithTop.coe_natCast] using
        hU.contDiffOn_succ_iteratedFDeriv_of_hasDerivAt (f := f j) (k := k) hS
        (fun t ht ↦ (hf j (by omega) t ht).differentiableOn_iteratedFDeriv_of_isOpen
          (by exact_mod_cast hqj) hU)
        (fun t ht x hx ↦ hderiv j q (by omega) t ht x hx)
        (ih (j + 1) q (by omega)) (ih j (q + 1) (by omega))
  let e := (continuousMultilinearCurryFin0 𝕜 E F).symm.toContinuousLinearEquiv
  apply e.comp_contDiffOn_iff.mp
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, Function.uncurry,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, e] using hfinite n 0 0 (by simp)

/-- **Joint smoothness from spatial jets and time derivatives.** Let `f j : 𝕜 → E → F` be maps
which are smooth in space on the open set `U`, whose spatial jets of every order are jointly
continuous on `S × U`, and such that the jets of `f j t` have time derivative the jets of
`f (j + 1) t` on the open set `S`. Then `(t, x) ↦ f 0 t x` is smooth on `S × U`. -/
theorem contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv (hU : IsOpen U) (hS : IsOpen S)
    {f : ℕ → 𝕜 → E → F} (hf : ∀ j t, t ∈ S → ContDiffOn 𝕜 ∞ (f j t) U)
    (hcont : ∀ j m,
      ContinuousOn (fun p : 𝕜 × E ↦ iteratedFDeriv 𝕜 m (f j p.1) p.2) (S ×ˢ U))
    (hderiv : ∀ j m t, t ∈ S → ∀ x ∈ U, HasDerivAt (fun s ↦ iteratedFDeriv 𝕜 m (f j s) x)
      (iteratedFDeriv 𝕜 m (f (j + 1) t) x) t) :
    ContDiffOn 𝕜 ∞ (uncurry (f 0)) (S ×ˢ U) :=
  contDiffOn_infty.2 fun n ↦ contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv_of_le hU hS n
    (fun j _ t ht ↦ (hf j t ht).of_le (WithTop.coe_le_coe.mpr
      (show (↑(n - j) : ℕ∞) ≤ ⊤ from le_top))) (fun j m _ ↦ hcont j m)
    (fun j m _ ↦ hderiv j m)

end RCLike

/-- For smooth spatial slices, jointly continuous spatial jets are jointly smooth if every
finite order of their joint regularity passes to the prescribed time derivatives `Q`. Each
`Q i q` need only agree with the time derivative of its jet away from `T`. -/
theorem _root_.IsOpen.contDiffOn_iteratedFDeriv_of_hasDerivAt_iteratedFDeriv_of_ne
    {E : Type u} {F : Type v} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {S : Set ℝ} (hS : IsOpen S) {T : ℝ}
    (f : ι → ℝ → E → F) (Q : ι → (q : ℕ) → ℝ → E → E [×q]→L[ℝ] F)
    (hspatial : ∀ i t, t ∈ S → ContDiffOn ℝ ∞ (f i t) U)
    (hjets : ∀ i q, ContinuousOn
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (f i p.1) p.2)
      (S ×ˢ U))
    (htime : ∀ i q t, t ∈ S → t ≠ T → ∀ x ∈ U,
      HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (f i s) x) (Q i q t x) t)
    (hr : ∀ k : ℕ,
      (∀ i q, ContDiffOn ℝ k
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (f i p.1) p.2)
        (S ×ˢ U)) →
      ∀ i q, ContDiffOn ℝ k (uncurry (Q i q)) (S ×ˢ U)) :
    ∀ i q, ContDiffOn ℝ ∞
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (f i p.1) p.2)
      (S ×ˢ U) := by
  let W : Set (ℝ × E) := S ×ˢ U
  let J := fun (i : ι) (q : ℕ) (p : ℝ × E) ↦ iteratedFDeriv ℝ q (f i p.1) p.2
  have hzero (i : ι) (q : ℕ) : ContDiffOn ℝ 0 (J i q) W := contDiffOn_zero.mpr (hjets i q)
  have hQT (i : ι) (q : ℕ) : ContinuousOn (uncurry (Q i q)) W :=
    (hr 0 (by simpa only [Nat.cast_zero] using hzero) i q).continuousOn
  -- Extend the time derivative through the join before increasing the joint regularity.
  have htimeFull (i : ι) (q : ℕ) (t : ℝ) (ht : t ∈ S) (x : E) (hx : x ∈ U) :
      HasDerivAt (fun s ↦ J i q (s, x)) (Q i q t x) t := by
    rcases eq_or_ne t T with rfl | hne
    · have hmem := hS.mem_nhds ht
      refine Filter.Eventually.hasDerivAt_of_nhdsNE ?_
        ((ContinuousOn.uncurry_right (f := fun s y ↦ iteratedFDeriv ℝ q (f i s) y)
          x hx (hjets i q)).continuousAt hmem)
        ((ContinuousOn.uncurry_right x hx (hQT i q)).continuousAt hmem)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with s hs hne
      exact htime i q s hs hne x hx
    · exact htime i q t ht hne x hx
  have hfinite (k : ℕ) : ∀ i q, ContDiffOn ℝ k (J i q) W := by
    induction k with
    | zero => simpa only [Nat.cast_zero] using hzero
    | succ k ih =>
      intro i q
      simpa only [Nat.cast_add, Nat.cast_one, WithTop.coe_natCast] using
        hU.contDiffOn_succ_iteratedFDeriv_of_hasDerivAt (f := f i) (k := k) hS
        (fun t ht ↦ (hspatial i t ht).differentiableOn_iteratedFDeriv_of_isOpen (by simp) hU)
        (htimeFull i q) (hr k ih i q) (ih i (q + 1))
  exact fun i q ↦ contDiffOn_infty.mpr (fun k ↦ hfinite k i q)

end TauCeti
