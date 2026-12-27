/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Curvature
public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Shift
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Changing the end Hamiltonians of the pair of pants by continuation

Pair-of-pants products for two choices of end Hamiltonians are compared by gluing continuation
cylinders to the ends of the pair of pants `S = ℂ ∖ {0, 1}`. This file constructs the perturbation
data of this gluing. Given period-one Hamiltonians `G_q` (inner) and `H_q` (outer) on each end `q`
and a neck position `L_q ∈ ℝ`, the datum `TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`
is, in the coordinates `(s, t)` of the end `q` with signed longitudinal coordinate `σ = ±s`,

`β(σ - 1) C_q(σ - L_q, t) dt`,  where  `C_q(s, t) = G_q(t) + β(s) (H_q(t) - G_q(t))`

is the continuation homotopy `TauCeti.Floer.continuationHomotopy` from `G_q` to `H_q` and `β` is
the smooth transition from `0` on `(-∞, 0]` to `1` on `[1, ∞)`. So the datum is the pair-of-pants
datum of `G` wherever `σ ≤ L_q` on every end, it is `H_q(t) dt` once `σ ≥ max 2 (L_q + 1)`, and,
for `L_q ≥ 2`, on the neck `L_q ≤ σ ≤ L_q + 1` it is a continuation datum from `G_q` to `H_q`; for
smaller `L_q` the collar cutoff `β(σ - 1)` also acts on the neck, giving a cutoff-modified
continuation datum. As `L_q → ∞` it breaks into a pair of pants with end Hamiltonians `G` and
continuation cylinders on its ends, while for `L_q ≤ 0` on every end it is the pair-of-pants datum
of `H`. Moving the neck positions along a path gives one-parameter families of pairs of pants whose
broken ends are the two compositions of continuation maps with pair-of-pants products compared by
`TauCeti.NovikovModule.kernelMap_kernelProduct_sub_kernelProduct_kernelMap`.

Compactness of such a family needs an energy bound that is uniform in the neck positions, although
the necks become arbitrarily long. On the end `q` the curvature is
`±(β'(σ - 1) C_q(σ - L_q, t) + β(σ - 1) β'(σ - L_q) (H_q - G_q)(t))`: the first term lives on the
collar `1 ≤ σ ≤ 2` and the second on the neck, and the derivative `β'` has total integral one.
Hence, if `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`, the integrated curvature along any map is
at most `∑ q, (B_q + D_q)` for all neck positions; by the energy identity this bounds the energy by
its topological part plus that constant.

## Main definitions

* `TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`: the pair-of-pants perturbation with
  continuation necks at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones
  `H_q`.

## Main results

* `TauCeti.Floer.contMDiffAt_pairOfPantsContinuationPerturbation`: the perturbation is smooth
  jointly in the neck positions and on `S × M`, for smooth Hamiltonians on a manifold `M`;
  `TauCeti.Floer.contMDiffAt_pairOfPantsContinuationPerturbation_prod` is its restriction to
  fixed neck positions, and
  `TauCeti.Floer.contDiffAt_pairOfPantsContinuationPerturbation_prod` is the `Cⁿ` statement on
  `S × V` for fixed neck positions and a vector space target.
  `TauCeti.Floer.differentiableAt_pairOfPantsContinuationPerturbation_domain`: for `C¹`
  Hamiltonians its components are differentiable in the domain point of `S`;
  `TauCeti.Floer.mdifferentiableAt_pairOfPantsContinuationPerturbation_target`: they are
  differentiable in the target point; and
  `TauCeti.Floer.contMDiffAt_uncurry_pairOfPantsContinuationPerturbation`: in the real coordinates
  of `S` its components are `Cⁿ` jointly in the domain point and the target point, and
  `TauCeti.Floer.contMDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp` adds neck
  positions depending `Cⁿ` on a parameter.
* `TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_forall_le`:
  where every `σ ≤ L_q`, on the pants side of the necks, it is the pair-of-pants perturbation
  of `G`;
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_pos_of_le`:
  where `0 < σ ≤ L_r` on a single end `r`, before the neck, it is the pair-of-pants
  perturbation of `G`, whatever the other neck positions;
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_of_nonpos`: for nonpositive neck positions it
  is the pair-of-pants perturbation of `H`;
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_max_min_of_forall_le`: where every `σ ≤ T`, it
  only depends on the neck positions clamped to `[0, T]`;
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_self`: for `G = H` it is the pair-of-pants
  perturbation of `H`;
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_update_of_le`: below the neck of an end `q`
  at `a`, it is the perturbation with no continuation on `q`, whatever `a`.
* `TauCeti.Floer.pairOfPantsContinuationPerturbation_add`: it is additive in the pair of inner and
  outer Hamiltonians;
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_add_const`: normalizing the inner and outer
  Hamiltonians by functions of time adds the perturbation between those functions, which does not
  depend on the target point (`TauCeti.Floer.pairOfPantsContinuationPerturbation_const_target`).
* `TauCeti.Floer.pairOfPantsContinuationPerturbation_cylindricalEndLift_of_pos`: its pullback to
  the end `q` is `β(σ - 1) C_q(σ - L_q, t) dt`;
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_endShift`: translating along the end `q` by
  `L_q - c` moves its neck to the position `c`: beyond the collar, the pullback of the
  perturbation along the translation is the perturbation with every neck at `c`.
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm`: beyond the neck and
  the collar, where `σ ≥ max 2 (L_q + 1)`, it is `H_q(t) dt`, so there it is the pair-of-pants
  perturbation of `H`
  (`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_le`).
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_mem_Icc`: between
  the collar and the neck, where `2 ≤ σ ≤ L_q`, it is `G_q(t) dt`, so there it is the pair-of-pants
  perturbation of `G`
  (`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_mem_Icc`),
  whatever the neck positions of the other ends.
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_two_le`: beyond the
  collar, where `σ ≥ 2`, it is `C_q(σ - L_q, t) dt`, whatever the neck positions.
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_max_le`: for
  `L_q ≤ Λ` it is `H_q(t) dt` beyond the height `max 2 (Λ + 1)`, which depends only on `Λ`.
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le`: beyond the
  single height `2 + ∑ q, |L_q|`, past every neck, it is `H_q(t) dt` on each end, so there it is
  the pair-of-pants perturbation of `H`
  (`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_sum_le`).
* `SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le`,
  `SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le`:
  for Hamiltonians on a manifold `M` with a two-form `ω`, such as a closed symplectic manifold,
  the integrated curvature is at most `∑ q, (B_q + D_q)`, uniformly in the neck positions.
  `SymplecticForm.lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le`,
  `SymplecticForm.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le` and
  `SymplecticForm.abs_integral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le` are
  the vector-space cases, for the constant form `TauCeti.SymplecticForm.constSmooth`;
  `SymplecticForm.integrable_hamiltonianCurvature_pairOfPantsContinuationPerturbation`: along a
  map continuous on `S` the vector-space curvature is integrable.
* `SmoothTwoForm.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation`: along a
  map continuous on `S`, the curvature is integrable over `S`; in the coordinates of an end it is
  continuous and vanishes outside `1 ≤ σ ≤ max 2 (L_q + 1)`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), Sections 8 and 9, on
  perturbation data on surfaces with strip-like ends and their behaviour along long necks.
-/

public noncomputable section

open Set Real Function MeasureTheory Filter Manifold TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti

namespace Floer

variable {M : Type*}

/-- The pair-of-pants perturbation with continuation necks on its ends. Given period-one
Hamiltonians `G_q` (inner) and `H_q` (outer) on the three ends of `S = ℂ ∖ {0, 1}` and neck
positions `L_q`, at `w ∈ ℂ` and `x ∈ M` it is the covector
`∑ q, β(σ_q - 1) C_q(σ_q - L_q, t_q, x) dt_q`, where `(s_q, t_q)` are the coordinates of the end
`q`, `σ_q = ±s_q` is its signed longitudinal coordinate, `β` is the smooth transition and
`C_q = TauCeti.Floer.continuationHomotopy (G q) (H q)` is the continuation homotopy from `G_q` to
`H_q`. -/
def pairOfPantsContinuationPerturbation (G H : Puncture → ℝ → M → ℝ) (L : Puncture → ℝ) (w : ℂ)
    (x : M) : ℂ →L[ℝ] ℝ :=
  ∑ q, (smoothTransition (q.endSign * (q.endCoord w).re - 1) *
      continuationHomotopy (G q) (H q)
        (q.endSign * (q.endCoord w).re - L q, (q.endCoord w).im) x) •
    q.endAngularForm w

theorem pairOfPantsContinuationPerturbation_def (G H : Puncture → ℝ → M → ℝ) (L : Puncture → ℝ)
    (w : ℂ) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x =
      ∑ q, (smoothTransition (q.endSign * (q.endCoord w).re - 1) *
          continuationHomotopy (G q) (H q)
            (q.endSign * (q.endCoord w).re - L q, (q.endCoord w).im) x) •
        q.endAngularForm w := by
  rw [pairOfPantsContinuationPerturbation]

variable {G H : Puncture → ℝ → M → ℝ} {L : Puncture → ℝ}

/-- The perturbation vanishes at every point where the signed longitudinal coordinate of every
end is at most `1`. -/
theorem pairOfPantsContinuationPerturbation_eq_zero_of_forall_le {w : ℂ}
    (h : ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ 1) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = 0 := by
  rw [pairOfPantsContinuationPerturbation_def]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [smoothTransition.zero_of_nonpos (by linarith [h q]), zero_mul, zero_smul]

/-- **The perturbation is the pair-of-pants datum of `G` on the pants side of the necks.** At a
point where the
signed longitudinal coordinate of every end `q` is at most its neck position `L_q`, the
perturbation is the pair-of-pants perturbation of the inner Hamiltonians `G`. -/
theorem pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_forall_le {w : ℂ}
    (h : ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ L q) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = pairOfPantsPerturbation G w x := by
  rw [pairOfPantsContinuationPerturbation_def, pairOfPantsPerturbation_def]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [continuationHomotopy_of_nonpos (by dsimp only; linarith [h q])]

/-- **Before the neck of an end the datum is the pair-of-pants datum of `G`.** At a point `w` of
the end `r` whose signed longitudinal coordinate `σ_r` satisfies `0 < σ_r ≤ L_r`, the perturbation
with continuation necks is the pair-of-pants perturbation of the inner Hamiltonians `G`: both are
`β(σ_r - 1) G_r(t_r) dt_r` there. No condition on the other neck positions is needed. -/
theorem pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_pos_of_le
    {r : Puncture} {w : ℂ} (hw : 0 < r.endSign * (r.endCoord w).re)
    (hwL : r.endSign * (r.endCoord w).re ≤ L r) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = pairOfPantsPerturbation G w x := by
  rw [pairOfPantsContinuationPerturbation_def, pairOfPantsPerturbation_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = r
  · subst hs
    rw [continuationHomotopy_of_nonpos (by dsimp only; linarith)]
  · have hs' := endSign_mul_re_endCoord_nonpos (Ne.symm hs) (w := w) (by linarith)
    rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]

/-- **Below the neck of the only end where the Hamiltonians differ.** If the inner and outer
Hamiltonians agree on every end other than `q`, then at every point `w` whose signed longitudinal
coordinate on `q` is at most the neck position `L_q`, the pair-of-pants perturbation with
continuation necks is the pair-of-pants perturbation of the inner Hamiltonians `G`. -/
theorem pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_forall_ne_eq_of_le
    {q : Puncture} (hGH : ∀ p ≠ q, G p = H p) {w : ℂ} (hw : q.endSign * (q.endCoord w).re ≤ L q)
    (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = pairOfPantsPerturbation G w x := by
  rw [pairOfPantsContinuationPerturbation_def, pairOfPantsPerturbation_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p = q
  · subst hp
    rw [continuationHomotopy_of_nonpos (by dsimp only; linarith)]
  · rw [← hGH p hp, continuationHomotopy_self]

/-- **Without necks the perturbation is the pair-of-pants datum of `H`.** If every neck position is
nonpositive, the continuation is already complete where the cutoff of each end is nonzero, and the
perturbation is the pair-of-pants perturbation of the outer Hamiltonians `H`. -/
theorem pairOfPantsContinuationPerturbation_of_nonpos (hL : ∀ q, L q ≤ 0) :
    pairOfPantsContinuationPerturbation G H L = pairOfPantsPerturbation H := by
  funext w x
  rw [pairOfPantsContinuationPerturbation_def, pairOfPantsPerturbation_def]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hc : smoothTransition (q.endSign * (q.endCoord w).re - 1) = 0
  · simp [hc]
  · have h₁ := (one_lt_endSign_mul_re_endCoord hc).1
    rw [continuationHomotopy_of_one_le (by dsimp only; linarith [hL q])]

/-- **On a truncation only the neck positions in `[0, T]` matter.** At a point where the signed
longitudinal coordinate of every end is at most `T`, the perturbation does not change when every
neck position is clamped to `[0, T]`: a neck below `0` is complete where the cutoff of its end is
nonzero, and a neck beyond `T` has not begun. -/
theorem pairOfPantsContinuationPerturbation_max_min_of_forall_le {T : ℝ} {w : ℂ}
    (h : ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ T) (L : Puncture → ℝ) (x : M) :
    pairOfPantsContinuationPerturbation G H (fun q ↦ max 0 (min (L q) T)) w x =
      pairOfPantsContinuationPerturbation G H L w x := by
  rw [pairOfPantsContinuationPerturbation_def, pairOfPantsContinuationPerturbation_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hc : smoothTransition (q.endSign * (q.endCoord w).re - 1) = 0
  · simp only [hc, zero_mul]
  have h₁ := (one_lt_endSign_mul_re_endCoord hc).1
  have hT := h q
  -- As a function of the neck position, the homotopy is constant below `0` and beyond `T`.
  rw [min_comm, ← congrFun (Set.IccExtend_eq_self (h := (by linarith : (0 : ℝ) ≤ T))
    (fun l ↦ continuationHomotopy (G q) (H q) (q.endSign * (q.endCoord w).re - l,
      (q.endCoord w).im) x)
    (fun l hl ↦ by
      rw [continuationHomotopy_of_one_le (by dsimp only; linarith),
        continuationHomotopy_of_one_le (by dsimp only; linarith)])
    (fun l hl ↦ by
      rw [continuationHomotopy_of_nonpos (by dsimp only; linarith),
        continuationHomotopy_of_nonpos (by dsimp only; linarith)])) (L q)]
  rfl

/-- **Below its neck the position of the neck on an end does not matter.** At a point `w` whose
signed longitudinal coordinate `σ_q` on the end `q` is at most `a`, the pair-of-pants perturbation
with continuation necks whose neck on `q` is at `a` is the perturbation with no continuation on `q`:
the one whose inner and outer Hamiltonians on `q` are both `G_q`, with the same necks on the other
ends. -/
theorem pairOfPantsContinuationPerturbation_update_of_le {q : Puncture} {a : ℝ} {w : ℂ}
    (hw : q.endSign * (q.endCoord w).re ≤ a) (L : Puncture → ℝ) (x : M) :
    pairOfPantsContinuationPerturbation G H (update L q a) w x =
      pairOfPantsContinuationPerturbation G (update H q (G q)) L w x := by
  rw [pairOfPantsContinuationPerturbation_def, pairOfPantsContinuationPerturbation_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  obtain rfl | hr := eq_or_ne r q
  · have h0 : (r.endSign * (r.endCoord w).re - a, (r.endCoord w).im).1 ≤ 0 := by
      dsimp only
      linarith
    simp [continuationHomotopy_of_nonpos h0]
  · rw [update_of_ne hr, update_of_ne hr]

/-- If the inner and outer Hamiltonians agree, the perturbation is their pair-of-pants
perturbation, for all neck positions. -/
@[simp]
theorem pairOfPantsContinuationPerturbation_self (H : Puncture → ℝ → M → ℝ) (L : Puncture → ℝ) :
    pairOfPantsContinuationPerturbation H H L = pairOfPantsPerturbation H := by
  funext w x
  simp [pairOfPantsContinuationPerturbation_def, pairOfPantsPerturbation_def,
    continuationHomotopy_def]

/-- The perturbation with continuation necks is additive in the pair of inner and outer
Hamiltonians. -/
theorem pairOfPantsContinuationPerturbation_add (G G' H H' : Puncture → ℝ → M → ℝ)
    (L : Puncture → ℝ) :
    pairOfPantsContinuationPerturbation (G + G') (H + H') L =
      pairOfPantsContinuationPerturbation G H L + pairOfPantsContinuationPerturbation G' H' L := by
  funext w x
  simp only [Pi.add_apply, pairOfPantsContinuationPerturbation_def, continuationHomotopy_def,
    ← Finset.sum_add_distrib, ← add_smul]
  exact Finset.sum_congr rfl fun q _ ↦ by congr 1; ring

/-- **Normalizing the inner and outer Hamiltonians.** Adding functions `c_q` of time to the inner
Hamiltonians and `d_q` to the outer ones adds the perturbation with continuation necks from the
target-independent Hamiltonians `c_q` to `d_q`. -/
theorem pairOfPantsContinuationPerturbation_add_const (G H : Puncture → ℝ → M → ℝ)
    (c d : Puncture → ℝ → ℝ) (L : Puncture → ℝ) (w : ℂ) (x : M) :
    pairOfPantsContinuationPerturbation (fun q t y ↦ G q t y + c q t)
        (fun q t y ↦ H q t y + d q t) L w x =
      pairOfPantsContinuationPerturbation G H L w x +
        pairOfPantsContinuationPerturbation (fun q t (_ : M) ↦ c q t) (fun q t (_ : M) ↦ d q t)
          L w x :=
  congrFun (congrFun (pairOfPantsContinuationPerturbation_add G (fun q t _ ↦ c q t) H
    (fun q t _ ↦ d q t) L) w) x

/-- The perturbation with continuation necks between target-independent Hamiltonians does not
depend on the target point. -/
theorem pairOfPantsContinuationPerturbation_const_target (c d : Puncture → ℝ → ℝ)
    (L : Puncture → ℝ) (w : ℂ) (x y : M) :
    pairOfPantsContinuationPerturbation (fun q t (_ : M) ↦ c q t) (fun q t (_ : M) ↦ d q t) L w x =
      pairOfPantsContinuationPerturbation (fun q t (_ : M) ↦ c q t) (fun q t (_ : M) ↦ d q t)
        L w y := by
  simp only [pairOfPantsContinuationPerturbation_def, continuationHomotopy_def]

/-- **The perturbation on an end.** On the part `±s > 0` of the end `q`, the pullback of the
perturbation along the end lift `φ` is `β(±s - 1) C_q(±s - L_q, t) dt`: it sends a tangent vector
`v` of the cylinder to `Im v · β(±s - 1) C_q(±s - L_q, t)`, where `C_q` is the continuation
homotopy from `G_q` to `H_q`. -/
theorem pairOfPantsContinuationPerturbation_cylindricalEndLift_of_pos {q : Puncture}
    (hG : Periodic (G q) 1) (hH : Periodic (H q) 1) {z : ℂ} (hz : 0 < q.endSign * z.re) (x : M)
    (v : ℂ) :
    pairOfPantsContinuationPerturbation G H L (q.cylindricalEndLift z) x
        (deriv q.cylindricalEndLift z * v) =
      v.im * (smoothTransition (q.endSign * z.re - 1) *
        continuationHomotopy (G q) (H q) (q.endSign * z.re - L q, z.im) x) := by
  rw [pairOfPantsContinuationPerturbation, Finset.sum_eq_single q]
  · obtain ⟨k, hk⟩ := q.exists_endCoord_cylindricalEndLift z
    have hre : (q.endCoord (q.cylindricalEndLift z)).re = z.re := by simp [hk]
    have him : (q.endCoord (q.cylindricalEndLift z)).im = z.im + k := by simp [hk]
    have hGp : G q (z.im + k) x = G q z.im x := by simpa using congrFun (hG.int_mul k z.im) x
    have hHp : H q (z.im + k) x = H q z.im x := by simpa using congrFun (hH.int_mul k z.im) x
    rw [smul_apply, endAngularForm_cylindricalEndLift, hre, him, smul_eq_mul,
      mul_comm]
    simp only [continuationHomotopy_def, hGp, hHp]
  · intro r _ hr
    simp [smoothTransition_endCoord_cylindricalEndLift_eq_zero hr hz]
  · simp

/-- **The neck of an end in coordinates independent of its position.** Let `χ` be the translation
`TauCeti.ThricePuncturedSphere.Puncture.endShift q (L q - c)` along the end `q`, with derivative
`λ = e^{-2π (±(L q - c))}`, which moves the neck at `L q` to the position `c ≤ L q`. At every point
`w` whose signed longitudinal coordinate on the end `q` is at least `2`, the datum with neck
positions `L` at `χ w`, evaluated on `λ v`, is the datum with every neck at `c`, at `w`, evaluated
on `v`: beyond the collar both are the continuation homotopy `C_q(σ - c, t) dt`. -/
theorem pairOfPantsContinuationPerturbation_endShift {q : Puncture} (hG : Periodic (G q) 1)
    (hH : Periodic (H q) 1) {c : ℝ} (hc : c ≤ L q) {w : ℂ}
    (hw : 2 ≤ q.endSign * (q.endCoord w).re) (x : M) (v : ℂ) :
    pairOfPantsContinuationPerturbation G H L (q.endShift (L q - c) w) x
        ((Real.exp (-(2 * π * (q.endSign * (L q - c)))) : ℂ) * v) =
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) w x v := by
  -- Write `w` as the end lift of its end coordinate `z`, and `v` as the image of a tangent vector
  -- `v'` of the cylinder at `z`; the translate of `w` is the end lift of `z ± (L q - c)`.
  set z := q.endCoord w
  have hcw : w ≠ q.endCenter := q.ne_endCenter_of_endSign_mul_re_endCoord_pos (by linarith)
  have hd := q.deriv_cylindricalEndLift_ne_zero z
  set v' := v / deriv q.cylindricalEndLift z
  have hre := q.endSign_mul_re_endCoord_endShift (L q - c) hcw
  have key : pairOfPantsContinuationPerturbation G H L
      (q.cylindricalEndLift (z + ↑(q.endSign * (L q - c)))) x
        (deriv q.cylindricalEndLift (z + ↑(q.endSign * (L q - c))) * v') =
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (q.cylindricalEndLift z) x
        (deriv q.cylindricalEndLift z * v') := by
    rw [← q.endCoord_endShift _ hcw, pairOfPantsContinuationPerturbation_cylindricalEndLift_of_pos
        hG hH (by rw [hre]; linarith),
      pairOfPantsContinuationPerturbation_cylindricalEndLift_of_pos hG hH (by linarith), hre,
      smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith),
      q.im_endCoord_endShift _ hcw,
      show q.endSign * z.re + (L q - c) - L q = q.endSign * z.re - c by ring]
  rwa [cylindricalEndLift_add_endSign_mul, deriv_cylindricalEndLift_add_endSign_mul,
    q.cylindricalEndLift_endCoord hcw, mul_assoc, mul_div_cancel₀ _ hd] at key

/-- **The perturbation is `C_r(σ - L_r, t_r) dt_r` beyond the collar.** At a point `w` of the end
`r` whose signed longitudinal coordinate `σ` is at least `2`, the perturbation is the angular form
of `r` scaled by the continuation homotopy `C_r` from `G_r` to `H_r` at `(σ - L_r, t_r)`, where
`t_r` is the angular coordinate of `w`, whatever the neck positions. -/
theorem pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_two_le {r : Puncture}
    {w : ℂ} (hw : 2 ≤ r.endSign * (r.endCoord w).re) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x =
      continuationHomotopy (G r) (H r) (r.endSign * (r.endCoord w).re - L r, (r.endCoord w).im)
        x • r.endAngularForm w := by
  rw [pairOfPantsContinuationPerturbation_def, Finset.sum_eq_single r,
    smoothTransition.one_of_one_le (by linarith), one_mul]
  · intro s _ hs
    have hs' := endSign_mul_re_endCoord_nonpos hs.symm (w := w) (by linarith)
    rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_smul]
  · simp

/-- **Beyond the collar an end with no continuation carries the pair-of-pants datum.** At a point
`w` of the end `q` whose signed longitudinal coordinate is at least `2`, the perturbation with no
continuation on `q`, whose inner and outer Hamiltonians on `q` are both `G_q`, is the pair-of-pants
perturbation of the inner Hamiltonians `G`, whatever the neck positions. -/
theorem pairOfPantsContinuationPerturbation_update_self_of_two_le {q : Puncture} {w : ℂ}
    (hw : 2 ≤ q.endSign * (q.endCoord w).re) (L : Puncture → ℝ) (x : M) :
    pairOfPantsContinuationPerturbation G (update H q (G q)) L w x =
      pairOfPantsPerturbation G w x := by
  rw [pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_two_le hw,
    pairOfPantsPerturbation_eq_smul_endAngularForm hw, update_self, continuationHomotopy_self]

/-- **The perturbation is `H_r(t_r) dt_r` beyond the neck and the collar.** At a point `w` of the
end `r` whose signed longitudinal coordinate is at least `2` and at least `L_r + 1`, the
perturbation is the angular form of `r` scaled by the outer Hamiltonian `H_r` at the angular
coordinate of `w`. -/
theorem pairOfPantsContinuationPerturbation_eq_smul_endAngularForm {r : Puncture} {w : ℂ}
    (hw : 2 ≤ r.endSign * (r.endCoord w).re) (hwL : L r + 1 ≤ r.endSign * (r.endCoord w).re)
    (x : M) :
    pairOfPantsContinuationPerturbation G H L w x =
      H r (r.endCoord w).im x • r.endAngularForm w := by
  rw [pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_two_le hw,
    continuationHomotopy_of_one_le (by dsimp only; linarith)]

/-- **Beyond the neck and the collar the perturbation is the pair-of-pants datum of `H`.** At a
point `w` of the end `r` whose signed longitudinal coordinate is at least `2` and at least
`L_r + 1`, the perturbation is the pair-of-pants perturbation of the outer Hamiltonians `H`. -/
theorem pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_le {r : Puncture}
    {w : ℂ} (hw : 2 ≤ r.endSign * (r.endCoord w).re)
    (hwL : L r + 1 ≤ r.endSign * (r.endCoord w).re) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = pairOfPantsPerturbation H w x := by
  rw [pairOfPantsContinuationPerturbation_eq_smul_endAngularForm hw hwL,
    pairOfPantsPerturbation_eq_smul_endAngularForm hw]

/-- **The perturbation is `G_r(t_r) dt_r` between the collar and the neck.** At a point `w` of the
end `r` whose signed longitudinal coordinate lies between `2` and the neck position `L_r`, the
perturbation is the angular form of `r` scaled by the inner Hamiltonian `G_r` at the angular
coordinate of `w`. -/
theorem pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_mem_Icc {r : Puncture}
    {w : ℂ} (hw : r.endSign * (r.endCoord w).re ∈ Icc 2 (L r)) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x =
      G r (r.endCoord w).im x • r.endAngularForm w := by
  rw [pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_two_le hw.1,
    continuationHomotopy_of_nonpos (by dsimp only; linarith [hw.2])]

/-- **Between the collar and the neck the perturbation is the pair-of-pants datum of `G`.** At a
point `w` of the end `r` whose signed longitudinal coordinate lies between `2` and the neck
position `L_r`, the perturbation is the pair-of-pants perturbation of the inner Hamiltonians `G`,
whatever the neck positions of the other ends. -/
theorem pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_mem_Icc {r : Puncture}
    {w : ℂ} (hw : r.endSign * (r.endCoord w).re ∈ Icc 2 (L r)) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = pairOfPantsPerturbation G w x := by
  rw [pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_mem_Icc hw,
    pairOfPantsPerturbation_eq_smul_endAngularForm hw.1]

/-- Beyond the height `2 + ∑ q, |L_q|` on each end, past every neck and collar, the perturbation
is `H_q(t) dt`. -/
theorem pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le {r : Puncture}
    {w : ℂ} (hw : 2 + ∑ q, |L q| ≤ r.endSign * (r.endCoord w).re) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = H r (r.endCoord w).im x • r.endAngularForm w :=
  have hL : L r ≤ ∑ q, |L q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ ↦ abs_nonneg (L q)) (Finset.mem_univ r))
  pairOfPantsContinuationPerturbation_eq_smul_endAngularForm
    (by linarith [Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ abs_nonneg (L q)])
    (by linarith) x

/-- **Beyond `max 2 (Λ + 1)` the perturbation is `H_r(t_r) dt_r` when the neck is at most `Λ`.**
For neck positions with `L_r ≤ Λ`, at a point `w` of the end `r` whose signed longitudinal
coordinate is at least `max 2 (Λ + 1)`, the perturbation is the angular form of `r` scaled by the
outer Hamiltonian `H_r` at the angular coordinate of `w`, whatever the neck positions of the other
ends. So one height serves a whole family of neck positions bounded above on the end `r`. -/
theorem pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_max_le {r : Puncture}
    {w : ℂ} {Λ : ℝ} (hL : L r ≤ Λ) (hw : max 2 (Λ + 1) ≤ r.endSign * (r.endCoord w).re) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = H r (r.endCoord w).im x • r.endAngularForm w :=
  pairOfPantsContinuationPerturbation_eq_smul_endAngularForm ((le_max_left _ _).trans hw)
    (by linarith [le_max_right 2 (Λ + 1)]) x

/-- **Over a compact window of parameters the necks stay below a fixed height.** If the neck
positions `L(p)` depend continuously on `p` over a compact set `C`, there is a height `T` beyond
which, on every end `q`, each perturbation `K_{L(p)}` with `p ∈ C` is the cylindrical datum
`H_q(t) dt` of the outer Hamiltonians. -/
theorem exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm {M P : Type*}
    [TopologicalSpace P] (G H : Puncture → ℝ → M → ℝ) {L : P → Puncture → ℝ} {C : Set P}
    (hC : IsCompact C) (hL : ContinuousOn L C) :
    ∃ T, ∀ p ∈ C, ∀ q w x, T ≤ q.endSign * (q.endCoord w).re →
      pairOfPantsContinuationPerturbation G H (L p) w x =
        H q (q.endCoord w).im x • q.endAngularForm w := by
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn (f := fun p ↦ ∑ q, |L p q|)
    (continuousOn_finsetSum _ fun q _ ↦ ((continuous_apply q).comp_continuousOn hL).abs)
  refine ⟨2 + b, fun p hp q w x hw ↦ ?_⟩
  refine pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le ?_ x
  have hbp := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hb p hp)
  linarith

/-- Beyond the height `2 + ∑ q, |L_q|` on each end, past every neck and collar, the perturbation
is the pair-of-pants perturbation of the outer Hamiltonians `H`. -/
theorem pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_sum_le
    {r : Puncture} {w : ℂ} (hw : 2 + ∑ q, |L q| ≤ r.endSign * (r.endCoord w).re) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = pairOfPantsPerturbation H w x := by
  rw [pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le hw,
    pairOfPantsPerturbation_eq_smul_endAngularForm
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun q _ ↦ abs_nonneg (L q))).trans hw)]

/-- Beyond a height `R ≥ 2 + ∑_q |L_q|` on every end, past every neck and collar, the components of
the pair-of-pants perturbation with continuation necks are those of the pair-of-pants
perturbation of the outer Hamiltonians. -/
theorem pairOfPantsContinuationPerturbation_components_eq {R : ℝ} (hR : 2 + ∑ r, |L r| ≤ R)
    (q : Puncture) {z : ℝ × ℝ} (hz : R ≤ (positiveEndCoord q z).1) :
    (fun x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1) =
        (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
      (fun x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) =
        fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I := by
  rw [fst_positiveEndCoord] at hz
  have h (y : M) := pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_sum_le
    (G := G) (H := H) (hR.trans hz) y
  exact ⟨funext fun y ↦ congrArg (· 1) (h y), funext fun y ↦ congrArg (· Complex.I) (h y)⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} [TopologicalSpace M] [ChartedSpace F M]

/-- **The perturbation is smooth.** For inner and outer Hamiltonians of period one which are `C^n`
on `ℝ × M`, the perturbation is `C^n` jointly in the neck positions `L`, the point `w` of the
thrice-punctured sphere `S = ℂ ∖ {0, 1}` and the target point `x`. -/
theorem contMDiffAt_pairOfPantsContinuationPerturbation {n : ℕ∞}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q)))
    (L : Puncture → ℝ) (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (𝓘(ℝ, Puncture → ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : (Puncture → ℝ) × ℂ × M => pairOfPantsContinuationPerturbation G H p.1 p.2.1 p.2.2)
      (L, (w : ℂ), x) := by
  simp only [pairOfPantsContinuationPerturbation, continuationHomotopy_def]
  refine contMDiffAt_finsetSum fun q _ => ?_
  have hw : (w : ℂ) ≠ q.endCenter := ne_endCenter w.property q
  have hf : ContMDiffAt (𝓘(ℝ, Puncture → ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ) n
      (fun p : (Puncture → ℝ) × ℂ × M => p.2.1) (L, (w : ℂ), x) :=
    contMDiffAt_fst.comp (L, (w : ℂ), x) contMDiffAt_snd
  -- The neck weight `β(σ_q - L q)` is smooth in the domain point and the neck position.
  have hL : ContMDiffAt (𝓘(ℝ, Puncture → ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ) n
      (fun p : (Puncture → ℝ) × ℂ × M => p.1 q) (L, (w : ℂ), x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Puncture => ℝ) q).contDiff.contMDiff
      |>.contMDiffAt.comp (L, (w : ℂ), x) contMDiffAt_fst
  have hσ := contMDiffAt_smoothTransition_endCoord_comp q hf hL hw
  have hA : ContMDiffAt (𝓘(ℝ, Puncture → ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : (Puncture → ℝ) × ℂ × M => q.endAngularForm p.2.1) (L, (w : ℂ), x) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := q.endAngularForm) _
      (q.contDiffAt_endAngularForm hw).contMDiffAt hf
  -- Periodicity makes the Hamiltonians smooth in the angular coordinate.
  have hGq := (q.contMDiffAt_comp_im_endCoord (hG q) (hGs q) hw x).comp (L, (w : ℂ), x)
    (contMDiffAt_snd (I := 𝓘(ℝ, Puncture → ℝ)))
  have hHq := (q.contMDiffAt_comp_im_endCoord (hH q) (hHs q) hw x).comp (L, (w : ℂ), x)
    (contMDiffAt_snd (I := 𝓘(ℝ, Puncture → ℝ)))
  exact ((contMDiffAt_smoothTransition_endCoord_comp q hf contMDiffAt_const hw).smul (hGq.add
    (hσ.smul (hHq.sub hGq)))).smul hA

/-- For fixed neck positions `L`, the perturbation is `Cⁿ` jointly in the point `w` of `S` and
the target point `x`. -/
theorem contMDiffAt_pairOfPantsContinuationPerturbation_prod {n : ℕ∞}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q)))
    (L : Puncture → ℝ) (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M => pairOfPantsContinuationPerturbation G H L p.1 p.2) ((w : ℂ), x) :=
  (contMDiffAt_pairOfPantsContinuationPerturbation hG hH hGs hHs L w x).comp ((w : ℂ), x)
    (f := fun p : ℂ × M => (L, p)) (contMDiffAt_const.prodMk contMDiffAt_id)

/-- For `C¹` inner and outer Hamiltonians, the components of the perturbation in real coordinates
are differentiable in the domain point, at points of `S`. -/
theorem differentiableAt_pairOfPantsContinuationPerturbation_domain
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (L : Puncture → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    DifferentiableAt ℝ
      (fun z' ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z') x v)
      z :=
  differentiableAt_domain_of_contMDiffAt (contMDiffAt_pairOfPantsContinuationPerturbation_prod hG
    hH hGs hHs L ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x) one_ne_zero v

/-- For `C¹` inner and outer Hamiltonians, the components of the perturbation at a point of `S` in
real coordinates are differentiable in the target point. -/
theorem mdifferentiableAt_pairOfPantsContinuationPerturbation_target
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (L : Puncture → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) y v) x :=
  mdifferentiableAt_target_of_contMDiffAt (contMDiffAt_pairOfPantsContinuationPerturbation_prod hG
    hH hGs hHs L ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x) one_ne_zero v

/-- In the real coordinates of `S`, the components of the perturbation are `Cⁿ` jointly in the
domain point and the target point of a manifold, for `Cⁿ` inner and outer Hamiltonians. -/
theorem contMDiffAt_uncurry_pairOfPantsContinuationPerturbation {n : ℕ∞}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (L : Puncture → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦
        pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x v)
      (z, x) :=
  ((contMDiffAt_pairOfPantsContinuationPerturbation_prod hG hH hGs hHs L
    ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x).comp (z, x)
      ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd).contMDiffAt).clm_apply contMDiffAt_const

/-- **The perturbation along a family of neck positions.** For neck positions `L p` depending on a
parameter `p` of a normed space `P`, `Cⁿ` at `p`, the components of the perturbation in the real
coordinates of `S` are `Cⁿ` jointly in the parameter, the domain point and the target point of a
manifold, for `Cⁿ` inner and outer Hamiltonians. -/
theorem contMDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp {n : ℕ∞}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q)))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L : P → Puncture → ℝ} {p : P}
    (hL : ContDiffAt ℝ n L p) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ, P × (ℝ × ℝ)).prod I) 𝓘(ℝ) n
      (uncurry fun (r : P × (ℝ × ℝ)) x ↦
        pairOfPantsContinuationPerturbation G H (L r.1) (Complex.equivRealProdCLM.symm r.2) x v)
      ((p, z), x) :=
  -- The parameter map `((p, z), x) ↦ (L p, z, x)` is smooth into the product of the models.
  ((contMDiffAt_pairOfPantsContinuationPerturbation hG hH hGs hHs (L p)
    ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x).comp ((p, z), x)
      (((hL.comp (p, z) contDiffAt_fst).contMDiffAt.comp ((p, z), x) contMDiffAt_fst).prodMk
        (((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_snd).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd).contMDiffAt)).clm_apply contMDiffAt_const

/-- The perturbation is `Cⁿ` jointly in the domain point of `S` and the target point, for
`Cⁿ` inner and outer Hamiltonians. -/
theorem contDiffAt_pairOfPantsContinuationPerturbation_prod {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G H : Puncture → ℝ → V → ℝ} {n : ℕ∞} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ n (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ n (uncurry (H q))) (L : Puncture → ℝ) {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1)
    (x : V) :
    ContDiffAt ℝ n (fun p : ℂ × V => pairOfPantsContinuationPerturbation G H L p.1 p.2) (w, x) :=
  (contMDiffAt_prod_modelWithCornersSelf_iff.1
    (contMDiffAt_pairOfPantsContinuationPerturbation_prod hG hH
      (fun q => contMDiff_prod_modelWithCornersSelf_iff.2 (hGs q).contMDiff)
      (fun q => contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) L ⟨w, hw⟩
      x)).contDiffAt

section RealCoordinates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G H : Puncture → ℝ → V → ℝ}

/-- In the real coordinates of `S`, the components of the perturbation are `Cⁿ` jointly in the
domain and target points, for `Cⁿ` inner and outer Hamiltonians. -/
theorem contDiffAt_uncurry_pairOfPantsContinuationPerturbation {n : ℕ∞}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ n (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ n (uncurry (H q)))
    (L : Puncture → ℝ) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : V) (v : ℂ) :
    ContDiffAt ℝ n
      (uncurry fun z x ↦
        pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x v)
      (z, x) :=
  ((contDiffAt_pairOfPantsContinuationPerturbation_prod hG hH hGs hHs L hz x).comp
    (f := fun p : (ℝ × ℝ) × V ↦ (Complex.equivRealProdCLM.symm p.1, p.2)) (z, x)
    ((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contDiffAt).clm_apply contDiffAt_const

/-- In the real coordinates of `S`, the components of the perturbation are `Cⁿ` on `S × V`,
jointly in the domain and target points, for `Cⁿ` inner and outer Hamiltonians. -/
theorem contDiffOn_uncurry_pairOfPantsContinuationPerturbation {n : ℕ∞}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ n (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ n (uncurry (H q)))
    (L : Puncture → ℝ) (v : ℂ) :
    ContDiffOn ℝ n
      (uncurry fun z x ↦
        pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) := fun p hp ↦
  (contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs L hp.1 p.2
    v).contDiffWithinAt

/-- **The perturbation along a family of neck positions.** For neck positions `L p` depending on a
parameter `p` of a normed space `P`, `Cⁿ` at `p`, the components of the perturbation in the real
coordinates of `S` are `Cⁿ` jointly in the parameter, the domain point and the target point, for
`Cⁿ` inner and outer Hamiltonians. Moving the neck positions along a path gives the one-parameter
families of pairs of pants that compare continuation maps with pair-of-pants products. -/
theorem contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp {n : ℕ∞}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ n (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ n (uncurry (H q)))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L : P → Puncture → ℝ} {p : P}
    (hL : ContDiffAt ℝ n L p) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : V) (v : ℂ) :
    ContDiffAt ℝ n
      (uncurry fun (r : P × (ℝ × ℝ)) x ↦
        pairOfPantsContinuationPerturbation G H (L r.1) (Complex.equivRealProdCLM.symm r.2) x v)
      ((p, z), x) :=
  (contMDiffAt_prod_modelWithCornersSelf_iff.1
    (contMDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp (I := 𝓘(ℝ, V)) hG hH
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hGs q).contMDiff)
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hL hz x
      v)).contDiffAt

end RealCoordinates

end Floer

/-! ### The integrated curvature -/

namespace SmoothTwoForm

open Floer

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} [TopologicalSpace M] [ChartedSpace F M] [IsManifold I (⊤ : ℕ∞) M]
  {G H : Puncture → ℝ → M → ℝ} {L : Puncture → ℝ}

/-- **The curvature in the coordinates of an end.** On the end `q`, where `σ = ±s > 0`, the
pulled-back perturbation is `β(σ - 1) C_q(σ - L_q, t) dt`, and its curvature is
`±(β'(σ - 1) C_q(σ - L_q, t) + β(σ - 1) β'(σ - L_q) (H_q - G_q)(t))`. -/
private theorem hamiltonianCurvature_perturbationPullback_endChart (ω : SmoothTwoForm I M)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {q : Puncture} {z : ℝ × ℝ} (hz : 0 < q.endSign * z.1) (x : M) :
    ω.hamiltonianCurvature
        (perturbationPullback (endChart q)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineReal)
        (perturbationPullback (endChart q)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineImag) z x =
      q.endSign * (deriv smoothTransition (q.endSign * z.1 - 1) *
          continuationHomotopy (G q) (H q) (q.endSign * z.1 - L q, z.2) x +
        smoothTransition (q.endSign * z.1 - 1) * deriv smoothTransition (q.endSign * z.1 - L q) *
          (H q z.2 x - G q z.2 x)) := by
  have hU : IsOpen {w : ℝ × ℝ | 0 < q.endSign * w.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  -- Near `z` the pulled-back datum is `β(σ - 1) C_q(σ - L_q, t) dt`.
  have hs : perturbationPullback (endChart q)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
      stdComplexLineReal =ᶠ[𝓝 z] fun _ _ ↦ 0 := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [perturbationPullback_endChart_eq_cylindricalEndLift,
      equivRealProdCLM_symm_stdComplexLineReal]
    funext y
    beta_reduce
    rw [pairOfPantsContinuationPerturbation_cylindricalEndLift_of_pos (hG q) (hH q)
      (z := Complex.equivRealProdCLM.symm w) (by simpa using hw)]
    simp
  have ht : perturbationPullback (endChart q)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
      stdComplexLineImag =ᶠ[𝓝 z] fun w y ↦ smoothTransition (q.endSign * w.1 - 1) *
        continuationHomotopy (G q) (H q) (q.endSign * w.1 - L q, w.2) y := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [perturbationPullback_endChart_eq_cylindricalEndLift,
      equivRealProdCLM_symm_stdComplexLineImag]
    funext y
    beta_reduce
    rw [pairOfPantsContinuationPerturbation_cylindricalEndLift_of_pos (hG q) (hH q)
      (z := Complex.equivRealProdCLM.symm w) (by simpa using hw)]
    simp
  rw [ω.hamiltonianCurvature_congr_of_eventuallyEq hs ht, hamiltonianCurvature_zero_left,
    stdComplexLineReal_eq]
  set F : ℝ × ℝ → ℝ := fun w ↦ smoothTransition (q.endSign * w.1 - 1) *
    continuationHomotopy (G q) (H q) (q.endSign * w.1 - L q, w.2) x with hF
  -- The `s`-derivative of the datum, computed along the line through `z`.
  have hβ : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hb (c : ℝ) : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ smoothTransition (q.endSign * w.1 - c)) z :=
    (hβ _).comp z ((differentiableAt_fst.const_mul _).sub_const c)
  -- A `C¹` Hamiltonian on `ℝ × M` is differentiable in time at each target point.
  have hK (K : ℝ → M → ℝ) (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry K)) :
      DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ K w.2 x) z :=
    DifferentiableAt.comp (g := fun t ↦ K t x) z
      (((hK.comp (f := fun t : ℝ ↦ (t, x)) (contMDiff_id.prodMk contMDiff_const)).contDiff
        ).differentiable one_ne_zero z.2) differentiableAt_snd
  have hFd : DifferentiableAt ℝ F z := by
    simp only [hF, continuationHomotopy_def]
    exact (hb 1).mul ((hK _ (hGs q)).add ((hb (L q)).mul ((hK _ (hHs q)).sub (hK _ (hGs q)))))
  have hline : HasDerivAt (fun s ↦ F (s, z.2)) (fderiv ℝ F z (1, 0)) z.1 :=
    hFd.hasFDerivAt.comp_hasDerivAt (x := z.1) (f := fun s ↦ (s, z.2))
      (HasDerivAt.prodMk (hasDerivAt_id' z.1) (hasDerivAt_const z.1 z.2))
  have hβc (c : ℝ) : HasDerivAt (fun s ↦ smoothTransition (q.endSign * s - c))
      (deriv smoothTransition (q.endSign * z.1 - c) * q.endSign) z.1 :=
    (((hasDerivAt_id z.1).const_mul q.endSign).sub_const c).smoothTransition.congr_deriv
      (by simp)
  have hs' := (hβc 1).mul ((hasDerivAt_const z.1 (G q z.2 x)).add
    ((hβc (L q)).mul_const (H q z.2 x - G q z.2 x)))
  refine hline.unique ?_
  convert hs' using 1
  · funext s
    simp [hF, continuationHomotopy_def]
  · simp only [continuationHomotopy_def, Pi.add_apply]
    ring

/-- The curvature of the perturbation over the image of the strip of the end `q` is at most
`B_q + D_q`, for a common bound `B_q` of `G_q` and `H_q` and a bound `D_q` of `H_q - G_q`,
independently of the neck position `L_q`. -/
private theorem setLIntegral_image_endChart_le (ω : SmoothTwoForm I M)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B D : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (u : ℝ × ℝ → M) (q : Puncture) :
    ∫⁻ z in endChart q '' endStrip q, ‖ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal (B q) + ENNReal.ofReal (D q) := by
  have hψ : ∀ s, 0 ≤ deriv smoothTransition s := fun _ ↦ smoothTransition.monotone.deriv_nonneg
  set f : ℝ → ENNReal := fun s ↦
    ENNReal.ofReal (deriv smoothTransition (q.endSign * s - 1)) * ENNReal.ofReal (B q) +
      ENNReal.ofReal (deriv smoothTransition (q.endSign * s - L q)) * ENNReal.ofReal (D q) with hf
  -- The perturbation is differentiable jointly, hence separately, in the domain and target
  -- points, at points of `S`.
  have hJ {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) (x : M) :=
    (contMDiffAt_pairOfPantsContinuationPerturbation_prod (n := 1) hG hH hGs hHs L ⟨w, hw⟩
      x).mdifferentiableAt one_ne_zero
  refine (ω.setLIntegral_image_endChart_enorm_hamiltonianCurvature_le_lintegral
    (fun w hw x v ↦ ((hJ hw x).comp (f := fun w' : ℂ ↦ (w', x)) w
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt.clm_apply
        (differentiableAt_const v))
    (fun w hw x v ↦ ((hJ hw x).comp (f := fun y : M ↦ (w, y)) x
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).clm_apply mdifferentiableAt_const)
    (K := pairOfPantsContinuationPerturbation G H L) (f := f) (u := u) (q := q)
    (fun z hz x ↦ ?_)).trans_eq ?_
  · -- In the coordinates of the end the curvature is
    -- `±(β'(σ - 1) C_q + β(σ - 1) β'(σ - L_q) (H_q - G_q))`.
    rw [hamiltonianCurvature_perturbationPullback_endChart ω hG hH hGs hHs
      (endSign_mul_pos_of_mem_endStrip hz), Real.eNorm_eq_ofReal_abs, abs_mul, abs_endSign,
      one_mul]
    simp only [hf]
    rw [← ENNReal.ofReal_mul (hψ _), ← ENNReal.ofReal_mul (hψ _),
      ← ENNReal.ofReal_add (mul_nonneg (hψ _) ((abs_nonneg _).trans (hGB q 0 x)))
        (mul_nonneg (hψ _) ((abs_nonneg _).trans (hD q 0 x)))]
    refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [abs_mul, abs_of_nonneg (hψ _)]
      exact mul_le_mul_of_nonneg_left
        (abs_continuationHomotopy_le (hGB q _ _) (hHB q _ _)) (hψ _)
    · rw [abs_mul, abs_mul, abs_of_nonneg (smoothTransition.nonneg _), abs_of_nonneg (hψ _)]
      calc _ ≤ 1 * deriv smoothTransition (q.endSign * z.1 - L q) * D q := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right (smoothTransition.le_one _) (hψ _))
              (hD q _ _) (abs_nonneg _) (mul_nonneg zero_le_one (hψ _))
        _ = _ := by rw [one_mul]
  · -- Each transition profile `β'` has total integral one.
    have hc (c : ℝ) :
        ∫⁻ s, ENNReal.ofReal (deriv smoothTransition (q.endSign * s - c)) = 1 := by
      rw [smoothTransition.lintegral_ofReal_deriv_mul_sub c q.endSign_ne_zero, abs_endSign,
        inv_one, ENNReal.ofReal_one]
    rw [hf, lintegral_add_left (by fun_prop), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hc, hc, one_mul, one_mul]

/-- **The integrated curvature of the pair-of-pants perturbation with continuation necks, for a
manifold target.** Let `K` be the perturbation with period-one `C¹` inner and outer Hamiltonians
`G_q` and `H_q` on a manifold `M` with a two-form `ω`, attached to the three ends of
`S = ℂ ∖ {0, 1}`, with `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`, and write its components in
the global coordinate `z = s + i t` of `ℂ` as `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`. Then for
every map `u` into `M` and all neck positions `L_q`, the integral of `|R_K(z, u(z))|` over the
plane is at most `∑ q, (B_q + D_q)`. -/
theorem lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le
    (ω : SmoothTwoForm I M) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B D : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ q, (ENNReal.ofReal (B q) + ENNReal.ofReal (D q)) :=
  (ω.lintegral_enorm_hamiltonianCurvature_le_sum_endStrip
    (fun _ hw y ↦ pairOfPantsContinuationPerturbation_eq_zero_of_forall_le hw y) u).trans
    (Finset.sum_le_sum fun q _ ↦ setLIntegral_image_endChart_le ω hG hH hGs hHs hGB hHB hD u q)

/-- The integral of the curvature of the pair-of-pants perturbation with continuation necks along
any map into a manifold, over any set, has absolute value at most `∑ q, (B_q + D_q)` when
`|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`, for all neck positions. -/
theorem abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le
    (ω : SmoothTwoForm I M) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B D : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) (u : ℝ × ℝ → M)
    (s : Set (ℝ × ℝ)) :
    |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)| ≤ ∑ q, (B q + D q) := by
  have hB₀ (q : Puncture) : 0 ≤ B q := (abs_nonneg _).trans (hGB q 0 (u 0))
  have hD₀ (q : Puncture) : 0 ≤ D q := (abs_nonneg _).trans (hD q 0 (u 0))
  have hsum : ∑ q, (ENNReal.ofReal (B q) + ENNReal.ofReal (D q)) =
      ENNReal.ofReal (∑ q, (B q + D q)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ => add_nonneg (hB₀ q) (hD₀ q)]
    exact Finset.sum_congr rfl fun q _ => (ENNReal.ofReal_add (hB₀ q) (hD₀ q)).symm
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun q _ => add_nonneg (hB₀ q) (hD₀ q)),
    ← Real.eNorm_eq_ofReal_abs, ← hsum]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    (lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le ω hG hH hGs hHs
      hGB hHB hD L u))

/-- **The curvature of the pair-of-pants perturbation with continuation necks is integrable, for a
manifold target.** Along a map `u` which is continuous on `S`, the curvature of the perturbation
with period-one `C¹` inner and outer Hamiltonians `G_q` and `H_q` on a manifold is integrable over
`S`, for all neck positions. In the coordinates of an end, multiplied by the Jacobian of the end
chart, it is the continuous function
`±(β'(σ - 1) C_q(σ - L_q, t) + β(σ - 1) β'(σ - L_q) (H_q - G_q)(t))` of `σ = ±s`, which vanishes
outside `1 ≤ σ ≤ max 2 (L_q + 1)`, and the perturbation vanishes on the core of `S`. -/
theorem integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation
    (ω : SmoothTwoForm I M) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (L : Puncture → ℝ)
    {u : ℝ × ℝ → M} (hu : ContinuousOn u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)) thricePuncturedSphereReal := by
  refine ω.integrableOn_hamiltonianCurvature_of_forall_integrableOn_endStrip
    (fun _ hw y ↦ pairOfPantsContinuationPerturbation_eq_zero_of_forall_le hw y)
    (fun w x ↦ (contMDiffAt_pairOfPantsContinuationPerturbation_prod (n := 1) hG hH hGs hHs L w
      x).mdifferentiableAt one_ne_zero) fun q ↦ ?_
  -- In the coordinates of the end the pulled-back curvature along `u` is the function `F`.
  set F : ℝ × ℝ → ℝ := fun w ↦ q.endSign *
    (deriv smoothTransition (q.endSign * w.1 - 1) *
        continuationHomotopy (G q) (H q) (q.endSign * w.1 - L q, w.2) (u (endChart q w)) +
      smoothTransition (q.endSign * w.1 - 1) * deriv smoothTransition (q.endSign * w.1 - L q) *
        (H q w.2 (u (endChart q w)) - G q w.2 (u (endChart q w)))) with hF
  set b := max 2 (L q + 1)
  set C : Set (ℝ × ℝ) := {s | 1 ≤ q.endSign * s ∧ q.endSign * s ≤ b} ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  have hCpos {w : ℝ × ℝ} (hw : w ∈ C) : 0 < q.endSign * w.1 := by linarith [hw.1.1]
  have hC : IsCompact C :=
    ((Homeomorph.mulLeft₀ q.endSign q.endSign_ne_zero).isCompact_preimage.2
      (isCompact_Icc (a := 1) (b := b))).prod isCompact_Icc
  -- `F` is continuous on the part `σ > 0` of the end, where `u ∘ endChart` is continuous.
  have hFc : ContinuousOn F C := by
    have hβ : Continuous (deriv smoothTransition) :=
      (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    have hu' : ContinuousOn (fun w ↦ u (endChart q w)) C :=
      hu.comp (contDiff_endChart q 0).continuous.continuousOn
        fun _ hw ↦ endChart_mem_thricePuncturedSphereReal (hCpos hw).le
    have hK (K : ℝ → M → ℝ) (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry K)) :
        ContinuousOn (fun w : ℝ × ℝ ↦ K w.2 (u (endChart q w))) C :=
      hK.continuous.comp_continuousOn (continuousOn_snd.prodMk hu')
    simp only [hF, continuationHomotopy_def]
    exact continuousOn_const.mul (((hβ.comp (by fun_prop)).continuousOn.mul ((hK _ (hGs q)).add
      ((smoothTransition.continuous.comp (by fun_prop)).continuousOn.mul
        ((hK _ (hHs q)).sub (hK _ (hGs q)))))).add
      (((smoothTransition.continuous.comp (by fun_prop)).continuousOn.mul
        (hβ.comp (by fun_prop)).continuousOn).mul ((hK _ (hHs q)).sub (hK _ (hGs q)))))
  -- `F` vanishes on the strip outside `C`, where `σ < 1` or `σ > max 2 (L_q + 1)`.
  have hF0 : ∀ w ∈ endStrip q \ C, F w = 0 := by
    rintro w ⟨hw, hwC⟩
    have ht : w.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := Ico_subset_Icc_self (mem_endStrip_iff.1 hw).2
    have hσ : q.endSign * w.1 < 1 ∨ b < q.endSign * w.1 := by
      by_contra! h
      exact hwC ⟨⟨h.1, h.2⟩, ht⟩
    rcases hσ with hσ | hσ
    · simp [hF, smoothTransition.deriv_of_nonpos (by linarith : q.endSign * w.1 - 1 ≤ 0),
        smoothTransition.zero_of_nonpos (by linarith : q.endSign * w.1 - 1 ≤ 0)]
    · have h₂ : 2 < q.endSign * w.1 := (le_max_left _ _).trans_lt hσ
      have hL : L q + 1 < q.endSign * w.1 := (le_max_right _ _).trans_lt hσ
      simp [hF, smoothTransition.deriv_of_one_le (by linarith : 1 ≤ q.endSign * w.1 - 1),
        smoothTransition.deriv_of_one_le (by linarith : 1 ≤ q.endSign * w.1 - L q)]
  refine ((hFc.integrableOn_compact hC).of_forall_sdiff_eq_zero (measurableSet_endStrip q)
    hF0).congr_fun (fun w hw ↦ ?_) (measurableSet_endStrip q)
  rw [hamiltonianCurvature_perturbationPullback_endChart ω hG hH hGs hHs
    (endSign_mul_pos_of_mem_endStrip hw)]

end SmoothTwoForm

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : Puncture → ℝ → V → ℝ}

/-- **The integrated curvature of the pair-of-pants perturbation with continuation necks.** Let
`K` be the perturbation with period-one `C¹` inner and outer Hamiltonians `G_q` and `H_q` on the
three ends of `S = ℂ ∖ {0, 1}`, with `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`, and write its
components in the global coordinate `z = s + i t` of `ℂ` as `K_s(z) = K(z)(1)` and
`K_t(z) = K(z)(i)`. Then for every map `u` into the target and all neck positions `L_q`, the
integral of `|R_K(z, u(z))|` over the plane is at most `∑ q, (B_q + D_q)`. This is the
vector-space case of
`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le`.
-/
theorem lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le
    (ω : SymplecticForm V) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ 1 (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B D : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ q, (ENNReal.ofReal (B q) + ENNReal.ofReal (D q)) := by
  simpa using
    ω.constSmooth.lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le hG hH
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hGs q).contMDiff)
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hGB hHB hD L u

/-- **The curvature of the pair of pants with continuation necks is integrable.** If
`|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`, then along any map continuous on
`S = ℂ ∖ {0, 1}` the curvature term `R_K(u)` is integrable over the plane, for all neck
positions. -/
theorem integrable_hamiltonianCurvature_pairOfPantsContinuationPerturbation (ω : SymplecticForm V)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ 1 (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B D : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) {u : ℝ × ℝ → V}
    (hu : ContinuousOn u thricePuncturedSphereReal) :
    Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z) := by
  have hK (v : ℂ) : ContDiffOn ℝ 1
      (uncurry fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z)
        x v) (thricePuncturedSphereReal ×ˢ univ) := fun p hp ↦
    (contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs L hp.1 p.2
      v).contDiffWithinAt
  refine ⟨?_, (lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le ω hG
    hH hGs hHs hGB hHB hD L u).trans_lt (ENNReal.sum_lt_top.2 fun q _ ↦
      ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)⟩
  -- The curvature is continuous on `S`, whose complement is null.
  rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
  exact (ω.continuousOn_hamiltonianCurvature_comp isOpen_thricePuncturedSphereReal hu (hK 1)
    (hK Complex.I)).aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet

/-- The integral of the curvature of the pair-of-pants perturbation with continuation necks along
any map, over any set, has absolute value at most `∑ q, (B_q + D_q)` when `|G_q|, |H_q| ≤ B_q`
and `|H_q - G_q| ≤ D_q`, for all neck positions. -/
theorem abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le
    (ω : SymplecticForm V) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ 1 (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B D : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) (u : ℝ × ℝ → V)
    (s : Set (ℝ × ℝ)) :
    |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)| ≤ ∑ q, (B q + D q) := by
  simpa using
    ω.constSmooth.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le hG
      hH (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hGs q).contMDiff)
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hGB hHB hD L u s

/-- The integral over the plane of the curvature of the pair-of-pants perturbation with
continuation necks along any map has absolute value at most `∑ q, (B_q + D_q)` when
`|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`, for all neck positions. -/
theorem abs_integral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le
    (ω : SymplecticForm V) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ 1 (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B D : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) (u : ℝ × ℝ → V) :
    |∫ z, ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)| ≤ ∑ q, (B q + D q) := by
  simpa only [setIntegral_univ] using
    abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le ω hG hH hGs hHs hGB
      hHB hD L u univ

end SymplecticForm

end TauCeti
