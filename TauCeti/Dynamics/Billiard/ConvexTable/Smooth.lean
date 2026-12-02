/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Dynamics.Billiard.Smooth

/-!
# Regularity of the billiard lift of a convex table

Let `γ` be a convex table of class `C^k` and perimeter `ℓ`, with billiard lift
`F(s, δ) = (s₁, δ₁)` (`TauCeti.ConvexTable.billiardLift`). On the open strip `ℝ × (0, π)` the lift
is `F(s, δ) = (t(s, cos δ), arccos w(s, cos δ))`, where `(t, w)` is the next-collision map of the
underlying strictly convex billiard table (`TauCeti.ConvexTable.billiardLift_eq_nextCollision`).
That map is `C^n` on its strip `ℝ × (-1, 1)` when the table is `C^(n+1)`
(`TauCeti.StrictConvexBilliardTable.contDiffOn_nextCollision`), the implicit function theorem
applied to the generating function, and `arccos` is smooth on `(-1, 1)`. So for `n + 1 ≤ k` the
lift is `C^n` on the open strip (`TauCeti.ConvexTable.contDiffOn_billiardLift`), and so is its
inverse `(s, δ) ↦ (s₁ − ℓ, π − δ₁)` with `(s₁, δ₁) = F(s, π − δ)`
(`TauCeti.ConvexTable.billiardLift_billiardLiftInv`,
`TauCeti.ConvexTable.billiardLiftInv_billiardLift`), the time reversal of §2.4. Hence for `k ≥ 2`
the lift is a `C^(k−1)` diffeomorphism of the open strip onto itself
(`TauCeti.ConvexTable.billiardLiftPartialDiffeomorph`). For `k = ∞` it is smooth.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- On the open strip the billiard lift is the next-collision map of the underlying strictly
convex billiard table read through `(s, δ) ↦ (s, cos δ)`, with the angle `δ₁` recovered as the
arccosine of the next tangential component. -/
theorem billiardLift_eq_nextCollision {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardLift (s, δ) = (T.toStrictConvexBilliardTable.nextParam s (Real.cos δ),
      Real.arccos (T.toStrictConvexBilliardTable.nextTangential s (Real.cos δ))) := by
  have h := T.billiardLift_snd_mem_Ioo (s := s) hδ
  refine Prod.ext ?_ ?_
  · rw [T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  · rw [← T.cos_billiardLift_snd hδ, Real.arccos_cos h.1.le h.2.le]

/-- The lift maps the open strip `ℝ × (0, π)` to itself. -/
theorem mapsTo_billiardLift :
    MapsTo T.billiardLift (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) :=
  fun _ hx => ⟨mem_univ _, T.billiardLift_snd_mem_Ioo hx.2⟩

/-- **Regularity of the billiard lift.** If the table is `C^(n+1)`, the billiard lift is `C^n` on
the open strip `ℝ × (0, π)`. -/
theorem contDiffOn_billiardLift {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    ContDiffOn ℝ n T.billiardLift (univ ×ˢ Ioo 0 Real.pi) := by
  have hT : ContDiff ℝ (n + 1) T.toStrictConvexBilliardTable := by
    simpa only [coe_toStrictConvexBilliardTable] using T.contDiff.of_le hn
  have hcos : ContDiff ℝ n (fun x : ℝ × ℝ => (x.1, Real.cos x.2)) :=
    contDiff_fst.prodMk (Real.contDiff_cos.comp contDiff_snd)
  have hB := (T.toStrictConvexBilliardTable.contDiffOn_nextCollision hT).comp hcos.contDiffOn
    fun (x : ℝ × ℝ) (hx : x ∈ univ ×ˢ Ioo 0 Real.pi) => ⟨mem_univ _, Real.mapsTo_cos_Ioo hx.2⟩
  have hG : ContDiffOn ℝ n (fun x : ℝ × ℝ =>
      (T.toStrictConvexBilliardTable.nextParam x.1 (Real.cos x.2),
        Real.arccos (T.toStrictConvexBilliardTable.nextTangential x.1 (Real.cos x.2))))
      (univ ×ˢ Ioo 0 Real.pi) := by
    refine fun x hx => ContDiffWithinAt.prodMk ?_ ?_
    · simpa [comp_def] using (contDiff_fst.comp_contDiffOn hB) x hx
    · have hw := T.toStrictConvexBilliardTable.nextTangential_mem_Ioo (s := x.1)
        (Real.mapsTo_cos_Ioo hx.2)
      refine ContDiffAt.comp_contDiffWithinAt (g := Real.arccos) x
        (Real.contDiffAt_arccos hw.1.ne' hw.2.ne) ?_
      simpa [comp_def] using (contDiff_snd.comp_contDiffOn hB) x hx
  exact hG.congr fun x hx => T.billiardLift_eq_nextCollision hx.2

/-- The inverse of the billiard lift on the open strip, `(s, δ) ↦ (s₁ − ℓ, π − δ₁)` with
`(s₁, δ₁) = F(s, π − δ)`: by time reversal (§2.4) it undoes the lift
(`TauCeti.ConvexTable.billiardLiftInv_billiardLift`,
`TauCeti.ConvexTable.billiardLift_billiardLiftInv`). Off the strip its values carry no
meaning. -/
def billiardLiftInv (p : ℝ × ℝ) : ℝ × ℝ :=
  ((T.billiardLift (p.1, Real.pi - p.2)).1 - ℓ, Real.pi - (T.billiardLift (p.1, Real.pi - p.2)).2)

theorem billiardLiftInv_def (p : ℝ × ℝ) :
    T.billiardLiftInv p = ((T.billiardLift (p.1, Real.pi - p.2)).1 - ℓ,
      Real.pi - (T.billiardLift (p.1, Real.pi - p.2)).2) :=
  (rfl)

private theorem pi_sub_mem_Ioo {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) : Real.pi - δ ∈ Ioo 0 Real.pi :=
  ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

/-- The inverse lift maps the open strip to itself. -/
theorem mapsTo_billiardLiftInv :
    MapsTo T.billiardLiftInv (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) :=
  fun _ hx => ⟨mem_univ _, pi_sub_mem_Ioo (T.billiardLift_snd_mem_Ioo (pi_sub_mem_Ioo hx.2))⟩

/-- The inverse lift undoes the billiard lift on the open strip. -/
theorem billiardLiftInv_billiardLift {p : ℝ × ℝ} (hp : p.2 ∈ Ioo 0 Real.pi) :
    T.billiardLiftInv (T.billiardLift p) = p := by
  obtain ⟨s, δ⟩ := p
  have h := T.billiardLift_billiardLift_fst_pi_sub (s := s) hp
  rw [billiardLiftInv_def, h]
  exact Prod.ext (add_sub_cancel_right s ℓ) (sub_sub_cancel _ _)

/-- The billiard lift undoes the inverse lift on the open strip. -/
theorem billiardLift_billiardLiftInv {p : ℝ × ℝ} (hp : p.2 ∈ Ioo 0 Real.pi) :
    T.billiardLift (T.billiardLiftInv p) = p := by
  obtain ⟨s, δ⟩ := p
  have hδ : Real.pi - δ ∈ Ioo 0 Real.pi := pi_sub_mem_Ioo hp
  set q := T.billiardLift (s, Real.pi - δ)
  have hq : Real.pi - q.2 ∈ Ioo 0 Real.pi := pi_sub_mem_Ioo (T.billiardLift_snd_mem_Ioo hδ)
  have h := T.billiardLift_billiardLift_fst_pi_sub (s := s) hδ
  have hshift := T.billiardLift_add_period (s := q.1 - ℓ) hq
  rw [sub_add_cancel] at hshift
  rw [billiardLiftInv_def]
  change T.billiardLift (q.1 - ℓ, Real.pi - q.2) = (s, δ)
  have h' : T.billiardLift (q.1 - ℓ, Real.pi - q.2) =
      ((T.billiardLift (q.1, Real.pi - q.2)).1 - ℓ, (T.billiardLift (q.1, Real.pi - q.2)).2) := by
    rw [hshift]
    exact Prod.ext (add_sub_cancel_right _ _).symm rfl
  rw [h', h]
  exact Prod.ext (add_sub_cancel_right s ℓ) (sub_sub_cancel _ _)

/-- If the table is `C^(n+1)`, the inverse lift is `C^n` on the open strip. -/
theorem contDiffOn_billiardLiftInv {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    ContDiffOn ℝ n T.billiardLiftInv (univ ×ˢ Ioo 0 Real.pi) := by
  have hι : ContDiff ℝ n (fun x : ℝ × ℝ => (x.1, Real.pi - x.2)) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have h := (T.contDiffOn_billiardLift hn).comp hι.contDiffOn
    fun (x : ℝ × ℝ) (hx : x ∈ univ ×ˢ Ioo 0 Real.pi) => ⟨mem_univ _, pi_sub_mem_Ioo hx.2⟩
  have h₁ : ContDiffOn ℝ n (fun x : ℝ × ℝ => (T.billiardLift (x.1, Real.pi - x.2)).1 - ℓ)
      (univ ×ˢ Ioo 0 Real.pi) :=
    (contDiff_fst.comp_contDiffOn h).sub contDiffOn_const
  have h₂ : ContDiffOn ℝ n (fun x : ℝ × ℝ => Real.pi - (T.billiardLift (x.1, Real.pi - x.2)).2)
      (univ ×ˢ Ioo 0 Real.pi) :=
    contDiffOn_const.sub (contDiff_snd.comp_contDiffOn h)
  exact h₁.prodMk h₂

/-- **The billiard lift is a diffeomorphism of the open strip.** If the table is `C^(n+1)`, the
billiard lift is a `C^n` diffeomorphism of the open strip `ℝ × (0, π)` onto itself, with inverse
`(s, δ) ↦ (s₁ − ℓ, π − δ₁)`, `(s₁, δ₁) = F(s, π − δ)`. For a table of class `C^k`, `k ≥ 2`, take
`n = k − 1`. -/
def billiardLiftPartialDiffeomorph {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) n where
  toFun := T.billiardLift
  invFun := T.billiardLiftInv
  source := univ ×ˢ Ioo 0 Real.pi
  target := univ ×ˢ Ioo 0 Real.pi
  map_source' := T.mapsTo_billiardLift
  map_target' := T.mapsTo_billiardLiftInv
  left_inv' _ hx := T.billiardLiftInv_billiardLift hx.2
  right_inv' _ hx := T.billiardLift_billiardLiftInv hx.2
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := isOpen_univ.prod isOpen_Ioo
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 (T.contDiffOn_billiardLift hn)
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 (T.contDiffOn_billiardLiftInv hn)

@[simp]
theorem coe_billiardLiftPartialDiffeomorph {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    ⇑(T.billiardLiftPartialDiffeomorph hn) = T.billiardLift :=
  (rfl)

@[simp]
theorem billiardLiftPartialDiffeomorph_symm_apply {n : WithTop ℕ∞} (hn : n + 1 ≤ k)
    (p : ℝ × ℝ) :
    (T.billiardLiftPartialDiffeomorph hn).toPartialEquiv.symm p = T.billiardLiftInv p :=
  (rfl)

@[simp]
theorem billiardLiftPartialDiffeomorph_source {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    (T.billiardLiftPartialDiffeomorph hn).source = univ ×ˢ Ioo 0 Real.pi :=
  (rfl)

@[simp]
theorem billiardLiftPartialDiffeomorph_target {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    (T.billiardLiftPartialDiffeomorph hn).target = univ ×ˢ Ioo 0 Real.pi :=
  (rfl)

end ConvexTable

end TauCeti
