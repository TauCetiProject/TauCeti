/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Prod
public import TauCeti.Geometry.Manifold.Orientation.Family
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Instances.Icc

/-!
# Diffeotopies preserve orientation

Every time slice of a diffeotopy preserves every orientation of its ambient manifold.
In particular the final diffeomorphism does, and so do the motions of one factor of a product
sliced along the other factor (`TauCeti.Diffeotopy.sliceProdLeft`,
`TauCeti.Diffeotopy.sliceProdRight`). This lets a diffeotopy move the centre of an
oriented embedded disc while retaining its orientation, before applying the disc theorem
at a common centre. The manifold may have boundary or corners and need not be connected.

The result uses local constancy of orientation behavior in a `C¹` family with invertible
slice derivatives, and the identity slice at time zero.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 4, §6 (the disc theorem).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.Diffeotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]
  {ι : Type*} [Fintype ι]

/-- Every time slice of a positive-order diffeotopy preserves every ambient orientation,
including on a disconnected manifold or a manifold with corners. -/
@[simp]
theorem isOrientationPreservingAt_timeSlice (Φ : Diffeotopy I n M) (hn : 1 ≤ n)
    (o : Manifold.Orientation I M ι) (t : unitInterval) (x : M) :
    let : IsManifold I 1 M := .of_le hn
    o.IsOrientationPreservingAt o (Φ.timeSlice t) x := by
  let : IsManifold I 1 M := .of_le hn
  have hs (s : unitInterval) : (fun y => Φ (s, y)) = Φ.timeSlice s :=
    funext fun y => (Φ.timeSlice_apply s y).symm
  rw [← hs t]
  exact Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id o (Φ.contMDiff.of_le hn) x
    (fun s => by
      rw [hs s]
      exact (Φ.timeSlice s).isInvertible_mfderiv (ne_of_gt (lt_of_lt_of_le (by simp) hn)))
    (funext Φ.apply_zero) t

/-- The final diffeomorphism of a positive-order diffeotopy preserves every ambient
orientation. -/
@[simp]
theorem isOrientationPreservingAt_final (Φ : Diffeotopy I n M) (hn : 1 ≤ n)
    (o : Manifold.Orientation I M ι) (x : M) :
    let : IsManifold I 1 M := .of_le hn
    o.IsOrientationPreservingAt o Φ.final x := by
  let : IsManifold I 1 M := .of_le hn
  rw [Φ.final_def]
  exact Φ.isOrientationPreservingAt_timeSlice hn o 1 x

section Slice

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J n N] {τ : N → unitInterval} (hτ : ContMDiff J (𝓡∂ 1) n τ)
  {ρ : M → unitInterval} (hρ : ContMDiff I (𝓡∂ 1) n ρ)

/-- A motion of the first factor of a product, sliced along the second factor, preserves every
orientation of the product. It is the end of the family of sliced motions run for the times
`s τ y`, `s ∈ [0, 1]`, which starts at the identity. -/
theorem isOrientationPreservingAt_sliceProdLeft (Φ : Diffeotopy I n M) (hn : 1 ≤ n)
    (o : Manifold.Orientation (I.prod J) (M × N) ι) (z : M × N) :
    let : IsManifold (I.prod J) 1 (M × N) := .of_le hn
    o.IsOrientationPreservingAt o (Φ.sliceProdLeft hτ) z := by
  let : IsManifold (I.prod J) 1 (M × N) := .of_le hn
  let σ : unitInterval → N → unitInterval := fun s y ↦ Set.Icc.convexComb 0 (τ y) s
  have hσ : ContMDiff ((𝓡∂ 1).prod J) (𝓡∂ 1) n fun p : unitInterval × N ↦ σ p.1 p.2 :=
    ContMDiff.convexComb contMDiff_const (hτ.comp contMDiff_snd) contMDiff_fst
  have hσs (s : unitInterval) : ContMDiff J (𝓡∂ 1) n (σ s) :=
    hσ.comp (contMDiff_const.prodMk contMDiff_id)
  let F : unitInterval × (M × N) → M × N := fun p ↦ (Φ (σ p.1 p.2.2, p.2.1), p.2.2)
  have hF : ContMDiff ((𝓡∂ 1).prod (I.prod J)) (I.prod J) n F :=
    (Φ.contMDiff.comp ((hσ.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))).prodMk
      (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hs (s : unitInterval) : (fun w ↦ F (s, w)) = Φ.sliceProdLeft (hσs s) :=
    funext fun w ↦ (Φ.sliceProdLeft_apply (hσs s) w).symm
  have h₁ : Φ.sliceProdLeft (hσs 1) = Φ.sliceProdLeft hτ :=
    Diffeomorph.ext fun w ↦ by simp [σ, Set.Icc.convexComb_one]
  rw [← h₁, ← hs 1]
  exact Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id o (hF.of_le hn) z
    (fun s ↦ hs s ▸ (Φ.sliceProdLeft (hσs s)).isInvertible_mfderiv
      (ne_of_gt (lt_of_lt_of_le (by simp) hn)))
    (p₀ := 0) (funext fun w ↦ by simp [F, σ, Set.Icc.convexComb_zero]) 1

/-- A motion of the second factor of a product, sliced along the first factor, preserves every
orientation of the product. -/
theorem isOrientationPreservingAt_sliceProdRight (Ψ : Diffeotopy J n N) (hn : 1 ≤ n)
    (o : Manifold.Orientation (I.prod J) (M × N) ι) (z : M × N) :
    let : IsManifold (I.prod J) 1 (M × N) := .of_le hn
    o.IsOrientationPreservingAt o (Ψ.sliceProdRight hρ) z := by
  let : IsManifold (I.prod J) 1 (M × N) := .of_le hn
  let σ : unitInterval → M → unitInterval := fun s x ↦ Set.Icc.convexComb 0 (ρ x) s
  have hσ : ContMDiff ((𝓡∂ 1).prod I) (𝓡∂ 1) n fun p : unitInterval × M ↦ σ p.1 p.2 :=
    ContMDiff.convexComb contMDiff_const (hρ.comp contMDiff_snd) contMDiff_fst
  have hσs (s : unitInterval) : ContMDiff I (𝓡∂ 1) n (σ s) :=
    hσ.comp (contMDiff_const.prodMk contMDiff_id)
  let F : unitInterval × (M × N) → M × N := fun p ↦ (p.2.1, Ψ (σ p.1 p.2.1, p.2.2))
  have hF : ContMDiff ((𝓡∂ 1).prod (I.prod J)) (I.prod J) n F :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (Ψ.contMDiff.comp
      ((hσ.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)))
  have hs (s : unitInterval) : (fun w ↦ F (s, w)) = Ψ.sliceProdRight (hσs s) :=
    funext fun w ↦ (Ψ.sliceProdRight_apply (hσs s) w).symm
  have h₁ : Ψ.sliceProdRight (hσs 1) = Ψ.sliceProdRight hρ :=
    Diffeomorph.ext fun w ↦ by simp [σ, Set.Icc.convexComb_one]
  rw [← h₁, ← hs 1]
  exact Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id o (hF.of_le hn) z
    (fun s ↦ hs s ▸ (Ψ.sliceProdRight (hσs s)).isInvertible_mfderiv
      (ne_of_gt (lt_of_lt_of_le (by simp) hn)))
    (p₀ := 0) (funext fun w ↦ by simp [F, σ, Set.Icc.convexComb_zero]) 1

end Slice

end TauCeti.Diffeotopy
