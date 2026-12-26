/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.IsometricAtPoint
import TauCeti.Geometry.Diffeomorphism.Rectangle.Isotopy
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Instances.Icc

/-!
# Isotopies of the plane which are isometric near a fixed point

Let `f` be a compactly supported diffeomorphism of a Euclidean plane `E` which is the identity near
a point `c`. By Smale's theorem `f` is isotopic to the identity through diffeomorphisms with a
common compact support, but the maps of that isotopy may move `c`. This file shows that the isotopy
can be chosen to act near `c`, uniformly in the time, by linear isometries about `c`
(`TauCeti.exists_isotopy_eq_linearIsometryEquiv_of_finrank_eq_two`). In general they cannot be
chosen to be the identity near `c`: a Dehn twist about a small circle around `c` is isotopic to the
identity through rotations about `c`, but not through compactly supported diffeomorphisms fixing a
neighbourhood of `c`.

Such an isotopy preserves every small circle about `c`. So it restricts to the annulus between a
small circle about `c` and a large one, and is an isotopy of the closed annulus preserving each
boundary circle.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proceedings of the American Mathematical Society 10
  (1959), 621-626, Theorem B.
* A. Gramain, *Le type d'homotopie du groupe des difféomorphismes d'une surface compacte*,
  Ann. Sci. École Norm. Sup. 6 (1973), 53–66.
-/

public section

open Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A plane diffeomorphism which is the identity near a point is isotopic to the identity through
diffeomorphisms which are isometric near that point.** Let `f` be a compactly supported smooth
diffeomorphism of a two-dimensional real inner product space `E` which is the identity near `c`.
Then there is a jointly smooth family of diffeomorphisms `k t` of `E`, with jointly smooth inverses,
all equal to the identity off one ball about `c`, with `k t = id` for `t ≤ 0` and `k t = f` for
`1 ≤ t`, which on one ball about `c` are the isometries `c + x ↦ c + R t x`, for linear isometries
`R t` depending smoothly on `t`. -/
theorem exists_isotopy_eq_linearIsometryEquiv_of_finrank_eq_two (hE : Module.finrank ℝ E = 2)
    (f : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (hf : HasCompactSupport fun x ↦ f x - x) {c : E}
    (hc : ∀ᶠ x in 𝓝 c, f x = x) :
    ∃ (k : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (R : ℝ → E ≃ₗᵢ[ℝ] E),
      (ContDiff ℝ ∞ fun p : ℝ × E ↦ k p.1 p.2) ∧
      (ContDiff ℝ ∞ fun p : ℝ × E ↦ (k p.1).symm p.2) ∧
      (ContDiff ℝ ∞ fun t ↦ (R t : E →L[ℝ] E)) ∧
      (∃ ε > 0, ∀ t x, ‖x‖ ≤ ε → k t (c + x) = c + R t x) ∧
      (∃ r, ∀ t, ∀ x ∉ ball c r, k t x = x) ∧
      (∀ t ≤ 0, ⇑(k t) = id) ∧ ∀ t, 1 ≤ t → ⇑(k t) = f := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  -- Smale's isotopy, transported to `E` by linear coordinates.
  let L : (ℝ × ℝ) ≃L[ℝ] E := .ofFinrankEq (by simp [hE])
  let e := L.toContDiffDiffeomorph ∞
  have hsupp : HasCompactSupport fun z ↦ (e.trans (f.trans e.symm)) z - z := by
    convert (hf.comp_homeomorph L.toHomeomorph).comp_left (g := L.symm) (map_zero _) using 1
    ext1 z
    simp [e]
  obtain ⟨Φ, hΦf, A, hA, hΦA⟩ := exists_diffeotopy_final_eq_of_hasCompactSupport _ hsupp
  let Ψ := Φ.transDiffeomorph e
  have hΨf : Ψ.final = f := by
    rw [Diffeotopy.final_transDiffeomorph, hΦf]
    ext x
    simp
  obtain ⟨ρ, hρ⟩ := (hA.image e.continuous).isBounded.subset_closedBall c
  have hΨρ (t) (x : E) (hx : x ∉ closedBall c ρ) : Ψ (t, x) = x :=
    Diffeotopy.eqOn_id_transDiffeomorph e hΦA t fun h ↦ hx (hρ h)
  -- Extended to all times, it can be made isometric near `c`.
  let h (t : ℝ) := Ψ.timeSlice (unitInterval.smoothTransition t)
  have hhΨ (t : ℝ) (x : E) : h t x = Ψ (unitInterval.smoothTransition t, x) :=
    Ψ.timeSlice_apply _ x
  have hh : ContDiff ℝ ∞ fun p : ℝ × E ↦ h p.1 p.2 := by
    simp only [hhΨ]
    exact (Ψ.contMDiff.comp ((contDiff_fst.contMDiff.smoothTransition le_rfl).prodMk
      contDiff_snd.contMDiff)).contDiff
  have h0 : ⇑(h 0) = id := funext fun x ↦ by
    rw [hhΨ, unitInterval.smoothTransition_of_nonpos le_rfl, Ψ.apply_zero, id_eq]
  have h1 : ⇑(h 1) = f := funext fun x ↦ by
    rw [hhΨ, unitInterval.smoothTransition_of_one_le le_rfl, ← Ψ.final_apply, hΨf]
  obtain ⟨k, R, hk, hk', hR, hε, hkr, hk0, hk1⟩ :=
    exists_isotopy_eq_linearIsometryEquiv (n := ⊤) le_top (h := h) hh (c := c)
      (lt_add_one ρ) (fun t _ x hx ↦ (hhΨ t x).trans (hΨρ _ x hx))
      (.of_forall fun x ↦ congrFun h0 x) (hc.mono fun x hx ↦ (congrFun h1 x).trans hx)
  exact ⟨k, R, hk, hk', hR, hε, ⟨_, hkr⟩, fun t ht ↦ (hk0 t ht).trans h0,
    fun t ht ↦ (hk1 t ht).trans h1⟩

end TauCeti
