/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Open

/-!
# Onto partial derivatives form an open set

For a map `F : S × M → N` of two variables, the derivative of the slice `s ↦ F (s, x)` at `s` is
onto exactly when `(s, x)` is a regular point of `p ↦ (F p, p.2) : S × M → N × M`
(`TauCeti.isRegularPoint_prodMk_snd_iff`): the second component accounts for every direction of
`M`, so the first one only has to reach the directions of `N` missed by the derivative in `x`.
Regular points of a `C¹` map into a finite-dimensional manifold form an open set
(`TauCeti.isOpen_setOf_isRegularPoint`), so for a `C¹` map `F` whose second factor `M` and target
`N` are finite-dimensional, the points `(s, x)` at which the derivative in `s` is onto form an open
set (`TauCeti.isOpen_setOf_surjective_mfderiv_left`).

This is the openness used for families of maps `F (·, x)` parametrized by `x` that move every
point in all directions: once the derivative in the parameter is onto along a compact set of
points `x` at one parameter, it stays onto for nearby parameters.

## Main results

* `TauCeti.isRegularPoint_prodMk_snd_iff`: `(s, x)` is a regular point of `p ↦ (F p, p.2)`
  exactly when the derivative of `F (·, x)` at `s` is onto.
* `TauCeti.isOpen_setOf_surjective_mfderiv_left`: for a `C¹` map, the points at which the
  derivative in the first variable is onto form an open set.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 4.1 (submersion points form an open set).
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace 𝕜 ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners 𝕜 ES HS}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : S × M → N}

/-- **Regular points of `p ↦ (F p, p.2)`.** For a map `F : S × M → N` differentiable at `p`, the
point `p` is a regular point of `p ↦ (F p, p.2)` exactly when the derivative of the slice
`s ↦ F (s, p.2)` at `p.1` is onto. -/
theorem isRegularPoint_prodMk_snd_iff {p : S × M} (hF : MDifferentiableAt (IS.prod I) J F p) :
    IsRegularPoint (IS.prod I) (J.prod I) (fun q : S × M ↦ (F q, q.2)) p ↔
      Surjective (mfderiv IS J (fun s ↦ F (s, p.2)) p.1) := by
  set A : ES →L[𝕜] E' := mfderiv IS J (fun s ↦ F (s, p.2)) p.1
  set B : E →L[𝕜] E' := mfderiv I J (fun y ↦ F (p.1, y)) p.2
  -- The derivative of `q ↦ (F q, q.2)` sends `v` to `(A v.1 + B v.2, v.2)`. The tangent spaces
  -- are the model spaces only after unfolding `TangentSpace`, so the components are matched by
  -- `Eq.trans` rather than rewritten.
  have key (v : TangentSpace (IS.prod I) p) :
      mfderiv (IS.prod I) (J.prod I) (fun q : S × M ↦ (F q, q.2)) p v =
        ((A v.1 + B v.2, v.2) : E' × E) := by
    have h := DFunLike.congr_fun (mfderiv_prodMk hF mdifferentiableAt_snd) v
    exact Prod.ext ((congrArg Prod.fst h).trans (mfderiv_prod_eq_add_apply hF))
      ((congrArg Prod.snd h).trans (DFunLike.congr_fun mfderiv_snd v))
  rw [isRegularPoint_iff]
  constructor
  · -- A preimage of `(w, 0)` has vanishing second component, so `A` reaches `w`.
    intro h w
    obtain ⟨v, hv⟩ := h (w, 0)
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((key v).symm.trans hv)
    rw [h2, map_zero, add_zero] at h1
    exact ⟨v.1, h1⟩
  · -- Correct the first component by the derivative in the second variable.
    intro hA w
    obtain ⟨τ, hτ⟩ := hA (w.1 - B w.2)
    exact ⟨(τ, w.2), (key _).trans
      (Prod.ext ((congrArg (· + B w.2) hτ).trans (sub_add_cancel _ _)) rfl)⟩

/-- **Onto partial derivatives form an open set.** For a `C¹` map `F : S × M → N`, with `M` and
`N` modelled on finite-dimensional spaces, the points `(s, x)` at which the derivative of the slice
`F (·, x)` at `s` is onto form an open set. -/
theorem isOpen_setOf_surjective_mfderiv_left [CompleteSpace 𝕜] [IsManifold IS 1 S]
    [IsManifold I 1 M] [IsManifold J 1 N] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']
    {n : ℕ∞ω} (hF : ContMDiff (IS.prod I) J n F) (hn : 1 ≤ n) :
    IsOpen {p : S × M | Surjective (mfderiv IS J (fun s ↦ F (s, p.2)) p.1)} := by
  convert isOpen_setOf_isRegularPoint (hF.prodMk contMDiff_snd) hn using 1
  ext p
  exact (isRegularPoint_prodMk_snd_iff
    ((hF p).mdifferentiableAt (ne_of_gt (zero_lt_one.trans_le hn)))).symm

end TauCeti
