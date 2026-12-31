/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Family

/-!
# Regularity of the coordinate of a map in a family of charts

Let `φ : P × M → N` be a `C^n` family of maps `φ (q, ·) : M → N` which are injective on the slices
of an open set `s ⊆ P × M`, with invertible differentials along the slices. A map `v : P → N` with
`v q ∈ φ (q, ·)(s_q)` is then written as `v q = φ (q, ξ q)` for a unique `ξ : P → M`, the
coordinate of `v` in the family. The coordinate is as regular as `v`
(`TauCeti.contMDiffAt_of_eventually_apply_mk_eq`), and its continuity need not be assumed.

By the inverse function theorem `(q, x) ↦ (q, φ (q, x))` has a local inverse of class `C^n` near
`(p, v p)` (`TauCeti.isLocalDiffeomorphAt_fst_prodMk`). It carries `(q, v q)` to a point `(q, x)` of
`s` with `φ (q, x) = v q`, and `x = ξ q` by injectivity.

This is used for charts along a map, such as `φ (z, y) = exp_{u z} (y)` along `u`, in which the maps
near `u` become functions with values in a vector space.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 4.5 (the inverse function theorem for manifolds).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕂 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕂 E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕂 F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω}
  [IsManifold I' n P] [IsManifold I n M] [IsManifold J n N]

/-- **The coordinate of a `C^n` map in a `C^n` family of charts is `C^n`.** Let `φ : P × M → N` be
`C^n` on an open set `s`, `1 ≤ n`, injective on the slices of `s` over the points near `p`, with
invertible differential along the slice at `(p, ξ p)`, an interior point. If `v` is `C^n` at `p` and
`v q = φ (q, ξ q)` with `(q, ξ q) ∈ s` for `q` near `p`, then `ξ` is `C^n` at `p`. -/
theorem contMDiffAt_of_eventually_apply_mk_eq {φ : P × M → N} {s : Set (P × M)} {ξ : P → M}
    {v : P → N} {p : P} (hφ : ContMDiffOn (I'.prod I) J n φ s) (hs : IsOpen s)
    (hIp : (I'.prod I).IsInteriorPoint (p, ξ p)) (hn : 1 ≤ n)
    (hφ' : (mfderiv I J (fun x ↦ φ (p, x)) (ξ p)).IsInvertible)
    (hinj : ∀ᶠ q in 𝓝 p, InjOn (fun x ↦ φ (q, x)) {x | (q, x) ∈ s})
    (hξ : ∀ᶠ q in 𝓝 p, (q, ξ q) ∈ s ∧ φ (q, ξ q) = v q) (hv : ContMDiffAt I' J n v p) :
    ContMDiffAt I' I n ξ p := by
  obtain ⟨hps, hpv⟩ := hξ.self_of_nhds
  have hloc := isLocalDiffeomorphAt_fst_prodMk hφ hs hps hIp hn hφ'
  -- The local inverse of `(q, x) ↦ (q, φ (q, x))` along `q ↦ (q, v q)` is `q ↦ (q, ξ q)`.
  have hpair : ContMDiffAt I' (I'.prod J) n (fun q ↦ (q, v q)) p := contMDiffAt_id.prodMk hv
  have hcomp : ContMDiffAt I' (I'.prod I) n (fun q ↦ hloc.localInverse (q, v q)) p :=
    ContMDiffAt.comp p (by simpa only [hpv] using hloc.contMDiffAt_localInverse) hpair
  have hval : hloc.localInverse (p, v p) = (p, ξ p) := by
    simpa only [hpv] using hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hright : ∀ᶠ y in 𝓝 (p, v p), ((hloc.localInverse y).1, φ (hloc.localInverse y)) = y := by
    rw [← hpv]
    exact hloc.localInverse_eventuallyEq_right
  have hmem : ∀ᶠ q in 𝓝 p, hloc.localInverse (q, v q) ∈ s :=
    hcomp.continuousAt.eventually_mem (hs.mem_nhds (by simpa only [hval] using hps))
  refine hcomp.snd.congr_of_eventuallyEq ?_
  filter_upwards [hξ, hinj, hpair.continuousAt.eventually hright, hmem] with q ⟨hq, hqv⟩ hqi hqr hqs
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hqr
  have h₃ : hloc.localInverse (q, v q) = (q, (hloc.localInverse (q, v q)).2) := Prod.ext h₁ rfl
  rw [h₃] at h₂ hqs
  exact hqi hq hqs (hqv.trans h₂.symm)

end TauCeti
