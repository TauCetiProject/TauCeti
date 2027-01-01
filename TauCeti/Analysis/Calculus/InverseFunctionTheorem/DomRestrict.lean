/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Maps.DomRestrict
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Logic.Equiv.PartialEquiv

/-!
# Maps with invertible derivative on an open set are open there

Mathlib's `isOpenMap_of_hasStrictFDerivAt_equiv` says that a map with an invertible strict
derivative at every point is an open map. This file proves the local version: if `f` has an
invertible strict derivative at every point of an open set `s`, then its restriction
`s.domRestrict f` is an open map
(`TauCeti.isOpenMap_domRestrict_of_hasStrictFDerivAt_of_isInvertible`). Together with injectivity
on `s`, this is what `OpenPartialHomeomorph.ofContinuousOpenRestrict` needs to make `f` an open
partial homeomorphism with source `s`. Over `ℝ` or `ℂ`, a map that is `C^n`, `n ≠ 0`, on an open
set `s`, injective there and with invertible derivative at every point of `s` is therefore an open
partial homeomorphism with source `s` and `C^n` inverse
(`ContDiffOn.exists_openPartialHomeomorph_source_eq`). Its image `f '' s` is then open
(`ContDiffOn.isOpen_image_of_isInvertible`), and the inverse `invFunOn f s` is `C^n` there
(`ContDiffOn.contDiffOn_invFunOn`). If such a map sends a set `S ⊇ s` bijectively onto itself
and is the identity on a neighbourhood of the points of `S` outside `s`, then `invFunOn f S` is
`C^n` on all of `S` (`ContDiffOn.contDiffOn_invFunOn_of_bijOn`). Pointwise, the inverse
`invFunOn f s` of a map injective on a neighbourhood `s` of `x`, with invertible strict derivative
`f'` at `x`, has strict derivative `f'⁻¹` at `f x` (`HasStrictFDerivAt.hasStrictFDerivAt_invFunOn`).

The same applies to a map between spaces `X` and `Y` that are embedded in `E` and `F`, the first one
openly, such as groups of units: if it is given in these coordinates by a map with invertible strict derivatives,
it is a local homeomorphism (`Topology.IsOpenEmbedding.isLocalHomeomorph_of_hasStrictFDerivAt`).
-/

public section

open Set Filter Function
open scoped Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace E]

/-- If a map has an invertible strict derivative at every point of an open set `s`, its restriction
to `s` is an open map. -/
theorem isOpenMap_domRestrict_of_hasStrictFDerivAt_of_isInvertible {f : E → F}
    {f' : E → E →L[𝕜] F} {s : Set E} (hs : IsOpen s) (hf : ∀ x ∈ s, HasStrictFDerivAt f (f' x) x)
    (hinv : ∀ x ∈ s, (f' x).IsInvertible) : IsOpenMap (s.domRestrict f) := by
  refine isOpenMap_domRestrict_iff.2 fun x hx t ht ↦ ?_
  obtain ⟨e, he⟩ := hinv x hx
  have hfx := hf x hx
  rw [← he] at hfx
  rw [← hfx.map_nhds_eq_of_equiv]
  exact image_mem_map (inter_mem ht (hs.mem_nhds hx))

end TauCeti

section StrictFDeriv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace E]

/-- **The derivative of the inverse of a map injective near a point.** If `f` has an invertible
strict derivative `f'` at `x` and is injective on a neighbourhood `s` of `x`, then its inverse
`invFunOn f s` has strict derivative `f'⁻¹` at `f x`. -/
theorem HasStrictFDerivAt.hasStrictFDerivAt_invFunOn {f : E → F} {f' : E ≃L[𝕜] F} {s : Set E}
    {x : E} (hf : HasStrictFDerivAt f (f' : E →L[𝕜] F) x) (hs : s ∈ 𝓝 x) (hinj : InjOn f s) :
    HasStrictFDerivAt (invFunOn f s) (f'.symm : F →L[𝕜] E) (f x) :=
  hf.to_local_left_inverse (eventually_of_mem hs fun _ hy ↦ hinj.leftInvOn_invFunOn hy)

/-- A map `Φ : X → Y` that is given by `f`, in the coordinates of an open embedding `ι : X → E` and
an embedding `κ : Y → F`, is a local homeomorphism if `f` has an invertible strict derivative at every point of
the range of `ι`. -/
theorem Topology.IsOpenEmbedding.isLocalHomeomorph_of_hasStrictFDerivAt {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {ι : X → E} {κ : Y → F} (hι : IsOpenEmbedding ι)
    (hκ : IsEmbedding κ) {Φ : X → Y} {f : E → F} {f' : X → E ≃L[𝕜] F}
    (hΦ : ∀ x, κ (Φ x) = f (ι x)) (hf : ∀ x, HasStrictFDerivAt f (f' x : E →L[𝕜] F) (ι x)) :
    IsLocalHomeomorph Φ := by
  have hfι : IsLocalHomeomorphOn f (range ι) := by
    refine IsLocalHomeomorphOn.mk _ _ ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨(hf x).toOpenPartialHomeomorph f, (hf x).mem_toOpenPartialHomeomorph_source,
      fun _ _ ↦ ?_⟩
    rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hcomp : IsLocalHomeomorph (κ ∘ Φ) := by
    rw [show κ ∘ Φ = f ∘ ι from funext hΦ, isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact hfι.comp hι.isLocalHomeomorph.isLocalHomeomorphOn fun x _ ↦ mem_range_self x
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x ↦ ?_
  obtain ⟨U, hU, he⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hcomp x
  have hrange : range (U.domRestrict Φ) = κ ⁻¹' range (U.domRestrict (κ ∘ Φ)) := by
    simp only [range_domRestrict, image_comp, preimage_image_eq _ hκ.injective]
  exact ⟨U, hU, hκ.of_comp_iff.1 he.isEmbedding,
    hrange ▸ he.isOpen_range.preimage hκ.continuous⟩

end StrictFDeriv

section RCLike

variable {𝕂 E F : Type*} [RCLike 𝕂] [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕂 F]

/-- **An injective map with invertible derivative on an open set is a chart there.** A map `f`
that is `C^n`, `n ≠ 0`, on an open set `s`, injective on `s` and with invertible derivative at
every point of `s`, restricts to an open partial homeomorphism with source `s` whose inverse is
`C^n` on its target. -/
theorem ContDiffOn.exists_openPartialHomeomorph_source_eq {n : WithTop ℕ∞} {f : E → F}
    {s : Set E} (hf : ContDiffOn 𝕂 n f s) (hn : n ≠ 0) (hs : IsOpen s) (hinj : InjOn f s)
    (hinv : ∀ x ∈ s, (fderiv 𝕂 f x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E F, ⇑e = f ∧ e.source = s ∧ ContDiffOn 𝕂 n e.symm e.target := by
  have hopen := TauCeti.isOpenMap_domRestrict_of_hasStrictFDerivAt_of_isInvertible hs
    (fun x hx ↦ (hf.contDiffAt (hs.mem_nhds hx)).hasStrictFDerivAt_fderiv hn) hinv
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f s)
    hf.continuousOn hopen hs
  exact ⟨e, rfl, rfl, e.contDiffOn_symm_of_isInvertible_fderiv hf hinv⟩

/-- **A map with invertible derivative on an open set maps it onto an open set.** If `f` is `C^n`,
`n ≠ 0`, on an open set `s`, with invertible derivative at every point of `s`, then `f '' s` is
open. -/
theorem ContDiffOn.isOpen_image_of_isInvertible {n : WithTop ℕ∞} {f : E → F} {s : Set E}
    (hf : ContDiffOn 𝕂 n f s) (hn : n ≠ 0) (hs : IsOpen s)
    (hinv : ∀ x ∈ s, (fderiv 𝕂 f x).IsInvertible) : IsOpen (f '' s) := by
  rw [← range_domRestrict]
  exact (TauCeti.isOpenMap_domRestrict_of_hasStrictFDerivAt_of_isInvertible hs
    (fun x hx ↦ (hf.contDiffAt (hs.mem_nhds hx)).hasStrictFDerivAt_fderiv hn) hinv).isOpen_range

/-- **The inverse of an injective map with invertible derivative is `C^n`.** If `f` is `C^n`,
`n ≠ 0`, on an open set `s`, injective on `s` and with invertible derivative at every point of
`s`, then its inverse `invFunOn f s` is `C^n` on `f '' s`. -/
theorem ContDiffOn.contDiffOn_invFunOn {n : WithTop ℕ∞} {f : E → F} {s : Set E}
    (hf : ContDiffOn 𝕂 n f s) (hn : n ≠ 0) (hs : IsOpen s) (hinj : InjOn f s)
    (hinv : ∀ x ∈ s, (fderiv 𝕂 f x).IsInvertible) :
    ContDiffOn 𝕂 n (invFunOn f s) (f '' s) := by
  obtain ⟨e, rfl, rfl, hsymm⟩ := hf.exists_openPartialHomeomorph_source_eq hn hs hinj hinv
  rw [e.image_source_eq_target]
  exact hsymm.congr fun y hy ↦ (e.toPartialEquiv.eqOn_symm_invFunOn hy).symm

/-- **The inverse of a self-bijection that is the identity near the boundary is `C^n`.** Let `h`
map a set `S` bijectively onto itself, and let `S` be covered by an open set `s ⊆ S` and an open
set `U`. If `h` is `C^n`, `n ≠ 0`, on `s` with invertible derivative at every point of `s`, and is
the identity at the points of `S` in `U`, then its inverse `invFunOn h S` is `C^n` on `S`. -/
theorem ContDiffOn.contDiffOn_invFunOn_of_bijOn {n : WithTop ℕ∞} {h : E → E} {S s U : Set E}
    (hh : ContDiffOn 𝕂 n h s) (hn : n ≠ 0) (hs : IsOpen s) (hsS : s ⊆ S) (hU : IsOpen U)
    (hcover : S ⊆ s ∪ U) (hbij : BijOn h S S) (hinv : ∀ x ∈ s, (fderiv 𝕂 h x).IsInvertible)
    (hid : EqOn h id (S ∩ U)) :
    ContDiffOn 𝕂 n (invFunOn h S) S := by
  set g := invFunOn h S
  have hgS {q : E} (hq : q ∈ S) : g q ∈ S := hbij.surjOn.mapsTo_invFunOn hq
  have hhg {q : E} (hq : q ∈ S) : h (g q) = q := hbij.surjOn.rightInvOn_invFunOn hq
  have hg_eq {q p : E} (hp : p ∈ S) (hpq : h p = q) : g q = p :=
    hpq ▸ hbij.injOn.leftInvOn_invFunOn hp
  intro q hq
  rcases hcover (hgS hq) with hps | hpU
  · -- Where the preimage lies in `s`, the inverse function theorem applies.
    have himg := hh.isOpen_image_of_isInvertible hn hs hinv
    have hqimg : q ∈ h '' s := ⟨g q, hps, hhg hq⟩
    have hev : g =ᶠ[𝓝 q] invFunOn h s := by
      filter_upwards [himg.mem_nhds hqimg] with w ⟨p, hp, hpw⟩
      rw [hg_eq (hsS hp) hpw, ← hpw, (hbij.injOn.mono hsS).leftInvOn_invFunOn hp]
    exact (((hh.contDiffOn_invFunOn hn hs (hbij.injOn.mono hsS) hinv).contDiffAt
      (himg.mem_nhds hqimg)).congr_of_eventuallyEq hev).contDiffWithinAt
  · -- Where it lies in `U`, `h` and hence its inverse are the identity.
    have hqp : g q = q := (hhg hq ▸ hid ⟨hgS hq, hpU⟩).symm
    have hev : g =ᶠ[𝓝[S] q] id := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds (hqp ▸ hpU))]
        with w hwS hwU
      exact hg_eq hwS (hid ⟨hwS, hwU⟩)
    exact contDiffWithinAt_id.congr_of_eventuallyEq hev hqp

end RCLike
