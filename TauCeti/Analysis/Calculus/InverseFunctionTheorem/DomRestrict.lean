/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Maps.DomRestrict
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
(`ContDiffOn.contDiffOn_invFunOn`). Pointwise, the inverse `invFunOn f s` of a map injective on a
neighbourhood `s` of `x`, with invertible strict derivative `f'` at `x`, has strict derivative
`f'⁻¹` at `f x` (`HasStrictFDerivAt.hasStrictFDerivAt_invFunOn`).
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

end RCLike
