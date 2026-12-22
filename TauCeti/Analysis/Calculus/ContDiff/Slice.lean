/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Smooth slices of local diffeomorphisms

A local diffeomorphism between products preserving the first coordinate restricts to a local
diffeomorphism at each parameter. The forward and inverse maps of these slices inherit the
regularity of the corresponding joint maps.
-/

public section

open scoped ContDiff

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P E F : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {e : OpenPartialHomeomorph (P × E) (P × F)} {n : ℕ∞ω}

/-- Fixing the parameter of a smooth parameter-preserving local homeomorphism gives a smooth
map on the source of its slice. -/
theorem contDiffOn_slice (he : ContDiffOn 𝕜 n e e.source)
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1) (s : P) :
    ContDiffOn 𝕜 n (e.slice hfst s) (e.slice hfst s).source :=
  (he.comp (contDiff_prodMk_right s).contDiffOn fun _ hx ↦
    (e.mem_slice_source hfst s).1 hx).snd.congr fun x _ ↦ e.slice_apply hfst s x

/-- Fixing the parameter in the inverse of a smooth parameter-preserving local homeomorphism
gives a smooth inverse on the target of its slice. -/
theorem contDiffOn_slice_symm (hes : ContDiffOn 𝕜 n e.symm e.target)
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1) (s : P) :
    ContDiffOn 𝕜 n (e.slice hfst s).symm (e.slice hfst s).target :=
  (hes.comp (contDiff_prodMk_right s).contDiffOn fun _ hy ↦
    (e.mem_slice_target hfst s).1 hy).snd.congr fun y _ ↦ e.slice_symm_apply hfst s y

end OpenPartialHomeomorph
