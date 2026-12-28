/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Smooth slices of families and of local diffeomorphisms

The data `f ((p, x), y)` at one parameter `p` of a family that is `Cⁿ` over a set of pairs `(p, x)`
are `Cⁿ` over the slice of that set (`ContDiffOn.comp_prodMap_prodMk_right`), and data that do not
depend on the parameter form a family that is as regular as they are
(`ContDiffOn.comp_prodMap_snd`).

A local diffeomorphism between products preserving the first coordinate restricts to a local
diffeomorphism at each parameter. The forward and inverse maps of these slices inherit the
regularity of the corresponding joint maps.
-/

public section

open Set
open scoped ContDiff

namespace ContDiffOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P E F G : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ∞ω} {T : Set G}

/-- **Slices of a family at a fixed parameter**: if `f` is `Cⁿ` on `W ×ˢ T` for a set `W` of pairs
`(p, x)`, and `(p, x) ∈ W` for all `x ∈ U`, then the slice `(x, y) ↦ f ((p, x), y)` at `p` is `Cⁿ`
on `U ×ˢ T`. This is the form of `TauCeti.contDiff_comp_prodMap_prodMk_right` on a set. -/
theorem comp_prodMap_prodMk_right {f : (P × E) × G → F} {W : Set (P × E)} {U : Set E}
    (hf : ContDiffOn 𝕜 n f (W ×ˢ T)) {p : P} (hU : MapsTo (Prod.mk p) U W) :
    ContDiffOn 𝕜 n (fun q : E × G ↦ f ((p, q.1), q.2)) (U ×ˢ T) :=
  hf.comp ((contDiff_prodMk_right p).prodMap contDiff_id).contDiffOn fun _ hq ↦ ⟨hU hq.1, hq.2⟩

/-- **Constant families are as regular as their members**: if `f` is `Cⁿ` on `U ×ˢ T`, then
`((p, x), y) ↦ f (x, y)` is `Cⁿ` on `(O ×ˢ U) ×ˢ T` for every set `O` of parameters. -/
theorem comp_prodMap_snd {f : E × G → F} {U : Set E} (hf : ContDiffOn 𝕜 n f (U ×ˢ T))
    (O : Set P) : ContDiffOn 𝕜 n (fun q : (P × E) × G ↦ f (q.1.2, q.2)) ((O ×ˢ U) ×ˢ T) :=
  hf.comp (contDiff_snd.prodMap contDiff_id).contDiffOn fun _ hq ↦ ⟨hq.1.2, hq.2⟩

end ContDiffOn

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
