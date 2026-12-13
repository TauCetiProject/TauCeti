/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support

/-!
# Local maps between sections do not enlarge supports

A map `P` from the `C^n` sections of one fiber bundle to those of another is *local* when
`(P s) x = 0` whenever `s` vanishes near `x`. Such a map does not enlarge closed supports
(`TauCeti.tsupport_apply_subset_of_local`). No linearity is needed, and the fibres need only a
zero. Differential operators between sections, real or complex, are local, so this bounds the
supports of their values.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, Zero (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, Zero (W x)]
  [∀ x, TopologicalSpace (W x)] [FiberBundle F' W]

/-- A local map does not enlarge closed supports: if `(P s) x = 0` whenever `s` vanishes near
`x`, then the closed support of `P s` lies in that of `s`. -/
theorem tsupport_apply_subset_of_local {P : Cₛ^n⟮I; F, V⟯ → Cₛ^n⟮I; F', W⟯}
    (hP : ∀ (s : Cₛ^n⟮I; F, V⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0)
    (s : Cₛ^n⟮I; F, V⟯) : (P s).tsupport ⊆ s.tsupport :=
  ((P s).tsupport_subset_iff s.isClosed_tsupport).2 fun _ hx ↦ hP s _ <|
    Filter.mem_of_superset (s.isClosed_tsupport.isOpen_compl.mem_nhds hx) fun _ hy ↦
      s.eq_zero_of_notMem_tsupport hy

end TauCeti
