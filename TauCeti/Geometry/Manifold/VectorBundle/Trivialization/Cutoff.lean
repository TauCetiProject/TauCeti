/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Cut-off trivializations of a vector bundle

An atlas trivialization `e` of a `C^n` vector bundle identifies the fibres with the model fibre only
over its base set. Multiplied by a `C^n` function `χ` whose topological support lies in the base
set, it extends by zero to a `C^n` map on the whole total space; its inverse extends in the same way
to the product of the base and the model fibre.

## Main results

* `Bundle.Trivialization.contMDiff_smul_continuousLinearMapAt`: the cut-off trivialization
  `v ↦ χ x • e v`, for `v` in the fibre over `x`, is `C^n` on the total space.
* `Bundle.Trivialization.contMDiff_symmL_smul`: the cut-off inverse `(x, w) ↦ e⁻¹ (x, χ x • w)` is
  `C^n` from the product of the base and the model fibre into the total space.

For a single `C^n` family of vectors of the model fibre supported in the base set, see
`Bundle.Trivialization.contMDiff_section_symmL`.
-/

public section

open Bundle
open scoped Manifold

namespace Bundle.Trivialization

variable {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {n : WithTop ℕ∞} [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB]
  (e : Trivialization F (π F E)) [MemTrivializationAtlas e]

/-- **A cut-off trivialization is `C^n` on the total space.** If the topological support of `χ` lies
in the base set of an atlas trivialization `e`, the map `v ↦ χ x • e v`, for `v` in the fibre over
`x`, which vanishes off the base set, is `C^n` on all of the total space. -/
theorem contMDiff_smul_continuousLinearMapAt {χ : B → 𝕜} (hχ : ContMDiff IB 𝓘(𝕜) n χ)
    (hs : tsupport χ ⊆ e.baseSet) :
    ContMDiff (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n fun p : TotalSpace F E ↦
      χ p.proj • e.continuousLinearMapAt 𝕜 p.proj p.snd := by
  have hπ := FiberBundle.continuous_proj F E
  refine contMDiff_of_locally_contMDiffOn fun p ↦ ?_
  by_cases hp : p.proj ∈ e.baseSet
  · refine ⟨_, e.open_baseSet.preimage hπ, hp, ?_⟩
    have he : ContMDiffOn (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n (fun q ↦ (e q).2)
        (TotalSpace.proj ⁻¹' e.baseSet) := fun q hq ↦
      (e.contMDiffAt (IB := IB) (n := n) (e.mem_source.2 hq)).snd.contMDiffWithinAt
    refine ((hχ.comp (contMDiff_proj E)).contMDiffOn.smul he).congr fun q hq ↦ ?_
    rw [e.continuousLinearMapAt_apply_of_mem 𝕜 hq, Pi.smul_apply', Function.comp_apply]
  · -- Off the support of `χ` the map is zero.
    refine ⟨_, (isClosed_tsupport χ).isOpen_compl.preimage hπ, fun h ↦ hp (hs h), ?_⟩
    refine (contMDiffOn_const (c := (0 : F))).congr fun q hq ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]

/-- **A cut-off inverse trivialization is `C^n` into the total space.** If the topological support
of `χ` lies in the base set of an atlas trivialization `e`, the map
`(x, w) ↦ e.symmL 𝕜 x (χ x • w)`, which vanishes off the base set, is `C^n` on all of `B × F`. -/
theorem contMDiff_symmL_smul {χ : B → 𝕜} (hχ : ContMDiff IB 𝓘(𝕜) n χ)
    (hs : tsupport χ ⊆ e.baseSet) :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n fun p : B × F ↦
      TotalSpace.mk' F (E := E) p.1 (e.symmL 𝕜 p.1 (χ p.1 • p.2)) := by
  refine contMDiff_of_locally_contMDiffOn fun p ↦ ?_
  by_cases hp : p.1 ∈ e.baseSet
  · exact ⟨_, e.open_baseSet.preimage continuous_fst, hp, e.contMDiffOn_symmL_comp
      contMDiffOn_fst ((hχ.comp contMDiff_fst).smul contMDiff_snd).contMDiffOn fun _ hq ↦ hq⟩
  · -- Off the support of `χ` the map is the zero section.
    refine ⟨_, (isClosed_tsupport χ).isOpen_compl.preimage continuous_fst, fun h ↦ hp (hs h), ?_⟩
    refine ((Bundle.contMDiff_zeroSection 𝕜 E).comp contMDiff_fst).contMDiffOn.congr fun q hq ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport hq, zero_smul, map_zero, Function.comp_apply, zeroSection]

end Bundle.Trivialization
