/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Reflection of local flatness by local homeomorphisms

An embedded lift is locally flat whenever its composition with an ambient local
homeomorphism is locally flat. The proof restricts to actual inverse charts.
-/

public section

universe u

section

open Set Topology

namespace TauCeti

variable {A E X F F' : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace F'] [Zero F']

/-- Local flatness of an embedding is reflected by an ambient local homeomorphism. -/
theorem IsLocallyFlat.of_isLocalHomeomorph_comp {p : E → X} {f : A → E}
    (hp : IsLocalHomeomorph p) (hc : Continuous f)
    (hpf : IsLocallyFlat F F' (p ∘ f)) : IsLocallyFlat F F' f := by
  have hf := IsEmbedding.of_comp hc hp.continuous hpf.isEmbedding
  refine IsLocallyFlat.of_forall_exists_isOpen hf fun a => ?_
  let e := hp.localInverseAt (f a)
  let U := f ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage hf.continuous
  have ha : a ∈ U := hp.self_mem_localInverseAt_target
  let fU : U → e.target := fun x => ⟨f x, x.property⟩
  have he : IsOpenEmbedding (fun x : e.target => p x) := by
    have he' := e.symm.isOpenEmbedding_restrict
    rw [OpenPartialHomeomorph.symm_source] at he'
    have hfun : e.target.domRestrict (e.symm : E → X) = (fun x : e.target => p x) := by
      funext x
      simp only [Set.domRestrict_apply, e, hp.localInverseAt_symm]
    rwa [hfun] at he'
  have hpfU : IsLocallyFlat F F' (p ∘ f ∘ ((↑) : U → A)) := hpf.restrict hU
  have hfU : IsLocallyFlat F F' fU := IsLocallyFlat.of_isOpenEmbedding_comp he hpfU
  exact ⟨U, hU, ha, hfU.isOpenEmbedding_comp e.open_target.isOpenEmbedding_subtypeVal⟩

end TauCeti

end
