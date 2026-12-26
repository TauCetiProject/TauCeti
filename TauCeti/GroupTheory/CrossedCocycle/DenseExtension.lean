/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.GroupTheory.CrossedCocycle.Splitting
import TauCeti.Topology.Algebra.Group.DenseExtension
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Extending crossed cocycles from a dense domain

Let `ι : D →* G` be a homomorphism with dense image into a topological group, and let `G` act on a
group `H` through `β : G →* MulAut H` with open kernel. A crossed cocycle on `D` for the action
`β ∘ ι` extends to a locally constant crossed cocycle on `G` as soon as it is trivial on the
preimage of a neighbourhood of `1`. No topology on `H` is used.

## Main results

* `TauCeti.CrossedCocycle.exists_isLocallyConstant_comap_eq_of_denseRange`: the extension.
* `TauCeti.CrossedCocycle.eq_of_comap_eq_of_denseRange`: a locally constant extension is unique, for
  every action.
-/

public section

open Topology

namespace TauCeti.CrossedCocycle

variable {D G H : Type*} [TopologicalSpace G] [Group H]

/-- Two locally constant crossed cocycles that agree on a dense image are equal. -/
theorem eq_of_comap_eq_of_denseRange [Monoid D] [Monoid G] {β : G →* MulAut H} {ι : D →* G}
    (hι : DenseRange ι) {c c' : CrossedCocycle β} (hc : IsLocallyConstant c)
    (hc' : IsLocallyConstant c') (h : c.comap ι = c'.comap ι) : c = c' := by
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  exact DFunLike.coe_injective <| hι.equalizer hc.continuous hc'.continuous <|
    funext fun d ↦ by simpa using DFunLike.congr_fun h d

/-- **Extension of a crossed cocycle from a dense domain.** Let `ι : D →* G` have dense image, let
`β : G →* MulAut H` have open kernel and let `c` be a crossed cocycle on `D` for `β ∘ ι` which is
trivial on the preimage of a neighbourhood `U` of `1`. Then `c` is the restriction of a locally
constant crossed cocycle on `G`. -/
theorem exists_isLocallyConstant_comap_eq_of_denseRange [Group D] [Group G] [IsTopologicalGroup G]
    {β : G →* MulAut H} {ι : D →* G} (hι : DenseRange ι) (hβ : IsOpen (β.ker : Set G))
    (c : CrossedCocycle (β.comp ι)) {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (h : ∀ d, ι d ∈ U → c d = 1) :
    ∃ c' : CrossedCocycle β, IsLocallyConstant c' ∧ c'.comap ι = c := by
  -- Extend the lift `d ↦ (c d, β (ι d))` to `H ⋊ MulAut H`. Here `β` is read as `id ∘ β`, which is
  -- `β` by definition, because `toSemidirectHom` and `ofSemidirectHom` ask for a composite.
  let φ : D →* H ⋊[MonoidHom.id (MulAut H)] MulAut H :=
    toSemidirectHom (β := MonoidHom.id (MulAut H)) (η := β.comp ι) c
  obtain ⟨Φ, hΦ, hΦφ⟩ := hι.exists_isOpen_ker_comp_eq φ
    (Filter.inter_mem hU (hβ.mem_nhds (one_mem _))) fun d hd ↦
      SemidirectProduct.ext (by simpa [φ] using h d hd.1) (by simpa [φ] using hd.2)
  have hright : SemidirectProduct.rightHom.comp Φ = β := by
    refine hι.monoidHom_eq_of_comp_eq ?_ hβ ?_
    · exact Subgroup.isOpen_mono (H₁ := Φ.ker)
        (fun x hx ↦ by simp [MonoidHom.mem_ker.1 hx]) hΦ
    · rw [MonoidHom.comp_assoc, hΦφ, rightHom_comp_toSemidirectHom]
  let c' : CrossedCocycle β := ofSemidirectHom Φ hright
  have hc' (g : G) : c' g = (Φ g).left := ofSemidirectHom_apply Φ hright g
  refine ⟨c', ?_, ext fun d ↦ ?_⟩
  · rw [funext hc']
    exact (Φ.isLocallyConstant_of_isOpen_ker hΦ).comp SemidirectProduct.left
  · rw [comap_apply, hc', ← MonoidHom.comp_apply, hΦφ, left_toSemidirectHom]

end TauCeti.CrossedCocycle
