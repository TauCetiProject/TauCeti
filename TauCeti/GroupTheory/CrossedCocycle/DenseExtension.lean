/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.Topology.Algebra.Group.DenseExtension
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Extending crossed cocycles from a dense domain

Let `ι : D →* G` be a homomorphism with dense image into a topological group and `η : G →* Q` a
homomorphism with open kernel. A crossed cocycle on `D` for the action pulled back from `Q` extends
to a locally constant crossed cocycle on `G` as soon as it is trivial on the preimage of a
neighbourhood of `1`.

## Main results

* `TauCeti.CrossedCocycle.exists_isLocallyConstant_comap_eq_of_denseRange`: the extension.
* `TauCeti.CrossedCocycle.eq_of_comap_eq_of_denseRange`: it is unique.
-/

public section

open Topology

namespace TauCeti.CrossedCocycle

variable {D G Q H : Type*} [Group D] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [Group H] {α : Q →* MulAut H} {η : G →* Q} {ι : D →* G}

omit [IsTopologicalGroup G] in
/-- Two locally constant crossed cocycles that agree on a dense image are equal. -/
theorem eq_of_comap_eq_of_denseRange (hι : DenseRange ι) {c c' : CrossedCocycle (α.comp η)}
    (hc : IsLocallyConstant c) (hc' : IsLocallyConstant c') (h : c.comap ι = c'.comap ι) :
    c = c' := by
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  exact DFunLike.coe_injective <| hι.equalizer hc.continuous hc'.continuous <|
    funext fun d ↦ by simpa using DFunLike.congr_fun h d

/-- **Extension of a crossed cocycle from a dense domain.** Let `η : G →* Q` have open kernel and
let `c` be a crossed cocycle on `D` which is trivial on the preimage of a neighbourhood `U` of `1`.
Then `c` is the restriction of a locally constant crossed cocycle on `G`. -/
theorem exists_isLocallyConstant_comap_eq_of_denseRange (hι : DenseRange ι)
    (hη : IsOpen (η.ker : Set G)) (c : CrossedCocycle ((α.comp η).comp ι)) {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) (h : ∀ d, ι d ∈ U → c d = 1) :
    ∃ c' : CrossedCocycle (α.comp η), IsLocallyConstant c' ∧ c'.comap ι = c := by
  let φ : D →* H ⋊[α] Q := MonoidHom.mk' (fun d ↦ ⟨c d, η (ι d)⟩) fun d e ↦
    SemidirectProduct.ext (c.apply_mul d e) (by simp)
  have hηU : U ∩ η.ker ∈ 𝓝 (1 : G) := Filter.inter_mem hU (hη.mem_nhds (one_mem _))
  obtain ⟨Φ, hΦ, hΦφ⟩ := exists_isOpen_ker_comp_eq_of_denseRange hι φ hηU fun d hd ↦
    SemidirectProduct.ext (h d hd.1) (MonoidHom.mem_ker.1 hd.2)
  have hright : SemidirectProduct.rightHom.comp Φ = η := by
    refine eq_of_comp_eq_of_denseRange hι ?_ hη ?_
    · exact Subgroup.isOpen_mono (H₁ := Φ.ker)
        (fun x hx ↦ by simp [MonoidHom.mem_ker.1 hx]) hΦ
    · rw [MonoidHom.comp_assoc, hΦφ]
      rfl
  have hr (g : G) : (Φ g).right = η g := DFunLike.congr_fun hright g
  refine ⟨⟨fun g ↦ (Φ g).left, fun g g' ↦ ?_⟩, ?_, ?_⟩
  · simp only [map_mul, SemidirectProduct.mul_left, hr, MonoidHom.comp_apply]
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun g ↦ ?_
    have hg : (fun x ↦ g⁻¹ * x) ⁻¹' (Φ.ker : Set G) ∈ 𝓝 g :=
      (hΦ.preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp)
    filter_upwards [hg] with x hx
    have hx' : Φ g = Φ x := by simpa [inv_mul_eq_one] using MonoidHom.mem_ker.1 hx
    exact congrArg SemidirectProduct.left hx'.symm
  · exact ext fun d ↦
      (comap_apply _ _ _).trans (congrArg SemidirectProduct.left (DFunLike.congr_fun hΦφ d))

end TauCeti.CrossedCocycle
