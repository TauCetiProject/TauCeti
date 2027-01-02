/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.ElementaryEtale.Splitting

/-!
# Example: splitting off the only point of a fibre of a finite morphism

For `f : X ⟶ S` separated, locally of finite type and quasi-finite at `x`,
`AlgebraicGeometry.Scheme.Hom.exists_elementaryEtale_isCompl_of_quasiFiniteAt` decomposes the base
change of `X` to an elementary étale neighbourhood `(U, u)` of `f x` as `V ⊔ W`, with `V` finite
over `U` and no point of `W` over `u` and `x`. If `f` is finite and `x` is the only point of its
fibre, then `W` has no points over `u` at all. Its image in `U` is closed, so that `W` is empty
after replacing `U` by an open neighbourhood of `u`. The decomposition then says nothing new: `V` is
everything.

## Main results

* `TauCeti.AlgebraicGeometry.exists_preimage_snd_le_of_isFinite`: `W` is empty over an open
  neighbourhood of `u`, that is, `V` contains the inverse image of this neighbourhood.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- Let `f : X ⟶ S` be finite, with `x` the only point of its fibre, and let `V` and `W` be
complementary open subschemes of a base change `X ×[S] U`, such that no point of `W` over `u` lies
over `x`, where `φ u = f x`. Then `V` contains the inverse image of an open neighbourhood of `u`. -/
theorem exists_preimage_snd_le_of_isFinite {X S U : Scheme.{u}} (f : X ⟶ S) [IsFinite f] {x : X}
    (hx : f ⁻¹' {f x} = {x}) (φ : U ⟶ S) {u : U} (hu : φ u = f x) {V W : (pullback f φ).Opens}
    (hVW : IsCompl V W) (hW : ∀ w : W, pullback.snd f φ w = u → pullback.fst f φ w ≠ x) :
    ∃ O : U.Opens, u ∈ O ∧ pullback.snd f φ ⁻¹ᵁ O ≤ V := by
  have hVW' (z : ↑(pullback f φ)) : z ∈ V ∨ z ∈ W :=
    Opens.mem_sup.mp (hVW.sup_eq_top.ge (Opens.mem_top z))
  -- Remove from `U` the image of the complement of `V`, which is closed.
  refine ⟨⟨(pullback.snd f φ '' (V : Set ↑(pullback f φ))ᶜ)ᶜ,
    ((pullback.snd f φ).isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩, ?_, fun z hz ↦ ?_⟩
  · rintro ⟨w, hwV, hw⟩
    refine hW ⟨w, (hVW' w).resolve_left hwV⟩ hw (hx.subset ?_)
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← Scheme.Hom.comp_apply, pullback.condition,
      Scheme.Hom.comp_apply, hw, hu]
  · by_contra hzV
    exact hz ⟨z, hzV, rfl⟩

end TauCeti.AlgebraicGeometry
