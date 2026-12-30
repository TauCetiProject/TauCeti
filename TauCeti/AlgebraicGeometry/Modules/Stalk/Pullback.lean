/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Vanishing of the stalks of a pullback

For a morphism of schemes `f : X ⟶ Y` and an `𝒪_Y`-module `M`, the stalk of `f^* M` at `x` is
`𝒪_{X,x} ⊗ M_{f x}`. If the local homomorphism `𝒪_{Y,f x} ⟶ 𝒪_{X,x}` is flat, it is faithfully
flat, so `(f^* M)_x` is zero exactly when `M_{f x}` is. The support of the pullback of `M` along a
flat morphism is thus the preimage of the support of `M`.

## References

* [The Stacks Project, Lemma 17.10.4 (0098)](https://stacks.math.columbia.edu/tag/0098) for the
  stalks of a pullback.
-/

public section

open TauCeti.SheafOfModules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)

/-- If `f` is flat at `x`, the stalk of `f^* M` at `x` is zero exactly when that of `M` at `f x`
is. -/
theorem subsingleton_stalk_pullback_iff {x : X} (hf : (f.stalkMap x).hom.Flat) :
    Subsingleton (((pullback f).obj M).presheaf.stalk x) ↔
      Subsingleton (M.presheaf.stalk (f x)) := by
  constructor
  · intro h
    have hinj := toPullbackStalk_injective_of_faithfullyFlat f.toRingCatSheafHom M x (by
      rw [Scheme.Hom.ringStalkMap_toRingCatSheafHom]
      exact f.faithfullyFlat_stalkMap x hf)
    -- `toPullbackStalk` maps the stalk of `M` at `f x` to that of the pullback at `x`.
    exact @Function.Injective.subsingleton _ _ _ hinj h
  · intro h
    -- The stalk of `M` in `h` is that of its underlying presheaf of modules.
    have : Subsingleton ↑(TopCat.Presheaf.stalk (C := Ab) M.val.presheaf (f x)) := h
    exact (pullbackStalkEquiv f.toRingCatSheafHom M x).symm.toEquiv.subsingleton

/-- The support of the pullback of `M` along a flat morphism `f` is the preimage of the support
of `M`. -/
theorem setOf_nontrivial_stalk_pullback [Flat f] :
    {x : X | Nontrivial (((pullback f).obj M).presheaf.stalk x)} =
      f ⁻¹' {y : Y | Nontrivial (M.presheaf.stalk y)} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← not_subsingleton_iff_nontrivial,
    subsingleton_stalk_pullback_iff f M (Flat.stalkMap f x)]

end AlgebraicGeometry.Scheme.Modules
