/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Frame.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import TauCeti.CategoryTheory.Sites.CoversTop
import TauCeti.LinearAlgebra.TensorProduct.Cyclic

/-!
# Tensor products of invertible sheaves

The tensor product of two locally free rank-one sheaves is again locally free of rank one. The
result gives closure of invertible sheaves under tensor product. Local frames of the tensor product
are the products `m ⊗ n` of local frames `m` and `n`: over every `V`, the tensor product
`M(V) ⊗ N(V)` is free of rank one on `m ⊗ n`, and this property passes to the sheafification.

## Main declarations

* `SheafOfModules.IsFrame.tensorProductTmul`: `m ⊗ n` is a frame if `m` and `n` are;
* `SheafOfModules.IsInvertible.tensorProduct` proves closure of invertible sheaves under tensor
  product.

These declarations provide the site-level closure result used to define tensor products of line
bundles and, subsequently, the tensor operation in the Picard group.
-/

public section

open CategoryTheory Opposite

universe u v₁ u₁

namespace SheafOfModules

open TauCeti.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J CommRingCat.{u}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M N : SheafOfModules.{u} (ringCatSheaf R)} {U : Cᵒᵖ}

/-- **The tensor product of two frames is a frame** of the tensor product of the sheaves of
modules. -/
theorem IsFrame.tensorProductTmul {m : M.val.obj U} {n : N.val.obj U} (hm : IsFrame m)
    (hn : IsFrame n) : IsFrame (tensorProductTmul R U m n) := by
  rw [tensorProductTmul_def]
  refine IsFrame.map_iso (isFrame_sheafification_unit_app fun V f ↦ ?_)
    (tensorProductIso R M N).symm
  have h := TensorProduct.bijective_smul_tmul (R := R.obj.obj V) (M := M.val.obj V)
    (N := N.val.obj V) (isFrame_iff.1 hm f) (isFrame_iff.1 hn f)
  exact (congrArg (fun t ↦ Function.Bijective fun r : (ringCatSheaf R).obj.obj V ↦ r • t)
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul f m n)).mpr h

end SheafOfModules

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J CommRingCat.{u}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M N : SheafOfModules.{u} (ringCatSheaf R)}

namespace IsInvertible

/-- The tensor product of two invertible sheaves is invertible: the products of local frames are
local frames. -/
theorem tensorProduct [IsInvertible M] [IsInvertible N] :
    IsInvertible (SheafOfModules.tensorProduct R M N) := by
  obtain ⟨_, _, hX, hM⟩ := SheafOfModules.isInvertible_iff_exists_isFrame.1 ‹IsInvertible M›
  obtain ⟨_, _, hY, hN⟩ := SheafOfModules.isInvertible_iff_exists_isFrame.1 ‹IsInvertible N›
  let r := hX.commonRefinement hY
  refine SheafOfModules.isInvertible_iff_exists_isFrame.2 ⟨r.I, r.X, r.coversTop, fun i ↦ ?_⟩
  obtain ⟨m, hm⟩ := hM (r.leftIndex i)
  obtain ⟨n, hn⟩ := hN (r.rightIndex i)
  exact ⟨_, (hm.map (r.left i).op).tensorProductTmul (hn.map (r.right i).op)⟩

end IsInvertible

end SheafOfModules

end

end TauCeti
