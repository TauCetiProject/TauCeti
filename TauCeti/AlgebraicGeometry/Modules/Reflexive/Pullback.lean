/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Evaluation
public import TauCeti.AlgebraicGeometry.Modules.Reflexive.Basic

/-!
# Detecting vanishing of a pulled-back map on its dual

Let `a : M ⟶ N` be a map of module sheaves and `f` a morphism of schemes. If the pullback of
the dual of `a` vanishes, then `f^* a` vanishes, provided the dual comparison for `N` along `f`
is epi and the canonical map from `f^* N` to its double dual is monic. Applied to residue-field
pullbacks, this criterion transfers nonvanishing to the dual map and helps construct invertible
quotients of dual bundles.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- A map whose dual pulls back to zero itself pulls back to zero if the target dual comparison
is epi and the canonical map from the pulled-back target to its double dual is monic. The source
can be any module sheaf. -/
theorem pullback_map_eq_zero_of_map_pre_app_eq_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : Y.Modules} (a : M ⟶ N) [Epi (f.pullbackInternalDualComparison N)]
    [Mono (doubleDualMap ((Scheme.Modules.pullback f).obj N))]
    (h : (Scheme.Modules.pullback f).map ((pre a).app (𝟙_ Y.Modules)) = 0) :
    (Scheme.Modules.pullback f).map a = 0 := by
  have hn := f.pullbackInternalDualComparison_naturality a
  rw [h, zero_comp] at hn
  have hd := (comp_eq_zero_iff_of_epi _).mp hn.symm
  have hdd := doubleDualMap_naturality ((Scheme.Modules.pullback f).map a)
  rwa [hd, MonoidalClosed.pre_app_zero, comp_zero, comp_eq_zero_iff_of_mono] at hdd

end AlgebraicGeometry.Scheme.Hom
