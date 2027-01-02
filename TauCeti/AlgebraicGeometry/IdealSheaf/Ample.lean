/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.IdealSheaf.FiniteType
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Restriction

/-!
# Closed subschemes from equations in high degrees

For an ample line bundle `L`, view an equation of degree `n` as a map from the dual of
the `n`-th tensor power of `L` to the tensor unit. If every equation vanishing on `V(I)`
also vanishes on `V(J)` in arbitrarily high degrees, then `I ≤ J`, so `V(J)` is a closed
subscheme of `V(I)`. This detects nilpotents and does not require finite-type ideal sheaves.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter TauCeti.AlgebraicGeometry
open MonoidalCategory AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I J : X.IdealSheafData) (L : InvertibleSheaf X)

private theorem le_of_isFiniteType_of_isAmple
    [I.sheaf.IsFiniteType] (hL : (LineBundleClass.mk L).IsAmple)
    (he : ∃ᶠ n in atTop, ∀ s : (TauCeti.tensorPow L n).dual.obj ⟶ 𝟙_ X.Modules,
      (Scheme.Modules.pullback I.subschemeι).map s = 0 →
        (Scheme.Modules.pullback J.subschemeι).map s = 0) : I ≤ J := by
  have hpowers := I.sheaf.eventually_exists_epi_biproduct_tensorPow_dual_of_isAmple L hL
  obtain ⟨n, ⟨k, p, hp⟩, hn⟩ := (hpowers.and_frequently he).exists
  let D := fun _ : Fin k ↦ (TauCeti.tensorPow L n).dual.obj
  rw [← I.imageIdealSheaf_sheafι, ← Scheme.Modules.Hom.imageIdealSheaf_comp_of_epi I.sheafι p,
    Scheme.Modules.Hom.imageIdealSheaf_eq_iSup_of_isColimit (ιF := biproduct.ι D)
      (p ≫ I.sheafι) (biproduct.isColimit D)]
  refine iSup_le fun a ↦ ?_
  let t := biproduct.ι D a ≫ p
  have hs := hn _ ((I.exists_comp_sheafιUnit_eq_iff (t ≫ I.sheafιUnit)).mp ⟨t, rfl⟩)
  obtain ⟨q, hq⟩ := (J.exists_comp_sheafιUnit_eq_iff _).mpr hs
  rw [J.sheafιUnit_def, I.sheafιUnit_def] at hq
  exact Scheme.Modules.Hom.imageIdealSheaf_le_of_factor _ J q
    (hq.trans (Category.assoc (biproduct.ι D a) p I.sheafι))

/-- Inclusion of the kernels of restrictions in arbitrarily high degrees detects ideal inclusion. -/
public theorem le_of_frequently_pullback_map_eq_zero_imp_of_isAmple
    (he : ∃ᶠ n in atTop, ∀ s : (TauCeti.tensorPow L n).dual.obj ⟶ 𝟙_ X.Modules,
      (Scheme.Modules.pullback I.subschemeι).map s = 0 →
        (Scheme.Modules.pullback J.subschemeι).map s = 0)
    (hL : (LineBundleClass.mk L).IsAmple) : I ≤ J := by
  have := hL.compactSpace
  have := hL.quasiSeparatedSpace
  refine I.le_of_forall_isFiniteType_imp_le J fun K hK hKI ↦
    K.le_of_isFiniteType_of_isAmple J L hL ?_
  refine he.mono fun _ hn s hs ↦ hn s ((I.exists_comp_sheafιUnit_eq_iff s).mp ?_)
  obtain ⟨t, rfl⟩ := (K.exists_comp_sheafιUnit_eq_iff s).mpr hs
  exact ⟨t ≫ K.sheafHomOfLE hKI, by rw [Category.assoc, K.sheafHomOfLE_sheafιUnit]⟩

/-- Equal vanishing equations in arbitrarily high degrees determine the ideal sheaf. -/
public theorem eq_of_frequently_pullback_map_eq_zero_iff_of_isAmple
    (he : ∃ᶠ n in atTop, ∀ s : (TauCeti.tensorPow L n).dual.obj ⟶ 𝟙_ X.Modules,
      (Scheme.Modules.pullback I.subschemeι).map s = 0 ↔
        (Scheme.Modules.pullback J.subschemeι).map s = 0)
    (hL : (LineBundleClass.mk L).IsAmple) : I = J := by
  exact le_antisymm
    (I.le_of_frequently_pullback_map_eq_zero_imp_of_isAmple J L (he.mono fun _ h s ↦ (h s).mp) hL)
    (J.le_of_frequently_pullback_map_eq_zero_imp_of_isAmple I L (he.mono fun _ h s ↦ (h s).mpr) hL)

end AlgebraicGeometry.Scheme.IdealSheafData
