/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Zero
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

/-!
# Degree-zero base change for higher direct images

Under the canonical degree-zero isomorphisms, higher direct image base change agrees
with the ordinary pushforward base change morphism.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

private theorem cohomologyOnZeroEquiv_baseChangeTranspose (w : CommSq g' f' f g)
    (M : X.Modules) (V : Y.Opens) (z : cohomologyOn M 0 (f ⁻¹ᵁ V)) :
    let N := (pullback g').obj M
    let T := (pullbackPushforwardAdjunction g).homEquiv _ _ ((pushforwardBaseChange w).app M)
    N.cohomologyOnZeroEquiv (f' ⁻¹ᵁ g ⁻¹ᵁ V)
      (cohomologyOnRes N 0 (preimage_preimage_eq_of_comp_eq w.w V).le
        (g'.cohomologyOnPullback M 0 (f ⁻¹ᵁ V) z)) =
      T.app V (M.cohomologyOnZeroEquiv (f ⁻¹ᵁ V) z) := by
  dsimp only
  rw [cohomologyOnZeroEquiv_cohomologyOnRes, Scheme.Hom.cohomologyOnZeroEquiv_cohomologyOnPullback]
  let s : Γ((pushforward f).obj M, V) := M.cohomologyOnZeroEquiv (f ⁻¹ᵁ V) z
  refine Eq.trans ?_
    (pullbackPushforwardAdjunction_homEquiv_app_apply g ((pushforwardBaseChange w).app M) V s).symm
  have hle := (preimage_preimage_eq_of_comp_eq w.w V).le
  refine (g'.pullbackSectionsLE_apply M _ _ hle s).symm.trans ?_
  refine (pushforwardBaseChange_app_app_pullbackSectionsLE w M V (g ⁻¹ᵁ V) le_rfl s).symm.trans ?_
  exact congrArg (((pushforwardBaseChange w).app M).app (g ⁻¹ᵁ V))
    (g.pullbackSectionsLE_self ((pushforward f).obj M) V s)

private theorem higherDirectImageBaseChangeTranspose_zero (w : CommSq g' f' f g)
    (M : X.Modules) :
    let N := (pullback g').obj M
    (higherDirectImageBaseChangeTranspose w.w 0).app M ≫
      (pushforward g).map (f'.higherDirectImageZeroIso.hom.app N) =
    f.higherDirectImageZeroIso.hom.app M ≫
      (pullbackPushforwardAdjunction g).homEquiv _ _ ((pushforwardBaseChange w).app M) := by
  intro N
  apply f.higherDirectImagePresheafToSheaf_hom_ext
  intro V x
  let z := (f.higherDirectImagePresheafToPresheafIso M 0).hom.app (op V) x
  have h1 := higherDirectImageBaseChangeTranspose_app_app_presheafToSheaf w.w 0 M V z
  have hz : (f.higherDirectImagePresheafToPresheafIso M 0).inv.app (op V) z = x :=
    Iso.hom_inv_id_app_apply _ _ _
  rw [hz] at h1
  let a : Γ((f.higherDirectImage 0).obj M, V) :=
    ((f.higherDirectImagePresheafToSheaf 0).app M).app (op V) x
  let hle₀ := (preimage_preimage_eq_of_comp_eq w.w V).le
  let t := cohomologyOnRes N 0 hle₀ (g'.cohomologyOnPullback M 0 (f ⁻¹ᵁ V) z)
  let e' := f'.higherDirectImagePresheafToPresheafIso N 0
  let y := e'.inv.app (op (g ⁻¹ᵁ V)) t
  have ht : e'.hom.app (op (g ⁻¹ᵁ V)) y = t := Iso.inv_hom_id_app_apply _ _ _
  have hleft : ((higherDirectImageBaseChangeTranspose w.w 0).app M).app V a =
      ((f'.higherDirectImagePresheafToSheaf 0).app N).app (op (g ⁻¹ᵁ V)) y := h1
  have hl : (f'.higherDirectImageZeroIso.hom.app N).app (g ⁻¹ᵁ V)
      (((higherDirectImageBaseChangeTranspose w.w 0).app M).app V a) =
        N.cohomologyOnZeroEquiv (f' ⁻¹ᵁ g ⁻¹ᵁ V) t := by
    rw [hleft]
    calc
      _ = N.cohomologyOnZeroEquiv (f' ⁻¹ᵁ g ⁻¹ᵁ V) (e'.hom.app (op (g ⁻¹ᵁ V)) y) :=
        f'.higherDirectImageZeroIso_hom_app_presheafToSheaf N (g ⁻¹ᵁ V) y
      _ = _ := congrArg (N.cohomologyOnZeroEquiv _) ht
  have hr : (f.higherDirectImageZeroIso.hom.app M).app V a =
      M.cohomologyOnZeroEquiv (f ⁻¹ᵁ V) z :=
    f.higherDirectImageZeroIso_hom_app_presheafToSheaf M V x
  simp only [Hom.comp_app, pushforward_map_app]
  -- Apply composition on sections explicitly: the pushforward section types are identified
  -- with sections on inverse images during elaboration, so `simp` cannot match the composites.
  exact (ConcreteCategory.comp_apply _ _ a).trans (hl.trans
    ((cohomologyOnZeroEquiv_baseChangeTranspose w M V z).trans
      ((congrArg (fun s ↦ (((pullbackPushforwardAdjunction g).homEquiv _ _
        ((pushforwardBaseChange w).app M)).app V) s) hr).symm.trans
        (ConcreteCategory.comp_apply _ _ a).symm)))

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.CommSq

open TauCeti.AlgebraicGeometry

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- Under the canonical degree-zero isomorphisms, the base change map for higher direct
images is the ordinary pushforward base change map. -/
theorem higherDirectImageBaseChange_zero_app_comp_higherDirectImageZeroIso_hom
    (w : CommSq g' f' f g) (M : X.Modules) :
    (higherDirectImageBaseChange w.w 0).app M ≫
      f'.higherDirectImageZeroIso.hom.app ((pullback g').obj M) =
    (pullback g).map (f.higherDirectImageZeroIso.hom.app M) ≫
      (pushforwardBaseChange w).app M := by
  let adj := pullbackPushforwardAdjunction g
  apply (adj.homEquiv _ _).injective
  have hmate :
      adj.homEquiv _ _ ((higherDirectImageBaseChange w.w 0).app M) =
        (higherDirectImageBaseChangeTranspose w.w 0).app M :=
    homEquiv_higherDirectImageBaseChange_app w.w 0 M
  rw [adj.homEquiv_naturality_right, hmate, adj.homEquiv_naturality_left]
  exact higherDirectImageBaseChangeTranspose_zero w M

end CategoryTheory.CommSq
