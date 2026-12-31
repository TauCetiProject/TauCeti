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
with the ordinary pushforward base change morphism. So one is an isomorphism if and only if the
other is (`CategoryTheory.CommSq.isIso_higherDirectImageBaseChange_zero_app_iff`).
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
  refine Eq.trans ((Eq.trans ?_ (pushforwardBaseChange_app_app_pullbackSections w M V s).symm))
    (pullbackPushforwardAdjunction_homEquiv_app_apply g ((pushforwardBaseChange w).app M) V s).symm
  -- Sections of `pushforward f M` on `V` are definitionally sections of `M` on `f ⁻¹ᵁ V`.
  -- The two section arguments therefore agree by unfolding pushforward, with no transport by
  -- a propositional equality of types for `rw` to use.
  congr 2

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.CommSq

open TauCeti.AlgebraicGeometry

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- In degree zero, the transposed base change of higher direct images is that of direct images. -/
@[reassoc]
theorem higherDirectImageBaseChangeTranspose_zero_app_comp_map_higherDirectImageZeroIso_hom
    (w : CommSq g' f' f g) (M : X.Modules) :
    (higherDirectImageBaseChangeTranspose w.w 0).app M ≫
        (pushforward g).map (f'.higherDirectImageZeroIso.hom.app ((pullback g').obj M)) =
      f.higherDirectImageZeroIso.hom.app M ≫
        (pullbackPushforwardAdjunction g).homEquiv _ _ ((pushforwardBaseChange w).app M) := by
  let N := (pullback g').obj M
  apply f.higherDirectImagePresheafToSheaf_hom_ext
  ext W x
  let V : Y.Opens := W.unop
  let z := (f.higherDirectImagePresheafToPresheafIso M 0).hom.app (Opposite.op V) x
  have h1 := higherDirectImageBaseChangeTranspose_app_app_presheafToSheaf w.w 0 M V z
  have hz : (f.higherDirectImagePresheafToPresheafIso M 0).inv.app (Opposite.op V) z = x :=
    Iso.hom_inv_id_app_apply _ _ _
  rw [hz] at h1
  let a : Γ((f.higherDirectImage 0).obj M, V) :=
    ((f.higherDirectImagePresheafToSheaf 0).app M).app (Opposite.op V) x
  let hle₀ := (preimage_preimage_eq_of_comp_eq w.w V).le
  let t := cohomologyOnRes N 0 hle₀ (g'.cohomologyOnPullback M 0 (f ⁻¹ᵁ V) z)
  let e' := f'.higherDirectImagePresheafToPresheafIso N 0
  let y := e'.inv.app (Opposite.op (g ⁻¹ᵁ V)) t
  have ht : e'.hom.app (Opposite.op (g ⁻¹ᵁ V)) y = t := Iso.inv_hom_id_app_apply _ _ _
  have hleft : ((higherDirectImageBaseChangeTranspose w.w 0).app M).app V a =
      ((f'.higherDirectImagePresheafToSheaf 0).app N).app (Opposite.op (g ⁻¹ᵁ V)) y := h1
  have hl : (f'.higherDirectImageZeroIso.hom.app N).app (g ⁻¹ᵁ V)
      (((higherDirectImageBaseChangeTranspose w.w 0).app M).app V a) =
        N.cohomologyOnZeroEquiv (f' ⁻¹ᵁ g ⁻¹ᵁ V) t := by
    rw [hleft]
    calc
      _ = N.cohomologyOnZeroEquiv (f' ⁻¹ᵁ g ⁻¹ᵁ V) (e'.hom.app (Opposite.op (g ⁻¹ᵁ V)) y) :=
        f'.higherDirectImageZeroIso_hom_app_presheafToSheaf N (g ⁻¹ᵁ V) y
      _ = _ := congrArg (N.cohomologyOnZeroEquiv _) ht
  have hr : (f.higherDirectImageZeroIso.hom.app M).app V a =
      M.cohomologyOnZeroEquiv (f ⁻¹ᵁ V) z :=
    f.higherDirectImageZeroIso_hom_app_presheafToSheaf M V x
  -- The goal evaluates presheaf maps after restriction of scalars along the identity.
  -- Expose the two module composites on the section `a` so the evaluation lemmas match.
  change ((higherDirectImageBaseChangeTranspose w.w 0).app M ≫
      (pushforward g).map (f'.higherDirectImageZeroIso.hom.app N)).app V a =
    (f.higherDirectImageZeroIso.hom.app M ≫
      (pullbackPushforwardAdjunction g).homEquiv _ _ ((pushforwardBaseChange w).app M)).app V a
  rw [Scheme.Modules.Hom.comp_app_apply, Scheme.Modules.Hom.comp_app_apply, pushforward_map_app]
  exact hl.trans ((cohomologyOnZeroEquiv_baseChangeTranspose w M V z).trans
    (congrArg (fun s ↦ (((pullbackPushforwardAdjunction g).homEquiv _ _
      ((pushforwardBaseChange w).app M)).app V) s) hr).symm)

/-- Under the canonical degree-zero isomorphisms, the base change map for higher direct
images is the ordinary pushforward base change map. -/
@[reassoc]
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
  exact w.higherDirectImageBaseChangeTranspose_zero_app_comp_map_higherDirectImageZeroIso_hom M

/-- For a commutative square, the base change map `g^* R⁰ f_* M ⟶ R⁰ f'_* g'^* M` is an isomorphism
if and only if the base change map `g^* f_* M ⟶ f'_* g'^* M` of the pushforward is. -/
theorem isIso_higherDirectImageBaseChange_zero_app_iff (w : CommSq g' f' f g) (M : X.Modules) :
    IsIso ((higherDirectImageBaseChange w.w 0).app M) ↔
      IsIso ((pushforwardBaseChange w).app M) := by
  rw [← isIso_comp_right_iff _ (f'.higherDirectImageZeroIso.hom.app _),
    w.higherDirectImageBaseChange_zero_app_comp_higherDirectImageZeroIso_hom, isIso_comp_left_iff]

end CategoryTheory.CommSq
