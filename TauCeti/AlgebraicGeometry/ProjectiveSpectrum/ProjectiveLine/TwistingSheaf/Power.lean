/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import TauCeti.Data.Fin.Rev

/-!
# Twisting sheaves and coordinate powers

A positive coordinate power pulls the degree-one twist back to the twist of its exponent.
The comparison carries the pulled-back chart generators to the standard generators.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Opposite
open Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "P" => projectiveLine R
local notation "D" i => Proj.basicOpen 𝒜 (coord R i)

noncomputable section

local notation "F" n => coordinatePower R n
local notation "O" d => Proj.twistingSheaf 𝒜 d

private def powerTwistingLocal {n : ℕ} (hn : 0 < n) (i : Fin 2) :
    (O 1).over (D i) ⟶ (((pushforward (F n)).obj (O (n : ℤ))).over (D i)) :=
  Proj.twistingSheaf.chartHom 1 (coord R i) (coord_mem R i) (D i) le_rfl
    (M := (pushforward (F n)).obj (O (n : ℤ)))
    (Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i) (coord_mem R i)
      ((F n) ⁻¹ᵁ (D i)) (coordinatePower_preimage_basicOpen_coord R i hn).le)

private lemma powerTwistingLocal_app {n : ℕ} (hn : 0 < n) (i : Fin 2)
    (V : (P).Opens) (hi : V ≤ D i) (s : Γ(O 1, V)) :
    (powerTwistingLocal R hn i).val.app (op (Over.mk (homOfLE hi))) s =
      (F n).app V ((Proj.twistingSheaf.chartSectionsLinearEquiv 1 (coord R i)
        (coord_mem R i) V hi).symm s) •
        Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i) (coord_mem R i)
          ((F n) ⁻¹ᵁ V) (((F n).preimage_mono hi).trans
            (coordinatePower_preimage_basicOpen_coord R i hn).le) := by
  let T : (P).Modules := (pushforward (F n)).obj (O (n : ℤ))
  let g := Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i) (coord_mem R i)
    ((F n) ⁻¹ᵁ (D i)) (coordinatePower_preimage_basicOpen_coord R i hn).le
  rw [powerTwistingLocal]
  -- The target slice uses the coefficient action induced by the scheme pushforward.
  erw [Proj.twistingSheaf.chartHom_app]
  let a := (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (coord R i)
    (coord_mem R i) V hi).symm s
  -- Use the section restriction of the pushforward before evaluating the restriction on the source.
  change a • (T.val.map (homOfLE hi).op) g = _
  have hmap : T.val.map (homOfLE hi).op g = T.presheaf.map (homOfLE hi).op g := by
    exact (T.val.presheaf_map_apply_coe (homOfLE hi).op g).symm
  rw [hmap]
  refine (TauCeti.AlgebraicGeometry.pushforward_obj_smul (F n) (O (n : ℤ)) a
    (T.presheaf.map (homOfLE hi).op g)).trans ?_
  apply congrArg ((F n).app V a • ·)
  unfold T g
  rw [pushforward_obj_presheaf_map]
  exact Proj.twistingSheaf.res_chartGenerator (n : ℤ) (coord R i) (coord_mem R i)
    ((F n) ⁻¹ᵁ (D i)) (coordinatePower_preimage_basicOpen_coord R i hn).le
    ((TopologicalSpace.Opens.map (F n).base).map (homOfLE hi))

private lemma powerTwistingLocal_compatible_rev {n : ℕ} (hn : 0 < n) (i : Fin 2)
    (V : (P).Opens) (hi : V ≤ D i) (hj : V ≤ D i.rev) (s : Γ(O 1, V)) :
    (powerTwistingLocal R hn i).val.app (op (Over.mk (homOfLE hi))) s =
      (powerTwistingLocal R hn i.rev).val.app (op (Over.mk (homOfLE hj))) s := by
  rw [powerTwistingLocal_app, powerTwistingLocal_app]
  let Ei := Proj.twistingSheaf.chartSectionsLinearEquiv 1 (coord R i) (coord_mem R i) V hi
  let Ej := Proj.twistingSheaf.chartSectionsLinearEquiv 1 (coord R i.rev) (coord_mem R i.rev) V hj
  let aj := Ej.symm s
  let t := (P).presheaf.map (homOfLE hi).op (affineCoordinate R i)
  have ht : Ei (aj * t) = s := by
    calc
      _ = aj • (t • Proj.twistingSheaf.chartGenerator 1 (coord R i) (coord_mem R i) V hi) := by
        rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply, mul_smul]
      _ = Ej aj := by
        rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
        have ht' := chartGenerator_transition R 1 i V hi hj
        norm_num only [Nat.cast_one, pow_one] at ht'
        exact congrArg (aj • ·) ht'.symm
      _ = _ := Ej.apply_symm_apply s
  have hc : Ei.symm s = aj * t := (Ei.symm_apply_eq).mpr ht.symm
  have hi' := ((F n).preimage_mono hi).trans (coordinatePower_preimage_basicOpen_coord R i hn).le
  have hj' := ((F n).preimage_mono hj).trans
    (coordinatePower_preimage_basicOpen_coord R i.rev hn).le
  let gi := Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i) (coord_mem R i)
    ((F n) ⁻¹ᵁ V) hi'
  let gj := Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i.rev) (coord_mem R i.rev)
    ((F n) ⁻¹ᵁ V) hj'
  -- The local maps take values in the same section module over the inverse image of the overlap.
  change (F n).app V (Ei.symm s) • gi = (F n).app V aj • gj
  have htrans : (F n).app V t • gi = gj := by
    have hcoord : (F n).app V t =
        ((P).presheaf.map (homOfLE hi').op (affineCoordinate R i)) ^ n :=
      coordinatePower_app_restrict_affineCoordinate R hn i V hi
    exact (congrArg (· • gi) hcoord).trans
      (chartGenerator_transition R n i ((F n) ⁻¹ᵁ V) hi' hj').symm
  calc
    _ = ((F n).app V aj * (F n).app V t) • gi := by rw [hc, map_mul]
    _ = _ := (mul_smul _ _ _).trans (congrArg ((F n).app V aj • ·) htrans)

private lemma powerTwistingLocal_compatible {n : ℕ} (hn : 0 < n) (i j : Fin 2)
    (V : (P).Opens) (hi : V ≤ D i) (hj : V ≤ D j) (s : Γ(O 1, V)) :
    (powerTwistingLocal R hn i).val.app (op (Over.mk (homOfLE hi))) s =
      (powerTwistingLocal R hn j).val.app (op (Over.mk (homOfLE hj))) s := by
  rcases Fin.fin_two_eq_or_eq_rev i j with h | h
  · subst j
    rfl
  · subst j
    exact powerTwistingLocal_compatible_rev R hn i V hi hj s

private def powerTwistingPushforward {n : ℕ} (hn : 0 < n) :
    (O 1) ⟶ (pushforward (F n)).obj (O (n : ℤ)) :=
  SheafOfModules.glueOfOpenCover (X := (P).toTopCat) (ι := Fin 2)
    (O 1) ((pushforward (F n)).obj (O (n : ℤ))) (fun i ↦ D i)
    (iSup_basicOpen_coord_eq_top R) (powerTwistingLocal R hn)
    (powerTwistingLocal_compatible R hn)

private def powerTwistingHom {n : ℕ} (hn : 0 < n) :
    (pullback (F n)).obj (O 1) ⟶ O (n : ℤ) :=
  ((pullbackPushforwardAdjunction (F n)).homEquiv _ _).symm (powerTwistingPushforward R hn)

private lemma powerTwistingHom_generator {n : ℕ} (hn : 0 < n) (i : Fin 2) :
    (powerTwistingHom R hn).app ((F n) ⁻¹ᵁ (D i))
      ((F n).pullbackSections (O 1) (D i)
        (Proj.twistingSheaf.chartGenerator 1 (coord R i) (coord_mem R i) (D i) le_rfl)) =
      Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i) (coord_mem R i)
        ((F n) ⁻¹ᵁ (D i)) (coordinatePower_preimage_basicOpen_coord R i hn).le := by
  let U := D i
  let g := Proj.twistingSheaf.chartGenerator 1 (coord R i) (coord_mem R i) U le_rfl
  have h := ((pullbackPushforwardAdjunction (F n)).homEquiv_unit _ _
    (powerTwistingHom R hn)).symm.trans
    (Equiv.apply_symm_apply _ (powerTwistingPushforward R hn))
  have h' := congr(Scheme.Modules.Hom.app $h U g)
  rw [Scheme.Modules.Hom.comp_app, pushforward_map_app] at h'
  rw [Scheme.Hom.pullbackSections_apply]
  refine h'.trans ?_
  have hglue := SheafOfModules.glueOfOpenCover_app (X := (P).toTopCat) (ι := Fin 2)
    (O 1) ((pushforward (F n)).obj (O (n : ℤ))) (fun j ↦ D j)
    (iSup_basicOpen_coord_eq_top R) (powerTwistingLocal R hn)
    (powerTwistingLocal_compatible R hn) i U le_rfl g
  refine hglue.trans ?_
  let T := (pushforward (F n)).obj (O (n : ℤ))
  let s := Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i) (coord_mem R i)
    ((F n) ⁻¹ᵁ U) (coordinatePower_preimage_basicOpen_coord R i hn).le
  let V := Over.mk (homOfLE le_rfl : U ⟶ U)
  have hs := Proj.twistingSheaf.chartHom_app_chartGenerator 1 (coord R i) (coord_mem R i)
    U le_rfl (M := T) s V
  have hmap : T.val.map V.hom.op s = s := by
    -- The slice object lies over its whole chart, so its restriction map is the identity.
    change T.val.map (𝟙 (op U)) s = s
    exact (T.val.presheaf_map_apply_coe (𝟙 (op U)) s).symm.trans
      (ConcreteCategory.congr_hom (T.val.presheaf.map_id (op U)) s)
  exact hs.trans hmap

private lemma powerTwistingHom_isIso {n : ℕ} (hn : 0 < n) :
    IsIso (powerTwistingHom R hn) := by
  refine (powerTwistingHom R hn).isIso_of_bijective_app
    (U := fun i : Fin 2 ↦ (F n) ⁻¹ᵁ (D i))
    (fun i ↦ (coordinatePower_preimage_basicOpen_coord R i hn).symm ▸
      Proj.isAffineOpen_basicOpen 𝒜 (coord R i) (coord_mem R i) one_pos)
    (by rw [← Scheme.Hom.preimage_iSup, iSup_basicOpen_coord_eq_top, Scheme.Hom.preimage_top])
    fun i ↦ ?_
  let U := D i
  let V := (F n) ⁻¹ᵁ U
  let e₁ := Proj.twistingSheaf.chartSectionsLinearEquiv 1 (coord R i) (coord_mem R i) U le_rfl
  let e₂ := Proj.twistingSheaf.chartSectionsLinearEquiv (n : ℤ) (coord R i) (coord_mem R i) V
    (coordinatePower_preimage_basicOpen_coord R i hn).le
  have hU := Proj.isAffineOpen_basicOpen 𝒜 (coord R i) (coord_mem R i) one_pos
  have hV : IsAffineOpen V := by
    dsimp only [V, U]
    rw [coordinatePower_preimage_basicOpen_coord R i hn]
    exact hU
  apply (F n).bijective_app_of_pullback_basis _ hU hV e₁ e₂
  unfold e₁ e₂
  rw [Proj.twistingSheaf.chartSectionsLinearEquiv_one,
    Proj.twistingSheaf.chartSectionsLinearEquiv_one]
  exact powerTwistingHom_generator R hn i

/-- For a positive exponent, the chart-normalized comparison of the pullback of
`𝒪(1)` with `𝒪(n)`. -/
def pullbackCoordinatePowerTwistingSheafOneIso {n : ℕ} (hn : 0 < n) :
    (pullback (F n)).obj (O 1) ≅ O (n : ℤ) :=
  have := powerTwistingHom_isIso R hn
  asIso (powerTwistingHom R hn)

/-- The degree-one comparison sends a pulled-back chart generator to the corresponding
generator of `𝒪(n)`. -/
@[simp]
theorem pullbackCoordinatePowerTwistingSheafOneIso_hom_app_generator
    {n : ℕ} (hn : 0 < n) (i : Fin 2) :
    (pullbackCoordinatePowerTwistingSheafOneIso R hn).hom.app ((F n) ⁻¹ᵁ (D i))
      ((F n).pullbackSections (O 1) (D i)
        (Proj.twistingSheaf.chartGenerator 1 (coord R i) (coord_mem R i) (D i) le_rfl)) =
      Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i) (coord_mem R i)
        ((F n) ⁻¹ᵁ (D i)) (coordinatePower_preimage_basicOpen_coord R i hn).le :=
  powerTwistingHom_generator R hn i

end

end TauCeti.AlgebraicGeometry.projectiveLine
