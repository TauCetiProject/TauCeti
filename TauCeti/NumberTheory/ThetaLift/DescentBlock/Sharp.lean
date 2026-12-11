/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.DescentBlock.Basic
public import TauCeti.NumberTheory.ThetaLift.SharpData.Matrix

/-!
# Sharpness of the descent block datum

Regard the per-place descent block datum as a function on matrices over the product
of the chosen and twist coefficient rings. The top block decodes its support into the
kernel of projection to the chosen places. Sharpness makes the sharp matrix coefficient
formula applicable to this datum.

This is the finite algebraic part of `New.DescentPair.isSharpFn_blockFn`
in [grh-lean, `New/Determinant/Norms/AdjointThetaLift.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Norms/AdjointThetaLift.lean
-/

public section

open Matrix

namespace TauCeti.ThetaLift

variable {ι κ C T : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype T]
  {K : C → Type*} {L : T → Type*} [∀ c, CommRing (K c)] [∀ w, CommRing (L w)]

/-- The descent block datum is sharp for the kernel of projection to the chosen places.
The decoder takes the top block, and right translation acts by the product of the twist
characters of the determinants. -/
theorem isSharpMatrixFn_descentBlockDatum (χ : ∀ w, MulChar (L w) ℂ) :
    IsSharpMatrixFn (GeneralLinearGroup.map (RingHom.fst (∀ c, K c) (∀ w, L w))).ker
      (∏ w, (χ w).toUnitHom.comp (GeneralLinearGroup.det.comp
        (GeneralLinearGroup.map ((Pi.evalRingHom L w).comp (RingHom.snd _ _)))))
      (fromCols 1 0 : Matrix ι (ι ⊕ κ) ((∀ c, K c) × (∀ w, L w)))
      (fun x ↦ descentBlockDatum χ
        (fun c ↦ x.map ((Pi.evalRingHom K c).comp (RingHom.fst _ _)))
        (fun w ↦ x.map ((Pi.evalRingHom L w).comp (RingHom.snd _ _)))) := by
  classical
  let pK := RingHom.fst (∀ c, K c) (∀ w, L w)
  rw [isSharpMatrixFn_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine Function.ne_iff.mpr ⟨fromRows 1 0, (descentBlockDatum_ne_zero_iff χ _ _).mpr ?_⟩
    simp only [fromRows_map, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_zero _ (map_zero _), toRows₁_fromRows, isUnit_one, implies_true, and_self]
  · intro g hg x
    have hgK : (g : Matrix ι ι _).map pK = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.mp hg)
    have hK : (x * (g : Matrix ι ι _)).map pK = x.map pK := by
      rw [Matrix.map_mul, hgK, Matrix.mul_one]
    have hK' (c : C) : (x * (g : Matrix ι ι _)).map ((Pi.evalRingHom K c).comp pK) =
        x.map ((Pi.evalRingHom K c).comp pK) := by
      simpa only [Matrix.map_map, RingHom.coe_comp] using
        congrArg (fun y : Matrix (ι ⊕ κ) ι _ ↦ y.map (Pi.evalRingHom K c)) hK
    dsimp only [pK] at hK'
    simp only [hK', MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Units.coe_prod,
      MulChar.coe_toUnitHom, GeneralLinearGroup.val_det_apply]
    let Y (w : T) := x.map ((Pi.evalRingHom L w).comp (RingHom.snd _ _))
    let a (w : T) := (GeneralLinearGroup.map ((Pi.evalRingHom L w).comp (RingHom.snd _ _)) g).val
    have ha (w : T) : a w = g.val.map ((Pi.evalRingHom L w).comp (RingHom.snd _ _)) := by
      ext i j
      exact GeneralLinearGroup.map_apply _ _ _ _
    simpa only [pK, Y, ← ha, Pi.one_apply, inv_one, Units.val_one, Subgroup.coe_one, Matrix.one_mul,
      Matrix.mul_one, map_one, mul_one, Matrix.map_mul] using
      descentBlockDatum_inv_mul_mul χ (fun c ↦ x.map ((Pi.evalRingHom K c).comp pK)) Y
        1 1 (by intro c; simp) a 1
  · intro x hx
    obtain ⟨hK, hL⟩ := (descentBlockDatum_ne_zero_iff χ _ _).mp hx
    have htop : x.toRows₁.map pK = 1 := by
      apply Matrix.piRingEquiv.injective
      rw [map_one]
      funext c
      have hc := (congrArg Matrix.toRows₁ (hK c)).trans (toRows₁_fromRows _ _)
      exact hc
    have hu : IsUnit x.toRows₁ := by
      rw [← isUnit_map_iff (Matrix.prodRingEquiv ι (∀ c, K c) (∀ w, L w)), Prod.isUnit_iff]
      have hunit : IsUnit (x.toRows₁.map pK) := htop.symm ▸ isUnit_one
      refine ⟨hunit, ?_⟩
      rw [← isUnit_map_iff Matrix.piRingEquiv, Pi.isUnit_iff]
      exact hL
    obtain ⟨g, hg⟩ := hu
    refine ⟨g, MonoidHom.mem_ker.mpr (Units.ext ?_), ?_⟩
    · have h : (g : Matrix ι ι _).map pK = 1 := hg.symm ▸ htop
      exact h
    · rw [← fromRows_toRows x, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
        hg]

end TauCeti.ThetaLift
