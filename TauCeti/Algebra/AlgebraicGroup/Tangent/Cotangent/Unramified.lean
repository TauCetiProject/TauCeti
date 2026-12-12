/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import Mathlib.RingTheory.Unramified.Basic
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import TauCeti.RingTheory.Kaehler.Section

/-!
# Detecting formal unramifiedness at the identity

For an affine group, vanishing of the conormal at the identity detects formal
unramifiedness over any base ring. Indeed, reduction modulo a square-zero ideal
is a group homomorphism on points. A point in its kernel maps the augmentation
ideal into the square-zero ideal, so it kills the augmentation ideal if that
ideal is idempotent. This proves uniqueness of infinitesimal lifts at every point.
-/

public section

open WithConv

namespace TauCeti.HopfAlgebra

/-- A commutative Hopf algebra is formally unramified over the base ring exactly when the
augmentation ideal modulo its square vanishes. -/
theorem formallyUnramified_iff_subsingleton_cotangentSpace
    (R A : Type*) [CommRing R] [CommRing A] [_root_.HopfAlgebra R A] :
    Algebra.FormallyUnramified R A ↔ Subsingleton (Bialgebra.CotangentSpace R A) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ Algebra.FormallyUnramified.iff_comp_injective.mpr ?_⟩
  intro B _ _ I hI
  let q := Ideal.Quotient.mkₐ R I
  suffices hinj : Function.Injective (AlgHom.mapValue (H := A) q) by
    intro f g he
    apply toConv_injective (hinj (a₁ := toConv f) (a₂ := toConv g) ?_)
    simpa only [AlgHom.mapValue_apply, ofConv_toConv, toConv_injective.eq_iff] using he
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  let J := Bialgebra.AugmentationIdeal R A
  have hJI : J.map g.ofConv ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have he := DFunLike.congr_fun (congrArg ofConv hg) x
    have hxε : Coalgebra.counit (R := R) x = 0 := by
      simpa only [AlgHom.coe_toRingHom, Bialgebra.counitAlgHom_apply] using RingHom.mem_ker.mp hx
    simpa [q, AlgHom.convOne_apply, hxε, Ideal.Quotient.eq_zero_iff_mem] using he
  have hJJ := (Ideal.cotangent_subsingleton_iff J).mp h
  have hz : J.map g.ofConv = ⊥ := by
    apply le_bot_iff.mp
    calc
      J.map g.ofConv = (J * J).map g.ofConv := congrArg _ hJJ.eq.symm
      _ = J.map g.ofConv * J.map g.ofConv := Ideal.map_mul _ _ _
      _ ≤ I * I := mul_le_mul' hJI hJI
      _ = ⊥ := by simpa only [pow_two] using hI
  apply ofConv_injective
  refine AlgHom.ext fun x ↦ (AlgHom.apply_eq_counit_of_augmentation_le_ker g.ofConv ?_ x).trans
    (AlgHom.convOne_apply x).symm
  rw [HopfIdeal.augmentation_toIdeal]
  exact (Ideal.map_eq_bot_iff_le_ker _).mp hz

end TauCeti.HopfAlgebra
