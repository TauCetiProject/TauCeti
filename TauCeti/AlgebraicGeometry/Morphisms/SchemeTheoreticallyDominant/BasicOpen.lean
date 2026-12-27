/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Regular global functions and scheme-theoretically dense basic opens

Let `t` be a global function on a scheme `X`. The open subscheme `X.basicOpen t`, where `t` is
invertible, is scheme-theoretically dense in `X` exactly when `t` is a nonzerodivisor on `X`, that
is, when the restriction of `t` to every open `U` is a nonzerodivisor in `Γ(X, U)`. We use Mathlib's
class `IsSchemeTheoreticallyDominant (X.basicOpen t).ι` to express this condition: it is stable
under flat base change, and it can be checked on an affine open cover.

For such a `t`, divisibility by `t` is a local condition, since quotients by `t` are unique.

## Main results

* `AlgebraicGeometry.Scheme.res_mem_nonZeroDivisors`: if `X.basicOpen t` is scheme-theoretically
  dense, the restrictions of `t` are nonzerodivisors.
* `AlgebraicGeometry.Scheme.isSchemeTheoreticallyDominant_ι_basicOpen`: the converse, from an
  affine open cover.
* `AlgebraicGeometry.Scheme.res_dvd_of_forall_mem`: divisibility by `t` is local.
* `AlgebraicGeometry.Scheme.isSchemeTheoreticallyDominant_ι_basicOpen_of_flat`: the condition is
  stable under pullback along a flat morphism.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- If the open where `t` is invertible is scheme-theoretically dense, then the restriction of `t`
to every open is a nonzerodivisor. -/
theorem res_mem_nonZeroDivisors (t : Γ(X, ⊤))
    [IsSchemeTheoreticallyDominant (X.basicOpen t).ι] (U : X.Opens) :
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t ∈ nonZeroDivisors Γ(X, U) := by
  have hle : (X.basicOpen t).ι ''ᵁ (X.basicOpen t).ι ⁻¹ᵁ U ≤ X.basicOpen t :=
    (Scheme.Hom.image_le_opensRange _ _).trans (X.basicOpen t).opensRange_ι.le
  have h : (X.basicOpen t).ι.app U (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t) =
      X.presheaf.map (homOfLE (hle.trans le_top)).op t := by
    rw [Scheme.Opens.ι_app]
    exact RingHom.congr_fun (X.presheaf_map_homOfLE_comp _ le_top) t
  have ht : IsUnit ((X.basicOpen t).ι.app U (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)) := by
    rw [h]
    exact X.isUnit_res_of_le_basicOpen t hle
  exact mem_nonZeroDivisors_of_injective ((X.basicOpen t).ι.app_injective U) ht.mem_nonZeroDivisors

/-- If the restrictions of `t` to the members of an affine open cover are nonzerodivisors, then the
open where `t` is invertible is scheme-theoretically dense. -/
theorem isSchemeTheoreticallyDominant_ι_basicOpen (t : Γ(X, ⊤)) {ι : Type*}
    (U : ι → X.affineOpens) (hU : ⨆ i, (U i).val = ⊤)
    (h : ∀ i, X.presheaf.map (homOfLE (le_top : (U i).val ≤ ⊤)).op t ∈
      nonZeroDivisors Γ(X, (U i).val)) :
    IsSchemeTheoreticallyDominant (X.basicOpen t).ι := by
  -- The open is the complement of the effective Cartier divisor of zeros of `t`.
  have hI : (IdealSheafData.ofIdealTop (Ideal.span {t})).IsEffectiveCartier := by
    refine (IdealSheafData.isEffectiveCartier_iff _).mpr fun x ↦ ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.ge (Set.mem_univ x))
    exact ⟨U i, hi, _, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors _).mpr (h i), by
      rw [IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]⟩
  have hc : (IdealSheafData.ofIdealTop (Ideal.span {t})).support.compl = X.basicOpen t := by
    refine Opens.ext ?_
    rw [Closeds.coe_compl, IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton, compl_compl]
  rw [← hc]
  exact hI.isSchemeTheoreticallyDominant_support_compl_ι

/-- If `t` is invertible, the open where it is invertible is scheme-theoretically dense. -/
theorem isSchemeTheoreticallyDominant_ι_basicOpen_of_isUnit {t : Γ(X, ⊤)} (ht : IsUnit t) :
    IsSchemeTheoreticallyDominant (X.basicOpen t).ι := by
  have : IsIso (X.basicOpen t).ι := by
    rw [Scheme.basicOpen_of_isUnit _ ht]
    exact X.topIso.isIso_hom
  infer_instance

/-- **Divisibility by a regular function is local.** Let `t` be a global function for which the open
where it is invertible is scheme-theoretically dense. A function on an open `U` which is divisible
by `t` near every point of `U` is divisible by `t`. -/
theorem res_dvd_of_forall_mem (t : Γ(X, ⊤)) [IsSchemeTheoreticallyDominant (X.basicOpen t).ι]
    {U : X.Opens} (f : Γ(X, U))
    (h : ∀ x ∈ U, ∃ (V : X.Opens) (hV : V ≤ U), x ∈ V ∧
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t ∣ X.presheaf.map (homOfLE hV).op f) :
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t ∣ f := by
  choose V hV hxV g hg using fun x : U ↦ h x x.property
  -- The local quotients agree on overlaps, since `t` is a nonzerodivisor there.
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.obj V g := by
    intro x y
    refine (mul_cancel_left_mem_nonZeroDivisors (res_mem_nonZeroDivisors t (V x ⊓ V y))).mp ?_
    have hx := congrArg (X.presheaf.map (homOfLE (inf_le_left : V x ⊓ V y ≤ _)).op) (hg x)
    have hy := congrArg (X.presheaf.map (homOfLE (inf_le_right : V x ⊓ V y ≤ _)).op) (hg y)
    rw [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, X.presheaf_map_homOfLE_comp,
      X.presheaf_map_homOfLE_comp] at hx hy
    exact hx.symm.trans hy
  obtain ⟨q, hq, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x ↦ homOfLE (hV x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV _⟩) g hcompat
  refine ⟨q, X.IsSheaf.section_ext fun x hx ↦ ⟨V ⟨x, hx⟩, hV _, hxV _, ?_⟩⟩
  rw [hg, map_mul, ← RingHom.comp_apply, X.presheaf_map_homOfLE_comp]
  exact congrArg _ (hq ⟨x, hx⟩).symm

/-- **Regular functions pull back along flat morphisms.** If the open where `t` is invertible is
scheme-theoretically dense in `Y` and `f : X ⟶ Y` is flat, then the open where `f^* t` is invertible
is scheme-theoretically dense in `X`. -/
theorem isSchemeTheoreticallyDominant_ι_basicOpen_of_flat (f : X ⟶ Y) [Flat f] (t : Γ(Y, ⊤))
    [IsSchemeTheoreticallyDominant (Y.basicOpen t).ι] :
    IsSchemeTheoreticallyDominant (X.basicOpen (f.appTop t)).ι := by
  rw [← Scheme.preimage_basicOpen_top]
  exact IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict f _)

end AlgebraicGeometry.Scheme
