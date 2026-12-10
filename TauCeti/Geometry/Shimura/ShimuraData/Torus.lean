/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
public import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
public import TauCeti.Geometry.Shimura.ShimuraData.Pure

/-!
# Pure Shimura data for tori

Every algebraic map from the Deligne torus to the real extension of a rational torus
defines a pure Shimura datum. Its marked class consists of exactly that map. The adjoint
action is trivial and the center quotient is the trivial group, so the Cartan and rational
nontriviality conditions are automatic.
-/

public section

open CategoryTheory TensorProduct
open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.PureDatum

noncomputable section

variable (T : TorusCommHopfAlgCat ℚ)
  (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- The pure Shimura datum of a rational torus and an algebraic Deligne torus homomorphism. -/
-- The underlying point homomorphisms have the given torus as their target.
@[expose, simps! G X]
def ofTorus : PureDatum := by
  let _ := torusCommHopfAlgProperty.isCocomm ℚ T.obj T.property
  let r := T.property.reductive
  let A := r.centerQuotient.obj
  have hker : CommHopfAlgCat.kernelHopfIdeal r.centerQuotientι = ⊥ :=
    r.kernelHopfIdeal_centerQuotientι_eq.trans
      ((CommHopfAlgCat.centerDefiningIdeal_eq_bot_iff_isCocomm T.obj.obj).mpr inferInstance)
  have hA : HopfIdeal.augmentation ℚ A = ⊥ :=
    (TauCeti.CommHopfAlgCat.eq_augmentation_of_kernelHopfIdeal_le_map r.centerQuotientι
      r.faithfullyFlat_centerQuotientι (J := ⊥) (hker ▸ bot_le)).symm
  have hR : HopfIdeal.augmentation ℝ (CommHopfAlgCat.baseChange (K := ℝ) A) = ⊥ := by
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_augmentation, hA,
      CommHopfAlgCat.baseChangeHopfIdeal_bot]
  have unique {B : Type} [CommRing B] [Algebra ℝ B]
      (p q : CommHopfAlgCat.baseChange (K := ℝ) A →ₐ[ℝ] B) : p = q := by
    have kills (f : CommHopfAlgCat.baseChange (K := ℝ) A →ₐ[ℝ] B) :
        (HopfIdeal.augmentation ℝ (CommHopfAlgCat.baseChange (K := ℝ) A)).toIdeal ≤
          RingHom.ker f := by
      rw [hR, HopfIdeal.bot_toIdeal]
      exact bot_le
    ext x
    exact (p.apply_eq_counit_of_augmentation_le_ker (kills p) x).trans
      (q.apply_eq_counit_of_augmentation_le_ker (kills q) x).symm
  refine ofHom ⟨T.obj, r⟩ h (DeligneTorus.hasShimuraAdjointHodgeTypes_of_isCocomm h) ?_ ?_
  · rw [DeligneTorus.IsCartanInvolutionAtI.iff_innerConjugationIso]
    have hp (p : HopfAlgebra.points (H := CommHopfAlgCat.baseChange (K := ℝ) A)
        (CommAlgCat.of ℝ ℝ)) : p = 1 :=
      WithConv.ofConv_injective (unique _ _)
    rw [hp ((CommHopfAlgCat.baseChangeMap r.centerQuotientι ≫ h).mapPointsFunctor.app
      (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint),
      CommHopfAlgCat.innerConjugationIso_one, isCartanInvolution_iff_isCompact]
    exact ⟨by simp, Set.Subsingleton.isCompact (fun _ _ _ _ ↦ unique _ _)⟩
  · constructor
    intro Q f hf hQ
    exfalso
    apply hQ
    have hkerf : CommHopfAlgCat.kernelHopfIdeal f = ⊥ :=
      bot_unique (hA ▸ HopfIdeal.le_augmentation ℚ A (CommHopfAlgCat.kernelHopfIdeal f))
    exact (TauCeti.CommHopfAlgCat.eq_augmentation_of_kernelHopfIdeal_le_map f hf
      (J := ⊥) (hkerf ▸ bot_le)).symm

/-- The pure Shimura datum of a torus has a single point. -/
theorem subsingleton_point_ofTorus : Subsingleton (ofTorus T h).Point := by
  let _ := torusCommHopfAlgProperty.isCocomm ℚ T.obj T.property
  exact ShimuraData.ConjugacyClass.subsingleton_orbit (ShimuraData.ConjugacyClass.ofHom h)

/-- The unique point of the torus datum is its defining homomorphism. -/
@[simp]
theorem coe_point_ofTorus (x : (ofTorus T h).Point) : x.val = h := by
  let y : (ofTorus T h).Point := ⟨h, ShimuraData.ConjugacyClass.mem_orbit_iff.mpr rfl⟩
  exact congrArg Subtype.val ((subsingleton_point_ofTorus T h).elim x y)

end

end TauCeti.Shimura.PureDatum
