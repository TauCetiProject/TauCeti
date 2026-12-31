/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Pairing.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Zero
import TauCeti.AlgebraicGeometry.Modules.Tensor.HomExt

/-!
# The pairing on direct images in degree zero

Identify `R⁰ f_* N` and `R⁰ f_* K` with their ordinary direct images. Then the pairing induced
by `φ : M ⊗ N ⟶ K` is multiplication of sections. More precisely,
`AlgebraicGeometry.Scheme.Hom.higherDirectImagePairing_zero_comp_higherDirectImageZeroIso_hom`
identifies it with the tensor comparison of `f_*` followed by `f_* φ`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {M N K : X.Modules}

/-- **The pairing in degree zero** is multiplication of sections. -/
@[reassoc]
theorem higherDirectImagePairing_zero_comp_higherDirectImageZeroIso_hom (φ : M ⊗ N ⟶ K) :
    f.higherDirectImagePairing 0 φ ≫ f.higherDirectImageZeroIso.hom.app K =
      (pushforward f).obj M ◁ f.higherDirectImageZeroIso.hom.app N ≫
        Functor.LaxMonoidal.μ (pushforward f) M N ≫ (pushforward f).map φ := by
  refine tensor_hom_ext_of_isAffineOpen fun V _ s x ↦ ?_
  have w := (isPullback_morphismRestrict f V).flip.toCommSq
  let j := (f ⁻¹ᵁ V).ι
  let W := (f ∣_ V) ⁻¹ᵁ V.ι ⁻¹ᵁ V
  have hle : W ≤ j ⁻¹ᵁ f ⁻¹ᵁ V := by simp [j]
  -- Transport the transposed base change to ordinary restriction on sections.
  have hz (L : X.Modules) (a : Γ((f.higherDirectImage 0).obj L, V)) :
      ((f ∣_ V).higherDirectImageZeroIso.hom.app ((pullback j).obj L)).app (V.ι ⁻¹ᵁ V)
          (((higherDirectImageBaseChangeTranspose w.w 0).app L).app V a) =
        j.pullbackSectionsLE L (f ⁻¹ᵁ V) W hle
          ((f.higherDirectImageZeroIso.hom.app L).app V a) := by
    have e := Modules.Hom.app_app_eq_of_comp_eq
      (w.higherDirectImageBaseChangeTranspose_zero_app_comp_map_higherDirectImageZeroIso_hom L) a
    rw [pushforward_map_app] at e
    refine e.trans ?_
    rw [pullbackPushforwardAdjunction_homEquiv_app_apply, ← pullbackSectionsLE_self V.ι]
    exact pushforwardBaseChange_app_app_pullbackSectionsLE w L V _ le_rfl _
  have hW : W = ⊤ := by simp [W]
  apply (bijective_pullbackSectionsLE_ι K (f ⁻¹ᵁ V) W hW).1
  let n : Γ(N, f ⁻¹ᵁ V) := (f.higherDirectImageZeroIso.hom.app N).app V x
  let m := j.sectionMulLE (U := f ⁻¹ᵁ V) φ (by simp [j]) s
  rw [Modules.Hom.comp_app_apply, Modules.Hom.comp_app_apply, whiskerLeft_app_tmulRight]
  rw [Modules.Hom.comp_app_apply, pushforward_μ_app_tmulRight, pushforward_map_app]
  refine (hz K _).symm.trans ?_
  have hp := w.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
    0 φ (V := V) (by simp) s x
  refine (congrArg _ hp).trans ?_
  have hn := Modules.Hom.app_app_eq_of_comp_eq
    ((f ∣_ V).higherDirectImageZeroIso.hom.naturality m)
    (((higherDirectImageBaseChangeTranspose w.w 0).app N).app V x)
  rw [pushforward_map_app] at hn
  refine hn.trans ?_
  refine (congrArg (m.app _) (hz N x)).trans ?_
  exact j.sectionMulLE_app_pullbackSectionsLE φ (by simp [j]) W s n

end AlgebraicGeometry.Scheme.Hom
