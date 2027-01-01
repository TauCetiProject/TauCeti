/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Pairing.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Comp
import TauCeti.AlgebraicGeometry.Modules.Tensor.HomExt

/-!
# Base change of the pairing on direct images

The pairing `f_* M ⊗ R^q f_* N ⟶ R^q f_* K` of a pairing `M ⊗ N ⟶ K`
(`AlgebraicGeometry.Scheme.Hom.higherDirectImagePairing`) commutes with the base change maps of
every commutative square of schemes
(`CommSq.pullback_map_higherDirectImagePairing_comp`).
On sections over arbitrary opens, this is
`CommSq.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight_eq_pairing`.

The proof is adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Hom

universe u

namespace CategoryTheory.CommSq

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- Over any open `V`, the transposed base change map sends `s · x` to the pairing of
the pullback of `s` with the image of `x` over `g ⁻¹ᵁ V`. This requires no containment
of the image of `g'` in `f ⁻¹ᵁ V`. -/
lemma higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight_eq_pairing
    (w : CommSq g' f' f g) (q : ℕ) {M N K : X.Modules}
    (φ : M ⊗ N ⟶ K) (V : Y.Opens) (s : Γ(M, f ⁻¹ᵁ V))
    (x : Γ((f.higherDirectImage q).obj N, V)) :
    ((higherDirectImageBaseChangeTranspose w.w q).app K).app V
        ((f.higherDirectImagePairing q φ).app V (tmulRight ((pushforward f).obj M) x s)) =
      (f'.higherDirectImagePairing q (g'.pullbackPairing φ)).app (g ⁻¹ᵁ V)
        (tmulRight ((pushforward f').obj ((pullback g').obj M))
          (((higherDirectImageBaseChangeTranspose w.w q).app N).app V x)
          (g'.pullbackSectionsLE M (f ⁻¹ᵁ V) (f' ⁻¹ᵁ g ⁻¹ᵁ V)
            (preimage_preimage_eq_of_comp_eq w.w V).le s)) := by
  have hV := (preimage_preimage_eq_of_comp_eq w.w V).le
  -- Restrict over the inverse image of V. Only the pasted square has the source containment
  -- needed to evaluate the original pairing by its transpose formula.
  let W := g ⁻¹ᵁ V
  let k' := (f' ⁻¹ᵁ W).ι
  let w₂ : CommSq k' (f' ∣_ W) f' W.ι := (isPullback_morphismRestrict f' W).flip.toCommSq
  let w₁₂ := w₂.horiz_comp w
  let P (L : X.Modules) := ((f' ∣_ W).higherDirectImage q).map ((pullbackComp k' g').hom.app L)
  have hW' : ⊤ ≤ k' ⁻¹ᵁ f' ⁻¹ᵁ W := by simp [k']
  apply (bijective_higherDirectImageBaseChangeTranspose_app_app_morphismRestrict f' W q _ le_rfl).1
  apply Scheme.Modules.Hom.app_injective_of_mono (P K) (W.ι ⁻¹ᵁ W)
  refine (w.higherDirectImageBaseChangeTranspose_horiz_comp_app_app_apply w₂ q K V _).symm.trans ?_
  refine (w₁₂.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
    q φ (V := V) (hW'.trans (k'.preimage_mono hV)) s x).trans ?_
  let s' := g'.pullbackSectionsLE M (f ⁻¹ᵁ V) (f' ⁻¹ᵁ W) hV s
  refine Eq.trans ?_ (congrArg ((P K).app (W.ι ⁻¹ᵁ W))
    (w₂.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
      q (g'.pullbackPairing φ) (V := W) hW' s' _)).symm
  refine (congrArg _
    (w.higherDirectImageBaseChangeTranspose_horiz_comp_app_app_apply w₂ q N V x)).trans ?_
  have e := congrArg ((f' ∣_ W).higherDirectImage q).map
    (sectionMulLE_pullbackSectionsLE_comp g' k' φ hV hW' s)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact (Scheme.Modules.Hom.app_app_eq_of_comp_eq e _).symm

/-- **Base change of the pairing.** The pairing commutes with the base change maps of `f_* M`,
`R^q f_* N` and `R^q f_* K` in every commutative square. -/
@[reassoc]
theorem pullback_map_higherDirectImagePairing_comp (w : CommSq g' f' f g) (q : ℕ)
    {M N K : X.Modules} (φ : M ⊗ N ⟶ K) :
    (pullback g).map (f.higherDirectImagePairing q φ) ≫ (higherDirectImageBaseChange w.w q).app K =
      Functor.OplaxMonoidal.δ (pullback g) _ _ ≫
        ((pushforwardBaseChange w).app M ⊗ₘ (higherDirectImageBaseChange w.w q).app N) ≫
          f'.higherDirectImagePairing q (g'.pullbackPairing φ) := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  refine tensor_hom_ext_of_isAffineOpen fun V _ s x ↦ ?_
  rw [Adjunction.homEquiv_naturality_left]
  dsimp only [Functor.comp_obj]
  rw [Scheme.Modules.Hom.comp_app_apply, homEquiv_higherDirectImageBaseChange_app w.w q K]
  refine
    (w.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight_eq_pairing
      q φ V s x).trans ?_
  rw [pullbackPushforwardAdjunction_homEquiv_app_apply, ← pullbackSectionsLE_self]
  rw [Scheme.Modules.Hom.comp_app_apply, Scheme.Modules.Hom.comp_app_apply,
    δ_app_pullbackSectionsLE_tmulRight, tensorHom_app_tmulRight]
  rw [pushforwardBaseChange_app_app_pullbackSectionsLE,
    higherDirectImageBaseChange_app_app_pullbackSectionsLE]
  simp

end CategoryTheory.CommSq
