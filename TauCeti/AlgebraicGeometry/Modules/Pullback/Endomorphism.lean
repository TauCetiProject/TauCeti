/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Sheaves of modules with a map from their pullback along an endomorphism

Let `g : P ⟶ X` be a morphism of schemes and `φ : P ⟶ P` an endomorphism of `P` over `X`, that is,
`φ ≫ g = g`. For a sheaf of modules `J` on `X` there is a canonical isomorphism `φ^* g^* J ≅ g^* J`.
A sheaf of modules `M` on `P` with a morphism `ψ : φ^* M ⟶ M` has an induced endomorphism of
`g_* M`: it sends a section `s` of `M` over `g⁻¹ U` to `ψ (φ^* s)`. This endomorphism is linear over
the functions on `X`, since `φ` fixes them. A morphism `β : g^* J ⟶ M` is compatible with the
canonical isomorphism and `ψ` exactly when the image of its transpose `J ⟶ g_* M` consists of
sections fixed by the endomorphism. So the subsheaf of fixed sections is the natural candidate for a
descent of `(M, ψ)` to `X`.

This is applied to the partial Frobenius of `X × Spec Ω` in
`TauCeti.AlgebraicGeometry.Frobenius.Partial.Modules`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackPullbackIso`: the canonical isomorphism
  `φ^* g^* J ≅ g^* J`.
* `AlgebraicGeometry.Scheme.Modules.pushforwardEnd`: the endomorphism of `g_* M` induced by
  `ψ : φ^* M ⟶ M`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pushforwardEnd_app_apply`: the endomorphism sends a section `s`
  to `ψ (φ^* s)`.
* `AlgebraicGeometry.Scheme.Modules.homEquiv_comp_pushforwardEnd_eq_self_iff`: a morphism
  `g^* J ⟶ M` is compatible with the maps from the pullbacks along `φ` if and only if its transpose
  is fixed by the endomorphism.
-/

public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X P : Scheme.{u}} {φ : P ⟶ P} {g : P ⟶ X} (h : φ ≫ g = g)

/-- For an endomorphism `φ` of `P` over `X`, the pullback `g^* J` of a sheaf of modules on `X` is
canonically isomorphic to its pullback along `φ`. -/
def pullbackPullbackIso (J : X.Modules) :
    (pullback φ).obj ((pullback g).obj J) ≅ (pullback g).obj J :=
  (pullbackComp φ g ≪≫ pullbackCongr h).app J

/-- The canonical isomorphism `φ^* g^* J ≅ g^* J` is the composition comparison of pullbacks,
followed by the comparison for the equality `φ ≫ g = g`. -/
theorem pullbackPullbackIso_hom (J : X.Modules) :
    (pullbackPullbackIso h J).hom = (pullbackComp φ g).hom.app J ≫ (pullbackCongr h).hom.app J :=
  (rfl)

/-- The canonical isomorphism `φ^* g^* J ≅ g^* J` is natural in `J`. -/
@[reassoc]
theorem pullbackPullbackIso_hom_naturality {J J' : X.Modules} (f : J ⟶ J') :
    (pullback φ).map ((pullback g).map f) ≫ (pullbackPullbackIso h J').hom =
      (pullbackPullbackIso h J).hom ≫ (pullback g).map f :=
  (pullbackComp φ g ≪≫ pullbackCongr h).hom.naturality f

/-- The canonical isomorphism `φ^* g^* J ≅ g^* J` sends the iterated pullback of a section of `J` to
its pullback along `g`. -/
@[simp]
theorem pullbackPullbackIso_hom_app_pullbackSectionsLE (J : X.Modules) (U : X.Opens)
    (e : g ⁻¹ᵁ U ≤ φ ⁻¹ᵁ g ⁻¹ᵁ U) (t : Γ(J, U)) :
    (pullbackPullbackIso h J).hom.app (g ⁻¹ᵁ U)
        (φ.pullbackSectionsLE _ (g ⁻¹ᵁ U) (g ⁻¹ᵁ U) e (g.pullbackSections J U t)) =
      g.pullbackSections J U t := by
  rw [pullbackPullbackIso_hom, Hom.comp_app, ConcreteCategory.comp_apply,
    ← g.pullbackSectionsLE_self J U t, g.pullbackSectionsLE_comp_hom, Hom.pullbackSectionsLE_congr]

variable {M : P.Modules} (ψ : (pullback φ).obj M ⟶ M)

/-- On the pullback of a section `t` of `J`, the composite `g^* J ≅ φ^* g^* J ⟶ φ^* M ⟶ M` is
`ψ (φ^* (β (g^* t)))`. -/
theorem pullbackPullbackIso_inv_comp_map_comp_app_pullbackSections {J : X.Modules}
    (β : (pullback g).obj J ⟶ M) (U : X.Opens) (e : g ⁻¹ᵁ U ≤ φ ⁻¹ᵁ g ⁻¹ᵁ U) (t : Γ(J, U)) :
    ((pullbackPullbackIso h J).inv ≫ (pullback φ).map β ≫ ψ).app (g ⁻¹ᵁ U)
        (g.pullbackSections J U t) =
      ψ.app (g ⁻¹ᵁ U) (φ.pullbackSectionsLE M (g ⁻¹ᵁ U) (g ⁻¹ᵁ U) e
        (β.app (g ⁻¹ᵁ U) (g.pullbackSections J U t))) := by
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← φ.pullbackSectionsLE_naturality]
  nth_rw 1 [← pullbackPullbackIso_hom_app_pullbackSectionsLE h J U e t]
  rw [Iso.modules_hom_inv_id_app_apply]

/-- The endomorphism of `g_* M` induced by a morphism `ψ : φ^* M ⟶ M`, for an endomorphism `φ` of
`P` over `X`. It sends a section `s` to `ψ (φ^* s)`, by `pushforwardEnd_app_apply`. -/
def pushforwardEnd : (pushforward g).obj M ⟶ (pushforward g).obj M :=
  (pullbackPushforwardAdjunction g).homEquiv _ _ ((pullbackPullbackIso h _).inv ≫
    (pullback φ).map ((pullbackPushforwardAdjunction g).counit.app M) ≫ ψ)

/-- The endomorphism of `g_* M` induced by `ψ : φ^* M ⟶ M` sends a section `s` of `M` over `g⁻¹ U`
to `ψ (φ^* s)`. -/
theorem pushforwardEnd_app_apply (U : X.Opens) (e : g ⁻¹ᵁ U ≤ φ ⁻¹ᵁ g ⁻¹ᵁ U)
    (s : Γ((pushforward g).obj M, U)) :
    (pushforwardEnd h ψ).app U s =
      ψ.app (g ⁻¹ᵁ U) (φ.pullbackSectionsLE M (g ⁻¹ᵁ U) (g ⁻¹ᵁ U) e s) := by
  -- The counit sends the pullback of `s` along `g` back to `s`.
  have hs : ((pullbackPushforwardAdjunction g).counit.app M).app (g ⁻¹ᵁ U)
      (g.pullbackSections ((pushforward g).obj M) U s) = s := by
    rw [← g.pullbackSectionsLE_self]
    exact (pullbackPushforwardAdjunction_counit_app_app_pullbackSectionsLE g M U _ le_rfl s).trans
      congr($(M.presheaf.map_id _) s)
  rw [pushforwardEnd, pullbackPushforwardAdjunction_homEquiv_app_apply,
    pullbackPullbackIso_inv_comp_map_comp_app_pullbackSections h ψ _ U e]
  exact congr(ψ.app _ (φ.pullbackSectionsLE M _ _ e $hs))

/-- The transpose of a morphism `β : g^* J ⟶ M`, followed by the endomorphism of `g_* M`, is the
transpose of `g^* J ≅ φ^* g^* J ⟶ φ^* M ⟶ M`. -/
theorem homEquiv_comp_pushforwardEnd {J : X.Modules} (β : (pullback g).obj J ⟶ M) :
    (pullbackPushforwardAdjunction g).homEquiv J M β ≫ pushforwardEnd h ψ =
      (pullbackPushforwardAdjunction g).homEquiv J M
        ((pullbackPullbackIso h J).inv ≫ (pullback φ).map β ≫ ψ) := by
  refine hom_ext _ _ fun U ↦ ?_
  ext t
  have e : g ⁻¹ᵁ U ≤ φ ⁻¹ᵁ g ⁻¹ᵁ U := by rw [← Hom.comp_preimage, h]
  rw [Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg _ (pullbackPushforwardAdjunction_homEquiv_app_apply g β U t)).trans ?_
  rw [pullbackPushforwardAdjunction_homEquiv_app_apply,
    pullbackPullbackIso_inv_comp_map_comp_app_pullbackSections h ψ β U e]
  exact pushforwardEnd_app_apply h ψ U e _

/-- A morphism `β : g^* J ⟶ M` is compatible with the canonical isomorphism `φ^* g^* J ≅ g^* J` and
with `ψ : φ^* M ⟶ M` if and only if its transpose `J ⟶ g_* M` is fixed by the endomorphism of
`g_* M` induced by `ψ`. -/
theorem homEquiv_comp_pushforwardEnd_eq_self_iff {J : X.Modules} (β : (pullback g).obj J ⟶ M) :
    (pullbackPushforwardAdjunction g).homEquiv J M β ≫ pushforwardEnd h ψ =
        (pullbackPushforwardAdjunction g).homEquiv J M β ↔
      (pullback φ).map β ≫ ψ = (pullbackPullbackIso h J).hom ≫ β := by
  rw [homEquiv_comp_pushforwardEnd, Equiv.apply_eq_iff_eq, Iso.inv_comp_eq]

end AlgebraicGeometry.Scheme.Modules
