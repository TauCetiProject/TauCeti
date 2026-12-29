/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Recognition
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# The target of a contraction as a pinching of a residual subscheme

Let a scheme `X` be covered by two closed subschemes `Z = V(I)` and `E = V(J)`, in the sense that
`I ⊓ J = ⊥`, and let `c : X ⟶ Q` be a morphism with `𝒪_Q = c_* 𝒪_X`, for instance a contraction.
Suppose that `c` contracts `E`: its restriction to `E` factors as `e : E ⟶ T` followed by
`g : T ⟶ Q`, where `𝒪_T = e_* 𝒪_E`. The typical case is a proper connected reduced curve `E` over
a field `k` with `H⁰(E, 𝒪_E) = k`, mapped by `c` to a `k`-point `g : Spec k ⟶ Q`.

If moreover `Z ⟶ Q` and `g` are affine, then `Q` is obtained from the residual subscheme `Z` by
pinching it along `Z ∩ E ⟶ T`. Consider the commutative square

```
Z ∩ E ────▶ Z
  │         │
  ▼         ▼
  T ──g───▶ Q
```

The functions on an open `U` of `Q` are the pairs of a function on the inverse image of `U` in `Z`
and a function on the inverse image of `U` in `T` with the same restriction to the inverse image of
`U` in `Z ∩ E`, whether or not `Z ⟶ Q` and `g` are affine
(`AlgebraicGeometry.Scheme.IdealSheafData.isPullback_app_subschemeι_comp`). If they are affine, the
square is a geometric pushout
(`TauCeti.AlgebraicGeometry.isGeometricPushout_subschemeι_comp`), hence a pushout of schemes
(`TauCeti.AlgebraicGeometry.IsGeometricPushout.isPushout`). These statements assume no properness,
finiteness, reducedness or base field.

Two cases matter for curves. The first is that of a rational tail `E`, which meets `Z` in one
reduced rational point. There the pinching does nothing, and no `T` is needed to say so. Suppose
that over the inverse image of every affine open of `Q` restriction of functions from `E` to `Z ∩ E`
is bijective. If `𝒪_Q = c_* 𝒪_X` and `Z ⟶ Q` is affine, then `Z ⟶ Q` is an isomorphism
(`AlgebraicGeometry.Scheme.IdealSheafData.isIso_subschemeι_comp`). If `c` is a contraction, then so
is `Z ⟶ Q`, affine or not (`TauCeti.AlgebraicGeometry.IsContraction.subschemeι_comp`), and by
Zariski's main theorem it is an isomorphism as soon as it is locally quasi-finite
(`TauCeti.AlgebraicGeometry.IsContraction.isIso_subschemeι_comp_of_locallyQuasiFinite`). The
condition on functions holds if `c` is locally constant on `E`, as when it maps each of finitely
many disjoint tails to a point, and global functions on `Z ∩ E` extend uniquely to `E`; the two
criteria in this case are
`AlgebraicGeometry.Scheme.IdealSheafData.isIso_subschemeι_comp_of_isLocallyConstant` and
`IsContraction.isIso_subschemeι_comp_of_locallyQuasiFinite_of_isLocallyConstant`.

The second case is that of a rational bridge: `Z ∩ E` is two reduced rational points and
`T = Spec k`. If `Z ⟶ Q` and `g : Spec k ⟶ Q` are affine, then `Q` is `Z` with these two points
identified.

## References

* [The Stacks Project, Tag 0E3G](https://stacks.math.columbia.edu/tag/0E3G) (contracting rational
  tails) and [Tag 0E3M](https://stacks.math.columbia.edu/tag/0E3M) (contracting rational bridges).
  There the contraction is constructed, as the identity on the residual curve for a tail and as a
  pushout for a bridge. Here a contraction is given, and its target is shown to be that pushout if
  `Z ⟶ Q` and `g` are affine: the statement is for arbitrary schemes and closed subschemes, and it
  is the uniqueness half of the construction.
* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003), 553–585,
  §4.1, p. 565, and Théorème 5.1, p. 568, for pinchings as pushouts of ringed spaces.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Q T : Scheme.{u}} {c : X ⟶ Q} {I J : X.IdealSheafData}

namespace AlgebraicGeometry.Scheme.IdealSheafData

section Pinching

variable {e : J.subscheme ⟶ T} {g : T ⟶ Q}

variable (I) in
/-- If the restriction of `c : X ⟶ Q` to `V(J)` factors as `e : V(J) ⟶ T` followed by
`g : T ⟶ Q`, then the square formed by `V(I ⊔ J) ⟶ V(I)`, the composite `V(I ⊔ J) ⟶ V(J) ⟶ T`,
the restriction of `c` to `V(I)`, and `g` commutes. -/
theorem commSq_inclusion_subschemeι_comp (heg : e ≫ g = J.subschemeι ≫ c) :
    CommSq (inclusion (le_sup_left : I ≤ I ⊔ J)) (inclusion (le_sup_right : J ≤ I ⊔ J) ≫ e)
      (I.subschemeι ≫ c) g :=
  (commSq_inclusion_subschemeι I J).vert_comp ⟨heg.symm⟩

/-- **Functions on the target of a contraction of a closed subscheme.** Let `X` be covered by the
closed subschemes `V(I)` and `V(J)`, that is `I ⊓ J = ⊥`, and let the restriction of `c : X ⟶ Q` to
`V(J)` factor as `e : V(J) ⟶ T` followed by `g : T ⟶ Q`. Let `U` be an open of `Q` over which `c`
and `e` induce isomorphisms of section rings, `Γ(Q, U) ≅ Γ(X, c⁻¹ U)` and
`Γ(T, g⁻¹ U) ≅ Γ(V(J), e⁻¹ g⁻¹ U)`. Then a function on `U` is the same as a function on the
inverse image of `U` in `V(I)` and a function on `g⁻¹ U` with the same restriction to the inverse
image of `U` in `V(I ⊔ J)`. -/
theorem isPullback_app_subschemeι_comp (hIJ : I ⊓ J = ⊥) (heg : e ≫ g = J.subschemeι ≫ c)
    (U : Q.Opens) [IsIso (c.app U)] [IsIso (e.app (g ⁻¹ᵁ U))] :
    IsPullback ((I.subschemeι ≫ c).app U) (g.app U)
      ((inclusion (le_sup_left : I ≤ I ⊔ J)).app ((I.subschemeι ≫ c) ⁻¹ᵁ U))
      ((inclusion (le_sup_right : J ≤ I ⊔ J) ≫ e).appLE (g ⁻¹ᵁ U)
        (inclusion le_sup_left ⁻¹ᵁ (I.subschemeι ≫ c) ⁻¹ᵁ U)
        ((commSq_inclusion_subschemeι_comp I heg).preimage_preimage_eq U).le) := by
  have H : CommSq J.subschemeι e c g := ⟨heg.symm⟩
  -- The horizontal maps of the section square of `H` over `U` are isomorphisms.
  have := e.isIso_appLE (H.preimage_preimage_eq U)
  have hH := IsPullback.of_horiz_isIso ⟨H.app_comp_app_eq_app_comp_appLE U⟩
  -- Paste it with the square of functions on `X = V(I) ∪ V(J)` over `c⁻¹ U`.
  simpa only [Scheme.Hom.comp_app, Scheme.Hom.comp_preimage, Scheme.Hom.appLE_comp_appLE] using
    hH.paste_horiz (isPullback_app_subschemeι_of_inf_eq_bot hIJ (c ⁻¹ᵁ U))

end Pinching

variable (c) in
/-- Let `X` be covered by the closed subschemes `V(I)` and `V(J)`, that is `I ⊓ J = ⊥`, and let
`U` be an open of `Q` over which `c : X ⟶ Q` induces an isomorphism `Γ(Q, U) ≅ Γ(X, c⁻¹ U)`. If
restriction of functions from `V(J)` to `V(I ⊔ J)` is bijective over `c⁻¹ U`, then the restriction
of `c` to `V(I)` induces an isomorphism `Γ(Q, U) ≅ Γ(V(I), V(I) ∩ c⁻¹ U)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_app_subschemeι_comp (hIJ : I ⊓ J = ⊥)
    (U : Q.Opens) [IsIso (c.app U)]
    [IsIso ((inclusion (le_sup_right : J ≤ I ⊔ J)).app (J.subschemeι ⁻¹ᵁ c ⁻¹ᵁ U))] :
    IsIso ((I.subschemeι ≫ c).app U) := by
  simp only [Scheme.Hom.comp_app, Scheme.Hom.comp_preimage]
  exact IsIso.comp_isIso' ‹_› (isIso_app_subschemeι_of_inf_eq_bot hIJ (c ⁻¹ᵁ U))

/-- **The residual subscheme is the target if nothing is pinched.** Let `X` be covered by the
closed subschemes `V(I)` and `V(J)`, that is `I ⊓ J = ⊥`. Suppose that over every affine open `U`
of `Q` the morphism `c : X ⟶ Q` induces an isomorphism `Γ(Q, U) ≅ Γ(X, c⁻¹ U)` and restriction of
functions from `V(J)` to `V(I ⊔ J)` is bijective over `c⁻¹ U`. If the restriction of `c` to `V(I)`
is affine, then it is an isomorphism `V(I) ≅ Q`. -/
theorem isIso_subschemeι_comp (hIJ : I ⊓ J = ⊥) (hc : ∀ U : Q.affineOpens, IsIso (c.app U))
    (h : ∀ U : Q.affineOpens,
      IsIso ((inclusion (le_sup_right : J ≤ I ⊔ J)).app (J.subschemeι ⁻¹ᵁ c ⁻¹ᵁ U)))
    [IsAffineHom (I.subschemeι ≫ c)] : IsIso (I.subschemeι ≫ c) := by
  refine isIso_of_forall_isIso_app_preimage _ (𝟙 Q) fun U ↦ ?_
  have := hc U
  have := h U
  rw [Scheme.Hom.id_preimage]
  exact c.isIso_app_subschemeι_comp hIJ U.val

/-- Let `X` be covered by the closed subschemes `V(I)` and `V(J)`, that is `I ⊓ J = ⊥`, and let
`c : X ⟶ Q` induce an isomorphism `Γ(Q, U) ≅ Γ(X, c⁻¹ U)` over every affine open `U` of `Q`.
Suppose that the restriction of `c` to `V(J)` is locally constant as a map of topological spaces,
and that every global function on `V(I ⊔ J)` extends uniquely to `V(J)`. If the restriction of `c`
to `V(I)` is affine, then it is an isomorphism `V(I) ≅ Q`. -/
theorem isIso_subschemeι_comp_of_isLocallyConstant (hIJ : I ⊓ J = ⊥)
    (hc : ∀ U : Q.affineOpens, IsIso (c.app U)) (hq : IsLocallyConstant (J.subschemeι ≫ c))
    [IsAffineHom (I.subschemeι ≫ c)] [IsIso (inclusion (le_sup_right : J ≤ I ⊔ J)).appTop] :
    IsIso (I.subschemeι ≫ c) :=
  isIso_subschemeι_comp hIJ hc fun U ↦ by
    simpa only [Scheme.Hom.comp_preimage] using
      (inclusion (le_sup_right : J ≤ I ⊔ J)).isIso_app_preimage_of_isLocallyConstant
        (J.subschemeι ≫ c) hq U

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry

open Scheme.IdealSheafData

/-- **The target of a contraction of a closed subscheme is a pinching.** Let `X` be covered by the
closed subschemes `V(I)` and `V(J)`, that is `I ⊓ J = ⊥`, and let the restriction of `c : X ⟶ Q` to
`V(J)` factor as `e : V(J) ⟶ T` followed by `g : T ⟶ Q`. Suppose that over every affine open `U`
of `Q` the morphisms `c` and `e` induce isomorphisms `Γ(Q, U) ≅ Γ(X, c⁻¹ U)` and
`Γ(T, g⁻¹ U) ≅ Γ(V(J), e⁻¹ g⁻¹ U)`, as when `c` and `e` are contractions, and that `V(I) ⟶ Q`
and `g` are affine. Then `Q` is the geometric pushout of `V(I)` and `T` along `V(I ⊔ J)`. -/
theorem isGeometricPushout_subschemeι_comp {e : J.subscheme ⟶ T} {g : T ⟶ Q} (hIJ : I ⊓ J = ⊥)
    (heg : e ≫ g = J.subschemeι ≫ c) (hc : ∀ U : Q.affineOpens, IsIso (c.app U))
    (he : ∀ U : Q.affineOpens, IsIso (e.app (g ⁻¹ᵁ U)))
    [IsAffineHom (I.subschemeι ≫ c)] [IsAffineHom g] :
    IsGeometricPushout (inclusion (le_sup_left : I ≤ I ⊔ J))
      (inclusion (le_sup_right : J ≤ I ⊔ J) ≫ e) (I.subschemeι ≫ c) g :=
  (commSq_inclusion_subschemeι_comp I heg).isGeometricPushout_of_isPullback_affineOpens fun U ↦
    have := hc U
    have := he U
    isPullback_app_subschemeι_comp hIJ heg U

namespace IsContraction

/-- Let `c : X ⟶ Q` be a contraction of a scheme covered by the closed subschemes `V(I)` and
`V(J)`, that is `I ⊓ J = ⊥`. If over the inverse image of every affine open of `Q` restriction of
functions from `V(J)` to `V(I ⊔ J)` is bijective, then the restriction of `c` to `V(I)` is a
contraction. -/
theorem subschemeι_comp [IsContraction c] (hIJ : I ⊓ J = ⊥)
    (h : ∀ U : Q.affineOpens,
      IsIso ((inclusion (le_sup_right : J ≤ I ⊔ J)).app (J.subschemeι ⁻¹ᵁ c ⁻¹ᵁ U))) :
    IsContraction (I.subschemeι ≫ c) where
  isIso_app := by
    refine (I.subschemeι ≫ c).isIso_app_of_isBasis Q.isBasis_range_affineOpens fun U ↦ ?_
    have := h U
    exact c.isIso_app_subschemeι_comp hIJ U.val

/-- **A contraction is an isomorphism on the residual subscheme if nothing is pinched.** Let
`c : X ⟶ Q` be a contraction of a scheme covered by the closed subschemes `V(I)` and `V(J)`, that
is `I ⊓ J = ⊥`, such that over the inverse image of every affine open of `Q` restriction of
functions from `V(J)` to `V(I ⊔ J)` is bijective. If the restriction of `c` to `V(I)` is locally
quasi-finite, then it is an isomorphism `V(I) ≅ Q`. -/
theorem isIso_subschemeι_comp_of_locallyQuasiFinite [IsContraction c]
    [LocallyQuasiFinite (I.subschemeι ≫ c)] (hIJ : I ⊓ J = ⊥)
    (h : ∀ U : Q.affineOpens,
      IsIso ((inclusion (le_sup_right : J ≤ I ⊔ J)).app (J.subschemeι ⁻¹ᵁ c ⁻¹ᵁ U))) :
    IsIso (I.subschemeι ≫ c) :=
  (isContraction_iff_isIso_of_locallyQuasiFinite _).mp (subschemeι_comp hIJ h)

/-- **Contracting tails.** Let `c : X ⟶ Q` be a contraction of a scheme covered by the closed
subschemes `V(I)` and `V(J)`, that is `I ⊓ J = ⊥`. Suppose that the restriction of `c` to `V(J)` is
locally constant as a map of topological spaces, and that every global function on `V(I ⊔ J)`
extends uniquely to `V(J)`, as when `c` maps `V(J)` to one point, `H⁰(V(J), 𝒪) = k` for a field `k`
and `V(I)` meets `V(J)` in one reduced `k`-point. If the restriction of `c` to `V(I)` is locally
quasi-finite, then it is an isomorphism `V(I) ≅ Q`. -/
theorem isIso_subschemeι_comp_of_locallyQuasiFinite_of_isLocallyConstant [IsContraction c]
    [LocallyQuasiFinite (I.subschemeι ≫ c)] (hIJ : I ⊓ J = ⊥)
    (hq : IsLocallyConstant (J.subschemeι ≫ c))
    [IsIso (inclusion (le_sup_right : J ≤ I ⊔ J)).appTop] : IsIso (I.subschemeι ≫ c) :=
  isIso_subschemeι_comp_of_locallyQuasiFinite hIJ fun U ↦ by
    simpa only [Scheme.Hom.comp_preimage] using
      (inclusion (le_sup_right : J ≤ I ⊔ J)).isIso_app_preimage_of_isLocallyConstant
        (J.subschemeι ≫ c) hq U

end IsContraction

end TauCeti.AlgebraicGeometry
