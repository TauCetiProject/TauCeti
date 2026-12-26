/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Integral.Normal
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Modifications of normal integral schemes are contractions

Let `Y` be a normal integral scheme and `f : X ⟶ Y` a modification, a proper morphism which is an
isomorphism over a dense open of `Y` with dense preimage, from a reduced scheme `X`. Then
`𝒪_Y ≅ f_* 𝒪_X`: the map `Γ(Y, U) → Γ(X, f ⁻¹ U)` is bijective for every open `U` of `Y`, so `f`
is a contraction (`TauCeti.AlgebraicGeometry.IsModification.isContraction`). This is the form of
Zariski's main theorem used in the resolution of singularities of surfaces: a normal scheme is not
changed by modifications, and so its structure sheaf is the direct image of the structure sheaf of
any modification.

The source `X` is birational to `Y`, hence irreducible, and so integral since it is reduced. Over a
nonempty affine open `V` of `Y`, the ring map `Γ(Y, V) → Γ(X, f ⁻¹ V)` is integral since `f` is
universally closed, and it becomes an isomorphism over a nonempty basic open of `V` over which `f`
is an isomorphism. So `Γ(X, f ⁻¹ V)` is an integral extension of the integrally closed domain
`Γ(Y, V)` inside its fraction field, the function field of `Y`, hence equal to it
(`AlgebraicGeometry.Scheme.Hom.bijective_app_of_universallyClosed_of_isIso_app`). The affine opens
form a basis of `Y`, so the same holds over every open.

Reducedness of the source cannot be dropped: over `Y = Spec k[t]`, the finite morphism from
`Spec k[t, e] ⧸ (e², t e)` is an isomorphism over `D(t)`, whose preimage is dense, but `e` is a
global function of the source that does not come from `Y`.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.isContraction`: a modification with reduced source of
  a normal integral scheme is a contraction.

## References

* [Stacks Project, Lemma 29.54.8](https://stacks.math.columbia.edu/tag/0AB1), the case of a finite
  modification.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, proof of Corollary III.11.4.
-/

public section

open CategoryTheory MorphismProperty AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsModification

universe u

variable {X Y : Scheme.{u}}

/-- **A modification of a normal integral scheme is a contraction** (Zariski's main theorem). If
`Y` is a normal integral scheme, `X` is reduced and `f : X ⟶ Y` is a modification, then the map
`Γ(Y, U) → Γ(X, f ⁻¹ U)` is an isomorphism for every open `U` of `Y`, so `𝒪_Y ≅ f_* 𝒪_X`. -/
theorem isContraction [IsReduced X] [IsIntegral Y] [IsNormalScheme Y] (f : X ⟶ Y)
    [IsModification f] : IsContraction f where
  isIso_app U := by
    have := (birational f).irreducibleSpace
    have := isIntegral_of_irreducibleSpace_of_isReduced X
    obtain ⟨W, hW, -, hfW⟩ := exists_isIso_morphismRestrict (f := f)
    refine f.isIso_app_of_isBasis (B := fun V : Y.affineOpens ↦ (V : Y.Opens))
      (by simpa using Y.isBasis_affineOpens) (fun ⟨V, hV⟩ ↦ ?_) U
    rw [ConcreteCategory.isIso_iff_bijective]
    obtain hVe | hVne := (V : Set Y).eq_empty_or_nonempty
    · -- Over the empty open both rings of sections are zero.
      have hV' : V = ⊥ := SetLike.ext' hVe
      have : Subsingleton Γ(Y, V) := CommRingCat.subsingleton_of_isTerminal
        (Y.sheaf.isTerminalOfEqEmpty hV')
      have : Subsingleton Γ(X, f ⁻¹ᵁ V) := CommRingCat.subsingleton_of_isTerminal
        (X.sheaf.isTerminalOfEqEmpty (by rw [hV']; rfl))
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    -- A nonempty basic open `D(g)` of `V` inside `W`, over which `f` is an isomorphism.
    obtain ⟨y, hyV, hyW⟩ := hW.inter_open_nonempty V V.isOpen hVne
    obtain ⟨g, hgW, hyg⟩ := hV.exists_basicOpen_le (V := W) ⟨y, hyW⟩ hyV
    have : IsIso (f ∣_ Y.basicOpen g) :=
      IsZariskiLocalAtTarget.restrict_of_le (isomorphisms Scheme) hfW hgW
    have : IsIso (f.app (Y.basicOpen g)) := by
      have hT : IsIso (f ∣_ Y.basicOpen g).appTop :=
        inferInstanceAs (IsIso ((f ∣_ Y.basicOpen g).app ⊤))
      -- Transport along `D(g).ι ''ᵁ ⊤ = D(g)`, which changes the type of `f.app`.
      rw [Scheme.Hom.appTop, morphismRestrict_app'] at hT
      rw [Scheme.Hom.app_eq_appLE]
      exact (f.appLE_congr _ (Y.basicOpen g).ι_image_top
        ((image_morphismRestrict_preimage _ _ _).trans
          (congrArg _ (Y.basicOpen g).ι_image_top)) (fun {_ _} a ↦ IsIso a)).mp hT
    have : Nonempty (Y.basicOpen g) := ⟨⟨y, hyg⟩⟩
    exact f.bijective_app_of_universallyClosed_of_isIso_app hV (Y.basicOpen_le g)

end TauCeti.AlgebraicGeometry.IsModification
