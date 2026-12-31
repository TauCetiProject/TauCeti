/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Extensionality of scheme morphisms

Mathlib's `AlgebraicGeometry.Scheme.Hom.ext` compares two morphisms of schemes with the same
underlying map through their maps `app` on sections, up to an `eqToHom` restriction. This file
states the same criterion through the maps `appLE`, which avoids that restriction. It also compares
two morphisms through their restrictions to the spectra of the local rings of the source. The
hypotheses for a composite can be checked with
`AlgebraicGeometry.Scheme.Hom.appLE_appLE_eq_app`, in `TauCeti.AlgebraicGeometry.Scheme.Opens`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ext_of_appLE`: two morphisms with the same underlying map agree
  if `φ.appLE V (ψ ⁻¹ᵁ V)` agrees with `ψ.app V` for every open `V`.
* `AlgebraicGeometry.Scheme.Hom.ext_of_appLE_eq_appLE`: two morphisms with the same underlying
  map agree if their maps `appLE` agree.
* `AlgebraicGeometry.Scheme.Hom.ext_of_forall_fromSpecStalk`: two morphisms agree if they
  agree on the spectrum of every local ring of the source.
* `AlgebraicGeometry.Scheme.Hom.ext_of_fromSpecAlgebraicClosure_eq` tests equality on a reduced
  source using the algebraic closures of its residue fields.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Y Z : Scheme.{u}} {φ ψ : Y ⟶ Z}

/-- Two morphisms of schemes with the same underlying map agree if their maps on sections agree. -/
theorem ext_of_appLE (hbase : φ.base = ψ.base)
    (h : ∀ V e (x : Γ(Z, V)), φ.appLE V (ψ ⁻¹ᵁ V) e x = ψ.app V x) : φ = ψ := by
  refine Scheme.Hom.ext hbase fun V ↦ ?_
  rw [app_eq_appLE φ, appLE_map]
  ext x
  exact h V _ x

/-- Two morphisms of schemes with the same underlying map agree if their maps on sections agree. -/
theorem ext_of_appLE_eq_appLE (hbase : φ.base = ψ.base)
    (h : ∀ V U e e' (x : Γ(Z, V)), φ.appLE V U e x = ψ.appLE V U e' x) : φ = ψ :=
  ext_of_appLE hbase fun V e x ↦ (h V _ e le_rfl x).trans (by rw [appLE_eq_app])

/-- Two morphisms `f`, `g : X ⟶ Y` of schemes are equal if they agree on the spectrum of every
local ring of `X`. -/
theorem ext_of_forall_fromSpecStalk {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ x, X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g) : f = g := by
  have : Surjective (Sigma.desc X.fromSpecStalk) :=
    Surjective.sigmaDesc_of_union_range_eq_univ <| Set.eq_univ_of_forall fun x ↦
      Set.mem_iUnion.2 ⟨x, _, fromSpecStalk_closedPoint⟩
  have := Flat.epi_of_flat_of_surjective (Sigma.desc X.fromSpecStalk)
  exact (cancel_epi (Sigma.desc X.fromSpecStalk)).1 (Sigma.hom_ext _ _ fun x ↦ by simpa using h x)

/-- Geometric points above the points of a reduced scheme detect equality of morphisms. -/
theorem ext_of_fromSpecAlgebraicClosure_eq {X Y : Scheme.{u}} [IsReduced X] {f g : X ⟶ Y}
    (h : ∀ x : X, X.fromSpecAlgebraicClosure x ≫ f = X.fromSpecAlgebraicClosure x ≫ g) :
    f = g := by
  apply ext_of_forall_fromSpecResidueField_eq
  intro x
  let v := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
    (AlgebraicClosure (X.residueField x))))
  have := epi_of_codomain_Spec_field v
  apply (cancel_epi v).mp
  simpa only [Scheme.fromSpecAlgebraicClosure_def, Category.assoc] using h x

end AlgebraicGeometry.Scheme.Hom
