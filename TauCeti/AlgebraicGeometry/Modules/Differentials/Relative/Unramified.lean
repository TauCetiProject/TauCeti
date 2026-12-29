/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Relative differentials and formally unramified morphisms

A morphism of schemes `f : X ⟶ S` is formally unramified if and only if `Ω_{X/S} = 0`. The universal
derivation `d : 𝒪_X → Ω_{X/S}` satisfies the Leibniz rule and is linear over functions pulled back
from `S`. It is `𝒪_X`-linear only in the trivial case `d = 0`, hence exactly when `f` is formally
unramified.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isZero_relativeDifferentials_iff`: `Ω_{X/S} = 0` if and only if `f`
  is formally unramified.
* `AlgebraicGeometry.Scheme.Hom.universalDerivation_d_mul_eq_smul_iff`: `d` is `𝒪_X`-linear if and
  only if `f` is formally unramified.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The sheaf of relative differentials of a morphism vanishes if and only if the morphism is
formally unramified. -/
@[simp]
theorem isZero_relativeDifferentials_iff :
    IsZero f.relativeDifferentials ↔ FormallyUnramified f := by
  refine ⟨fun h ↦ ⟨fun {U} hU {V} hV e ↦ ?_⟩, fun _ ↦ f.isZero_relativeDifferentials⟩
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  have htilde : IsZero (tilde (CommRingCat.KaehlerDifferential (f.appLE U V e))) :=
    ((Modules.restrictFunctor hV.fromSpec).map_isZero h).of_iso
      (f.relativeDifferentialsRestrictFromSpecIso hU hV e).symm
  have hΩ : IsZero (CommRingCat.KaehlerDifferential (f.appLE U V e)) :=
    IsZero.of_full_of_faithful_of_isZero (tilde.functor Γ(X, V)) _ htilde
  -- For φ : A ⟶ B, CommRingCat.KaehlerDifferential φ is Ω[B⁄A] for φ.hom.toAlgebra.
  unfold CommRingCat.KaehlerDifferential at hΩ
  exact RingHom.formallyUnramified_algebraMap.mpr ⟨ModuleCat.subsingleton_of_isZero hΩ⟩

/-- The universal derivation `d : 𝒪_X → Ω_{X/S}` is `𝒪_X`-linear if and only if `X ⟶ S` is formally
unramified. -/
theorem universalDerivation_d_mul_eq_smul_iff :
    (∀ (U : X.Opens) (a b : Γ(X, U)), f.universalDerivation.d (X := op U) (a * b) =
      a • f.universalDerivation.d (X := op U) b) ↔ FormallyUnramified f := by
  rw [← f.isZero_relativeDifferentials_iff]
  refine ⟨fun h ↦ (IsZero.iff_id_eq_zero _).mpr <| f.relativeDifferentials_hom_ext fun U a ↦ ?_,
    fun h U _ _ ↦ ((Modules.isZero_iff_subsingleton_sections _).mp h U).elim _ _⟩
  have ha : f.universalDerivation.d a = 0 := by
    simpa using h U.unop a 1
  rw [ha, map_zero, map_zero]

end AlgebraicGeometry.Scheme.Hom
