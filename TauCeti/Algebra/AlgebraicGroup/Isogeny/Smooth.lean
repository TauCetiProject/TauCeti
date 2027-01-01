/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.RingTheory.Finiteness.FiniteProjectiveDescent

/-!
# Smoothness descends along isogenies

Let `G → G'` be an isogeny of affine group schemes over a commutative ring `R`: a finite faithfully
flat homomorphism. If `G` is smooth and `G'` is of finite type, then `G'` is smooth. The kernel of
the isogeny need not be smooth, as for `SLₙ → PGLₙ` over `ℤ`.

If a fibre of `G` is connected, then so is that of `G'`. This holds for every faithfully flat
homomorphism and after any base change, by
`AlgHom.connectedSpace_primeSpectrum_tensorProduct_of_faithfullyFlat`.

On coordinate algebras the isogeny is a homomorphism `f : H ⟶ K`, with `G = Spec K` and
`G' = Spec H`.

## Main results

* `TauCeti.CommHopfAlgCat.IsIsogeny.algebraSmooth`: smoothness of `G'`.

## References

* B. Conrad, *Reductive group schemes*, §3.3.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.CommHopfAlgCat.IsIsogeny

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R} {f : H ⟶ K}

/-- The target of an isogeny from a smooth affine group is smooth if it is of finite type.
The kernel of the isogeny need not be smooth. -/
theorem algebraSmooth (hf : IsIsogeny f) [Algebra.Smooth R K] [Algebra.FiniteType R H] :
    Algebra.Smooth R H := by
  let := f.hom.toAlgHom.toAlgebra
  have : IsScalarTower R H K := .of_algebraMap_eq fun x ↦ (f.hom.toAlgHom.commutes x).symm
  have : Module.FaithfullyFlat H K := RingHom.faithfullyFlat_algebraMap_iff.mp hf.faithfullyFlat
  -- The target is finitely presented, because `K` is a finite projective `H`-module.
  have : Algebra.FinitePresentation H K := .of_restrict_scalars_finitePresentation R H K
  have : Module.Finite H K := hf.finite
  have : Module.FinitePresentation H K := .of_finite_of_finitePresentation H K
  have : Module.Projective H K := Module.Flat.projective_of_finitePresentation
  have : Algebra.FinitePresentation R H :=
    .of_finite_projective_of_faithfullyFlat (B := K)
  exact .of_smooth_of_faithfullyFlat R H K

end TauCeti.CommHopfAlgCat.IsIsogeny
