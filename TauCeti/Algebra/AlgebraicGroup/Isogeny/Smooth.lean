/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import TauCeti.Algebra.AlgebraicGroup.Isogeny.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Finiteness.FiniteProjectiveDescent
import TauCeti.RingTheory.Flat.Tower
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Smoothness and connected fibres descend along isogenies

Let `G → G'` be an isogeny of affine group schemes over a commutative ring `R`: a finite faithfully
flat homomorphism. If `G` is smooth and `G'` is of finite type, then `G'` is smooth. If a fibre of
`G` is connected, then so is that of `G'`; the same holds after any base change. The kernel of the
isogeny need not be smooth, as for `SLₙ → PGLₙ` over `ℤ`.

On coordinate algebras the isogeny is a homomorphism `f : H ⟶ K`, with `G = Spec K` and
`G' = Spec H`.

## Main results

* `TauCeti.CommHopfAlgCat.IsIsogeny.algebraSmooth`: smoothness of `G'`.
* `TauCeti.CommHopfAlgCat.IsIsogeny.connectedSpace_tensorProduct`: connectedness of the base
  changes of `G'`, for instance of its fibres.

## References

* B. Conrad, *Reductive group schemes*, §3.3.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace TauCeti.CommHopfAlgCat.IsIsogeny

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R} {f : H ⟶ K}

/-- The target of an isogeny from a smooth affine group is smooth if it is of finite type.
The kernel of the isogeny need not be smooth. -/
theorem algebraSmooth (hf : IsIsogeny f) [Algebra.Smooth R K] [Algebra.FiniteType R H] :
    Algebra.Smooth R H := by
  -- The target is flat, because `K` is flat over `R` and faithfully flat over `H`.
  let := f.hom.toAlgHom.toAlgebra
  have : IsScalarTower R H K := .of_algebraMap_eq fun x ↦ (f.hom.toAlgHom.commutes x).symm
  have : Module.FaithfullyFlat H K := RingHom.faithfullyFlat_algebraMap_iff.mp hf.faithfullyFlat
  have : Module.Flat R H := .of_faithfullyFlat_of_flat R H K
  have : Algebra.FinitePresentation H K := .of_restrict_scalars_finitePresentation R H K
  have : Module.Finite H K := hf.finite
  have : Module.FinitePresentation H K := .of_finite_of_finitePresentation H K
  have : Module.Projective H K := Module.Flat.projective_of_finitePresentation
  have : Algebra.FinitePresentation R H :=
    .of_finite_projective_of_faithfullyFlat (B := K)
  -- So smoothness can be checked on the fibres, where it descends along injections.
  refine Algebra.Smooth.of_formallySmooth_fiber fun p _ ↦ ?_
  have h := (baseChangeMap (K := p.ResidueField)
    f).hom.toAlgHom.smoothCommHopfAlgProperty_of_injective hf.baseChange.injective
  exact ((smoothCommHopfAlgProperty_iff _).mp h).formallySmooth

/-- A base change of the target of an isogeny is connected if that of the source is. In particular
this holds for the fibres. -/
theorem connectedSpace_tensorProduct (hf : IsIsogeny f) (k : Type u) [CommRing k] [Algebra R k]
    [ConnectedSpace (PrimeSpectrum (k ⊗[R] K))] : ConnectedSpace (PrimeSpectrum (k ⊗[R] H)) :=
  (baseChangeMap (K := k) f).hom.toAlgHom.toRingHom.connectedSpace_primeSpectrum_of_injective
    hf.baseChange.injective

end TauCeti.CommHopfAlgCat.IsIsogeny
