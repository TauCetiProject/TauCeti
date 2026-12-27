/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange

/-!
# The kernel of a homomorphism to an étale group scheme is open

Let `f : H ⟶ K` be a morphism of commutative Hopf algebras over a commutative ring `R`, that is, a
homomorphism `Spec K → Spec H` of affine group schemes over `Spec R`. If `H` is étale over `R`, for
example the coordinate ring of a finite constant group, the identity section `Spec R → Spec H` is
étale. The kernel of the homomorphism is its base change, so the inclusion of the kernel into
`Spec K` is étale. As it is also a closed immersion, it is an open immersion: **the kernel is an
open and closed subgroup scheme**. Nothing is assumed of `K`.

## Main results

* `TauCeti.CommHopfAlgCat.algebraEtale_quotient_kernelHopfIdeal_of_etale_target`: the coordinate
  ring of the kernel is étale over `K`.
* `TauCeti.CommHopfAlgCat.isOpenImmersion_kernelSpecι`: the inclusion of the kernel is an open
  immersion.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v

/-- If the target `Spec H` of a homomorphism `Spec K → Spec H` of affine group schemes is étale over
the base, the coordinate ring of the kernel is étale over `K`. -/
theorem algebraEtale_quotient_kernelHopfIdeal_of_etale_target {R : Type u} [CommRing R]
    {H K : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) [Algebra.Etale R H] :
    Algebra.Etale K (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  let := f.hom.toAlgHom.toAlgebra
  let := (Bialgebra.counitAlgHom R H).toAlgebra
  have : IsScalarTower R H R :=
    .of_algebraMap_eq fun r ↦ ((Bialgebra.counitAlgHom R H).commutes r).symm
  have : Algebra.Etale H R := .of_restrictScalars R H R
  exact .of_equiv (quotientKernelHopfIdealAlgEquiv f).symm

/-- **The kernel of a homomorphism to an étale affine group scheme is open**: its inclusion, which
is a closed immersion, is also an open immersion. -/
theorem isOpenImmersion_kernelSpecι {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R}
    (f : H ⟶ K) [Algebra.Etale R H] : IsOpenImmersion (kernelSpecι f).hom.hom.left := by
  have hclosed : IsClosedImmersion (kernelSpecι f).hom.hom.left := by
    rw [kernelSpecι_def]
    infer_instance
  have hetale : Etale (kernelSpecι f).hom.hom.left := by
    rw [kernelSpecι_def, quotientSpecι_def, hopfSpec_map_hom_hom_left]
    -- The underlying morphism is the spectrum of the quotient map `K → K ⧸ I`.
    refine (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ?_
    exact RingHom.etale_algebraMap.mpr (algebraEtale_quotient_kernelHopfIdeal_of_etale_target f)
  exact .of_flat_of_mono _

end TauCeti.CommHopfAlgCat
