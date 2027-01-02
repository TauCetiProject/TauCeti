/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Hom.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint

/-!
# The Newton orbit space

Let `G` be an affine group over a field `k` and let `D` be the slope protorus. This file defines the
*Newton orbit space* `N(G)`, the set of the conjugacy classes of homomorphisms `D → G` over the
algebraic closure of `k` which are fixed by the Galois group of `k`.

## Main definitions

* `TauCeti.NewtonOrbitSpace k H`: the Newton orbit space `N(G)` of `G = Spec H`.
* `TauCeti.NewtonOrbitSpace.map`: functoriality in `G`.
* `TauCeti.NewtonOrbitSpace.ofHom`: the element given by a homomorphism `D → G` over `k`.

## Main results

* `TauCeti.NewtonOrbitSpace.ofHom_eq_ofHom_iff_of_isCentralPoint`: a central homomorphism over `k`
  is determined by its element of `N(G)`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* M. Rapoport, M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), §1.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

/-- **The Newton orbit space** `N(G)` of an affine group `G = Spec H` over a field `k`: the set of
the `G(k^{alg})`-conjugacy classes of homomorphisms `D → G` over the algebraic closure `k^{alg}`,
where `D` is the slope protorus, which are fixed by `Gal(k^{alg}/k)`. -/
abbrev NewtonOrbitSpace (k H : Type*) [Field k] [CommSemiring H] [HopfAlgebra k H] : Type _ :=
  MulAction.fixedPoints Gal(AlgebraicClosure k/k)
    (DiagonalizableHomClasses k H (Multiplicative ℚ) (AlgebraicClosure k))

namespace NewtonOrbitSpace

variable {k H H' H'' : Type*} [Field k] [CommSemiring H] [HopfAlgebra k H] [CommSemiring H']
  [HopfAlgebra k H'] [CommSemiring H''] [HopfAlgebra k H'']

/-- The map `N(G) → N(G')` of a homomorphism `G → G'` over `k`, given by its coordinate map `φ`. -/
noncomputable def map (φ : H' →ₐc[k] H) (c : NewtonOrbitSpace k H) : NewtonOrbitSpace k H' :=
  ⟨DiagonalizableHomClasses.map φ c.val, fun σ ↦ by
    rw [← DiagonalizableHomClasses.map_smul, c.property σ]⟩

/-- The conjugacy class underlying the image of `c` in `N(G')`. -/
@[simp]
theorem coe_map (φ : H' →ₐc[k] H) (c : NewtonOrbitSpace k H) :
    (map φ c).val = DiagonalizableHomClasses.map φ c.val :=
  (rfl)

/-- The identity of `G` induces the identity on `N(G)`. -/
@[simp]
theorem map_id (c : NewtonOrbitSpace k H) : map (.id k H) c = c :=
  Subtype.ext <| by rw [coe_map, DiagonalizableHomClasses.map_id]

/-- The map on Newton orbit spaces respects composition of homomorphisms. -/
@[simp]
theorem map_map (φ : H' →ₐc[k] H) (ψ : H'' →ₐc[k] H') (c : NewtonOrbitSpace k H) :
    map ψ (map φ c) = map (φ.comp ψ) c :=
  Subtype.ext <| by simp only [coe_map, DiagonalizableHomClasses.map_map]

/-- The element of `N(G)` given by a homomorphism `ν : D → G` over `k`. -/
noncomputable def ofHom (ν : H →ₐc[k] SlopeProtorus.CoordinateRing k) : NewtonOrbitSpace k H :=
  ⟨.mk (ν.monoidAlgebraBaseChange (AlgebraicClosure k)), fun σ ↦ by
    rw [DiagonalizableHomClasses.smul_mk, BialgHom.mapScalars_monoidAlgebraBaseChange]⟩

/-- The conjugacy class underlying the element given by `ν` is the class of the base change
of `ν`. -/
@[simp]
theorem coe_ofHom (ν : H →ₐc[k] SlopeProtorus.CoordinateRing k) :
    (ofHom ν).val = .mk (ν.monoidAlgebraBaseChange (AlgebraicClosure k)) :=
  (rfl)

/-- The image in `N(G')` of the element given by `ν : D → G` is given by the composite
`D → G → G'`. -/
@[simp]
theorem map_ofHom (φ : H' →ₐc[k] H) (ν : H →ₐc[k] SlopeProtorus.CoordinateRing k) :
    map φ (ofHom ν) = ofHom (ν.comp φ) :=
  Subtype.ext <| by
    rw [coe_map, coe_ofHom, coe_ofHom, DiagonalizableHomClasses.map_mk,
      BialgHom.monoidAlgebraBaseChange_comp]

/-- A homomorphism over `k` and a central one give the same element of `N(G)` exactly when they are
equal. -/
theorem ofHom_eq_ofHom_iff_of_isCentralPoint {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    {ν ν' : H →ₐc[k] SlopeProtorus.CoordinateRing k}
    (hν' : HopfAlgebra.IsCentralPoint (toConv ν'.toAlgHom)) : ofHom ν = ofHom ν' ↔ ν = ν' := by
  rw [← Subtype.val_inj, coe_ofHom, coe_ofHom,
    DiagonalizableHomClasses.mk_eq_mk_iff_of_isCentralPoint
      ((BialgHom.isCentralPoint_monoidAlgebraBaseChange_iff ν').2 hν')]
  exact (BialgHom.monoidAlgebraBaseChange_injective
    (algebraMap k (AlgebraicClosure k)).injective).eq_iff

end NewtonOrbitSpace

end TauCeti
