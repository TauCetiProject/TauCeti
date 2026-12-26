/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.CyclicMatrix
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Dual
import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.CoordinateRing.TwoByTwo

/-!
# Flatness of two-term standard chain incidence schemes in quotient rank two

Let `O` be a commutative ring, `π ∈ O`, and let `a : Fin 2 → Fin h` be strictly increasing. The
incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme O π 2 a` classifies the pairs of
kernels of quotients of rank two of the standard lattices `Λ_{a 0} ⊇ Λ_{a 1}` that are compatible
with the inclusions `Λ_{a 1} → Λ_{a 0} → π⁻¹ Λ_{a 1}`. For `h = 4` and a discrete valuation ring `O`
this is the local model of `GL_4` for the parahoric subgroup stabilizing the two lattices and the
minuscule cocharacter `(1, 1, 0, 0)`. This file proves that the scheme is flat over `O`, for every
`h`, `O` and `π`, and that its base change to every reduced `O`-algebra is reduced. By duality the
scheme is also flat with reduced geometric fibres in quotient rank `h - 2`.

By `TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_flat` these statements follow from the
corresponding ones for pairs `(A, B)` of `2 × 2` matrices with `A B = B A = π`, which are proved in
`TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.CoordinateRing.TwoByTwo`.

## Main results

* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_two_hom_fin_two`: the incidence scheme of
  two lattices is flat in quotient rank two.
* `TauCeti.AlgebraicGeometry.isReduced_pullback_standardChainScheme_two_hom_fin_two`,
  `TauCeti.AlgebraicGeometry.geometricallyReduced_standardChainScheme_two_hom_fin_two`,
  `TauCeti.AlgebraicGeometry.isReduced_standardChainScheme_two_left_fin_two`: its base change to a
  reduced algebra is reduced; in particular its geometric fibres are reduced, and it is reduced when
  `O` is.
* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_add_two_eq_fin_two`,
  `TauCeti.AlgebraicGeometry.geometricallyReduced_standardChainScheme_hom_of_add_two_eq_fin_two`:
  flatness and reducedness of the geometric fibres in quotient rank `h - 2`.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the flatness theorem in every rank. The argument given here for rank two is
  different.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {h : ℕ} {O : Type u} [CommRing O] (K : Type u) [CommRing K] [Algebra O K] (π : O)
  {a : Fin 2 → Fin h}

/-- **Flatness in quotient rank two.** The incidence scheme of two different standard lattices in
`O^h`, in quotient rank two, is flat over the base, for every commutative ring `O` and every
`π`. -/
theorem flat_standardChainScheme_two_hom_fin_two (ha : StrictMono a) :
    Flat (standardChainScheme O π 2 a).hom :=
  flat_standardChainScheme_hom_of_flat π ha

/-- The base change of the incidence scheme of two standard lattices in quotient rank two to a
reduced algebra over the base is reduced. -/
theorem isReduced_pullback_standardChainScheme_two_hom_fin_two [_root_.IsReduced K]
    (ha : StrictMono a) :
    IsReduced (pullback (standardChainScheme O π 2 a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) :=
  isReduced_pullback_standardChainScheme_hom_of_isReduced K π ha

/-- The geometric fibres of the incidence scheme of two standard lattices in quotient rank two are
reduced. In particular, over a discrete valuation ring its geometric special fibre is reduced. -/
theorem geometricallyReduced_standardChainScheme_two_hom_fin_two (ha : StrictMono a) :
    GeometricallyReduced (standardChainScheme O π 2 a).hom :=
  geometricallyReduced_standardChainScheme_hom_of_isReduced π ha fun _ _ _ ↦ inferInstance

/-- The incidence scheme of two standard lattices in quotient rank two over a reduced ring is
reduced. -/
theorem isReduced_standardChainScheme_two_left_fin_two [_root_.IsReduced O] (ha : StrictMono a) :
    IsReduced (standardChainScheme O π 2 a).left :=
  isReduced_standardChainScheme_left_of_isReduced π ha

/-- **Flatness in quotient rank `h - 2`.** The incidence scheme of two different standard lattices
in `O^h`, in quotient rank `h - 2`, that is, for weight-one subspaces of rank two, is flat over the
base. -/
theorem flat_standardChainScheme_hom_of_add_two_eq_fin_two (ha : StrictMono a) {q : ℕ}
    (hq : q + 2 = h) : Flat (standardChainScheme O π q a).hom :=
  flat_standardChainScheme_hom_of_add_eq_of_forall ha hq fun _ ↦
    flat_standardChainScheme_two_hom_fin_two π

/-- The geometric fibres of the incidence scheme of two standard lattices in `O^h` in quotient rank
`h - 2` are reduced. -/
theorem geometricallyReduced_standardChainScheme_hom_of_add_two_eq_fin_two (ha : StrictMono a)
    {q : ℕ} (hq : q + 2 = h) : GeometricallyReduced (standardChainScheme O π q a).hom :=
  geometricallyReduced_standardChainScheme_hom_of_add_eq_of_forall ha hq fun _ ↦
    geometricallyReduced_standardChainScheme_two_hom_fin_two π

end TauCeti.AlgebraicGeometry
