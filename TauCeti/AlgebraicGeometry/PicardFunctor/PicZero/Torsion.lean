/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.Curves.Picard.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Finite
import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation

/-!
# Torsion of the degree-zero Picard scheme of a curve

Let `X` be a smooth proper geometrically connected curve over a field `K`. Its degree-zero
Picard component `Pic⁰_{X/K}` is represented by a scheme `picardComponent (X ↘ Spec K) 0`
(`TauCeti.AlgebraicGeometry.hasPicardComponent_of_field`), which is proper and smooth over `K`,
with no rational point of `X` assumed, so for `n` nonzero in `K` its `n`-torsion `Pic⁰_{X/K}[n]`
is finite and étale over `K`. For every nonzero integer `n` the rank of `Pic⁰_{X/K}[n]` over `K`
is the degree of multiplication by `n` on the Jacobian `jacobian (X ↘ Spec K)`, the abelian
variety whose underlying group scheme is `Pic⁰_{X/K}`. The Jacobian has dimension the genus `g` of
`X` (`AlgebraicGeometry.Scheme.dim_jacobian`), and multiplication by `n` on an abelian variety of
dimension `g` has degree `|n|^{2g}` in every characteristic
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`), so `Pic⁰_{X/K}[n]` has rank
`|n|^{2g}` (`TauCeti.AlgebraicGeometry.AbelianVariety.finrank_torsion_of_dim_eq`).

## Main declarations

In the namespace `AlgebraicGeometry.Scheme`:

* `isFinite_torsion_picardComponent_zero`: for `n` nonzero in `K`, `Pic⁰_{X/K}[n]` is finite
  over `K`.
* `etale_torsion_picardComponent_zero`: for `n` nonzero in `K`, `Pic⁰_{X/K}[n]` is étale
  over `K`.
* `finrank_torsion_picardComponent_zero`: for `n ≠ 0`, the rank of `Pic⁰_{X/K}[n]` over `K` is
  the degree of multiplication by `n` on the Jacobian.
* `finrank_torsion_picardComponent_zero_eq_natAbs_pow`: for `n ≠ 0`, the rank of `Pic⁰_{X/K}[n]`
  over `K` is `|n|^{2g}`.

## References

* J. S. Milne, *Abelian Varieties* (2022), §8, Theorem 8.2.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))] {n : ℤ}

/-- **The `n`-torsion of `Pic⁰` is finite.** Let `X` be a smooth proper geometrically connected
curve over `K`. Then for `n` nonzero in `K` the `n`-torsion `Pic⁰_{X/K}[n]` of the scheme
`picardComponent (X ↘ Spec K) 0` representing `Pic⁰_{X/K}` is finite over `K`. -/
theorem isFinite_torsion_picardComponent_zero (hn : (n : K) ≠ 0) :
    IsFinite (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) n).X.hom := by
  have := isProper_picardComponent_of_field (X ↘ Spec (.of K)) 0
  exact GroupScheme.isFinite_torsion_hom_of_isUnit _
    ((CommRingCat.isUnit_intCast_ΓSpec_iff (.of K) n).2 (isUnit_iff_ne_zero.mpr hn))

/-- **The `n`-torsion of `Pic⁰` is étale.** Let `X` be a smooth proper geometrically connected
curve over `K`. Then for `n` nonzero in `K` the `n`-torsion `Pic⁰_{X/K}[n]` of the scheme
`picardComponent (X ↘ Spec K) 0` representing `Pic⁰_{X/K}` is étale over `K`. No rational point of
`X` is assumed. -/
theorem etale_torsion_picardComponent_zero (hn : (n : K) ≠ 0) :
    Etale (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) n).X.hom := by
  have := isProper_picardComponent_of_field (X ↘ Spec (.of K)) 0
  have := smooth_picardComponent_zero_of_geometricallyConnected (X ↘ Spec (.of K))
  exact GroupScheme.etale_torsion_hom_of_intCast_ne_zero _ hn

/-- **The rank of the `n`-torsion of `Pic⁰`.** Let `X` be a smooth proper geometrically connected
curve over `K`. For every nonzero integer `n`, the rank over `K` of the `n`-torsion `Pic⁰_{X/K}[n]`
of the scheme `picardComponent (X ↘ Spec K) 0` representing `Pic⁰_{X/K}` is the degree of
multiplication by `n` on the Jacobian `jacobian (X ↘ Spec K)`. This holds in every
characteristic: `[n]` is an isogeny for `n ≠ 0`, and `Pic⁰_{X/K}[n]` is its kernel. -/
theorem finrank_torsion_picardComponent_zero (hn : n ≠ 0) (s : Spec (.of K)) :
    (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) n).X.hom.finrank s =
      AbelianVariety.deg (AbelianVariety.mulBy (jacobian (X ↘ Spec (.of K))) n) := by
  rw [← commGrpMk_jacobian_toOver]
  exact (jacobian (X ↘ Spec (.of K))).finrank_torsion_eq_deg_mulBy hn s

/-- **The rank of the `n`-torsion of `Pic⁰` is `|n|^{2g}`.** Let `X` be a smooth proper
geometrically connected curve of genus `g` over `K`. For every nonzero integer `n`, the `n`-torsion
`Pic⁰_{X/K}[n]` of the scheme `picardComponent (X ↘ Spec K) 0` representing `Pic⁰_{X/K}` has rank
`|n|^{2g}` over `K`, in every characteristic. -/
theorem finrank_torsion_picardComponent_zero_eq_natAbs_pow (hn : n ≠ 0) (s : Spec (.of K)) :
    (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) n).X.hom.finrank s =
      n.natAbs ^ (2 * X.genus K) := by
  rw [← commGrpMk_jacobian_toOver]
  exact (jacobian (X ↘ Spec (.of K))).finrank_torsion_of_dim_eq X.dim_jacobian hn s

end AlgebraicGeometry.Scheme
