/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Section
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Pushforward
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.PositiveDegree

/-!
# Line bundles of fibre degree one on an elliptic curve

Let `E` be an elliptic curve over a scheme `S`, with structure morphism `π : E ⟶ S`, and let `M`
be a line bundle on `E` of degree one on every fibre of `π`. By the positive-degree theorem
(`EllipticCurveGeom.isVectorBundleOfRank_pushforward_of_forall_eulerDegree_fiber_eq`)
the direct image `π_* M` is a line bundle on `S`
(`EllipticCurveGeom.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one`),
and its formation commutes with arbitrary base change. This file proves, over an arbitrary base:

* a global section `σ` of `M` generates the stalk of `π_* M` at a point `s` of `S` exactly when
  its restriction to the fibre `E_s` is nonzero
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mem_nonvanishingLocus_pushforward_iff`), so `σ`
  is a basis of `π_* M` exactly when it is nonzero on every fibre
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.nonvanishingLocus_pushforward_eq_top_iff`). The
  zero scheme of a basis is then the divisor `[P]` of a unique section `P` of `π`, the section
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusSection` of the degree-one divisor–section
  correspondence, which commutes with arbitrary base change
  (`TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusSection_comp_of_isPullback`);
* two bases of `π_* M` have the same zero scheme
  (`EllipticCurveGeom.zeroIdealSheaf_eq_of_nonvanishingLocus_pushforward_eq_top`),
  so they cut out the same section of `π`
  (`EllipticCurveGeom.zeroLocusSection_eq_of_nonvanishingLocus_pushforward_eq_top`).

This is the degree-one case of the positive-degree theorem of Katz–Mazur 2.1–2.2, the form used
for elliptic autoduality.

## Implementation notes

These are the general statements for a morphism with invertible direct image whose formation
commutes with base change to the residue fields
(`AlgebraicGeometry.Scheme.Modules.mem_nonvanishingLocus_pushforward_iff`,
`AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_pushforward_eq_top_iff`,
`InvertibleSheaf.zeroIdealSheaf_eq_of_nonvanishingLocus_pushforward_eq_top`),
applied with the positive-degree theorem
(`EllipticCurveGeom.isIso_pushforwardBaseChange_app_of_forall_eulerDegree_fiber_pos`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.1–2.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) {M : InvertibleSheaf E.carrier}
  (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
    ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree (S.residueField s) = 1)

/-! ### The direct image of a line bundle of fibre degree one -/

section DegreeOne

include hM

/-- **The direct image of a line bundle of fibre degree one is a line bundle.** If `M` has degree
one on every fibre of the elliptic curve `π : E ⟶ S`, then `π_* M` is invertible. -/
theorem isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one :
    SheafOfModules.isInvertible S ((Scheme.Modules.pushforward E.structureMap).obj M.obj) := by
  rw [← Scheme.Modules.isVectorBundleOfRank_one]
  exact E.isVectorBundleOfRank_pushforward_of_forall_eulerDegree_fiber_eq M one_pos
    (fun s ↦ by rw [hM s]; rfl)

/-- **A section is a basis of the direct image exactly where it is nonzero on the fibre.** Let
`M` have degree one on every fibre of the elliptic curve `π : E ⟶ S`. A global section `σ` of `M`,
viewed as a section of the line bundle `π_* M`, generates its stalk at `s` if and only if its
restriction to the fibre `E_s` is nonzero. -/
theorem mem_nonvanishingLocus_pushforward_iff (σ : Γ(M.obj, ⊤)) (s : S) :
    letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
    s ∈ ((Scheme.Modules.pushforward E.structureMap).obj M.obj).nonvanishingLocus
        (U := ⊤) σ ↔
      (E.structureMap.fiberι s).pullbackSections M.obj ⊤ σ ≠ 0 := by
  let := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
  have H : IsPullback (E.structureMap.fiberι s) (E.structureMap.fiberToSpecResidueField s)
      E.structureMap (S.fromSpecResidueField s) := .of_hasPullback _ _
  have := E.isIso_pushforwardBaseChange_app_of_forall_eulerDegree_fiber_pos M
    (fun s ↦ by rw [hM s]; exact one_pos) H
  exact Scheme.Modules.mem_nonvanishingLocus_pushforward_iff _ _ H σ

/-- **A section is a basis of the direct image exactly when it is nonzero on every fibre.** Let
`M` have degree one on every fibre of the elliptic curve `π : E ⟶ S`. A global section `σ` of `M`
is a basis of the line bundle `π_* M` if and only if its restriction to every fibre of `π` is
nonzero. -/
theorem nonvanishingLocus_pushforward_eq_top_iff (σ : Γ(M.obj, ⊤)) :
    letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
    ((Scheme.Modules.pushforward E.structureMap).obj M.obj).nonvanishingLocus (U := ⊤) σ = ⊤ ↔
      ∀ s : S, (E.structureMap.fiberι s).pullbackSections M.obj ⊤ σ ≠ 0 := by
  let := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
  have H (s : S) : IsPullback (E.structureMap.fiberι s) (E.structureMap.fiberToSpecResidueField s)
      E.structureMap (S.fromSpecResidueField s) := .of_hasPullback _ _
  have (s : S) := E.isIso_pushforwardBaseChange_app_of_forall_eulerDegree_fiber_pos M
    (fun s ↦ by rw [hM s]; exact one_pos) (H s)
  exact Scheme.Modules.nonvanishingLocus_pushforward_eq_top_iff _ _ H σ

/-! ### Independence of the basis -/

/-- **The zero scheme does not depend on the choice of basis.** Let `M` have degree one on every
fibre of the elliptic curve `π : E ⟶ S`. If two global sections `σ` and `τ` of `M` are both bases
of the line bundle `π_* M`, they have the same zero scheme. -/
theorem zeroIdealSheaf_eq_of_nonvanishingLocus_pushforward_eq_top {σ τ : Γ(M.obj, ⊤)}
    (hσ : letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
      ((Scheme.Modules.pushforward E.structureMap).obj M.obj).nonvanishingLocus (U := ⊤) σ = ⊤)
    (hτ : letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
      ((Scheme.Modules.pushforward E.structureMap).obj M.obj).nonvanishingLocus (U := ⊤) τ = ⊤) :
    M.zeroIdealSheaf σ = M.zeroIdealSheaf τ :=
  letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
  M.zeroIdealSheaf_eq_of_nonvanishingLocus_pushforward_eq_top E.structureMap hσ hτ

/-- **The section cut out by a basis does not depend on the basis.** Let `M` have degree one on
every fibre of the elliptic curve `π : E ⟶ S`. Two bases `σ` and `τ` of the line bundle `π_* M`
cut out the same section of `π`. -/
theorem zeroLocusSection_eq_of_nonvanishingLocus_pushforward_eq_top {σ τ : Γ(M.obj, ⊤)}
    (hσ : letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
      ((Scheme.Modules.pushforward E.structureMap).obj M.obj).nonvanishingLocus (U := ⊤) σ = ⊤)
    (hτ : letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
      ((Scheme.Modules.pushforward E.structureMap).obj M.obj).nonvanishingLocus (U := ⊤) τ = ⊤) :
    M.zeroLocusSection E.structureMap ((E.nonvanishingLocus_pushforward_eq_top_iff hM σ).1 hσ) hM =
      M.zeroLocusSection E.structureMap ((E.nonvanishingLocus_pushforward_eq_top_iff hM τ).1 hτ)
        hM :=
  M.zeroLocusSection_congr _ _ _ _
    (E.zeroIdealSheaf_eq_of_nonvanishingLocus_pushforward_eq_top hM hσ hτ)

end DegreeOne

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
