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
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.PositiveDegree
import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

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
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mem_nonvanishingLocus_pushforward_iff`). So a
  basis `σ` of `π_* M` is nonzero on every fibre, and its zero scheme is the divisor `[P]` of a
  unique section `P` of `π`, the section
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusSection` of the degree-one divisor–section
  correspondence, which commutes with arbitrary base change
  (`TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusSection_comp_of_isPullback`);
* two bases of `π_* M` have the same zero scheme
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.zeroIdealSheaf_eq_of_nonvanishingLocus_eq_top`),
  so the section does not depend on the choice of basis.

This is the degree-one case of the positive-degree theorem of Katz–Mazur 2.1–2.2, the form used
for elliptic autoduality.

## Implementation notes

The criterion for a basis compares two pullbacks of `σ`: as a section of `π_* M` to
`g : Spec κ(s) ⟶ S`, and as a section of `M` to the fibre `E_s`. The base change morphism
`g^* π_* M ⟶ π_{s,*} (M|_{E_s})` is an isomorphism by the positive-degree theorem, and it sends
the first pullback to the second
(`AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange_app_app_pullbackSections`). The
nonvanishing locus of the first is the preimage of the nonvanishing locus of `σ`, and on the
reduced one-point scheme `Spec κ(s)` a section of a line bundle generates exactly when it is
nonzero.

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
  let π := E.structureMap
  let N := (Scheme.Modules.pushforward π).obj M.obj
  let g := S.fromSpecResidueField s
  have H : IsPullback (π.fiberι s) (π.fiberToSpecResidueField s) π g := .of_hasPullback π g
  have := E.isIso_pushforwardBaseChange_app_of_forall_eulerDegree_fiber_pos M
    (fun s ↦ by rw [hM s]; exact one_pos) H
  -- The base change morphism over `Spec κ(s)` is injective on sections, and it sends the pullback
  -- of `σ` as a section of `π_* M` to its pullback to the fibre.
  have hinj : Function.Injective
      (((Scheme.Modules.pushforwardBaseChange H.toCommSq).app M.obj).app (g ⁻¹ᵁ ⊤)) :=
    (ConcreteCategory.bijective_of_isIso _).1
  have hcomp := Scheme.Modules.pushforwardBaseChange_app_app_pullbackSections H.toCommSq M.obj ⊤ σ
  -- The sections of `π_* M` over `⊤` are by definition the sections of `M` over `π⁻¹ ⊤`, which is
  -- `⊤`; this is how the statement reads `σ` as a section of `π_* M`.
  let σN : Γ(N, ⊤) := σ
  have hzero : g.pullbackSections N ⊤ σN = 0 ↔
      (π.fiberι s).pullbackSections M.obj ⊤ σ = 0 := by
    rw [← hinj.eq_iff, hcomp, map_zero]
    -- The remaining restriction is along an equality of opens, so it is injective; the two
    -- pullbacks of `σ` to the fibre, over `π⁻¹ ⊤` and over `⊤`, are the same section.
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1
  change s ∈ N.nonvanishingLocus σN ↔ _
  constructor
  · intro hs h0
    have h1 := g.nonvanishingLocus_pullbackSections σN
    rw [hzero.2 h0, Scheme.Modules.nonvanishingLocus_zero] at h1
    have hx : IsLocalRing.closedPoint (S.residueField s) ∈ g ⁻¹ᵁ N.nonvanishingLocus σN :=
      (congrArg (· ∈ N.nonvanishingLocus σN) (S.fromSpecResidueField_apply s _)).mpr hs
    rw [← h1] at hx
    exact hx
  · intro hne
    have h0 : g.pullbackSections N ⊤ σN ≠ 0 := fun h ↦ hne (hzero.1 h)
    have h1 := g.nonvanishingLocus_pullbackSections σN
    rw [ne_eq, ← Scheme.Modules.nonvanishingLocus_eq_bot_iff, ← ne_eq, h1,
      TopologicalSpace.Opens.ne_bot_iff_nonempty] at h0
    obtain ⟨x, hx⟩ := h0
    exact (congrArg (· ∈ N.nonvanishingLocus σN) (S.fromSpecResidueField_apply s x)).mp hx

end DegreeOne

/-! ### Independence of the basis -/

/-- **The zero scheme does not depend on the choice of basis.** Let `M` have degree one on every
fibre of the elliptic curve `π : E ⟶ S`. If two global sections `σ` and `τ` of `M` are both bases
of the line bundle `π_* M`, they have the same zero scheme, so they cut out the same section of `π`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusSection_congr`). -/
theorem zeroIdealSheaf_eq_of_nonvanishingLocus_eq_top {σ τ : Γ(M.obj, ⊤)}
    (hσ : letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
      ((Scheme.Modules.pushforward E.structureMap).obj M.obj).nonvanishingLocus (U := ⊤) σ = ⊤)
    (hτ : letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
      ((Scheme.Modules.pushforward E.structureMap).obj M.obj).nonvanishingLocus (U := ⊤) τ = ⊤) :
    M.zeroIdealSheaf σ = M.zeroIdealSheaf τ := by
  let := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
  let N := (Scheme.Modules.pushforward E.structureMap).obj M.obj
  -- As in the statement, a section of `M` over `⊤` is by definition a section of `π_* M`.
  let σN : Γ(N, ⊤) := σ
  let τN : Γ(N, ⊤) := τ
  -- Two bases of the line bundle `π_* M` differ by a unit of `Γ(S, ⊤)`, which acts on sections of
  -- `M` through `π`: that is the module structure of the direct image, so `hu` is `ha`.
  obtain ⟨a, ha⟩ := Scheme.Modules.exists_units_smul_eq_of_nonvanishingLocus_eq
    (M := N) (s := σN) (t := τN) hσ hτ
  let u : Γ(E.carrier, ⊤)ˣ := Units.map (E.structureMap.app ⊤).hom.toMonoidHom a
  have hu : (u : Γ(E.carrier, ⊤)) • τ = σ := ha
  rw [← hu, M.zeroIdealSheaf_units_smul]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
