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
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.PositiveDegree
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Local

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
  (`TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusSection_pullback_comp`);
* two bases of `π_* M` have the same zero scheme
  (`EllipticCurveGeom.zeroIdealSheaf_eq_of_nonvanishingLocus_pushforward_eq_top`),
  so they cut out the same section of `π`
  (`EllipticCurveGeom.zeroLocusSection_eq_of_nonvanishingLocus_pushforward_eq_top`);
* every point of `S` has an open neighbourhood over which the pullback of `M` has a basis
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_forall_pullbackSections_fiberι_ne_zero`).
  Without a global basis, the zero schemes of these local bases of `π_* M` glue to the divisor
  `[P]` of a section `P` of `π`, the section of `M`
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.degreeOneSection`). Over every base change of `E`
  on which a section of the pullback of `M` is nonzero on every fibre, `P` is the section that
  this basis cuts out
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.zeroLocusSection_comp_eq_comp_degreeOneSection`),
  and `P` is the only morphism that locally agrees with the sections cut out by local bases
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.eq_degreeOneSection_of_zeroLocusSection_comp_eq`).
  It commutes with arbitrary base change
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.degreeOneSection_pullback_comp`) and only depends on
  the isomorphism class of `M`
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.degreeOneSection_congr`);
* tensoring `M` with a line bundle pulled back from `S` does not change its section
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.degreeOneSection_eq_of_mk_eq_mul_pullback`).
  Thus the section depends only on its relative Picard class;
* it descends along effective epimorphisms `p : T ⟶ S` such as fppf covers. Let `g : E' ⟶ E` be a
  morphism over `p` from an elliptic curve `E'` over `T`, and let `k₁, k₂ : E'' ⟶ E'` exhibit an
  elliptic curve `E''` over `T ×_S T` as the base change of `E'` along the two projections, with
  `k₁ ≫ g = k₂ ≫ g`. If the pullbacks along `k₁` and `k₂` of a line bundle of fibre degree one on
  `E'` are isomorphic, its section followed by `g` is `p` followed by a unique section of `E`
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.existsUnique_comp_eq_degreeOneSection_comp`).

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

The section of `M` is glued from an open cover of `S` with a generator of `π_* M` on each member
`U`. The base change isomorphism carries it to a basis of the direct image of the pullback of `M`
to the base change of `E` to `U`, which cuts out a section there. Any two bases over the same
morphism `T ⟶ S`, on any two base changes, cut out the same morphism `T ⟶ E`, since the comparison
isomorphism of the base changes carries one basis to another basis of the same invertible direct
image. This gives both the agreement on overlaps and the characterisation by arbitrary bases.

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
  exact Scheme.Modules.mem_nonvanishingLocus_pushforward_iff _ _ σ

/-- **A section is a basis of the direct image exactly when it is nonzero on every fibre.** Let
`M` have degree one on every fibre of the elliptic curve `π : E ⟶ S`. A global section `σ` of `M`
is a basis of the line bundle `π_* M` if and only if its restriction to every fibre of `π` is
nonzero. -/
theorem nonvanishingLocus_pushforward_eq_top_iff (σ : Γ(M.obj, ⊤)) :
    letI := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
    ((Scheme.Modules.pushforward E.structureMap).obj M.obj).nonvanishingLocus (U := ⊤) σ = ⊤ ↔
      ∀ s : S, (E.structureMap.fiberι s).pullbackSections M.obj ⊤ σ ≠ 0 := by
  let := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
  refine ⟨fun h s ↦ (E.mem_nonvanishingLocus_pushforward_iff hM σ s).1 (by simp [h]),
    fun h ↦ eq_top_iff.2 fun s _ ↦ (E.mem_nonvanishingLocus_pushforward_iff hM σ s).2 (h s)⟩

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

/-! ### The section of a line bundle of fibre degree one -/

section DegreeOneSection

variable {E}

include hM in
/-- On a base change of `E`, the pullback of a line bundle of fibre degree one has fibre degree
one. -/
theorem eulerDegree_fiber_pullback_eq_one {T : Scheme.{u}} {E' : EllipticCurveGeom T}
    {g : E'.carrier ⟶ E.carrier} {t : T ⟶ S}
    (H : IsPullback g E'.structureMap E.structureMap t) (y : T) :
    letI := E'.structureMap.fiberOverSpecResidueField y
    ((InvertibleSheaf.pullback (E'.structureMap.fiberι y)).obj
      ((InvertibleSheaf.pullback g).obj M)).eulerDegree (T.residueField y) = 1 :=
  (H.eulerDegree_fiber_pullback M y).trans (hM (t y))

-- `Q : T ⟶ E` is cut out over `t : T ⟶ S` by a basis: on some base change of `E` along `t`, the
-- lift of `Q` is the section cut out by a section of the pullback of `M` nonzero on every fibre.
private def IsZeroLocusOver {T : Scheme.{u}} (t : T ⟶ S) (Q : T ⟶ E.carrier) : Prop :=
  ∃ (E' : EllipticCurveGeom T) (g : E'.carrier ⟶ E.carrier)
    (H : IsPullback g E'.structureMap E.structureMap t)
    (σ : Γ(((InvertibleSheaf.pullback g).obj M).obj, ⊤))
    (hσ : ∀ y : T, (E'.structureMap.fiberι y).pullbackSections _ ⊤ σ ≠ 0),
    Q = ((InvertibleSheaf.pullback g).obj M).zeroLocusSection E'.structureMap hσ
      (eulerDegree_fiber_pullback_eq_one hM H) ≫ g

variable {hM} {T T' : Scheme.{u}} {t : T ⟶ S}

-- A morphism cut out by a basis over `t` lies over `t`.
private theorem IsZeroLocusOver.comp_structureMap {Q : T ⟶ E.carrier}
    (h : IsZeroLocusOver hM t Q) : Q ≫ E.structureMap = t := by
  obtain ⟨E', g, H, σ, hσ, rfl⟩ := h
  rw [Category.assoc, H.w, InvertibleSheaf.zeroLocusSection_comp_assoc]

-- On a base change `E'` of `E`, a section `σ` of a line bundle isomorphic to the pullback of `M` by
-- `α`, nonzero on every fibre, cuts out the same section as its image under `α`.
private theorem exists_zeroLocusSection_hom_app {E' : EllipticCurveGeom T}
    {g : E'.carrier ⟶ E.carrier} (H : IsPullback g E'.structureMap E.structureMap t)
    {L : InvertibleSheaf E'.carrier} (α : L.obj ≅ ((InvertibleSheaf.pullback g).obj M).obj)
    {σ : Γ(L.obj, ⊤)} (hσ : ∀ y : T, (E'.structureMap.fiberι y).pullbackSections _ ⊤ σ ≠ 0)
    (hL : ∀ y : T, letI := E'.structureMap.fiberOverSpecResidueField y
      ((InvertibleSheaf.pullback (E'.structureMap.fiberι y)).obj L).eulerDegree
        (T.residueField y) = 1) :
    ∃ hτ : ∀ y : T, (E'.structureMap.fiberι y).pullbackSections _ ⊤ (α.hom.app ⊤ σ) ≠ 0,
      ((InvertibleSheaf.pullback g).obj M).zeroLocusSection E'.structureMap hτ
        (eulerDegree_fiber_pullback_eq_one hM H) = L.zeroLocusSection E'.structureMap hσ hL :=
  have hτ (y : T) := ((E'.structureMap.fiberι y).pullbackSections_hom_app_eq_zero_iff _ ⊤ α σ).not.2
    (hσ y)
  ⟨hτ, L.zeroLocusSection_hom_app _ hσ hL α hτ _⟩

-- A morphism cut out by such a section `σ`, followed by `g`, is cut out by a basis over `t`.
private theorem isZeroLocusOver_of_iso {E' : EllipticCurveGeom T}
    {g : E'.carrier ⟶ E.carrier} (H : IsPullback g E'.structureMap E.structureMap t)
    {L : InvertibleSheaf E'.carrier} (α : L.obj ≅ ((InvertibleSheaf.pullback g).obj M).obj)
    {σ : Γ(L.obj, ⊤)} (hσ : ∀ y : T, (E'.structureMap.fiberι y).pullbackSections _ ⊤ σ ≠ 0)
    (hL : ∀ y : T, letI := E'.structureMap.fiberOverSpecResidueField y
      ((InvertibleSheaf.pullback (E'.structureMap.fiberι y)).obj L).eulerDegree
        (T.residueField y) = 1) :
    IsZeroLocusOver hM t (L.zeroLocusSection E'.structureMap hσ hL ≫ g) :=
  have ⟨hτ, h⟩ := exists_zeroLocusSection_hom_app (hM := hM) H α hσ hL
  ⟨E', g, H, _, hτ, by rw [h]⟩

-- Two morphisms cut out by bases over the same `t` are equal: on a common base change both are
-- cut out by bases of the same invertible direct image.
private theorem IsZeroLocusOver.eq {Q₁ Q₂ : T ⟶ E.carrier} (h₁ : IsZeroLocusOver hM t Q₁)
    (h₂ : IsZeroLocusOver hM t Q₂) : Q₁ = Q₂ := by
  obtain ⟨E₁, g₁, H₁, σ₁, hσ₁, rfl⟩ := h₁
  obtain ⟨E₂, g₂, H₂, σ₂, hσ₂, rfl⟩ := h₂
  -- the comparison isomorphism `E₁ ⟶ E₂` of the two base changes, over `𝟙 T`
  let e := baseChangeLift H₂ H₁.toCommSq (Category.id_comp t)
  have He : IsPullback e E₁.structureMap E₂.structureMap (𝟙 T) :=
    isPullback_baseChangeLift H₂ H₁ (Category.id_comp t)
  have he : e ≫ g₂ = g₁ := baseChangeLift_fst H₂ H₁.toCommSq (Category.id_comp t)
  let L₂ := (InvertibleSheaf.pullback g₂).obj M
  have key := L₂.zeroLocusSection_pullback_comp E₂.structureMap hσ₂
    (eulerDegree_fiber_pullback_eq_one hM H₂) He
  rw [Category.id_comp] at key
  rw [← key, Category.assoc, he]
  congr 1
  -- identify the pullback of `L₂` along `e` with the pullback of `M` along `g₁`
  obtain ⟨hτ, h⟩ := exists_zeroLocusSection_hom_app (hM := hM) H₁
    ((Scheme.Modules.pullbackComp e g₂).app M.obj ≪≫ (Scheme.Modules.pullbackCongr he).app M.obj)
    (σ := e.pullbackSections L₂.obj ⊤ σ₂)
    (fun y ↦ (L₂.pullbackSections_fiberι_ne_zero_iff_of_isPullback E₂.structureMap He σ₂ y).2
      (hσ₂ _))
    (fun y ↦ (He.eulerDegree_fiber_pullback L₂ y).trans (eulerDegree_fiber_pullback_eq_one hM H₂ _))
  have hL₁ := eulerDegree_fiber_pullback_eq_one hM H₁
  rw [← h]
  exact E₁.zeroLocusSection_eq_of_nonvanishingLocus_pushforward_eq_top hL₁
    ((E₁.nonvanishingLocus_pushforward_eq_top_iff hL₁ σ₁).2 hσ₁)
    ((E₁.nonvanishingLocus_pushforward_eq_top_iff hL₁ _).2 hτ)

-- A morphism cut out by a basis over `t` restricts to one cut out by a basis over `k ≫ t`.
private theorem IsZeroLocusOver.comp {Q : T ⟶ E.carrier} (h : IsZeroLocusOver hM t Q)
    (k : T' ⟶ T) : IsZeroLocusOver hM (k ≫ t) (k ≫ Q) := by
  obtain ⟨E', g, H, σ, hσ, rfl⟩ := h
  let g' := (E'.baseChangeIso k).hom ≫ pullback.fst E'.structureMap k
  have H' : IsPullback g' (E'.baseChange k).structureMap E'.structureMap k :=
    E'.isPullback_baseChange k
  let L := (InvertibleSheaf.pullback g).obj M
  have key := L.zeroLocusSection_pullback_comp E'.structureMap hσ
    (eulerDegree_fiber_pullback_eq_one hM H) H'
  rw [← Category.assoc k, ← key, Category.assoc]
  exact isZeroLocusOver_of_iso (H'.paste_horiz H) ((Scheme.Modules.pullbackComp g' g).app M.obj) _ _

variable (hM) in
include hM in
/-- **The direct image of a line bundle of fibre degree one has local bases.** Let `M` have degree
one on every fibre of the elliptic curve `π : E ⟶ S`. Every point `s` of `S` has an open
neighbourhood `U` such that the pullback of `M` to the base change of `E` to `U` has a section
nonzero on every fibre, that is, a basis of its direct image. -/
theorem exists_forall_pullbackSections_fiberι_ne_zero (s : S) :
    ∃ U : S.Opens, s ∈ U ∧ ∃ σ : Γ(((InvertibleSheaf.pullback
      ((E.baseChangeIso U.ι).hom ≫ pullback.fst E.structureMap U.ι)).obj M).obj, ⊤),
      ∀ y : U.toScheme, ((E.baseChange U.ι).structureMap.fiberι y).pullbackSections _ ⊤ σ ≠ 0 := by
  let := E.isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM
  let N := (Scheme.Modules.pushforward E.structureMap).obj M.obj
  obtain ⟨O, σ₀, hs⟩ := Scheme.Modules.exists_mem_nonvanishingLocus N s
  let U := N.nonvanishingLocus σ₀
  have H := E.isPullback_baseChange U.ι
  have hM' := eulerDegree_fiber_pullback_eq_one hM H
  have hO : ⊤ ≤ U.ι ⁻¹ᵁ O := by
    rw [← U.ι_preimage_self]
    exact Scheme.Hom.preimage_mono _ (Scheme.Modules.nonvanishingLocus_le σ₀)
  -- the generator `σ₀` restricted to `U`, a basis of `U.ι^* π_* M`
  let σ₁ := U.ι.pullbackSectionsLE N O ⊤ hO σ₀
  have h₁ : ((Scheme.Modules.pullback U.ι).obj N).nonvanishingLocus σ₁ = ⊤ := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq, U.ι_preimage_self]
  -- the base change isomorphism carries it to a basis of the direct image of the pullback of `M`
  have := E.isIso_pushforwardBaseChange_app_of_forall_eulerDegree_fiber_pos M
    (fun s ↦ by rw [hM s]; exact one_pos) H
  let φ := asIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app M.obj)
  -- the invertibility instances, stated for the composite functors of the source and target of
  -- `pushforwardBaseChange` so that instance search finds them for `φ`
  have : SheafOfModules.isInvertible U
      ((Scheme.Modules.pushforward E.structureMap ⋙ Scheme.Modules.pullback U.ι).obj M.obj) :=
    SheafOfModules.isInvertible_pullback U.ι N
  have : SheafOfModules.isInvertible U ((Scheme.Modules.pullback _ ⋙
      Scheme.Modules.pushforward (E.baseChange U.ι).structureMap).obj M.obj) :=
    (E.baseChange U.ι).isInvertible_pushforward_of_forall_eulerDegree_fiber_eq_one hM'
  have h₂ := (Scheme.Modules.nonvanishingLocus_hom_app φ σ₁).trans h₁
  -- `φ.hom.app ⊤ σ₁` is a section of the pushforward of the pullback of `M`, which is by definition
  -- a global section of the pullback of `M`
  let σ : Γ(((InvertibleSheaf.pullback
    ((E.baseChangeIso U.ι).hom ≫ pullback.fst E.structureMap U.ι)).obj M).obj, ⊤) :=
    φ.hom.app ⊤ σ₁
  exact ⟨U, hs, σ, ((E.baseChange U.ι).nonvanishingLocus_pushforward_eq_top_iff hM' σ).1 h₂⟩

variable (hM) in
-- Around every point of `S` there is an open over which `E` has a morphism cut out by a basis.
private theorem exists_isZeroLocusOver (s : S) :
    ∃ U : S.Opens, s ∈ U ∧ ∃ Q : U.toScheme ⟶ E.carrier, IsZeroLocusOver hM U.ι Q :=
  have ⟨U, hs, σ, hσ⟩ := exists_forall_pullbackSections_fiberι_ne_zero hM s
  ⟨U, hs, _, E.baseChange U.ι, _, E.isPullback_baseChange U.ι, σ, hσ, rfl⟩

variable (hM) in
-- The open cover of `S` by the opens of `exists_isZeroLocusOver`.
private noncomputable def zeroLocusCover : S.OpenCover :=
  Scheme.Cover.mkOfCovers S (fun s ↦ (exists_isZeroLocusOver hM s).choose.toScheme)
    (fun s ↦ (exists_isZeroLocusOver hM s).choose.ι)
    fun s ↦ ⟨s, show s ∈ Set.range (exists_isZeroLocusOver hM s).choose.ι by
      rw [Scheme.Opens.range_ι]; exact (exists_isZeroLocusOver hM s).choose_spec.1⟩

variable (hM) in
-- The morphism cut out by a basis over a member of the cover.
private noncomputable def zeroLocusPiece (s : S) : (zeroLocusCover hM).X s ⟶ E.carrier :=
  (exists_isZeroLocusOver hM s).choose_spec.2.choose

variable (hM) in
private theorem isZeroLocusOver_zeroLocusPiece (s : S) :
    IsZeroLocusOver hM ((zeroLocusCover hM).f s) (zeroLocusPiece hM s) :=
  (exists_isZeroLocusOver hM s).choose_spec.2.choose_spec

variable (hM) in
-- The pieces agree on the overlaps, both being cut out by bases over the same morphism.
private theorem zeroLocusPiece_compat (a b : S) :
    pullback.fst ((zeroLocusCover hM).f a) ((zeroLocusCover hM).f b) ≫ zeroLocusPiece hM a =
      pullback.snd _ _ ≫ zeroLocusPiece hM b :=
  ((isZeroLocusOver_zeroLocusPiece hM a).comp _).eq <| by
    rw [pullback.condition]
    exact (isZeroLocusOver_zeroLocusPiece hM b).comp _

variable (E) (hM) in
/-- **The section of a line bundle of fibre degree one.** Let `M` be a line bundle of degree one
on every fibre of the elliptic curve `π : E ⟶ S`. Then `π_* M` is a line bundle on `S`, and the
zero schemes of its local bases glue to the divisor `[P]` of a section `P` of `π`: over every base
change of `E` on which a section of the pullback of `M` is nonzero on every fibre, `P` is the
section cut out by it (`zeroLocusSection_comp_eq_comp_degreeOneSection`). When `π_* M` has a global
basis this is `InvertibleSheaf.zeroLocusSection` (`degreeOneSection_eq_zeroLocusSection`); in
general `π_* M` is only locally free. -/
noncomputable def degreeOneSection : S ⟶ E.carrier :=
  (zeroLocusCover hM).glueMorphisms (zeroLocusPiece hM) (zeroLocusPiece_compat hM)

variable (hM) in
-- The glued section is cut out by a basis over every member of the cover.
private theorem isZeroLocusOver_comp_degreeOneSection (s : S) :
    IsZeroLocusOver hM ((zeroLocusCover hM).f s) ((zeroLocusCover hM).f s ≫
      E.degreeOneSection hM) := by
  rw [degreeOneSection, Scheme.Cover.ι_glueMorphisms (zeroLocusCover hM) (zeroLocusPiece hM)
    (zeroLocusPiece_compat hM) s]
  exact isZeroLocusOver_zeroLocusPiece hM s

-- Every morphism cut out by a basis over `t` is `t` followed by the glued section.
private theorem IsZeroLocusOver.eq_comp_degreeOneSection {Q : T ⟶ E.carrier}
    (h : IsZeroLocusOver hM t Q) : Q = t ≫ E.degreeOneSection hM :=
  Scheme.Cover.hom_ext ((zeroLocusCover hM).pullback₁ t) _ _ fun s ↦ by
    refine (h.comp _).eq ?_
    rw [← Category.assoc, ← (zeroLocusCover hM).pullbackHom_map t s, Category.assoc]
    exact (isZeroLocusOver_comp_degreeOneSection hM s).comp _

-- A morphism cut out by a basis of the pullback of `M` to a base change `E'` of `E`, followed by
-- the projection to `E`, is cut out by a basis.
private theorem IsZeroLocusOver.comp_of_isPullback {E' : EllipticCurveGeom T}
    {g : E'.carrier ⟶ E.carrier} (H : IsPullback g E'.structureMap E.structureMap t)
    {t' : T' ⟶ T} {Q : T' ⟶ E'.carrier}
    (h : IsZeroLocusOver (eulerDegree_fiber_pullback_eq_one hM H) t' Q) :
    IsZeroLocusOver hM (t' ≫ t) (Q ≫ g) := by
  obtain ⟨E'', g', H', σ, hσ, rfl⟩ := h
  rw [Category.assoc]
  exact isZeroLocusOver_of_iso (H'.paste_horiz H) ((Scheme.Modules.pullbackComp g' g).app M.obj) _ _

-- Cut out by a basis is invariant under isomorphisms of line bundles.
private theorem IsZeroLocusOver.of_iso {M' : InvertibleSheaf E.carrier} (e : M.obj ≅ M'.obj)
    (hM' : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M').eulerDegree
        (S.residueField s) = 1)
    {Q : T ⟶ E.carrier} (h : IsZeroLocusOver hM t Q) : IsZeroLocusOver hM' t Q := by
  obtain ⟨E', g, H, σ, hσ, rfl⟩ := h
  exact isZeroLocusOver_of_iso (M := M') (hM := hM') H ((Scheme.Modules.pullback g).mapIso e) _ _

variable (hM)

/-- **The section of a line bundle of fibre degree one is a section.** -/
@[reassoc (attr := simp)]
theorem degreeOneSection_comp : E.degreeOneSection hM ≫ E.structureMap = 𝟙 S :=
  (zeroLocusCover hM).hom_ext _ _ fun s ↦ by
    rw [← Category.assoc, (isZeroLocusOver_comp_degreeOneSection hM s).comp_structureMap,
      Category.comp_id]

/-- **The section of a line bundle of fibre degree one is cut out by every basis.** Let
`g : E' ⟶ E` exhibit the elliptic curve `E'` over `T` as the base change of `E` along `t : T ⟶ S`,
and let `σ` be a section of the pullback of `M` to `E'` that is nonzero on every fibre, that is, a
basis of its direct image. Then the section of `E'` cut out by `σ` is the base change of the
section of `M`. -/
theorem zeroLocusSection_comp_eq_comp_degreeOneSection {E' : EllipticCurveGeom T}
    {g : E'.carrier ⟶ E.carrier} (H : IsPullback g E'.structureMap E.structureMap t)
    {σ : Γ(((InvertibleSheaf.pullback g).obj M).obj, ⊤)}
    (hσ : ∀ y : T, (E'.structureMap.fiberι y).pullbackSections _ ⊤ σ ≠ 0) :
    ((InvertibleSheaf.pullback g).obj M).zeroLocusSection E'.structureMap hσ
        (eulerDegree_fiber_pullback_eq_one hM H) ≫ g =
      t ≫ E.degreeOneSection hM :=
  IsZeroLocusOver.eq_comp_degreeOneSection ⟨E', g, H, σ, hσ, rfl⟩

/-- **A global basis cuts out the section of a line bundle of fibre degree one.** If a global
section `σ` of `M` is nonzero on every fibre of `π`, that is, a basis of `π_* M`, the section of
`M` is the section cut out by `σ`. -/
theorem degreeOneSection_eq_zeroLocusSection {σ : Γ(M.obj, ⊤)}
    (hσ : ∀ s : S, (E.structureMap.fiberι s).pullbackSections M.obj ⊤ σ ≠ 0) :
    E.degreeOneSection hM = M.zeroLocusSection E.structureMap hσ hM := by
  have H : IsPullback (𝟙 E.carrier) E.structureMap E.structureMap (𝟙 S) := .id_horiz _
  let α : ((InvertibleSheaf.pullback (𝟙 E.carrier)).obj M).obj ≅ M.obj :=
    (Scheme.Modules.pullbackId E.carrier).app M.obj
  have hτ (s : S) : (E.structureMap.fiberι s).pullbackSections _ ⊤
      (Scheme.Hom.pullbackSections (𝟙 E.carrier) M.obj ⊤ σ) ≠ 0 :=
    (M.pullbackSections_fiberι_ne_zero_iff_of_isPullback E.structureMap H σ s).2 (hσ s)
  have key := zeroLocusSection_comp_eq_comp_degreeOneSection hM H hτ
  rw [Category.comp_id, Category.id_comp] at key
  have hα : α.hom.app ⊤ (Scheme.Hom.pullbackSections (𝟙 E.carrier) M.obj ⊤ σ) = σ :=
    Scheme.Hom.pullbackSections_id M.obj ⊤ σ
  have he (s : S) : (E.structureMap.fiberι s).pullbackSections M.obj ⊤
      (α.hom.app ⊤ (Scheme.Hom.pullbackSections (𝟙 E.carrier) M.obj ⊤ σ)) ≠ 0 := by
    rw [hα]; exact hσ s
  rw [← key]
  exact (((InvertibleSheaf.pullback (𝟙 E.carrier)).obj M).zeroLocusSection_hom_app _ _ _ α
    he hM).symm.trans (M.zeroLocusSection_congr _ he hM hσ (by rw [hα]))

/-- **The section of a line bundle of fibre degree one is unique.** Let `M` have degree one on
every fibre of the elliptic curve `π : E ⟶ S`. If a morphism `P : S ⟶ E` agrees, around every point
of `S`, with the section cut out by a basis of the pullback of `M` to the base change of `E` to an
open neighbourhood, as provided by `exists_forall_pullbackSections_fiberι_ne_zero`, then `P` is the
section of `M`. -/
theorem eq_degreeOneSection_of_zeroLocusSection_comp_eq {P : S ⟶ E.carrier}
    (hP : ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ ∃ (σ : Γ(((InvertibleSheaf.pullback
      ((E.baseChangeIso U.ι).hom ≫ pullback.fst E.structureMap U.ι)).obj M).obj, ⊤))
      (hσ : ∀ y : U.toScheme,
        ((E.baseChange U.ι).structureMap.fiberι y).pullbackSections _ ⊤ σ ≠ 0),
      ((InvertibleSheaf.pullback ((E.baseChangeIso U.ι).hom ≫ pullback.fst E.structureMap U.ι)).obj
        M).zeroLocusSection (E.baseChange U.ι).structureMap hσ
          (eulerDegree_fiber_pullback_eq_one hM (E.isPullback_baseChange U.ι)) ≫
        (E.baseChangeIso U.ι).hom ≫ pullback.fst E.structureMap U.ι = U.ι ≫ P) :
    P = E.degreeOneSection hM :=
  Scheme.hom_ext_of_forall _ _ fun s ↦
    have ⟨U, hs, σ, hσ, h⟩ := hP s
    ⟨U, hs, by
      rw [← h, zeroLocusSection_comp_eq_comp_degreeOneSection hM (E.isPullback_baseChange U.ι)]⟩

/-- **The section of a line bundle of fibre degree one commutes with base change.** Let
`g : E' ⟶ E` exhibit the elliptic curve `E'` over `T` as the base change of `E` along `t : T ⟶ S`.
The section of the pullback of `M` to `E'` is the base change of the section of `M`. -/
theorem degreeOneSection_pullback_comp {E' : EllipticCurveGeom T} {g : E'.carrier ⟶ E.carrier}
    (H : IsPullback g E'.structureMap E.structureMap t) :
    E'.degreeOneSection (eulerDegree_fiber_pullback_eq_one hM H) ≫ g =
      t ≫ E.degreeOneSection hM :=
  have hM' := eulerDegree_fiber_pullback_eq_one hM H
  (zeroLocusCover hM').hom_ext _ _ fun s ↦ by
    rw [← Category.assoc, ← Category.assoc]
    exact ((isZeroLocusOver_comp_degreeOneSection hM' s).comp_of_isPullback
      H).eq_comp_degreeOneSection

/-- **The section of a line bundle of fibre degree one only depends on its isomorphism class.** -/
theorem degreeOneSection_congr {M' : InvertibleSheaf E.carrier} (e : M.obj ≅ M'.obj)
    (hM' : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M').eulerDegree
        (S.residueField s) = 1) :
    E.degreeOneSection hM = E.degreeOneSection hM' :=
  (zeroLocusCover hM).hom_ext _ _ fun s ↦
    ((isZeroLocusOver_comp_degreeOneSection hM s).of_iso e hM').eq_comp_degreeOneSection

/-- **Twisting by a line bundle from the base preserves the associated section.** If two line
bundles of fibre degree one differ in the Picard group by a pullback from the base, they cut out
the same section of the elliptic curve. No triviality hypothesis on the base line bundle is
needed: its local trivializations suffice, even over a nonreduced base. -/
theorem degreeOneSection_eq_of_mk_eq_mul_pullback {M' : InvertibleSheaf E.carrier}
    (hM' : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M').eulerDegree
        (S.residueField s) = 1)
    (c : LineBundleClass S)
    (h : LineBundleClass.mk M' =
      LineBundleClass.mk M * LineBundleClass.pullback E.structureMap c) :
    E.degreeOneSection hM' = E.degreeOneSection hM := by
  obtain ⟨N, rfl⟩ := LineBundleClass.mk_surjective c
  apply Scheme.hom_ext_of_forall
  intro s
  obtain ⟨U, e, hs⟩ := Scheme.Modules.exists_mem_trivialization N.obj s
  refine ⟨U, hs, ?_⟩
  let E' := E.baseChange U.ι
  let g := (E.baseChangeIso U.ι).hom ≫ pullback.fst E.structureMap U.ι
  have H : IsPullback g E'.structureMap E.structureMap U.ι :=
    E.isPullback_baseChange U.ι
  have hc : LineBundleClass.pullback g
      (LineBundleClass.pullback E.structureMap (LineBundleClass.mk N)) = 1 := by
    rw [LineBundleClass.pullback_comp, H.w,
      ← LineBundleClass.pullback_comp E'.structureMap U.ι,
      LineBundleClass.pullback_ι_mk_eq_one e, LineBundleClass.pullback_one]
  have he : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj M') =
      LineBundleClass.mk ((InvertibleSheaf.pullback g).obj M) := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, h,
      LineBundleClass.pullback_mul, hc, mul_one]
  obtain ⟨a⟩ := LineBundleClass.mk_eq_mk_iff.mp he
  rw [← degreeOneSection_pullback_comp hM' H, ← degreeOneSection_pullback_comp hM H,
    E'.degreeOneSection_congr (eulerDegree_fiber_pullback_eq_one hM' H) a
      (eulerDegree_fiber_pullback_eq_one hM H)]

/-- **The section of a line bundle of fibre degree one descends.** Let `p : T ⟶ S` be an effective
epimorphism of schemes, such as an fppf or fpqc cover, and let `g : E' ⟶ E` be a morphism over `p`
from an elliptic curve `E'` over `T`, typically exhibiting `E'` as the base change of `E` along `p`.
Let `k₁, k₂ : E'' ⟶ E'` exhibit an elliptic curve `E''` over `T ×_S T` as the base change of `E'`
along the two projections, such that the two identifications agree after composing with `g`
(`k₁ ≫ g = k₂ ≫ g`). Let `M'` be a line bundle of degree one on every fibre of `E'` whose pullbacks
along `k₁` and `k₂` are isomorphic, by an isomorphism on which no cocycle condition is imposed.
Then there is a unique section `P` of `E` such that `p ≫ P` is the section of `M'` followed by
`g`. -/
theorem existsUnique_comp_eq_degreeOneSection_comp {T : Scheme.{u}} (p : T ⟶ S) [EffectiveEpi p]
    {E' : EllipticCurveGeom T} {g : E'.carrier ⟶ E.carrier}
    (H : CommSq g E'.structureMap E.structureMap p) {M' : InvertibleSheaf E'.carrier}
    (hM' : ∀ y : T, letI := E'.structureMap.fiberOverSpecResidueField y
      ((InvertibleSheaf.pullback (E'.structureMap.fiberι y)).obj M').eulerDegree
        (T.residueField y) = 1)
    {E'' : EllipticCurveGeom (pullback p p)} {k₁ k₂ : E''.carrier ⟶ E'.carrier}
    (H₁ : IsPullback k₁ E''.structureMap E'.structureMap (pullback.fst p p))
    (H₂ : IsPullback k₂ E''.structureMap E'.structureMap (pullback.snd p p))
    (hk : k₁ ≫ g = k₂ ≫ g)
    (e : ((InvertibleSheaf.pullback k₁).obj M').obj ≅ ((InvertibleSheaf.pullback k₂).obj M').obj) :
    ∃! P : S ⟶ E.carrier, P ≫ E.structureMap = 𝟙 S ∧
      p ≫ P = E'.degreeOneSection hM' ≫ g := by
  let Q := E'.degreeOneSection hM' ≫ g
  -- the two pullbacks of `Q` to `T ×_S T` agree
  have hQ : pullback.fst p p ≫ Q = pullback.snd p p ≫ Q := by
    simp only [Q, ← Category.assoc,
      ← degreeOneSection_pullback_comp hM' H₁, ← degreeOneSection_pullback_comp hM' H₂,
      E''.degreeOneSection_congr _ e (eulerDegree_fiber_pullback_eq_one hM' H₂)]
    rw [Category.assoc, hk, Category.assoc]
  have he {Z : Scheme.{u}} (a b : Z ⟶ T) (hab : a ≫ p = b ≫ p) : a ≫ Q = b ≫ Q := by
    simpa using pullback.lift a b hab ≫= hQ
  refine ⟨EffectiveEpi.desc p Q he, ⟨?_, EffectiveEpi.fac p Q he⟩,
    fun P hP ↦ EffectiveEpi.uniq p Q he P hP.2⟩
  rw [← cancel_epi p, ← Category.assoc, EffectiveEpi.fac p Q he, Category.comp_id, Category.assoc,
    H.w, degreeOneSection_comp_assoc]

end DegreeOneSection

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
