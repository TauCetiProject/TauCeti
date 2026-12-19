/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Existence
import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings
import TauCeti.RingTheory.Kaehler.Conormal

/-!
# Algebraic normal crossings charts of absolute and relative normal crossings divisors

Let `X` be a smooth scheme over a field `k` and `D` a strict normal crossings divisor on `X`. At a
point `x` the components of `D` through `x` have local equations forming part of a regular system
of parameters of `𝒪_{X,x}`, and `D` is locally their product
(`AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings.exists_stalkIdeal_eq_span_prod`).
Completing these equations to functions whose differentials form a basis of the fibre of the
differentials at `x` gives an étale map to affine space on a neighbourhood of `x`, in which `D` is
the product of the first coordinates. This file proves that every point `x` whose residue field is
formally smooth over `k` has an affine open neighbourhood `U` on which `D` has an algebraic normal
crossings chart `TauCeti.SmoothPair.AlgebraicChart`
(`AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings.exists_algebraicChart`). Over a
perfect field this holds at every point
(`IsStrictNormalCrossings.exists_algebraicChart_of_perfectField`, in the namespace
`AlgebraicGeometry.Scheme.IdealSheafData`): the residue fields of `X` are essentially of finite
type, hence formally smooth, over a perfect field.

The ideal of `D`, not merely its support, is the product of the boundary coordinates in the chart.

Without any assumption on the residue field or on `k`, every relative strict normal crossings
divisor admits such Zariski-local charts (`IsRelativeStrictNormalCrossings.exists_algebraicChart`),
is reduced (`IsRelativeStrictNormalCrossings.isReduced`), and is effective Cartier
(`IsRelativeStrictNormalCrossings.isEffectiveCartier`). Allowing self-crossings, a divisor with
quasi-compact support on a smooth `k`-scheme is a relative normal crossings divisor if and only if
every point lies in the image of an étale morphism from `Spec R` pulling it back to the boundary
of an algebraic normal crossings chart
(`isRelativeNormalCrossings_iff_forall_exists_etale_algebraicChart`). In particular, every relative
normal crossings divisor over a field is reduced (`IsRelativeNormalCrossings.isReduced`) and
effective Cartier (`IsRelativeNormalCrossings.isEffectiveCartier`).

## References

* [Stacks Project, Definition 41.21.4 (0BSF)](https://stacks.math.columbia.edu/tag/0BSF)
  defines absolute normal crossings étale locally. Here the relative condition uses that
  same locality, with smooth strata of prescribed relative dimensions over the base.
* [The Stacks Project, Definition 41.21.1 (0BI9)](https://stacks.math.columbia.edu/tag/0BI9) and
  [Lemma 41.21.2 (0BIA)](https://stacks.math.columbia.edu/tag/0BIA): strict normal crossings
  divisors through regular parameters.
* [The Stacks Project, Lemma 29.37.15 (02GU)](https://stacks.math.columbia.edu/tag/02GU): on a
  scheme smooth over the base, étale coordinates from functions whose differentials form a basis
  of the fibre of the differentials at a point; its ring-level form is
  `Ideal.exists_etale_comp_aeval_of_linearIndependent_residueField`.
-/

public section

open CategoryTheory Opposite TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [Smooth (X ↘ Spec (.of k))]

private theorem exists_algebraicChart_of_exists_stalkIdeal_eq_span_prod
    {D : X.IdealSheafData} (x : X)
    (hgen : ∃ (r : ℕ) (f : Fin r → maximalIdeal (X.presheaf.stalk x)),
              LinearIndependent (ResidueField (X.presheaf.stalk x))
                (fun i ↦ (1 : ResidueField (X.presheaf.stalk x)) ⊗ₜ[X.presheaf.stalk x]
                  KaehlerDifferential.D k (X.presheaf.stalk x) (f i : X.presheaf.stalk x)) ∧
              D.stalkIdeal x = Ideal.span {∏ i, (f i : X.presheaf.stalk x)}) :
    ∃ V : X.affineOpens, x ∈ V.val ∧ Nonempty (TauCeti.SmoothPair.AlgebraicChart k
      ((X.baseRingToStructurePresheaf k).app (op V.val)).hom (D.ideal V)) := by
  obtain ⟨U₀, hU₀, hxU₀, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let U : X.affineOpens := ⟨U₀, hU₀⟩; let L := X.presheaf.stalk x
  let : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U.val)).hom.toAlgebra
  let : Algebra Γ(X, U) L := X.presheaf.algebra_section_stalk ⟨x, hxU₀⟩
  have := isScalarTower_base_section_stalk k X ⟨x, hxU₀⟩
  let q := (U.property.primeIdealOf ⟨x, hxU₀⟩).asIdeal
  have : IsLocalization.AtPrime L q := U.property.isLocalization_stalk ⟨x, hxU₀⟩
  have : Algebra.Smooth k Γ(X, U) := RingHom.smooth_algebraMap.mp
    (TauCeti.AlgebraicGeometry.smooth_baseRingToStructurePresheaf_app k U.property)
  have : Algebra.FormallySmooth k L := formallySmooth_stalk_of_smooth x
  obtain ⟨r, f, hli, hDx⟩ := hgen
  have hI : (D.ideal U).map (algebraMap Γ(X, U) L) = Ideal.span {∏ i, (f i : L)} := by
    rw [← hDx, D.stalkIdeal_eq_map U x hxU₀]; rfl
  obtain ⟨h, hh, hchart⟩ :=
    TauCeti.SmoothPair.exists_algebraicChart_of_linearIndependent_tmul_D (K := k) q _ f hli hI
  refine ⟨X.affineBasicOpen (U := U) h,
    (U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU₀⟩ h).mpr hh, ?_⟩
  have := U.property.isLocalization_basicOpen h
  obtain ⟨c, -⟩ := hchart Γ(X, X.basicOpen h)
  have hσ : (algebraMap Γ(X, U.val) Γ(X, X.basicOpen h)).comp (algebraMap k Γ(X, U.val)) =
      ((X.baseRingToStructurePresheaf k).app (op (X.basicOpen h))).hom := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp,
      ← NatTrans.naturality]; simp
  rw [show (D.ideal U).map (algebraMap Γ(X, U.val) Γ(X, X.basicOpen h)) =
      D.ideal (X.affineBasicOpen (U := U) h) from D.map_ideal_basicOpen U h, hσ] at c; exact ⟨c⟩

/-- **Strict normal crossings divisors have algebraic normal crossings charts.** Let `X` be smooth
over a field `k`, `D` a strict normal crossings divisor on `X`, and `x` a point whose residue
field is formally smooth over `k`, for instance any point when `k` is perfect. Then `x` has an
affine open neighbourhood `U` with an étale coordinate map `k[X₀, …, X_{n-1}] → Γ(X, U)` over `k`
under which the ideal of `D` on `U` is generated by the product of the first `r` coordinates. -/
theorem IsStrictNormalCrossings.exists_algebraicChart {D : X.IdealSheafData}
    (hD : D.IsStrictNormalCrossings) (x : X) [Algebra.FormallySmooth k (X.residueField x)] :
    ∃ U : X.affineOpens, x ∈ U.val ∧ Nonempty (TauCeti.SmoothPair.AlgebraicChart k
      ((X.baseRingToStructurePresheaf k).app (op U.val)).hom (D.ideal U)) := by
  refine exists_algebraicChart_of_exists_stalkIdeal_eq_span_prod x ?_
  have : Algebra.FormallySmooth k (ResidueField (X.presheaf.stalk x)) :=
  -- The scheme residue field is the residue field of its local ring by definition.
    ‹Algebra.FormallySmooth k (X.residueField x)›
  obtain ⟨r, f, hli, hDx⟩ := hD.exists_stalkIdeal_eq_span_prod x
  exact ⟨r, f,
    KaehlerDifferential.linearIndependent_tmul_D_of_linearIndependent_toCotangent hli, hDx⟩

/-- **Strict normal crossings divisors over a perfect field have algebraic normal crossings
charts.** Over a perfect field `k`, every point of a smooth `k`-scheme `X` has an affine open
neighbourhood on which a strict normal crossings divisor `D` has an algebraic normal crossings
chart: residue fields of `X`, being essentially of finite type over `k`, are formally smooth. -/
theorem IsStrictNormalCrossings.exists_algebraicChart_of_perfectField [PerfectField k]
    {D : X.IdealSheafData} (hD : D.IsStrictNormalCrossings) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.val ∧ Nonempty (TauCeti.SmoothPair.AlgebraicChart k
      ((X.baseRingToStructurePresheaf k).app (op U.val)).hom (D.ideal U)) := by
  have : Algebra.FiniteType (X.presheaf.stalk x) (X.residueField x) :=
    .of_surjective (Algebra.ofId _ _) (X.residue_surjective x)
  have : Algebra.EssFiniteType k (X.residueField x) := .comp k (X.presheaf.stalk x) _
  exact hD.exists_algebraicChart x

omit [Smooth (X ↘ Spec (.of k))] in
/-- **Relative strict normal crossings divisors have algebraic normal crossings charts over any
field.** Without assuming that `k` is perfect or that residue fields are formally smooth, every
point of a smooth `k`-scheme has an affine open neighbourhood `U` on which a relative strict normal
crossings divisor `D` admits an algebraic normal crossings chart over `k`. -/
theorem IsRelativeStrictNormalCrossings.exists_algebraicChart {D : X.IdealSheafData}
    (hD : D.IsRelativeStrictNormalCrossings (X ↘ Spec (.of k))) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.val ∧ Nonempty (TauCeti.SmoothPair.AlgebraicChart k
      ((X.baseRingToStructurePresheaf k).app (op U.val)).hom (D.ideal U)) := by
  have : Smooth (X ↘ Spec (.of k)) := hD.smooth
  refine exists_algebraicChart_of_exists_stalkIdeal_eq_span_prod x ?_
  let L := X.presheaf.stalk x; have := hD.isRegular
  obtain ⟨-, C, rfl, hC⟩ := (isRelativeStrictNormalCrossings_iff _).mp hD; classical
  obtain ⟨f₀, hf₀_comp, hf₀_li, hDx₀⟩ := hC.isTransverse.exists_stalkIdeal_eq_span x
  let e := Fintype.equivFin {i // x ∈ (C.comp i).support}
  let f : Fin _ → maximalIdeal L := f₀ ∘ e.symm
  refine ⟨_, f, ?_, by rw [hDx₀]; congr 2; exact (e.symm.prod_comp fun i ↦ (f₀ i : L)).symm⟩
  by_cases hJ : (Finset.univ.filter fun i ↦ x ∈ (C.comp i).support).Nonempty
  · let J := Finset.univ.filter fun i ↦ x ∈ (C.comp i).support
    have hxJ : x ∈ (C.stratum J).support := by simp [J, SNCData.support_stratum]
    have hspan : (C.stratum J).stalkIdeal x = Ideal.span (Set.range fun i ↦ (f i : L)) := by
      rw [C.stalkIdeal_stratum, Ideal.span_range_eq_iSup,
        show (⨆ i, Ideal.span {(f i : L)}) = ⨆ i : {i // x ∈ (C.comp i).support},
          Ideal.span {(f₀ i : L)} from
            Equiv.iSup_comp (g := fun i ↦ Ideal.span {(f₀ i : L)}) e.symm]
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [iSup_subtype']; exact iSup_congr fun i ↦ hf₀_comp i
    have hJle : (C.stratum J).stalkIdeal x ≤ maximalIdeal L := by
      rw [hspan, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact (f i).property
    have := hC.smooth_stratum hJ
    have : Algebra.FormallySmooth k (L ⧸ (C.stratum J).stalkIdeal x) :=
      formallySmooth_stalkQuotient_of_smooth_subscheme hxJ
    exact KaehlerDifferential.linearIndependent_tmul_D_of_formallySmooth_quotient
      ((C.stratum J).stalkIdeal x) hJle
      (t := fun i ↦ ⟨(f i : L), hspan ▸ Ideal.subset_span ⟨i, rfl⟩⟩)
      (hf₀_li.comp _ e.symm.injective)
  · have : IsEmpty {i // x ∈ (C.comp i).support} := ⟨fun i ↦ hJ ⟨i.val, by simpa using i.property⟩⟩
    have := e.symm.isEmpty; exact linearIndependent_empty_type

omit [Smooth (X ↘ Spec (.of k))] in
/-- **Relative strict normal crossings divisors over any field are reduced.** -/
theorem IsRelativeStrictNormalCrossings.isReduced {D : X.IdealSheafData}
    (hD : D.IsRelativeStrictNormalCrossings (X ↘ Spec (.of k))) : IsReduced D.subscheme := by
  have (y : D.subscheme) : _root_.IsReduced (D.subscheme.presheaf.stalk y) := by
    obtain ⟨U, hxU, ⟨c⟩⟩ := hD.exists_algebraicChart (D.subschemeι y)
    have hrad : (D.stalkIdeal (D.subschemeι y)).IsRadical := by
      rw [← Ideal.radical_eq_iff, D.stalkIdeal_eq_map U _ hxU,
        ← D.map_radical_ideal_germ U _ hxU, Ideal.radical_eq_iff.mpr c.isRadical]
    have := (Ideal.isRadical_iff_quotient_reduced _).mp hrad
    exact isReduced_of_injective (D.stalkQuotientStalkIdealEquiv y).symm.toRingHom
      (D.stalkQuotientStalkIdealEquiv y).symm.injective
  exact isReduced_of_isReduced_stalk D.subscheme

omit [Smooth (X ↘ Spec (.of k))] in
/-- **Relative strict normal crossings divisors over any field are effective Cartier.** -/
theorem IsRelativeStrictNormalCrossings.isEffectiveCartier {D : X.IdealSheafData}
    (hD : D.IsRelativeStrictNormalCrossings (X ↘ Spec (.of k))) : D.IsEffectiveCartier := by
  have : Smooth (X ↘ Spec (.of k)) := hD.smooth
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  exact hD.isStrictNormalCrossings.isEffectiveCartier

omit [Smooth (X ↘ Spec (.of k))] in
/-- **Relative normal crossings divisors over any field are reduced.** -/
theorem IsRelativeNormalCrossings.isReduced {D : X.IdealSheafData}
    (hD : D.IsRelativeNormalCrossings (X ↘ Spec (.of k))) : IsReduced D.subscheme := by
  obtain ⟨X', u, _, _, hSNC⟩ := (isRelativeNormalCrossings_iff _).mp hD
  let : X'.Over (Spec (.of k)) := ⟨u ≫ X ↘ Spec (.of k)⟩
  have := hSNC.isReduced; let v := subschemeMap (D.comap u) D u (D.le_map_comap u)
  have hpb := D.isPullback_comap_subschemeι u
  have : Etale v := MorphismProperty.of_isPullback hpb inferInstance
  have : Surjective v := MorphismProperty.of_isPullback hpb inferInstance
  have (y : D.subscheme) : _root_.IsReduced (D.subscheme.presheaf.stalk y) := by
    obtain ⟨y', rfl⟩ := v.surjective y
    let : Algebra (D.subscheme.presheaf.stalk (v y')) ((D.comap u).subscheme.presheaf.stalk y') :=
      (v.stalkMap y').hom.toAlgebra
    have : Module.Flat (D.subscheme.presheaf.stalk (v y'))
        ((D.comap u).subscheme.presheaf.stalk y') := Flat.stalkMap v y'
    have : IsLocalHom (algebraMap (D.subscheme.presheaf.stalk (v y'))
        ((D.comap u).subscheme.presheaf.stalk y')) :=
      inferInstanceAs (IsLocalHom (v.stalkMap y').hom)
    have : Module.FaithfullyFlat (D.subscheme.presheaf.stalk (v y'))
        ((D.comap u).subscheme.presheaf.stalk y') := .of_flat_of_isLocalHom
    exact isReduced_of_injective _ (FaithfulSMul.algebraMap_injective
      (D.subscheme.presheaf.stalk (v y')) ((D.comap u).subscheme.presheaf.stalk y'))
  exact isReduced_of_isReduced_stalk D.subscheme

omit [Smooth (X ↘ Spec (.of k))] in
/-- **Relative normal crossings divisors over any field are effective Cartier.** -/
theorem IsRelativeNormalCrossings.isEffectiveCartier {D : X.IdealSheafData}
    (hD : D.IsRelativeNormalCrossings (X ↘ Spec (.of k))) : D.IsEffectiveCartier := by
  have : Smooth (X ↘ Spec (.of k)) := hD.smooth
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  exact hD.isNormalCrossings.isEffectiveCartier

omit [Smooth (X ↘ Spec (.of k))] in
/-- **Étale algebraic normal crossings charts for relative normal crossings divisors.** Every point
of a `k`-scheme lies in the image of an étale morphism from `Spec R` pulling a relative
normal crossings divisor back to the boundary of an algebraic normal crossings chart over `k`. -/
theorem IsRelativeNormalCrossings.exists_etale_algebraicChart {D : X.IdealSheafData}
    (hD : D.IsRelativeNormalCrossings (X ↘ Spec (.of k))) (x : X) :
    ∃ (R : CommRingCat.{u}) (u : Spec R ⟶ X) (σ : k →+* R) (I : Ideal R),
      Etale u ∧ x ∈ Set.range u ∧
      Spec.map (CommRingCat.ofHom σ) = u ≫ X ↘ Spec (.of k) ∧
      D.comap u = ofIdealSpec I ∧
      Nonempty (TauCeti.SmoothPair.AlgebraicChart k σ I) := by
  obtain ⟨X', p, _, _, hSNC⟩ := (isRelativeNormalCrossings_iff _).mp hD
  let : X'.Over (Spec (.of k)) := ⟨p ≫ X ↘ Spec (.of k)⟩
  obtain ⟨x', rfl⟩ := p.surjective x
  obtain ⟨U, hx'U, ⟨c⟩⟩ := hSNC.exists_algebraicChart x'
  have : IsOpenImmersion U.property.fromSpec := by rw [← U.property.isoSpec_inv_ι]; infer_instance
  refine ⟨Γ(X', U.val), U.property.fromSpec ≫ p,
    ((X'.baseRingToStructurePresheaf k).app (op U.val)).hom, (D.comap p).ideal U,
    inferInstance, ⟨U.property.isoSpec.hom ⟨x', hx'U⟩, ?_⟩, ?_, ?_, ⟨c⟩⟩
  · have hid := congrArg (fun f : U.val.toScheme ⟶ U.val.toScheme ↦ f ⟨x', hx'U⟩)
      U.property.isoSpec.hom_inv_id
    change p ((U.property.isoSpec.inv ≫ U.val.ι) (U.property.isoSpec.hom ⟨x', hx'U⟩)) = p x'
    rw [Scheme.Hom.comp_apply, show U.property.isoSpec.inv (U.property.isoSpec.hom ⟨x', hx'U⟩) =
      ⟨x', hx'U⟩ from hid]; rfl
  · rw [specMap_baseRingToStructurePresheaf_eq_fromSpec_comp U, Category.assoc]; rfl
  · rw [comap_comp, comap_fromSpec_eq_ofIdealTop _ U.property]

/-- On a smooth `k`-scheme, a divisor `D` with quasi-compact support is relative normal crossings
if and only if every point lies in the image of an étale chart from `Spec R` pulling `D` back to
the boundary of an algebraic normal crossings chart. -/
theorem isRelativeNormalCrossings_iff_forall_exists_etale_algebraicChart
    {D : X.IdealSheafData} (hcomp : IsCompact (D.support : Set X)) :
    D.IsRelativeNormalCrossings (X ↘ Spec (.of k)) ↔
      ∀ x : X, ∃ (R : CommRingCat.{u}) (u : Spec R ⟶ X) (σ : k →+* R) (I : Ideal R),
        Etale u ∧ x ∈ Set.range u ∧
        Spec.map (CommRingCat.ofHom σ) = u ≫ X ↘ Spec (.of k) ∧
        D.comap u = ofIdealSpec I ∧
        Nonempty (TauCeti.SmoothPair.AlgebraicChart k σ I) := by
  refine ⟨fun hD x ↦ hD.exists_etale_algebraicChart x, fun h ↦ ?_⟩
  refine isRelativeNormalCrossings_of_forall_exists_etale hcomp fun x ↦ ?_
  obtain ⟨R, u, σ, I, huE, hxu, hσ, hDu, ⟨c⟩⟩ := h x.val
  refine ⟨Spec R, u, huE, hxu, ?_⟩
  rw [hDu, ← hσ]
  exact c.isRelativeStrictNormalCrossings.isRelativeNormalCrossings

end AlgebraicGeometry.Scheme.IdealSheafData
