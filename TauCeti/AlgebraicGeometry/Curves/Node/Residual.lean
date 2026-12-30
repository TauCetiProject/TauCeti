/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Ordinary
public import TauCeti.AlgebraicGeometry.IdealSheaf.Residual
import TauCeti.AlgebraicGeometry.AffineSpace.Line
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Sites.Etale.MorphismProperty
import TauCeti.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.Node.Residual
import TauCeti.Topology.Irreducible

/-!
# The residual curve of a component of a nodal curve

Let `X` be an at worst nodal curve over a field `F`, and let `V(I)` and `V(J)` be closed subschemes
of `X` which are residual to each other: `J = (0 : I)` and `I = (0 : J)`. The main example is an
irreducible component of `X`, with its reduced structure, and the union of the other components;
more generally `V(I)` can be any union of components. This file shows that `V(I)` is again an at
worst nodal curve, smooth over `F` at the points where it meets `V(J)`. These points are nodes of
`X`, since they are not smooth points
(`AlgebraicGeometry.Scheme.IdealSheafData.notMem_smoothLocus_of_mem_support`). The field `F` is
arbitrary, and the points of the intersection need not be rational over `F`.

The two branches of `X` at a point of the intersection belong to different members of the pair:
étale locally `X` is `Spec F[u, v] ⧸ (uv)`, and there `I` and `J` are the ideals `(u)` and `(v)`
(`RingHom.Etale.exists_etale_map_eq_span_coord`). At a node through which only one member of
the pair passes, both branches belong to it, and it has a node there too.

The statements at a point of the intersection need `X` to be nodal at that point only
(`IsOrdinaryNodeOrSmoothAt`), and the point to have an affine neighbourhood on which `I` and `J`
are finitely generated and residual to each other. So away from the intersection the curve may have
other singularities, or be nonreduced or not Noetherian.

If all points of the intersection are nodes of `X`, the scheme-theoretic intersection `V(I + J)` is
étale over `F`, so it is a discrete set of points with finite separable residue fields. For an
irreducible component and the closure of its complement, being residual to each other near a node is
automatic, also when `X` is not nodal elsewhere.

## Main results

In the namespace `TauCeti.AlgebraicGeometry`:

* `IsOrdinaryNodeOrSmoothAt.exists_residual_chart`: étale locally at a point of the intersection,
  two residual subcurves with finitely generated ideals are the two branches of a node.
* `IsOrdinaryNodeOrSmoothAt.exists_etale_smooth`: a residual subcurve has a smooth étale
  neighbourhood at each point where it meets the other one.
* `IsOrdinaryNodeOrSmoothAt.mem_smoothLocus_subschemeι_comp`: if it is locally of finite
  presentation over the field, it is smooth at these points.
* `etale_subschemeι_sup_comp_of_isOrdinaryNodeOrSmoothAt`: two residual subcurves which meet in
  nodes only meet in a scheme étale over the field.
* `etale_subschemeι_closure_compl_sup_comp_of_isOrdinaryNodeOrSmoothAt`: the same for an irreducible
  component and the closure of its complement.
* `IsOrdinaryNodeOrSmoothAt.mem_smoothLocus_vanishingIdeal`,
  `IsOrdinaryNodeOrSmoothAt.mem_smoothLocus_vanishingIdeal_closure_compl`: an irreducible component,
  and the closure of its complement, if locally of finite presentation over the field, are smooth at
  the points where they meet in a node.
* `AtWorstNodalOfRelativeDimensionOne.subschemeι_comp`: a residual subcurve of a nodal curve is at
  worst nodal.
* `AtWorstNodalOfRelativeDimensionOne.vanishingIdeal_subschemeι_comp`,
  `AtWorstNodalOfRelativeDimensionOne.vanishingIdeal_closure_compl_subschemeι_comp`: an irreducible
  component of a nodal curve, and the union of the other components, are at worst nodal.

## References

* [Stacks Project, Lemma 53.19.17, Tag 0E38](https://stacks.math.columbia.edu/tag/0E38), for a
  reduced closed subcurve of a nodal curve and the closure of its complement.
* [Stacks Project, Tag 0E3G](https://stacks.math.columbia.edu/tag/0E3G) and
  [Tag 0E7N](https://stacks.math.columbia.edu/tag/0E7N), where the residual curve of a rational
  component of a nodal curve is used.
* F. Knudsen, *The projectivity of the moduli space of stable curves II: the stacks `M_{g,n}`*,
  Math. Scand. 52 (1983), 161–199, Proposition 2.1, p. 174, for the contraction of components of a
  nodal curve.
* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ.
  Math. IHÉS 36 (1969), §1, for ordinary double points of curves.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

variable {F : Type u} [Field F] {X : Scheme.{u}} {f : X ⟶ Spec (.of F)} {I J : X.IdealSheafData}
  {V : X.affineOpens}

/-- Étale locally at a point of the intersection, residual subcurves of a curve which is nodal there
are the two branches of a node. Let the ordinary node or smooth point `x` lie on `V(I)` and on
`V(J)`, and let `V` be an affine open containing `x` on which the ideals of `I` and `J` are finitely
generated, `J = (0 : I)` and `I = (0 : J)`. Then there is an `F`-algebra `T`, étale over `Γ(X, V)`
and over `F[u, v] ⧸ (uv)`, with a point over `x`, such that `I` and `J` generate the ideals `(u)`
and `(v)` of `T`, in one of the two orders. -/
theorem IsOrdinaryNodeOrSmoothAt.exists_residual_chart {x : X} (hx : IsOrdinaryNodeOrSmoothAt f x)
    (hxV : x ∈ V.val) (hIV : (I.ideal V).FG) (hJV : (J.ideal V).FG)
    (hI : (I.ideal V).annihilator = J.ideal V) (hJ : (J.ideal V).annihilator = I.ideal V)
    (hxI : x ∈ I.support) (hxJ : x ∈ J.support) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra F T)
      (φ : Γ(X, V) →+* T) (ψ : NodeAlgebra F 0 →ₐ[F] T) (y : Spec (.of T)) (i : Fin 2),
        φ.Etale ∧ ψ.toRingHom.Etale ∧
        Spec.map (CommRingCat.ofHom φ) ≫ V.property.fromSpec ≫ f = Spec.algebraMap F T ∧
        V.property.fromSpec (Spec.map (CommRingCat.ofHom φ) y) = x ∧
        (I.ideal V).map φ = Ideal.span {ψ (NodeAlgebra.coord 0 i)} ∧
        (J.ideal V).map φ = Ideal.span {ψ (NodeAlgebra.coord 0 (1 - i))} := by
  obtain ⟨B, _, _, φ, ψ, y, hφ, hψ, hF, hy⟩ := hx.exists_etale_nodeAlgebra V.property hxV
  have := PrimeSpectrum.isPrime y
  have hyφ : (Spec.map (CommRingCat.ofHom φ) y).asIdeal = y.asIdeal.comap φ := by
    rw [Spec.map_apply, CommRingCat.hom_ofHom]
    exact PrimeSpectrum.comap_asIdeal φ y
  have map_le {K : X.IdealSheafData} (hK : x ∈ K.support) : (K.ideal V).map φ ≤ y.asIdeal := by
    rw [← hy] at hK
    have h := (PrimeSpectrum.mem_zeroLocus _ _).mp ((K.fromSpec_preimage_support V.property).le hK)
    exact Ideal.map_le_of_le_comap ((SetLike.coe_subset_coe.mp h).trans hyφ.le)
  obtain ⟨T, _, χ, y', i, hy', hyy', hφ', hψ', h₁, h₂⟩ :=
    hφ.exists_etale_map_eq_span_coord hψ (fun _ _ ↦ ⟨inferInstance, inferInstance⟩) hI hJ
      hIV hJV y.asIdeal (map_le hxI) (map_le hxJ)
  let := (χ.comp (algebraMap F B)).toAlgebra
  let χ' : B →ₐ[F] T := { χ with commutes' := fun _ ↦ rfl }
  have hχ : Spec.map (CommRingCat.ofHom (χ.comp φ)) =
      Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom φ) :=
    (SpecMap_ofHom_comp rfl).symm
  let yT : Spec (.of T) := ⟨y', hy'⟩
  have hyT : Spec.map (CommRingCat.ofHom χ) yT = y := by
    apply PrimeSpectrum.ext
    rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, CommRingCat.hom_ofHom]
    exact hyy'
  refine ⟨T, _, _, χ.comp φ, χ'.comp ψ, yT, i, hφ', hψ', ?_, ?_, h₁, h₂⟩
  · rw [hχ, Category.assoc, hF]
    exact Spec.map_algHom_comp_map_algebraMap χ'
  · rw [hχ, Scheme.Hom.comp_apply, hyT, hy]

/-- If the ideals of `I` and `J` on an affine open `V` are finitely generated, `J = (0 : I)` and
`I = (0 : J)`, then `V(I)` has, at each point of `V(I) ∩ V(J)` which lies in `V` and is an ordinary
node or a smooth point of the curve, an étale neighbourhood which is smooth of relative dimension
one over the field. -/
theorem IsOrdinaryNodeOrSmoothAt.exists_etale_smooth {z : I.subscheme}
    (h : IsOrdinaryNodeOrSmoothAt f (I.subschemeι z)) (hzV : I.subschemeι z ∈ V.val)
    (hIV : (I.ideal V).FG) (hJV : (J.ideal V).FG)
    (hI : (I.ideal V).annihilator = J.ideal V) (hJ : (J.ideal V).annihilator = I.ideal V)
    (hz : I.subschemeι z ∈ J.support) :
    ∃ (W : Scheme.{u}) (q : W ⟶ I.subscheme), Etale q ∧ z ∈ Set.range q ∧
      SmoothOfRelativeDimension 1 (q ≫ I.subschemeι ≫ f) := by
  obtain ⟨T, _, _, φ, ψ, y, i, hφ, hψ, hF, hy, h₁, -⟩ :=
    h.exists_residual_chart hzV hIV hJV hI hJ (I.range_subschemeι.le ⟨z, rfl⟩) hz
  obtain ⟨q, hq, hqz, hqι⟩ := I.exists_etale_subscheme V.property hφ h₁ hy
  refine ⟨_, q, hq, hqz, ?_⟩
  let a : F[X] →ₐ[F] T ⧸ Ideal.span {ψ (NodeAlgebra.coord 0 i)} :=
    aeval (Ideal.Quotient.mk _ (ψ (NodeAlgebra.coord 0 (1 - i))))
  have : Etale (Spec.map (CommRingCat.ofHom a.toRingHom)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.Etale.isStableUnderBaseChange.aeval_quotient_span_coord hψ i
  have h : q ≫ I.subschemeι ≫ f =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.algebraMap F F[X] := by
    rw [reassoc_of% hqι, hF, SpecMap_algHom_comp_quotient]
  rw [h]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)

/-- **A residual subcurve is smooth where it meets the other one in a node.** Let `I` and `J` be
ideal sheaves on a scheme `X` over a field `F`, with `V(I)` locally of finite presentation over `F`.
Let `V` be an affine open on which the ideals of `I` and `J` are finitely generated, `J = (0 : I)`
and `I = (0 : J)`. Then `V(I)` is smooth over `F` at every point of `V(I) ∩ V(J)` which lies in `V`
and is an ordinary node or a smooth point of `X`. -/
theorem IsOrdinaryNodeOrSmoothAt.mem_smoothLocus_subschemeι_comp
    [LocallyOfFinitePresentation (I.subschemeι ≫ f)] {z : I.subscheme}
    (h : IsOrdinaryNodeOrSmoothAt f (I.subschemeι z)) (hzV : I.subschemeι z ∈ V.val)
    (hIV : (I.ideal V).FG) (hJV : (J.ideal V).FG)
    (hI : (I.ideal V).annihilator = J.ideal V) (hJ : (J.ideal V).annihilator = I.ideal V)
    (hz : I.subschemeι z ∈ J.support) :
    z ∈ (I.subschemeι ≫ f).smoothLocus := by
  obtain ⟨W, q, _, ⟨w, rfl⟩, hq⟩ := h.exists_etale_smooth hzV hIV hJV hI hJ hz
  have : Smooth (q ≫ I.subschemeι ≫ f) := SmoothOfRelativeDimension.smooth 1 _
  refine Scheme.Hom.smoothLocus_comp_le_preimage_smoothLocus q (I.subschemeι ≫ f) ?_
  rw [Scheme.Hom.smoothLocus_eq_top]
  trivial

/-! ### The intersection of residual subcurves -/

/-- On an affine open `V` on which `I * J = 0`, the ideal of `I` is finitely generated if every
common point of `V(I)` and `V(J)` is an ordinary node or a smooth point of the curve. -/
private theorem fg_ideal_of_isOrdinaryNodeOrSmoothAt (hIJ : I.ideal V * J.ideal V = ⊥)
    (h : ∀ x ∈ I.support, x ∈ J.support → IsOrdinaryNodeOrSmoothAt f x) : (I.ideal V).FG := by
  have hV : IsAffineOpen V.val := V.property
  refine Ideal.fg_of_fg_mul (hIJ ▸ Submodule.fg_bot) fun p hp hI hJ ↦ ?_
  let y : Spec Γ(X, V) := ⟨p, hp.isPrime⟩
  have mem {K : X.IdealSheafData} (hK : K.ideal V ≤ p) : hV.fromSpec y ∈ K.support :=
    (K.fromSpec_preimage_support hV).ge ((PrimeSpectrum.mem_zeroLocus _ _).mpr hK)
  obtain ⟨U, hyU, hU⟩ := (h _ (mem hI) (mem hJ)).exists_opens
  obtain ⟨g, hgU, hg⟩ := hV.exists_basicOpen_le ⟨_, hyU⟩ (hV.fromSpec_mem y)
  rw [← Scheme.Hom.mem_preimage, hV.fromSpec_preimage_basicOpen] at hg
  have := hU.isLocallyNoetherian
  have := (hV.basicOpen g).isNoetherianRing_of_le hgU
  have := hV.isLocalization_basicOpen g
  have : IsNoetherianRing (Localization.Away g) := isNoetherianRing_of_ringEquiv _
    (IsLocalization.algEquiv (.powers g) Γ(X, X.basicOpen g) (Localization.Away g)).toRingEquiv
  exact ⟨g, (PrimeSpectrum.mem_basicOpen g y).mp hg, IsNoetherian.noetherian _⟩

/-- **Residual subcurves which meet in nodes meet in a scheme étale over the field.** Let `I` and
`J` be ideal sheaves on a scheme `X` over a field `F`. If every point of the intersection of `V(I)`
and `V(J)` is an ordinary node or a smooth point of `X`, and has an affine neighbourhood on which
`J = (0 : I)` and `I = (0 : J)`, then the intersection is étale over `F`. -/
theorem etale_subschemeι_sup_comp_of_isOrdinaryNodeOrSmoothAt
    (h : ∀ x ∈ I.support, x ∈ J.support → IsOrdinaryNodeOrSmoothAt f x ∧
      ∃ V : X.affineOpens, x ∈ V.val ∧
        (I.ideal V).annihilator = J.ideal V ∧ (J.ideal V).annihilator = I.ideal V) :
    Etale ((I ⊔ J).subschemeι ≫ f) := by
  -- being étale over `F` is tested on an étale neighbourhood of each point of the intersection
  have key (z : (I ⊔ J).subscheme) : ∃ (W : Scheme.{u}) (q : W ⟶ (I ⊔ J).subscheme), Etale q ∧
      z ∈ Set.range q ∧ Etale (q ≫ (I ⊔ J).subschemeι ≫ f) := by
    have hz : (I ⊔ J).subschemeι z ∈ (I ⊔ J).support := (I ⊔ J).range_subschemeι.le ⟨z, rfl⟩
    rw [Scheme.IdealSheafData.support_sup] at hz
    obtain ⟨hx, V, hzV, hI, hJ⟩ := h _ hz.1 hz.2
    have hIJ : I.ideal V * J.ideal V = ⊥ := by rw [← hI, Submodule.mul_annihilator]
    obtain ⟨T, _, _, φ, ψ, y, i, hφ, hψ, hF, hy, h₁, h₂⟩ := hx.exists_residual_chart hzV
      (fg_ideal_of_isOrdinaryNodeOrSmoothAt hIJ fun x hI hJ ↦ (h x hI hJ).1)
      (fg_ideal_of_isOrdinaryNodeOrSmoothAt ((mul_comm _ _).trans hIJ) fun x hJ hI ↦ (h x hI hJ).1)
      hI hJ hz.1 hz.2
    have hT : ((I ⊔ J).ideal V).map φ = Ideal.span {ψ (NodeAlgebra.coord 0 i)} ⊔
        Ideal.span {ψ (NodeAlgebra.coord 0 (1 - i))} := by
      rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup, h₁, h₂]
    obtain ⟨q, hq, hqz, hqι⟩ := (I ⊔ J).exists_etale_subscheme V.property hφ hT hy
    refine ⟨_, q, hq, hqz, ?_⟩
    rw [reassoc_of% hqι, hF, SpecMap_ofHom_comp (Ideal.Quotient.mk_comp_algebraMap F _),
      HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.Etale.isStableUnderBaseChange.algebraMap_quotient_span_coord_sup hψ i
  choose W q hq hz h using key
  exact MorphismProperty.IsLocalAtSource.of_zeroHypercover (P := @Etale)
    (K := Scheme.etalePrecoverage)
    (Scheme.Cover.mkOfCovers (P := @Etale) _ W q (fun z ↦ ⟨z, hz z⟩) hq) h

namespace AtWorstNodalOfRelativeDimensionOne

/-- If `I = (0 : J)` on a nodal curve, then `V(I)` has a nodal étale neighbourhood at each point
which does not lie on `V(J)`, since it is open in the curve there. -/
private theorem exists_etale_of_notMem_support (hf : AtWorstNodalOfRelativeDimensionOne f)
    (hJ : (⊥ : X.IdealSheafData).colon J = I) {z : I.subscheme}
    (hz : I.subschemeι z ∉ J.support) :
    ∃ (W : Scheme.{u}) (q : W ⟶ I.subscheme), Etale q ∧ z ∈ Set.range q ∧
      AtWorstNodalOfRelativeDimensionOne (q ≫ I.subschemeι ≫ f) := by
  have := hf.isReduced
  -- on a reduced curve `V(I)` is the closure of the complement `U` of `V(J)`
  let U : X.Opens := J.support.compl
  have hU : (U : Set X) ⊆ Set.range I.subschemeι := by
    rw [I.range_subschemeι, ← hJ, J.bot_colon, Scheme.IdealSheafData.support_vanishingIdeal]
    exact subset_closure
  have := I.subschemeι.surjective_morphismRestrict_of_subset_range hU
  have := isIso_of_isClosedImmersion_of_surjective (I.subschemeι ∣_ U)
  refine ⟨_, (I.subschemeι ⁻¹ᵁ U).ι, inferInstance, ⟨⟨z, hz⟩, Scheme.Opens.ι_apply _ _⟩, ?_⟩
  rw [← Category.assoc]
  exact hf.comp_of_etale _

/-- **The residual curve is nodal.** Let `X` be an at worst nodal curve over a field `F`, and `I`
and `J` ideal sheaves on `X` with `I = (0 : J)`. Then `V(I)` is an at worst nodal curve over `F`. -/
theorem subschemeι_comp (hf : AtWorstNodalOfRelativeDimensionOne f)
    (hJ : (⊥ : X.IdealSheafData).colon J = I) :
    AtWorstNodalOfRelativeDimensionOne (I.subschemeι ≫ f) := by
  have := hf.isLocallyNoetherian
  -- we may replace `J` by the larger ideal sheaf `(0 : I)`
  have hI : (⊥ : X.IdealSheafData).colon ((⊥ : X.IdealSheafData).colon I) = I := by
    rw [← hJ, Scheme.IdealSheafData.colon_colon_colon]
  have key (z : I.subscheme) : ∃ (W : Scheme.{u}) (q : W ⟶ I.subscheme), Etale q ∧
      z ∈ Set.range q ∧ AtWorstNodalOfRelativeDimensionOne (q ≫ I.subschemeι ≫ f) := by
    by_cases hz : I.subschemeι z ∈ ((⊥ : X.IdealSheafData).colon I).support
    · obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (x := I.subschemeι z) (U := ⊤)
        trivial
      obtain ⟨W, q, hq, hzq, h⟩ := (hf.isOrdinaryNodeOrSmoothAt _).exists_etale_smooth
        (V := ⟨V, hV⟩) hzV (I.fg_ideal _) (Scheme.IdealSheafData.fg_ideal _ _)
        (I.ideal_bot_colon _).symm
        (by rw [← Scheme.IdealSheafData.ideal_bot_colon, hI]) hz
      exact ⟨W, q, hq, hzq, .of_smooth _⟩
    · exact hf.exists_etale_of_notMem_support hI hz
  choose W q hq hz h using key
  exact .of_etale_cover _ q (fun z ↦ ⟨z, hz z⟩) h

/-! ### Irreducible components -/

open Scheme.IdealSheafData in
/-- **The irreducible components of a nodal curve are nodal.** Let `X` be an at worst nodal curve
over a field `F`, and `Z` an irreducible component of `X`, with its reduced structure. Then `Z` is
an at worst nodal curve over `F`. -/
theorem vanishingIdeal_subschemeι_comp (hf : AtWorstNodalOfRelativeDimensionOne f) {Z : Closeds X}
    (hZ : (Z : Set X) ∈ irreducibleComponents X) :
    AtWorstNodalOfRelativeDimensionOne ((vanishingIdeal Z).subschemeι ≫ f) :=
  have := hf.isReduced
  have := hf.isLocallyNoetherian
  hf.subschemeι_comp (bot_colon_vanishingIdeal_closure_compl_of_mem_irreducibleComponents hZ)

open Scheme.IdealSheafData in
/-- **The residual curve of a closed subset of a nodal curve is nodal.** Let `X` be an at worst
nodal curve over a field `F`, and `Z` a closed subset of `X`, for instance an irreducible component.
Then the closure of the complement of `Z`, with its reduced structure, is an at worst nodal curve
over `F`. If `Z` is an irreducible component, this is the union of the other components. -/
theorem vanishingIdeal_closure_compl_subschemeι_comp (hf : AtWorstNodalOfRelativeDimensionOne f)
    (Z : Closeds X) :
    AtWorstNodalOfRelativeDimensionOne
      ((vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)).subschemeι ≫ f) :=
  have := hf.isReduced
  hf.subschemeι_comp Z.bot_colon_vanishingIdeal

end AtWorstNodalOfRelativeDimensionOne

/-! ### The points where an irreducible component meets the others -/

section Component

open Scheme.IdealSheafData

variable {Z : Closeds X}

/-- Near an ordinary node or smooth point of the curve, an irreducible component and the closure of
its complement are residual to each other, and the curve is Noetherian. -/
private theorem IsOrdinaryNodeOrSmoothAt.exists_annihilator_vanishingIdeal {x : X}
    (h : IsOrdinaryNodeOrSmoothAt f x) (hZ : (Z : Set X) ∈ irreducibleComponents X) :
    ∃ V : X.affineOpens, x ∈ V.val ∧ IsNoetherianRing Γ(X, V) ∧
      ((vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)).ideal V).annihilator =
        (vanishingIdeal Z).ideal V ∧
      ((vanishingIdeal Z).ideal V).annihilator =
        (vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)).ideal V := by
  obtain ⟨U, hxU, hU⟩ := h.exists_opens
  obtain ⟨V, hV, hxV, hVU : V ≤ U⟩ := exists_isAffineOpen_mem_and_subset hxU
  have := hU.isLocallyNoetherian
  have hN : IsNoetherianRing Γ(X, V) := hV.isNoetherianRing_of_le hVU
  have := hU.isReduced
  have : _root_.IsReduced Γ(X, V) := (affine_isReduced_iff _).mp
    (isReduced_of_isOpenImmersion (hV.isoSpec.inv ≫ X.homOfLE hVU))
  have : NoetherianSpace (V : Set X) := noetherianSpace_of_isAffineOpen V hV
  refine ⟨⟨V, hV⟩, hxV, hN, (Closeds.annihilator_ideal_vanishingIdeal _ ⟨V, hV⟩).trans ?_,
    Z.annihilator_ideal_vanishingIdeal ⟨V, hV⟩⟩
  -- The closure of the interior of `Z` agrees with `Z` on `V`.
  rw [vanishingIdeal_ideal, vanishingIdeal_ideal, Closeds.coe_closure, Closeds.coe_closure,
    ← interior_eq_compl_closure_compl]
  refine congrArg PrimeSpectrum.vanishingIdeal
    (?_ : hV.fromSpec ⁻¹' closure (interior (Z : Set X)) = hV.fromSpec ⁻¹' Z)
  obtain hZV | hZV := ((Z : Set X) ∩ V).eq_empty_or_nonempty
  · have hV' {T : Set X} (hT : T ⊆ Z) : hV.fromSpec ⁻¹' T = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦
        hZV.le ⟨hT hy, hV.range_fromSpec.le (Set.mem_range_self y)⟩
    rw [hV' (closure_minimal interior_subset Z.isClosed), hV' subset_rfl]
  · -- `V` has finitely many irreducible components, so `Z` has inner points.
    rw [closure_interior_of_mem_irreducibleComponents hZ
      (V.isOpen.nonempty_interior_of_mem_irreducibleComponents
        NoetherianSpace.finite_irreducibleComponents hZ hZV)]

/-- **An irreducible component which meets the others in nodes meets them in a scheme étale over the
field.** Let `X` be a scheme over a field `F`, and `Z` an irreducible component of `X`. If every
point of `Z` in the closure of its complement is an ordinary node or a smooth point of `X`, then the
scheme-theoretic intersection of `Z` and the closure of its complement, both with their reduced
structures, is étale over `F`. -/
theorem etale_subschemeι_closure_compl_sup_comp_of_isOrdinaryNodeOrSmoothAt
    (hZ : (Z : Set X) ∈ irreducibleComponents X)
    (h : ∀ x ∈ Z, x ∈ Closeds.closure (Z : Set X)ᶜ → IsOrdinaryNodeOrSmoothAt f x) :
    Etale ((vanishingIdeal (Closeds.closure (Z : Set X)ᶜ) ⊔ vanishingIdeal Z).subschemeι ≫ f) := by
  refine etale_subschemeι_sup_comp_of_isOrdinaryNodeOrSmoothAt fun x hx hxZ ↦ ?_
  rw [support_vanishingIdeal] at hx hxZ
  obtain ⟨V, hxV, -, hV⟩ := (h x hxZ hx).exists_annihilator_vanishingIdeal hZ
  exact ⟨h x hxZ hx, V, hxV, hV⟩

/-- **The residual curve of an irreducible component is smooth where it meets the component in a
node.** Let `X` be a scheme over a field `F`, and `Z` an irreducible component of `X`. If the
closure of the complement of `Z`, with its reduced structure, is locally of finite presentation over
`F`, as it is if `X` is locally of finite type, then it is smooth over `F` at each of its points
which lies on `Z` and is an ordinary node or a smooth point of `X`. -/
theorem IsOrdinaryNodeOrSmoothAt.mem_smoothLocus_vanishingIdeal_closure_compl
    [LocallyOfFinitePresentation
      ((vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)).subschemeι ≫ f)]
    {z : (vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)).subscheme}
    (h : IsOrdinaryNodeOrSmoothAt f
      ((vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)).subschemeι z))
    (hZ : (Z : Set X) ∈ irreducibleComponents X)
    (hz : (vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)).subschemeι z ∈ Z) :
    z ∈ ((vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)).subschemeι ≫ f).smoothLocus := by
  obtain ⟨V, hzV, _, hI, hJ⟩ := h.exists_annihilator_vanishingIdeal hZ
  exact h.mem_smoothLocus_subschemeι_comp hzV (IsNoetherian.noetherian _)
    (IsNoetherian.noetherian _) hI hJ (by rwa [support_vanishingIdeal])

/-- **An irreducible component is smooth where it meets the others in a node.** Let `X` be a scheme
over a field `F`, and `Z` an irreducible component of `X`. If `Z`, with its reduced structure, is
locally of finite presentation over `F`, as it is if `X` is locally of finite type, then it is
smooth over `F` at each of its points which lies in the closure of the complement of `Z` and is an
ordinary node or a smooth point of `X`. -/
theorem IsOrdinaryNodeOrSmoothAt.mem_smoothLocus_vanishingIdeal
    [LocallyOfFinitePresentation ((vanishingIdeal Z).subschemeι ≫ f)]
    {z : (vanishingIdeal Z).subscheme}
    (h : IsOrdinaryNodeOrSmoothAt f ((vanishingIdeal Z).subschemeι z))
    (hZ : (Z : Set X) ∈ irreducibleComponents X)
    (hz : (vanishingIdeal Z).subschemeι z ∈ Closeds.closure (Z : Set X)ᶜ) :
    z ∈ ((vanishingIdeal Z).subschemeι ≫ f).smoothLocus := by
  obtain ⟨V, hzV, _, hI, hJ⟩ := h.exists_annihilator_vanishingIdeal hZ
  exact h.mem_smoothLocus_subschemeι_comp hzV (IsNoetherian.noetherian _)
    (IsNoetherian.noetherian _) hJ hI (by rwa [support_vanishingIdeal])

end Component

end TauCeti.AlgebraicGeometry
