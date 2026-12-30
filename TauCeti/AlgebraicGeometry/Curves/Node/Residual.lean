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
import TauCeti.RingTheory.Node.Residual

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

## Main results

In the namespace `TauCeti.AlgebraicGeometry`:

* `IsOrdinaryNodeOrSmoothAt.exists_residual_chart`: étale locally at a point of the intersection,
  two residual subcurves with finitely generated ideals are the two branches of a node.
* `IsOrdinaryNodeOrSmoothAt.exists_etale_smooth`: a residual subcurve has a smooth étale
  neighbourhood at each point where it meets the other one.
* `IsOrdinaryNodeOrSmoothAt.mem_smoothLocus_subschemeι_comp`: if it is locally of finite
  presentation over the field, it is smooth at these points.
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

end TauCeti.AlgebraicGeometry
