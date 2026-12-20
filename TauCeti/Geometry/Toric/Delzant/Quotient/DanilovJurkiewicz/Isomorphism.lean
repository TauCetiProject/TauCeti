/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.DegreeTwo
public import TauCeti.Geometry.Toric.Delzant.Quotient.DanilovJurkiewicz
public import TauCeti.Geometry.Toric.Delzant.Quotient.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Transverse
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Toric.Delzant.Quotient.Topology

/-!
# The theorem of Danilov and Jurkiewicz for Delzant toric manifolds

Let `i : N →+ V` be an integral lattice of rank `n` and `(u, c)` the facet presentation of a
Delzant polytope `Δ`, with symplectic toric manifold `M_Δ` (`TauCeti.Toric.DelzantQuotient i u c`)
and facet classes `D_j ∈ H²(M_Δ; ℤ)` (`TauCeti.Toric.IsDelzant.facetClass`). This file proves the
theorem of Danilov and Jurkiewicz: the homomorphism from the facet presentation ring to the even
integral cohomology ring

`ℤ[D_j | j ∈ ι] ⧸ (I_SR + J) → ⨁ k, H^{2k}(M_Δ; ℤ)`,  `D_j ↦ D_j`

(`TauCeti.Toric.IsDelzant.facetRingAlgHom`) is bijective
(`TauCeti.Toric.IsDelzant.bijective_facetRingAlgHom`), so it is an isomorphism of `ℤ`-algebras. By
`TauCeti.Toric.IsDelzant.bijective_facetRingAlgHom_iff` it is enough that the image of the point
class generates `H²ⁿ(M_Δ; ℤ)`, and that image is the facet monomial `D_{j₁} ⌣ ⋯ ⌣ D_{jₙ}` of the
facets through any vertex `v` of `Δ` (`TauCeti.Toric.IsDelzant.facetRingAlgHom_pointClass`).

**The facet monomial of a vertex on the fundamental class.** Its value on the fundamental class of
`M_Δ` is `1` or `-1`
(`TauCeti.Toric.IsDelzant.isUnit_evalFundamentalClass_facetMonomial_cons`), so it generates the
top cohomology (`TauCeti.Toric.IsDelzant.span_facetMonomial_eq_top`). The facet class `D_j` is the
first Chern class of the facet line `L_j`, pulled back to `M_Δ`
(`TauCeti.Toric.IsDelzant.facetClass_eq_firstChernClass`), so the facet monomial is the Euler class
of the direct sum `L_{j₁} ⊕ ⋯ ⊕ L_{jₙ}`
(`TauCeti.Toric.IsDelzant.facetMonomial_cons_eq_degreeTwoCupMultilinear`,
`TauCeti.complexEulerClass_pi_of_finrank_eq_one`). Its coordinate sections `z_j` vanish together
only at the point `p` over `v` (`TauCeti.Toric.IsDelzant.forall_facetSection_eq_zero_iff`), so the
Euler number is the local index of the section `(z_{j₁}, …, z_{jₙ})` at `p`. In the vertex chart
at `v` (`TauCeti.Toric.DelzantQuotient.vertexChart`), whose inverse sends `w ∈ ℂⁿ` to the class of
a point of the level with coordinates `w` at the facets through `v`, and in the preferred
trivializations of the facet lines, each section reads as `w_k` times the value of the facet
character on the coordinate of that point in the principal trivialization
(`TauCeti.Toric.IsDelzant.trivializationAt_facetSection_mk_snd`). These factors are unit complex
numbers depending continuously on `w`, so the section reads as a map with invertible derivative at
the origin, and its local index is `±1`
(`TauCeti.isUnit_evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass`).

## Main results

* `TauCeti.Toric.IsDelzant.isUnit_evalFundamentalClass_facetMonomial_cons`: the facet monomial of
  a vertex takes the value `±1` on the fundamental class.
* `TauCeti.Toric.IsDelzant.span_facetMonomial_eq_top`: the facet monomial of a vertex generates
  `H²ⁿ(M_Δ; ℤ)`.
* `TauCeti.Toric.IsDelzant.span_facetRingCohomologyMap_pointClass_eq_top`: the image of the point
  class generates `H²ⁿ(M_Δ; ℤ)`.
* `TauCeti.Toric.IsDelzant.bijective_facetRingAlgHom`: **the theorem of Danilov and Jurkiewicz**.

## References

* V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154, § 10
  (the cohomology of toric varieties).
* J. Jurkiewicz, *Chow ring of projective nonsingular torus embedding*, Colloq. Math. 43 (1980),
  261–270.
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2 (the cohomology ring of a smooth projective toric variety).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), § 9 and § 11 (the Euler class of a sum of lines, and as a count of the zeros of
  a section).
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set Topology Filter

-- Integral cup products need `ModuleCat ℤ` to be monoidal linear over `ℤ` for the `ℤ`-linear
-- structure found by instance search.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TauCeti.Toric.IsDelzant

variable {ι N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} [Fintype ι] [FiniteDimensional ℝ V]
  (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)

/-- The model space `ℝ²ⁿ` of the atlas `TauCeti.Toric.IsDelzant.delzantQuotientChartedSpace`. -/
local notation "𝐄" => ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
  (Fin (Fintype.card ι + finrank ℝ V) → ℝ)

/-! ### Facet monomials, facet lines and facet sections -/

section FacetLines

include hΔ hi

/-- **The facet sections of a vertex vanish together only over the vertex.** Let `v` be a vertex of
`Δ`, `p` the point of `M_Δ` over it and `l` a list of the facets through `v`. The coordinate
sections `z_j`, `j ∈ l`, of the facet lines all vanish at a point `x` of `M_Δ` exactly when
`x = p`. -/
theorem forall_facetSection_eq_zero_iff
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    {v : StrongDual ℝ V} (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ activeSet (facetPairing i u) c v)
    {p : DelzantQuotient i u c} (hp : DelzantQuotient.reducedMomentMap hβ p = v)
    (x : DelzantQuotient i u c) :
    letI := hΔ.kernelTorusFiberBundle hi
    haveI := hΔ.principalBundle_kernelTorus hi
    (∀ k : Fin l.length,
      hΔ.facetSection hi (l.get k) (DelzantQuotient.homeomorphOrbitRelQuotient i u c x) = 0) ↔
        x = p := by
  let _ := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  have h := Set.ext_iff.1
    (DelzantQuotient.setOf_exists_reducedMomentMap_apply_ne_eq_compl_singleton hβ hi hv hl hp) x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff] at h
  rw [← not_iff_not, ← h]
  simp only [hΔ.facetSection_eq_zero_iff hi hβ, Homeomorph.symm_apply_apply, not_forall,
    List.mem_iff_get]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, ⟨k, rfl⟩, hk⟩
  · rintro ⟨_, ⟨k, rfl⟩, hk⟩
    exact ⟨k, hk⟩

end FacetLines

/-! ### The facet sections near a vertex -/

section Vertex

omit [FiniteDimensional ℝ V] in
/-- The complex coordinates of `ℂ^A`, read in the lines of the facet characters of a list `l`
enumerating `A` once each. -/
private def listCoordinates {A : Set ι} {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ A) (hnd : l.Nodup) :
    EuclideanSpace ℂ A ≃ₗ[ℂ] ∀ k : Fin l.length, CharacterLine (facetCharacter i u (l.get k)) :=
  letI := Classical.decEq ι
  let eA : Fin l.length ≃ A := (List.Nodup.getEquiv l hnd).trans (Equiv.subtypeEquivRight hl)
  { toFun ζ k := (CharacterLine.toComplex _).symm (ζ (eA k))
    invFun y := WithLp.toLp 2 fun a ↦ CharacterLine.toComplex _ (y (eA.symm a))
    map_add' _ _ := by
      funext k
      simp
    map_smul' _ _ := by
      funext k
      exact map_smul (CharacterLine.toComplex (facetCharacter i u (l.get k))).symm _ _
    left_inv ζ := by
      ext a
      simp
    right_inv y := by
      funext k
      have h := congrArg (fun m ↦ CharacterLine.toComplex (facetCharacter i u (l.get m)) (y m))
        (eA.symm_apply_apply k)
      exact (CharacterLine.toComplex _).symm_apply_eq.2 h }

omit [FiniteDimensional ℝ V] in
private theorem listCoordinates_apply {A : Set ι} {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ A)
    (hnd : l.Nodup) (ζ : EuclideanSpace ℂ A) (k : Fin l.length) :
    listCoordinates (i := i) (u := u) hl hnd ζ k =
      (CharacterLine.toComplex _).symm (ζ ⟨l.get k, (hl _).1 (List.get_mem l k)⟩) :=
  (rfl)

/-- Multiplying each coordinate of a sum of complex lines by a factor continuous at the origin
and nonzero there has, at the origin, an invertible real derivative. -/
private theorem exists_hasFDerivAt_pi_smul {κ : Type} [Finite κ] {F : κ → Type}
    [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℂ (F k)] [∀ k, NormedSpace ℝ (F k)]
    [∀ k, IsScalarTower ℝ ℂ (F k)] [∀ k, FiniteDimensional ℝ (F k)] {g : κ → (∀ k, F k) → ℂ}
    (hg : ∀ k, ContinuousAt (g k) 0) (hg0 : ∀ k, g k 0 ≠ 0) :
    ∃ A : (∀ k, F k) →L[ℝ] ∀ k, F k,
      HasFDerivAt (fun y k ↦ g k y • y k) A 0 ∧ A.det ≠ 0 := by
  have := Fintype.ofFinite κ
  refine ⟨ContinuousLinearMap.pi fun k ↦
    (ContinuousLinearMap.lsmul ℝ ℂ (g k 0)).comp (ContinuousLinearMap.proj k), ?_, ?_⟩
  · refine hasFDerivAt_pi'' fun k ↦ ?_
    rw [ContinuousLinearMap.proj_pi]
    exact hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.clm_apply_of_eq_zero
      ((ContinuousLinearMap.lsmul ℝ ℂ).continuous.continuousAt.comp (hg k)).continuousWithinAt
      (hasFDerivAt_apply k _).hasFDerivWithinAt rfl)
  · -- The derivative multiplies the coordinates by nonzero scalars, so it is injective.
    refine ((LinearMap.isUnit_iff_isUnit_det _).1 ((LinearMap.isUnit_iff_ker_eq_bot _).2
      (LinearMap.ker_eq_bot'.2 fun y hy ↦ funext fun k ↦ ?_))).ne_zero
    have h := congrFun hy k
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.lsmul_apply, Pi.zero_apply] at h
    exact (smul_eq_zero.1 h).resolve_left (hg0 k)

include hΔ hi

/-- Over the target of the vertex chart, the coordinate, in a principal trivialization containing
the point over the vertex, of the point of the level lifting the inverse chart depends continuously
on the chart coordinate at the centre. -/
private theorem exists_continuousAt_trivializationAt_vertexLift {v : StrongDual ℝ V}
    (hsv : IsSmoothVertex i u c v) (hvP : v ∈ facetPolyhedron i u c)
    [Fintype (activeSet (facetPairing i u) c v)]
    (b : MulAction.orbitRel.Quotient (kernelTorus i u) (delzantLevel i u c))
    (hb : letI := hΔ.kernelTorusFiberBundle hi
      Quotient.mk _ ⟨DelzantQuotient.vertexLift hsv hi 0,
        DelzantQuotient.vertexLift_mem_delzantLevel hsv hi
          (DelzantQuotient.le_of_mem_vertexChart_target hsv hi hvP
            (DelzantQuotient.zero_mem_vertexChart_target hsv hi hvP))⟩ ∈
        (trivializationAt (kernelTorus i u)
          (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) b).baseSet) :
    letI := hΔ.kernelTorusFiberBundle hi
    let χ := DelzantQuotient.vertexChart hsv hi hvP
    let eP := trivializationAt (kernelTorus i u)
      (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) b
    ∃ g : (EuclideanSpace ℝ (activeSet (facetPairing i u) c v) ×
        EuclideanSpace ℝ (activeSet (facetPairing i u) c v)) → kernelTorus i u,
      ContinuousAt g 0 ∧ ∀ w (hw : w ∈ χ.target),
        (eP ⟨_, ⟨LeftToRightAction.equiv _ _ ⟨DelzantQuotient.vertexLift hsv hi w,
          DelzantQuotient.vertexLift_mem_delzantLevel hsv hi
            (DelzantQuotient.le_of_mem_vertexChart_target hsv hi hvP hw)⟩,
          orbitRelFiber.proj_equiv _⟩⟩).2 = g w := by
  intro χ eP
  classical
  let _ := hΔ.kernelTorusFiberBundle hi
  have h0T : (0 : _) ∈ χ.target := DelzantQuotient.zero_mem_vertexChart_target hsv hi hvP
  -- The point of the level over a point of the target, in the total space of `Z → Z / N_Δ`.
  let lev (w : χ.target) : delzantLevel i u c := ⟨DelzantQuotient.vertexLift hsv hi w,
    DelzantQuotient.vertexLift_mem_delzantLevel hsv hi
      (DelzantQuotient.le_of_mem_vertexChart_target hsv hi hvP w.property)⟩
  let H := (MapFiber.totalSpaceHomeomorph (kernelTorus i u)
    (orbitRelFiber.proj (kernelTorus i u) (delzantLevel i u c))).symm
  let lift (w) :
      TotalSpace (kernelTorus i u) (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) :=
    if hw : w ∈ χ.target then H (LeftToRightAction.equiv _ _ (lev ⟨w, hw⟩))
    else H (LeftToRightAction.equiv _ _ (lev ⟨0, h0T⟩))
  have hlift (w) (hw : w ∈ χ.target) : lift w = H (LeftToRightAction.equiv _ _ (lev ⟨w, hw⟩)) :=
    dite_eq_left hw
  refine ⟨fun w ↦ (eP (lift w)).2, ?_, fun w hw ↦ ?_⟩
  · -- The lift is continuous on the target, and over the centre it lies in the source of `eP`.
    have hc : ContinuousAt lift 0 := by
      refine ContinuousOn.continuousAt ?_ (χ.open_target.mem_nhds h0T)
      rw [continuousOn_iff_continuous_domRestrict,
        show χ.target.domRestrict lift = fun w ↦ H (LeftToRightAction.equiv _ _ (lev w)) from
          funext fun w ↦ hlift w w.property]
      exact H.continuous.comp (LeftToRightAction.continuous_equiv.comp
        (((DelzantQuotient.continuous_vertexLift hsv hi).comp continuous_subtypeVal).subtype_mk _))
    refine continuous_snd.continuousAt.comp ((eP.continuousAt ?_).comp hc)
    rw [eP.mem_source, hlift 0 h0T, MapFiber.proj_totalSpaceHomeomorph_symm,
      orbitRelFiber.proj_equiv]
    exact hb
  · -- The point `⟨[z], z⟩` of the total space is the lift.
    refine congrArg (fun x ↦ (eP x).2) ?_
    rw [hlift w hw]
    exact (MapFiber.totalSpaceHomeomorph _ _).injective (by simp [H, lev])

/-- **The facet sections of a vertex are transverse at the point over it.** In the vertex chart
at `v`, followed by the complex coordinates of the facets of `l`, and in the preferred
trivializations of the facet lines at the point `p` over `v`, pulled back to `M_Δ`, the facet
sections of `l` read as a map with invertible derivative at the centre of the chart. -/
private theorem exists_hasFDerivAt_facetSection {v : StrongDual ℝ V}
    (hsv : IsSmoothVertex i u c v) (hvP : v ∈ facetPolyhedron i u c)
    [Fintype (activeSet (facetPairing i u) c v)]
    {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ activeSet (facetPairing i u) c v) (hnd : l.Nodup) :
    letI := hΔ.kernelTorusFiberBundle hi
    haveI := hΔ.principalBundle_kernelTorus hi
    let e₀ := (DelzantQuotient.homeomorphOrbitRelQuotient i u c).toContinuousMap
    let φ := (DelzantQuotient.vertexChart hsv hi hvP).transHomeomorph
      ((complexEuclideanEquivRealProd _).symm.trans
        ((listCoordinates (i := i) (u := u) hl hnd).restrictScalars ℝ).toContinuousLinearEquiv
        ).toHomeomorph
    let p := (DelzantQuotient.vertexChart hsv hi hvP).symm 0
    ∃ A : (∀ k : Fin l.length, CharacterLine (facetCharacter i u (l.get k))) →L[ℝ]
        ∀ k : Fin l.length, CharacterLine (facetCharacter i u (l.get k)),
      HasFDerivAt (fun y k ↦ ((trivializationAt _ (AssociatedBundle (kernelTorus i u)
          (orbitRelFiber (kernelTorus i u) (delzantLevel i u c))
          (CharacterLine (facetCharacter i u (l.get k)))) (e₀ p)).pullback e₀
          ⟨φ.symm y, hΔ.facetSection hi (l.get k) (e₀ (φ.symm y))⟩).2) A (φ p) ∧ A.det ≠ 0 := by
  intro e₀ φ p
  let _ := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  set χ := DelzantQuotient.vertexChart hsv hi hvP
  set Ψ := (complexEuclideanEquivRealProd ↑(activeSet (facetPairing i u) c v)).symm.trans
    ((listCoordinates (i := i) (u := u) hl hnd).restrictScalars ℝ).toContinuousLinearEquiv
  have h0T : (0 : _) ∈ χ.target := DelzantQuotient.zero_mem_vertexChart_target hsv hi hvP
  have hφp : φ p = 0 := by
    rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, χ.right_inv h0T]
    exact map_zero Ψ
  set eP := trivializationAt (kernelTorus i u)
    (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) (e₀ p)
  have hmk (w) (hw : w ∈ χ.target) : e₀ (χ.symm w) = Quotient.mk _
      ⟨DelzantQuotient.vertexLift hsv hi w, DelzantQuotient.vertexLift_mem_delzantLevel hsv hi
        (DelzantQuotient.le_of_mem_vertexChart_target hsv hi hvP hw)⟩ :=
    (congrArg e₀ (DelzantQuotient.vertexChart_symm_apply hsv hi hvP
      (DelzantQuotient.le_of_mem_vertexChart_target hsv hi hvP hw))).trans
      (DelzantQuotient.homeomorphOrbitRelQuotient_mk _)
  obtain ⟨g, hg, hgw⟩ := hΔ.exists_continuousAt_trivializationAt_vertexLift hi hsv hvP (e₀ p)
    (hmk 0 h0T ▸ mem_baseSet_trivializationAt _ _ _)
  -- The facet section of `l k` reads as `y_k` times the facet character of `g`.
  obtain ⟨A, hA, hdet⟩ := exists_hasFDerivAt_pi_smul
    (g := fun k y ↦ (facetCharacter i u (l.get k) (g (Ψ.symm y)) : ℂ))
    (fun k ↦ (continuous_subtypeVal.comp (facetCharacter i u (l.get k)).continuous)
      |>.continuousAt.comp (ContinuousAt.comp (by rwa [map_zero]) Ψ.symm.continuous.continuousAt))
    (fun _ ↦ Circle.coe_ne_zero _)
  refine ⟨A, hφp ▸ hA.congr_of_eventuallyEq ?_, hdet⟩
  have hpsrc : p ∈ φ.source := χ.map_target h0T
  -- Near the centre, `Ψ⁻¹ y` lies in the target of the chart and over the base set of `eP`.
  filter_upwards [Ψ.symm.continuous.continuousAt.eventually_mem (by
      rw [map_zero]; exact χ.open_target.mem_nhds h0T),
    (e₀.continuous.continuousAt.comp (hφp ▸ φ.continuousAt_symm (φ.map_source hpsrc)))
      |>.eventually_mem (eP.open_baseSet.mem_nhds (by
        rw [Function.comp_apply, ← hφp, φ.left_inv hpsrc]
        exact mem_baseSet_trivializationAt _ _ _))] with y hw hb
  funext k
  have hj : l.get k ∈ activeSet (facetPairing i u) c v := (hl _).1 (List.get_mem l k)
  have h1 : e₀ (φ.symm y) = _ := hmk _ hw
  rw [Function.comp_apply, h1] at hb
  simp only [Trivialization.pullback_apply, Pullback.lift_mk]
  rw [h1, hΔ.trivializationAt_facetSection_mk_snd hi _ _ hb, hgw _ hw]
  -- The remaining factor is the coordinate of the lift at `l k`, which is `y k`.
  congr 1
  conv_rhs => rw [← Ψ.apply_symm_apply y]
  simp only [Ψ, ContinuousLinearEquiv.trans_apply, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.restrictScalars_apply, listCoordinates_apply,
    complexEuclideanEquivRealProd_symm_apply, DelzantQuotient.vertexLift_fst_of_mem hsv hi _ hj,
    DelzantQuotient.vertexLift_snd_of_mem hsv hi _ hj]

end Vertex

/-! ### The top cohomology -/

section TopDegree

include hΔ hi

/-- **The facet monomial of a vertex evaluates to `±1`.** Let `v` be a vertex of `Δ` and
`j₀ :: l` a list enumerating the facets through `v` once each. For every homological orientation
of `M_Δ`, the facet monomial `D_{j₀} ⌣ ⋯ ⌣ D_{jₙ₋₁}` takes the value `1` or `-1` on the
fundamental class. -/
theorem isUnit_evalFundamentalClass_facetMonomial_cons {v : StrongDual ℝ V}
    (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ) {j : ι} {l : List ι}
    (hl : ∀ k, k ∈ j :: l ↔ k ∈ activeSet (facetPairing i u) c v) (hnd : (j :: l).Nodup)
    (o : letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hi.t2Space_delzantQuotient (u := u) (c := c)
      HomologicalOrientation (DelzantQuotient i u c) 𝐄 (2 * (j :: l).length))
    (hn : finrank ℝ 𝐄 = 2 * (j :: l).length) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hi.t2Space_delzantQuotient (u := u) (c := c)
    haveI := compactSpace_delzantQuotient (c := c) hΔ.isBounded
    IsUnit (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
      (hΔ.facetMonomial hi (j :: l))).down := by
  classical
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hi.t2Space_delzantQuotient (u := u) (c := c)
  have := compactSpace_delzantQuotient (c := c) hΔ.isBounded
  let _ := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  have hsv := hΔ.isSmoothVertex v hv
  have hvP : v ∈ facetPolyhedron i u c := hv.1
  obtain ⟨A, hA, hdet⟩ := hΔ.exists_hasFDerivAt_facetSection hi hsv hvP hl hnd
  set e₀ := (DelzantQuotient.homeomorphOrbitRelQuotient i u c).toContinuousMap
  -- The facet monomial is the Euler class of the sum of the facet lines of the list.
  rw [hΔ.facetMonomial_cons_eq_degreeTwoCupMultilinear hi]
  simp_rw [hΔ.facetClass_eq_firstChernClass hi]
  have (k : Fin (j :: l).length) (x : DelzantQuotient i u c) : IsScalarTower ℝ ℂ
      ((⇑e₀ *ᵖ (AssociatedBundle (kernelTorus i u)
        (orbitRelFiber (kernelTorus i u) (delzantLevel i u c))
        (CharacterLine (facetCharacter i u ((j :: l).get k))))) x) :=
    Pullback.instIsScalarTower _ x
  -- Its sum of facet sections vanishes only over `v`, transversely.
  refine isUnit_evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass o hn
    (fun k ↦ CharacterLine.finrank_eq_one _)
    (σ := fun k x ↦ hΔ.facetSection hi ((j :: l).get k) (e₀ x)) (fun k ↦ ?_)
    (hΔ.forall_facetSection_eq_zero_iff hi (hsv.surjective_linearCombination_real hi) hv hl
      (DelzantQuotient.reducedMomentMap_vertexChart_symm_zero hsv hi hvP))
    (fun k ↦ (trivializationAt _ _ (e₀ ((DelzantQuotient.vertexChart hsv hi hvP).symm 0))).pullback
      e₀) (fun k ↦ mem_baseSet_trivializationAt _ _ _)
    _ ((DelzantQuotient.vertexChart hsv hi hvP).map_target
      (DelzantQuotient.zero_mem_vertexChart_target hsv hi hvP)) hA hdet
  exact (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2
    (continuous_id.prodMk ((hΔ.continuous_facetSection hi _).comp e₀.continuous))

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- A list enumerating the facets through a vertex of `Δ` once each has length the dimension of
`V`. -/
theorem length_eq_finrank_of_forall_mem_iff {v : StrongDual ℝ V}
    (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ activeSet (facetPairing i u) c v) (hnd : l.Nodup) :
    l.length = finrank ℝ V := by
  classical
  rw [← hi.finrank_eq, ← (hΔ.isSmoothVertex v hv).ncard_activeSet,
    ← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp [hl]

/-- **The facet monomial of a vertex generates the top cohomology.** For a vertex `v` of `Δ` and a
list `l` enumerating the facets through `v` once each, the facet monomial `D_{j₁} ⌣ ⋯ ⌣ D_{jₙ}`
generates `H²ⁿ(M_Δ; ℤ)`, `n = dim V`. -/
theorem span_facetMonomial_eq_top {v : StrongDual ℝ V}
    (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ activeSet (facetPairing i u) c v) (hnd : l.Nodup) :
    Submodule.span ℤ {hΔ.facetMonomial hi l} = ⊤ := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hi.t2Space_delzantQuotient (u := u) (c := c)
  have := compactSpace_delzantQuotient (c := c) hΔ.isBounded
  cases l with
  | nil =>
    -- The empty monomial is the unit class, which spans `H⁰` of the connected manifold `M_Δ`.
    have := hΔ.connectedSpace_delzantQuotient hi
    have := ChartedSpace.locallyPathConnectedSpace 𝐄 (DelzantQuotient i u c)
    have : PathConnectedSpace (DelzantQuotient i u c) :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    rw [← ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv
        (2 * [].length)).span_singleton_apply_eq_top_iff, facetMonomial_nil]
    exact TopCat.uliftIntegralCohomologyEquiv_homologyπ_constSingularCocycle
      (TopCat.of (DelzantQuotient i u c)) ▸ span_singularCohomologyZeroOne_eq_top
  | cons j l =>
    have hlen := hΔ.length_eq_finrank_of_forall_mem_iff hi hv hl hnd
    obtain ⟨o⟩ : Nonempty (HomologicalOrientation (DelzantQuotient i u c) 𝐄
        (2 * (j :: l).length)) := by
      rw [hlen]
      exact hΔ.nonempty_homologicalOrientation_delzantQuotient hi
    have hn : finrank ℝ 𝐄 = 2 * (j :: l).length := by
      rw [hΔ.finrank_delzantQuotientModelSpace hi, hlen]
    exact (hΔ.span_singleton_eq_top_iff_isUnit_evalFundamentalClass hi o hn _).2
      (hΔ.isUnit_evalFundamentalClass_facetMonomial_cons hi hv hl hnd o hn)

/-- **The image of the point class generates the top cohomology.** The component in degree
`2n`, `n` the rank of the lattice, of the image of the point class under the facet ring map
spans `H²ⁿ(M_Δ; ℤ)`. -/
theorem span_facetRingCohomologyMap_pointClass_eq_top :
    ℤ ∙ hΔ.facetRingCohomologyMap hi (finrank ℤ N)
      ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩ = ⊤ := by
  classical
  obtain ⟨v, hv⟩ := hΔ.extremePoints_nonempty
  set l := (activeSet (facetPairing i u) c v).toFinset.toList
  have hl (j : ι) : j ∈ l ↔ j ∈ activeSet (facetPairing i u) c v := by simp [l]
  have hnd : l.Nodup := Finset.nodup_toList _
  have hlen : l.length = finrank ℤ N := by
    rw [hΔ.length_eq_finrank_of_forall_mem_iff hi hv hl hnd, hi.finrank_eq]
  have h := congrArg (fun x ↦ x (finrank ℤ N)) (hΔ.facetRingAlgHom_apply_coe hi
    ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩)
  simp only [DirectSum.of_eq_same] at h
  rw [← h, ← hlen, hΔ.facetRingAlgHom_pointClass hi hv hl hnd, DirectSum.of_eq_same,
    LinearEquiv.span_singleton_apply_eq_top_iff]
  exact hΔ.span_facetMonomial_eq_top hi hv hl hnd

/-- **The theorem of Danilov and Jurkiewicz.** The homomorphism from the facet ring
`ℤ[D_j | j ∈ ι] ⧸ (I_SR + J)` of a Delzant polytope to the even integral cohomology ring
`⨁ k, H^{2k}(M_Δ; ℤ)` of its symplectic toric manifold, sending each generator to its facet class,
is bijective. -/
theorem bijective_facetRingAlgHom : Function.Bijective (hΔ.facetRingAlgHom hi) :=
  (hΔ.bijective_facetRingAlgHom_iff hi).2 (hΔ.span_facetRingCohomologyMap_pointClass_eq_top hi)

end TopDegree

end TauCeti.Toric.IsDelzant
