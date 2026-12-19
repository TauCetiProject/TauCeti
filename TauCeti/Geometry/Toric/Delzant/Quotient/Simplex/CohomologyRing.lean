/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
public import TauCeti.Geometry.Toric.Delzant.FacetRing.Basic
public import TauCeti.Geometry.Toric.Delzant.Quotient.CohomologyRing
public import TauCeti.Geometry.Toric.Delzant.Quotient.Simplex.Symplectic

/-!
# The facet ring of the simplex is the cohomology ring of `ℂPⁿ`

Let `Δ_a` be the standard simplex of size `a > 0` in `(ℝⁿ)*`, `n ≥ 1`, with facets indexed by
`Option (Fin n)`, and let `M_Δ` be its Delzant quotient, the quotient of the sphere `‖z‖² = 2a` of
`ℂ^(Option (Fin n))` by the diagonal circle. This file proves the theorem of Danilov and Jurkiewicz
for this polytope: the homomorphism from the facet presentation ring to the even integral
cohomology ring (`TauCeti.Toric.IsDelzant.facetRingAlgHom`)

`ℤ[D_o | o ∈ Option (Fin n)] ⧸ (I_SR + J) → ⨁ k, H^{2k}(M_Δ; ℤ)`,  `D_o ↦ D_o`,

is bijective (`TauCeti.Toric.bijective_facetRingAlgHom_isDelzant_simplex`).

* **The facet characters.** The kernel torus, the diagonal circle, acts on every coordinate through
  one and the same character `χ` (`TauCeti.Toric.facetCharacter_simplex`). So the diffeomorphism
  `z ↦ z / √(2a)` of the level onto the unit sphere `S²ⁿ⁺¹` of `ℂⁿ⁺¹`
  (`TauCeti.Toric.simplexLevelDiffeomorph`) multiplies by `χ`
  (`TauCeti.Toric.simplexLevelDiffeomorph_smul`). It induces the diffeomorphism
  `g : M_Δ ≅ ℂPⁿ` (`TauCeti.Toric.DelzantQuotient.simplexDiffeomorph`).
* **The facet classes.** Over the orbit space, the level is a principal bundle of the kernel torus,
  and `z ↦ z / √(2a)` is a map of principal bundles to the pullback along `g` of the Hopf bundle,
  equivariant through `χ⁻¹`. Hence the line of every facet character is the dual of the pulled-back
  Hopf line, and every facet class is minus the pullback of the first Chern class `c` of the Hopf
  line (`TauCeti.Toric.facetClass_isDelzant_simplex`):

  `D_o = -g^* c`.

  The Hopf line is the tautological line `O(-1)`
  (`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass_eq_tautological`), so `-c` is the
  hyperplane class.
* **Bijectivity.** The facet ring of the simplex is `ℤ[x] ⧸ (xⁿ⁺¹)`, each `D_o` going to `x`
  (`TauCeti.Toric.facetRingSimplexEquiv`). The class `-c`, read in unit coefficients, generates
  `H²(ℂPⁿ; ℤ)`
  (`TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass`),
  so evaluation at it is an isomorphism `ℤ[x] ⧸ (xⁿ⁺¹) ≃ H*(ℂPⁿ; ℤ)`
  (`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`), and `g` induces an isomorphism
  of cohomology rings (`TopCat.evenSingularCohomologyAlgEquiv`). The facet ring homomorphism is the
  composite of these isomorphisms, since the two agree on the generators.

## Main results

* `TauCeti.Toric.facetCharacter_simplex`: the facet characters of the simplex all agree.
* `TauCeti.Toric.simplexLevelDiffeomorph_smul`: the kernel torus acts on the sphere coordinates
  through the common facet character.
* `TauCeti.Toric.facetClass_isDelzant_simplex`: every facet class of `M_Δ` is minus the pullback of
  the first Chern class of the Hopf line.
* `TauCeti.Toric.bijective_facetRingAlgHom_isDelzant_simplex`: the facet ring of the simplex maps
  bijectively onto the even integral cohomology ring of `M_Δ`.

## References

* V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154,
  Theorem 10.8 (the ring presentation).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2 (the facet lines and the cohomology ring).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.12 (the cohomology ring of `ℂPⁿ`).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Metric Module Real
open scoped TauCeti.ComplexProjectiveSpace

namespace TauCeti.Toric

/-- **The facet characters of the simplex agree.** The kernel torus of the standard simplex is the
diagonal circle (`TauCeti.Toric.mem_ker_facetTorusHom_simplex_iff`), so it acts on all the
coordinates through the same character. -/
theorem facetCharacter_simplex {κ : Type} [Fintype κ] [DecidableEq κ] (o : Option κ) :
    facetCharacter ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) o =
      facetCharacter ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) none := by
  refine ContinuousMonoidHom.ext fun θ ↦ ?_
  have hθ : ∀ o, (θ : Multiplicative (Option κ → AddCircle (2 * π))).toAdd o =
      (θ : Multiplicative (Option κ → AddCircle (2 * π))).toAdd none :=
    mem_ker_facetTorusHom_simplex_iff.1 (mem_kernelTorus.1 θ.property)
  simp only [facetCharacter_apply, torusCoordinateCharacter_apply, hθ o]

variable {n : ℕ} [NeZero n] {a : ℝ}

/-- **Equivariance of the sphere coordinates.** An element `θ` of the kernel torus of the simplex
multiplies the point of the unit sphere `S²ⁿ⁺¹` given by a point of the level
(`TauCeti.Toric.simplexLevelDiffeomorph`) by `χ(θ)`, for the common facet character `χ`
(`TauCeti.Toric.facetCharacter_simplex`). -/
theorem simplexLevelDiffeomorph_smul (ha : 0 < a)
    (θ : kernelTorus ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
      (simplexSupport a)) :
    letI := (isDelzant_simplex ha).delzantLevelChartedSpace (isIntegralLattice_intCast n)
    simplexLevelDiffeomorph n ha (θ • x) =
      facetCharacter ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)) none θ •
        simplexLevelDiffeomorph n ha x := by
  let := (isDelzant_simplex ha).delzantLevelChartedSpace (isIntegralLattice_intCast n)
  have hz : simplexHomogeneousCoord n ((θ • x : delzantLevel ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n)) (simplexSupport a)) :
        EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n))) =
      ((facetCharacter ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)) none θ :
        Circle) : ℂ) • simplexHomogeneousCoord n x := by
    ext k
    rw [simplexHomogeneousCoord_apply, PiLp.smul_apply, simplexHomogeneousCoord_apply,
      ← complexEuclideanEquivRealProd_symm_apply, ← complexEuclideanEquivRealProd_symm_apply,
      complexEuclideanEquivRealProd_symm_kernelTorus_smul_apply, facetCharacter_simplex]
    rfl
  apply Subtype.ext
  -- The circle acts on the unit sphere by scalar multiplication in `ℂⁿ⁺¹`, by definition of the
  -- action of the unit sphere of `ℂ` on spheres.
  have hsmul (c : Circle) (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
      ((c • w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : EuclideanSpace ℂ (Fin (n + 1))) =
        (c : ℂ) • (w : EuclideanSpace ℂ (Fin (n + 1))) :=
    (rfl)
  rw [coe_simplexLevelDiffeomorph_apply, hz, hsmul, coe_simplexLevelDiffeomorph_apply]
  exact smul_comm _ _ _

/-! ### The facet classes of the simplex -/

/-- The map from the orbit space of the level of the simplex to `ℂPⁿ`. -/
private def simplexOrbitMap (ha : 0 < a) :
    C(MulAction.orbitRel.Quotient (kernelTorus ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n))) (delzantLevel ((Int.castAddHom ℝ).compLeft (Fin n))
        (simplexNormal (Fin n)) (simplexSupport a)), ComplexProjectiveSpace n) :=
  letI := (isDelzant_simplex ha).delzantLevelChartedSpace (isIntegralLattice_intCast n)
  letI := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
  (DelzantQuotient.simplexDiffeomorph n ha).toHomeomorph.toContinuousMap.comp
    (DelzantQuotient.homeomorphOrbitRelQuotient _ _ _).symm.toContinuousMap

private theorem simplexOrbitMap_mk (ha : 0 < a)
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
      (simplexSupport a)) :
    letI := (isDelzant_simplex ha).delzantLevelChartedSpace (isIntegralLattice_intCast n)
    simplexOrbitMap ha (Quotient.mk _ x) =
      ComplexProjectiveSpace.mk n (simplexLevelDiffeomorph n ha x) := by
  simp [simplexOrbitMap]

/-- The map of principal bundles from the level of the simplex, over its orbit space, to the Hopf
bundle over `ℂPⁿ`, in the fibre over a point `b` of the orbit space. -/
private def simplexHopfFiber (ha : 0 < a)
    (b : MulAction.orbitRel.Quotient (kernelTorus ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n))) (delzantLevel ((Int.castAddHom ℝ).compLeft (Fin n))
        (simplexNormal (Fin n)) (simplexSupport a)))
    (p : orbitRelFiber (kernelTorus ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
      (delzantLevel ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
        (simplexSupport a)) b) :
    MapFiber (ComplexProjectiveSpace.mk n) (simplexOrbitMap ha b) :=
  letI := (isDelzant_simplex ha).delzantLevelChartedSpace (isIntegralLattice_intCast n)
  ⟨simplexLevelDiffeomorph n ha ((LeftToRightAction.equiv _ _).symm p.val), by
    obtain ⟨y, rfl⟩ := p
    exact (simplexOrbitMap_mk ha _).symm.trans (congrArg _ (orbitRelFiber.proj_apply y).symm)⟩

/-- The fibre map is equivariant through the inverse of the common facet character: the right
action `x · θ = θ⁻¹ • x` on the level becomes the right action `v · u = u • v` of the Hopf
bundle. -/
private theorem simplexHopfFiber_op_smul (ha : 0 < a)
    (b : MulAction.orbitRel.Quotient (kernelTorus ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n))) (delzantLevel ((Int.castAddHom ℝ).compLeft (Fin n))
        (simplexNormal (Fin n)) (simplexSupport a)))
    (p : orbitRelFiber (kernelTorus ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
      (delzantLevel ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
        (simplexSupport a)) b)
    (θ : kernelTorus ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))) :
    simplexHopfFiber ha b (MulOpposite.op θ • p) =
      MulOpposite.op
          ((facetCharacter ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)) none)⁻¹
            θ) •
        simplexHopfFiber ha b p := by
  apply Subtype.ext
  rw [MapFiber.coe_smul, ComplexProjectiveSpace.hopfRightAction_op_smul]
  simp only [simplexHopfFiber, MapFiber.coe_smul, LeftToRightAction.equiv_symm_op_smul,
    simplexLevelDiffeomorph_smul, map_inv]
  rfl

/-- **The facet classes of the simplex.** For `a > 0`, every facet class `D_o` of the Delzant
quotient `M_Δ` of the simplex of size `a` is minus the pullback, along the diffeomorphism
`g : M_Δ ≅ ℂPⁿ` (`TauCeti.Toric.DelzantQuotient.simplexDiffeomorph`), of the first Chern class `c`
of the Hopf line: `D_o = -g^* c`. -/
theorem facetClass_isDelzant_simplex (ha : 0 < a) (o : Option (Fin n)) :
    letI := (isDelzant_simplex ha).delzantLevelChartedSpace (isIntegralLattice_intCast n)
    letI := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
    (isDelzant_simplex ha).facetClass (isIntegralLattice_intCast_compLeft (Fin n)) o =
      -TopCat.singularCohomologyMap
        (TopCat.ofHom (DelzantQuotient.simplexDiffeomorph n ha).toHomeomorph.toContinuousMap) 2
        (ComplexProjectiveSpace.hopfLineFirstChernClass n) := by
  let := (isDelzant_simplex ha).delzantLevelChartedSpace (isIntegralLattice_intCast n)
  let := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
  have hΔ := isDelzant_simplex (κ := Fin n) ha
  have hi := isIntegralLattice_intCast_compLeft (Fin n)
  let := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  have := nonempty_fiber_of_nonempty Circle (MapFiber (ComplexProjectiveSpace.mk n))
  have hφc : Continuous fun x : TotalSpace (kernelTorus ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n))) (orbitRelFiber (kernelTorus ((Int.castAddHom ℝ).compLeft (Fin n))
        (simplexNormal (Fin n))) (delzantLevel ((Int.castAddHom ℝ).compLeft (Fin n))
          (simplexNormal (Fin n)) (simplexSupport a))) ↦
      TotalSpace.mk' Circle (E := ⇑(simplexOrbitMap ha) *ᵖ
        (MapFiber (ComplexProjectiveSpace.mk n))) x.proj (simplexHopfFiber ha x.proj x.snd) :=
    (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2
      (continuous_prodMk.2 ⟨FiberBundle.continuous_proj _ _, continuous_induced_rng.2 <|
        (simplexLevelDiffeomorph n ha).continuous.comp
          (LeftToRightAction.continuous_equiv_symm.comp
            ((MapFiber.totalSpaceHomeomorph _ _).continuous.congr
              fun _ ↦ MapFiber.totalSpaceHomeomorph_apply _))⟩)
  -- The line of `χ⁻¹` is the pulled-back Hopf line.
  have hc := PrincipalBundle.characterFirstChernClass_eq_of_equivariant _
    (⇑(simplexOrbitMap ha) *ᵖ (MapFiber (ComplexProjectiveSpace.mk n))) _
    (simplexHopfFiber ha) (simplexHopfFiber_op_smul ha) hφc
  rw [← PrincipalBundle.characterFirstChernClass_id,
    PrincipalBundle.characterFirstChernClass_pullback,
    ComplexProjectiveSpace.characterFirstChernClass_hopf_id,
    PrincipalBundle.characterFirstChernClass_inv] at hc
  rw [IsDelzant.facetClass_def, facetCharacter_simplex,
    ← neg_neg (PrincipalBundle.characterFirstChernClass _ _), hc, LinearMap.map_neg, neg_inj,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
  congr 3
  ext x
  simp [simplexOrbitMap]

/-! ### The cohomology ring -/

section CohomologyRing

-- The cohomology ring `TopCat.evenSingularCohomologyGCommRing` is formed with the `ℤ`-linear
-- structure of a category of modules, as is the codomain of `TopCat.uliftIntegralCohomologyEquiv`.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt
attribute [local instance 1100] ModuleCat.instLinear

/-- **The theorem of Danilov and Jurkiewicz for the simplex.** For `a > 0`, the homomorphism from
the facet presentation ring of the standard simplex of size `a` to the even integral cohomology
ring of its Delzant quotient `M_Δ ≅ ℂPⁿ`, sending each generator to its facet class
(`TauCeti.Toric.IsDelzant.facetRingAlgHom`), is bijective. So the facet presentation
`ℤ[x] ⧸ (xⁿ⁺¹)` of the simplex (`TauCeti.Toric.facetRingSimplexEquiv`) is the integral cohomology
ring of `ℂPⁿ`, with `x` the hyperplane class. -/
theorem bijective_facetRingAlgHom_isDelzant_simplex (ha : 0 < a) :
    Function.Bijective ((isDelzant_simplex (κ := Fin n) ha).facetRingAlgHom
      (isIntegralLattice_intCast_compLeft (Fin n))) := by
  let := (isDelzant_simplex ha).delzantLevelChartedSpace (isIntegralLattice_intCast n)
  let := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
  -- The hyperplane class `-c` generates `H²(ℂPⁿ; ℤ)`.
  have hc : Submodule.span ℤ
      {-(TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
        (ComplexProjectiveSpace.hopfLineFirstChernClass n)} = ⊤ := by
    rw [← Set.neg_singleton, Submodule.span_neg,
      ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass]
  set S := facetRingSimplexEquiv (k := ℤ) (κ := Fin n) ha
  set T := Ideal.quotientEquivAlgOfEq ℤ (A := Polynomial ℤ)
    (congrArg (fun m : ℕ ↦ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (m + 1)})
      (Fintype.card_fin n))
  set Φ := ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv hc
  set Ψ := TopCat.evenSingularCohomologyAlgEquiv (k := ℤ)
    (TopCat.isoOfHomeo (X := TopCat.of (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n)) (simplexSupport a))) (Y := TopCat.of (ComplexProjectiveSpace n))
      (DelzantQuotient.simplexDiffeomorph n ha).toHomeomorph)
  -- On the generators, both sides give the facet class `-g^* c`.
  have hX (o : Option (Fin n)) : (isDelzant_simplex (κ := Fin n) ha).facetRingAlgHom
      (isIntegralLattice_intCast_compLeft (Fin n)) (Ideal.Quotient.mk _ (MvPolynomial.X o)) =
      Ψ (Φ (T (S (Ideal.Quotient.mk _ (MvPolynomial.X o))))) := by
    simp only [IsDelzant.facetRingAlgHom_mk_X, Nat.reduceMul, facetClass_isDelzant_simplex ha,
      map_neg, facetRingSimplexEquiv_mk_X, Ideal.quotientEquivAlgOfEq_mk,
      ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv_mk, Polynomial.aeval_X,
      TopCat.evenSingularCohomologyAlgEquiv_apply, TopCat.isoOfHomeo_hom, neg_inj, Ψ, Φ, T, S]
    rw [TopCat.evenSingularCohomologyAlgHom_of, TopCat.uliftIntegralCohomologyEquiv_naturality]
  -- Hence everywhere, as all the maps are ring homomorphisms.
  have key (x) : (isDelzant_simplex (κ := Fin n) ha).facetRingAlgHom
      (isIntegralLattice_intCast_compLeft (Fin n)) x = Ψ (Φ (T (S x))) := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C r => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p o hp => simp only [map_mul, hp, hX]
  rw [show ⇑((isDelzant_simplex (κ := Fin n) ha).facetRingAlgHom
      (isIntegralLattice_intCast_compLeft (Fin n))) = Ψ ∘ Φ ∘ T ∘ S from funext key]
  -- `AlgEquiv.bijective` would synthesize the `ℤ`-algebra structures of these rings, which need
  -- not be the ones in the types of `Φ` and `Ψ`; `EquivLike.bijective` reads them off the types.
  exact (EquivLike.bijective Ψ).comp ((EquivLike.bijective Φ).comp
    ((EquivLike.bijective T).comp (EquivLike.bijective S)))

end CohomologyRing

end TauCeti.Toric
