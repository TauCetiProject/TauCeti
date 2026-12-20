/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Geometry.Toric.Delzant.FacetRing.Graded
public import TauCeti.Geometry.Toric.Delzant.FacetRing.PointClass
public import TauCeti.Geometry.Toric.Delzant.Quotient.StanleyReisner

/-!
# The facet ring maps to the cohomology ring of a Delzant toric manifold

Let `i : N →+ V` be an integral lattice and `(u, c)` the facet presentation of a Delzant polytope
`Δ`, with symplectic toric manifold `M_Δ` (`TauCeti.Toric.DelzantQuotient i u c`) and facet
classes `D_j ∈ H²(M_Δ; ℤ)` (`TauCeti.Toric.IsDelzant.facetClass`). The facet presentation ring

`ℤ[D_j | j ∈ ι] ⧸ (I_SR + J)` (`TauCeti.Toric.FacetRing i u c ℤ`)

has one generator for each facet, the Stanley–Reisner relations `∏_{j ∈ s} D_j = 0` of the
nonfaces `s` and the linear relations `∑_j m(u_j) D_j = 0` of the integral characters
`m : N →+ ℤ`. The facet classes satisfy both families of relations
(`TauCeti.Toric.IsDelzant.facetMonomial_eq_zero_of_isNonface`,
`TauCeti.Toric.IsDelzant.sum_zsmul_facetClass_eq_zero`). This file assembles them into a
homomorphism of `ℤ`-algebras

`FacetRing i u c ℤ →ₐ[ℤ] ⨁ k, H^{2k}(M_Δ; ℤ)`,  `D_j ↦ D_j`

(`TauCeti.Toric.IsDelzant.facetRingAlgHom`), into the even cohomology ring of `M_Δ` with its cup
product (`TopCat.evenSingularCohomologyGCommRing`). The theorem of Danilov and Jurkiewicz says
that this homomorphism is an isomorphism (`TauCeti.Toric.IsDelzant.bijective_facetRingAlgHom`, in
`TauCeti.Geometry.Toric.Delzant.Quotient.DanilovJurkiewicz.Isomorphism`); for the standard simplex,
whose Delzant quotient is `ℂPⁿ`, it is also computed directly through the Hopf line in
`TauCeti.Geometry.Toric.Delzant.Quotient.Simplex.CohomologyRing`
(`TauCeti.Toric.bijective_facetRingAlgHom_isDelzant_simplex`).

The facet classes are formed with singular chain coefficients and cochain values `ULift ℤ`, and
multiplied along the multiplication of `ULift ℤ`, while the cohomology ring is formed with the unit
coefficients `ℤ` of `ModuleCat ℤ`. The homomorphism reads each facet class in unit coefficients
through `TopCat.uliftIntegralCohomologyEquiv`, which carries the cup products to one another
(`TopCat.uliftIntegralCohomologyEquiv_singularCup`). So the monomial `D_{j₁} ⋯ D_{j_r}` of the facet
ring goes to the facet monomial `D_{j₁} ⌣ ⋯ ⌣ D_{j_r}` (`TauCeti.Toric.IsDelzant.facetMonomial`)
read in unit coefficients, in degree `2r` (`TauCeti.Toric.IsDelzant.facetRingAlgHom_mk_prod`).

The homomorphism preserves the grading: it sends the degree-`m` part of the facet ring to the
summand `H^{2m}(M_Δ; ℤ)` (`TauCeti.Toric.IsDelzant.facetRingAlgHom_apply_coe`), through the
linear map `TauCeti.Toric.IsDelzant.facetRingCohomologyMap`.

## Main definitions

* `TauCeti.Toric.IsDelzant.facetRingAlgHom`: the homomorphism from the facet ring to the even
  integral cohomology ring of `M_Δ` sending each generator to its facet class.
* `TauCeti.Toric.IsDelzant.facetRingCohomologyMap`: the component of the homomorphism from the
  degree-`m` part of the facet ring to `H^{2m}(M_Δ; ℤ)`.

## Main results

* `TauCeti.Toric.IsDelzant.facetRingAlgHom_mk_X`: the generator `D_j` goes to the facet class
  `D_j`, in degree `2`.
* `TauCeti.Toric.IsDelzant.facetRingAlgHom_mk_prod`: the monomial `D_{j₁} ⋯ D_{j_r}` goes to the
  cup product of the facet classes, in degree `2r`.
* `TauCeti.Toric.IsDelzant.facetRingAlgHom_apply_coe`: a class of degree `m` goes to the summand
  `H^{2m}(M_Δ; ℤ)`.
* `TauCeti.Toric.IsDelzant.facetRingAlgHom_pointClass`: the point class goes to the facet monomial
  of any vertex, in degree `2n`.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2 (the cohomology ring of a smooth projective toric variety).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial DirectSum

-- Integral cup products need `ModuleCat ℤ` to be monoidal linear over `ℤ` for the `ℤ`-linear
-- structure found by instance search.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TauCeti.Toric.IsDelzant

variable {ι N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} [Fintype ι] [FiniteDimensional ℝ V]
  (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

-- The cohomology ring `TopCat.evenSingularCohomologyGCommRing` is formed with the `ℤ`-linear
-- structure of a category of modules, as is the codomain of `TopCat.uliftIntegralCohomologyEquiv`.
attribute [local instance 1100] ModuleCat.instLinear

/-- The generators of the facet ring, sent to the facet classes `D_j ∈ H²(M_Δ; ℤ)` read in unit
coefficients, in the summand of degree `2` of the even cohomology ring. -/
private def facetRingGenerator (j : ι) :
    ⨁ k : ℕ, ((TopCat.of (DelzantQuotient i u c)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) (2 * k) : Type) :=
  DirectSum.of _ 1
    ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv 2 (hΔ.facetClass hi j))

/-- The product of the generators along a list of facets is the facet monomial of the list, read
in unit coefficients, in degree `2r` for a list of length `r`. -/
private theorem prod_map_facetRingGenerator (l : List ι) :
    (l.map (hΔ.facetRingGenerator hi)).prod =
      DirectSum.of _ l.length ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv
        (2 * l.length) (hΔ.facetMonomial hi l)) := by
  set X := TopCat.of (DelzantQuotient i u c)
  induction l with
  | nil =>
    -- The facet monomial of the empty list is the unit class.
    rw [List.map_nil, List.prod_nil, TopCat.one_evenSingularCohomology, facetMonomial_nil]
    exact congrArg (DirectSum.of _ 0)
      X.uliftIntegralCohomologyEquiv_homologyπ_constSingularCocycle.symm
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, ih, facetRingGenerator,
      TopCat.of_mul_of_evenSingularCohomology, facetMonomial_cons]
    -- The left side is a cup product in the summand `1 + r`; move it to the summand `r + 1`.
    have key : ∀ (a : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)
        (b : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * l.length))
        (m : ℕ), 1 + l.length = m → ∀ h : 2 + 2 * l.length = 2 * m,
        DirectSum.of (fun k : ℕ ↦ (X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ)) (2 * k) : Type)) (1 + l.length)
          (X.singularCup ℤ (λ_ _).inv (λ_ _).hom (2 * 1) (2 * l.length) (2 * (1 + l.length))
            (mul_add 2 1 l.length).symm a b) =
        DirectSum.of _ m
          (X.singularCup ℤ (λ_ _).inv (λ_ _).hom 2 (2 * l.length) (2 * m) h a b) := by
      rintro _ _ _ rfl _
      -- The degrees `2 * 1` and `2` of the first factor agree by reducing the `Nat`
      -- multiplication, and the two proofs of the degree equation by proof irrelevance.
      rfl
    refine (key _ _ (l.length + 1) (add_comm 1 l.length) (by ring)).trans ?_
    -- Reading in unit coefficients carries the cup product along the multiplication of `ULift ℤ`
    -- to the cup product along the left unitor.
    exact congrArg (DirectSum.of _ (l.length + 1))
      (X.uliftIntegralCohomologyEquiv_singularCup _ _ _ _ _ _).symm

/-- Evaluated at the facet classes, the monomial `D_{j₁} ⋯ D_{j_r}` is the facet monomial of the
list `[j₁, …, j_r]`, read in unit coefficients. -/
private theorem aeval_facetRingGenerator_prod_map_X (l : List ι) :
    aeval (hΔ.facetRingGenerator hi) (l.map (X : ι → MvPolynomial ι ℤ)).prod =
      DirectSum.of _ l.length ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv
        (2 * l.length) (hΔ.facetMonomial hi l)) := by
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def, aeval_X]
  exact hΔ.prod_map_facetRingGenerator hi l

/-- The facet classes satisfy the relations of the facet ring: the Stanley–Reisner relations of
the nonfaces and the linear relations of the integral characters. -/
private theorem facetIdeal_le_ker_aeval_facetRingGenerator :
    facetIdeal i u c ℤ ≤
      RingHom.ker (aeval (hΔ.facetRingGenerator hi)).toRingHom := by
  rw [facetIdeal_le_iff, stanleyReisnerIdeal_le_iff, linearRelationIdeal_le_iff]
  refine ⟨fun s hs ↦ ?_, fun m ↦ ?_⟩
  · -- The monomial of a nonface goes to its facet monomial, which vanishes.
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Finset.prod_map_toList,
      aeval_facetRingGenerator_prod_map_X,
      hΔ.facetMonomial_eq_zero_of_isNonface hi hs
        fun j hj ↦ Finset.mem_toList.2 hj, map_zero, map_zero]
  · -- The linear relation of `m` goes to `∑_j m(u_j) D_j = 0`.
    have h := congrArg (fun x ↦ DirectSum.of (fun k : ℕ ↦
      ((TopCat.of (DelzantQuotient i u c)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) (2 * k) : Type)) 1
      ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv 2 x))
      (hΔ.sum_zsmul_facetClass_eq_zero hi m)
    simp only [map_sum, map_zero] at h
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linearRelation_def, map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, aeval_C, aeval_X, facetRingGenerator]
    simp

/-- **The facet ring maps to the cohomology ring.** For a Delzant polytope `Δ`, the homomorphism of
`ℤ`-algebras from the facet presentation ring `ℤ[D_j | j ∈ ι] ⧸ (I_SR + J)` to the even integral
cohomology ring `⨁ k, H^{2k}(M_Δ; ℤ)` of the symplectic toric manifold `M_Δ` sending each generator
`D_j` to the facet class `D_j ∈ H²(M_Δ; ℤ)`, the first Chern class of the `j`-th facet line, read in
unit coefficients. It is well defined because the facet classes satisfy the Stanley–Reisner and the
linear relations. -/
def facetRingAlgHom :
    FacetRing i u c ℤ →ₐ[ℤ] ⨁ k : ℕ, ((TopCat.of (DelzantQuotient i u c)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * k) : Type) :=
  Ideal.Quotient.liftₐ _ (aeval (hΔ.facetRingGenerator hi))
    fun _ hp ↦ RingHom.mem_ker.1 (hΔ.facetIdeal_le_ker_aeval_facetRingGenerator hi hp)

/-- The homomorphism `TauCeti.Toric.IsDelzant.facetRingAlgHom` evaluates polynomials at the facet
classes. -/
private theorem facetRingAlgHom_mk (p : MvPolynomial ι ℤ) :
    hΔ.facetRingAlgHom hi (Ideal.Quotient.mk _ p) = aeval (hΔ.facetRingGenerator hi) p :=
  Ideal.Quotient.lift_mk _ _ _

/-- **The generators go to the facet classes.** The homomorphism
`TauCeti.Toric.IsDelzant.facetRingAlgHom` sends the generator `D_j` of the facet ring to the facet
class `D_j ∈ H²(M_Δ; ℤ)`, read in unit coefficients, in the summand of degree `2`. -/
@[simp]
theorem facetRingAlgHom_mk_X (j : ι) :
    hΔ.facetRingAlgHom hi (Ideal.Quotient.mk _ (X j)) =
      DirectSum.of _ 1
    ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv 2 (hΔ.facetClass hi j)) := by
  rw [facetRingAlgHom_mk, aeval_X, facetRingGenerator]

/-- **Monomials go to facet monomials.** The homomorphism
`TauCeti.Toric.IsDelzant.facetRingAlgHom` sends the monomial `D_{j₁} ⋯ D_{j_r}` of the facet ring
to the cup product `D_{j₁} ⌣ ⋯ ⌣ D_{j_r}` of the facet classes
(`TauCeti.Toric.IsDelzant.facetMonomial`), read in unit coefficients, in the summand of degree
`2r`. -/
theorem facetRingAlgHom_mk_prod (l : List ι) :
    hΔ.facetRingAlgHom hi (Ideal.Quotient.mk _ (l.map X).prod) =
      DirectSum.of _ l.length ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv
        (2 * l.length) (hΔ.facetMonomial hi l)) := by
  rw [facetRingAlgHom_mk, aeval_facetRingGenerator_prod_map_X]

/-! ### The graded components of the facet ring map -/

/-- **The degree-`m` component of the facet ring map.** The restriction of
`TauCeti.Toric.IsDelzant.facetRingAlgHom` to the degree-`m` part of the facet ring, followed by the
projection to `H^{2m}(M_Δ; ℤ)`. The facet ring map sends the degree-`m` part into this summand
(`TauCeti.Toric.IsDelzant.facetRingAlgHom_apply_coe`), so nothing is lost by the projection. -/
def facetRingCohomologyMap (m : ℕ) :
    facetRingHomogeneousSubmodule i u c ℤ m →ₗ[ℤ]
      ((TopCat.of (DelzantQuotient i u c)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) (2 * m) : Type) :=
  DirectSum.component ℤ ℕ _ m ∘ₗ (hΔ.facetRingAlgHom hi).toLinearMap ∘ₗ
    (facetRingHomogeneousSubmodule i u c ℤ m).subtype

/-- The component of degree `m` of the facet ring map is the summand `H^{2m}(M_Δ; ℤ)` of the image
of a class of degree `m`. -/
@[simp]
theorem facetRingCohomologyMap_apply {m : ℕ} (a : facetRingHomogeneousSubmodule i u c ℤ m) :
    hΔ.facetRingCohomologyMap hi m a = hΔ.facetRingAlgHom hi a m :=
  (rfl)

/-- The facet ring map sends the class of a product of `m` generators to the summand of
degree `2m`. -/
private theorem exists_facetRingAlgHom_mk_prod_eq_of {m : ℕ} {s : Finset ι} (hs : s.card = m) :
    ∃ h, hΔ.facetRingAlgHom hi (Ideal.Quotient.mk _ (∏ j ∈ s, MvPolynomial.X j)) =
      DirectSum.of (fun k : ℕ ↦ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * k) : Type)) m h := by
  -- The summand of a list monomial is indexed by the length of the list.
  have key : ∀ (k : ℕ) (y : ((TopCat.of (DelzantQuotient i u c)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * k) : Type)), k = m →
      ∃ h, DirectSum.of (fun k : ℕ ↦ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * k) : Type)) k y =
        DirectSum.of _ m h := by
    rintro k y rfl
    exact ⟨y, rfl⟩
  rw [← Finset.prod_map_toList, hΔ.facetRingAlgHom_mk_prod hi]
  exact key _ _ (s.length_toList.trans hs)

/-- **The facet ring map preserves the grading.** It sends a class `a` of degree `m` of the facet
ring to the summand `H^{2m}(M_Δ; ℤ)`, where it is `TauCeti.Toric.IsDelzant.facetRingCohomologyMap`
applied to `a`. -/
theorem facetRingAlgHom_apply_coe {m : ℕ} (a : facetRingHomogeneousSubmodule i u c ℤ m) :
    hΔ.facetRingAlgHom hi a = DirectSum.of _ m (hΔ.facetRingCohomologyMap hi m a) := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  -- The degree-`m` part is spanned by classes of products of `m` generators.
  have key : ∀ y ∈ facetRingHomogeneousSubmodule i u c ℤ m, ∃ h, hΔ.facetRingAlgHom hi y =
      DirectSum.of (fun k : ℕ ↦ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * k) : Type)) m h := by
    intro y hy
    rw [← hΔ.span_range_mk_facetIdeal_descendingMonomial_eq_facetRingHomogeneousSubmodule hi hx m]
      at hy
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨v, rfl⟩ := hy
      beta_reduce
      rw [descendingMonomial_def]
      exact hΔ.exists_facetRingAlgHom_mk_prod_eq_of hi v.property
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨h₁, e₁⟩ := h₁
      obtain ⟨h₂, e₂⟩ := h₂
      exact ⟨h₁ + h₂, by rw [map_add, map_add, e₁, e₂]⟩
    | smul z _ _ h =>
      obtain ⟨h, e⟩ := h
      -- Both actions of `z` are the canonical actions of `ℤ` on additive groups.
      exact ⟨z • h, by rw [map_zsmul, e, map_zsmul]⟩
  obtain ⟨h, hh⟩ := key a a.property
  rw [facetRingCohomologyMap_apply, hh, DirectSum.of_eq_same]

/-- **The image of the point class is the facet monomial of any vertex.** For a vertex `v` of `Δ`
and a list `l` enumerating the facets through `v` once each, the homomorphism from the facet ring to
the even integral cohomology ring of `M_Δ` sends the point class to the facet monomial
`D_{j₁} ⌣ ⋯ ⌣ D_{j_n}` of `l`, in degree `2n`. -/
theorem facetRingAlgHom_pointClass {v : StrongDual ℝ V}
    (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ) {l : List ι}
    (hl : ∀ j, j ∈ l ↔ j ∈ activeSet (facetPairing i u) c v) (hnd : l.Nodup) :
    hΔ.facetRingAlgHom hi (hΔ.pointClass ℤ hi) =
      DirectSum.of _ l.length ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv
        (2 * l.length) (hΔ.facetMonomial hi l)) := by
  classical
  rw [← hΔ.mk_activeMonomial_eq_pointClass hi ⟨v, hv⟩, activeMonomial_def,
    ← hΔ.facetRingAlgHom_mk_prod hi l, ← List.prod_toFinset _ hnd]
  congr 3
  ext j
  simp [hl]

end TauCeti.Toric.IsDelzant
