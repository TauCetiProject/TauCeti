/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isomorphism
public import TauCeti.Geometry.Toric.Delzant.Quotient.ToricOrbifold

import TauCeti.Geometry.Toric.Delzant.Irredundant
import TauCeti.Geometry.Toric.Delzant.Quotient.Naturality

/-!
# Isomorphic toric orbifolds of labeled polytopes have the same labeled polytope

Lerman and Tolman attach a compact symplectic toric orbifold to every labeled polytope: a rational
simple polytope `Δ` with a positive integer on each facet. Let `i : N →+ V` be an integral lattice,
let `(u, c)` be the primitive inward normals and support constants of `Δ`
(`TauCeti.Toric.IsRationalSimple`) and let `m j` be the label of the facet `j`. The orbifold is
presented by Delzant's construction for `(m j • u j, m j * c j)`, that is, by the level
`Z ⊆ ℂ^ι` with the homomorphism of tori `(ℝ / 2πℤ)^ι → T = V / 2π i(N)`
(`TauCeti.Toric.IsRationalSimple.isToricOrbifoldPresentation_delzantLevel`).

This file proves that the toric orbifolds of two labeled polytopes for the same lattice are
isomorphic, by an equivariant symplectic bijection matching the moment maps
(`TauCeti.SmoothTwoForm.IsToricOrbifoldIso`), exactly when the labeled polytopes agree up to the
naming of the facets. So labeled polytopes inject into the isomorphism classes of toric orbifolds.

An isomorphism preserves the image of the moment map, which is `Δ`, and a rational simple polytope
determines its primitive normals and support constants. It also preserves the orders of the orbifold
isotropy groups, and over the relative interior of the facet `j` this order is `m j`. Conversely,
renaming the facets permutes the coordinates of `ℂ^ι`, which preserves the standard symplectic form,
the levels and the kernels of the homomorphisms to `T`.

The theorem `TauCeti.Toric.IsRationalSimple.eq_of_isPrincipal` recovers the labels of a fixed
polytope from the Morita class of the action groupoid of `ker π` on `Z`. Here the isomorphism is a
map of orbit spaces, the polytope is not fixed in advance, and the labels come from an invariant of
all toric orbifold presentations
(`TauCeti.SmoothTwoForm.IsToricOrbifoldIso.natCard_stabilizer_ker_eq`).

## Main results

* `TauCeti.Toric.exists_isToricOrbifoldIso_delzantLevel_comp_equiv`: renaming the facets of a simple
  presentation gives an isomorphic toric orbifold.
* `TauCeti.Toric.IsRationalSimple.exists_isToricOrbifoldIso_delzantLevel_iff`: the toric orbifolds
  of two labeled polytopes are isomorphic exactly when the labeled polytopes agree up to renaming
  the facets.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Theorem 1.5.
-/

public section

noncomputable section

open Module MulAction Set Real
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance instFactTwoPiPosIsomorphism : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι ι' N V : Type*} [Fintype ι] [Fintype ι'] [AddCommGroup N] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### Relabelling the facets -/

/-- **Renaming the facets gives an isomorphic toric orbifold.** Let `(u, c)` be a facet presentation
in an integral lattice, with linearly independent active real normals at each point of the
polyhedron, real normals spanning `V`, and a point on no facet, and let `e : ι' ≃ ι` be a bijection.
Permuting the coordinates of `ℂ^ι'` along `e` induces an isomorphism from the toric orbifold of
`(u ∘ e, c ∘ e)` to that of `(u, c)`. The conditions `hΔ'` and `hβ'` follow from `hΔ` and `hβ`; they
are arguments because the atlas and the moment map of the level of `(u ∘ e, c ∘ e)` take them. -/
theorem exists_isToricOrbifoldIso_delzantLevel_comp_equiv (e : ι' ≃ ι)
    (hΔ : ∀ y ∈ facetPolyhedron i u c,
      LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (hΔ' : ∀ y ∈ facetPolyhedron i (u ∘ e) (c ∘ e),
      LinearIndepOn ℝ (fun j ↦ i ((u ∘ e) j)) (activeSet (facetPairing i (u ∘ e)) (c ∘ e) y))
    (hβ' : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i ((u ∘ e) j)))
    (hi : IsIntegralLattice i)
    (hne : ∃ y ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c y = ∅) :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := delzantLevelChartedSpace hΔ' hβ'
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := isManifold_delzantLevel hΔ' hβ' ∞
    haveI := hi.discreteTopology_range_smul (2 * π)
    ∃ φ : Quotient (orbitRel (AddMonoidHom.toMultiplicative (facetTorusHom i (u ∘ e) (2 * π))).ker
          (delzantLevel i (u ∘ e) (c ∘ e))) ≃
        Quotient (orbitRel (AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π))).ker
          (delzantLevel i u c)),
      SmoothTwoForm.IsToricOrbifoldIso (IT := 𝓘(ℝ, V))
        (SmoothForm.mpullback
          ((↑) : delzantLevel i (u ∘ e) (c ∘ e) → EuclideanSpace ℝ ι' × EuclideanSpace ℝ ι')
          (contMDiff_coe_delzantLevel hΔ' hβ') stdSymplecticForm.constSmooth)
        (AddMonoidHom.toMultiplicative (facetTorusHom i (u ∘ e) (2 * π)))
        (fun z ↦ (DelzantQuotient.reducedMomentMap hβ' (DelzantQuotient.mk z)).toLinearMap)
        (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth)
        (AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π)))
        (fun z ↦ (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z)).toLinearMap) φ := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := delzantLevelChartedSpace hΔ' hβ'
  have := isManifold_delzantLevel hΔ hβ ∞
  have := isManifold_delzantLevel hΔ' hβ' ∞
  have := contMDiffVAdd_delzantLevel hΔ hβ
  have := hi.discreteTopology_range_smul (2 * π)
  let f := delzantLevelCongr (i := i) (u := u) (c := c) e
    fun _ ↦ weightReindex_mem_delzantLevel_iff e
  let χ : Multiplicative (ι' → AddCircle (2 * π)) →* Multiplicative (ι → AddCircle (2 * π)) :=
    (LinearMap.funLeft ℤ (AddCircle (2 * π)) e.symm).toAddMonoidHom.toMultiplicative
  have hχ (θ) : (facetTorusHom i u (2 * π)).toMultiplicative (χ θ) =
      (facetTorusHom i (u ∘ e) (2 * π)).toMultiplicative θ :=
    congrArg Multiplicative.ofAdd (facetTorusHom_comp_equiv i u (2 * π) e θ.toAdd).symm
  have hfχ (θ : Multiplicative (ι' → AddCircle (2 * π))) (z) : f (θ • z) = χ θ • f z :=
    delzantLevelCongr_vadd e _ θ.toAdd z
  have hf : ContMDiff 𝓘(ℝ, Fin (Fintype.card ι' + finrank ℝ V) → ℝ)
      𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞ f := by
    convert contMDiff_codRestrict_delzantLevel hΔ hβ
      ((weightReindex e).contDiff.contMDiff.comp (contMDiff_coe_delzantLevel hΔ' hβ'))
      (fun x ↦ (weightReindex_mem_delzantLevel_iff e).2 x.property) using 1
    exact funext fun x ↦ Subtype.ext (coe_delzantLevelCongr e _ x)
  -- The relabelling of coordinates is linear and preserves the standard symplectic forms.
  have hL : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm
      (weightReindex e : (EuclideanSpace ℝ ι' × EuclideanSpace ℝ ι') ≃ₗ[ℝ]
        EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ stdSymplecticForm_weightReindex e v w
  have hr (z) : DelzantQuotient.relabel e (DelzantQuotient.mk z) = DelzantQuotient.mk (f z) :=
    (DelzantQuotient.relabel_mk e z).trans
      (congrArg _ (Subtype.ext (coe_delzantLevelCongr e _ z).symm))
  -- The kernels are the kernel tori, by definition (`MonoidHom.coe_toMultiplicative_ker`).
  refine ⟨((DelzantQuotient.homeomorphOrbitRelQuotient i (u ∘ e) (c ∘ e)).symm.trans
    ((DelzantQuotient.relabel e).trans (DelzantQuotient.homeomorphOrbitRelQuotient i u c))).toEquiv,
    (isToricOrbifoldPresentation_delzantLevel hΔ hβ hi
      hne).isToricOrbifoldIso_of_isSymplecticMap hf
        ((SmoothTwoForm.isSymplecticMap_iff_mpullback_eq hf).2 ?_) χ hχ hfχ (fun z ↦ ?_)
          fun z ↦ ?_⟩
  · rw [SmoothForm.mpullback_mpullback_of_comp_eq hf (contMDiff_coe_delzantLevel hΔ hβ)
        (contMDiff_coe_delzantLevel hΔ' hβ') (weightReindex e).toDiffeomorph.contMDiff
        (funext fun x ↦ coe_delzantLevelCongr e _ x),
      SymplecticForm.IsSymplectomorphism.mpullback_constSmooth hL]
  · rw [← hr, DelzantQuotient.reducedMomentMap_relabel e hβ hβ']
  · refine Eq.trans (congrArg (fun q ↦ DelzantQuotient.homeomorphOrbitRelQuotient i u c
      (DelzantQuotient.relabel e q)) (DelzantQuotient.homeomorphOrbitRelQuotient_symm_mk z)) ?_
    exact (congrArg _ (hr z)).trans (DelzantQuotient.homeomorphOrbitRelQuotient_mk _)

/-! ### Labeled polytopes -/

namespace IsRationalSimple

variable {u' : ι' → N} {c' : ι' → ℝ} {m : ι → ℕ} {m' : ι' → ℕ}

/-- **Toric orbifolds of labeled polytopes are classified by the labeled polytopes.** Let `(u, c)`
and `(u', c')` be rational simple presentations of two polytopes in the same integral lattice, with
labels `m j ≠ 0` and `m' j ≠ 0`. The toric orbifolds given by Delzant's construction for
`(m j • u j, m j * c j)` and `(m' j • u' j, m' j * c' j)` are isomorphic, as symplectic orbifolds
with an action of `V / 2π i(N)` and a moment map, exactly when a bijection of the facets matches the
primitive normals, the support constants and the labels. -/
theorem exists_isToricOrbifoldIso_delzantLevel_iff (hΔ : IsRationalSimple i u c)
    (hΔ' : IsRationalSimple i u' c') (hi : IsIntegralLattice i) (hm : ∀ j, m j ≠ 0)
    (hm' : ∀ j, m' j ≠ 0) :
    have hS := fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm
    have hS' := fun _ ↦ hΔ'.linearIndepOn_real_activeSet_nsmul hi hm'
    have hβ := (surjective_linearCombination_real_nsmul_iff hm).2
      hΔ.surjective_linearCombination_real
    have hβ' := (surjective_linearCombination_real_nsmul_iff hm').2
      hΔ'.surjective_linearCombination_real
    letI := delzantLevelChartedSpace hS hβ
    letI := delzantLevelChartedSpace hS' hβ'
    haveI := isManifold_delzantLevel hS hβ ∞
    haveI := isManifold_delzantLevel hS' hβ' ∞
    haveI := hi.discreteTopology_range_smul (2 * π)
    (∃ φ, SmoothTwoForm.IsToricOrbifoldIso (IT := 𝓘(ℝ, V))
        (SmoothForm.mpullback
          ((↑) : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j) →
            EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hS hβ) stdSymplecticForm.constSmooth)
        (AddMonoidHom.toMultiplicative (facetTorusHom i (fun j ↦ m j • u j) (2 * π)))
        (fun z ↦ (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z)).toLinearMap)
        (SmoothForm.mpullback
          ((↑) : delzantLevel i (fun j ↦ m' j • u' j) (fun j ↦ m' j * c' j) →
            EuclideanSpace ℝ ι' × EuclideanSpace ℝ ι')
          (contMDiff_coe_delzantLevel hS' hβ') stdSymplecticForm.constSmooth)
        (AddMonoidHom.toMultiplicative (facetTorusHom i (fun j ↦ m' j • u' j) (2 * π)))
        (fun z ↦ (DelzantQuotient.reducedMomentMap hβ' (DelzantQuotient.mk z)).toLinearMap) φ) ↔
      ∃ e : ι ≃ ι', ∀ j, u' (e j) = u j ∧ c' (e j) = c j ∧ m' (e j) = m j := by
  intro hS hS' hβ hβ'
  let _ := delzantLevelChartedSpace hS hβ
  let _ := delzantLevelChartedSpace hS' hβ'
  have := isManifold_delzantLevel hS hβ ∞
  have := isManifold_delzantLevel hS' hβ' ∞
  have := contMDiffVAdd_delzantLevel hS hβ
  have := contMDiffVAdd_delzantLevel hS' hβ'
  have := hi.discreteTopology_range_smul (2 * π)
  constructor
  · rintro ⟨φ, hφ⟩
    -- The moment images agree, so the facets correspond, with their normals and support constants.
    have hpoly : facetPolyhedron i u c = facetPolyhedron i u' c' := by
      rw [← hΔ.range_reducedMomentMap_nsmul hm, ← hΔ'.range_reducedMomentMap_nsmul hm',
        ← DelzantQuotient.mk_surjective.range_comp, ← DelzantQuotient.mk_surjective.range_comp]
      refine image_injective.2 ContinuousLinearMap.coe_injective ?_
      rw [← range_comp, ← range_comp]
      exact hφ.range_eq
    obtain ⟨e, he⟩ := (hΔ.facetPolyhedron_eq_iff hi hΔ').1 hpoly
    refine ⟨e, fun j ↦ ⟨(he j).1, (he j).2, ?_⟩⟩
    -- Compare the isotropy groups at a point `z` over the relative interior of the facet `j`.
    obtain ⟨y, hy, hyj⟩ := hΔ.irredundant j
    rw [← hΔ.range_reducedMomentMap_nsmul hm] at hy
    obtain ⟨q, rfl⟩ := hy
    obtain ⟨z, rfl⟩ := DelzantQuotient.mk_surjective q
    obtain ⟨z', hz'⟩ := Quotient.exists_rep (φ (Quotient.mk _ z))
    have hμ := ContinuousLinearMap.coe_injective (hφ.apply_eq hz'.symm)
    rw [hμ] at hyj
    have hyj' : activeSet (facetPairing i u') c' (DelzantQuotient.reducedMomentMap hβ'
        (DelzantQuotient.mk z')) = {e j} := by
      rw [← show u' ∘ e = u from funext fun k ↦ (he k).1,
        ← show c' ∘ e = c from funext fun k ↦ (he k).2, activeSet_facetPairing_comp] at hyj
      rw [← e.surjective.image_preimage (activeSet _ _ _), hyj, image_singleton]
    rw [← hΔ.natCard_stabilizer_ker_of_activeSet_eq_singleton hi hm z (hμ ▸ hyj),
      ← hΔ'.natCard_stabilizer_ker_of_activeSet_eq_singleton hi hm' z' hyj']
    exact (hφ.natCard_stabilizer_ker_eq (hΔ.isToricOrbifoldPresentation_delzantLevel hi hm)
      (hΔ'.isToricOrbifoldPresentation_delzantLevel hi hm') hz'.symm).symm
  · rintro ⟨e, he⟩
    obtain rfl : u' ∘ e = u := funext fun j ↦ (he j).1
    obtain rfl : c' ∘ e = c := funext fun j ↦ (he j).2.1
    obtain rfl : m' ∘ e = m := funext fun j ↦ (he j).2.2
    exact exists_isToricOrbifoldIso_delzantLevel_comp_equiv e hS' hβ' hS hβ hi (by
      simp only [facetPolyhedron_nsmul hm', activeSet_nsmul hm']
      exact hΔ'.exists_activeSet_eq_empty hi.injective)

end IsRationalSimple

end TauCeti.Toric
