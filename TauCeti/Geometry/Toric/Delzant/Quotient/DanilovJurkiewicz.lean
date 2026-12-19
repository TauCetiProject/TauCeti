/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.FacetRing.Duality
public import TauCeti.Geometry.Toric.Delzant.Quotient.CohomologyRing
import TauCeti.Geometry.Toric.Delzant.Quotient.FacetRing
import TauCeti.Geometry.Toric.Delzant.Quotient.Integral
import TauCeti.Algebra.Module.Equiv.IntLinear

/-!
# The facet ring map is an isomorphism once the point class generates the top cohomology

Let `i : N →+ V` be an integral lattice of rank `n` and `(u, c)` the facet presentation of a
Delzant polytope `Δ`, with symplectic toric manifold `M_Δ` (`TauCeti.Toric.DelzantQuotient i u c`).
The facet classes define a homomorphism of graded rings

`φ : ℤ[D_j | j ∈ ι] ⧸ (I_SR + J) → ⨁ k, H^{2k}(M_Δ; ℤ)`

(`TauCeti.Toric.IsDelzant.facetRingAlgHom`), and the theorem of Danilov and Jurkiewicz says that it
is an isomorphism. This file reduces that theorem to a single statement in the top degree: `φ` is
bijective exactly when the image `φ(pt)` of the point class generates `H^{2n}(M_Δ; ℤ)`
(`TauCeti.Toric.IsDelzant.bijective_facetRingAlgHom_iff`). The proof combines two inputs.

* **Algebraic Poincaré duality.** The facet ring is a Poincaré duality algebra: the product of the
  degree-`m` and the degree-`(n - m)` parts, read in the top degree `ℤ ∙ pt`, is a perfect pairing
  (`TauCeti.Toric.IsDelzant.isPerfPair_facetRingPairing`).
* **The additive structure of the cohomology.** A generic component of the moment map is a perfect
  Morse function, so `H^{2m}(M_Δ; ℤ)` is free and finitely generated
  (`TauCeti.Toric.IsDelzant.free_singularCohomology_int_delzantQuotient`,
  `TauCeti.Toric.IsDelzant.finite_singularCohomology_int_delzantQuotient`), of the same rank as
  the degree-`m` part of the facet ring
  (`TauCeti.Toric.IsDelzant.finrank_singularCohomology_eq_finrank_facetRingHomogeneousSubmodule`).

The map `φ` sends the degree-`m` part of the facet ring to `H^{2m}(M_Δ; ℤ)`
(`TauCeti.Toric.IsDelzant.facetRingAlgHom_apply_coe`), through the linear map
`TauCeti.Toric.IsDelzant.facetRingCohomologyMap`, so `φ` is injective, or surjective, exactly when
every such component is. If `φ(pt) ≠ 0`, a nonzero class `a` of degree `m` has a partner `b` of
degree `n - m` with `a b = r • pt` and `r ≠ 0`, and `φ(a) φ(b) = r • φ(pt) ≠ 0` because
`H^{2n}(M_Δ; ℤ)` has no torsion: so `φ` is injective exactly when `φ(pt) ≠ 0`
(`TauCeti.Toric.IsDelzant.injective_facetRingAlgHom_iff`). If `φ(pt)` generates
`H^{2n}(M_Δ; ℤ) ≅ ℤ`, the cup product pairing `h ↦ (b ↦ h ⌣ φ(b))` from `H^{2m}(M_Δ; ℤ)` to the
dual of the degree-`(n - m)` part of the facet ring restricts along `φ` to the perfect pairing of
the facet ring, so it is surjective; a surjection between finitely generated free abelian groups of
the same rank is injective, so the pairing is bijective and so is the component of `φ`
(`TauCeti.Toric.IsDelzant.surjective_facetRingAlgHom_iff`). Conversely, the top-degree part of the
facet ring is spanned by `pt`, so surjectivity of `φ` forces `φ(pt)` to generate.

What remains of the theorem of Danilov and Jurkiewicz is that `φ(pt)` generates
`H^{2n}(M_Δ; ℤ)`, that is, that it evaluates to `±1` on the fundamental class of `M_Δ`.

## Main definitions

* `TauCeti.Toric.IsDelzant.facetRingCohomologyMap`: the component of `φ` from the degree-`m` part of
  the facet ring to `H^{2m}(M_Δ; ℤ)`.

## Main results

* `TauCeti.Toric.IsDelzant.finrank_singularCohomology_eq_finrank_facetRingHomogeneousSubmodule`:
  `H^{2m}(M_Δ; ℤ)` and the degree-`m` part of the facet ring have the same rank.
* `TauCeti.Toric.IsDelzant.facetRingAlgHom_apply_coe`: `φ` sends a class of degree `m` to the
  summand `H^{2m}(M_Δ; ℤ)`.
* `TauCeti.Toric.IsDelzant.injective_facetRingAlgHom_iff`: `φ` is injective if and only if
  `φ(pt) ≠ 0`.
* `TauCeti.Toric.IsDelzant.surjective_facetRingAlgHom_iff`,
  `TauCeti.Toric.IsDelzant.bijective_facetRingAlgHom_iff`: `φ` is surjective, equivalently
  bijective, if and only if `φ(pt)` generates `H^{2n}(M_Δ; ℤ)`.

## References

* V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154, § 10
  (the cohomology of toric varieties).
* J. Jurkiewicz, *Chow ring of projective nonsingular torus embedding*, Colloq. Math. 43 (1980),
  261–270.
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2 (the cohomology ring of a smooth projective toric variety).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Module

-- Integral cup products need `ModuleCat ℤ` to be monoidal linear over `ℤ` for the `ℤ`-linear
-- structure found by instance search.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TauCeti.Toric.IsDelzant

variable {ι N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} [Fintype ι] [FiniteDimensional ℝ V]
  (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)

-- The cohomology ring `TopCat.evenSingularCohomologyGCommRing` is formed with the `ℤ`-linear
-- structure of a category of modules, as is the codomain of `TopCat.uliftIntegralCohomologyEquiv`.
attribute [local instance 1100] ModuleCat.instLinear

/-! ### The additive structure of the even cohomology -/

section Cohomology

omit [FiniteDimensional ℝ V]

include hΔ hi

/-- The integral cohomology of a Delzant toric manifold, read in unit coefficients, is free. -/
private theorem free_singularCohomology (n : ℕ) :
    Module.Free ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) n : Type) :=
  have := hΔ.free_singularCohomology_int_delzantQuotient hi (ULift.{0} ℤ) n
  Module.Free.of_equiv ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv n)

/-- The integral cohomology of a Delzant toric manifold, read in unit coefficients, is finitely
generated. -/
private theorem finite_singularCohomology (n : ℕ) :
    Module.Finite ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n : Type) :=
  have := hΔ.finite_singularCohomology_int_delzantQuotient hi (ULift.{0} ℤ) n
  Module.Finite.equiv ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv n)

/-- **The facet ring has the ranks of the cohomology.** The rank of `H^{2m}(M_Δ; ℤ)`, read in unit
coefficients, is the rank of the degree-`m` part of the facet ring: both count the vertices of `Δ`
with `m` descending edges for a generic direction. -/
theorem finrank_singularCohomology_eq_finrank_facetRingHomogeneousSubmodule (m : ℕ) :
    finrank ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) (2 * m) : Type) =
      finrank ℤ (facetRingHomogeneousSubmodule i u c ℤ m) := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  rw [← ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv (2 * m)).finrank_eq,
    hΔ.finrank_singularCohomology_int_delzantQuotient_eq_bettiNumber hi ℚ (2 * m),
    ← hΔ.finrank_facetRingHomogeneousSubmodule_eq_bettiNumber hi ℚ m,
    hΔ.finrank_facetRingHomogeneousSubmodule_eq_ncard (k := ℚ) hi hx,
    hΔ.finrank_facetRingHomogeneousSubmodule_eq_ncard (k := ℤ) hi hx]

end Cohomology

/-! ### The graded components of the facet ring map -/

section Components

include hΔ hi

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

/-- **The facet ring map is the sum of its components.** Read through the identification of the
direct sum of the graded parts of the facet ring with the facet ring, the facet ring map is the
direct sum of the maps `TauCeti.Toric.IsDelzant.facetRingCohomologyMap`. -/
private theorem facetRingAlgHom_comp_coeAddMonoidHom :
    ⇑(hΔ.facetRingAlgHom hi) ∘ DirectSum.coeAddMonoidHom (facetRingHomogeneousSubmodule i u c ℤ) =
      DirectSum.lmap (hΔ.facetRingCohomologyMap hi) := by
  funext y
  induction y using DirectSum.induction_on with
  | zero => simp
  | of m a =>
    rw [Function.comp_apply, DirectSum.coeAddMonoidHom_of, DirectSum.lmap_of,
      hΔ.facetRingAlgHom_apply_coe hi a]
  | add y z hy hz =>
    simp only [Function.comp_apply, map_add] at hy hz ⊢
    rw [hy, hz]

/-- The facet ring map is the direct sum of its components, composed with the identification of
the facet ring with the direct sum of its graded parts. -/
private theorem facetRingAlgHom_eq_comp :
    ∃ e : (⨁ m, facetRingHomogeneousSubmodule i u c ℤ m) ≃ FacetRing i u c ℤ,
      DirectSum.lmap (hΔ.facetRingCohomologyMap hi) = ⇑(hΔ.facetRingAlgHom hi) ∘ e :=
  ⟨Equiv.ofBijective _ (isInternal_facetRingHomogeneousSubmodule i u c ℤ),
    (hΔ.facetRingAlgHom_comp_coeAddMonoidHom hi).symm⟩

/-- The facet ring map is injective exactly when all its components are. -/
private theorem injective_facetRingAlgHom_iff_forall :
    Function.Injective (hΔ.facetRingAlgHom hi) ↔
      ∀ m, Function.Injective (hΔ.facetRingCohomologyMap hi m) := by
  obtain ⟨e, he⟩ := hΔ.facetRingAlgHom_eq_comp hi
  rw [← DirectSum.lmap_injective, he, e.injective_comp]

/-- The facet ring map is surjective exactly when all its components are. -/
private theorem surjective_facetRingAlgHom_iff_forall :
    Function.Surjective (hΔ.facetRingAlgHom hi) ↔
      ∀ m, Function.Surjective (hΔ.facetRingCohomologyMap hi m) := by
  obtain ⟨e, he⟩ := hΔ.facetRingAlgHom_eq_comp hi
  rw [← DirectSum.lmap_surjective, he, e.surjective_comp]

end Components

/-! ### Products and the point class -/

section PointClass

include hΔ hi

/-- The image of the point class under the facet ring map is its component of top degree. -/
private theorem facetRingAlgHom_pointClass :
    hΔ.facetRingAlgHom hi (hΔ.pointClass ℤ hi) = DirectSum.of _ (finrank ℤ N)
      (hΔ.facetRingCohomologyMap hi (finrank ℤ N)
        ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩) :=
  hΔ.facetRingAlgHom_apply_coe hi ⟨_, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩

/-- **Products of complementary classes go to multiples of the image of the point class.** For
`m + m' = n`, the facet ring map sends the product of classes `a` and `b` of degrees `m` and `m'`
to `⟨a, b⟩ • φ(pt)`, where `⟨a, b⟩` is the Poincaré pairing of the facet ring. -/
private theorem facetRingAlgHom_mul {m m' : ℕ} (hmm : m + m' = finrank ℤ N)
    (a : facetRingHomogeneousSubmodule i u c ℤ m) (b : facetRingHomogeneousSubmodule i u c ℤ m') :
    hΔ.facetRingAlgHom hi a * hΔ.facetRingAlgHom hi b = DirectSum.of _ (finrank ℤ N)
      (hΔ.facetRingPairing ℤ hi hmm a b • hΔ.facetRingCohomologyMap hi (finrank ℤ N)
        ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩) := by
  -- Both actions of the pairing are the canonical actions of `ℤ` on additive groups.
  rw [← map_mul, ← facetRingPairing_smul_pointClass, map_zsmul, facetRingAlgHom_pointClass,
    map_zsmul]

/-- **The facet ring map is injective in each degree once `φ(pt) ≠ 0`.** A nonzero class `a` of
degree `m` pairs with some class `b` of degree `n - m` to `r ≠ 0`, so `φ(a) φ(b) = r • φ(pt) ≠ 0`,
since `H^{2n}(M_Δ; ℤ)` has no torsion. -/
private theorem injective_facetRingCohomologyMap
    (hg : hΔ.facetRingCohomologyMap hi (finrank ℤ N)
      ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩ ≠ 0) (m : ℕ) :
    Function.Injective (hΔ.facetRingCohomologyMap hi m) := by
  have := hΔ.free_singularCohomology hi (2 * finrank ℤ N)
  rcases le_or_gt m (finrank ℤ N) with hm | hm
  · have hmm : m + (finrank ℤ N - m) = finrank ℤ N := Nat.add_sub_cancel' hm
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦
      (LinearMap.IsPerfPair.bijective_left (hΔ.facetRingPairing ℤ hi hmm)).1 ?_
    refine LinearMap.ext fun b ↦ ?_
    have h := hΔ.facetRingAlgHom_mul hi hmm a b
    rw [hΔ.facetRingAlgHom_apply_coe hi a, ha, map_zero, zero_mul] at h
    have h0 := DirectSum.of_injective (finrank ℤ N) (h.symm.trans (map_zero _).symm)
    rw [map_zero, LinearMap.zero_apply]
    -- The pairing gives an integer multiple; read it in the module structure of the summand.
    exact (smul_eq_zero.1 ((int_smul_eq_zsmul _ _ _).trans h0)).resolve_right hg
  · -- Above the top degree the facet ring vanishes.
    have : Subsingleton (facetRingHomogeneousSubmodule i u c ℤ m) := by
      rw [hΔ.facetRingHomogeneousSubmodule_eq_bot ℤ hi hm]
      infer_instance
    exact fun a b _ ↦ Subsingleton.elim a b

/-- If the image of the point class generates `H^{2n}(M_Δ; ℤ)`, it is nonzero, since that group
has rank one. -/
private theorem ne_zero_of_span_eq_top
    (hg : ℤ ∙ hΔ.facetRingCohomologyMap hi (finrank ℤ N)
      ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩ = ⊤) :
    hΔ.facetRingCohomologyMap hi (finrank ℤ N)
      ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩ ≠ 0 := by
  intro h0
  rw [h0, Submodule.span_singleton_eq_bot.2 rfl] at hg
  have : Subsingleton ((TopCat.of (DelzantQuotient i u c)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * finrank ℤ N) : Type) :=
    (Submodule.subsingleton_iff ℤ).1 (subsingleton_of_bot_eq_top hg)
  have h := hΔ.finrank_singularCohomology_eq_finrank_facetRingHomogeneousSubmodule hi
    (finrank ℤ N)
  rw [finrank_zero_of_subsingleton, hΔ.finrank_facetRingHomogeneousSubmodule_finrank ℤ hi] at h
  exact zero_ne_one h

/-- **The cup product pairing restricts to the Poincaré pairing.** If `φ(pt)` generates
`H^{2n}(M_Δ; ℤ)`, then for `m + m' = n` the pairing `(h, b) ↦ h ⌣ φ(b)` of `H^{2m}(M_Δ; ℤ)` with
the degree-`m'` part of the facet ring, read in the coordinate `φ(pt) ↦ 1` of `H^{2n}(M_Δ; ℤ)`, is a
bilinear map whose restriction along `φ` is the Poincaré pairing of the facet ring. -/
private theorem exists_comp_facetRingCohomologyMap_eq_facetRingPairing
    (hg : ℤ ∙ hΔ.facetRingCohomologyMap hi (finrank ℤ N)
      ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩ = ⊤)
    {m m' : ℕ} (hmm : m + m' = finrank ℤ N) :
    ∃ ψ : ((TopCat.of (DelzantQuotient i u c)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) (2 * m) : Type) →ₗ[ℤ]
        facetRingHomogeneousSubmodule i u c ℤ m' →ₗ[ℤ] ℤ,
      ψ ∘ₗ hΔ.facetRingCohomologyMap hi m = hΔ.facetRingPairing ℤ hi hmm := by
  have := hΔ.free_singularCohomology hi (2 * finrank ℤ N)
  -- The coordinate of `H^{2n}(M_Δ; ℤ)` along its generator `φ(pt)`.
  have he : Function.Bijective (LinearMap.toSpanSingleton ℤ ((TopCat.of
      (DelzantQuotient i u c)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))
      (2 * finrank ℤ N) : Type) (hΔ.facetRingCohomologyMap hi (finrank ℤ N)
        ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩)) :=
    ⟨by simpa only [← LinearMap.toSpanSingleton_apply] using
        smul_left_injective ℤ (hΔ.ne_zero_of_span_eq_top hi hg), by
      rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton, hg]⟩
  let e := LinearEquiv.ofBijective _ he
  -- The pairing is assembled from additive maps, which are `ℤ`-linear for the module structures
  -- of the summands.
  refine ⟨intLinearMapAddEquivAddMonoidHom.symm <|
    intLinearMapAddEquivAddMonoidHom.symm.toAddMonoidHom.comp <|
      ((AddMonoidHom.mul.comp (DirectSum.of (fun k : ℕ ↦
          ((TopCat.of (DelzantQuotient i u c)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ)) (2 * k) : Type)) m)).compl₂
        ((hΔ.facetRingAlgHom hi).toLinearMap.toAddMonoidHom.comp
          (facetRingHomogeneousSubmodule i u c ℤ m').subtype.toAddMonoidHom)).compr₂
        (e.symm.toLinearMap.toAddMonoidHom.comp
          (DirectSum.component ℤ ℕ _ (finrank ℤ N)).toAddMonoidHom), ?_⟩
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  simp only [LinearMap.comp_apply, intLinearMapAddEquivAddMonoidHom_symm_apply_apply,
    AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.mul_apply,
    LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
    LinearEquiv.coe_toLinearMap]
  rw [← hΔ.facetRingAlgHom_apply_coe hi a, hΔ.facetRingAlgHom_mul hi hmm a b,
    ← DirectSum.lof_eq_of ℤ, DirectSum.component.lof_self, LinearEquiv.symm_apply_eq]
  unfold e
  rw [LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]
  -- The pairing gives an integer multiple; read it in the module structure of the summand.
  exact (int_smul_eq_zsmul _ _ _).symm

/-- **The facet ring map is surjective in each degree once `φ(pt)` generates.** Below the top
degree, the cup product pairing `ψ` of
`TauCeti.Toric.IsDelzant.exists_comp_facetRingCohomologyMap_eq_facetRingPairing` restricts along
`φ` to the perfect pairing of the facet ring, so it is surjective onto the dual of the
complementary degree. It is then injective, as a surjection between finitely generated free
abelian groups of the same rank, so the component of `φ` is surjective too. -/
private theorem surjective_facetRingCohomologyMap
    (hg : ℤ ∙ hΔ.facetRingCohomologyMap hi (finrank ℤ N)
      ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩ = ⊤) (m : ℕ) :
    Function.Surjective (hΔ.facetRingCohomologyMap hi m) := by
  have := hΔ.free_singularCohomology hi (2 * m)
  have := hΔ.finite_singularCohomology hi (2 * m)
  have hrank := hΔ.finrank_singularCohomology_eq_finrank_facetRingHomogeneousSubmodule hi m
  rcases le_or_gt m (finrank ℤ N) with hm | hm
  swap
  · -- Above the top degree the cohomology vanishes, as the facet ring does.
    rw [hΔ.facetRingHomogeneousSubmodule_eq_bot ℤ hi hm, finrank_bot] at hrank
    have := (finrank_eq_zero_iff_of_free ℤ _).1 hrank
    exact fun h ↦ ⟨0, Subsingleton.elim _ _⟩
  have hmm : m + (finrank ℤ N - m) = finrank ℤ N := Nat.add_sub_cancel' hm
  obtain ⟨ψ, hψ⟩ := hΔ.exists_comp_facetRingCohomologyMap_eq_facetRingPairing hi hg hmm
  have hbij : Function.Bijective (ψ ∘ₗ hΔ.facetRingCohomologyMap hi m) :=
    hψ ▸ LinearMap.IsPerfPair.bijective_left (hΔ.facetRingPairing ℤ hi hmm)
  let E := LinearEquiv.ofBijective _ hbij
  -- `E⁻¹ ∘ ψ` is a surjection between free abelian groups of the same finite rank.
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  have := (finite_extremePoints_facetPolyhedron (i := i) (u := u) (c := c)).to_subtype
  have := Module.Finite.of_basis (hΔ.facetRingHomogeneousBasis ℤ hi hx m)
  have := Module.Free.of_basis (hΔ.facetRingHomogeneousBasis ℤ hi hx m)
  have hinj : Function.Injective (E.symm.toLinearMap ∘ₗ ψ) :=
    OrzechProperty.injective_of_surjective_of_injective
      (LinearEquiv.ofFinrankEq _ _ hrank).toLinearMap _ (LinearEquiv.injective _)
      fun a ↦ ⟨hΔ.facetRingCohomologyMap hi m a, by
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply ψ,
          LinearEquiv.ofBijective_symm_apply_apply]⟩
  refine fun h ↦ ⟨E.symm (ψ h), hinj ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← LinearMap.comp_apply ψ, LinearEquiv.apply_ofBijective_symm_apply]

end PointClass

/-! ### The criterion -/

section Criterion

include hΔ hi

/-- **The facet ring map is injective exactly when the point class survives.** The homomorphism
`φ` from the facet ring to the even integral cohomology ring of `M_Δ` is injective if and only if
`φ(pt) ≠ 0`. -/
theorem injective_facetRingAlgHom_iff :
    Function.Injective (hΔ.facetRingAlgHom hi) ↔
      hΔ.facetRingAlgHom hi (hΔ.pointClass ℤ hi) ≠ 0 := by
  refine ⟨fun h ↦ (map_ne_zero_iff _ h).2 (hΔ.pointClass_ne_zero hi), fun h ↦ ?_⟩
  rw [injective_facetRingAlgHom_iff_forall]
  refine hΔ.injective_facetRingCohomologyMap hi fun hg ↦ h ?_
  rw [facetRingAlgHom_pointClass, hg, map_zero]

/-- **The facet ring map is surjective exactly when the point class generates.** The homomorphism
`φ` from the facet ring to the even integral cohomology ring of `M_Δ` is surjective if and only if
`φ(pt)` generates `H^{2n}(M_Δ; ℤ)`, where `n` is the rank of the lattice. -/
theorem surjective_facetRingAlgHom_iff :
    Function.Surjective (hΔ.facetRingAlgHom hi) ↔
      ℤ ∙ hΔ.facetRingCohomologyMap hi (finrank ℤ N)
        ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩ = ⊤ := by
  rw [surjective_facetRingAlgHom_iff_forall]
  refine ⟨fun h ↦ eq_top_iff.2 fun y _ ↦ ?_, hΔ.surjective_facetRingCohomologyMap hi⟩
  -- The top degree of the facet ring is spanned by the point class.
  obtain ⟨r, rfl⟩ := h (finrank ℤ N) y
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1
    (hΔ.facetRingHomogeneousSubmodule_finrank_eq_span_pointClass ℤ hi ▸ r.property :
      (r : FacetRing i u c ℤ) ∈ ℤ ∙ hΔ.pointClass ℤ hi)
  have hr' : r = z • ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩ :=
    Subtype.ext (by rw [Submodule.coe_smul, hz])
  rw [hr', map_zsmul]
  exact zsmul_mem (Submodule.mem_span_singleton_self _) z

/-- **The facet ring map is an isomorphism exactly when the point class generates.** The
homomorphism `φ` from the facet ring of a Delzant polytope to the even integral cohomology ring of
its symplectic toric manifold `M_Δ` is bijective if and only if `φ(pt)` generates
`H^{2n}(M_Δ; ℤ)`, where `n` is the rank of the lattice. This reduces the theorem of Danilov and
Jurkiewicz to the evaluation of `φ(pt)` on the fundamental class of `M_Δ`. -/
theorem bijective_facetRingAlgHom_iff :
    Function.Bijective (hΔ.facetRingAlgHom hi) ↔
      ℤ ∙ hΔ.facetRingCohomologyMap hi (finrank ℤ N)
        ⟨hΔ.pointClass ℤ hi, hΔ.pointClass_mem_facetRingHomogeneousSubmodule ℤ hi⟩ = ⊤ := by
  refine ⟨fun h ↦ (hΔ.surjective_facetRingAlgHom_iff hi).1 h.2, fun h ↦
    ⟨(hΔ.injective_facetRingAlgHom_iff hi).2 ?_, (hΔ.surjective_facetRingAlgHom_iff hi).2 h⟩⟩
  rw [facetRingAlgHom_pointClass]
  exact (map_ne_zero_iff _ (DirectSum.of_injective _)).2 (hΔ.ne_zero_of_span_eq_top hi h)

end Criterion

end TauCeti.Toric.IsDelzant
