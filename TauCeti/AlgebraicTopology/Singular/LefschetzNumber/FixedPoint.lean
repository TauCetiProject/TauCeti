/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Simplicial

/-!
# The Lefschetz fixed point theorem for finite polyhedra

Let `X` be a space homeomorphic to the realization `|K|` of a simplicial complex `K` with finitely
many faces, and `k` a field. The **Lefschetz fixed point theorem** says that a continuous map
`φ : X → X` without fixed points has Lefschetz number `L(φ) = 0`
(`ContinuousMap.lefschetzNumber_eq_zero_of_forall_apply_ne`); equivalently, a self-map of `X` with
`L(φ) ≠ 0` has a fixed point (`ContinuousMap.exists_apply_eq_of_lefschetzNumber_ne_zero`). In
particular, if `X` also has finite CW type and nonzero Euler characteristic, every map homotopic to
the identity has a fixed point, since its Lefschetz number is `χ(X)`
(`ContinuousMap.exists_apply_eq_of_homotopic_id`).

The Lefschetz number is the alternating trace of the chain endomorphism `T = a_# ∘ Sd^r` of the
ordered simplicial chains of `K`, for a simplicial approximation `a : sd^r K → K` of `φ ∘ b_r`
(`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`finsum_neg_one_pow_trace_iteratedSubdivision_eq_lefschetzNumber`), and each trace is the sum of
the diagonal entries of `T` (`TauCeti.trace_hom_orderedSimplicialChainComplex_X_eq_sum`). These
record how simplices are carried into themselves, and they are localized near the points that `φ`
does not move far: if the coefficient of a cell `c` in `T c` is nonzero, then some point `y` of the
closed simplex of `c` is mapped into the open star of `c`, so that the carrier of `φ y` contains
`c` (`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`exists_support_subset_subset_support_of_map_apply_ne_zero`). This uses only that `Sd^r` is carried
by the canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|`. Hence, if no point `y` of `|K|` shares a
vertex of its carrier with `φ y`, every diagonal entry of `T` vanishes and `L(φ) = 0`
(`ContinuousMap.lefschetzNumber_eq_zero_of_forall_disjoint_support`).

A map without fixed points moves every point off a neighbourhood of it, and after finitely many
barycentric subdivisions the open vertex stars refine these neighbourhoods. Conjugating `φ` by the
canonical homeomorphism `|sd^s K| ≃ₜ |K|`, which does not change the Lefschetz number, then gives a
map to which the previous criterion applies.

## Main results

* `ContinuousMap.lefschetzNumber_eq_zero_of_forall_apply_ne`: a fixed-point-free self-map of a
  space homeomorphic to a finite polyhedron has Lefschetz number zero.
* `ContinuousMap.exists_apply_eq_of_lefschetzNumber_ne_zero`: a self-map of such a space with
  nonzero Lefschetz number has a fixed point.
* `ContinuousMap.exists_apply_eq_of_homotopic_id`: on such a space with nonzero Euler
  characteristic, every map homotopic to the identity has a fixed point.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 2.C, Theorem 2C.3 and
  its proof, pp. 179–180.
-/

public section

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex

universe u

namespace PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  {a : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
  {g : Realization L → Realization K} {φ : Realization K → Realization K}

/-- **Diagonal entries of a subdivided simplicial approximation are localized.** Let `a : L → K`
be a simplicial approximation of `φ ∘ g` for maps `g : |L| → |K|` and `φ : |K| → |K|`, and let
`s : C(K) → C(L)` be a linear map of ordered `n`-chains that is carried by `g` on a cell `c` of
`K`: `g` maps the closed simplex of every cell occurring in `s c` into the closed simplex of `c`.
If the coefficient of `c` in `a_# (s c)` is nonzero, then some point `y` of the closed simplex of
`c` is mapped by `φ` into the open star of `c`: the carrier of `φ y` contains `c`. -/
theorem exists_support_subset_subset_support_of_map_apply_ne_zero
    (ha : a.IsSimplicialApproximation (φ ∘ g)) {R : Type*} [Ring R] {n : ℕ}
    {s : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n}
    {c : RealizationCell K n}
    (hs : ∀ d ∈ (s (Finsupp.single c 1)).support, ∀ x : Realization L,
      x.val.support ⊆ d.val.val → (g x).val.support ⊆ c.val.val)
    (hc : OrderedSimplicialChain.map R a n (s (Finsupp.single c 1)) c ≠ 0) :
    ∃ y : Realization K, y.val.support ⊆ c.val.val ∧ c.val.val ⊆ (φ y).val.support := by
  -- Some cell `d` of `s c` is mapped by `a` onto `c`.
  rw [← (s (Finsupp.single c 1)).sum_single, Finsupp.sum, map_sum,
    Finsupp.finsetSum_apply] at hc
  obtain ⟨d, hd, hdc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hcd := OrderedSimplicialChain.val_eq_image_of_mem_support_map_single a
    (Finsupp.mem_support_iff.2 hdc)
  -- A point `x` with carrier `d` gives `y = g x`.
  obtain ⟨x, hx⟩ := exists_support_eq d.val.property
  refine ⟨g x, hs d hd x hx.le, ?_⟩
  rw [hcd, ← hx]
  exact isSimplicialApproximation_iff.1 ha x

end PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation

namespace TauCeti

/-- **The trace of an endomorphism of ordered chains is the sum of its diagonal entries.** If `K`
has finitely many `n`-cells, the trace of an endomorphism `f` of the ordered `n`-chains of `K` is
the sum over the `n`-cells `c` of the coefficient of `c` in `f c`. -/
theorem trace_hom_orderedSimplicialChainComplex_X_eq_sum {α : Type*} [LinearOrder α]
    {K : AbstractSimplicialComplex α} {R : Type*} [CommRing R] {n : ℕ}
    [Fintype (RealizationCell K n)]
    (f : (orderedSimplicialChainComplex K R).X n ⟶ (orderedSimplicialChainComplex K R).X n) :
    LinearMap.trace R _ f.hom = ∑ c, (eqToHom (orderedSimplicialChainComplex_X R n).symm ≫ f ≫
      eqToHom (orderedSimplicialChainComplex_X R n)).hom (Finsupp.single c 1) c := by
  classical
  rw [← ModuleCat.trace_hom_conj (eqToIso (orderedSimplicialChainComplex_X R n)).symm,
    Iso.symm_hom, Iso.symm_inv, eqToIso.hom, eqToIso.inv,
    LinearMap.trace_eq_matrix_trace R Finsupp.basisSingleOne]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

end TauCeti

namespace ContinuousMap

variable (k : Type u) [Field k]

/-- **A map whose values share no carrier vertex with their arguments has Lefschetz number
zero.** Let `K` have finitely many faces and let `φ : |K| → |K|` be a continuous map such that no
point `y` shares a vertex of its carrier with `φ y`. Then the Lefschetz number of `φ` over every
field `k` is zero. -/
theorem lefschetzNumber_eq_zero_of_forall_disjoint_support {α : Type u}
    {K : AbstractSimplicialComplex α} (hfin : K.faces.Finite) {φ : C(Realization K, Realization K)}
    (hφ : ∀ y, Disjoint y.val.support (φ y).val.support) : φ.lefschetzNumber k = 0 := by
  -- Order the vertices, to compute with ordered simplicial chains.
  let : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨r, a, ha⟩ :=
    (eventually_exists_isSimplicialApproximation_orderedIterated K hfin φ.continuous).exists
  have : Finite (TauCeti.SetLike.Face K) := hfin.to_subtype
  have := Fintype.ofFinite (TauCeti.SetLike.Face K)
  rw [← ha.finsum_neg_one_pow_trace_iteratedSubdivision_eq_lefschetzNumber k]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  rw [trace_hom_orderedSimplicialChainComplex_X_eq_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ ?_)
  simp only [HomologicalComplex.comp_f, iteratedSubdivisionHomotopyEquiv_hom_f,
    orderedSimplicialChainComplexMap_f, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply]
  -- A nonzero diagonal entry at `c` gives a point `y` with `y` and `φ y` both near `c`.
  by_contra hc
  obtain ⟨y, hyc, hcy⟩ := ha.exists_support_subset_subset_support_of_map_apply_ne_zero
    (fun d hd x hx ↦ support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_subset
      K k c hd hx) hc
  obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K y)
  exact Finset.disjoint_left.1 (hφ y) hv (hcy (hyc hv))

variable {X : Type u} [TopologicalSpace X] {ι : Type u} {K : AbstractSimplicialComplex ι}

/-- **The Lefschetz fixed point theorem for finite polyhedra.** Let `X` be homeomorphic to the
realization of a simplicial complex `K` with finitely many faces. A continuous map `φ : X → X`
without fixed points has Lefschetz number zero over every field `k`. -/
theorem lefschetzNumber_eq_zero_of_forall_apply_ne (hfin : K.faces.Finite)
    (e : Realization K ≃ₜ X) {φ : C(X, X)} (hφ : ∀ x, φ x ≠ x) : φ.lefschetzNumber k = 0 := by
  -- Conjugate `φ` to a fixed-point-free self-map `ψ` of `|K|`.
  set ψ : C(Realization K, Realization K) :=
    e.symm.toContinuousMap.comp (φ.comp e.toContinuousMap)
  have hψ (y : Realization K) : ψ y ≠ y := fun h ↦ hφ (e y) (by simpa [ψ] using congrArg e h)
  have hφψ : φ = e.toContinuousMap.comp (ψ.comp e.symm.toContinuousMap) := by ext; simp [ψ]
  rw [hφψ, lefschetzNumber_homeomorph_conj]
  -- Every point `y` has a neighbourhood `U y` that `ψ` moves off itself.
  have hsep (y : Realization K) : ∃ U, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, ψ z ∉ U := by
    obtain ⟨u, v, hu, hv, hψu, hyv, huv⟩ := t2_separation (hψ y)
    exact ⟨v ∩ ψ ⁻¹' u, hv.inter (hu.preimage ψ.continuous), ⟨hyv, hψu⟩,
      fun z hz hψz ↦ Set.disjoint_left.1 huv hz.2 hψz.1⟩
  choose U hUo hyU hU using hsep
  have hcov : ⋃ y, U y = Set.univ := Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 ⟨y, hyU y⟩
  -- After `s` subdivisions the open vertex stars refine this cover, so the conjugate of `ψ` by
  -- `b : |sd^s K| ≃ₜ |K|` moves every point off its carrier.
  obtain ⟨s, hs⟩ := (eventually_forall_exists_image_openStarRealization_subset hfin hUo hcov).exists
  set b := K.iteratedBarycentricSubdivisionRealizationHomeomorph s
  have hψb : ψ = b.toContinuousMap.comp
      ((b.symm.toContinuousMap.comp (ψ.comp b.toContinuousMap)).comp b.symm.toContinuousMap) := by
    ext; simp
  rw [hψb, lefschetzNumber_homeomorph_conj]
  refine lefschetzNumber_eq_zero_of_forall_disjoint_support k
    (finite_faces_iteratedBarycentricSubdivision K hfin s) fun y ↦ Finset.disjoint_left.2 ?_
  intro w hwy hwψ
  obtain ⟨z, hz⟩ := hs w
  have hy : b y ∈ U z :=
    hz ⟨y, (mem_openStarRealization _).2 (Realization.pos_of_mem_support _ y hwy), rfl⟩
  refine hU z (b y) hy
    (hz ⟨_, (mem_openStarRealization _).2 (Realization.pos_of_mem_support _ _ hwψ), ?_⟩)
  simp

/-- **The Lefschetz fixed point theorem for finite polyhedra**, in its classical form. Let `X` be
homeomorphic to the realization of a simplicial complex with finitely many faces. A continuous map
`φ : X → X` whose Lefschetz number over some field `k` is nonzero has a fixed point. -/
theorem exists_apply_eq_of_lefschetzNumber_ne_zero (hfin : K.faces.Finite)
    (e : Realization K ≃ₜ X) {φ : C(X, X)} (h : φ.lefschetzNumber k ≠ 0) : ∃ x, φ x = x := by
  by_contra! hφ
  exact h (lefschetzNumber_eq_zero_of_forall_apply_ne k hfin e hφ)

/-- Let `X` be a space of finite CW type with nonzero Euler characteristic that is homeomorphic to
the realization of a simplicial complex with finitely many faces. Then every continuous self-map
of `X` homotopic to the identity has a fixed point. -/
theorem exists_apply_eq_of_homotopic_id [FiniteCWType X] (hfin : K.faces.Finite)
    (e : Realization K ≃ₜ X) {φ : C(X, X)} (hφ : φ.Homotopic (ContinuousMap.id X))
    (hχ : eulerChar X ≠ 0) : ∃ x, φ x = x := by
  -- Over `ℚ`, the Lefschetz number of `φ` is that of the identity, the Euler characteristic.
  refine exists_apply_eq_of_lefschetzNumber_ne_zero (ULift.{u} ℚ) hfin e fun h ↦ hχ ?_
  rw [lefschetzNumber_eq_of_homotopic hφ, lefschetzNumber_id] at h
  exact_mod_cast congrArg ULift.down h

end ContinuousMap
