/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cohomology
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.SkeletalLimit
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.HomotopyInvariance

/-!
# Cellular cohomology with values in a local system is singular cohomology

Let `C ⊆ X` be a relative CW complex with skeleta `Xⁿ = skeletonLT C (n + 1)` and base
`X⁻¹ = skeletonLT C 0`, and let `L` be a local coefficient system on `C`. The cohomology of the
cellular cochain complex `TauCeti.directCellularCochainComplex C L` in degree `n` is
`Hⁿ(Xⁿ⁺¹, X⁻¹; L)` (`TauCeti.directCellularCohomologyIso`). This file shows that the restriction
`Hⁿ(C, X⁻¹; L) ⟶ Hⁿ(Xⁿ⁺¹, X⁻¹; L)` is an isomorphism, so that the cellular cochains compute the
singular cohomology of `C` relative to its base with values in `L`
(`TauCeti.directCellularSingularCohomologyIso`), with no finiteness or dimension assumption on the
complex. With values in the local system of fibre cohomology of a fibration over a CW complex `B`,
this identifies the cohomology of the cellular cochain complex with the groups
`Hᵖ(B, B⁻¹; H^q(F; M))`, relative to the base `B⁻¹` of `B`, which is empty when `B` is an absolute
CW complex.

Cochains, unlike chains, are not supported on compact sets, so the comparison with the whole
complex goes through the limit of the skeleta. The cochains of `C` with values in `L` are the
limit of the tower of cochain complexes of the stages `skeletonLT C j`
(`TauCeti.LocalCoefficientSystem.isLimitCochainComplexCone`). For a tower of complexes whose shift
is surjective in every degree, as it is for this one, the projection from a limit of the tower to
one of its terms is an isomorphism on cohomology in degree `k` once the transitions of the tower are
isomorphisms on cohomology in degree `k` from that term on and `lim¹` of the cohomology in degree
`k - 1` vanishes (`CategoryTheory.Limits.IsLimit.quasiIsoAt_π_app_of_subsingleton_limOne`), so the
restriction to such a stage is too
(`TauCeti.LocalCoefficientSystem.isIso_cohomologyPullback_ι_app_of_quasiIsoAt`). The
background argument packaged in these lemmas is the Milnor sequence of the skeleta

`0 → lim¹ⱼ Hᵏ(skeletonLT C j; L) → Hᵏ⁺¹(C; L) → limⱼ Hᵏ⁺¹(skeletonLT C j; L) → 0`.

* The restriction `Hᵏ(skeletonLT C (j + 1); L) ⟶ Hᵏ(skeletonLT C j; L)` sits in the long exact
  sequence of the skeletal pair `(Xʲ, Xʲ⁻¹)`, whose relative cohomology vanishes outside degree `j`
  (`TauCeti.isZero_directCohomology_skeletonPair_of_ne`). So it is surjective for `k + 1 ≠ j` and
  injective for `k ≠ j`, and the tower of the `Hᵏ(skeletonLT C j; L)` is constant from `j = k + 2`
  on. Its `lim¹` vanishes, and its limit is any of its terms from `k + 2` on.
* Hence the restriction `Hᵏ(C; L) ⟶ Hᵏ(skeletonLT C j; L)` is an isomorphism for `k + 1 < j`
  (`TauCeti.isIso_cohomologyPullback_skeletonCocone_ι_app`) and a monomorphism for `k < j`
  (`TauCeti.mono_cohomologyPullback_skeletonCocone_ι_app`).
* By the long exact sequence of the pair `(C, Xⁿ)`, its relative cohomology vanishes in the degrees
  `k ≤ n` (`TauCeti.isZero_directCohomology_complexSkeletonPair_of_le`).
* By the long exact sequence of the triple `(C, Xⁿ, X⁻¹)` (`TauCeti.complexSkeletonBaseTriple`,
  defined with the pair `(C, Xⁿ)`, `TauCeti.complexSkeletonPair`, in
  `TauCeti.AlgebraicTopology.Cellular.Chains`), the restriction `Hᵏ(C, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)`
  (`TauCeti.directCohomologyComplexBasePairRestrict`) is an isomorphism for `k < n`
  (`TauCeti.isIso_directCohomologyComplexBasePairRestrict`).

This is the cohomological counterpart of `TauCeti.twistedCellularSingularHomologyIso`, where the
comparison with the whole complex is made through compact supports instead.

## Main definitions

* `TauCeti.directCohomologyComplexBasePairRestrict`: the restriction
  `Hᵏ(C, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)`.
* `TauCeti.directCellularSingularCohomologyIso`: the cohomology of the cellular cochain complex
  with values in `L` is `Hⁿ(C, X⁻¹; L)`.
* `TauCeti.complexBasePairUnivDirectCohomologyIso`: when `X` itself is a CW complex with empty base,
  `Hⁿ(X, X⁻¹; L) ≅ Hⁿ(X; L)`.

## Main results

* `TauCeti.isIso_cohomologyPullback_skeletonCocone_ι_app`: `Hᵏ(C; L) ⟶ Hᵏ(skeletonLT C j; L)` is
  an isomorphism for `k + 1 < j`.
* `TauCeti.mono_cohomologyPullback_skeletonCocone_ι_app`: it is a monomorphism for `k < j`.
* `TauCeti.isZero_directCohomology_complexSkeletonPair_of_le`: `Hᵏ(C, Xⁿ; L) = 0` for `k ≤ n`.
* `TauCeti.isIso_directCohomologyComplexBasePairRestrict`: `Hᵏ(C, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)` is an
  isomorphism for `k < n`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.1 (Theorem 3.5, cellular cohomology), Section 3.F
  (the Milnor sequence for the skeleta of a CW complex) and Section 3.H (cohomology with local
  coefficients).
* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), 337–341.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u v w

namespace TauCeti

open LocalCoefficientSystem

variable {R : Type u} [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of C))

/-! ### The cohomology of the skeleta and of the whole complex -/

/-- The transition `Hᵏ(skeletonLT C (j + 1); L) ⟶ Hᵏ(skeletonLT C j; L)` of the tower of the
cohomology of the skeleta is the restriction along the skeletal pair `(Xʲ, Xʲ⁻¹)`, followed by an
identification of the two restrictions of `L` to `skeletonLT C j`. -/
private lemma homology_transition_skeletonCocone (k j : ℕ) :
    ((cochainComplexTower (skeletonCocone C) L).homology k).transition j =
      (cohomologyPullback (skeletonPair C j).map (skeletonSystem C L (j + 1)) k ≫
        cohomologyCoefficientMap
          (eqToHom (pullback_obj_pullback_obj_map_succ (skeletonCocone C) L j)) k).hom := by
  -- `L` lives on `TopCat.of C`, which is the point of `skeletonCocone C` only up to unfolding, so
  -- `rw` cannot rewrite inside the tower; the steps are chained as terms. The map of the skeletal
  -- diagram is the inclusion map of the skeletal pair, and the homology maps of the two factors
  -- are the cohomology pullback and coefficient maps by definition.
  refine (ComplexTower.homology_transition _ k j).trans ?_
  refine (congrArg (fun φ : (cochainComplexTower (skeletonCocone C) L).obj (Opposite.op (j + 1)) ⟶
      (cochainComplexTower (skeletonCocone C) L).obj (Opposite.op j) ↦
        ModuleCat.Hom.hom (HomologicalComplex.homologyMap φ k))
    (cochainComplexTower_map_succ (skeletonCocone C) L j)).trans ?_
  rw [cohomologyPullback_eq, cohomologyCoefficientMap_eq]
  exact congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyMap_comp _ _ k)

/-- The transition `Hᵏ(skeletonLT C (j + 1); L) ⟶ Hᵏ(skeletonLT C j; L)` is injective for
`k ≠ j`: its kernel is a quotient of `Hᵏ(Xʲ, Xʲ⁻¹; L) = 0`. -/
private lemma injective_transition_skeletonCocone {k j : ℕ} (hk : k ≠ j) :
    Function.Injective (((cochainComplexTower (skeletonCocone C) L).homology k).transition j) := by
  have : Mono (cohomologyPullback (skeletonPair C j).map (skeletonSystem C L (j + 1)) k) :=
    ((skeletonPair C j).directCohomology_exact_space _ k).mono_g
      ((isZero_directCohomology_skeletonPair_of_ne C hk _).eq_of_src _ _)
  rw [homology_transition_skeletonCocone]
  exact (ConcreteCategory.bijective_of_isIso (cohomologyCoefficientMap
    (eqToHom (pullback_obj_pullback_obj_map_succ (skeletonCocone C) L j)) k)).1.comp
      ((ModuleCat.mono_iff_injective _).1 this)

/-- The transition `Hᵏ(skeletonLT C (j + 1); L) ⟶ Hᵏ(skeletonLT C j; L)` is surjective for
`k + 1 ≠ j`: its cokernel embeds in `Hᵏ⁺¹(Xʲ, Xʲ⁻¹; L) = 0`. -/
private lemma surjective_transition_skeletonCocone {k j : ℕ} (hk : k + 1 ≠ j) :
    Function.Surjective (((cochainComplexTower (skeletonCocone C) L).homology k).transition j) := by
  have : Epi (cohomologyPullback (skeletonPair C j).map (skeletonSystem C L (j + 1)) k) :=
    ((skeletonPair C j).directCohomology_exact_subspace _ k (k + 1)).epi_f
      ((isZero_directCohomology_skeletonPair_of_ne C hk _).eq_of_tgt _ _)
  rw [homology_transition_skeletonCocone]
  exact (ConcreteCategory.bijective_of_isIso (cohomologyCoefficientMap
    (eqToHom (pullback_obj_pullback_obj_map_succ (skeletonCocone C) L j)) k)).2.comp
      ((ModuleCat.epi_iff_surjective _).1 this)

/-- **Cohomology with values in a local system does not see the cells of dimension above `k + 1`**:
the restriction `Hᵏ(C; L) ⟶ Hᵏ(skeletonLT C j; L)` from a relative CW complex to the stage
`skeletonLT C j` of its skeletal filtration, which consists of its cells of dimension less than `j`,
is an isomorphism for `k + 1 < j`. -/
theorem isIso_cohomologyPullback_skeletonCocone_ι_app {k j : ℕ} (hkj : k + 1 < j) :
    IsIso (cohomologyPullback ((skeletonCocone C).ι.app j) L k) := by
  -- As `k + 2 ≤ j`, the tower of the `Hᵏ(skeletonLT C i; L)` is constant from `i = j` on, and the
  -- transitions in degree `k - 1` are surjective there.
  exact isIso_cohomologyPullback_ι_app_of_quasiIsoAt L (isEmbedding_skeletonCocone_ι_app C)
    (fun _ hK _ ↦ exists_subset_range_skeletonCocone_ι_app C hK) k (j := j)
    (fun i hi ↦ by
      have h₁ := injective_transition_skeletonCocone C L (k := k) (j := i) (by lia)
      have h₂ := surjective_transition_skeletonCocone C L (k := k) (j := i) (by lia)
      rw [ComplexTower.homology_transition] at h₁ h₂
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨h₁, h₂⟩)
    (fun i (hi : i + 1 = k) ↦ by
      refine ModuleTower.subsingleton_limOne_of_surjective_of_le _ j fun m hm ↦ ?_
      exact surjective_transition_skeletonCocone C L (by lia))

/-- The restriction `Hᵏ(C; L) ⟶ Hᵏ(skeletonLT C j; L)` from a relative CW complex to the stage
`skeletonLT C j` of its skeletal filtration is a monomorphism for `k < j`. -/
theorem mono_cohomologyPullback_skeletonCocone_ι_app {k j : ℕ} (hkj : k < j) :
    Mono (cohomologyPullback ((skeletonCocone C).ι.app j) L k) := by
  obtain rfl | hkj : j = k + 1 ∨ k + 1 < j := by lia
  · -- The restriction to `skeletonLT C (k + 1)` is the isomorphic restriction to
    -- `skeletonLT C (k + 2)` followed by the injective transition of the tower.
    have hiso :=
      isIso_cohomologyPullback_skeletonCocone_ι_app C L (k := k) (j := k + 1 + 1) (by lia)
    have h := injective_transition_skeletonCocone C L (k := k) (j := k + 1) (by lia)
    rw [ComplexTower.homology_transition] at h
    rw [← cohomologyPullback_comp_homologyMap_cochainComplexTower_map (skeletonCocone C) L
      (homOfLE (Nat.le_succ (k + 1))).op]
    exact mono_comp' inferInstance ((ModuleCat.mono_iff_injective _).2 h)
  · have := isIso_cohomologyPullback_skeletonCocone_ι_app C L hkj
    infer_instance

/-! ### The complex relative to its skeleta and to its base -/

/-- **The cohomology of a relative CW complex relative to its `n`-skeleton vanishes up to
degree `n`**: `Hᵏ(C, Xⁿ; L) = 0` for `k ≤ n`. -/
theorem isZero_directCohomology_complexSkeletonPair_of_le {n k : ℕ} (hk : k ≤ n) :
    IsZero ((complexSkeletonPair C n).directCohomology L k) := by
  set P := complexSkeletonPair C n
  -- The subspace map of `P` is the inclusion of the stage `skeletonLT C (n + 1)`, so the
  -- restriction to the subspace is injective in degree `k`.
  have : Mono (cohomologyPullback P.map L k) :=
    mono_cohomologyPullback_skeletonCocone_ι_app C L (j := n + 1) (by lia)
  have hπ : P.directCohomologyπ L k = 0 := by
    rw [← cancel_mono (cohomologyPullback P.map L k), zero_comp]
    exact P.directCohomologyπ_comp_cohomologyPullback L k
  cases k with
  | zero =>
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (P.directCohomologyπ L 0)).1 (by rw [hπ, comp_zero, comp_zero])
  | succ m =>
    have : IsIso (cohomologyPullback P.map L m) :=
      isIso_cohomologyPullback_skeletonCocone_ι_app C L (j := n + 1) (by lia)
    exact (P.directCohomology_exact_relative L m (m + 1)).isZero_X₂
      ((P.directCohomology_exact_subspace L m (m + 1)).epi_f_iff.1 inferInstance) hπ

/-- The restriction `Hᵏ(C, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)` from a relative CW complex to its
`n`-skeleton, both relative to the base, induced by the inclusion of the inner pair `(Xⁿ, X⁻¹)`
into the total pair `(C, X⁻¹)` of the triple `(C, Xⁿ, X⁻¹)`. -/
def directCohomologyComplexBasePairRestrict (n k : ℕ) :
    (complexBasePair C).directCohomology L k ⟶
      (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) k :=
  TopPair.directCohomologyMap (TopTriple.innerToTotal.app (complexSkeletonBaseTriple C n)) L k

/-- `TauCeti.directCohomologyComplexBasePairRestrict` is the map induced by the inclusion of the
inner pair into the total pair of the triple `(C, Xⁿ, X⁻¹)`, which is the inclusion
`TauCeti.skeletonBasePairToComplex C n` of pairs
(`TauCeti.skeletonBasePairToComplex_eq_innerToTotal`). -/
lemma directCohomologyComplexBasePairRestrict_def (n k : ℕ) :
    directCohomologyComplexBasePairRestrict C L n k =
      TopPair.directCohomologyMap (TopTriple.innerToTotal.app (complexSkeletonBaseTriple C n))
        L k :=
  (rfl)

/-- **The cohomology of a relative CW complex relative to its base is that of its skeleta**: the
restriction `Hᵏ(C, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)` is an isomorphism for `k < n`, as the relative groups
`Hᵏ(C, Xⁿ; L)` and `Hᵏ⁺¹(C, Xⁿ; L)` vanish. -/
theorem isIso_directCohomologyComplexBasePairRestrict {n k : ℕ} (hk : k < n) :
    IsIso (directCohomologyComplexBasePairRestrict C L n k) := by
  rw [directCohomologyComplexBasePairRestrict_def]
  exact TopTriple.isIso_directCohomologyMap_innerToTotal_of_isZero (complexSkeletonBaseTriple C n)
    L k (isZero_directCohomology_complexSkeletonPair_of_le C L (n := n) (k := k) (by lia))
    (isZero_directCohomology_complexSkeletonPair_of_le C L (n := n) (k := k + 1) (by lia))

/-! ### The cellular–singular comparison -/

/-- **The cohomology of the cellular cochain complex with values in a local system is the singular
cohomology** of the relative CW complex relative to its base: `Hⁿ(C, X⁻¹; L)`, through the
identification `TauCeti.directCellularCohomologyIso` of the cellular cohomology with
`Hⁿ(Xⁿ⁺¹, X⁻¹; L)` and the restriction from the whole complex. -/
def directCellularSingularCohomologyIso (n : ℕ) :
    (directCellularCochainComplex C L).homology n ≅ (complexBasePair C).directCohomology L n :=
  haveI := isIso_directCohomologyComplexBasePairRestrict C L (Nat.lt_succ_self n)
  directCellularCohomologyIso C L n ≪≫
    (asIso (directCohomologyComplexBasePairRestrict C L (n + 1) n)).symm

/-- The cellular–singular comparison followed by the restriction to the `(n + 1)`-skeleton is the
identification `TauCeti.directCellularCohomologyIso` of the cellular cohomology with
`Hⁿ(Xⁿ⁺¹, X⁻¹; L)`. -/
@[reassoc (attr := simp)]
lemma directCellularSingularCohomologyIso_hom_comp_directCohomologyComplexBasePairRestrict
    (n : ℕ) :
    (directCellularSingularCohomologyIso C L n).hom ≫
        directCohomologyComplexBasePairRestrict C L (n + 1) n =
      (directCellularCohomologyIso C L n).hom := by
  simp [directCellularSingularCohomologyIso]

end TauCeti

/-! ### Absolute CW complexes -/

namespace TauCeti

open LocalCoefficientSystem

variable {R : Type v} [Ring R] {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X}
  [RelCWComplex (Set.univ : Set X) D] [IsEmpty D]
  (L : LocalCoefficientSystem.{v, u, max u w} R (TopCat.of X)) (n : ℕ)

/-- **The cohomology of a CW complex relative to its empty base is its cohomology.** Let the space
`X` be a CW complex with empty base and `L` a local system on `X`. The cohomology of the pair
`(univ, X⁻¹)` of the complex `univ ⊆ X` and its base, with values in the restriction of `L` to
`univ`, is `Hⁿ(X; L)`: the map from relative to absolute cohomology, followed by the inverse of the
restriction along the homeomorphism `univ ⟶ X`. -/
def complexBasePairUnivDirectCohomologyIso :
    (complexBasePair (Set.univ : Set X)).directCohomology
        ((LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj L) n ≅
      L.cohomology n :=
  haveI : IsIso (cohomologyPullback
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C((Set.univ : Set X), X))) L n) :=
    (Homeomorph.Set.univ X).toHomotopyEquiv.isIso_cohomologyPullback L n
  asIso ((complexBasePair (Set.univ : Set X)).directCohomologyπ
      ((LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj L) n) ≪≫
    (asIso (cohomologyPullback
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C((Set.univ : Set X), X))) L n)).symm

/-- `TauCeti.complexBasePairUnivDirectCohomologyIso`, followed by the restriction along
`univ ⟶ X`, is the map from relative to absolute cohomology. -/
@[reassoc (attr := simp)]
lemma complexBasePairUnivDirectCohomologyIso_hom_comp_cohomologyPullback :
    (complexBasePairUnivDirectCohomologyIso L n).hom ≫
        cohomologyPullback (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) L n =
      (complexBasePair (Set.univ : Set X)).directCohomologyπ
        ((LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj L) n := by
  rw [complexBasePairUnivDirectCohomologyIso, Iso.trans_hom, Category.assoc, asIso_hom,
    Iso.symm_hom]
  -- The ambient space of the pair `complexBasePair univ` is `TopCat.of univ` only up to unfolding,
  -- so the restriction is cancelled against its inverse by a term rather than by rewriting.
  exact (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)

end TauCeti
