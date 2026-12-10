/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.InvariantForm
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Cover
public import TauCeti.Geometry.Symplectic.Manifold.SliceChart
public import TauCeti.Geometry.Toric.Delzant.Quotient.Symplectic
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice
import TauCeti.CategoryTheory.IsomorphismClasses

/-!
# The symplectic slice presentation of the quotient of a simple polytope

Let `i : N →+ V` be an integral lattice and `(u, c)` a simple facet presentation of a polytope
`Δ`, whose real normals span `V`. The kernel torus `N_Δ ⊆ (ℝ / 2πℤ)^ι` acts on the level
`Z ⊆ ℂ^ι` of Delzant's construction properly and locally freely, with finite stabilizers that need
not be trivial, so the Delzant quotient `M_Δ = Z / N_Δ` (`TauCeti.Toric.DelzantQuotient i u c`)
is in general an orbifold rather than a manifold. Single orbifold charts at each point of `M_Δ`
are `TauCeti.Toric.exists_slice_isSymplectic_mpullback`. This file glues all of them at once:
it presents `M_Δ` by a proper étale Lie groupoid built from slices, and puts on that groupoid the
restriction of the standard symplectic form `ω` of `ℂ^ι` as an invariant symplectic form.

For a map `s : X → Z` whose slice map `(g, x) ↦ g • s x` is a local diffeomorphism
`N_Δ × X → Z`, the pullback of the action groupoid `N_Δ ⋉ Z` along `s` has the points of `X` as
objects and the elements `g ∈ N_Δ` with `g • s x = s y` as arrows from `x` to `y`. Every element
of `N_Δ` carrying one slice point to another is kept, including those that act trivially on the
slices, so the isotropy groups are the full stabilizers in `N_Δ`.

* **Slices exist.** Countably many slices `s : Σ z : S, U z → Z`, modelled on the model space
  `ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u) _`, the space `ℝ^(dim Z - dim N_Δ)`
  of the orbifold charts of `M_Δ`, sweep out `Z`: their slice
  map is a local diffeomorphism and every orbit meets their image
  (`TauCeti.Toric.exists_isLocalDiffeomorph_smul_sigma_delzantLevel`), because the kernel torus
  acts locally freely (`TauCeti.Toric.isotropy_fundamental_kernelTorus_eq_bot`).
* **The coarse space is `M_Δ`.** For slices meeting every orbit, the map sending the isomorphism
  class of `x` to the class of `s x` in `M_Δ` is a homeomorphism from the coarse space of the
  pullback groupoid onto the Delzant quotient
  (`TauCeti.Toric.exists_homeomorph_isomorphismClasses_mk_eq_mk`).
* **The symplectic form.** The restriction `ω_Z` of `ω` to `Z` is invariant under `N_Δ` and its
  null directions are the orbit directions. So for every slice family `s`, the form `(i ∘ s)^* ω` is
  an invariant form of the pullback groupoid
  (`TauCeti.Toric.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`) and a symplectic form on
  `X` (`TauCeti.Toric.isSymplectic_mpullback_of_isLocalDiffeomorph_smul`).

Together: the pullback groupoid is a proper étale Lie groupoid presenting `M_Δ` and carrying the
invariant symplectic form `(i ∘ s)^* ω` (`TauCeti.Toric.exists_isProperEtaleGroupoid_slice`). For a
rational simple polytope with positive integer labels `m j` on its facets, the labeled presentation
`(m j • u j, m j * c j)` is again simple and spanning
(`TauCeti.Toric.IsRationalSimple.linearIndepOn_real_activeSet_nsmul`,
`TauCeti.Toric.surjective_linearCombination_real_nsmul_iff`), so these results apply to it, and
present Lerman–Tolman's symplectic toric orbifold with all of its finite isotropy.

## Main results

* `TauCeti.Toric.exists_isLocalDiffeomorph_smul_sigma_delzantLevel`: countably many slices sweep
  out the level.
* `TauCeti.Toric.exists_homeomorph_isomorphismClasses_mk_eq_mk`: the coarse space of the slice
  presentation is the Delzant quotient.
* `TauCeti.Toric.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`,
  `TauCeti.Toric.isSymplectic_mpullback_of_isLocalDiffeomorph_smul`: the restricted form is an
  invariant symplectic form on the slice presentation.
* `TauCeti.Toric.exists_isProperEtaleGroupoid_slice`: the Delzant quotient of a simple presentation
  is presented by a proper étale Lie groupoid with an invariant symplectic form.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 2
  and 9.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
-/

public section

noncomputable section

open Manifold Module Set Real TauCeti.Lie TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance instFactTwoPiPosSlicePresentation : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u

variable {ι : Type u} {N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### The coarse space -/

/-- **The coarse space of the slice presentation is the Delzant quotient.** Let `s : X → Z` be a
map into the level whose slice map `(g, x) ↦ g • s x` is a local homeomorphism `N_Δ × X → Z` and
whose image meets every orbit of the kernel torus. Then the coarse space of the pullback of the
action groupoid `N_Δ ⋉ Z` along `s`, its space of isomorphism classes, is homeomorphic to the
Delzant quotient, by the homeomorphism sending the class of `x` to the class of `s x`. -/
theorem exists_homeomorph_isomorphismClasses_mk_eq_mk {X : Type u} [TopologicalSpace X]
    {s : X → delzantLevel i u c}
    (hs : IsLocalHomeomorph fun p : kernelTorus i u × X ↦ p.1 • s p.2)
    (hsurj : ∀ y, ∃ g : kernelTorus i u, ∃ x, g • s x = y) :
    ∃ e : Quotient (isIsomorphicSetoid (InducedCategory
        (ActionCategory (kernelTorus i u) (delzantLevel i u c))
        fun x : X ↦ ActionCategory.objEquiv _ _ (s x))) ≃ₜ DelzantQuotient i u c,
      ∀ x, e (Quotient.mk _ x) = DelzantQuotient.mk (s x) := by
  -- Compose the homeomorphism of coarse spaces induced by the slices with the identifications of
  -- the coarse space of `N_Δ ⋉ Z` with the orbit space and with `M_Δ`.
  have h :=
    InducedCategory.isHomeomorph_isomorphismClasses_map_inducedFunctor_of_isLocalHomeomorph_smul
      hs hsurj
  refine ⟨(h.homeomorph _).trans ((ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses _
    _).symm.trans (DelzantQuotient.homeomorphOrbitRelQuotient i u c).symm), fun x ↦ ?_⟩
  -- The map on isomorphism classes sends the class of `x` to that of the object of `s x`. Its
  -- domain is the coarse space of the bundled category, a type equal to the one in the statement
  -- only up to unfolding `Cat.of`, so the step is applied as a term rather than rewritten.
  refine (congrArg (fun q ↦ (DelzantQuotient.homeomorphOrbitRelQuotient i u c).symm
    ((ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses _ _).symm q))
    ((inducedFunctor fun x : X ↦ ActionCategory.objEquiv (kernelTorus i u) (delzantLevel i u c)
      (s x)).isomorphismClasses_map_mk x)).trans ?_
  -- The inverse of `objEquiv` is `ActionCategory.back`.
  have hback : (ActionCategory.objEquiv (kernelTorus i u) (delzantLevel i u c) (s x)).back = s x :=
    (ActionCategory.objEquiv (kernelTorus i u) (delzantLevel i u c)).symm_apply_apply (s x)
  rw [inducedFunctor_obj, ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses_symm_mk, hback,
    DelzantQuotient.homeomorphOrbitRelQuotient_symm_mk]

variable [FiniteDimensional ℝ V]

section Simple

variable (hΔ : ∀ y ∈ facetPolyhedron i u c,
    LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
  (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
  (hi : IsIntegralLattice i)

/-! ### Slices of the level -/

/-- **Countably many slices sweep out the level** of a simple presentation. There are a countable
set `S` of points of the level `Z`, open sets `U z` of `ℝ^(dim Z - dim N_Δ)` and
a map `s` from the disjoint union `Σ z : S, U z` to `Z` such that the slice map
`(g, x) ↦ g • s x` is a smooth local diffeomorphism `N_Δ × (Σ z : S, U z) → Z` and every point of
`Z` is `g • s x` for some `g` in the kernel torus `N_Δ` and some `x`. -/
theorem exists_isLocalDiffeomorph_smul_sigma_delzantLevel :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    ∃ (S : Set (delzantLevel i u c)) (_ : S.Countable)
      (U : S → Opens (ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)))
      (s : (Σ z : S, U z) → delzantLevel i u c),
      IsLocalDiffeomorph (𝓘(ℝ, kernelTorusLieAlgebra i u).prod
          𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
            (Fin (Fintype.card ι + finrank ℝ V) → ℝ)))
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
          (fun p : kernelTorus i u × (Σ z : S, U z) ↦ p.1 • s p.2) ∧
        ∀ y, ∃ g : kernelTorus i u, ∃ x, g • s x = y := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := (kernelTorusData i u hi).finiteDimensional
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  -- The slices are modelled on a complement of the Lie algebra of the kernel torus.
  have hdim : finrank ℝ (ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
      (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) + finrank ℝ (kernelTorusLieAlgebra i u) =
      finrank ℝ (Fin (Fintype.card ι + finrank ℝ V) → ℝ) := by
    -- The Lie algebra of the closed subgroup `N_Δ` of `(ℝ / 2πℤ)^ι` has dimension at most `|ι|`.
    have hG := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (kernelTorus i u) (isClosed_kernelTorus hi)
    have hle : finrank ℝ (kernelTorusLieAlgebra i u) ≤ Fintype.card ι :=
      (Nat.le_add_left _ _).trans (hG.trans (finrank_fintype_fun_eq_card ℝ)).le
    rw [ProperSMul.finrank_quotientModelSpace, finrank_fin_fun]
    omega
  exact exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot
    (isotropy_fundamental_kernelTorus_eq_bot hΔ hβ hi) hdim

/-! ### The restricted symplectic form on the slices -/

section Form

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold J ∞ X]
  {s : X → delzantLevel i u c}

/-- **The restricted form is an invariant form of the slice presentation.** Let `s : X → Z` be a
map into the level whose slice map `(g, x) ↦ g • s x` is a smooth local diffeomorphism
`N_Δ × X → Z`, and give the total arrows of the pullback of `N_Δ ⋉ Z` along `s` the charts of `X`
pulled back along the source. Then the standard symplectic form `ω` of `ℂ^ι`, pulled back to `X`
along `i ∘ s` for the inclusion `i` of the level, is an invariant form of this presentation: its
pullbacks along the source and the target of the arrows agree. -/
theorem mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    ∀ hs : IsLocalDiffeomorph (𝓘(ℝ, kernelTorusLieAlgebra i u).prod J)
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
        (fun p : kernelTorus i u × X ↦ p.1 • s p.2),
      letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs.isLocalHomeomorph).chartedSpaceComap (H := HX)
      letI : IsManifold J ∞ (Quiver.Total (InducedCategory
          (ActionCategory (kernelTorus i u) (delzantLevel i u c))
          fun x : X ↦ ActionCategory.objEquiv _ _ (s x))) :=
        (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).isManifold_chartedSpaceComap
      SmoothForm.mpullback (fun x ↦ (s x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
          ((contMDiff_coe_delzantLevel hΔ hβ).comp
            (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) stdSymplecticForm.constSmooth ∈
        TauCeti.Quiver.invariantForms J J
          ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
            hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
          (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 2 := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := (kernelTorusData i u hi).finiteDimensional
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  intro hs
  -- The restricted form vanishes on the orbit directions of the kernel torus, which are its null
  -- directions.
  have hvert (z : delzantLevel i u c) (v : Fin 2 → TangentSpace
      𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) z) (j : Fin 2)
      (hj : v j ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, kernelTorusLieAlgebra i u)
        (kernelTorus i u) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
        (delzantLevel i u c)).orbitTangent z) :
      (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth).val z v = 0 := by
    have key (w w' : TangentSpace 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) z)
        (hw : w ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, kernelTorusLieAlgebra i u)
          (kernelTorus i u) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (delzantLevel i u c)).orbitTangent z) :
        SmoothBundleForm.eval₂ (SmoothForm.mpullback
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth) z w w' = 0 := by
      rw [orbitTangent_fundamental_kernelTorus hΔ hβ hi,
        ← ker_bilinFormAt_mpullback_coe_delzantLevel hΔ hβ z] at hw
      rw [← SmoothForm.bilinFormAt_apply, LinearMap.mem_ker.1 hw, LinearMap.zero_apply]
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, ← SmoothBundleForm.eval₂_apply]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · exact key _ _ hj
    · rw [SmoothBundleForm.eval₂_swap, key _ _ hj, neg_zero]
  -- `(i ∘ s)^* ω` is `s^* (i^* ω)`, and `i^* ω` is invariant and vanishes on orbit directions.
  have key := InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hs
    (mpullback_smul_mpullback_coe_delzantLevel hΔ hβ hi) hvert
  rwa [SmoothForm.mpullback_mpullback] at key

/-- **The restricted form is symplectic on the slices.** Let `s : X → Z` be a map from a
boundaryless manifold into the level whose slice map `(g, x) ↦ g • s x` is a smooth local
diffeomorphism `N_Δ × X → Z`. Then the standard symplectic form `ω` of `ℂ^ι`, pulled back to `X`
along `i ∘ s` for the inclusion `i` of the level, is a symplectic form on `X`. -/
theorem isSymplectic_mpullback_of_isLocalDiffeomorph_smul [CompleteSpace EX]
    [BoundarylessManifold J X] :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    ∀ hs : IsLocalDiffeomorph (𝓘(ℝ, kernelTorusLieAlgebra i u).prod J)
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
        (fun p : kernelTorus i u × X ↦ p.1 • s p.2),
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback
        (fun x ↦ (s x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
        ((contMDiff_coe_delzantLevel hΔ hβ).comp
          (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) stdSymplecticForm.constSmooth) := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := (kernelTorusData i u hi).finiteDimensional
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  intro hs
  -- The null directions of the restricted form are the orbit directions of the kernel torus.
  exact SmoothTwoForm.isSymplectic_mpullback_of_isLocalDiffeomorph_smul
    (contMDiff_coe_delzantLevel hΔ hβ) _ (SymplecticForm.isClosed_constSmooth stdSymplecticForm)
    (fun y ↦ (ker_bilinFormAt_mpullback_coe_delzantLevel hΔ hβ y).trans
      (orbitTangent_fundamental_kernelTorus hΔ hβ hi y).symm) hs

end Form

/-! ### The slice presentation of the Delzant quotient -/

/-- **The Delzant quotient of a simple presentation is presented as a symplectic orbifold.** Let
`(u, c)` be a simple presentation in an integral lattice whose real normals span `V`. There are
countably many slices `s : Σ z : S, U z → Z` of the level, modelled on `ℝ^(dim Z - dim N_Δ)`,
whose slice map `(g, x) ↦ g • s x` is a smooth local diffeomorphism `N_Δ × (Σ z : S, U z) → Z`, such
that the pullback of the action groupoid `N_Δ ⋉ Z` along `s`, with the charts of the objects pulled
back to its arrows along the source,

* is a proper étale Lie groupoid;
* has coarse space homeomorphic to the Delzant quotient, by the map sending the class of `x` to
  the class of `s x`;
* carries the pullback `(i ∘ s)^* ω` of the standard symplectic form `ω` of `ℂ^ι` along the
  inclusion `i` of the level as an invariant form;
* and `(i ∘ s)^* ω` is a symplectic form on the space of objects.

Its arrows from `x` to `y` are all the elements `g` of the kernel torus with `g • s x = s y`, so its
isotropy groups are the finite stabilizers of the points of the level. -/
theorem exists_isProperEtaleGroupoid_slice :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    ∃ (S : Set (delzantLevel i u c)) (_ : S.Countable)
      (U : S → Opens (ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)))
      (s : (Σ z : S, U z) → delzantLevel i u c)
      (hs : IsLocalDiffeomorph (𝓘(ℝ, kernelTorusLieAlgebra i u).prod
          𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
            (Fin (Fintype.card ι + finrank ℝ V) → ℝ)))
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
          (fun p : kernelTorus i u × (Σ z : S, U z) ↦ p.1 • s p.2)),
      letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs.isLocalHomeomorph).chartedSpaceComap (H := ProperSMul.QuotientModelSpace
          (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
      letI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
          (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∞ (Quiver.Total (InducedCategory
          (ActionCategory (kernelTorus i u) (delzantLevel i u c))
          fun x : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (s x))) :=
        (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).isManifold_chartedSpaceComap
      IsProperEtaleGroupoid 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
          (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
        𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
          (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
        (InducedCategory (ActionCategory (kernelTorus i u) (delzantLevel i u c))
          fun x : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (s x)) ∧
      (∃ e : Quotient (isIsomorphicSetoid (InducedCategory
          (ActionCategory (kernelTorus i u) (delzantLevel i u c))
          fun x : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (s x))) ≃ₜ DelzantQuotient i u c,
        ∀ x, e (Quotient.mk _ x) = DelzantQuotient.mk (s x)) ∧
      SmoothForm.mpullback (fun x ↦ (s x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
          ((contMDiff_coe_delzantLevel hΔ hβ).comp
            (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) stdSymplecticForm.constSmooth ∈
        TauCeti.Quiver.invariantForms _ _
          ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
            hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
          (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 2 ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback
        (fun x ↦ (s x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
        ((contMDiff_coe_delzantLevel hΔ hβ).comp
          (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) stdSymplecticForm.constSmooth) := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := (kernelTorusData i u hi).finiteDimensional
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  have := properSMul_kernelTorus (u := u) (c := c) hi
  have := topologicalGroup_of_lieGroup 𝓘(ℝ, kernelTorusLieAlgebra i u) ∞ (G := kernelTorus i u)
  obtain ⟨S, hS, U, s, hs, hsurj⟩ := exists_isLocalDiffeomorph_smul_sigma_delzantLevel hΔ hβ hi
  have := hS.to_subtype
  exact ⟨S, hS, U, s, hs, InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hs,
    exists_homeomorph_isomorphismClasses_mk_eq_mk hs.isLocalHomeomorph hsurj,
    mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hΔ hβ hi hs,
    isSymplectic_mpullback_of_isLocalDiffeomorph_smul hΔ hβ hi hs⟩

end Simple

end TauCeti.Toric
