/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Height.RootPlane
import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.Geometry.Lie.Adjoint.Compact
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Regular heights with distinct critical values

Let `G` be a Lie group with a root-plane decomposition `𝔤 = t + Σ F_i`. For `ν ∈ 𝔤*`
suppose the coadjoint orbit `O = G ⧸ G_ν` with orbit map `μ : O → 𝔤*` is compact. When `X ∈ t`
avoids the roots of all nonzero planes, `f_X = ⟨μ, X⟩` is Morse and its critical set `C` consists
of the points whose covectors vanish on all root planes
(`TauCeti.IsRootPlaneDecomposition.criticalPoints_eq_preimage_dualAnnihilator`).
This finite set does not depend on the choice of `X`. Distinct points `x, y ∈ C` have
distinct covectors, so their difference is nonzero on `t` because it vanishes on the planes.
Their heights coincide exactly on the hyperplane `(μ x - μ y)(X) = 0`.

The openness and density statements call an element regular if it avoids every listed root
hyperplane. For a finite family of nonzero roots, avoiding those hyperplanes and the
hyperplanes of these differences gives a dense open subset of `t`
(`IsRootPlaneDecomposition.isOpen_setOf_injOn_orbitMap_coadjointRepresentation_apply`,
`IsRootPlaneDecomposition.dense_setOf_injOn_orbitMap_coadjointRepresentation_apply`), so
every nonempty open subset of `t`, such as an open Weyl chamber, contains an element whose height
is a Morse function with pairwise distinct critical values
(`IsRootPlaneDecomposition.exists_mem_isMorse_and_injOn_orbitMap_coadjointRepresentation_apply`).
In particular every coadjoint orbit of a compact Lie group carries such a height
(`Module.Dual.exists_isMorse_and_injOn_orbitMap_coadjointRepresentation_apply`), from the
root-plane decomposition of `TauCeti.exists_isRootPlaneDecomposition_groupLieAlgebra`. Each critical
level of such a height contains exactly one critical point, which is what building the orbit from
the sublevel sets of `f_X` one handle at a time needs.

## Main results

In the namespace `TauCeti.IsRootPlaneDecomposition`:

* `isOpen_setOf_injOn_orbitMap_coadjointRepresentation_apply`,
  `dense_setOf_injOn_orbitMap_coadjointRepresentation_apply`: the regular elements of `t` whose
  height has pairwise distinct critical values form an open subset of `t` for a finite
  root family, dense if all the listed roots are nonzero.
* `exists_mem_isMorse_and_injOn_orbitMap_coadjointRepresentation_apply`: every nonempty open
  subset of `t` contains a Morse height with distinct critical values if the roots of nonzero
  planes are nonzero, even for an infinite index type.

In the namespace `Module.Dual`:

* `exists_isMorse_and_injOn_orbitMap_coadjointRepresentation_apply`: every coadjoint orbit of a
  compact Lie group carries a Morse height with pairwise distinct critical values.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin, *Torus Actions on Symplectic Manifolds*, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II.
-/

public section

open Module Manifold Set TauCeti TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace TauCeti.IsRootPlaneDecomposition

variable {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
  [CompactSpace (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {ι : Type*} {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}

/-- The regular elements of `t` whose height has pairwise distinct critical values are the points
at which finitely many nonzero continuous functionals on `t` do not vanish: the roots, and the
differences `X ↦ (μ x - μ y)(X)` for distinct critical points `x` and `y`. -/
private theorem exists_finite_setOf_injOn_eq [Finite ι]
    (hD : IsRootPlaneDecomposition B t α F J) (hα : ∀ i, α i ≠ 0) :
    ∃ s : Set (t →L[ℝ] ℝ), s.Finite ∧ (∀ φ ∈ s, φ ≠ 0) ∧
      {X : t | (∀ i, α i X ≠ 0) ∧
        InjOn (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)
          (criticalPoints
            𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
            fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)} =
        {X | ∀ φ ∈ s, φ X ≠ 0} := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨X₀, hX₀⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists α fun i ↦
    not_forall.1 fun h ↦ hα i (LinearMap.ext h)
  let μ := (coadjointRepresentation ℝ I G).orbitMap ν
  let K := μ ⁻¹' (⨆ i, F i).dualAnnihilator
  have hreg (i : ι) (_ : F i ≠ ⊥) := hX₀ i
  have hK := (hD.isMorse_orbitMap_coadjointRepresentation_apply
    (ν := ν) hreg).finite_criticalPoints
  rw [hD.criticalPoints_eq_preimage_dualAnnihilator hreg] at hK
  have : Finite K := hK.to_subtype
  let ℓ (p : K × K) : t →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((μ p.1 - μ p.2).domRestrict t)
  have hℓ (p : K × K) (X : t) : ℓ p X = μ p.1 X - μ p.2 X := rfl
  -- On `K`, the height of `X` is injective exactly when `ℓ p X ≠ 0` for every pair `p` of
  -- distinct points.
  have hinjOn (X : t) : InjOn (fun y ↦ μ y X) K ↔
      ∀ p ∈ {p : K × K | p.1 ≠ p.2}, ℓ p X ≠ 0 := by
    simp only [mem_ofPred_eq, hℓ, sub_ne_zero]
    refine ⟨fun h p hp heq ↦ hp (Subtype.ext (h p.1.property p.2.property heq)), fun h y hy y' hy'
      heq ↦ by_contra fun hne ↦ h (⟨y, hy⟩, ⟨y', hy'⟩) (fun h' ↦ hne (congrArg Subtype.val h'))
        heq⟩
  refine ⟨range (fun i ↦ LinearMap.toContinuousLinearMap (α i)) ∪ ℓ '' {p | p.1 ≠ p.2},
    (finite_range _).union ((toFinite _).image _), ?_, ?_⟩
  · rintro φ (⟨i, rfl⟩ | ⟨p, hp, rfl⟩)
    · simpa using hα i
    · -- A difference vanishing on both summands is zero on the entire Lie algebra.
      intro h0
      have ht : μ p.1 - μ p.2 ∈ t.dualAnnihilator := by
        refine (Submodule.mem_dualAnnihilator _).mpr fun H hH ↦ ?_
        exact DFunLike.congr_fun h0 (⟨H, hH⟩ : t)
      have hmem : μ p.1 - μ p.2 ∈ t.dualAnnihilator ⊓ (⨆ i, F i).dualAnnihilator :=
        ⟨ht, sub_mem p.1.property p.2.property⟩
      rw [← Submodule.dualAnnihilator_sup_eq, hD.sup_eq_top, Submodule.dualAnnihilator_top,
        Submodule.mem_bot, sub_eq_zero] at hmem
      exact hp (Subtype.ext ((coadjointRepresentation ℝ I G).orbitMap_injective ν hmem))
  · ext X
    simp only [mem_ofPred_eq, forall_mem_union, forall_mem_range, forall_mem_image]
    refine ⟨fun ⟨hX, hX'⟩ ↦ ⟨fun i ↦ by simpa using hX i, (hinjOn X).1 ?_⟩, fun ⟨hX, hX'⟩ ↦ ?_⟩
    · rwa [hD.criticalPoints_eq_preimage_dualAnnihilator (fun i _ ↦ hX i)] at hX'
    · have hX : ∀ i, α i X ≠ 0 := fun i ↦ by simpa using hX i
      refine ⟨hX, ?_⟩
      rw [hD.criticalPoints_eq_preimage_dualAnnihilator (fun i _ ↦ hX i)]
      exact (hinjOn X).2 hX'

/-- **Regular heights with distinct critical values form an open set.** In a root-plane
decomposition with finitely many roots and for a compact coadjoint orbit, the
regular elements `X ∈ t` whose height `f_X` takes pairwise distinct values at its critical points
on the coadjoint orbit of `ν` form an open subset of `t`. -/
theorem isOpen_setOf_injOn_orbitMap_coadjointRepresentation_apply [Finite ι]
    (hD : IsRootPlaneDecomposition B t α F J) :
    IsOpen {X : t | (∀ i, α i X ≠ 0) ∧
      InjOn (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)
        (criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)} := by
  by_cases hα : ∀ i, α i ≠ 0
  · obtain ⟨s, hs, -, hseq⟩ := hD.exists_finite_setOf_injOn_eq (ν := ν) hα
    rw [hseq, show {X : t | ∀ φ ∈ s, φ X ≠ 0} = ⋂ φ ∈ s, {X | φ X ≠ 0} by ext; simp]
    exact hs.isOpen_biInter fun φ _ ↦ isOpen_ne_fun φ.continuous continuous_const
  · -- A vanishing root leaves no regular element.
    obtain ⟨i, hi⟩ := not_forall_not.1 hα
    convert isOpen_empty using 1
    exact eq_empty_of_forall_notMem fun X ⟨hX, _⟩ ↦ hX i (by simp [hi])

/-- **Regular heights with distinct critical values are dense.** In a root-plane decomposition of
a Lie algebra with finitely many nonzero roots and for a compact coadjoint orbit, the
regular elements `X ∈ t` whose height `f_X` takes pairwise distinct values at its critical points
on the coadjoint orbit of `ν` are dense in `t`. They avoid finitely many hyperplanes of `t`: the
kernels of the roots and of the differences of distinct critical covectors restricted to `t`. -/
theorem dense_setOf_injOn_orbitMap_coadjointRepresentation_apply [Finite ι]
    (hD : IsRootPlaneDecomposition B t α F J) (hα : ∀ i, α i ≠ 0) :
    Dense {X : t | (∀ i, α i X ≠ 0) ∧
      InjOn (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)
        (criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)} := by
  obtain ⟨s, hs, hs0, hseq⟩ := hD.exists_finite_setOf_injOn_eq (ν := ν) hα
  have : Finite s := hs.to_subtype
  rw [hseq]
  simpa using ContinuousLinearMap.dense_setOf_forall_apply_ne_zero
    (f := fun φ : s ↦ (φ : t →L[ℝ] ℝ)) fun φ ↦ hs0 φ φ.property

/-- **Morse heights with distinct critical values in every open set.** In a root-plane
decomposition and for a compact coadjoint orbit, suppose the root of each nonzero
plane is nonzero. Every nonempty open subset `U` of `t`, such as an open Weyl chamber, contains an
element `X` whose height `f_X` is a Morse function on the coadjoint orbit of `ν` taking pairwise
distinct values at its critical points. -/
theorem exists_mem_isMorse_and_injOn_orbitMap_coadjointRepresentation_apply
    (hD : IsRootPlaneDecomposition B t α F J) (hα : ∀ i, F i ≠ ⊥ → α i ≠ 0)
    {U : Set t} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ X ∈ U,
      IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) ∧
      InjOn (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)
        (criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Finite {i // F i ≠ ⊥} :=
    (WellFoundedGT.finite_ne_bot_of_iSupIndep hD.iSupIndep).to_subtype
  obtain ⟨X, hXU, hX, hinj⟩ := Dense.inter_open_nonempty
    (hD.subtype_ne_bot.dense_setOf_injOn_orbitMap_coadjointRepresentation_apply
      (ν := ν) (fun i ↦ hα i i.property)) U hU hne
  exact ⟨X, hXU, hD.isMorse_orbitMap_coadjointRepresentation_apply (fun i hi ↦ hX ⟨i, hi⟩), hinj⟩

end TauCeti.IsRootPlaneDecomposition

namespace Module.Dual

/-- **Coadjoint orbits carry Morse heights with distinct critical values.** For a compact Lie
group `G` and `ν ∈ 𝔤*`, some height `f_X = ⟨μ, X⟩` is a Morse function on the coadjoint orbit
`G ⧸ G_ν` taking pairwise distinct values at its critical points. -/
theorem exists_isMorse_and_injOn_orbitMap_coadjointRepresentation_apply [CompactSpace G]
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    ∃ X : GroupLieAlgebra I G,
      IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) ∧
      InjOn (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)
        (criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) := by
  obtain ⟨B, t, r, α, F, J, hD, -, -, -, X₀, hX₀⟩ :=
    exists_isRootPlaneDecomposition_groupLieAlgebra (I := I) (G := G)
  obtain ⟨X, -, hX⟩ := hD.exists_mem_isMorse_and_injOn_orbitMap_coadjointRepresentation_apply
    (ν := ν) (fun i _ hi ↦ hX₀ i (by simp [hi])) isOpen_univ univ_nonempty
  exact ⟨X, hX⟩

end Module.Dual
