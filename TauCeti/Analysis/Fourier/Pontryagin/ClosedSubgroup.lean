/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pontryagin.Torus
public import TauCeti.Topology.Algebra.PontryaginDual
import TauCeti.RepresentationTheory.Compact.Commutative
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity

/-!
# Characters vanishing on a closed subgroup of a compact abelian group

Let `G` be a compact Hausdorff abelian group, such as a torus `(S¹)^ι`. Its continuous characters
`χ : G → S¹` separate its points (`PontryaginDual.exists_apply_ne_one_of_compactSpace`): by the
Peter–Weyl theorem some finite-dimensional continuous representation moves a given `g ≠ 1`, and
such a representation has a basis of weight vectors, one of whose characters moves `g`.

Applied to the quotient `G ⧸ H` by a closed subgroup, which is again a compact Hausdorff abelian
group (even when `G` itself is not Hausdorff), this shows that if `x ∉ H`, some character is
trivial on `H` but not at `x` (`Subgroup.exists_mem_pontryaginAnnihilator_apply_ne_one`).
Equivalently, a closed subgroup is the common kernel of the characters vanishing on it
(`Subgroup.mem_iff_forall_mem_pontryaginAnnihilator_apply_eq_one`), and its annihilator is trivial
only when the subgroup is everything (`Subgroup.pontryaginAnnihilator_eq_bot_iff`).

Every character of the torus `T = (S¹)^ι` is `t ↦ ∏ᵢ tᵢ ^ mᵢ` for an integer weight `m`. So for a
closed subgroup `H` of `T` and `x ∉ H` there is a weight trivial on `H` and not at `x`
(`TauCeti.exists_circleProductCharacter_mem_pontryaginAnnihilator_apply_ne_one`), and a proper
closed subgroup, such as the stabilizer of a point that `T` does not fix, is annihilated by a
nonzero weight (`TauCeti.exists_ne_zero_circleProductCharacter_mem_pontryaginAnnihilator`). The
Euler classes of such weights are the ones inverted in the localization theorem of equivariant
cohomology (Atiyah–Bott, §3).

## Main results

* `PontryaginDual.exists_apply_ne_one_of_compactSpace`: the characters of a compact Hausdorff
  abelian group separate its points.
* `Subgroup.exists_mem_pontryaginAnnihilator_apply_ne_one`: the characters separate the points
  outside a closed subgroup from it.
* `Subgroup.mem_iff_forall_mem_pontryaginAnnihilator_apply_eq_one`: a closed subgroup is the
  common kernel of its annihilator.
* `Subgroup.pontryaginAnnihilator_eq_bot_iff`: only the whole group has trivial annihilator.
* `TauCeti.exists_circleProductCharacter_mem_pontryaginAnnihilator_apply_ne_one`,
  `TauCeti.exists_ne_zero_circleProductCharacter_mem_pontryaginAnnihilator`: the same statements
  for integer weights on the torus `(S¹)^ι`.

## References

* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), §2.1 (annihilators).
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016), Chapter 4.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984),
  §3 (the weights annihilating the stabilizers in the localization theorem).
-/

public section

noncomputable section

namespace PontryaginDual

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T1Space G]

/-- **Characters separate the points of a compact abelian group.** Every `g ≠ 1` of a compact
Hausdorff abelian group is moved by some continuous character `χ : G → S¹`. -/
theorem exists_apply_ne_one_of_compactSpace {g : G} (hg : g ≠ 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  -- Peter–Weyl: a finite-dimensional continuous representation `π` has `π g ≠ π 1`.
  obtain ⟨n, π, hπ, hne⟩ := TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℂ) g 1 hg
  -- It has a basis of weight vectors; if every character fixed `g`, so would `π`.
  obtain ⟨b, χ, hχ⟩ := Representation.exists_basis_apply_eq_smul_of_continuous π.toRepresentation
    fun f v ↦ (LinearMap.continuous_of_finiteDimensional f).comp (hπ.clm_apply continuous_const)
  by_contra! h
  refine hne (ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_))
  simpa [h, ContRepresentation.toMonoidHom_apply] using hχ g j

end PontryaginDual

namespace Subgroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Characters separate a closed subgroup from the points outside it.** For every closed
subgroup `H` of a compact abelian group `G` and every `x ∉ H`, some continuous character is
trivial on `H` but not at `x`. No separation axiom on `G` is needed: `G ⧸ H` is Hausdorff because
`H` is closed. -/
theorem exists_mem_pontryaginAnnihilator_apply_ne_one {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {x : G} (hx : x ∉ H) :
    ∃ χ ∈ H.pontryaginAnnihilator, χ x ≠ 1 := by
  -- The quotient `G ⧸ H` is again a compact Hausdorff abelian group, in which `x` is not `1`.
  have : T1Space (G ⧸ H) := QuotientGroup.t1Space_iff.mpr hH
  obtain ⟨ψ, hψ⟩ := PontryaginDual.exists_apply_ne_one_of_compactSpace (g := (x : G ⧸ H))
    (by rwa [Ne, QuotientGroup.eq_one_iff])
  -- Pull back a character of `G ⧸ H` moving `x` to `G`.
  refine ⟨PontryaginDual.map (quotientMkContinuousMonoidHom H) ψ,
    mem_pontryaginAnnihilator.mpr fun h hh ↦ ?_, by simpa [quotientMkContinuousMonoidHom_apply]⟩
  simp [quotientMkContinuousMonoidHom_apply, (QuotientGroup.eq_one_iff h).mpr hh]

/-- **A closed subgroup is the common kernel of its annihilator.** An element `x` of a compact
abelian group lies in a closed subgroup `H` exactly when every continuous character trivial on `H`
is trivial at `x`. -/
theorem mem_iff_forall_mem_pontryaginAnnihilator_apply_eq_one {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {x : G} :
    x ∈ H ↔ ∀ χ ∈ H.pontryaginAnnihilator, χ x = 1 := by
  refine ⟨fun hx χ hχ ↦ mem_pontryaginAnnihilator.mp hχ x hx, fun h ↦ ?_⟩
  by_contra hx
  obtain ⟨χ, hχ, hχx⟩ := exists_mem_pontryaginAnnihilator_apply_ne_one hH hx
  exact hχx (h χ hχ)

/-- **Only the whole group has trivial annihilator.** A closed subgroup of a compact abelian group
is annihilated by a nontrivial continuous character exactly when it is proper. -/
theorem pontryaginAnnihilator_eq_bot_iff {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    H.pontryaginAnnihilator = ⊥ ↔ H = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_iff_forall_mem_pontryaginAnnihilator_apply_eq_one hH]
    intro χ hχ
    rw [h, mem_bot] at hχ
    simp [hχ]
  · rw [eq_bot_iff]
    intro χ hχ
    rw [mem_bot]
    exact PontryaginDual.ext fun x ↦ by
      simpa using mem_pontryaginAnnihilator.mp hχ x (h ▸ mem_top x)

end Subgroup

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Weights separate a closed subgroup of a torus from the points outside it.** For a closed
subgroup `H` of `(S¹)^ι` and `z ∉ H`, some integer weight `m` has `∏ᵢ hᵢ ^ mᵢ = 1` for every
`h ∈ H` but `∏ᵢ zᵢ ^ mᵢ ≠ 1`. -/
theorem exists_circleProductCharacter_mem_pontryaginAnnihilator_apply_ne_one
    {H : Subgroup (ι → Circle)} (hH : IsClosed (H : Set (ι → Circle))) {z : ι → Circle}
    (hz : z ∉ H) :
    ∃ m : ι → ℤ, circleProductCharacter m ∈ H.pontryaginAnnihilator ∧
      circleProductCharacter m z ≠ 1 := by
  obtain ⟨χ, hχ, hχz⟩ := H.exists_mem_pontryaginAnnihilator_apply_ne_one hH hz
  obtain ⟨m, rfl⟩ := circleProductCharacter_surjective χ
  exact ⟨m, hχ, hχz⟩

/-- **A proper closed subgroup of a torus is annihilated by a nonzero weight.** For a closed
subgroup `H ≠ ⊤` of `(S¹)^ι`, for instance the stabilizer of a point that the torus does not fix,
some nonzero integer weight `m` has `∏ᵢ hᵢ ^ mᵢ = 1` for every `h ∈ H`. -/
theorem exists_ne_zero_circleProductCharacter_mem_pontryaginAnnihilator
    {H : Subgroup (ι → Circle)} (hH : IsClosed (H : Set (ι → Circle))) (hHtop : H ≠ ⊤) :
    ∃ m : ι → ℤ, m ≠ 0 ∧ circleProductCharacter m ∈ H.pontryaginAnnihilator := by
  obtain ⟨z, hz⟩ := SetLike.exists_notMem_of_ne_top H hHtop
  obtain ⟨m, hm, hmz⟩ := exists_circleProductCharacter_mem_pontryaginAnnihilator_apply_ne_one hH hz
  refine ⟨m, ?_, hm⟩
  rintro rfl
  simp at hmz

end TauCeti
