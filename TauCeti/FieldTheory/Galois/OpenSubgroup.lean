/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.SeparatedMap
public import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.ClosedSubgroup
import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.Topology.Algebra.Group.Covering

/-!
# Fixed fields of open subgroups

Let `M / K` be a field extension, possibly transcendental. A subgroup of `Gal(M/K)` that is open for
the Krull topology contains the automorphisms fixing some finite extension of `K` in `M`. Hence it
has finite index and is the fixing subgroup of its fixed field.

If moreover `K` is the fixed field of `Gal(M/K)`, that is `IsGaloisGroup Gal(M/K) K M`, the fixed
field of an open subgroup is finite over `K`, of degree the index. This hypothesis holds if `M / K`
is Galois, and also if `M` is algebraically closed and `K` is perfect, as for `ℂ / ℚ`; see
`TauCeti.IsAlgClosed.isGaloisGroup`. So if the automorphisms of `ℂ` preserving an object form an
open subgroup, the fixed field of that subgroup is a number field. This says nothing about whether
the object descends to it.

A continuous homomorphism from `Gal(M/K)` to the target of a homomorphism that is a local
homeomorphism, for instance of a covering homomorphism, lifts after a finite extension of `K`, and
two such lifts agree after a further finite extension.

## Main results

* `krullTopology.instNonarchimedeanGroup`: the open subgroups of `Gal(M/K)` form a basis of
  neighbourhoods of `1`.
* `IntermediateField.fixingSubgroup_fixedField_of_isOpen`: an open subgroup is recovered from its
  fixed field.
* `IntermediateField.fixedField_le_iff_fixingSubgroup_le_of_isOpen`: the intermediate fields
  containing the fixed field of an open subgroup.
* `IntermediateField.finrank_fixedField_of_isOpen` and
  `IntermediateField.finrank_fixedField_stabilizer_of_isOpen`: the degree of the fixed field is the
  index, or the orbit size for a stabilizer.
* `IntermediateField.finiteDimensional_fixedField_of_isOpen`: the fixed field is finite over `K`.
* `IntermediateField.finrank_fixedField_ker_of_isOpen` and
  `IntermediateField.finrank_fixedField_ker_eq_prime`: the field cut out by a character with open
  kernel has degree the order of its image, so `p` for a nontrivial character of exponent `p` into
  a group with exactly `p` elements killed by `p`.
* `IsLocalHomeomorph.exists_intermediateField_lift`: a continuous homomorphism from `Gal(M/K)` lifts
  through a local homeomorphism after a finite extension.
* `IsLocallyInjective.exists_intermediateField_lift_eq`: two lifts through a locally injective map
  agree after a finite extension.

## Provenance

`IntermediateField.finrank_fixedField_ker_of_isOpen` and
`IntermediateField.finrank_fixedField_ker_eq_prime` generalise the private `finrank_stepField` in
`grh/src/Lib/ClassField/Grunwald.lean` of https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), through
leanprover-community/riemann-hypothesis at `bc0e48a9c6`.
-/

public section

/-- The Galois group of any field extension is a nonarchimedean group for the Krull topology: the
fixing subgroups of the finite subextensions are open and form a basis of neighbourhoods of `1`. -/
instance krullTopology.instNonarchimedeanGroup (K M : Type*) [Field K] [Field M] [Algebra K M] :
    NonarchimedeanGroup Gal(M/K) where
  is_nonarchimedean U hU :=
    have ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K M U).mp hU
    ⟨⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩, hE⟩

section Lift

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **Lifting after a finite extension.** Let `p` be a homomorphism that is a local homeomorphism,
and `σ` a continuous homomorphism from `Gal(M/K)` to its target. Then the restriction of `σ` to
`Gal(M/E)`, for some finite extension `E` of `K` in `M`, lifts through `p` to a continuous
homomorphism. -/
theorem IsLocalHomeomorph.exists_intermediateField_lift {G Q : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [Group Q] [TopologicalSpace Q] {p : G →* Q}
    (hp : IsLocalHomeomorph p) (σ : Gal(M/K) →ₜ* Q) :
    ∃ E : IntermediateField K M, FiniteDimensional K E ∧
      ∃ σ' : E.fixingSubgroup →ₜ* G, ∀ γ : E.fixingSubgroup, p (σ' γ) = σ γ := by
  obtain ⟨U, σ', hσ'⟩ := MonoidHom.exists_openSubgroup_lift_of_isLocalHomeomorph hp σ
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K M U).mp U.mem_nhds_one
  exact ⟨E, hE, σ'.comp ⟨Subgroup.inclusion hEU, continuous_inclusion hEU⟩, fun γ ↦ hσ' _⟩

/-- **Uniqueness of lifts after a finite extension.** Let `σ₁'` and `σ₂'` be continuous lifts
through a locally injective map `p` of the restrictions of `σ` to `Gal(M/E₁)` and `Gal(M/E₂)`, for
finite extensions `E₁` and `E₂` of `K` in `M`. Then `σ₁'` and `σ₂'` agree on `Gal(M/E)` for a finite
extension `E` containing `E₁` and `E₂`. -/
theorem IsLocallyInjective.exists_intermediateField_lift_eq {G Q : Type*} [Monoid G]
    [TopologicalSpace G] {p : G → Q} (hp : IsLocallyInjective p) {σ : Gal(M/K) → Q}
    {E₁ E₂ : IntermediateField K M} [FiniteDimensional K E₁] [FiniteDimensional K E₂]
    {σ₁' : E₁.fixingSubgroup →ₜ* G} {σ₂' : E₂.fixingSubgroup →ₜ* G}
    (h₁ : ∀ γ, p (σ₁' γ) = σ γ) (h₂ : ∀ γ, p (σ₂' γ) = σ γ) :
    ∃ E : IntermediateField K M, FiniteDimensional K E ∧ ∃ (hE₁ : E₁ ≤ E) (hE₂ : E₂ ≤ E),
      ∀ γ : E.fixingSubgroup,
        σ₁' (Subgroup.inclusion (E₁.fixingSubgroup_antitone hE₁) γ) =
          σ₂' (Subgroup.inclusion (E₂.fixingSubgroup_antitone hE₂) γ) := by
  let E₀ := E₁ ⊔ E₂
  have hE₁ : E₀.fixingSubgroup ≤ E₁.fixingSubgroup := E₁.fixingSubgroup_antitone le_sup_left
  have hE₂ : E₀.fixingSubgroup ≤ E₂.fixingSubgroup := E₂.fixingSubgroup_antitone le_sup_right
  have hopen : IsOpen {γ : E₀.fixingSubgroup |
      σ₁' (Subgroup.inclusion hE₁ γ) = σ₂' (Subgroup.inclusion hE₂ γ)} :=
    hp.isOpen_eqLocus (σ₁'.continuous_toFun.comp (continuous_inclusion hE₁))
      (σ₂'.continuous_toFun.comp (continuous_inclusion hE₂))
      (funext fun γ ↦ (h₁ (Subgroup.inclusion hE₁ γ)).trans (h₂ (Subgroup.inclusion hE₂ γ)).symm)
  -- the open subset of `Gal(M/E₀)` on which the lifts agree contains some `Gal(M/E₃)`
  obtain ⟨E₃, _, hE₃⟩ := (krullTopology_mem_nhds_one_iff K M _).mp
    ((E₀.fixingSubgroup_isOpen.isOpenMap_subtypeVal _ hopen).mem_nhds ⟨1, by simp, rfl⟩)
  refine ⟨E₀ ⊔ E₃, inferInstance, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    fun γ ↦ ?_⟩
  obtain ⟨δ, hδ, hδγ⟩ := hE₃ (E₃.fixingSubgroup_antitone le_sup_right γ.property)
  obtain rfl : δ = Subgroup.inclusion (E₀.fixingSubgroup_antitone le_sup_left) γ :=
    Subtype.ext hδγ
  exact hδ

end Lift

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M] {H : Subgroup (M ≃ₐ[K] M)}

/-- **An open subgroup is recovered from its fixed field**, for any field extension `M / K`: an
open subgroup contains the automorphisms fixing some finite extension of `K` in `M`. -/
theorem fixingSubgroup_fixedField_of_isOpen (hH : IsOpen (H : Set (M ≃ₐ[K] M))) :
    (fixedField H).fixingSubgroup = H := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K M _).mp (hH.mem_nhds H.one_mem)
  exact fixingSubgroup_fixedField_of_fixingSubgroup_le_of_finiteDimensional E hE

/-- **The fixed field of an open subgroup lies in `E` exactly when the fixers of `E` lie in the
subgroup**, for an intermediate field `E` that is the fixed field of `Gal(M/E)`. Nothing is asked of
`M / K`. -/
theorem fixedField_le_iff_fixingSubgroup_le_of_isOpen (hH : IsOpen (H : Set (M ≃ₐ[K] M)))
    {E : IntermediateField K M} [IsGaloisGroup Gal(M/E) E M] :
    fixedField H ≤ E ↔ E.fixingSubgroup ≤ H :=
  ⟨fun h ↦ (fixingSubgroup_antitone h).trans (fixingSubgroup_fixedField_of_isOpen hH).le,
    fun h ↦ (fixedField_le h).trans (fixedField_fixingSubgroup E).le⟩

variable [IsGaloisGroup Gal(M/K) K M]

/-- **The degree of the fixed field of an open subgroup is its index**, when `K` is the fixed field
of `Gal(M/K)`. The extension `M / K` may be transcendental. -/
theorem finrank_fixedField_of_isOpen (hH : IsOpen (H : Set (M ≃ₐ[K] M))) :
    Module.finrank K (fixedField H) = H.index := by
  -- `fixedField` is by definition `FixedPoints.intermediateField` on subgroups of `Gal(M/K)`.
  have htop : fixedField (⊤ : Subgroup (M ≃ₐ[K] M)) = ⊥ :=
    IsGaloisGroup.fixedPoints_top Gal(M/K) K M
  rw [← relfinrank_bot_left, ← htop,
    relfinrank_fixedField_eq_relIndex le_top (fixingSubgroup_fixedField_of_isOpen hH),
    Subgroup.relIndex_top_right]

/-- **The degree of the field fixed by an open point stabilizer is the size of the orbit**, for
an action of `Gal(M/K)`, when `K` is the fixed field of `Gal(M/K)`. -/
theorem finrank_fixedField_stabilizer_of_isOpen {X : Type*} [MulAction (M ≃ₐ[K] M) X] {x : X}
    (hx : IsOpen (MulAction.stabilizer (M ≃ₐ[K] M) x : Set (M ≃ₐ[K] M))) :
    Module.finrank K (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)) =
      Nat.card (MulAction.orbit (M ≃ₐ[K] M) x) := by
  rw [finrank_fixedField_of_isOpen hx, MulAction.index_stabilizer, Nat.card_coe_set_eq]

/-- **The fixed field of an open subgroup is finite** over the base `K`, when `K` is the fixed field
of `Gal(M/K)`: its degree is the index of the subgroup, which is finite. The extension `M / K` may
be transcendental. -/
theorem finiteDimensional_fixedField_of_isOpen (hH : IsOpen (H : Set (M ≃ₐ[K] M))) :
    FiniteDimensional K (fixedField H) := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K M _).mp (hH.mem_nhds H.one_mem)
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le hE
  apply Module.finite_of_finrank_pos
  rw [finrank_fixedField_of_isOpen hH]
  exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- **The degree of the field cut out by a character with open kernel** is the order of its image,
when `K` is the fixed field of `Gal(M/K)`. The extension `M / K` may be transcendental. -/
theorem finrank_fixedField_ker_of_isOpen {C : Type*} [Group C]
    {ψ : (M ≃ₐ[K] M) →* C} (hψ : IsOpen (ψ.ker : Set (M ≃ₐ[K] M))) :
    Module.finrank K (fixedField ψ.ker) = Nat.card ψ.range := by
  rw [finrank_fixedField_of_isOpen hψ, Subgroup.index_ker]

/-- **The field cut out by a character of prime exponent has prime degree.** Let `p` be a prime
and `ψ ≠ 1` a character of `Gal(M/K)` with open kernel, where `K` is the fixed field of `Gal(M/K)`.
Suppose that `ψ^p = 1` and that `ψ` has values in a commutative group `C` with exactly `p` elements
killed by `p`, such as `ℂˣ`. Then the field fixed by the kernel of `ψ` has degree `p` over `K`. -/
theorem finrank_fixedField_ker_eq_prime {C : Type*} [CommGroup C] {p : ℕ}
    (hp : p.Prime) (hC : Nat.card (powMonoidHom p : C →* C).ker = p) {ψ : (M ≃ₐ[K] M) →* C}
    (hψ : IsOpen (ψ.ker : Set (M ≃ₐ[K] M))) (hψp : ∀ g, ψ g ^ p = 1) (hψ1 : ψ ≠ 1) :
    Module.finrank K (fixedField ψ.ker) = p := by
  rw [finrank_fixedField_ker_of_isOpen hψ]
  -- The image is a subgroup of the `p` elements killed by `p`, and it is not trivial.
  have hle : ψ.range ≤ (powMonoidHom p : C →* C).ker := by
    rintro _ ⟨g, rfl⟩
    exact hψp g
  refine ((Nat.dvd_prime hp).mp (hC ▸ Subgroup.card_dvd_of_le hle)).resolve_left fun h ↦ hψ1 ?_
  rwa [Subgroup.card_eq_one, MonoidHom.range_eq_bot_iff] at h

end IntermediateField
