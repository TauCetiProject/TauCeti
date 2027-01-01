/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.FieldTheory.Fixed
public import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.ClosedSubgroup
import TauCeti.FieldTheory.Galois.FiniteIndex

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

For a Galois extension `M / K` and an open normal subgroup `U` of `Gal(M/K)`, the fixed field of
`U` is finite Galois over `K` with group the finite quotient `Gal(M/K) ⧸ U`.

## Main results

* `IntermediateField.fixingSubgroup_fixedField_of_isOpen`: an open subgroup is recovered from its
  fixed field.
* `IntermediateField.fixedField_le_iff_fixingSubgroup_le_of_isOpen`: the intermediate fields
  containing the fixed field of an open subgroup.
* `IntermediateField.finrank_fixedField_of_isOpen` and
  `IntermediateField.finrank_fixedField_stabilizer_of_isOpen`: the degree of the fixed field is the
  index, or the orbit size for a stabilizer.
* `IntermediateField.finiteDimensional_fixedField_of_isOpen`: the fixed field is finite over `K`.
* `IntermediateField.exists_isGalois_fixedField_of_isOpen`: for `M / K` Galois, the fixed field of
  an open normal subgroup is finite Galois over `K`, and the subgroup is the kernel of restriction
  to it.
* `IntermediateField.finrank_fixedField_ker_of_isOpen` and
  `IntermediateField.finrank_fixedField_ker_eq_prime`: the field cut out by a character with open
  kernel has degree the order of its image, so `p` for a nontrivial character of exponent `p` into
  a group with exactly `p` elements killed by `p`.
* `OpenNormalSubgroup.faithfulSMul_quotient_fixedPointsSubfield`: the quotient by an open normal
  subgroup acts faithfully on its fixed field, for any field extension.
* `InfiniteGalois.quotientOpenNormalSubgroupEquiv`: for `M / K` Galois, the quotient by an open
  normal subgroup is the Galois group of its fixed field.

## Provenance

`IntermediateField.finrank_fixedField_ker_of_isOpen` and
`IntermediateField.finrank_fixedField_ker_eq_prime` generalise the private `finrank_stepField` in
`grh/src/Lib/ClassField/Grunwald.lean` of https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), through
leanprover-community/riemann-hypothesis at `bc0e48a9c6`.
-/

public section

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

omit [IsGaloisGroup Gal(M/K) K M] in
/-- **The finite Galois extension cut out by an open normal subgroup** `H` of `Gal(M/K)`, for a
Galois extension `M / K`: the fixed field of `H` is finite Galois over `K`, and `H` is the kernel of
restriction to it. For `H` the kernel of a homomorphism `φ` with open kernel, this is the finite
Galois extension through whose Galois group `φ` factors. -/
theorem exists_isGalois_fixedField_of_isOpen [IsGalois K M] (hN : H.Normal)
    (hH : IsOpen (H : Set (M ≃ₐ[K] M))) :
    ∃ _ : IsGalois K (fixedField H), FiniteDimensional K (fixedField H) ∧
      (AlgEquiv.restrictNormalHom (fixedField H)).ker = H :=
  ⟨IsGalois.of_fixedField_normal_subgroup (hn := hN) H, finiteDimensional_fixedField_of_isOpen hH,
    (restrictNormalHom_ker _).trans (fixingSubgroup_fixedField_of_isOpen hH)⟩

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

namespace OpenNormalSubgroup

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **The quotient of `Gal(L/K)` by an open normal subgroup `U` acts faithfully on the fixed field
of `U`.** An automorphism fixing `L^U` pointwise lies in `U`: an open subgroup is the fixing
subgroup of its fixed field. No assumption is made on the extension `L/K`. -/
instance faithfulSMul_quotient_fixedPointsSubfield (U : OpenNormalSubgroup Gal(L/K)) :
    FaithfulSMul (Gal(L/K) ⧸ U.toSubgroup) (FixedPoints.subfield U.toSubgroup L) where
  eq_of_smul_eq_smul {q₁ q₂} h := by
    induction q₁ using QuotientGroup.induction_on with | H σ₁ =>
    induction q₂ using QuotientGroup.induction_on with | H σ₂ =>
    rw [QuotientGroup.eq]
    refine (IntermediateField.fixingSubgroup_fixedField_of_isOpen U.isOpen).le
      ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_)
    -- Membership in `FixedPoints.subfield` is by definition the condition `∀ u, u • x = x`.
    have hx' : x ∈ FixedPoints.subfield U.toSubgroup L := fun u ↦ by
      rw [Subgroup.smul_def, AlgEquiv.smul_def]
      exact (IntermediateField.mem_fixedField_iff _ _).1 hx u u.property
    have h₁₂ : σ₁ x = σ₂ x := by
      simpa using congrArg Subtype.val (h ⟨x, hx'⟩)
    rw [AlgEquiv.mul_apply, ← h₁₂, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

end OpenNormalSubgroup

namespace InfiniteGalois

variable {K M : Type*} [Field K] [Field M] [Algebra K M] [IsGalois K M]

/-- **The Galois group of the fixed field of an open normal subgroup** `U` of `Gal(M/K)`, for a
Galois extension `M / K`, is the finite quotient `Gal(M/K) ⧸ U`. This is
`InfiniteGalois.normalAutEquivQuotient` for `U`, which is closed since it is open. -/
noncomputable def quotientOpenNormalSubgroupEquiv (U : OpenNormalSubgroup Gal(M/K)) :
    Gal(M/K) ⧸ U.toSubgroup ≃* Gal(IntermediateField.fixedField U.toSubgroup/K) :=
  normalAutEquivQuotient ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩

/-- The class of `σ` in `Gal(M/K) ⧸ U` is sent to the restriction of `σ` to the fixed field
of `U`. -/
theorem quotientOpenNormalSubgroupEquiv_apply (U : OpenNormalSubgroup Gal(M/K))
    (σ : Gal(M/K)) :
    quotientOpenNormalSubgroupEquiv U σ =
      AlgEquiv.restrictNormalHom (IntermediateField.fixedField U.toSubgroup) σ :=
  normalAutEquivQuotient_apply _ σ

/-- The class of `σ` in `Gal(M/K) ⧸ U` acts on the fixed field of `U` as `σ` does. -/
@[simp]
theorem coe_quotientOpenNormalSubgroupEquiv_apply (U : OpenNormalSubgroup Gal(M/K))
    (σ : Gal(M/K)) (x : IntermediateField.fixedField U.toSubgroup) :
    ((quotientOpenNormalSubgroupEquiv U σ x : IntermediateField.fixedField U.toSubgroup) : M) =
      σ x := by
  rw [quotientOpenNormalSubgroupEquiv_apply]
  exact AlgEquiv.restrictNormal_commutes σ _ x

end InfiniteGalois
