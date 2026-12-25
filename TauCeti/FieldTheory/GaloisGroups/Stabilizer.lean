/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.GaloisGroups.Orbits

/-!
# Point stabilizers of the Galois action on the roots

Let `p` be a polynomial over a field `F` and let `L = p.SplittingField`. The Galois group
`Polynomial.Gal p` acts on `p.rootSet L`, and this file identifies the stabilizer of a root `x`
with a relative Galois group: it is the subgroup of `p.Gal` fixing the simple extension `F⟮x⟯`
pointwise. The fixed-field and endpoint readings of the action against the Galois correspondence
go through that identification.

The identification itself needs no hypothesis on `p`. Recovering the fixed field and the two
ends of the Galois correspondence needs `IsGalois F L`. The index, however, is an
orbit-stabilizer calculation: it only needs the minimal polynomial of the chosen root to be
separable, and for irreducible `p` this follows from `p.Separable`.

## Main results

* `TauCeti.stabilizer_eq_fixingSubgroup_adjoin_simple`: the stabilizer of a root is the fixing
  subgroup of the field the root generates.
* `TauCeti.isGaloisGroup_stabilizer`: when the splitting field is Galois, the stabilizer of a
  root is a Galois group for the splitting field over the field the root generates.
* `TauCeti.isPretransitive_rootSet_of_irreducible`: in a normal extension the Galois group acts
  transitively on the roots of an irreducible polynomial.
* `TauCeti.index_stabilizer_eq_natDegree_minpoly`,
  `TauCeti.index_stabilizer_eq_natDegree`: the index of the stabilizer is the degree of the
  minimal polynomial of the root, so for irreducible separable `p` it is `p.natDegree`.
* `TauCeti.stabilizer_eq_bot_iff_adjoin_simple_eq_top`,
  `TauCeti.stabilizer_eq_top_iff_adjoin_simple_eq_bot`: the two ends of the correspondence, a
  root that generates the whole splitting field and a root that lies in the base field.
* `TauCeti.coe_rootSet_eq_orbit_of_irreducible`, `TauCeti.rootSetEquivQuotientStabilizer`: for the
  action of `Gal(M/F)` on the roots in a normal extension `M / F` of an irreducible polynomial,
  the roots form one orbit and are identified equivariantly with the cosets of the stabilizer of
  a chosen root `α`, the coset of `ρ` corresponding to the root `ρ • α`.
* `TauCeti.aroots_eq_map_range_pow_of_zpowers_eq_top`: if moreover `Gal(M/F)` consists of the
  powers of `σ` and the polynomial is separable of degree `d`, its roots are
  `α, σ α, …, σ ^ (d - 1) α`, each of multiplicity one.

## Implementation notes

The action used here is Mathlib's `Polynomial.Gal.galActionAux`, the intrinsic action on
`p.rootSet p.SplittingField`, for which `↑(g • x)` is literally `g ↑x`. Mathlib also has
`Polynomial.Gal.galAction` on `p.rootSet E` for a splitting extension `E`, but its instance for
`E = p.SplittingField` is the transport of `galActionAux` along `Polynomial.Gal.rootsEquivRoots`,
which goes through the `Algebra p.SplittingField p.SplittingField` instance built from
`IsSplittingField.lift` rather than through the identity. The two actions are isomorphic but not
the same instance, and only the intrinsic one has stabilizers that the Galois correspondence
reads directly. No `Fact` instance is introduced below, so `galActionAux` is the only candidate
and no ambiguity arises.
-/

public section

namespace TauCeti

open Polynomial IntermediateField MulAction

variable {F : Type*} [Field F] {p : F[X]}

/-! ### The stabilizer of a root -/

/-- **The stabilizer of a root is a relative Galois group.** An automorphism of the splitting
field fixes a root `x` exactly when it fixes the subfield `F⟮x⟯` pointwise, so the point
stabilizer of the root action is the fixing subgroup of that subfield.

No hypothesis on `p` is needed: the statement is about one root and the field it generates, not
about the polynomial. -/
theorem stabilizer_eq_fixingSubgroup_adjoin_simple (x : p.rootSet p.SplittingField) :
    stabilizer p.Gal x = F⟮(x : p.SplittingField)⟯.fixingSubgroup := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, Polynomial.Gal.coe_smul,
    IntermediateField.fixingSubgroup_adjoin_simple]
  exact Iff.rfl

/-- **The stabilizer of a root is the Galois group over the field the root generates.** When the
splitting field is Galois over `F`, the stabilizer of a root `x` is a Galois group for the
splitting field over `F⟮x⟯`.

This is the `IsGaloisGroup` form of `TauCeti.stabilizer_eq_fixingSubgroup_adjoin_simple`; through
`IsGaloisGroup.mulEquivCongr` it identifies the stabilizer with `Gal(p.SplittingField/F⟮x⟯)`. -/
instance isGaloisGroup_stabilizer [IsGalois F p.SplittingField] (x : p.rootSet p.SplittingField) :
    IsGaloisGroup (stabilizer p.Gal x) F⟮(x : p.SplittingField)⟯ p.SplittingField :=
  -- Mathlib's instance `IsGaloisGroup.intermediateField` covers fixing subgroups, but instance
  -- search does not see the stabilizer as one, hence this instance.
  IsGaloisGroup.of_fixedPoints_eq p.Gal F p.SplittingField _ _ <| by
    rw [stabilizer_eq_fixingSubgroup_adjoin_simple]
    -- `IntermediateField.fixedField H` is by definition `FixedPoints.intermediateField H`.
    exact IsGalois.fixedField_fixingSubgroup _

/-! ### The index of a point stabilizer -/

/-- **The index of a point stabilizer is the degree of the minimal polynomial of the point.** The
orbit of `x` consists of all roots of its minimal polynomial in the normal splitting field, and
separability makes their number its degree, so this is orbit-stabilizer applied to
`TauCeti.natCard_orbit_eq_natDegree_minpoly_splittingField`. -/
theorem index_stabilizer_eq_natDegree_minpoly (x : p.rootSet p.SplittingField)
    (hsep : (minpoly F (x : p.SplittingField)).Separable) :
    (stabilizer p.Gal x).index = (minpoly F (x : p.SplittingField)).natDegree := by
  rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq,
    natCard_orbit_eq_natDegree_minpoly_splittingField x hsep]

/-- **For an irreducible separable polynomial every point stabilizer has index the degree.** This
is the form the permutation representation uses: a transitive subgroup of degree `n` has point
stabilizers of index `n`.

Separability cannot be dropped: an inseparable irreducible polynomial has fewer roots than its
degree. -/
theorem index_stabilizer_eq_natDegree (hp : Irreducible p) (hsep : p.Separable)
    (x : p.rootSet p.SplittingField) : (stabilizer p.Gal x).index = p.natDegree := by
  have := Gal.galActionAux_isPretransitive hp
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hsep (IsSplittingField.splits p.SplittingField p)]

/-! ### The two ends of the correspondence -/

/-- **A root with trivial stabilizer is a primitive element**, and conversely. Together with
`TauCeti.stabilizer_eq_top_iff_adjoin_simple_eq_bot` this pins the orientation of the
correspondence: the stabilizer shrinks as the field the root generates grows. -/
theorem stabilizer_eq_bot_iff_adjoin_simple_eq_top [IsGalois F p.SplittingField]
    (x : p.rootSet p.SplittingField) :
    stabilizer p.Gal x = ⊥ ↔ F⟮(x : p.SplittingField)⟯ = ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [stabilizer_eq_fixingSubgroup_adjoin_simple,
      IntermediateField.fixingSubgroup_adjoin_simple] at h
    rw [← IntermediateField.fixedField_stabilizer_eq_adjoin_simple (x : p.SplittingField), h]
    exact IntermediateField.fixedField_bot
  · rw [stabilizer_eq_fixingSubgroup_adjoin_simple, h]
    exact IntermediateField.fixingSubgroup_top

/-- **A root fixed by the whole Galois group lies in the base field**, and conversely. The
splitting field being Galois over `F` is what makes the fixed field of the whole group `F`
itself; over an inseparable extension a root outside `F` can be fixed by every automorphism. -/
theorem stabilizer_eq_top_iff_adjoin_simple_eq_bot [IsGalois F p.SplittingField]
    (x : p.rootSet p.SplittingField) :
    stabilizer p.Gal x = ⊤ ↔ F⟮(x : p.SplittingField)⟯ = ⊥ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [stabilizer_eq_fixingSubgroup_adjoin_simple,
      IntermediateField.fixingSubgroup_adjoin_simple] at h
    rw [← IntermediateField.fixedField_stabilizer_eq_adjoin_simple (x : p.SplittingField), h]
    exact IsGalois.fixedField_top
  · rw [stabilizer_eq_fixingSubgroup_adjoin_simple, h]
    exact IntermediateField.fixingSubgroup_bot

/-! ### The roots of an irreducible polynomial in a normal extension -/

section Normal

variable {M : Type*} [Field M] [Algebra F M] [Normal F M]

/-- In a normal extension `M / F`, the roots in `M` of an irreducible polynomial over `F` form one
orbit of `Gal(M/F)`: the orbit of any of them. -/
theorem coe_rootSet_eq_orbit_of_irreducible {q : F[X]} (hq : Irreducible q) {α : M}
    (hα : α ∈ q.rootSet M) : (q.rootSet M : Set M) = orbit (M ≃ₐ[F] M) α := by
  ext β
  constructor
  · intro hβ
    rw [← Normal.minpoly_eq_iff_mem_orbit, ← minpoly.eq_of_irreducible hq (mem_rootSet.mp hβ).2,
      ← minpoly.eq_of_irreducible hq (mem_rootSet.mp hα).2]
  · rintro ⟨τ, rfl⟩
    exact smul_mem_rootSet τ hα

/-- In a normal extension `M / F`, `Gal(M/F)` acts transitively on the roots in `M` of an
irreducible polynomial over `F`. -/
theorem isPretransitive_rootSet_of_irreducible {q : F[X]} (hq : Irreducible q) :
    IsPretransitive (M ≃ₐ[F] M) (q.rootSet M) where
  exists_smul_eq x y := by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp
      ((Set.ext_iff.mp (coe_rootSet_eq_orbit_of_irreducible hq x.property) y).mp y.property)
    exact ⟨g, Subtype.ext hg⟩

/-- The roots in a normal extension `M / F` of an irreducible polynomial over `F`, as the cosets
of the stabilizer in `Gal(M/F)` of a chosen root. This is
`MulAction.orbitEquivQuotientStabilizer` under the root-orbit identification. -/
noncomputable def rootSetEquivQuotientStabilizer {q : F[X]} (hq : Irreducible q) {α : M}
    (hα : α ∈ q.rootSet M) : q.rootSet M ≃ (M ≃ₐ[F] M) ⧸ stabilizer (M ≃ₐ[F] M) α :=
  (Set.equivOfEq (coe_rootSet_eq_orbit_of_irreducible hq hα)).trans
    (orbitEquivQuotientStabilizer (M ≃ₐ[F] M) α)

/-- The coset of `ρ` corresponds to the root `ρ • α`. -/
@[simp]
theorem coe_rootSetEquivQuotientStabilizer_symm_apply_mk {q : F[X]} (hq : Irreducible q) {α : M}
    (hα : α ∈ q.rootSet M) (ρ : M ≃ₐ[F] M) :
    (((rootSetEquivQuotientStabilizer hq hα).symm
      (ρ : (M ≃ₐ[F] M) ⧸ stabilizer (M ≃ₐ[F] M) α) : q.rootSet M) : M) = ρ • α := by
  simp only [rootSetEquivQuotientStabilizer, Equiv.symm_trans_apply,
    Set.equivOfEq_symm_apply, orbitEquivQuotientStabilizer_symm_apply]

/-- The root `ρ α` corresponds to the coset of `ρ`. -/
@[simp]
theorem rootSetEquivQuotientStabilizer_apply_mk {q : F[X]} (hq : Irreducible q) {α : M}
    (hα : α ∈ q.rootSet M) (ρ : M ≃ₐ[F] M) (h : ρ α ∈ q.rootSet M) :
    rootSetEquivQuotientStabilizer hq hα ⟨ρ α, h⟩ =
      (ρ : (M ≃ₐ[F] M) ⧸ stabilizer (M ≃ₐ[F] M) α) := by
  apply (rootSetEquivQuotientStabilizer hq hα).symm.injective
  apply Subtype.ext
  simp only [Equiv.symm_apply_apply, coe_rootSetEquivQuotientStabilizer_symm_apply_mk,
    AlgEquiv.smul_def]

/-- The identification of the roots with the cosets of a stabilizer is equivariant. -/
@[simp]
theorem rootSetEquivQuotientStabilizer_smul {q : F[X]} (hq : Irreducible q) {α : M}
    (hα : α ∈ q.rootSet M) (g : M ≃ₐ[F] M) (x : q.rootSet M) :
    rootSetEquivQuotientStabilizer hq hα (g • x) = g • rootSetEquivQuotientStabilizer hq hα x := by
  obtain ⟨c, rfl⟩ := (rootSetEquivQuotientStabilizer hq hα).symm.surjective x
  induction c using QuotientGroup.induction_on with
  | H ρ =>
    apply (rootSetEquivQuotientStabilizer hq hα).symm.injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, rootSet.coe_smul,
      MulAction.Quotient.smul_mk, coe_rootSetEquivQuotientStabilizer_symm_apply_mk, smul_eq_mul,
      mul_smul]

/-- **The roots of an irreducible polynomial form one cycle.** If the automorphism group of a
normal extension `M / F` consists of the powers of `σ`, and `α ∈ M` is a root of a separable
irreducible polynomial `q` over `F`, then the roots of `q` in `M`, each of multiplicity one, are
`σ ^ j α` for `0 ≤ j < q.natDegree`. -/
theorem aroots_eq_map_range_pow_of_zpowers_eq_top {q : F[X]} (hq : Irreducible q)
    (hsep : q.Separable) {σ : M ≃ₐ[F] M} (hσ : Subgroup.zpowers σ = ⊤) {α : M}
    (hα : aeval α q = 0) :
    q.aroots M = (Multiset.range q.natDegree).map fun j ↦ (σ ^ j) α := by
  have hα' : α ∈ q.rootSet M := mem_rootSet.mpr ⟨hq.ne_zero, hα⟩
  have hsplits : (q.map (algebraMap F M)).Splits :=
    (Normal.splits ‹_› α).of_dvd
      (Polynomial.map_ne_zero (minpoly.ne_zero (Normal.isIntegral ‹_› α)))
      (Polynomial.map_dvd _ ⟨_, (minpoly.eq_of_irreducible hq hα).symm⟩)
  -- The orbit of `α` under the powers of `σ` is the root set, so its size is `q.natDegree`.
  have horbit : orbit (Subgroup.zpowers σ) α = q.rootSet M := by
    rw [coe_rootSet_eq_orbit_of_irreducible hq hα', hσ]
    ext β
    simp [mem_orbit_iff, Subgroup.smul_def]
  have hperiod : period σ α = q.natDegree := by
    have : Fintype (orbit (Subgroup.zpowers σ) α) :=
      ((q.rootSet M).toFinite.subset horbit.subset).fintype
    rw [period_eq_minimalPeriod, minimalPeriod_eq_card, ← Nat.card_eq_fintype_card, horbit,
      Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep hsplits]
  have hnodup : ((Multiset.range q.natDegree).map fun j ↦ (σ ^ j) α).Nodup := by
    refine (Multiset.nodup_range _).map_on fun i hi j hj h ↦ ?_
    rw [Multiset.mem_range, ← hperiod, period_eq_minimalPeriod] at hi hj
    refine Function.iterate_injOn_Iio_minimalPeriod hi hj ?_
    simpa [smul_iterate_apply] using h
  refine (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).mpr fun β hβ ↦ ?_) ?_).symm
  · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hβ
    exact mem_aroots.mpr (mem_rootSet.mp (smul_mem_rootSet (σ ^ j) hα'))
  · simpa using card_roots' (q.map (algebraMap F M))

end Normal

end TauCeti
