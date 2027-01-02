/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.FieldTheory.Normal.Embeddings
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Fixed fields and fixing subgroups

Complements to Mathlib's Galois correspondence: its interaction with the complete-lattice
operations, when a fixed field and an intermediate field generate the whole extension, when the
correspondence survives dropping finiteness of `M / K` for a finite subgroup, and what the
correspondence gives for a cyclic subgroup.

Taking fixed fields always sends joins of automorphism subgroups to intersections of intermediate
fields. For two finite subgroups it also sends their intersection to the compositum of their
fixed fields, with no hypothesis on the ambient extension. The indexed intersection law is stated
for finite Galois extensions, including the empty family. Both binary and indexed forms are recorded
so that finite generating families and arbitrary families can use these lattice laws without
manually passing through the order dual in the Galois correspondence.

For a finite subgroup `H ≤ Gal(M/K)` and an intermediate field `E`, the fixed field of `H` and
`E` generate `M` exactly when `H` meets the fixers of `E` trivially.
With no hypothesis on `M / K`, the fixers of an arbitrary join of intermediate fields are the
automorphisms fixing each of them.

The correspondence is equivariant for conjugation: the fixed field of a conjugate subgroup is the
image of the fixed field under the conjugating automorphism. Hence, over a normal extension, a
normal subgroup fixes a normal subextension.

The correspondence between subgroups and their fixed fields also holds with no hypothesis on
`M / K` at all, provided the subgroup is finite: Artin's theorem makes `M` finite Galois over the
fixed field of a finite `H`, and the fixers of that field are then exactly `H`. This is how a
subgroup of the automorphism group of an infinite extension is recovered from the field it cuts
out; the fixing subgroup of a subfield over which `M` is finite is finite for the same reason.

The last results specialise the correspondence to a *cyclic* subgroup: the field fixed by a finite
cyclic group of automorphisms has `M` cyclic over it, and for `⟨σ⟩` there is a named automorphism
over the fixed field — `AlgEquiv.toFixedFieldAlgEquiv σ` acts on `M` as `σ` does, and generates
once `⟨σ⟩` is finite.

Neither `M / K` Galois nor `M / K` finite is needed, and neither is faithfulness of the action:
`FixedPoints.toAlgAut_surjective` asks only that the group be finite, and cyclicity passes along
its surjection. The fixed-point subfield it produces is the one underlying
`IntermediateField.fixedField`. Finiteness of the group alone also makes `M` algebraic over any
`K` over which the fixed field is purely inseparable.

A simple extension `K⟮x⟯` is fixed pointwise by exactly those automorphisms that fix `x`, so
its fixing subgroup is the stabilizer of `x`; this too needs no hypothesis on `M / K` at all.

Two facts hold for every intermediate field `E` algebraic over `K`, with no separability anywhere
and nothing asked of `M / K`: its fixing subgroup is closed in the Krull topology, being the
intersection over the finite simple subextensions of their open fixing subgroups; and it is
unchanged by cutting `E` down to its part inside `separableClosure K M`, because every element of
`E` has a `q`-th power iterate there. The second is why a Galois correspondence over an
inseparable extension can only be indexed by the intermediate fields of the separable closure.
Closedness of fixing subgroups also means that a subgroup and its closure
cut out the same field, so over a Galois `M / K` the fixers of the field fixed by `H` are exactly
the closure of `H`.

## Main results

* `FixedPoints.mem_subfield` and `FixedPoints.coe_subfield`: the elements of the fixed subfield of
  an action
* `Subgroup.fixedField_inf` and `Subgroup.fixedField_sup`
* `Subgroup.fixedField_iInf` and `Subgroup.fixedField_iSup`
* `Subgroup.fixedField_sup_eq_top_iff`
* `Subgroup.fixedField_map_conj`
* `IntermediateField.normal_fixedField`: the fixed field of a normal subgroup is normal, over a
  normal extension of any degree
* `IntermediateField.fixingSubgroup_inf`
* `IntermediateField.fixingSubgroup_iSup`
* `IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic`
* `IntermediateField.fixedField_topologicalClosure` and
  `IntermediateField.fixingSubgroup_fixedField_eq_topologicalClosure`: a subgroup and its Krull
  closure have the same fixed field, whose fixers are that closure when `M / K` is Galois
* `IntermediateField.fixingSubgroup_inf_separableClosure`
* `IntermediateField.fixedField_fixingSubgroup`: the correspondence over an intermediate field `E`
  that is the fixed field of `Gal(M/E)`, for instance with `M / E` Galois, without a Galois
  assumption on the original base
* `IntermediateField.le_iff_fixingSubgroup_le`: if `L` is the fixed field of `Gal(M/L)`, then
  `E ≤ L` exactly when every automorphism fixing `L` fixes `E`
* `IntermediateField.exists_fixedField_zpowers_pow_algEquiv`: if `σ ^ r = 1`, the field fixed by
  `σ ^ r` is the whole extension, compatibly with `σ`
* `IntermediateField.fixingSubgroup_eq_top_iff` and `IntermediateField.fixingSubgroup_eq_bot_iff`:
  only `⊥` has fixing subgroup `⊤` when `K` is the fixed field of `Gal(M/K)`, and only `⊤` has
  trivial fixing subgroup among the `E` that are the fixed field of `Gal(M/E)`. Both hold in a
  Galois extension.
* `InfiniteGalois.fixingSubgroup_injective`: in a Galois extension, possibly infinite, an
  intermediate field is determined by its fixing subgroup.
* `IntermediateField.fixingSubgroup_fixedField_of_finite`
* `IntermediateField.finiteDimensional_fixedField` and `IntermediateField.isGalois_fixedField`:
  Artin's theorem on the fixed field of a finite subgroup, with no hypothesis on `M / K`
* `IntermediateField.finiteIndex_fixingSubgroup`: a finite-degree intermediate field has a
  finite-index fixing subgroup
* `IntermediateField.finite_of_finiteDimensional_fixedField`
* `IntermediateField.fixedField_le_iff_fixingSubgroup_le_of_isClosed`: the infinite Galois
  correspondence for a closed subgroup; open subgroups are treated in
  `TauCeti.FieldTheory.Galois.OpenSubgroup`
* `IntermediateField.card_fixingSubgroup_le`
* `IntermediateField.fixingSubgroup_adjoin_simple`, with
  `IntermediateField.mem_fixedField_stabilizer`,
  `IntermediateField.fixedField_stabilizer_eq_adjoin_simple`,
  `IntermediateField.fixedField_iInf_stabilizer_eq_adjoin_range` and
  `IntermediateField.adjoin_eq_top_of_fixedField_stabilizer`: the stabilizer of `x` fixes
  exactly `K⟮x⟯`, in which `x` is a primitive element
* `IntermediateField.mem_fixingSubgroup_restrictScalars_adjoin`, with the special case
  `IntermediateField.mem_fixingSubgroup_restrictScalars_adjoin_simple`: an automorphism fixes
  `E(S)`, for an intermediate field `E`, exactly when it fixes `E` and `S`
* `IntermediateField.inv_mul_mul_mem_fixingSubgroup_restrictScalars_adjoin`, with the special case
  `IntermediateField.inv_mul_mul_mem_fixingSubgroup_restrictScalars_adjoin_simple`: conjugation by
  an automorphism `τ` fixing `E` carries the automorphisms fixing `E(τ S)` to those fixing `E(S)`
* `IntermediateField.apply_eq_apply_of_smul_eq_smul`: automorphisms with the same effect on a
  point of a Galois set agree on the field fixed by its stabilizer
* `IntermediateField.apply_eq_self_of_forall_mem_inf`: inside an extension `Ω / L`, an automorphism
  fixing `E ∩ F` fixes `F`, for `E` finite normal over a smaller base, `F ≤ L(E)` and `Ω / F`
  Galois
* `FixedPoints.isCyclic_algEquiv`
* `Algebra.IsAlgebraic.of_fixedPoints_le_perfectClosure`: a field is algebraic over `K` when the
  fixed field of a finite group acting on it is purely inseparable over `K`
* `AlgEquiv.toFixedFieldAlgEquiv`, with `AlgEquiv.zpowers_toFixedFieldAlgEquiv_eq_top` and
  `AlgEquiv.card_algEquiv_fixedField_zpowers`
* `AlgEquiv.fixedField_zpowers_mul_comm` and `AlgEquiv.restrictScalars_mem_zpowers`: the
  automorphisms over a finite cyclic fixed field commute and restrict to powers of its generator
* `TauCeti.natCard_algEquiv_dvd_finrank`: the automorphism group of a finite extension has order
  dividing the degree, since that order is the degree over the field fixed by all automorphisms
* `IntermediateField.fixedField_stabilizer_smul`: translating a point along an
  `M ≃ₐ[K] M`-action maps its stabilizer's fixed field by the translating automorphism
* `TauCeti.fixedFieldStabilizerSmulEquiv` and `TauCeti.apply_fixedField_stabilizer_out`, with
  `TauCeti.finrank_fixedField_stabilizer_smul` and `TauCeti.finrank_fixedField_stabilizer_out`:
  translating a point conjugates its stabilizer, giving isomorphic fixed fields across an orbit
* `TauCeti.apply_fixedField_stabilizer_smul` and
  `TauCeti.apply_fixedField_stabilizer_out_of_injective`: every `K`-algebra isomorphism invariant
  of intermediate fields is constant along orbits and along equivariant injections
* `TauCeti.zpowers_eq_top_of_range_eq_fixedPoints`: an automorphism with fixed field `K` generates
  `M ≃ₐ[K] M`
* `IntermediateField.eq_top_of_fixedField_eq_bot`, with
  `IntermediateField.finiteDimensional_of_fixedField_eq_bot` and
  `IntermediateField.isGalois_of_fixedField_eq_bot`: a finite subgroup with fixed field `K` is all
  of `M ≃ₐ[K] M`, with no finiteness assumed on `M / K`, which is then finite Galois
* `IntermediateField.restrictScalars_fixedField`: the fixed field of a subgroup of `Gal(M/L)`,
  viewed over a smaller base `K`, is the fixed field of its image under restriction of scalars
-/

public section

open IntermediateField

namespace FixedPoints

variable {G F : Type*} [Monoid G] [Field F] [MulSemiringAction G F]

/-- Membership in the fixed subfield. -/
@[simp]
theorem mem_subfield {x : F} : x ∈ FixedPoints.subfield G F ↔ ∀ g : G, g • x = x :=
  -- `FixedPoints.subfield` is defined as a copy with this underlying set.
  Iff.rfl

/-- The fixed subfield has the fixed points of the action as its underlying set. -/
@[simp, norm_cast]
theorem coe_subfield : (FixedPoints.subfield G F : Set F) = MulAction.fixedPoints G F :=
  (rfl)

end FixedPoints

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- Membership in the fixed field of a cyclic subgroup is fixedness under its generator. -/
-- Not a simp lemma: `mem_fixedField_iff` normalizes the left-hand side first (`simpNF`).
theorem mem_fixedField_zpowers_iff (σ : M ≃ₐ[K] M) (x : M) :
    x ∈ fixedField (Subgroup.zpowers σ) ↔ σ x = x := by
  rw [mem_fixedField_iff, Subgroup.forall_mem_zpowers]
  exact (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g := σ) (a := x))

/-- If `σ ^ r = 1`, the field fixed by `σ ^ r` is isomorphic to the whole extension, and the
isomorphism commutes with `σ`. -/
theorem exists_fixedField_zpowers_pow_algEquiv (σ : M ≃ₐ[K] M) {r : ℕ} (hσ : σ ^ r = 1) :
    ∃ e : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[K] M,
      ∀ x, (e.symm (σ (e x)) : M) = σ x := by
  have htop : fixedField (Subgroup.zpowers (σ ^ r)) = ⊤ := by
    rw [hσ, Subgroup.zpowers_one_eq_bot, fixedField_bot]
  let e := (equivOfEq htop).trans topEquiv
  have he (x) : e x = (x : M) := by simp [e]
  refine ⟨e, fun x ↦ ?_⟩
  rw [← he (e.symm _), AlgEquiv.apply_symm_apply, he]

/-- The Galois connection between fixing subgroups and fixed intermediate fields. -/
theorem fixingSubgroup_fixedField_gc :
    GaloisConnection
      (OrderDual.toDual ∘
        (fixingSubgroup : IntermediateField K M → Subgroup (M ≃ₐ[K] M)))
      ((fixedField : Subgroup (M ≃ₐ[K] M) → IntermediateField K M) ∘
        OrderDual.ofDual) :=
  fun E H ↦ (le_fixedField_iff_le_fixingSubgroup H.ofDual E).symm

/-- An intermediate field `E` is the fixed field of its fixers whenever only the elements of `E` are
fixed by all automorphisms of `M` over `E`. This holds if `M / E` is Galois, and also if `M` is
algebraically closed and `E` is perfect, when `M / E` may be transcendental. No Galois or
algebraicity assumption on the original base is needed. -/
theorem fixedField_fixingSubgroup (E : IntermediateField K M) [IsGaloisGroup Gal(M/E) E M] :
    fixedField E.fixingSubgroup = E := by
  apply le_antisymm
  · intro x hx
    rw [mem_fixedField_iff] at hx
    have hfixed (σ : Gal(M/E)) : σ • x = x := by
      simpa only [AlgEquiv.smul_def, coe_fixingSubgroupEquiv_symm_apply] using
        hx _ (E.fixingSubgroupEquiv.symm σ).property
    obtain ⟨y, rfl⟩ := IsGaloisGroup.isInvariant (G := Gal(M/E)).isInvariant (A := E) x hfixed
    exact y.property
  · exact (le_fixedField_iff_le_fixingSubgroup _ _).mpr le_rfl

/-- **Inclusions of intermediate fields are detected by automorphisms.** If `L` is the fixed field
of `Gal(M/L)`, then `E ≤ L` exactly when every automorphism of `M` over `K` fixing `L` pointwise
also fixes `E` pointwise. This holds if `M / L` is Galois, and also if `M` is algebraically closed
and `L` is perfect, for instance for all subfields of `ℂ`. -/
theorem le_iff_fixingSubgroup_le {E L : IntermediateField K M} [IsGaloisGroup Gal(M/L) L M] :
    E ≤ L ↔ L.fixingSubgroup ≤ E.fixingSubgroup := by
  rw [← le_fixedField_iff_le_fixingSubgroup, fixedField_fixingSubgroup]

/-- If `K` is the fixed field of `Gal(M/K)`, for instance if `M / K` is Galois, an intermediate
field is fixed by every automorphism exactly when it is `⊥`. -/
theorem fixingSubgroup_eq_top_iff [IsGaloisGroup Gal(M/K) K M] {E : IntermediateField K M} :
    E.fixingSubgroup = ⊤ ↔ E = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr ?_, fun h ↦ h ▸ fixingSubgroup_bot⟩
  -- `fixedField` is by definition `FixedPoints.intermediateField` on subgroups of `Gal(M/K)`.
  exact ((le_fixedField_iff_le_fixingSubgroup _ _).mpr h.ge).trans
    (IsGaloisGroup.fixedPoints_top Gal(M/K) K M).le

/-- An intermediate field `E` that is the fixed field of `Gal(M/E)`, for instance with `M / E`
Galois, is fixed by no automorphism other than the identity exactly when it is `⊤`. -/
theorem fixingSubgroup_eq_bot_iff {E : IntermediateField K M} [IsGaloisGroup Gal(M/E) E M] :
    E.fixingSubgroup = ⊥ ↔ E = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fixingSubgroup_top⟩
  rw [← fixedField_fixingSubgroup E, h, fixedField_bot]

/-- **A finite group of automorphisms is the whole fixing subgroup of its fixed field.** Every
`K`-automorphism of `M` that fixes `M ^ H` pointwise already lies in `H`.

Mathlib's `IntermediateField.fixingSubgroup_fixedField` is the same conclusion under
`[FiniteDimensional K M]`, which is the stronger hypothesis: a finite-dimensional `M / K` has a
finite automorphism group, so every subgroup of it is finite. Finiteness of `H` is what an
infinite extension `M / K` can still supply. -/
theorem fixingSubgroup_fixedField_of_finite (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    fixingSubgroup (fixedField H) = H := by
  refine le_antisymm (fun σ hσ ↦ ?_) ((le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl)
  rw [mem_fixingSubgroup_iff] at hσ
  obtain ⟨g, hg⟩ := FixedPoints.toAlgAut_surjective H M
    (AlgEquiv.ofCommutes (e := σ.toRingEquiv) fun x ↦ hσ x x.property)
  have hgσ : (g : M ≃ₐ[K] M) = σ := AlgEquiv.ext fun z ↦ congrArg (fun τ ↦ τ z) hg
  exact hgσ ▸ g.property

/-- **Artin's theorem**: `M` is finite over the field fixed by a finite group of automorphisms.

Mathlib has this for `FixedPoints.subfield H M`; the fixed field of the Galois correspondence is
the same subfield, and this is the instance on that form, with no hypothesis on `M / K`. -/
instance finiteDimensional_fixedField (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    FiniteDimensional (fixedField H) M :=
  have := Fintype.ofFinite H
  inferInstanceAs (FiniteDimensional (FixedPoints.subfield H M) M)

/-- **Artin's theorem**: `M` is Galois over the field fixed by a finite group of automorphisms,
Mathlib's `IsGalois.of_fixed_field` on the fixed field of the Galois correspondence. -/
instance isGalois_fixedField (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    IsGalois (fixedField H) M :=
  IsGalois.of_fixed_field M H

/-- **The fixed field of a closed subgroup lies in `E` exactly when the fixers of `E` lie in the
subgroup**, for a Galois extension `M / K` of any degree. Mathlib's
`IsGalois.fixedField_le_iff_fixingSubgroup_le` is the finite-dimensional case, in which every
subgroup is closed for the Krull topology. -/
theorem fixedField_le_iff_fixingSubgroup_le_of_isClosed [IsGalois K M]
    {H : Subgroup (M ≃ₐ[K] M)} (hH : IsClosed (H : Set (M ≃ₐ[K] M)))
    {E : IntermediateField K M} :
    fixedField H ≤ E ↔ E.fixingSubgroup ≤ H :=
  ⟨fun h ↦ (fixingSubgroup_antitone h).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩).le,
    fun h ↦ (fixedField_le h).trans (InfiniteGalois.fixedField_fixingSubgroup E).le⟩

end IntermediateField

namespace InfiniteGalois

/-- In a Galois extension `E/F`, possibly infinite, an intermediate field is determined by its
fixing subgroup. -/
theorem fixingSubgroup_injective {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E] :
    Function.Injective (IntermediateField.fixingSubgroup : IntermediateField F E → _) :=
  Function.LeftInverse.injective (g := IntermediateField.fixedField)
    fun L ↦ fixedField_fixingSubgroup L

end InfiniteGalois

namespace Subgroup

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **The fixed field of a common intersection is the compositum of the fixed fields.** This is
the indexed Galois-lattice law: an element fixed by every automorphism common to all `H i` lies in
the field generated by the individual fixed fields. -/
@[simp]
theorem fixedField_iInf [FiniteDimensional K M] [IsGalois K M]
    {I : Sort*} (H : I → Subgroup (M ≃ₐ[K] M)) :
    fixedField (⨅ i, H i) = ⨆ i, fixedField (H i) := by
  have h := (IsGalois.intermediateFieldEquivSubgroup (F := K) (E := M)).symm.map_iSup
    (fun i ↦ OrderDual.toDual (H i))
  simpa only [IsGalois.intermediateFieldEquivSubgroup_symm_apply,
    ofDual_iSup, OrderDual.ofDual_toDual] using h

/-- **The fixed field of the subgroups generated by a family is their common fixed field.** This
direction, like `Subgroup.fixedField_sup`, needs no finiteness or Galois hypothesis. At the level
of carriers, this is `fixedPoints_subgroup_iSup`. -/
@[simp]
theorem fixedField_iSup {I : Sort*} (H : I → Subgroup (M ≃ₐ[K] M)) :
    fixedField (⨆ i, H i) = ⨅ i, fixedField (H i) :=
  (IntermediateField.fixingSubgroup_fixedField_gc (K := K) (M := M)).u_iInf

/-- **The fixed field of an intersection is the compositum of the fixed fields.** Only the two
subgroups need be finite; the ambient extension need not be finite or Galois. -/
@[simp]
theorem fixedField_inf (H H' : Subgroup (M ≃ₐ[K] M)) [Finite H] [Finite H'] :
    fixedField (H ⊓ H') = fixedField H ⊔ fixedField H' := by
  let F := fixedField H ⊔ fixedField H'
  let := (IntermediateField.inclusion (le_sup_left : fixedField H ≤ F)).toAlgebra
  have : IsScalarTower (fixedField H) F M := .of_algebraMap_eq' rfl
  have : IsGalois F M := IsGalois.tower_top_of_isGalois (fixedField H) F M
  have hfix : F.fixingSubgroup = H ⊓ H' := by
    rw [fixingSubgroup_sup, fixingSubgroup_fixedField_of_finite,
      fixingSubgroup_fixedField_of_finite]
  rw [← hfix, fixedField_fixingSubgroup]

/-- **The fixed field of generated subgroups is the intersection of their fixed fields.** This
direction needs no finiteness or Galois hypothesis: fixing every generator is exactly fixing the
subgroup they generate. At the level of carriers, this is `fixedPoints_subgroup_sup`. -/
@[simp]
theorem fixedField_sup (H H' : Subgroup (M ≃ₐ[K] M)) :
    fixedField (H ⊔ H') = fixedField H ⊓ fixedField H' := by
  simpa only [iSup_bool_eq, iInf_bool_eq, Bool.cond_true, Bool.cond_false] using
    fixedField_iSup (fun b : Bool => cond b H H')

/-- **A trivial meet of subgroups is a full join of fields.** For a finite subgroup `H`,
`M ^ H` and `E` generate `M` exactly when `H ⊓ Gal(M/E)` is trivial. The ambient extension
`M / K` need not be finite or Galois. -/
theorem fixedField_sup_eq_top_iff (H : Subgroup (M ≃ₐ[K] M)) [Finite H]
    (E : IntermediateField K M) :
    fixedField H ⊔ E = ⊤ ↔ H ⊓ E.fixingSubgroup = ⊥ := by
  let F := fixedField H ⊔ E
  let := (IntermediateField.inclusion (le_sup_left : fixedField H ≤ F)).toAlgebra
  have : IsScalarTower (fixedField H) F M := .of_algebraMap_eq' rfl
  have : IsGalois F M := IsGalois.tower_top_of_isGalois (fixedField H) F M
  constructor
  · intro h
    have := congrArg IntermediateField.fixingSubgroup h
    rwa [fixingSubgroup_sup, fixingSubgroup_fixedField_of_finite, fixingSubgroup_top] at this
  · intro h
    have hbot : F.fixingSubgroup = ⊥ := by
      rw [fixingSubgroup_sup, fixingSubgroup_fixedField_of_finite, h]
    have := congrArg fixedField hbot
    rwa [fixedField_fixingSubgroup, fixedField_bot] at this

end Subgroup

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **The Galois correspondence turns a meet of fields into a join of subgroups.** In a finite
Galois extension, the automorphisms fixing `E ⊓ E'` pointwise form the subgroup generated by those
fixing `E` and those fixing `E'`. The dual `IntermediateField.fixingSubgroup_sup` holds with no
hypothesis on `M / K`; this direction needs the full correspondence. -/
theorem fixingSubgroup_inf [FiniteDimensional K M] [IsGalois K M] (E E' : IntermediateField K M) :
    (E ⊓ E').fixingSubgroup = E.fixingSubgroup ⊔ E'.fixingSubgroup :=
  congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := K) (E := M)).map_inf E E')

/-- **The fixing subgroup of a join of fields is the meet of the fixing subgroups.** An
automorphism fixes `⨆ i, E i` pointwise exactly when it fixes every `E i` pointwise. This is the
indexed form of Mathlib's `IntermediateField.fixingSubgroup_sup`, and like it needs no hypothesis
on `M / K`. -/
theorem fixingSubgroup_iSup {ι : Sort*} (E : ι → IntermediateField K M) :
    (⨆ i, E i).fixingSubgroup = ⨅ i, (E i).fixingSubgroup :=
  congrArg OrderDual.ofDual (fixingSubgroup_fixedField_gc (K := K) (M := M)).l_iSup

/-- **The fixing subgroup of an algebraic intermediate field is closed** for the Krull topology:
`E` is the join of the simple extensions it contains, each of them finite over `K`, so
`E.fixingSubgroup` is the intersection of the open subgroups `K⟮x⟯.fixingSubgroup`.

Mathlib's `IntermediateField.fixingSubgroup_isClosed` is the case of a finite `E / K`, where the
subgroup is even open, and `InfiniteGalois.fixingSubgroup_isClosed` is the case of a Galois
`M / K`. Algebraicity of `E / K` alone suffices — nothing is asked of `M / K`, so `E` may be an
algebraic subfield of a transcendental extension, and over an algebraic `M / K` the hypothesis is
supplied by `IntermediateField.isAlgebraic_tower_bot`. The suffix names that hypothesis, as
`stabilizer_isOpen_of_isIntegral` does. -/
theorem fixingSubgroup_isClosed_of_isAlgebraic (E : IntermediateField K M)
    [Algebra.IsAlgebraic K E] : IsClosed (E.fixingSubgroup : Set (M ≃ₐ[K] M)) := by
  have hE : E = ⨆ x : E, K⟮(x : M)⟯ := by
    refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun x ↦ adjoin_simple_le_iff.mpr x.property)
    exact le_iSup (fun y : E ↦ K⟮(y : M)⟯) ⟨x, hx⟩ (mem_adjoin_simple_self K x)
  rw [hE, fixingSubgroup_iSup, Subgroup.coe_iInf]
  refine isClosed_iInter fun x ↦ ?_
  have : FiniteDimensional K K⟮(x : M)⟯ :=
    adjoin.finiteDimensional
      (isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (R := K) x)).isIntegral
  exact fixingSubgroup_isClosed _

/-- **A subgroup and its closure have the same fixed field** for the Krull topology: over an
algebraic `M / K` the fixing subgroup of `fixedField H` is closed and contains `H`, hence contains
its closure. -/
theorem fixedField_topologicalClosure [Algebra.IsAlgebraic K M] (H : Subgroup (M ≃ₐ[K] M)) :
    fixedField H.topologicalClosure = fixedField H :=
  le_antisymm (fixedField_antitone H.le_topologicalClosure)
    ((le_fixedField_iff_le_fixingSubgroup _ _).2 (H.topologicalClosure_minimal
      ((le_fixedField_iff_le_fixingSubgroup _ _).1 le_rfl)
      (fixingSubgroup_isClosed_of_isAlgebraic _)))

/-- **The automorphisms fixing the fixed field of `H` form the closure of `H`.** For a Galois
extension `M / K`, possibly infinite, this is the Galois correspondence applied to the closed
subgroup `H.topologicalClosure`, which has the same fixed field as `H`. -/
theorem fixingSubgroup_fixedField_eq_topologicalClosure [IsGalois K M]
    (H : Subgroup (M ≃ₐ[K] M)) : (fixedField H).fixingSubgroup = H.topologicalClosure := by
  rw [← fixedField_topologicalClosure]
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨_, H.isClosed_topologicalClosure⟩

/-- **A fixing subgroup sees only the separable closure.** For an intermediate field `E` algebraic
over `K` a `K`-automorphism of `M` fixing `E ⊓ separableClosure K M` pointwise already fixes `E`
pointwise, because every `x ∈ E` has a power `x ^ q ^ n` in that intersection, `q` the exponential
characteristic of `K`.

So an intermediate field outside the separable closure is invisible to the correspondence between
fixing subgroups and fields: it has the same fixing subgroup as its separable part. Like
`IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic` this asks nothing of `M / K`; the power
is produced inside `E`, where `separableClosure K E` is what the elements of `E` are purely
inseparable over. -/
theorem fixingSubgroup_inf_separableClosure (E : IntermediateField K M)
    [Algebra.IsAlgebraic K E] :
    (E ⊓ separableClosure K M).fixingSubgroup = E.fixingSubgroup := by
  have hM : ExpChar M (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K M).injective _
  have hS : ExpChar (separableClosure K E) (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K (separableClosure K E)).injective _
  refine le_antisymm (fun σ hσ ↦ ?_) (fixingSubgroup_antitone inf_le_left)
  rw [mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  obtain ⟨n, y, hy⟩ :=
    IsPurelyInseparable.pow_mem (separableClosure K E) (ringExpChar K) (⟨x, hx⟩ : E)
  have hyM : ((y : E) : M) = x ^ ringExpChar K ^ n := by
    simpa using congrArg (algebraMap E M) hy
  have hyS : x ^ ringExpChar K ^ n ∈ separableClosure K M := by
    rw [← hyM]
    exact (map_mem_separableClosure_iff (IsScalarTower.toAlgHom K E M)).mpr y.property
  have hpow : σ x ^ ringExpChar K ^ n = x ^ ringExpChar K ^ n := by
    rw [← map_pow]
    exact hσ _ (mem_inf.mpr ⟨_root_.pow_mem hx _, hyS⟩)
  exact iterateFrobenius_inj M (ringExpChar K) n hpow

/-- **An intermediate field over which `M` is finite has a finite fixing subgroup**, being a copy
of the automorphism group of the finite extension `M / E`. -/
instance finite_fixingSubgroup (E : IntermediateField K M) [FiniteDimensional E M] :
    Finite (fixingSubgroup E) :=
  .of_equiv _ (fixingSubgroupEquiv E).symm.toEquiv

/-- The fixing subgroup of a finite-degree intermediate field has finite index, with no
hypothesis on `M / K`. -/
instance finiteIndex_fixingSubgroup (E : IntermediateField K M) [FiniteDimensional K E] :
    E.fixingSubgroup.FiniteIndex := by
  rw [← E.fieldRange_val, ← TauCeti.FieldTheory.stabilizer_algHom_eq_fixingSubgroup E.val]
  have : Finite ((M ≃ₐ[K] M) ⧸ MulAction.stabilizer (M ≃ₐ[K] M) E.val) :=
    .of_equiv _ (MulAction.orbitEquivQuotientStabilizer (M ≃ₐ[K] M) E.val)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **A group of automorphisms whose fixed field has finite codegree is finite.** Thus a subgroup
of `K`-automorphisms cannot be infinite when `M` is finite over its fixed field. -/
theorem finite_of_finiteDimensional_fixedField (H : Subgroup (M ≃ₐ[K] M))
    [FiniteDimensional (fixedField H) M] : Finite H :=
  letI := finite_fixingSubgroup (fixedField H)
  have hH : H ≤ fixingSubgroup (fixedField H) := (le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl
  .of_injective (Set.inclusion hH) (Set.inclusion_injective hH)

/-- **The fixing subgroup of an intermediate field `E` with `M / E` finite is no larger than the
degree `[M : E]`**, the bound on the automorphisms of a finite extension. -/
theorem card_fixingSubgroup_le (E : IntermediateField K M) [FiniteDimensional E M] :
    Nat.card (fixingSubgroup E) ≤ Module.finrank E M := by
  rw [Nat.card_congr (fixingSubgroupEquiv E).toEquiv, Nat.card_eq_fintype_card]
  exact AlgEquiv.card_le

-- The subgroup extensionality argument below, reducing membership of `K⟮x⟯.fixingSubgroup` to
-- `IntermediateField.forall_mem_adjoin_smul_eq_self_iff` at the singleton `{x}`, is adapted from
-- the proof of `stabilizer_isOpen_of_isIntegral` in `Mathlib/FieldTheory/KrullTopology.lean`,
-- which uses it there to identify a point stabilizer with the fixing subgroup of a finite
-- intermediate field. Here it is recorded as a statement in its own right, with no integrality
-- hypothesis.
/-- **The fixing subgroup of a simple extension is the stabilizer of its generator.** A
group acting on `M` by semiring automorphisms and fixing `K` fixes `K⟮x⟯` pointwise exactly
when it fixes `x`; no hypothesis on `M / K` is needed, and `x` need not be algebraic.

This is what turns a statement about the action of `Gal(M/K)` on a set of elements of `M` into a
statement about the Galois correspondence. -/
@[simp]
theorem _root_.TauCeti.IntermediateField.fixingSubgroup_coe_adjoin_simple
    {G : Type*} [Group G]
    [MulSemiringAction G M] [SMulCommClass G K M] (x : M) :
    _root_.fixingSubgroup G (K⟮x⟯ : Set M) = MulAction.stabilizer G x := by
  ext σ
  rw [_root_.mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  simpa using forall_mem_adjoin_smul_eq_self_iff K (S := {x}) σ

/-- The Galois fixing subgroup of a simple extension is the stabilizer of its generator.
This form simplifies expressions produced by the intermediate-field Galois correspondence. -/
@[simp]
theorem fixingSubgroup_adjoin_simple (x : M) :
    K⟮x⟯.fixingSubgroup = MulAction.stabilizer (M ≃ₐ[K] M) x :=
  TauCeti.IntermediateField.fixingSubgroup_coe_adjoin_simple x

/-- An automorphism of `M / K` fixes the field `E(S)` generated by a set `S` over an intermediate
field `E` exactly when it fixes `E` and every element of `S`. The priority is high so that `simp`
uses this before `IntermediateField.mem_fixingSubgroup_iff`, which quantifies over `E(S)`. -/
@[simp high]
theorem mem_fixingSubgroup_restrictScalars_adjoin {E : IntermediateField K M} {S : Set M}
    {g : M ≃ₐ[K] M} :
    g ∈ ((adjoin E S).restrictScalars K).fixingSubgroup ↔
      g ∈ E.fixingSubgroup ∧ ∀ x ∈ S, g x = x := by
  rw [restrictScalars_adjoin_eq_sup, fixingSubgroup_sup, Subgroup.mem_inf]
  refine and_congr_right fun _ ↦ ?_
  simpa [mem_fixingSubgroup_iff, AlgEquiv.smul_def] using
    forall_mem_adjoin_smul_eq_self_iff K (S := S) g

/-- An automorphism of `M / K` fixes the simple extension `E(x)` of an intermediate field `E`
exactly when it fixes `E` and `x`. -/
theorem mem_fixingSubgroup_restrictScalars_adjoin_simple {E : IntermediateField K M} {x : M}
    {g : M ≃ₐ[K] M} :
    g ∈ (E⟮x⟯.restrictScalars K).fixingSubgroup ↔ g ∈ E.fixingSubgroup ∧ g x = x := by
  rw [mem_fixingSubgroup_restrictScalars_adjoin, Set.forall_mem_singleton]

/-- If `τ` fixes the intermediate field `E` and `g` fixes `E(τ S)`, then `τ⁻¹ g τ` fixes `E(S)`. -/
theorem inv_mul_mul_mem_fixingSubgroup_restrictScalars_adjoin {E : IntermediateField K M}
    {S : Set M} {τ g : M ≃ₐ[K] M} (hτ : τ ∈ E.fixingSubgroup)
    (hg : g ∈ ((adjoin E (τ '' S)).restrictScalars K).fixingSubgroup) :
    τ⁻¹ * g * τ ∈ ((adjoin E S).restrictScalars K).fixingSubgroup := by
  rw [mem_fixingSubgroup_restrictScalars_adjoin, Set.forall_mem_image] at hg
  refine mem_fixingSubgroup_restrictScalars_adjoin.2
    ⟨mul_mem (mul_mem (inv_mem hτ) hg.1) hτ, fun x hx ↦ ?_⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg.2 hx, ← AlgEquiv.mul_apply, inv_mul_cancel,
    AlgEquiv.one_apply]

/-- If `τ` fixes the intermediate field `E` and `g` fixes `E(τ x)`, then `τ⁻¹ g τ` fixes `E(x)`. -/
theorem inv_mul_mul_mem_fixingSubgroup_restrictScalars_adjoin_simple {E : IntermediateField K M}
    {x : M} {τ g : M ≃ₐ[K] M} (hτ : τ ∈ E.fixingSubgroup)
    (hg : g ∈ (E⟮τ x⟯.restrictScalars K).fixingSubgroup) :
    τ⁻¹ * g * τ ∈ (E⟮x⟯.restrictScalars K).fixingSubgroup :=
  inv_mul_mul_mem_fixingSubgroup_restrictScalars_adjoin hτ (by rwa [Set.image_singleton])

/-- An element lies in the fixed field of its own stabilizer. -/
theorem mem_fixedField_stabilizer (x : M) :
    x ∈ fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x) :=
  (mem_fixedField_iff _ x).mpr fun _ hσ => hσ

/-- **Automorphisms with the same effect on a point agree on the field fixed by its stabilizer.**
For any action of `M ≃ₐ[K] M` on a type `X`, if `σ • x = τ • x` then `σ` and `τ` agree on
`fixedField (stabilizer x)`, because `τ⁻¹ * σ` lies in the stabilizer of `x`. -/
theorem apply_eq_apply_of_smul_eq_smul {X : Type*} [MulAction (M ≃ₐ[K] M) X] {x : X}
    {σ τ : M ≃ₐ[K] M} (h : σ • x = τ • x)
    (l : fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)) : σ l = τ l := by
  have hl : (τ⁻¹ * σ) (l : M) = l :=
    l.property ⟨_, by rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]⟩
  conv_rhs => rw [← hl]
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

/-- When `M` is Galois over `K⟮x⟯` (in particular for a Galois extension `M / K`), the fixed field
of the stabilizer of `x` is `K⟮x⟯`. -/
@[simp]
theorem fixedField_stabilizer_eq_adjoin_simple (x : M) [IsGalois K⟮x⟯ M] :
    fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x) = K⟮x⟯ := by
  rw [← fixingSubgroup_adjoin_simple (K := K)]
  exact fixedField_fixingSubgroup _

/-- **The common stabilizer of a family fixes exactly the field generated by that family.**
Suppose the automorphisms of `M` over `K(Set.range x)` have exactly that fixed field, as holds
when `M / K` is Galois. Then intersecting the point stabilizers of `x i` cuts out
`K(Set.range x)`. This is the family form of
`fixedField_stabilizer_eq_adjoin_simple`. -/
@[simp]
theorem fixedField_iInf_stabilizer_eq_adjoin_range
    {I : Sort*} (x : I → M)
    [IsGaloisGroup (M ≃ₐ[adjoin K (Set.range x)] M) (adjoin K (Set.range x)) M] :
    fixedField (⨅ i, MulAction.stabilizer (M ≃ₐ[K] M) (x i)) =
      adjoin K (Set.range x) := by
  rw [← fixedField_fixingSubgroup (adjoin K (Set.range x)),
    Set.range_eq_iUnion, adjoin_iUnion, fixingSubgroup_iSup]
  simp_rw [fixingSubgroup_adjoin_simple]

/-- For a Galois extension, `x` generates the fixed field of its stabilizer as a `K`-algebra. -/
@[simp]
theorem adjoin_eq_top_of_fixedField_stabilizer [IsGalois K M] (x : M) :
    Algebra.adjoin K {(⟨x, mem_fixedField_stabilizer x⟩ :
      fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x))} = ⊤ := by
  set E := fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)
  set x' : E := ⟨x, mem_fixedField_stabilizer x⟩
  have hx' : IsAlgebraic K x' :=
    (isAlgebraic_algebraMap_iff (algebraMap E M).injective).mp (Algebra.IsAlgebraic.isAlgebraic x)
  have htop : K⟮x'⟯ = ⊤ := by
    apply map_injective E.val
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    exact (fixedField_stabilizer_eq_adjoin_simple x).symm
  have h := adjoin_simple_toSubalgebra_of_isAlgebraic hx'
  rw [htop, top_toSubalgebra] at h
  exact h.symm

section Restriction

variable {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω] [IsScalarTower k L Ω]

/-- **Fixing a subfield of a compositum through its intersection with a finite normal factor.**
Let `E / k` be a finite normal subextension of `Ω` over a smaller base `k`, and let `F ≤ L(E)`
be an intermediate field of `Ω / L` over which `Ω` is Galois (for instance any `F`, when `Ω / L` is
Galois). An automorphism of `Ω / L` that fixes every element of `E ∩ F` fixes `F`. -/
theorem apply_eq_self_of_forall_mem_inf (E : IntermediateField k Ω) [FiniteDimensional k E]
    [Normal k E] {F : IntermediateField L Ω} [IsGalois F Ω] (hF : F ≤ adjoin L (E : Set Ω))
    (σ : Ω ≃ₐ[L] Ω) (hσ : ∀ x ∈ E, x ∈ F → σ x = x) {x : Ω} (hx : x ∈ F) : σ x = x := by
  -- Galois theory supplies a fixer of `F` whose restriction to `E` agrees with `σ`; the two
  -- automorphisms then agree on `L(E)`.
  let r : (Ω ≃ₐ[L] Ω) →* (E ≃ₐ[k] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom k)
  have hr (τ : Ω ≃ₐ[L] Ω) (e : E) : ((r τ e : E) : Ω) = τ e :=
    AlgEquiv.restrictNormal_commutes (τ.restrictScalars k) E e
  -- The restriction of `σ` fixes the field cut out in `E` by the restricted fixers of `F`.
  have hmem : r σ ∈ F.fixingSubgroup.map r := by
    rw [← fixingSubgroup_fixedField (F.fixingSubgroup.map r)]
    rintro ⟨e, he⟩
    apply Subtype.ext
    rw [AlgEquiv.smul_def, hr]
    refine hσ e e.property ?_
    rw [← fixedField_fixingSubgroup F]
    rintro ⟨τ, hτ⟩
    simpa [hr] using congrArg Subtype.val (he ⟨r τ, Subgroup.mem_map_of_mem r hτ⟩)
  obtain ⟨τ, hτ, hστ⟩ := hmem
  have hagree : τ.toAlgHom.comp (adjoin L (E : Set Ω)).val =
      σ.toAlgHom.comp (adjoin L (E : Set Ω)).val := by
    apply adjoin_algHom_ext L
    intro z hz
    simpa [hr] using congrArg Subtype.val (DFunLike.congr_fun hστ ⟨z, hz⟩)
  have hxστ : τ x = σ x := DFunLike.congr_fun hagree ⟨x, hF hx⟩
  rw [← hxστ]
  exact hτ ⟨x, hx⟩

end Restriction

end IntermediateField

namespace Subgroup

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **The Galois correspondence is conjugation-equivariant.** The fixed field of the conjugate
subgroup `σ H σ⁻¹` is the image under `σ` of the fixed field of `H`.

Stated in the `Subgroup` namespace, so that `H` — the first explicit argument, and the one
`fixedField` is applied to — carries the dot notation. -/
@[simp]
theorem fixedField_map_conj (H : Subgroup (M ≃ₐ[K] M)) (σ : M ≃ₐ[K] M) :
    fixedField (H.map (MulAut.conj σ)) = (fixedField H).map σ.toAlgHom := by
  ext x
  simp only [mem_fixedField_iff, IntermediateField.mem_map]
  constructor
  · intro h
    refine ⟨σ.symm x, fun g hg ↦ ?_, by simp⟩
    have hx := h (MulAut.conj σ g) (mem_map_of_mem _ hg)
    simpa [MulAut.conj_apply] using congrArg σ.symm hx
  · rintro ⟨y, hy, rfl⟩ g ⟨h, hh, rfl⟩
    simpa [MulAut.conj_apply] using congrArg σ (hy h hh)

/-- **Artin's equality for fixed fields, without finiteness of `M / K`**: the degree of `M` over
the fixed field of a subgroup `H` of `Gal(M/K)` is the order of `H`. For infinite `H` both sides
are `0`. -/
theorem finrank_fixedField_eq_card (H : Subgroup (M ≃ₐ[K] M)) :
    Module.finrank (fixedField H) M = Nat.card H := by
  by_cases hH : Finite H
  · have := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card H M
  · have := not_finite_iff_infinite.mp hH
    rw [Nat.card_eq_zero_of_infinite]
    exact Module.finrank_of_not_finite fun hfin ↦
      hH (IntermediateField.finite_of_finiteDimensional_fixedField H)

end Subgroup

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **The fixed field commutes with restriction of scalars.** For a tower of fields `M / L / K`
and a subgroup `H` of `Gal(M/L)`, the fixed field of `H` over `L`, viewed over `K`, is the fixed
field of the image of `H` under `AlgEquiv.restrictScalarsHom K`. -/
theorem restrictScalars_fixedField {L : Type*} [Field L] [Algebra K L] [Algebra L M]
    [IsScalarTower K L M] (H : Subgroup (M ≃ₐ[L] M)) :
    (fixedField H).restrictScalars K =
      fixedField (H.map (AlgEquiv.restrictScalarsHom K : (M ≃ₐ[L] M) →* (M ≃ₐ[K] M))) := by
  ext x
  simp only [mem_restrictScalars, mem_fixedField_iff]
  simp only [← SetLike.mem_coe, Subgroup.coe_map, Set.forall_mem_image,
    AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply]

/-- By Artin's theorem, `M` has degree `orderOf σ` over the field fixed by an automorphism `σ`.
When `σ` has infinite order both sides are `0`. -/
theorem finrank_fixedField_zpowers_eq_orderOf (σ : M ≃ₐ[K] M) :
    Module.finrank (fixedField (Subgroup.zpowers σ)) M = orderOf σ :=
  (Subgroup.finrank_fixedField_eq_card _).trans (Nat.card_zpowers σ)

/-- Over the field fixed by a nontrivial automorphism `σ` of finite order, `M` has degree
`orderOf σ > 1`. -/
theorem one_lt_finrank_fixedField_zpowers {σ : M ≃ₐ[K] M} (hσ : IsOfFinOrder σ) (h1 : σ ≠ 1) :
    1 < Module.finrank (fixedField (Subgroup.zpowers σ)) M := by
  have hne : orderOf σ ≠ 1 := mt orderOf_eq_one_iff.1 h1
  have := hσ.orderOf_pos
  rw [finrank_fixedField_zpowers_eq_orderOf]
  omega

/-- The degree of a cyclic fixed field times the order of its generator is the total degree. When
`σ` has infinite order, `M / K` is infinite-dimensional and both sides are `0`. -/
theorem finrank_fixedField_zpowers_mul_orderOf (σ : M ≃ₐ[K] M) :
    Module.finrank K (fixedField (Subgroup.zpowers σ)) * orderOf σ = Module.finrank K M := by
  rw [← finrank_fixedField_zpowers_eq_orderOf σ, Module.finrank_mul_finrank]

/-- A finite subgroup `H` of `M ≃ₐ[K] M` whose fixed field is `K` is the whole group. -/
theorem eq_top_of_fixedField_eq_bot {H : Subgroup (M ≃ₐ[K] M)} [Finite H]
    (h : fixedField H = ⊥) : H = ⊤ := by
  rw [← fixingSubgroup_fixedField_of_finite H, h, fixingSubgroup_bot]

/-- If a finite subgroup `H` of `M ≃ₐ[K] M` has fixed field `K`, then `M` is finite over `K`. -/
theorem finiteDimensional_of_fixedField_eq_bot {H : Subgroup (M ≃ₐ[K] M)} [Finite H]
    (h : fixedField H = ⊥) : FiniteDimensional K M := by
  have hpos : 0 < Module.finrank (fixedField H) M := by
    rw [Subgroup.finrank_fixedField_eq_card]
    exact Nat.card_pos
  rw [h, finrank_bot'] at hpos
  exact Module.finite_of_finrank_pos hpos

/-- If a finite subgroup `H` of `M ≃ₐ[K] M` has fixed field `K`, then `M` is Galois over `K`. -/
theorem isGalois_of_fixedField_eq_bot {H : Subgroup (M ≃ₐ[K] M)} [Finite H]
    (h : fixedField H = ⊥) : IsGalois K M := by
  rw [← isGalois_iff_isGalois_bot, ← h]
  infer_instance

/-- Translating a point along an action of `M ≃ₐ[K] M` maps the fixed field of its stabilizer by
the translating automorphism. -/
theorem fixedField_stabilizer_smul {X : Type*} [MulAction (M ≃ₐ[K] M) X]
    (σ : M ≃ₐ[K] M) (x : X) :
    fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (σ • x)) =
      (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)).map σ.toAlgHom := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
    Subgroup.fixedField_map_conj]

/-- **The fixed field of a normal subgroup is normal** over `K`, for a normal extension `M / K`
of any degree, separable or not: for `τ ∈ H` and `σ ∈ Gal(M/K)` also `σ⁻¹ τ σ ∈ H`, so `σ` maps
`fixedField H` into itself. Mathlib's `IsGalois.of_fixedField_normal_subgroup` is the case of a
Galois extension `M / K`, where the fixed field is moreover separable. -/
instance normal_fixedField [Normal K M] (H : Subgroup (M ≃ₐ[K] M)) [hH : H.Normal] :
    Normal K (fixedField H) :=
  normal_iff_forall_map_le'.mpr <| by
    rintro σ _ ⟨x, hx, rfl⟩ τ
    exact (AlgEquiv.symm_apply_eq σ).mp (hx ⟨σ⁻¹ * τ * σ, hH.conj_mem' τ.val τ.property σ⟩)

end IntermediateField

namespace FixedPoints

/-- **The fixed subfield of a finite cyclic group action has cyclic Galois group.** For a finite
cyclic group `G` acting on a field `F` by ring automorphisms, `F` is cyclic over its subfield of
`G`-fixed points.

No faithfulness is asked of the action: `FixedPoints.toAlgAut_surjective` needs only finiteness,
and cyclicity passes along any surjection. A non-faithful action simply presents the Galois group
as a proper quotient of `G`, which is cyclic all the same. -/
theorem isCyclic_algEquiv (G F : Type*) [Group G] [Field F] [MulSemiringAction G F] [Finite G]
    [IsCyclic G] : IsCyclic (F ≃ₐ[subfield G F] F) :=
  isCyclic_of_surjective _ (toAlgAut_surjective G F)

end FixedPoints

namespace Algebra.IsAlgebraic

/-- If the fixed field of a finite group acting on `L` by automorphisms fixing `K` is purely
inseparable over `K`, then `L` is algebraic over `K`: it is integral over the fixed field, hence
over `perfectClosure K L`. -/
theorem of_fixedPoints_le_perfectClosure {K L G : Type*} [Field K] [Field L] [Algebra K L]
    [Group G] [Finite G] [MulSemiringAction G L] [SMulCommClass G K L]
    (hG : FixedPoints.intermediateField (F := K) G ≤ perfectClosure K L) :
    Algebra.IsAlgebraic K L :=
  have : Algebra.IsInvariant (perfectClosure K L) L G :=
    ⟨fun b hb ↦ ⟨⟨b, hG ((FixedPoints.mem_intermediateField_iff (F := K)).mpr hb)⟩, rfl⟩⟩
  have := Algebra.IsInvariant.isIntegral (perfectClosure K L) L G
  .trans K (perfectClosure K L) L

end Algebra.IsAlgebraic

namespace AlgEquiv

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

section FixedFieldCongr

variable {L : Type*} [Field L] [Algebra K L] (e : L ≃ₐ[K] M)
  {σ : L ≃ₐ[K] L} {τ : M ≃ₐ[K] M} (h : Function.Semiconj e σ τ)

/-- An equivalence intertwining two automorphisms restricts to their fixed fields. -/
noncomputable def fixedFieldZpowersCongr :
    fixedField (Subgroup.zpowers σ) ≃ₐ[K] fixedField (Subgroup.zpowers τ) :=
  (intermediateFieldMap e _).trans (equivOfEq (by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    refine (map_mem_map _ e.toAlgHom).trans ?_
    rw [mem_fixedField_zpowers_iff, mem_fixedField_zpowers_iff, ← h x, e.injective.eq_iff]))

@[simp]
theorem coe_fixedFieldZpowersCongr_apply (x : fixedField (Subgroup.zpowers σ)) :
    (e.fixedFieldZpowersCongr h x : M) = e x := by
  simp [fixedFieldZpowersCongr, intermediateFieldMap_apply_coe, equivOfEq_apply]

@[simp]
theorem coe_fixedFieldZpowersCongr_symm_apply (y : fixedField (Subgroup.zpowers τ)) :
    ((e.fixedFieldZpowersCongr h).symm y : L) = e.symm y := by
  rw [fixedFieldZpowersCongr, symm_trans_apply, intermediateFieldMap_symm_apply_coe,
    equivOfEq_symm, equivOfEq_apply]

end FixedFieldCongr

/-- **The automorphism of `M` over `M ^ ⟨σ⟩` given by `σ`.** Acting through `⟨σ⟩` fixes
`M ^ ⟨σ⟩` pointwise, so `σ` is an automorphism over that field; this is that automorphism, and
nothing more. It is `σ` rebundled over a smaller base, so the name says only that.

Named rather than inlined so that consumers have a term to talk about: a fibre count needs the
relative Frobenius exhibited as a specific power of a specific generator, and `IsCyclic` supplies
only an anonymous one. Use `toFixedFieldAlgEquiv_apply` to compute with it. That it *generates* is
`zpowers_toFixedFieldAlgEquiv_eq_top`, a separate statement, and it is the only one that needs
`⟨σ⟩` to be finite. -/
def toFixedFieldAlgEquiv (σ : M ≃ₐ[K] M) :
    M ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] M :=
  MulSemiringAction.toAlgAut (Subgroup.zpowers σ)
    (FixedPoints.subfield (Subgroup.zpowers σ) M) M ⟨σ, Subgroup.mem_zpowers σ⟩

/-- **The rebundled automorphism acts as `σ`.** This is what makes `toFixedFieldAlgEquiv σ`
usable: it is a different bundling of the same underlying map, over the fixed field rather than
over `K`. It says nothing about generation, which needs `⟨σ⟩` finite and is
`zpowers_toFixedFieldAlgEquiv_eq_top`. -/
@[simp]
theorem toFixedFieldAlgEquiv_apply (σ : M ≃ₐ[K] M) (x : M) :
    toFixedFieldAlgEquiv σ x = σ x :=
  (rfl)

/-- **Restricting scalars undoes the rebundling.** Read back over `K`, `σ.toFixedFieldAlgEquiv`
is `σ` itself — the elimination rule matching `toFixedFieldAlgEquiv_apply`, in bundled form, which
is what a tower argument needs when it must produce an equation between automorphisms rather than
between their values. -/
@[simp]
theorem restrictScalars_toFixedFieldAlgEquiv (σ : M ≃ₐ[K] M) :
    restrictScalars K σ.toFixedFieldAlgEquiv = σ :=
  ext fun x ↦ toFixedFieldAlgEquiv_apply σ x

/-- **And, for finite `⟨σ⟩`, it generates.** The automorphisms of `M` fixing `M ^ ⟨σ⟩` are exactly
the powers of `σ.toFixedFieldAlgEquiv`.

Together with `FixedPoints.isCyclic_algEquiv`, applied to the action of `⟨σ⟩` on `M`, this is the
cyclic picture of `M / M ^ ⟨σ⟩` with a named generator; neither statement asks `M / K` to be
finite or Galois. -/
@[simp]
theorem zpowers_toFixedFieldAlgEquiv_eq_top (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)] :
    Subgroup.zpowers (toFixedFieldAlgEquiv σ) = ⊤ := by
  -- Generation is a statement about the `MulEquiv`, so it is proved for `toAlgAutMulEquiv` and
  -- then transported to `toFixedFieldAlgEquiv` by `exact`, which works up to definitional equality:
  -- `toAlgAutMulEquiv` is `MulEquiv.ofBijective` of the very `toAlgAut` the definition uses. It
  -- cannot be done by rewriting with `toFixedFieldAlgEquiv` instead, because that term lives over
  -- `FixedPoints.subfield`, defeq to `IntermediateField.fixedField` but not syntactically equal,
  -- so `rw` produces a type-incorrect goal.
  --
  -- Within the `have`, `MonoidHom.map_zpowers` is about a `MonoidHom`, so the `MulEquiv`
  -- application is restated through `MulEquiv.coe_toMonoidHom` rather than by unfolding the
  -- coercion. The image of `⊤` is then `Subgroup.map_equiv_top`, which `simp` reaches through
  -- `MulEquiv.toMonoidHom_eq_coe`.
  have h : Subgroup.zpowers (FixedPoints.toAlgAutMulEquiv (Subgroup.zpowers σ) M
      ⟨σ, Subgroup.mem_zpowers σ⟩) = ⊤ := by
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers, Subgroup.zpowers_mk_self_eq_top]
    simp
  exact h

/-- **The automorphism group of `M` over `M ^ ⟨σ⟩` has order `orderOf σ`.** The automorphisms of
`M` fixing the field cut out by `⟨σ⟩` number exactly the order of `σ`.

`M / K` is asked to be neither finite nor Galois, so this applies to an automorphism of an
arbitrary extension; when `σ` has infinite order both sides are `0`, the group being infinite. -/
-- Not a `simp` lemma: `simpNF` rejects it. Normalising the left-hand side sends `simp` after
-- `Fintype Gal(M/M ^ ⟨σ⟩)`, and without a `Finite (Subgroup.zpowers σ)` instance that instance
-- search exhausts its heartbeat budget instead of failing, so the lemma could never fire.
theorem card_algEquiv_fixedField_zpowers (σ : M ≃ₐ[K] M) :
    Nat.card (M ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] M) = orderOf σ := by
  have horder : orderOf (toFixedFieldAlgEquiv σ) = orderOf σ := by
    rw [← orderOf_injective (restrictScalarsHom K)
      (restrictScalarsHom_injective K) (toFixedFieldAlgEquiv σ),
      restrictScalarsHom_apply, restrictScalars_toFixedFieldAlgEquiv]
  by_cases hfin : Finite (Subgroup.zpowers σ)
  · rw [← Subgroup.card_top (G := M ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] M),
      ← zpowers_toFixedFieldAlgEquiv_eq_top σ, Nat.card_zpowers, horder]
  · have hσ : orderOf σ = 0 := by
      rw [orderOf_eq_zero_iff, ← finite_zpowers]
      exact hfin
    rw [hσ]
    simpa only [horder, hσ, zero_dvd_iff] using orderOf_dvd_natCard (toFixedFieldAlgEquiv σ)

/-- Every automorphism of `M` over `M ^ ⟨σ⟩` commutes with every other when `⟨σ⟩` is finite.
Neither finiteness nor Galoisness of `M / K` is required. -/
theorem fixedField_zpowers_mul_comm (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)]
    (a b : M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M) : a * b = b * a :=
  have : IsCyclic (M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, σ.zpowers_toFixedFieldAlgEquiv_eq_top⟩
  IsCyclic.commGroup.mul_comm a b

/-- Read over `K`, an automorphism of `M` over `M ^ ⟨σ⟩` is a power of `σ` when `⟨σ⟩` is finite.
Neither finiteness nor Galoisness of `M / K` is required. -/
theorem restrictScalars_mem_zpowers (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)]
    (τ : M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M) :
    restrictScalars K τ ∈ Subgroup.zpowers σ := by
  refine (IntermediateField.fixingSubgroup_fixedField_of_finite (Subgroup.zpowers σ)).le ?_
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact τ.commutes ⟨x, hx⟩


/-- The `m`-th roots `τ` of `σ` in `Gal(M/E)`, where `E = M ^ ⟨σ⟩`, that, read over `K`, lie in a
set `S` correspond to the `m`-th roots of `σ` in `S ∩ ⟨σ⟩`. -/
theorem card_fixedField_pow_roots (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)]
    (S : Set (M ≃ₐ[K] M)) (m : ℕ) :
    Nat.card {τ : M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M //
        τ ^ m = σ.toFixedFieldAlgEquiv ∧ restrictScalars K τ ∈ S} =
      Nat.card {w : M ≃ₐ[K] M // w ∈ S ∧ w ∈ Subgroup.zpowers σ ∧ w ^ m = σ} := by
  refine Nat.card_congr (Equiv.ofBijective (fun τ ↦ ⟨restrictScalars K τ.val, τ.property.2,
    σ.restrictScalars_mem_zpowers τ.val, ?_⟩) ⟨?_, ?_⟩)
  · rw [← restrictScalarsHom_apply, ← map_pow, τ.property.1,
      restrictScalarsHom_apply, restrictScalars_toFixedFieldAlgEquiv]
  · intro τ₁ τ₂ h
    exact Subtype.ext (restrictScalars_injective K (congrArg Subtype.val h))
  · rintro ⟨w, hwC, ⟨k, rfl⟩, hwm⟩
    have hk : restrictScalars K (σ.toFixedFieldAlgEquiv ^ k) = σ ^ k := by
      rw [← restrictScalarsHom_apply, map_zpow, restrictScalarsHom_apply,
        restrictScalars_toFixedFieldAlgEquiv]
    refine ⟨⟨σ.toFixedFieldAlgEquiv ^ k, ?_, hk ▸ hwC⟩, Subtype.ext hk⟩
    apply restrictScalars_injective K
    rw [← restrictScalarsHom_apply, map_pow, restrictScalarsHom_apply, hk,
      restrictScalars_toFixedFieldAlgEquiv]
    exact hwm

end AlgEquiv

namespace TauCeti

/-- The order of the automorphism group of a finite field extension divides its degree. -/
theorem natCard_algEquiv_dvd_finrank (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : Nat.card (E ≃ₐ[F] E) ∣ Module.finrank F E := by
  rw [← Subgroup.card_top (G := E ≃ₐ[F] E),
    ← IntermediateField.finrank_fixedField_eq_card (H := (⊤ : Subgroup (E ≃ₐ[F] E)))]
  simpa only [IntermediateField.finrank_bot'] using
    (IntermediateField.finrank_dvd_of_le_left
      (bot_le : (⊥ : IntermediateField F E) ≤
        IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E))))

/-- Translating a point `x` by `σ : M ≃ₐ[K] M` conjugates its stabilizer, giving a `K`-algebra
isomorphism between the fixed fields of the stabilizers of `σ • x` and `x`. -/
noncomputable def fixedFieldStabilizerSmulEquiv (K : Type*) [Field K] {M X : Type*}
    [Field M] [Algebra K M] [MulAction (M ≃ₐ[K] M) X] (σ : M ≃ₐ[K] M) (x : X) :
    IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (σ • x)) ≃ₐ[K]
      IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x) :=
  (IntermediateField.equivOfEq (IntermediateField.fixedField_stabilizer_smul σ x)).trans
    ((IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)).equivMap σ.toAlgHom).symm

/-- The inverse of `fixedFieldStabilizerSmulEquiv K σ x` acts on elements of `M` as `σ`. -/
@[simp]
theorem coe_fixedFieldStabilizerSmulEquiv_symm_apply (K : Type*) [Field K] {M X : Type*}
    [Field M] [Algebra K M] [MulAction (M ≃ₐ[K] M) X] (σ : M ≃ₐ[K] M) (x : X)
    (y : IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)) :
    (((fixedFieldStabilizerSmulEquiv K σ x).symm y :
      IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (σ • x))) : M) = σ y := by
  simp [fixedFieldStabilizerSmulEquiv]

/-- `fixedFieldStabilizerSmulEquiv K σ x` acts on elements of `M` as `σ.symm`. -/
@[simp]
theorem coe_fixedFieldStabilizerSmulEquiv_apply (K : Type*) [Field K] {M X : Type*}
    [Field M] [Algebra K M] [MulAction (M ≃ₐ[K] M) X] (σ : M ≃ₐ[K] M) (x : X)
    (y : IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (σ • x))) :
    ((fixedFieldStabilizerSmulEquiv K σ x y :
      IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)) : M) = σ.symm y := by
  apply σ.injective
  rw [← coe_fixedFieldStabilizerSmulEquiv_symm_apply K σ x, AlgEquiv.symm_apply_apply,
    AlgEquiv.apply_symm_apply]

/-- Any `K`-algebra-isomorphism invariant of intermediate fields takes the same value on the fixed
field of the stabilizer of an orbit's representative `ω.out` and on that of any point in `ω`. -/
theorem apply_fixedField_stabilizer_out (K : Type*) [Field K] {M X α : Type*}
    [Field M] [Algebra K M] [MulAction (M ≃ₐ[K] M) X]
    {f : IntermediateField K M → α}
    (hf : ∀ {L₁ L₂ : IntermediateField K M}, (L₁ ≃ₐ[K] L₂) → f L₁ = f L₂)
    {ω : MulAction.orbitRel.Quotient (M ≃ₐ[K] M) X} {x : X}
    (hx : (Quotient.mk'' x : MulAction.orbitRel.Quotient (M ≃ₐ[K] M) X) = ω) :
    f (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) ω.out)) =
      f (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)) := by
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_out_eq hx
  exact hf (fixedFieldStabilizerSmulEquiv K σ ω.out).symm

/-- Any `K`-algebra-isomorphism invariant of intermediate fields takes the same value on the fixed
fields of the stabilizers of `σ • x` and `x`. -/
theorem apply_fixedField_stabilizer_smul (K : Type*) [Field K] {M X α : Type*}
    [Field M] [Algebra K M] [MulAction (M ≃ₐ[K] M) X]
    {f : IntermediateField K M → α}
    (hf : ∀ {L₁ L₂ : IntermediateField K M}, (L₁ ≃ₐ[K] L₂) → f L₁ = f L₂)
    (σ : M ≃ₐ[K] M) (x : X) :
    f (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (σ • x))) =
      f (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)) :=
  hf (fixedFieldStabilizerSmulEquiv K σ x)

/-- Along an equivariant injection `g : X → Y`, any `K`-algebra-isomorphism invariant of
intermediate fields takes the same value at the orbit representative of `g x` as at `x`. -/
theorem apply_fixedField_stabilizer_out_of_injective (K : Type*) [Field K] {M X Y α : Type*}
    [Field M] [Algebra K M] [MulAction (M ≃ₐ[K] M) X] [MulAction (M ≃ₐ[K] M) Y]
    {f : IntermediateField K M → α}
    (hf : ∀ {L₁ L₂ : IntermediateField K M}, (L₁ ≃ₐ[K] L₂) → f L₁ = f L₂)
    (g : X → Y) (hg : Function.Injective g)
    (he : ∀ (σ : M ≃ₐ[K] M) (x : X), g (σ • x) = σ • g x)
    {ω : MulAction.orbitRel.Quotient (M ≃ₐ[K] M) Y} {x : X}
    (hx : (Quotient.mk'' (g x) : MulAction.orbitRel.Quotient (M ≃ₐ[K] M) Y) = ω) :
    f (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) ω.out)) =
      f (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)) := by
  rw [apply_fixedField_stabilizer_out K hf hx,
    TauCeti.MulAction.stabilizer_eq_of_injective g hg (he · x)]

/-- Translating a point does not change the degree of its stabilizer's fixed field. -/
@[simp]
theorem finrank_fixedField_stabilizer_smul (K : Type*) [Field K] {M X : Type*}
    [Field M] [Algebra K M] [MulAction (M ≃ₐ[K] M) X] (σ : M ≃ₐ[K] M) (x : X) :
    Module.finrank K (IntermediateField.fixedField
      (MulAction.stabilizer (M ≃ₐ[K] M) (σ • x))) =
        Module.finrank K (IntermediateField.fixedField
          (MulAction.stabilizer (M ≃ₐ[K] M) x)) :=
  (fixedFieldStabilizerSmulEquiv K σ x).toLinearEquiv.finrank_eq

/-- The degree of an orbit's representative fixed field can be computed at any point of the
orbit. -/
theorem finrank_fixedField_stabilizer_out (K : Type*) [Field K] {M X : Type*}
    [Field M] [Algebra K M] [MulAction (M ≃ₐ[K] M) X]
    {ω : MulAction.orbitRel.Quotient (M ≃ₐ[K] M) X} {x : X}
    (hx : (Quotient.mk'' x : MulAction.orbitRel.Quotient (M ≃ₐ[K] M) X) = ω) :
    Module.finrank K (IntermediateField.fixedField
      (MulAction.stabilizer (M ≃ₐ[K] M) ω.out)) =
        Module.finrank K (IntermediateField.fixedField
          (MulAction.stabilizer (M ≃ₐ[K] M) x)) :=
  apply_fixedField_stabilizer_out K (fun e ↦ e.toLinearEquiv.finrank_eq) hx

/-- If `σ : M ≃ₐ[K] M` has fixed field `K` in a finite-dimensional extension `M/K`, then `σ`
generates `M ≃ₐ[K] M`. -/
theorem zpowers_eq_top_of_range_eq_fixedPoints {K M : Type*} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] {σ : M ≃ₐ[K] M}
    (hσ : Set.range (algebraMap K M) = Function.fixedPoints σ) :
    Subgroup.zpowers σ = ⊤ :=
  IntermediateField.eq_top_of_fixedField_eq_bot <|
    eq_bot_iff.2 fun x hx ↦ IntermediateField.mem_bot.2 <|
      hσ.ge ((IntermediateField.mem_fixedField_zpowers_iff σ x).1 hx)

end TauCeti
