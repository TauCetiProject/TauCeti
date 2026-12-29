/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Abelian.Basic
public import TauCeti.FieldTheory.Galois.Quotient
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

/-!
# The maximal abelian extension

For an extension `Ω/K`, the **maximal abelian extension** `K^{ab}` of `K` in `Ω` is the compositum
of all intermediate fields `E` of `Ω/K` that are abelian Galois over `K`. It is itself abelian
Galois over `K`, so it is the largest such intermediate field: an intermediate field lies in
`K^{ab}` exactly when it is abelian Galois over `K`.

When `Ω/K` is normal, for instance when `Ω` is an algebraic closure of `K`, the Galois
correspondence identifies `K^{ab}` with the closed commutator subgroup of `Gal(Ω/K)`: the fixing
subgroup of `K^{ab}` is the topological closure of `[Gal(Ω/K), Gal(Ω/K)]`. Consequently the
topological abelianization `Gal(Ω/K)^{ab} = Gal(Ω/K) ⧸ closure [Gal(Ω/K), Gal(Ω/K)]` is the Galois
group `Gal(K^{ab}/K)`, as a topological group. For `Ω = AlgebraicClosure K` this exhibits Mathlib's
`Field.absoluteGaloisGroupAbelianization K` as the Galois group of an intermediate field of the
algebraic closure, the target of the reciprocity maps of class field theory.

The commutator subgroup cuts out a field inside the separable closure only: in positive
characteristic the fixed field of the closed commutator subgroup also contains the purely
inseparable elements of `Ω`, which are fixed by every automorphism. This is why `K^{ab}` is
defined as a compositum of Galois extensions rather than as a fixed field; it always lies in the
separable closure of `K` in `Ω`.

## Main definitions

* `TauCeti.maximalAbelianExtension K Ω`: the compositum of the abelian Galois subextensions of
  `Ω/K`.
* `TauCeti.topologicalAbelianizationEquivMaximalAbelianExtension`: for `Ω/K` normal, the
  isomorphism of topological groups `Gal(Ω/K)^{ab} ≃ₜ* Gal(K^{ab}/K)` induced by restriction.
* `IntermediateField.abelianizationRestrictNormal E`: restriction to an abelian Galois
  intermediate field `E`, factored through the topological abelianization using
  `TopologicalAbelianization.lift`.

## Main results

* `IntermediateField.abelianizationRestrictNormal_mk` and
  `IntermediateField.abelianizationRestrictNormal_comp_quotientMk`: abelianized restriction
  recovers ordinary restriction on quotient representatives.

* `TauCeti.isAbelianGalois_maximalAbelianExtension`: `K^{ab}/K` is abelian Galois.
* `TauCeti.le_maximalAbelianExtension_iff`: an intermediate field lies in `K^{ab}` exactly when
  it is abelian Galois over `K`.
* `TauCeti.mem_maximalAbelianExtension_iff`: an element lies in `K^{ab}` exactly when it lies in
  some abelian Galois subextension.
* `TauCeti.maximalAbelianExtension_le_separableClosure`: `K^{ab}` lies in the separable closure.
* `TauCeti.isAbelianGalois_fixedField_inf_separableClosure`: for `Ω/K` normal, the separable part
  of the fixed field of the closed commutator subgroup of `Gal(Ω/K)` is abelian Galois over `K`.
* `TauCeti.fixingSubgroup_maximalAbelianExtension`: for `Ω/K` normal, the fixing subgroup of
  `K^{ab}` is the closed commutator subgroup of `Gal(Ω/K)`.
* `TauCeti.maximalAbelianExtension_eq_fixedField_inf_separableClosure`: for `Ω/K` normal,
  `K^{ab}` is the separable part of the fixed field of that subgroup.
* `IntermediateField.isAbelianGalois_fixedField_ker`: for `Ω/K` Galois, the fixed field of the
  kernel of a homomorphism from `Gal(Ω/K)` to a commutative group is abelian Galois.
* `TopologicalAbelianization.eq_iff_forall_abelianizationRestrictNormal_eq`: for `Ω/K` normal,
  two classes in `Gal(Ω/K)^{ab}` are equal exactly when their restrictions to every finite abelian
  Galois subextension agree, since every element of `K^{ab}` generates a finite abelian extension.

## References

* J. S. Milne, *Fields and Galois Theory*, Ch. 7 (Prop. 7.12 and Thm. 7.13), for the Galois
  correspondence over an infinite extension: Krull's correspondence between closed subgroups and
  intermediate fields, and between closed normal subgroups and Galois subextensions.
-/

public section

noncomputable section

namespace IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

open scoped IsMulCommutative in
/-- Restriction to an abelian Galois intermediate field `E/K` descends to a continuous
homomorphism from the topological abelianization of `Gal(Ω/K)`. -/
def abelianizationRestrictNormal (E : IntermediateField K Ω) [IsAbelianGalois K E] :
    TopologicalAbelianization Gal(Ω/K) →ₜ* Gal(E/K) :=
  letI : T2Space Gal(E/K) := krullTopology_t2
  TopologicalAbelianization.lift
    ⟨AlgEquiv.restrictNormalHom E, InfiniteGalois.restrictNormalHom_continuous E⟩

open scoped IsMulCommutative in
/-- On the class of `σ`, abelianized restriction to `E` is ordinary Galois restriction. -/
@[simp]
theorem abelianizationRestrictNormal_mk (E : IntermediateField K Ω) [IsAbelianGalois K E]
    (σ : Gal(Ω/K)) :
    E.abelianizationRestrictNormal (σ : TopologicalAbelianization Gal(Ω/K)) =
      AlgEquiv.restrictNormalHom E σ := by
  let : T2Space Gal(E/K) := krullTopology_t2
  let f : Gal(Ω/K) →ₜ* Gal(E/K) :=
    ⟨AlgEquiv.restrictNormalHom E, InfiniteGalois.restrictNormalHom_continuous E⟩
  exact TopologicalAbelianization.lift_mk f σ

/-- Precomposing abelianized restriction to `E` with the quotient map recovers Galois
restriction. -/
@[simp]
theorem abelianizationRestrictNormal_comp_quotientMk (E : IntermediateField K Ω)
    [IsAbelianGalois K E] :
    (E.abelianizationRestrictNormal : _ →* _).comp
        (QuotientGroup.mk' (commutator Gal(Ω/K)).topologicalClosure) =
      AlgEquiv.restrictNormalHom E :=
  MonoidHom.ext (E.abelianizationRestrictNormal_mk)

end IntermediateField

namespace TauCeti

open IntermediateField

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]

/-- The **maximal abelian extension** `K^{ab}` of `K` in `Ω`: the compositum of all intermediate
fields of `Ω/K` that are abelian Galois over `K`. -/
def maximalAbelianExtension : IntermediateField K Ω :=
  ⨆ E : {E : IntermediateField K Ω // IsAbelianGalois K E}, (E : IntermediateField K Ω)

/-- The maximal abelian extension is the compositum of the abelian Galois subextensions. -/
theorem maximalAbelianExtension_def :
    maximalAbelianExtension K Ω =
      ⨆ E : {E : IntermediateField K Ω // IsAbelianGalois K E}, (E : IntermediateField K Ω) :=
  -- `(rfl)`, not `rfl`: keep the body opaque while exporting this equation across modules.
  (rfl)

variable {K Ω}

/-- Every abelian Galois subextension lies in the maximal abelian extension. -/
theorem _root_.IntermediateField.le_maximalAbelianExtension (E : IntermediateField K Ω)
    [IsAbelianGalois K E] : E ≤ maximalAbelianExtension K Ω :=
  le_iSup (fun E : {E : IntermediateField K Ω // IsAbelianGalois K E} ↦ (E : IntermediateField K Ω))
    ⟨E, ‹_›⟩

variable (K Ω) in
/-- **The maximal abelian extension is abelian Galois.** -/
instance isAbelianGalois_maximalAbelianExtension :
    IsAbelianGalois K (maximalAbelianExtension K Ω) := by
  have : ∀ E : {E : IntermediateField K Ω // IsAbelianGalois K E},
      IsAbelianGalois K (E : IntermediateField K Ω) := fun E ↦ E.property
  rw [maximalAbelianExtension_def]
  infer_instance

/-- **The maximal abelian extension is the largest abelian Galois subextension**: an intermediate
field lies in it exactly when it is abelian Galois over `K`. -/
theorem le_maximalAbelianExtension_iff {E : IntermediateField K Ω} :
    E ≤ maximalAbelianExtension K Ω ↔ IsAbelianGalois K E :=
  ⟨fun h ↦ .of_algHom (IntermediateField.inclusion h), fun _ ↦ le_maximalAbelianExtension E⟩

/-- An element lies in the maximal abelian extension exactly when it lies in some intermediate
field that is abelian Galois over `K`. -/
theorem mem_maximalAbelianExtension_iff {x : Ω} :
    x ∈ maximalAbelianExtension K Ω ↔ ∃ E : IntermediateField K Ω, IsAbelianGalois K E ∧ x ∈ E :=
  ⟨fun hx ↦ ⟨_, inferInstance, hx⟩, fun ⟨E, _, hx⟩ ↦ le_maximalAbelianExtension E hx⟩

variable (K Ω) in
/-- The maximal abelian extension lies in the separable closure of `K` in `Ω`. -/
theorem maximalAbelianExtension_le_separableClosure :
    maximalAbelianExtension K Ω ≤ separableClosure K Ω :=
  le_separableClosure K Ω _

/-! ### The Galois correspondence for the maximal abelian extension -/

section Normal

variable [Normal K Ω]

variable (K Ω) in
/-- The separable part of the fixed field of the closed commutator subgroup of `Gal(Ω/K)` is an
abelian Galois extension of `K`. -/
theorem isAbelianGalois_fixedField_inf_separableClosure :
    IsAbelianGalois K ↥(fixedField (commutator Gal(Ω/K)).topologicalClosure ⊓
      separableClosure K Ω) := by
  set C := (commutator Gal(Ω/K)).topologicalClosure
  set M := fixedField C ⊓ separableClosure K Ω
  -- `M` is normal because the closed commutator subgroup is a normal subgroup, and abelian
  -- because restricting to it kills every commutator.
  have : Algebra.IsSeparable K M := (le_separableClosure_iff K Ω M).mp inf_le_right
  have : Normal K M := normal_inf (F := K) (K := Ω) _ _
  have : IsGalois K M := ⟨⟩
  have hker : C ≤ (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) M).ker := by
    rw [IntermediateField.restrictNormalHom_ker, fixingSubgroup_inf_separableClosure,
      fixingSubgroup_fixedField (Subgroup.isClosed_topologicalClosure _)]
  refine { is_comm := ⟨fun a b ↦ ?_⟩ }
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω a
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω b
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact hker (Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top σ) (Subgroup.mem_top τ)))

variable (K Ω) in
/-- **The maximal abelian extension corresponds to the closed commutator subgroup**: for `Ω/K`
normal, the subgroup of `Gal(Ω/K)` fixing `K^{ab}` is the topological closure of the commutator
subgroup. -/
theorem fixingSubgroup_maximalAbelianExtension :
    (maximalAbelianExtension K Ω).fixingSubgroup = (commutator Gal(Ω/K)).topologicalClosure := by
  set C := (commutator Gal(Ω/K)).topologicalClosure
  refine le_antisymm ?_ ?_
  · -- The separable part of the fixed field of `C` is abelian Galois, hence lies in `K^{ab}`.
    have := isAbelianGalois_fixedField_inf_separableClosure K Ω
    calc (maximalAbelianExtension K Ω).fixingSubgroup
        ≤ (fixedField C ⊓ separableClosure K Ω).fixingSubgroup :=
          fixingSubgroup_antitone (le_maximalAbelianExtension _)
      _ = C := by
          rw [fixingSubgroup_inf_separableClosure,
            fixingSubgroup_fixedField (Subgroup.isClosed_topologicalClosure _)]
  · -- Restriction to `K^{ab}` lands in a commutative group, so its kernel, a closed subgroup,
    -- contains every commutator.
    refine (commutator Gal(Ω/K)).topologicalClosure_minimal ?_
      (fixingSubgroup_isClosed_of_isAlgebraic _)
    rw [← IntermediateField.restrictNormalHom_ker]
    exact Group.Abelianization.commutator_le_ker _

variable (K Ω) in
/-- **The maximal abelian extension is the separable part of the fixed field of the closed
commutator subgroup**, for `Ω/K` normal. The intersection with the separable closure cannot be
dropped in positive characteristic, where the fixed field also contains the purely inseparable
closure of `K` in `Ω`. -/
theorem maximalAbelianExtension_eq_fixedField_inf_separableClosure :
    maximalAbelianExtension K Ω =
      fixedField (commutator Gal(Ω/K)).topologicalClosure ⊓ separableClosure K Ω := by
  have := isAbelianGalois_fixedField_inf_separableClosure K Ω
  refine le_antisymm (le_inf ?_ (maximalAbelianExtension_le_separableClosure K Ω))
    (le_maximalAbelianExtension _)
  rw [le_fixedField_iff_le_fixingSubgroup, fixingSubgroup_maximalAbelianExtension]

/-- **The field cut out by an abelian character is abelian.** For a Galois extension `Ω/K`, not
necessarily finite, and a homomorphism `ψ` from `Gal(Ω/K)` to a commutative group, the fixed field
of the kernel of `ψ` is an abelian Galois extension of `K`. The kernel need not be closed in the
Krull topology. -/
theorem _root_.IntermediateField.isAbelianGalois_fixedField_ker [Algebra.IsSeparable K Ω]
    {A : Type*} [CommGroup A] (ψ : Gal(Ω/K) →* A) :
    IsAbelianGalois K (fixedField ψ.ker) := by
  -- the fixed field lies in `K^{ab}`: the kernel contains the commutator subgroup, which has the
  -- same fixed field as its closure
  rw [← le_maximalAbelianExtension_iff, maximalAbelianExtension_eq_fixedField_inf_separableClosure,
    (separableClosure.eq_top_iff K Ω).mpr inferInstance, inf_top_eq, fixedField_topologicalClosure]
  exact fixedField_antitone (Group.Abelianization.commutator_le_ker ψ)

variable (K Ω) in
/-- **The Galois group of the maximal abelian extension is the topological abelianization**: for
`Ω/K` normal, restriction to `K^{ab}` induces an isomorphism of topological groups
`Gal(Ω/K) ⧸ closure [Gal(Ω/K), Gal(Ω/K)] ≃ₜ* Gal(K^{ab}/K)`. -/
def topologicalAbelianizationEquivMaximalAbelianExtension :
    TopologicalAbelianization Gal(Ω/K) ≃ₜ* Gal(maximalAbelianExtension K Ω/K) :=
  ((ContinuousMulEquiv.refl Gal(Ω/K)).quotientCongr _ _ (by
      rw [fixingSubgroup_maximalAbelianExtension]
      exact Subgroup.map_id _)).trans
    (quotientFixingSubgroupEquiv K Ω (maximalAbelianExtension K Ω))

/-- The isomorphism `Gal(Ω/K)^{ab} ≃ₜ* Gal(K^{ab}/K)` sends the class of `σ` to its restriction to
`K^{ab}`. -/
@[simp]
theorem _root_.AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk
    (σ : Gal(Ω/K)) :
    topologicalAbelianizationEquivMaximalAbelianExtension K Ω (σ : TopologicalAbelianization _) =
      AlgEquiv.restrictNormalHom (maximalAbelianExtension K Ω) σ := by
  rw [topologicalAbelianizationEquivMaximalAbelianExtension, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk, ContinuousMulEquiv.refl_apply,
    quotientFixingSubgroupEquiv_mk]

/-- The inverse isomorphism `Gal(K^{ab}/K) ≃ₜ* Gal(Ω/K)^{ab}` sends the restriction of `σ` to
`K^{ab}` back to the class of `σ`; with `AlgEquiv.restrictNormalHom_surjective` this computes it
on every element. -/
@[simp]
theorem _root_.AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_symm_restrictNormalHom
    (σ : Gal(Ω/K)) :
    (topologicalAbelianizationEquivMaximalAbelianExtension K Ω).symm
        (AlgEquiv.restrictNormalHom (maximalAbelianExtension K Ω) σ) =
      (σ : TopologicalAbelianization _) := by
  rw [ContinuousMulEquiv.symm_apply_eq,
    AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk]

/-- **Classes in `Gal(Ω/K)^ab` are detected on finite abelian subextensions.** For `Ω/K` normal,
two elements of the topological abelianization of `Gal(Ω/K)` are equal exactly when their
abelianized restrictions to every finite abelian Galois subextension `E/K` of `Ω/K` agree. -/
theorem _root_.TopologicalAbelianization.eq_iff_forall_abelianizationRestrictNormal_eq
    (a b : TopologicalAbelianization Gal(Ω/K)) :
    a = b ↔ ∀ (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E],
      E.abelianizationRestrictNormal a = E.abelianizationRestrictNormal b := by
  refine ⟨fun h E _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective b
  -- Compare the restrictions of `σ` and `τ` to `K^{ab}` at each of its elements `y`.
  refine (topologicalAbelianizationEquivMaximalAbelianExtension K Ω).injective ?_
  rw [AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk,
    AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk]
  refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
  -- `K(y)` is finite, and abelian as a subextension of an abelian extension containing `y`.
  obtain ⟨E, hE, hyE⟩ := mem_maximalAbelianExtension_iff.1 y.property
  have : IsAbelianGalois K K⟮(y : Ω)⟯ := .of_algHom (inclusion (adjoin_simple_le_iff.2 hyE))
  have : FiniteDimensional K K⟮(y : Ω)⟯ :=
    adjoin.finiteDimensional (Normal.isIntegral inferInstance (y : Ω))
  have hy := congrArg (fun g : Gal(K⟮(y : Ω)⟯/K) ↦ (g (AdjoinSimple.gen K (y : Ω)) : Ω))
    (h K⟮(y : Ω)⟯)
  simpa only [abelianizationRestrictNormal_mk, AlgEquiv.restrictNormalHom_apply,
    AdjoinSimple.coe_gen] using hy

end Normal

end TauCeti
