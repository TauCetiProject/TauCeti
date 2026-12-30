/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.IntermediateField.Algebraic
public import TauCeti.FieldTheory.IntermediateField.Lift
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# The absolute Galois group of a field, taken at its separable closure

For a normal extension `E/F` an automorphism of `E` is determined by, and determined on, the
separable closure of `F` in `E`: restriction

```
Gal(E/F) → Gal(separableClosure F E / F)
```

is an isomorphism of topological groups, `TauCeti.separableClosureRestrictEquiv`. Specialised to
`E = AlgebraicClosure F` this identifies Mathlib's `Field.absoluteGaloisGroup F`, defined through
the algebraic closure, with `TauCeti.AbsoluteGaloisGroup F = Gal(SeparableClosure F / F)`, which is
the carrier every Galois-cohomological statement is written against.

Which of the two closures is used is not a matter of taste.
`TauCeti.mem_perfectClosure_iff_fixed` says
that the elements of a normal `E/F` fixed by every `F`-automorphism are exactly the elements purely
inseparable over `F`. So for an imperfect `F` the fixed field of `Field.absoluteGaloisGroup F` is
the purely inseparable closure of `F` and not `F` itself, while over the separable closure
`InfiniteGalois.mem_range_algebraMap_iff_fixed` gives the fixed field `F` that a Galois descent
argument needs. The two groups are nonetheless the same topological group, which is what lets a
property of the group and its topology alone be read off for one from the other.

Only such properties transport along the isomorphism as they stand; a statement mentioning the
extension, its intermediate fields or the action on `E` has to be translated first. Both happen
here. Compactness of a Galois group is transported unchanged, so `Gal(E/F)` is profinite for `E/F`
merely normal. The fundamental theorem is translated: the closed subgroups of `Gal(E/F)` are the
fixing subgroups, and they correspond to the intermediate fields of `separableClosure F E / F`.
Intermediate fields of `E` outside the separable closure are not seen by any fixing subgroup, by
`IntermediateField.fixingSubgroup_inf_separableClosure`, which is why the correspondence is
indexed by the separable closure.

## Main definitions and results

* `TauCeti.AbsoluteGaloisGroup K`: the automorphisms of a separable closure of `K`.
* `TauCeti.separableClosureRestrictEquiv`: restriction to the separable closure is an isomorphism
  of topological groups, for any normal extension.
* `IntermediateField.fixingSubgroupSeparableClosureRestrictEquiv`: restriction identifies the
  fixing subgroups of a separable intermediate field in the extension and its separable closure.
* `TauCeti.absoluteGaloisGroupRestrictEquiv`: its specialisation comparing
  `Field.absoluteGaloisGroup K` with `TauCeti.AbsoluteGaloisGroup K`.
* `TauCeti.restrictNormalHom_inclusion_absoluteGaloisGroupRestrictEquiv`: restricting along this
  comparison to a Galois intermediate field `M` is restricting to `M`.
* `IntermediateField.fixedField_fixingSubgroup_inf_separableClosure`: an intermediate field
  inside the separable closure is the separable part of the fixed field of its fixing subgroup.
* `TauCeti.fixingSubgroup_fixedField`: every closed subgroup is a fixing subgroup.
* `TauCeti.intermediateFieldEquivClosedSubgroup`: the fundamental theorem of Galois theory for a
  normal extension.
* `TauCeti.mem_perfectClosure_iff_fixed`: the fixed field of `Gal(E/F)` for a normal
  extension `E/F` is the relative perfect closure of `F` in `E`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. VI §1, for the
  convention that the absolute Galois group of a field is taken at its separable closure.
-/

public section

noncomputable section

namespace TauCeti

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

section Normal

variable [Normal F E]

/-! ### Restriction to the separable closure -/

omit [Normal F E] in
/-- An `F`-automorphism of an algebraic extension `E/F` that is the identity on the separable
closure is the identity: the remaining extension is purely inseparable. Normality of the
separable closure is needed to form `restrictNormalHom`; `E/F` itself need not be normal. -/
theorem _root_.AlgEquiv.restrictNormalHom_separableClosure_injective
    [Algebra.IsAlgebraic F E] [Normal F (separableClosure F E)] :
    Function.Injective
      (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) (separableClosure F E)) := by
  rw [← MonoidHom.ker_eq_bot_iff, IntermediateField.restrictNormalHom_ker]
  have h : Subsingleton Gal(E/(separableClosure F E)) :=
    AlgEquiv.coe_toAlgHom_injective.subsingleton
  have h' : Subsingleton (separableClosure F E).fixingSubgroup :=
    (IntermediateField.fixingSubgroupEquiv _).toEquiv.subsingleton
  exact Subgroup.eq_bot_of_subsingleton _

variable {F E}

omit [Normal F E] in
/-- A homomorphism into `Gal(E/F)` lifting the automorphisms of the separable closure is
continuous.

This is the criterion the inverse of `separableClosureRestrictEquiv` is checked against, and it is
where the topologies are compared: the fixing subgroup of a finite subextension `M` of `E` is
pulled back to the fixing subgroup of `M ∩ separableClosure F E`, which by
`IntermediateField.fixingSubgroup_inf_separableClosure` cuts out the same automorphisms of `E`
as `M` does. -/
private theorem continuous_of_algebraMap_comm (s : Gal(separableClosure F E/F) → Gal(E/F))
    (hmul : ∀ a b, s (a * b) = s a * s b)
    (hs : ∀ (τ : Gal(separableClosure F E/F)) (y : separableClosure F E),
      s τ (algebraMap (separableClosure F E) E y) =
        algebraMap (separableClosure F E) E (τ y)) :
    Continuous s := by
  refine continuous_of_continuousAt_one (MonoidHom.mk' s hmul)
    (continuousAt_def.mpr fun N hN ↦ ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨M, hM, hMN⟩ := hN
  have : FiniteDimensional F M := hM
  rw [krullTopology_mem_nhds_one_iff]
  -- `M.comap g` is `M ∩ separableClosure F E`.
  set g : separableClosure F E →ₐ[F] E := IsScalarTower.toAlgHom F _ E
  refine ⟨M.comap g, inferInstance, fun τ hτ ↦ hMN ?_⟩
  -- It is enough that `s τ` fix that intersection, on which it acts through `τ`.
  rw [SetLike.mem_coe, ← IntermediateField.fixingSubgroup_inf_separableClosure M,
    IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨hxM, hxS⟩ := IntermediateField.mem_inf.mp hx
  have hτx : τ ⟨x, hxS⟩ = ⟨x, hxS⟩ :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ ⟨x, hxS⟩ hxM
  simpa [hτx] using hs τ ⟨x, hxS⟩

variable (F E)

/-- Restriction to the separable closure as a group isomorphism, for a normal extension `E/F`.

This is the underlying multiplicative equivalence of `separableClosureRestrictEquiv`, named so
that the structure field and the inverse-continuity proof below refer to one and the same term
rather than to two separately built copies identified by definitional unfolding. -/
private def separableClosureRestrictMulEquiv : Gal(E/F) ≃* Gal(separableClosure F E/F) :=
  MulEquiv.ofBijective (AlgEquiv.restrictNormalHom (separableClosure F E))
    ⟨AlgEquiv.restrictNormalHom_separableClosure_injective F E,
      AlgEquiv.restrictNormalHom_surjective E⟩

/-- **Restriction to the separable closure is an isomorphism of topological groups**
`Gal(E/F) ≃ₜ* Gal(separableClosure F E / F)`, for a normal extension `E/F`. -/
def separableClosureRestrictEquiv : Gal(E/F) ≃ₜ* Gal(separableClosure F E/F) where
  __ := separableClosureRestrictMulEquiv F E
  continuous_toFun := InfiniteGalois.restrictNormalHom_continuous _
  continuous_invFun :=
    continuous_of_algebraMap_comm (separableClosureRestrictMulEquiv F E).symm
      (map_mul _) fun τ y ↦ by
        conv_rhs => rw [← (separableClosureRestrictMulEquiv F E).apply_symm_apply τ]
        exact (AlgEquiv.restrictNormal_commutes _ _ y).symm

variable {F E}

/-- The isomorphism `separableClosureRestrictEquiv` is the restriction map
`AlgEquiv.restrictNormalHom`, which is what identifies it with the map Mathlib's API is about. -/
theorem separableClosureRestrictEquiv_apply (σ : Gal(E/F)) :
    separableClosureRestrictEquiv F E σ = AlgEquiv.restrictNormalHom (separableClosure F E) σ :=
  (rfl)

/-- In a normal extension `E/F`, if `M` is contained in `separableClosure F E`, restriction to
`separableClosure F E` identifies the subgroup fixing `M` with the subgroup fixing the intermediate
field `restrict hM` inside that closure. -/
def _root_.IntermediateField.fixingSubgroupSeparableClosureRestrictEquiv
    (M : IntermediateField F E) (hM : M ≤ separableClosure F E) :
    ↥M.fixingSubgroup ≃ₜ* ↥(IntermediateField.restrict hM).fixingSubgroup :=
  let e := separableClosureRestrictEquiv F E
  let S := (IntermediateField.restrict hM).fixingSubgroup
  have he : e.toMulEquiv.toMonoidHom = AlgEquiv.restrictNormalHom (separableClosure F E) :=
    MonoidHom.ext separableClosureRestrictEquiv_apply
  have hcomap : M.fixingSubgroup = S.comap e.toMulEquiv.toMonoidHom := calc
    M.fixingSubgroup = (IntermediateField.lift (IntermediateField.restrict hM)).fixingSubgroup :=
      congrArg IntermediateField.fixingSubgroup (IntermediateField.lift_restrict hM).symm
    _ = S.comap (AlgEquiv.restrictNormalHom (separableClosure F E)) :=
      IntermediateField.map_fixingSubgroup (E' := E) (IntermediateField.restrict hM)
    _ = _ := congrArg (fun f ↦ S.comap f) he.symm
  have hmap : M.fixingSubgroup.map e.toMulEquiv.toMonoidHom = S :=
    (congrArg (Subgroup.map e.toMulEquiv.toMonoidHom) hcomap).trans
      (Subgroup.map_comap_eq_self_of_surjective (f := e.toMulEquiv.toMonoidHom) e.surjective S)
  e.ofSubgroups M.fixingSubgroup S hmap

/-- The fixing-subgroup comparison acts by restriction to the separable closure. -/
@[simp]
theorem _root_.IntermediateField.fixingSubgroupSeparableClosureRestrictEquiv_apply_coe
    (M : IntermediateField F E) (hM : M ≤ separableClosure F E) (g : ↥M.fixingSubgroup) :
    (M.fixingSubgroupSeparableClosureRestrictEquiv hM g :
      Gal(separableClosure F E/F)) = separableClosureRestrictEquiv F E g := by
  exact ContinuousMulEquiv.coe_ofSubgroups_apply _ _ _

/-- The inverse fixing-subgroup comparison extends the automorphism to the normal extension. -/
@[simp]
theorem _root_.IntermediateField.fixingSubgroupSeparableClosureRestrictEquiv_symm_apply_coe
    (M : IntermediateField F E) (hM : M ≤ separableClosure F E)
    (g : ↥(IntermediateField.restrict hM).fixingSubgroup) :
    ((M.fixingSubgroupSeparableClosureRestrictEquiv hM).symm g : Gal(E/F)) =
      (separableClosureRestrictEquiv F E).symm g := by
  exact ContinuousMulEquiv.coe_ofSubgroups_symm_apply _ _ _
/-- Restricting `σ : Gal(E/F)` to the separable closure does not move elements: the image of
`x ∈ separableClosure F E` under `separableClosureRestrictEquiv F E σ` is `σ x`, computed in `E`. -/
@[simp]
theorem coe_separableClosureRestrictEquiv_apply (σ : Gal(E/F)) (x : separableClosure F E) :
    (separableClosureRestrictEquiv F E σ x : E) = σ x :=
  AlgEquiv.restrictNormal_commutes _ _ x

/-- The automorphism of `E` extending `τ : Gal(separableClosure F E/F)` agrees with `τ` on the
separable closure. -/
@[simp]
theorem separableClosureRestrictEquiv_symm_apply_coe (τ : Gal(separableClosure F E/F))
    (x : separableClosure F E) :
    (separableClosureRestrictEquiv F E).symm τ (x : E) = (τ x : E) := by
  conv_rhs => rw [← (separableClosureRestrictEquiv F E).apply_symm_apply τ]
  exact (coe_separableClosureRestrictEquiv_apply _ x).symm

/-! ### The profinite structure -/

variable (F E)

/-- **The Galois group of a normal extension is compact**, hence, the Krull topology being
totally separated, a profinite group: `ProfiniteGrp.of Gal(E/F)`. Mathlib has compactness for a
Galois extension, and restriction to the separable closure carries it over. -/
instance : CompactSpace Gal(E/F) :=
  (separableClosureRestrictEquiv F E).toHomeomorph.symm.compactSpace

variable {F E}

/-! ### The Galois correspondence -/

/-- **An intermediate field of the separable closure is the part of the fixed field of its fixing
subgroup that lies in the separable closure.** The fixed field itself can be larger, because a
fixing subgroup does not see the purely inseparable elements of `E` outside the separable closure;
in the extreme case `M = ⊥` it is all of `perfectClosure F E`, by
`TauCeti.mem_perfectClosure_iff_fixed`. It is the intersection that is pinned down here, and that
is what makes the correspondence below an order isomorphism. -/
theorem _root_.IntermediateField.fixedField_fixingSubgroup_lift_inf_separableClosure
    (M : IntermediateField F (separableClosure F E)) :
    IntermediateField.fixedField (IntermediateField.lift M).fixingSubgroup ⊓
        separableClosure F E = IntermediateField.lift M := by
  have hcomap : (IntermediateField.lift M).fixingSubgroup = _ :=
    IntermediateField.map_fixingSubgroup (E' := E) M
  rw [InfiniteGalois.restrict_fixedField, hcomap,
    Subgroup.map_comap_eq_self_of_surjective (AlgEquiv.restrictNormalHom_surjective E),
    InfiniteGalois.fixedField_fixingSubgroup]

/-- **An intermediate field of `E` inside the separable closure is the separable part of the fixed
field of its fixing subgroup.** This is
`IntermediateField.fixedField_fixingSubgroup_lift_inf_separableClosure` for a field given as an
intermediate field of `E` rather than of the separable closure; it applies, for instance, to any
intermediate field that is separable over `F`, by `le_separableClosure`. -/
theorem _root_.IntermediateField.fixedField_fixingSubgroup_inf_separableClosure
    {M : IntermediateField F E} (hM : M ≤ separableClosure F E) :
    IntermediateField.fixedField M.fixingSubgroup ⊓ separableClosure F E = M := by
  simpa only [IntermediateField.lift_restrict] using
    IntermediateField.fixedField_fixingSubgroup_lift_inf_separableClosure
      (IntermediateField.restrict hM)

/-- For a separable intermediate field `N` of a normal extension, containment in an arbitrary
intermediate field `M` is equivalent to reverse containment of their fixing subgroups. -/
theorem _root_.IntermediateField.fixingSubgroup_le_iff_of_le_separableClosure
    {M N : IntermediateField F E} (hN : N ≤ separableClosure F E) :
    M.fixingSubgroup ≤ N.fixingSubgroup ↔ N ≤ M := by
  refine ⟨fun h ↦ ?_, fun h ↦ IntermediateField.fixingSubgroup_antitone h⟩
  have hM := IntermediateField.fixedField_fixingSubgroup_inf_separableClosure
    (inf_le_right : M ⊓ separableClosure F E ≤ separableClosure F E)
  rw [IntermediateField.fixingSubgroup_inf_separableClosure] at hM
  calc
    N = IntermediateField.fixedField N.fixingSubgroup ⊓ separableClosure F E :=
      (IntermediateField.fixedField_fixingSubgroup_inf_separableClosure hN).symm
    _ ≤ IntermediateField.fixedField M.fixingSubgroup ⊓ separableClosure F E :=
      inf_le_inf_right _ (IntermediateField.fixedField_le h)
    _ = M ⊓ separableClosure F E := hM
    _ ≤ M := inf_le_left

/-- **A closed subgroup of `Gal(E/F)` is the fixing subgroup of its fixed field**, for `E/F`
normal. -/
theorem fixingSubgroup_fixedField {H : Subgroup Gal(E/F)}
    (hH : IsClosed (H : Set Gal(E/F))) :
    (IntermediateField.fixedField H).fixingSubgroup = H := by
  set H' := H.map (AlgEquiv.restrictNormalHom (separableClosure F E)) with hH'
  have hmap : IsClosed ((H' : Subgroup Gal(separableClosure F E/F)) :
      Set Gal(separableClosure F E/F)) := by
    rw [hH', Subgroup.coe_map]
    exact (separableClosureRestrictEquiv F E).toHomeomorph.isClosedMap _ hH
  have hcomap : (IntermediateField.lift (IntermediateField.fixedField H')).fixingSubgroup = _ :=
    IntermediateField.map_fixingSubgroup (E' := E) _
  rw [← IntermediateField.fixingSubgroup_inf_separableClosure,
    InfiniteGalois.restrict_fixedField, hcomap,
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, hmap⟩,
    Subgroup.comap_map_eq_self_of_injective
      (AlgEquiv.restrictNormalHom_separableClosure_injective F E)]

/-- **The fundamental theorem of Galois theory in the ambient model.** For a normal extension
`E/F` the closed subgroups of `Gal(E/F)` correspond, inclusion-reversingly, to the intermediate
fields of the separable closure `separableClosure F E / F`; an intermediate field of `E` outside
the separable closure has the same fixing subgroup as its separable part. -/
def intermediateFieldEquivClosedSubgroup :
    IntermediateField F (separableClosure F E) ≃o (ClosedSubgroup Gal(E/F))ᵒᵈ where
  toFun M := ⟨(IntermediateField.lift M).fixingSubgroup,
    IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic _⟩
  invFun H := IntermediateField.restrict
    (inf_le_right : IntermediateField.fixedField H.toSubgroup ⊓ _ ≤ separableClosure F E)
  left_inv M := IntermediateField.lift_injective _ <| by
    rw [IntermediateField.lift_restrict,
      IntermediateField.fixedField_fixingSubgroup_lift_inf_separableClosure]
  right_inv H := by
    apply ClosedSubgroup.toSubgroup_injective
    dsimp only
    rw [IntermediateField.lift_restrict, IntermediateField.fixingSubgroup_inf_separableClosure,
      fixingSubgroup_fixedField H.isClosed']
  map_rel_iff' {M₁ M₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ IntermediateField.fixingSubgroup_le
      ((IntermediateField.gc_map_comap _).monotone_l h)⟩
    have h₁ : IntermediateField.lift M₁ ≤ IntermediateField.lift M₂ := by
      rw [← IntermediateField.fixedField_fixingSubgroup_lift_inf_separableClosure M₂]
      exact le_inf ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr h)
        (IntermediateField.lift_le M₁)
    exact IntermediateField.lift_le_lift_iff.mp h₁

/-- The correspondence sends an intermediate field to the fixing subgroup of its lift. -/
@[simp]
theorem intermediateFieldEquivClosedSubgroup_apply
    (M : IntermediateField F (separableClosure F E)) :
    (OrderDual.ofDual (intermediateFieldEquivClosedSubgroup (F := F) (E := E) M)).toSubgroup =
      (IntermediateField.lift M).fixingSubgroup :=
  (rfl)

/-- The inverse of the correspondence sends a closed subgroup to its fixed field, restricted to
the separable closure. -/
@[simp]
theorem intermediateFieldEquivClosedSubgroup_symm_apply (H : ClosedSubgroup Gal(E/F)) :
    (intermediateFieldEquivClosedSubgroup (F := F) (E := E)).symm H =
      IntermediateField.restrict
        (inf_le_right : IntermediateField.fixedField H.toSubgroup ⊓ _ ≤ separableClosure F E) :=
  (rfl)

/-! ### The fixed field of a normal extension -/

/-- **The fixed field of `Gal(E/F)` for a normal extension `E/F` is the relative perfect closure**
of `F` in `E`, and not `F`. The two agree exactly when `E/F` has no nontrivial purely inseparable
part, so for `E` an algebraic closure they agree exactly when `F` is perfect. -/
theorem mem_perfectClosure_iff_fixed {x : E} :
    x ∈ perfectClosure F E ↔ ∀ σ : Gal(E/F), σ x = x := by
  have hSq : ExpChar (separableClosure F E) (ringExpChar F) :=
    expChar_of_injective_algebraMap (algebraMap F (separableClosure F E)).injective _
  refine ⟨fun hx σ ↦ ?_, fun hx ↦ ?_⟩
  · -- `perfectClosure F E` is purely inseparable over `F`, so `σ` and the inclusion are the same
    -- `F`-algebra map on it.
    exact AlgHom.congr_fun
      (Subsingleton.elim (σ.toAlgHom.comp (perfectClosure F E).val) (perfectClosure F E).val)
      ⟨x, hx⟩
  · -- Push `x` into the separable closure by a `q`-th power, where the fixed field is `F`.
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure F E) (ringExpChar F) x
    have hfix : ∀ τ : Gal(separableClosure F E/F), τ y = y := fun τ ↦ by
      have h2 : (separableClosureRestrictEquiv F E).symm τ
          (algebraMap (separableClosure F E) E y) = algebraMap (separableClosure F E) E y := by
        rw [hy, map_pow, hx]
      rw [IntermediateField.algebraMap_apply, separableClosureRestrictEquiv_symm_apply_coe] at h2
      exact Subtype.ext h2
    obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hfix
    exact (mem_perfectClosure_iff_pow_mem (F := F) (E := E) (ringExpChar F)).mpr
      ⟨n, b, by rw [IsScalarTower.algebraMap_apply F (separableClosure F E) E, hb, hy]⟩

end Normal

/-! ### The absolute Galois group -/

variable (K : Type*) [Field K]

/-- The absolute Galois group of `K`: the group of automorphisms of a separable closure of `K`.

This, rather than Mathlib's `Field.absoluteGaloisGroup`, is the group Galois cohomology is stated
at, because it is `Kˢ` and not an algebraic closure whose invariants are `K` for every `K`. It is
an abbreviation so that the Krull topology, the profinite structure and the action on `Kˢ` are the
ones Mathlib already provides for `Gal(E/F)`; `absoluteGaloisGroupRestrictEquiv` compares it with
`Field.absoluteGaloisGroup`. -/
abbrev AbsoluteGaloisGroup := Gal(SeparableClosure K/K)

/-- **Mathlib's absolute Galois group and `AbsoluteGaloisGroup` are the same topological group**:
restricting an automorphism of an algebraic closure of `K` to the separable closure is an
isomorphism `Field.absoluteGaloisGroup K ≃ₜ* AbsoluteGaloisGroup K`.

Its forward map is restriction, `absoluteGaloisGroupRestrictEquiv_apply`, and both directions are
computed on elements of `SeparableClosure K` by `coe_absoluteGaloisGroupRestrictEquiv_apply` and
`absoluteGaloisGroupRestrictEquiv_symm_apply_coe`. Those lemmas are stated on applications rather
than on the isomorphisms themselves, because `Field.absoluteGaloisGroup K` carries its own derived
group and topology instances, so an equation between the isomorphisms is not usable by `rw`.
Closed subgroups and their normal quotients transport along this comparison through
`ContinuousMulEquiv.closedSubgroupOrderIso` and `ContinuousMulEquiv.quotientCongr`. -/
def absoluteGaloisGroupRestrictEquiv :
    Field.absoluteGaloisGroup K ≃ₜ* AbsoluteGaloisGroup K :=
  separableClosureRestrictEquiv K (AlgebraicClosure K)

/-- The comparison isomorphism is the restriction map `AlgEquiv.restrictNormalHom`, which is what
identifies it with the map Mathlib's API is about. -/
theorem absoluteGaloisGroupRestrictEquiv_apply (σ : Gal(AlgebraicClosure K/K)) :
    absoluteGaloisGroupRestrictEquiv K σ =
      AlgEquiv.restrictNormalHom (separableClosure K (AlgebraicClosure K)) σ :=
  (rfl)

/-- For a Galois intermediate field `M` of `AlgebraicClosure K / K`, restricting the image of `σ` in
`AbsoluteGaloisGroup K` along the inclusion of `M` in the separable closure is restricting `σ` to
`M`. -/
@[simp]
theorem restrictNormalHom_inclusion_absoluteGaloisGroupRestrictEquiv
    (M : IntermediateField K (AlgebraicClosure K)) [IsGalois K M]
    (σ : Gal(AlgebraicClosure K/K)) :
    (IntermediateField.inclusion (le_separableClosure K (AlgebraicClosure K) M)).restrictNormalHom
        (absoluteGaloisGroupRestrictEquiv K σ) = AlgEquiv.restrictNormalHom M σ := by
  rw [absoluteGaloisGroupRestrictEquiv_apply K σ]
  exact IntermediateField.restrictNormalHom_inclusion _ σ

/-- An automorphism of an algebraic closure of `K` and its image in `AbsoluteGaloisGroup K` take
the same value on an element of `SeparableClosure K`, computed in the algebraic closure. -/
@[simp]
theorem coe_absoluteGaloisGroupRestrictEquiv_apply (σ : Gal(AlgebraicClosure K/K))
    (x : SeparableClosure K) :
    (absoluteGaloisGroupRestrictEquiv K σ x : AlgebraicClosure K) = σ x :=
  coe_separableClosureRestrictEquiv_apply _ x

/-- The automorphism of `AlgebraicClosure K` extending `τ : AbsoluteGaloisGroup K` agrees with `τ`
on `SeparableClosure K`; this is what computes the inverse of the comparison isomorphism.

The coercion to a function carries its type argument explicitly because
`Field.absoluteGaloisGroup K` is a plain definition, so elaboration does not see an element of it
as a function on `AlgebraicClosure K` on its own. -/
@[simp]
theorem absoluteGaloisGroupRestrictEquiv_symm_apply_coe (τ : AbsoluteGaloisGroup K)
    (x : SeparableClosure K) :
    DFunLike.coe (F := Gal(AlgebraicClosure K/K)) ((absoluteGaloisGroupRestrictEquiv K).symm τ)
        (x : AlgebraicClosure K) = (τ x : AlgebraicClosure K) :=
  separableClosureRestrictEquiv_symm_apply_coe _ x

/-- `Field.absoluteGaloisGroup K` is compact. It is a type of its own rather than a notation for
`Gal(AlgebraicClosure K/K)`, so the instance has to be transported by hand. -/
instance : CompactSpace (Field.absoluteGaloisGroup K) :=
  inferInstanceAs (CompactSpace Gal(AlgebraicClosure K/K))

/-- `Field.absoluteGaloisGroup K` is totally separated, hence totally disconnected and Hausdorff.
With compactness this makes it a profinite group, `ProfiniteGrp.of (Field.absoluteGaloisGroup K)`.
-/
instance : TotallySeparatedSpace (Field.absoluteGaloisGroup K) :=
  inferInstanceAs (TotallySeparatedSpace Gal(AlgebraicClosure K/K))

-- the two instances above are what make the profinite group object available
example : ProfiniteGrp := ProfiniteGrp.of (Field.absoluteGaloisGroup K)

/-- The absolute Galois group of a separably closed field is trivial. -/
instance [IsSepClosed K] : Subsingleton (AbsoluteGaloisGroup K) := by
  have hbot : separableClosure K (AlgebraicClosure K) = ⊥ :=
    (IsSepClosed.separableClosure_eq_bot_iff K (AlgebraicClosure K)).mpr ‹_›
  refine ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ ?_⟩
  have hxb : (x : AlgebraicClosure K) ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
    rw [← hbot]; exact x.property
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hxb
  have hx : x = algebraMap K _ y := Subtype.ext hy.symm
  rw [hx, AlgEquiv.commutes, AlgEquiv.commutes]

end TauCeti
