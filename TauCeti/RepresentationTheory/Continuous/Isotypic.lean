/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.OfModule

/-!
# Isotypic components of continuous representations of a finite group

Let `G` be a group whose group algebra `k[G]` is semisimple; by Maschke's theorem this holds for a
finite group whose order is invertible in the field `k`. For every irreducible representation `σ` of
`G` an element `e_σ` of `k[G]` acts as the identity on the irreducible representations equivalent
to `σ` and as zero on all others (`Representation.isotypicIdempotent`). It therefore acts on every
representation, of any dimension, as the projection onto the `σ`-isotypic component. The field `k`
need not be algebraically closed; for `k = ℝ` the irreducible representations may be of complex or
quaternionic type, and no character formula is used.

On a representation by continuous linear maps, `e_σ` acts by a finite combination of these maps,
hence continuously (`ContRepresentation.isotypicProjection`). So the isotypic components are closed
(`ContRepresentation.isClosed_isotypicComponent`), and for a finite complete family `σ i` of
irreducible representations the space is the topological direct sum of its isotypic components
(`ContRepresentation.isotypicEquivPi`). A continuous intertwining map is block diagonal for these
decompositions (`ContIntertwiningMap.isotypicMap`,
`ContIntertwiningMap.isotypicEquivPi_apply_eq_piMap`).

`ContRepresentation.isotypicProjector` is the projection given by the character of `σ`, for
finite-dimensional continuous representations of a compact group over an algebraically closed field.

## Main definitions

* `Representation.IsCompleteIrreducibleFamily`: a family of pairwise inequivalent irreducible
  representations containing every irreducible representation up to equivalence.
* `Representation.isotypicIdempotent`: the element `e_σ` of the group algebra.
* `ContRepresentation.isotypicProjection`: the continuous projection onto the isotypic component.
* `ContRepresentation.isotypicEquivPi`: the decomposition into isotypic components.
* `ContIntertwiningMap.isotypicMap`: the block of an intertwining map at `σ`.

## Main results

* `Representation.exists_isCompleteIrreducibleFamily`: finite complete families exist.
* `Representation.isotypicComponent_congr`: equivalent representations have the same isotypic
  component.
* `Representation.mem_isotypicComponent_iff_isotypicIdempotent`: the isotypic component consists of
  the vectors fixed by `e_σ`.
* `ContRepresentation.isClosed_isotypicComponent`: isotypic components are closed.
* `ContIntertwiningMap.isotypicEquivPi_apply_eq_piMap`: intertwining maps are block diagonal.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.6.
-/

public section

noncomputable section

open scoped MonoidAlgebra

open TauCeti.Representation

namespace Representation

section Family

variable {k G ι : Type*} [Field k] [Monoid G] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module k (W i)]

/-- A family of representations `σ i` of `G` over `k` is a **complete family of irreducible
representations** if its members are irreducible and pairwise inequivalent and every simple left
ideal of the group algebra is isomorphic to one of them. When `k[G]` is semisimple every irreducible
representation is then equivalent to exactly one member
(`Representation.IsCompleteIrreducibleFamily.exists_nonempty_equiv`). -/
structure IsCompleteIrreducibleFamily (σ : ∀ i, Representation k G (W i)) : Prop where
  /-- The members of the family are irreducible. -/
  isIrreducible (i : ι) : (σ i).IsIrreducible
  /-- Equivalent members of the family are equal. -/
  eq_of_equiv (i j : ι) : Nonempty ((σ i).Equiv (σ j)) → i = j
  /-- Every simple left ideal of the group algebra belongs to a member of the family. -/
  exists_linearEquiv (I : Ideal k[G]) :
    IsSimpleModule k[G] I → ∃ i, Nonempty (I ≃ₗ[k[G]] (σ i).asModule)

variable {σ : ∀ i, Representation k G (W i)}

/-- When the group algebra is semisimple, every irreducible representation is equivalent to a member
of a complete family of irreducible representations. -/
theorem IsCompleteIrreducibleFamily.exists_nonempty_equiv [IsSemisimpleRing k[G]]
    (hσ : IsCompleteIrreducibleFamily σ) {V : Type*} [AddCommGroup V] [Module k V]
    (τ : Representation k G V) [τ.IsIrreducible] : ∃ i, Nonempty (τ.Equiv (σ i)) := by
  have : IsSimpleModule k[G] τ.asModule := (irreducible_iff_isSimpleModule_asModule τ).1 ‹_›
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule k[G] τ.asModule
  obtain ⟨i, ⟨e'⟩⟩ := hσ.exists_linearEquiv I (.congr e.symm)
  exact ⟨i, nonempty_equiv_iff.2 ⟨e.trans e'⟩⟩

variable (k G) in
/-- **A group with semisimple group algebra has a finite complete family of irreducible
representations**, consisting of left ideals of the group algebra. -/
theorem exists_isCompleteIrreducibleFamily [IsSemisimpleRing k[G]] :
    ∃ (n : ℕ) (I : Fin n → Ideal k[G]),
      IsCompleteIrreducibleFamily fun i ↦ ofModule' (k := k) (G := G) (I i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (isotypicComponents k[G] k[G])
  -- Choose a simple left ideal in each isotypic component of the group algebra.
  choose I hI hIe using fun i ↦ (e.symm i).property
  refine ⟨n, I, fun i ↦ (isIrreducible_ofModule'_iff _).2 (hI i), fun i j hij ↦ ?_, fun J hJ ↦ ?_⟩
  · obtain ⟨f⟩ := nonempty_equiv_iff.1 hij
    refine e.symm.injective (Subtype.ext ?_)
    rw [hIe, hIe]
    exact ((ofModule'AsModuleEquiv (I i)).symm.trans
      (f.trans (ofModule'AsModuleEquiv (I j)))).isotypicComponent_eq
  · refine ⟨e ⟨_, J, hJ, rfl⟩, ?_⟩
    have h := hIe (e ⟨_, J, hJ, rfl⟩)
    rw [e.symm_apply_apply] at h
    have := hI (e ⟨_, J, hJ, rfl⟩)
    obtain ⟨f⟩ := isIsotypicOfType_submodule_iff.1 (.isotypicComponent k[G] k[G] _) J
      (J.le_isotypicComponent.trans h.le)
    exact ⟨f.trans (ofModule'AsModuleEquiv _).symm⟩

end Family

section Congr

variable {k G V W W' : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W'] (ρ : Representation k G V)
  {σ : Representation k G W} {τ : Representation k G W'}

/-- Equivalent representations have the same isotypic component. -/
theorem isotypicComponent_congr (e : σ.Equiv τ) :
    ρ.isotypicComponent σ = ρ.isotypicComponent τ := by
  refine le_antisymm ((ρ.isotypicComponent_le_iff σ).2 ?_) ((ρ.isotypicComponent_le_iff τ).2 ?_)
  · rintro f _ ⟨w, rfl⟩
    simpa using apply_mem_isotypicComponent (f.comp e.symm.toIntertwiningMap) (e w)
  · rintro f _ ⟨w, rfl⟩
    simpa using apply_mem_isotypicComponent (f.comp e.toIntertwiningMap) (e.symm w)

end Congr

section Idempotent

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [IsSemisimpleRing k[G]] (ρ : Representation k G V) (σ : Representation k G W)

/-- **The isotypic idempotent** `e_σ` of a representation `σ`: an element of the semisimple group
algebra which acts as the identity on the irreducible representations equivalent to `σ` and as zero
on all other irreducible representations. For irreducible `σ` it acts on every representation as the
projection onto the `σ`-isotypic component
(`Representation.asAlgebraHom_isotypicIdempotent_mem`,
`Representation.mem_isotypicComponent_iff_isotypicIdempotent`). -/
def isotypicIdempotent : k[G] :=
  (IsSemisimpleModule.exists_forall_smul_eq_ite (R := k[G]) (M := k[G]) σ.asModule).choose

open scoped Classical in
/-- The isotypic idempotent of `σ` acts on a simple module over the group algebra as the identity if
the module is isomorphic to `σ` and as zero otherwise. -/
theorem isotypicIdempotent_smul {Y : Type*} [AddCommGroup Y] [Module k[G] Y]
    [IsSimpleModule k[G] Y] (y : Y) :
    σ.isotypicIdempotent • y = if Nonempty (σ.asModule ≃ₗ[k[G]] Y) then y else 0 :=
  IsSemisimpleRing.smul_eq_ite_of_forall_ideal _
    (IsSemisimpleModule.exists_forall_smul_eq_ite (R := k[G]) (M := k[G]) σ.asModule).choose_spec y

variable [σ.IsIrreducible]

/-- The isotypic idempotent of `σ` maps every representation into its `σ`-isotypic component. -/
theorem asAlgebraHom_isotypicIdempotent_mem (v : V) :
    ρ.asAlgebraHom σ.isotypicIdempotent v ∈ ρ.isotypicComponent σ := by
  have h := isotypicComponent.smul_mem_of_forall_smul_eq_ite (M := ρ.asModule)
    (fun T _ y ↦ σ.isotypicIdempotent_smul y) (ρ.asModuleEquiv.symm v)
  have hv : ρ.asModuleEquiv.symm (ρ.asAlgebraHom σ.isotypicIdempotent v) =
      σ.isotypicIdempotent • ρ.asModuleEquiv.symm v := by
    rw [LinearEquiv.symm_apply_eq, ρ.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
  rwa [mem_isotypicComponent_iff, hv]

variable {ρ σ} in
/-- **The isotypic component consists of the vectors fixed by the isotypic idempotent.** -/
theorem mem_isotypicComponent_iff_isotypicIdempotent {v : V} :
    v ∈ ρ.isotypicComponent σ ↔ ρ.asAlgebraHom σ.isotypicIdempotent v = v := by
  have : IsSimpleModule k[G] σ.asModule := (irreducible_iff_isSimpleModule_asModule σ).1 ‹_›
  rw [mem_isotypicComponent_iff, isotypicComponent.mem_iff_of_forall_smul_eq_ite
    (fun T _ y ↦ σ.isotypicIdempotent_smul y), ← ρ.asModuleEquiv.injective.eq_iff,
    ρ.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]

omit [σ.IsIrreducible] in
/-- The isotypic idempotent of `σ` is zero on the isotypic components of the irreducible
representations not equivalent to `σ`. -/
theorem asAlgebraHom_isotypicIdempotent_of_mem {W' : Type*} [AddCommGroup W'] [Module k W']
    {τ : Representation k G W'} [τ.IsIrreducible] (h : IsEmpty (σ.Equiv τ)) {v : V}
    (hv : v ∈ ρ.isotypicComponent τ) : ρ.asAlgebraHom σ.isotypicIdempotent v = 0 := by
  have : IsSimpleModule k[G] τ.asModule := (irreducible_iff_isSimpleModule_asModule τ).1 ‹_›
  refine (ρ.isotypicComponent_le_iff τ
    (P := LinearMap.ker (ρ.asAlgebraHom σ.isotypicIdempotent))).2 ?_ hv
  rintro f _ ⟨w, rfl⟩
  have h0 := σ.isotypicIdempotent_smul (τ.asModuleEquiv.symm w)
  rw [ite_eq_right (not_nonempty_iff.2 (isEmpty_equiv_iff.1 h)),
    ← τ.asModuleEquiv.injective.eq_iff, τ.asModuleEquiv_map_smul, map_zero,
    LinearEquiv.apply_symm_apply] at h0
  rw [LinearMap.mem_ker, IntertwiningMap.toLinearMap_apply, ← IntertwiningMap.apply_asAlgebraHom,
    h0, map_zero]

omit [σ.IsIrreducible] in
/-- For a finite complete family of irreducible representations, the actions of the isotypic
idempotents add up to the identity on every representation. -/
theorem IsCompleteIrreducibleFamily.sum_asAlgebraHom_isotypicIdempotent {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {σ : ∀ i, Representation k G (W i)} (hσ : IsCompleteIrreducibleFamily σ) (v : V) :
    ∑ i, ρ.asAlgebraHom (σ i).isotypicIdempotent v = v := by
  classical
  have := hσ.isIrreducible
  have : ρ.IsSemisimpleRepresentation :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).2 inferInstance
  have hv : v ∈ ⨆ i, ρ.isotypicComponent (σ i) :=
    ρ.iSup_isotypicComponent_eq_top (fun U _ ↦ hσ.exists_nonempty_equiv U.toRepresentation) ▸
      Submodule.mem_top
  refine Submodule.iSup_induction _
    (motive := fun v ↦ ∑ i, ρ.asAlgebraHom (σ i).isotypicIdempotent v = v) hv (fun i v hv ↦ ?_)
      (by simp) fun v v' hv hv' ↦ by simp [Finset.sum_add_distrib, hv, hv']
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)]
  · exact mem_isotypicComponent_iff_isotypicIdempotent.1 hv
  · exact ρ.asAlgebraHom_isotypicIdempotent_of_mem (σ j)
      (not_nonempty_iff.1 fun h ↦ hji (hσ.eq_of_equiv j i h)) hv

end Idempotent

end Representation

namespace ContRepresentation

variable {k G V V' W : Type*} [Field k] [Monoid G] [IsSemisimpleRing k[G]]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module k V]
  [ContinuousConstSMul k V] (π : ContRepresentation k G V)

section Single

variable [AddCommGroup W] [Module k W] (σ : Representation k G W)

/-- **The isotypic projection** of a representation by continuous linear maps, as a continuous
linear map: the action of the isotypic idempotent of `σ`. -/
def isotypicProjection : V →L[k] V :=
  MonoidAlgebra.lift k (V →L[k] V) G π.toMonoidHom σ.isotypicIdempotent

/-- The isotypic projection is the action of the isotypic idempotent. -/
theorem coe_isotypicProjection :
    (π.isotypicProjection σ : V →ₗ[k] V) =
      π.toRepresentation.asAlgebraHom σ.isotypicIdempotent := by
  ext v
  simp [isotypicProjection, MonoidAlgebra.lift_apply, Representation.asAlgebraHom_def,
    Finsupp.sum, toMonoidHom_apply]

/-- The isotypic projection is the action of the isotypic idempotent. -/
theorem isotypicProjection_apply (v : V) :
    π.isotypicProjection σ v = π.toRepresentation.asAlgebraHom σ.isotypicIdempotent v := by
  rw [← coe_isotypicProjection, ContinuousLinearMap.coe_coe]

/-- Continuous intertwining maps commute with the isotypic projections. -/
theorem _root_.ContIntertwiningMap.apply_isotypicProjection [AddCommGroup V'] [TopologicalSpace V']
    [IsTopologicalAddGroup V'] [Module k V'] [ContinuousConstSMul k V']
    {π' : ContRepresentation k G V'} (f : ContIntertwiningMap π π') (v : V) :
    f (π.isotypicProjection σ v) = π'.isotypicProjection σ (f v) := by
  rw [isotypicProjection_apply, isotypicProjection_apply]
  exact f.toIntertwiningMap.apply_asAlgebraHom _ v

variable [σ.IsIrreducible]

/-- The isotypic projection takes values in the isotypic component. -/
theorem isotypicProjection_apply_mem (v : V) :
    π.isotypicProjection σ v ∈ π.toRepresentation.isotypicComponent σ :=
  π.isotypicProjection_apply σ v ▸ Representation.asAlgebraHom_isotypicIdempotent_mem _ _ v

variable {π σ} in
/-- The isotypic component consists of the fixed vectors of the isotypic projection. -/
theorem isotypicProjection_eq_self_iff {v : V} :
    π.isotypicProjection σ v = v ↔ v ∈ π.toRepresentation.isotypicComponent σ := by
  rw [isotypicProjection_apply, Representation.mem_isotypicComponent_iff_isotypicIdempotent]

/-- **Isotypic components are closed.** For a representation by continuous linear maps of a group
with semisimple group algebra, for instance a finite group whose order is invertible, on a Hausdorff
topological vector space of any dimension, the isotypic component of every irreducible
representation is closed. -/
theorem isClosed_isotypicComponent [T2Space V] :
    IsClosed (π.toRepresentation.isotypicComponent σ : Set V) := by
  have h : (π.toRepresentation.isotypicComponent σ : Set V) = {v | π.isotypicProjection σ v = v} :=
    Set.ext fun v ↦ isotypicProjection_eq_self_iff.symm
  exact h ▸ isClosed_eq (π.isotypicProjection σ).continuous continuous_id

end Single

section Family

variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {σ : ∀ i, Representation k G (W i)}

/-- **The isotypic decomposition.** For a finite complete family of irreducible representations
`σ i`, a representation by continuous linear maps is, as a topological vector space, the product of
its isotypic components. The equivalence sends `v` to its isotypic projections, and its inverse adds
up the components. -/
def isotypicEquivPi (hσ : Representation.IsCompleteIrreducibleFamily σ) :
    V ≃L[k] ∀ i, π.toRepresentation.isotypicComponent (σ i) :=
  have := hσ.isIrreducible
  .ofContinuousLinearMap
    (ContinuousLinearMap.pi fun i ↦ (π.isotypicProjection (σ i)).codRestrict _
      (π.isotypicProjection_apply_mem (σ i)))
    (∑ i, (π.toRepresentation.isotypicComponent (σ i)).subtypeL ∘L ContinuousLinearMap.proj i)
    (ContinuousLinearMap.ext fun x ↦ by
      classical
      refine funext fun i ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_pi', Finset.sum_apply,
        ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ Subtype.ext ?_) (by simp)]
      · exact Subtype.ext (isotypicProjection_eq_self_iff.2 (x i).property)
      · rw [ContinuousLinearMap.coe_codRestrict_apply, isotypicProjection_apply]
        exact Representation.asAlgebraHom_isotypicIdempotent_of_mem _ _
          (not_nonempty_iff.1 fun h ↦ hji (hσ.eq_of_equiv i j h).symm) (x j).property)
    (ContinuousLinearMap.ext fun v ↦ by
      simpa [isotypicProjection_apply] using
        hσ.sum_asAlgebraHom_isotypicIdempotent π.toRepresentation v)

@[simp]
theorem coe_isotypicEquivPi_apply (hσ : Representation.IsCompleteIrreducibleFamily σ) (v : V)
    (i : ι) : (π.isotypicEquivPi hσ v i : V) = π.isotypicProjection (σ i) v :=
  (rfl)

@[simp]
theorem isotypicEquivPi_symm_apply (hσ : Representation.IsCompleteIrreducibleFamily σ)
    (x : ∀ i, π.toRepresentation.isotypicComponent (σ i)) :
    (π.isotypicEquivPi hσ).symm x = ∑ i, (x i : V) := by
  have h : (π.isotypicEquivPi hσ).symm x =
      (∑ i, (π.toRepresentation.isotypicComponent (σ i)).subtypeL ∘L
        ContinuousLinearMap.proj i) x := rfl
  simp [h]

end Family

end ContRepresentation

namespace ContIntertwiningMap

variable {k G V V' W : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module k V]
  [AddCommGroup V'] [TopologicalSpace V'] [IsTopologicalAddGroup V'] [Module k V']
  [AddCommGroup W] [Module k W]
  {π : ContRepresentation k G V} {π' : ContRepresentation k G V'}

/-- A continuous intertwining map sends isotypic components into isotypic components. -/
theorem apply_mem_isotypicComponent (f : ContIntertwiningMap π π') (σ : Representation k G W)
    {v : V} (hv : v ∈ π.toRepresentation.isotypicComponent σ) :
    f v ∈ π'.toRepresentation.isotypicComponent σ :=
  (π.toRepresentation.isotypicComponent_le_iff σ
    (P := (π'.toRepresentation.isotypicComponent σ).comap f.toIntertwiningMap.toLinearMap)).2
    (by
      rintro φ _ ⟨w, rfl⟩
      exact Representation.apply_mem_isotypicComponent (f.toIntertwiningMap.comp φ) w) hv

/-- **The isotypic block** of a continuous intertwining map at `σ`: its restriction to the
`σ`-isotypic components. -/
def isotypicMap (f : ContIntertwiningMap π π') (σ : Representation k G W) :
    π.toRepresentation.isotypicComponent σ →L[k] π'.toRepresentation.isotypicComponent σ :=
  f.toContinuousLinearMap.restrict fun _ ↦ f.apply_mem_isotypicComponent σ

@[simp]
theorem coe_isotypicMap_apply (f : ContIntertwiningMap π π') (σ : Representation k G W)
    (v : π.toRepresentation.isotypicComponent σ) : (f.isotypicMap σ v : V') = f v :=
  (rfl)

/-- **Intertwining maps are block diagonal.** The isotypic decompositions of the source and the
target turn a continuous intertwining map into the product of its isotypic blocks. -/
theorem isotypicEquivPi_apply_eq_piMap [IsSemisimpleRing k[G]] [ContinuousConstSMul k V]
    [ContinuousConstSMul k V'] {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] {σ : ∀ i, Representation k G (W i)}
    (hσ : Representation.IsCompleteIrreducibleFamily σ) (f : ContIntertwiningMap π π') (v : V) :
    π'.isotypicEquivPi hσ (f v) =
      ContinuousLinearMap.piMap (fun i ↦ f.isotypicMap (σ i)) (π.isotypicEquivPi hσ v) := by
  refine funext fun i ↦ Subtype.ext ?_
  simp [ContIntertwiningMap.apply_isotypicProjection]

/-- The blocks of an intertwining map at equivalent representations agree, on the common isotypic
component. -/
theorem ofEq_comp_isotypicMap {W' : Type*} [AddCommGroup W'] [Module k W']
    (f : ContIntertwiningMap π π') {σ : Representation k G W} {τ : Representation k G W'}
    (e : σ.Equiv τ) :
    (ContinuousLinearEquiv.ofEq _ _ (π'.toRepresentation.isotypicComponent_congr e) :
        _ →L[k] _) ∘L f.isotypicMap σ =
      f.isotypicMap τ ∘L (ContinuousLinearEquiv.ofEq _ _
        (π.toRepresentation.isotypicComponent_congr e) : _ →L[k] _) :=
  ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl

end ContIntertwiningMap
