/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Invariants of continuous representations

The invariants functor is right adjoint to the trivial-action functor, the topological
counterpart of Mathlib's `Rep.invariantsAdjunction`.

For a continuous representation `π` of a group `G` on `V` and a normal subgroup `S ≤ G`, the
invariants of the restricted representation `π|_S` form a `G`-stable submodule of `V`, and the
action of `G` on it factors through `G ⧸ S`. This file builds that `G ⧸ S`-representation, both in
the unbundled language and in the category `TopRep`, together with the inclusion of the invariants
back into the ambient object.

It also provides the elementary continuous linear equivalence between an additive subgroup of a
topological additive group and the invariants of a continuous representation when their underlying
elements agree. This coefficient-level identification is independent of the quotient-representation
construction.

These are the continuous counterparts of Mathlib's `Representation.toInvariants`,
`Representation.quotientToInvariants`, `Representation.quotientToInvariants_lift` and
`Rep.quotientToInvariantsFunctor`. They are the coefficient half of inflation: the compatible pair
inducing `Hⁿ(G ⧸ S, Xˢ) ⟶ Hⁿ(G, X)` on continuous cohomology consists of the quotient
homomorphism `G → G ⧸ S` together with the inclusion `Xˢ ↪ X`.

## Main definitions

* `AddSubgroup.continuousLinearEquivInvariants`: an additive subgroup is continuously linearly
  equivalent to a representation's invariants when membership agrees.
* `ContRepresentation.toInvariants`: the representation of `G` on the invariants of `π|_S`.
* `ContRepresentation.quotientToInvariants`: the representation of `G ⧸ S` on the
  invariants of `π|_S`.
* `TopRep.trivialFunctor`: the trivial-action functor from topological modules.
* `TopRep.invariantsAdjunction`: the adjunction between trivial actions and invariant vectors.
* `TopRep.quotientToInvariants`: the same construction in the category `TopRep`.
* `TopRep.quotientToInvariantsι`: the inclusion of the invariants into the ambient object,
  as a morphism of `G`-objects.
* `TopRep.quotientToInvariantsFunctor`: the functor `X ↦ Xˢ`.

## Main results

* `ContRepresentation.invariants_toRepresentation`: the invariants are those of the underlying
  representation.
* `Representation.isClosed_invariants`, `ContRepresentation.isClosed_invariants`: the invariants
  of a representation acting by continuous maps on a Hausdorff space are closed, hence complete in
  a complete ambient space.
* `TopRep.invariantsFunctor_map`, `TopRep.invariantsFunctor_map_hom`: taking invariants restricts a
  morphism to invariant vectors, as a bundled morphism and as a continuous linear map.
* `ContRepresentation.apply_mem_invariants_restrict`: the invariants of `π|_S` are a
  `G`-stable submodule when `S` is normal.
* `ContRepresentation.Equiv.map_invariants_restrict`: an equivalence of continuous representations
  maps the vectors fixed by a restriction onto the vectors fixed by the same restriction.
* `ContRepresentation.invariants_restrict_of_surjective`: restriction along a surjective
  homomorphism does not change the invariants.
* `ContRepresentation.invariants_restrict_bot`,
  `ContRepresentation.invariants_restrict_top`: the two degenerate subgroups.
* `TopRep.quotientToInvariantsMap_comp_quotientToInvariantsι`: naturality of the inclusion of the
  invariants.
* `TopRep.isIso_invariantsResMap_quotientToInvariantsι`: taking quotient invariants and then
  invariants under the quotient recovers the original invariants.

These declarations live in the root `AddSubgroup`, `Representation`, `ContRepresentation` and
`TopRep` namespaces, rather than under `TauCeti`, so that dot notation on the Mathlib types they
extend elaborates.
-/

public section

open _root_.ContRepresentation

open CategoryTheory

namespace AddSubgroup

variable {G M : Type*} [Monoid G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M]

/-- An additive subgroup of a topological additive group is continuously linearly equivalent to the
invariants of a continuous representation when they have the same underlying elements. -/
def continuousLinearEquivInvariants (S : AddSubgroup M) (pi : ContRepresentation ℤ G M)
    (h : ∀ m, m ∈ pi.invariants ↔ m ∈ S) : S ≃L[ℤ] pi.invariants :=
  ContinuousLinearEquiv.ofEq S.toIntSubmodule pi.invariants
    (SetLike.ext fun m ↦ (h m).symm)

@[simp]
theorem continuousLinearEquivInvariants_val (S : AddSubgroup M)
    (pi : ContRepresentation ℤ G M) (h : ∀ m, m ∈ pi.invariants ↔ m ∈ S) (m : S) :
    (S.continuousLinearEquivInvariants pi h m).val = m.val :=
  (rfl)

@[simp]
theorem continuousLinearEquivInvariants_symm_val (S : AddSubgroup M)
    (pi : ContRepresentation ℤ G M) (h : ∀ m, m ∈ pi.invariants ↔ m ∈ S)
    (m : pi.invariants) :
    ((S.continuousLinearEquivInvariants pi h).symm m).val = m.val :=
  (rfl)

end AddSubgroup

namespace Representation

/-- The invariants of a representation acting by continuous maps on a Hausdorff space form a
closed subspace: they are the intersection of the closed fixed-point sets of the operators
`ρ g`. -/
theorem isClosed_invariants {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    [TopologicalSpace V] [T2Space V] {ρ : Representation R G V} (hρ : ∀ g, Continuous (ρ g)) :
    IsClosed (ρ.invariants : Set V) := by
  simpa only [← invariants_eq_inter, Submodule.carrier_eq_coe] using
    (isClosed_iInter fun g ↦ isClosed_fixedPoints (hρ g))

end Representation

namespace ContRepresentation

/-- The invariants of a continuous representation do not depend on the topology: they are the
invariants of the underlying representation. -/
@[simp]
theorem invariants_toRepresentation {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V] (π : ContRepresentation R G V) :
    π.toRepresentation.invariants = π.invariants :=
  Submodule.ext fun v ↦ (Representation.mem_invariants _ v).trans (mem_invariants v).symm

section Closed

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [Module R V]

/-- The invariants of a continuous representation on a Hausdorff space form a closed subspace: they
are the intersection of the closed fixed-point sets of the operators `π g`. -/
theorem isClosed_invariants [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
    (π : ContRepresentation R G V) :
    IsClosed (π.invariants : Set V) := by
  have h : (π.invariants : Set V) = ⋂ g, Function.fixedPoints (π g) := by
    ext
    simp [Function.IsFixedPt]
  rw [h]
  exact isClosed_iInter fun g ↦ isClosed_fixedPoints (π g).continuous

/-- The invariants of a continuous representation on a complete Hausdorff space are complete. -/
instance [UniformSpace V] [IsTopologicalAddGroup V] [CompleteSpace V] [T2Space V]
    (π : ContRepresentation R G V) :
    CompleteSpace π.invariants :=
  π.isClosed_invariants.completeSpace_coe

end Closed

section Equiv

variable {R G H V W : Type*} [Ring R] [Monoid G] [Monoid H] [AddCommGroup V] [Module R V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [AddCommGroup W] [Module R W]
  [TopologicalSpace W] [IsTopologicalAddGroup W]
  {ρ : ContRepresentation R G V} {σ : ContRepresentation R G W}

/-- An equivalence of continuous representations carries the vectors fixed by `H`, acting via
`f : H →* G`, to vectors fixed by `H`, and only those. -/
theorem Equiv.apply_mem_invariants_restrict_iff (e : ρ.Equiv σ) (f : H →* G) (v : V) :
    e v ∈ (σ.restrict f).invariants ↔ v ∈ (ρ.restrict f).invariants := by
  simp only [mem_invariants, restrict_apply_apply]
  refine forall_congr' fun h ↦ ?_
  rw [← e.coe_toContIntertwiningMap, ← e.toContIntertwiningMap.isIntertwining,
    e.coe_toContIntertwiningMap, (EquivLike.injective e).eq_iff]

/-- An equivalence of continuous representations maps the vectors fixed by `H`, acting via
`f : H →* G`, onto the vectors fixed by `H`. -/
theorem Equiv.map_invariants_restrict (e : ρ.Equiv σ) (f : H →* G) :
    (ρ.restrict f).invariants.map (e.toContinuousLinearEquiv : V →ₗ[R] W) =
      (σ.restrict f).invariants := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact (e.apply_mem_invariants_restrict_iff f v).mpr hv
  · exact (e.apply_mem_invariants_restrict_iff f (e.symm w)).mp (by rwa [e.apply_symm_apply])

end Equiv

/-- Restricting a representation along a surjective homomorphism does not change its invariant
vectors. -/
theorem invariants_restrict_of_surjective {R G H V : Type*} [Ring R] [Monoid G] [Monoid H]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
    (π : ContRepresentation R G V) {f : H →* G} (hf : Function.Surjective f) :
    (π.restrict f).invariants = π.invariants := by
  ext v
  simp only [mem_invariants, restrict_apply_apply]
  exact (hf.forall (p := fun g ↦ π g v = v)).symm

variable {R G V : Type*} [Ring R] [Group G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V]
  (π : ContRepresentation R G V) (S : Subgroup G) [S.Normal]

omit [S.Normal] in
variable {π S} in
-- Not `@[simp]`: `simp` already normalizes the left-hand side to the right-hand side through
-- `mem_invariants`, `restrict_apply_apply` and `Subtype.forall`, so the attribute would make this
-- a `simpNF` violation. This is the `rw`-usable form of that normalization.
/-- Membership in the invariants of `π|_S`, in terms of elements of `G` lying in `S`. -/
theorem mem_invariants_restrict {v : V} :
    v ∈ (π.restrict S.subtype).invariants ↔ ∀ s ∈ S, π s v = v :=
  ⟨fun hv s hs ↦ hv ⟨s, hs⟩, fun hv s ↦ hv (s : G) s.property⟩

omit [S.Normal] in
/-- The trivial subgroup fixes everything. -/
@[simp]
theorem invariants_restrict_bot : (π.restrict (⊥ : Subgroup G).subtype).invariants = ⊤ := by
  ext v
  simp

omit [S.Normal] in
/-- The invariants of the whole group are the invariants of `π`. -/
@[simp]
theorem invariants_restrict_top : (π.restrict (⊤ : Subgroup G).subtype).invariants = π.invariants :=
  SetLike.ext fun _ ↦ by simp [mem_invariants]

/-- For a normal subgroup `S`, the invariants of `π|_S` are a `G`-stable submodule: this is the
statement that makes `toInvariants` below a representation of `G` and not merely of `S`. -/
theorem apply_mem_invariants_restrict (g : G) (v : V)
    (hv : v ∈ (π.restrict S.subtype).invariants) :
    π g v ∈ (π.restrict S.subtype).invariants := by
  rw [mem_invariants_restrict] at hv ⊢
  intro s hs
  have hv' : π (g⁻¹ * s * g) v = v := hv _ ((‹S.Normal›).conj_mem' s hs g)
  have hg : s * g = g * (g⁻¹ * s * g) := by group
  rw [← mul_apply_eq_comp, ← map_mul, hg, map_mul, mul_apply_eq_comp, hv']

/-- The representation of `G` on the invariants of `π|_S`, for a normal subgroup `S ≤ G`; the
continuous counterpart of `Representation.toInvariants`. -/
abbrev toInvariants : ContRepresentation R G (π.restrict S.subtype).invariants :=
  subrepresentation π _ (apply_mem_invariants_restrict π S)

-- Not `@[simp]`: `toInvariants` is reducible, so `simp` already reaches this statement through
-- `coe_subrepresentation_apply`.
/-- The action on the invariants of `π|_S` is the ambient action, read on the underlying vectors. -/
theorem coe_toInvariants_apply (g : G) (v : (π.restrict S.subtype).invariants) :
    ((toInvariants π S g v : (π.restrict S.subtype).invariants) : V) = π g (v : V) :=
  coe_subrepresentation_apply g v

/-- `S` acts trivially on the invariants of `π|_S`, which is what lets the `G`-action descend to
`G ⧸ S`. -/
theorem toInvariants_apply_of_mem {s : G} (hs : s ∈ S) : toInvariants π S s = 1 := by
  ext v
  simpa using v.property ⟨s, hs⟩

/-- The representation of `G ⧸ S` on the invariants of `π|_S`, for a normal subgroup `S ≤ G`; the
continuous counterpart of `Representation.quotientToInvariants`. -/
def quotientToInvariants :
    ContRepresentation R (G ⧸ S) (π.restrict S.subtype).invariants :=
  .ofMonoidHom (QuotientGroup.lift S (toInvariants π S).toMonoidHom
    fun _ hs ↦ toInvariants_apply_of_mem π S hs)

@[simp]
theorem quotientToInvariants_mk (g : G) :
    quotientToInvariants π S (g : G ⧸ S) = toInvariants π S g :=
  (rfl)

-- Not `@[simp]`: `simp` already reaches this statement through `quotientToInvariants_mk` and
-- `coe_subrepresentation_apply`.
/-- The `G ⧸ S`-action on the invariants of `π|_S`, read on the underlying vectors. -/
theorem coe_quotientToInvariants_mk_apply (g : G) (v : (π.restrict S.subtype).invariants) :
    ((quotientToInvariants π S (g : G ⧸ S) v : (π.restrict S.subtype).invariants) : V) =
      π g (v : V) := by
  rw [quotientToInvariants_mk, coe_toInvariants_apply]

end ContRepresentation

namespace TopRep

open ContRepresentation

noncomputable section

universe u v w

variable (R : Type u) [Ring R] [TopologicalSpace R]

/-- Equip a topological module with the trivial representation. -/
@[expose, simps obj]
def trivialFunctor (G : Type v) [Monoid G] : TopModuleCat.{w} R ⥤ TopRep.{w} R G where
  obj X := of (ContRepresentation.trivial R G X)
  map f := ofHom ⟨f.hom, fun _ ↦ rfl⟩

/-- The trivial-action functor equips a continuous linear map with trivial equivariance. -/
@[simp]
theorem trivialFunctor_map_hom (G : Type v) [Monoid G]
    {X Y : TopModuleCat.{w} R} (f : X ⟶ Y) :
    ((trivialFunctor R G).map f).hom = ⟨f.hom, fun _ ↦ rfl⟩ := (rfl)

/-- The trivial-action functor acts on maps by their original continuous linear map. -/
@[simp↓]
theorem trivialFunctor_map_hom_apply (G : Type v) [Monoid G]
    {X Y : TopModuleCat.{w} R} (f : X ⟶ Y) (x : X) :
    ((trivialFunctor R G).map f).hom x = f.hom x := (rfl)

variable (G : Type v) [Group G]

/-- Taking invariant vectors is right adjoint to equipping a module with the trivial action. -/
def invariantsAdjunction : trivialFunctor.{u, v, w} R G ⊣ invariantsFunctor R G where
  unit := { app X := TopModuleCat.ofHom <|
      (ContinuousLinearMap.id R X).codRestrict _ fun _ _ ↦ rfl }
  counit := { app X := ofHom ⟨X.ρ.invariants.subtypeL,
    fun g ↦ by ext x; exact (x.property g).symm⟩ }

/-- The unit includes each vector as an invariant vector for the trivial action. -/
@[simp↓]
theorem coe_invariantsAdjunction_unit_app_hom_apply (X : TopModuleCat.{w} R) (x : X) :
    (((invariantsAdjunction R G).unit.app X).hom x).val = x := (rfl)

/-- The counit includes invariant vectors into their ambient representation. -/
@[simp↓]
theorem invariantsAdjunction_counit_app_hom_apply (X : TopRep.{w} R G)
    (x : X.ρ.invariants) :
    ((invariantsAdjunction R G).counit.app X).hom x = (x : X) := (rfl)

/-- The invariants adjunction restricts the codomain of an equivariant map to invariant vectors. -/
@[simp↓]
theorem coe_invariantsAdjunction_homEquiv_apply_hom_apply
    {X : TopModuleCat.{w} R} {Y : TopRep.{w} R G}
    (f : (trivialFunctor R G).obj X ⟶ Y) (x : X) :
    (((invariantsAdjunction R G).homEquiv X Y f).hom x : Y) = f.hom x := (rfl)

/-- The inverse invariants adjunction includes the invariant vectors into the representation. -/
@[simp↓]
theorem invariantsAdjunction_homEquiv_symm_apply_hom_apply
    {X : TopModuleCat.{w} R} {Y : TopRep.{w} R G}
    (f : X ⟶ (invariantsFunctor R G).obj Y) (x : X) :
    (((invariantsAdjunction R G).homEquiv X Y).symm f).hom x = (f.hom x : Y) := (rfl)

/-- The invariants functor preserves limits as a right adjoint. -/
instance : (invariantsFunctor (k := R) (G := G) :
    TopRep.{w} R G ⥤ TopModuleCat.{w} R).IsRightAdjoint :=
  (invariantsAdjunction R G).isRightAdjoint

end

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Group G]

/-- Taking invariants maps a morphism of topological representations to its restriction to
invariant vectors, bundled as a morphism of topological modules. -/
@[simp]
theorem invariantsFunctor_map {X Y : TopRep R G} (f : X ⟶ Y) :
    (invariantsFunctor R G).map f = TopModuleCat.ofHom f.hom.mapInvariants :=
  (rfl)

-- Not a simp lemma: the generic ConcreteCategory.hom_ofHom already proves this equation, so
-- adding the attribute would violate simpNF. Instantiate this projection equation explicitly
-- in simp only when the reducible invariants functor has already been simplified in the goal.
/-- The underlying continuous linear map induced by taking invariants is the restriction of the
original morphism to invariant vectors. -/
theorem invariantsFunctor_map_hom {X Y : TopRep R G} (f : X ⟶ Y) :
    ((invariantsFunctor R G).map f).hom = f.hom.mapInvariants :=
  (congrArg TopModuleCat.Hom.hom (invariantsFunctor_map f)).trans (TopModuleCat.hom_ofHom R _)

variable (X : TopRep R G) (S : Subgroup G) [S.Normal]

/-- The `G ⧸ S`-object on the `S`-invariants of a topological representation, for a normal
subgroup `S ≤ G`. This is the coefficient half of inflation. -/
abbrev quotientToInvariants : TopRep R (G ⧸ S) :=
  of (ContRepresentation.quotientToInvariants X.ρ S)

-- Exposed: the `rfl`-proof of `quotientToInvariantsι_apply` below reads off the underlying map.
/-- The inclusion `Xˢ ↪ X` of the `S`-invariants into the ambient object, as a morphism of
`G`-objects, where `Xˢ` is a `G`-object by restriction along `G → G ⧸ S`. Together with the
quotient homomorphism it is the compatible pair defining inflation; it is the continuous
counterpart of `Representation.quotientToInvariants_lift`. -/
@[expose] def quotientToInvariantsι :
    res (QuotientGroup.mk' S : G →* G ⧸ S) (quotientToInvariants X S) ⟶ X :=
  ofHom
    { toContinuousLinearMap := (X.ρ.restrict S.subtype).invariants.subtypeL
      isIntertwining' _ := by ext v; simp [ContRepresentation.restrict_apply_apply] }

-- `simp` reduces the carriers of the `abbrev`s `TopRep.quotientToInvariants` and `TopRep.res`, and
-- the `abbrev` functor `TopRep.resFunctor`, in implicit type arguments before it looks a term up,
-- so the `simp` lemmas below state their left-hand sides through `dsimp% only`.
/-- The inclusion of the `S`-invariants into the ambient object sends an invariant vector to
itself. -/
@[simp]
theorem quotientToInvariantsι_apply (v : (X.ρ.restrict S.subtype).invariants) :
    (dsimp% only (quotientToInvariantsι X S v)) = (v : X) :=
  (rfl)

-- Exposed: the `rfl`-proof of `coe_quotientToInvariantsMap_apply` below reads off the underlying
-- map, and `quotientToInvariantsMap_id` and `_comp` are proved by `ext`.
/-- A morphism `f : X ⟶ Y` of topological `G`-representations restricts to the `S`-invariants. -/
@[expose] def quotientToInvariantsMap {X Y : TopRep R G} (f : X ⟶ Y) (S : Subgroup G) [S.Normal] :
    quotientToInvariants X S ⟶ quotientToInvariants Y S :=
  ofHom
    { toContinuousLinearMap := (f.hom.restrict S.subtype).mapInvariants
      isIntertwining' g := QuotientGroup.induction_on g fun g ↦ by
        ext v
        simpa [ContIntertwiningMap.mapInvariants_apply] using f.hom.isIntertwining g (v : X) }

/-- The restriction of a morphism `f : X ⟶ Y` to the `S`-invariants sends an invariant vector `v`
to `f v`. -/
@[simp]
theorem coe_quotientToInvariantsMap_apply {X Y : TopRep R G} (f : X ⟶ Y)
    (v : (X.ρ.restrict S.subtype).invariants) :
    (dsimp% only
        ((quotientToInvariantsMap f S v : (Y.ρ.restrict S.subtype).invariants) : Y)) =
      f.hom (v : X) :=
  (rfl)

@[simp]
theorem quotientToInvariantsMap_id : quotientToInvariantsMap (𝟙 X) S = 𝟙 _ := by
  ext v
  rfl

@[simp]
theorem quotientToInvariantsMap_comp {X Y Z : TopRep R G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    quotientToInvariantsMap (f ≫ g) S =
      quotientToInvariantsMap f S ≫ quotientToInvariantsMap g S := by
  ext v
  rfl

/-- The inclusion of the invariants is natural: restricting `f : X ⟶ Y` to the `S`-invariants and
then including into `Y` is including into `X` and then applying `f`. This is the square that makes
the compatible pair defining inflation natural in the coefficients. -/
@[reassoc (attr := simp)]
theorem quotientToInvariantsMap_comp_quotientToInvariantsι {X Y : TopRep R G} (f : X ⟶ Y) :
    (dsimp% only ((resFunctor (QuotientGroup.mk' S : G →* G ⧸ S)).map
        (quotientToInvariantsMap f S) ≫ quotientToInvariantsι Y S)) =
      quotientToInvariantsι X S ≫ f := by
  ext v
  rfl

/-- A `G`-invariant vector is `S`-invariant, and the element of `X^S` it becomes is invariant under
the induced `G ⧸ S`-action. -/
private noncomputable def invariantsToQuotientToInvariants :
    invariants X ⟶ invariants (quotientToInvariants X S) :=
  TopModuleCat.ofHom
    ((X.ρ.invariants.subtypeL.codRestrict (X.ρ.restrict S.subtype).invariants
        fun v ↦ invariants_le_invariants_restrict X.ρ S.subtype v.property).codRestrict
      (ContRepresentation.quotientToInvariants X.ρ S).invariants fun v g ↦ by
        induction g using QuotientGroup.induction_on with
        | H g =>
          refine Subtype.ext ?_
          rw [coe_quotientToInvariants_mk_apply]
          exact v.property g)

-- The two nested `codRestrict`s above change only the proofs of membership in the nested invariant
-- submodules, not the underlying vector.
private theorem coe_invariantsToQuotientToInvariants_apply (v : X.ρ.invariants) :
    (((invariantsToQuotientToInvariants X S) v :
      (X.ρ.restrict S.subtype).invariants) : X.V) = (v : X.V) := by
  rfl

-- Likewise, `invariantsResMap` applied to the inclusion of `S`-invariants retains the vector and
-- only repackages its invariance proof.
private theorem coe_invariantsResMap_quotientToInvariantsι_apply
    (v : (ContRepresentation.quotientToInvariants X.ρ S).invariants) :
    ((invariantsResMap (QuotientGroup.mk' S : G →* G ⧸ S)
        (quotientToInvariantsι X S) v : X.ρ.invariants) : X.V) =
      ((v : (X.ρ.restrict S.subtype).invariants) : X.V) := by
  rfl

/-- **`(X^S)^{G/S}` is canonically isomorphic to `X^G`.** The map induced on invariants by the
inclusion `X^S ⟶ X` is an isomorphism, with inverse preserving the underlying vector. -/
theorem isIso_invariantsResMap_quotientToInvariantsι :
    IsIso (invariantsResMap (QuotientGroup.mk' S : G →* G ⧸ S)
      (quotientToInvariantsι X S)) :=
  ⟨invariantsToQuotientToInvariants X S,
    by
      ext v
      exact (coe_invariantsResMap_quotientToInvariantsι_apply X S v).trans
        (coe_invariantsToQuotientToInvariants_apply X S
          (invariantsResMap (QuotientGroup.mk' S : G →* G ⧸ S)
            (quotientToInvariantsι X S) v)),
    by
      ext v
      exact (coe_invariantsToQuotientToInvariants_apply X S v).trans
        (coe_invariantsResMap_quotientToInvariantsι_apply X S
          ((invariantsToQuotientToInvariants X S) v))⟩

-- Exposed: the generated `@[simps]` field lemmas are `rfl`-proofs about this body.
variable (R G) in
/-- The functor sending a topological `G`-representation `X` to the `G ⧸ S`-representation on
`Xˢ`; the continuous counterpart of `Rep.quotientToInvariantsFunctor`. -/
@[expose, simps]
noncomputable def quotientToInvariantsFunctor (S : Subgroup G) [S.Normal] :
    TopRep R G ⥤ TopRep R (G ⧸ S) where
  obj X := quotientToInvariants X S
  map f := quotientToInvariantsMap f S
  map_id _ := quotientToInvariantsMap_id _ _
  map_comp _ _ := quotientToInvariantsMap_comp _ _ _

end TopRep
