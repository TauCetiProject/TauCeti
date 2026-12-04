/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Torsor
public import TauCeti.AlgebraicGeometry.Sites.Etale.ConstantGrpSheaf
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Trivial

/-!
# Torsors under a constant group over a field

Let `K` be a field with separable closure `Ω` and `M` a group. The constant étale sheaf of groups
with value `M` on `Spec K` is the sheaf of locally constant functions
(`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf`). This file computes the stalk of its
restriction to finite continuous `Gal(Ω/K)`-sets at the Galois point: it is `M`, with the trivial
action of `Gal(Ω/K)` (`TauCeti.FiniteEtaleScheme.constantStalkMulEquiv`,
`TauCeti.FiniteEtaleScheme.smul_constantStalk`). Through the classification of étale torsors over
a field by Galois cocycles (`TauCeti.FiniteEtaleScheme.nonabelianH1EquivGalois`), the classes of
étale torsors under the constant group `M` are therefore the continuous homomorphisms
`Gal(Ω/K) → M` up to conjugacy, for the discrete topology on `M`
(`TauCeti.FiniteEtaleScheme.constantNonabelianH1Equiv`), and the continuous homomorphisms
themselves when `M` is commutative (`TauCeti.FiniteEtaleScheme.constantNonabelianH1EquivOfComm`).

The map `M → stalk` sends `m` to the germ of the constant function `m`; this germ does not depend
on the point of the Galois site at which it is taken, since constant functions restrict to constant
functions (`TauCeti.FiniteEtaleScheme.constantStalkHom_apply_eq`). Hence `Gal(Ω/K)`, which acts on
germs by moving the point, fixes it. The map is surjective because a locally constant function is
constant on the members of an étale cover, whose pullback to the Galois site covers it, as the
restriction functor is cocontinuous. It is injective because the finite étale scheme attached to a
nonempty finite `Gal(Ω/K)`-set is nonempty
(`TauCeti.FiniteEtaleScheme.nonempty_galoisSiteFunctor_obj_left`), so distinct constant functions
on it stay distinct.

## Main definitions

* `TauCeti.FiniteEtaleScheme.constantStalkMulEquiv K Ω M`: the stalk of the constant sheaf of
  groups with value `M`, restricted to the Galois site, is `M`.
* `TauCeti.FiniteEtaleScheme.constantNonabelianH1Equiv K Ω M`: étale torsors under the constant
  group `M` over `K` are classified by continuous homomorphisms `Gal(Ω/K) → M` up to conjugacy.
* `TauCeti.FiniteEtaleScheme.constantNonabelianH1EquivOfComm K Ω M`: for commutative `M`, they are
  classified by continuous homomorphisms `Gal(Ω/K) → M`.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé VIII, §2.
* The Stacks Project, Tag 03QQ.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry FintypeCatDiscrete

namespace TauCeti.FiniteEtaleScheme

variable (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [IsGalois K Ω]

/-- The finite étale `K`-scheme attached to a finite continuous `Gal(Ω/K)`-set with a point is
nonempty: an empty one would be initial, and so would the `Gal(Ω/K)`-set. -/
theorem nonempty_galoisSiteFunctor_obj_left {T : ContAction FintypeCat.{u} Gal(Ω/K)}
    (t : (ContAction.fiberFunctor Gal(Ω/K)).obj T) :
    Nonempty ((galoisSiteFunctor K Ω).obj T).left := by
  rw [← not_isEmpty_iff]
  intro h
  obtain ⟨hi⟩ := (isInitial_iff_isEmpty (X := (galoisEquivalence K Ω).inverse.obj T)).2 h
  exact PreGaloisCategory.not_initial_of_inhabited
    (forget₂ (ContAction FintypeCat.{u} Gal(Ω/K)) FintypeCat.{u}) t
    ((hi.isInitialObj (galoisEquivalence K Ω).functor).ofIso
      ((galoisEquivalence K Ω).counitIso.app T))

variable (M : Type u) [Group M]

/-- The restriction to finite continuous `Gal(Ω/K)`-sets of the constant étale sheaf of groups
with value `M` on `Spec K`. -/
noncomputable abbrev constantGaloisSheaf :
    Sheaf (ContAction.jointlySurjectiveTopology Gal(Ω/K)) GrpCat.{u} :=
  galoisSheaf K Ω (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of K)) M)

/-- The constant section with value `m` of `constantGaloisSheaf K Ω M` over `T`. -/
noncomputable abbrev constantSection (T : ContAction FintypeCat.{u} Gal(Ω/K)) :
    M →* (constantGaloisSheaf K Ω M).obj.obj (op T) :=
  LocallyConstant.constMonoidHom (X := ((galoisSiteFunctor K Ω).obj T).left)

/-- Constant sections restrict to constant sections. Not a `simp` lemma: `simp` first unfolds the
restriction of `constantGaloisSheaf`. -/
theorem map_constantSection {T T' : ContAction FintypeCat.{u} Gal(Ω/K)} (f : T' ⟶ T) (m : M) :
    (constantGaloisSheaf K Ω M).obj.map f.op (constantSection K Ω M T m) =
      constantSection K Ω M T' m :=
  (rfl)

/-- A chosen point of the Galois site, at which constant germs are taken. -/
noncomputable def basePoint : (ContAction.fiberFunctor Gal(Ω/K)).Elements :=
  (ContAction.point Gal(Ω/K)).isCofiltered.nonempty.some

/-- The map from `M` to the stalk at the Galois point of the constant sheaf of groups, sending `m`
to the germ of the constant function `m`. -/
noncomputable def constantStalkHom :
    M →* (ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj :=
  ((ContAction.point Gal(Ω/K)).grpGerm (constantGaloisSheaf K Ω M).obj (basePoint K Ω).obj
    (basePoint K Ω).val).comp (constantSection K Ω M (basePoint K Ω).obj)

/-- The germ of a constant function does not depend on the point at which it is taken. -/
theorem constantStalkHom_apply_eq (T : ContAction FintypeCat.{u} Gal(Ω/K))
    (t : (ContAction.fiberFunctor Gal(Ω/K)).obj T) (m : M) :
    constantStalkHom K Ω M m =
      (ContAction.point Gal(Ω/K)).grpGerm (constantGaloisSheaf K Ω M).obj T t
        (constantSection K Ω M T m) := by
  have := (ContAction.point Gal(Ω/K)).isCofiltered
  obtain ⟨W, f, f', -⟩ := IsCofilteredOrEmpty.cone_objs (basePoint K Ω)
    ((ContAction.fiberFunctor Gal(Ω/K)).elementsMk T t)
  have h₁ := (ContAction.point Gal(Ω/K)).grpGerm_map (constantGaloisSheaf K Ω M).obj f.hom W.val
    (constantSection K Ω M _ m)
  have h₂ := (ContAction.point Gal(Ω/K)).grpGerm_map (constantGaloisSheaf K Ω M).obj f'.hom W.val
    (constantSection K Ω M T m)
  rw [map_constantSection] at h₁ h₂
  rw [f.map_val] at h₁
  rw [f'.map_val] at h₂
  exact h₁.symm.trans h₂

/-- Every element of the stalk of the constant sheaf of groups is the germ of a constant function:
a locally constant function is constant on the members of an étale cover, whose pullback to the
Galois site covers. -/
theorem constantStalkHom_surjective : Function.Surjective (constantStalkHom K Ω M) := by
  intro p
  obtain ⟨T, t, z, rfl⟩ := (ContAction.point Gal(Ω/K)).exists_grpGerm_eq _ p
  have hR := Presheaf.imageSieve_mem (Scheme.smallEtaleTopology (Spec (.of K)))
    ((Scheme.constToEtaleLocallyConstantPresheaf (Spec (.of K))).app M)
    (U := op ((galoisSiteFunctor K Ω).obj T)) z
  obtain ⟨T', f, ⟨m, hm⟩, t', rfl⟩ := ContAction.mem_jointlySurjectiveTopology_iff.1
    ((galoisSiteFunctor K Ω).cover_lift (ContAction.jointlySurjectiveTopology Gal(Ω/K))
      (Scheme.smallEtaleTopology _) hR) t
  refine ⟨m, ?_⟩
  rw [constantStalkHom_apply_eq K Ω M T' t', ← GrothendieckTopology.Point.grpGerm_map]
  simp only [Scheme.constToEtaleLocallyConstantPresheaf_app_app] at hm
  exact congrArg _ hm

/-- The germ of a constant function determines the constant: the finite étale scheme over which
two constant germs agree is nonempty. -/
theorem constantStalkHom_injective : Function.Injective (constantStalkHom K Ω M) := by
  intro m m' h
  rw [constantStalkHom, MonoidHom.comp_apply, MonoidHom.comp_apply,
    GrothendieckTopology.Point.grpGerm_eq_iff'] at h
  obtain ⟨W, f, w, -, hf⟩ := h
  obtain ⟨y⟩ := nonempty_galoisSiteFunctor_obj_left K Ω w
  have hf' : LocallyConstant.const ((galoisSiteFunctor K Ω).obj W).left m =
      LocallyConstant.const ((galoisSiteFunctor K Ω).obj W).left m' := hf
  simpa using congr($hf' y)

/-- **The stalk of the constant sheaf of groups at the Galois point.** The stalk at the point of
finite continuous `Gal(Ω/K)`-sets of the restriction of the constant étale sheaf of groups with
value `M` on `Spec K` is `M`, through the germs of constant functions. -/
noncomputable def constantStalkMulEquiv :
    M ≃* (ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj :=
  MulEquiv.ofBijective (constantStalkHom K Ω M)
    ⟨constantStalkHom_injective K Ω M, constantStalkHom_surjective K Ω M⟩

theorem constantStalkMulEquiv_apply (m : M) :
    constantStalkMulEquiv K Ω M m = constantStalkHom K Ω M m :=
  (rfl)

/-- **`Gal(Ω/K)` acts trivially on the stalk of the constant sheaf of groups.** It acts on germs by
moving the point, and constant germs do not depend on the point. -/
theorem smul_constantStalk (g : Gal(Ω/K))
    (x : (ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj) : g • x = x := by
  obtain ⟨m, rfl⟩ := constantStalkHom_surjective K Ω M x
  rw [constantStalkHom, MonoidHom.comp_apply, ContAction.smul_grpGerm,
    ← constantStalkHom_apply_eq, ← constantStalkHom_apply_eq]

variable [TopologicalSpace M] [DiscreteTopology M]

/-- Continuous homomorphisms into the stalk of the constant sheaf of groups, with the discrete
topology, are continuous homomorphisms into `M`. -/
noncomputable def constantStalkContinuousMonoidHomEquiv
    [TopologicalSpace ((ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj)]
    [DiscreteTopology ((ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj)] :
    (Gal(Ω/K) →ₜ*
      (ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj) ≃
      (Gal(Ω/K) →ₜ* M) where
  toFun φ := ContinuousMonoidHom.comp
    ⟨(constantStalkMulEquiv K Ω M).symm.toMonoidHom, continuous_of_discreteTopology⟩ φ
  invFun φ := ContinuousMonoidHom.comp
    ⟨(constantStalkMulEquiv K Ω M).toMonoidHom, continuous_of_discreteTopology⟩ φ
  left_inv φ := ContinuousMonoidHom.ext fun g ↦ by simp
  right_inv φ := ContinuousMonoidHom.ext fun g ↦ by simp

/-- **Étale torsors under a constant group over a field.** For a field `K` with separable closure
`Ω` and a group `M`, the classes of étale torsors over `Spec K` under the constant sheaf of groups
with value `M` are the continuous homomorphisms `Gal(Ω/K) → M` up to conjugation by `M`, for the
discrete topology on `M`. -/
noncomputable def constantNonabelianH1Equiv :
    Sheaf.NonabelianH1 (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of K)) M) ≃
      Quotient (NonabelianH1.conjSetoid Gal(Ω/K) M) :=
  letI : TopologicalSpace
      ((ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj) := ⊥
  haveI : DiscreteTopology
      ((ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj) := ⟨rfl⟩
  (nonabelianH1EquivGalois K Ω _).trans <|
    (NonabelianH1.equivOfTrivial (smul_constantStalk K Ω M)).trans <|
      Quotient.congr (constantStalkContinuousMonoidHomEquiv K Ω M) fun φ φ' ↦ by
        simp only [NonabelianH1.conjSetoid_apply, constantStalkContinuousMonoidHomEquiv,
          Equiv.coe_fn_mk, ContinuousMonoidHom.comp_toFun]
        refine ⟨fun ⟨a, ha⟩ ↦ ⟨(constantStalkMulEquiv K Ω M).symm a, fun g ↦ ?_⟩,
          fun ⟨a, ha⟩ ↦ ⟨constantStalkMulEquiv K Ω M a, fun g ↦ ?_⟩⟩
        · simp [ha]
        · apply (constantStalkMulEquiv K Ω M).symm.injective
          simpa using ha g

/-- **Étale torsors under a constant commutative group over a field.** For a field `K` with
separable closure `Ω` and a commutative group `M`, the classes of étale torsors over `Spec K` under
the constant sheaf of groups with value `M` are the continuous homomorphisms `Gal(Ω/K) → M`, for
the discrete topology on `M`. -/
noncomputable def constantNonabelianH1EquivOfComm (M : Type u) [CommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] :
    Sheaf.NonabelianH1 (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of K)) M) ≃
      (Gal(Ω/K) →ₜ* M) :=
  (constantNonabelianH1Equiv K Ω M).trans NonabelianH1.quotientConjSetoidEquiv

end TauCeti.FiniteEtaleScheme
