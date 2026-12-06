/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Torsor
public import TauCeti.AlgebraicGeometry.Sites.Etale.ConstantSheaf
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
functions (`TauCeti.FiniteEtaleScheme.grpGerm_constantSection`). Hence `Gal(Ω/K)`, which acts on
germs by moving the point, fixes it. The map is surjective because a locally constant function is
constant on the members of an étale cover, whose pullback to the Galois site covers it, as the
restriction functor is cocontinuous. It is injective because the finite étale scheme attached to a
nonempty finite `Gal(Ω/K)`-set is nonempty
(`TauCeti.FiniteEtaleScheme.nonempty_galoisSiteFunctor_obj_left`), so distinct constant functions
on it stay distinct.

## Main definitions

* `TauCeti.FiniteEtaleScheme.constantStalkMulEquiv K Ω M`: the stalk of the constant sheaf of
  groups with value `M`, restricted to the Galois site, is `M`.
* `TauCeti.FiniteEtaleScheme.constantStalkContinuousMulEquiv K Ω M`: the same isomorphism as a
  topological isomorphism, for the discrete topologies on `M` and on the stalk.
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

variable (M : Type u) [Group M]

/-- The restriction to finite continuous `Gal(Ω/K)`-sets of the constant étale sheaf of groups
with value `M` on `Spec K`. -/
noncomputable abbrev constantGaloisSheaf :
    Sheaf (ContAction.jointlySurjectiveTopology Gal(Ω/K)) GrpCat.{u} :=
  galoisSheaf K Ω (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of K)) M)

/-- The homomorphism from `M` to the sections of `constantGaloisSheaf K Ω M` over `T` that sends
`m` to the constant section with value `m`. -/
noncomputable abbrev constantSection (T : ContAction FintypeCat.{u} Gal(Ω/K)) :
    M →* (constantGaloisSheaf K Ω M).obj.obj (op T) :=
  LocallyConstant.constMonoidHom (X := ((galoisSiteFunctor K Ω).obj T).left)

/-- The constant section with value `m` is the constant function `m`. Not a `simp` lemma, like
`map_constantSection`. -/
theorem constantSection_apply (T : ContAction FintypeCat.{u} Gal(Ω/K)) (m : M) :
    constantSection K Ω M T m = LocallyConstant.const ((galoisSiteFunctor K Ω).obj T).left m :=
  (rfl)

/-- Restriction in `constantGaloisSheaf K Ω M` along `f` is composition with the underlying
continuous map of the morphism of finite étale `K`-schemes attached to `f`. -/
theorem constantGaloisSheaf_obj_map_apply {T T' : ContAction FintypeCat.{u} Gal(Ω/K)}
    (f : T' ⟶ T) (z : (constantGaloisSheaf K Ω M).obj.obj (op T)) :
    (constantGaloisSheaf K Ω M).obj.map f.op z =
      LocallyConstant.comap ((galoisSiteFunctor K Ω).map f).left.base.hom z :=
  (rfl)

/-- Constant sections restrict to constant sections. Not a `simp` lemma: `simp` first unfolds the
restriction of `constantGaloisSheaf`. -/
theorem map_constantSection {T T' : ContAction FintypeCat.{u} Gal(Ω/K)} (f : T' ⟶ T) (m : M) :
    (constantGaloisSheaf K Ω M).obj.map f.op (constantSection K Ω M T m) =
      constantSection K Ω M T' m :=
  (rfl)

/-- A chosen point of the Galois site, at which constant germs are taken. -/
private noncomputable def basePoint : (ContAction.fiberFunctor Gal(Ω/K)).Elements :=
  (ContAction.point Gal(Ω/K)).isCofiltered.nonempty.some

/-- The map from `M` to the stalk at the Galois point of the constant sheaf of groups, sending `m`
to the germ of the constant function `m`. -/
noncomputable def constantStalkHom :
    M →* (ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj :=
  ((ContAction.point Gal(Ω/K)).grpGerm (constantGaloisSheaf K Ω M).obj (basePoint K Ω).obj
    (basePoint K Ω).val).comp (constantSection K Ω M (basePoint K Ω).obj)

/-- The germ of a constant function does not depend on the point at which it is taken. -/
@[simp]
theorem grpGerm_constantSection (T : ContAction FintypeCat.{u} Gal(Ω/K))
    (t : (ContAction.fiberFunctor Gal(Ω/K)).obj T) (m : M) :
    (ContAction.point Gal(Ω/K)).grpGerm (constantGaloisSheaf K Ω M).obj T t
        (constantSection K Ω M T m) =
      constantStalkHom K Ω M m := by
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
  exact h₂.symm.trans h₁

/-- Every element of the stalk of the constant sheaf of groups is the germ of a constant
function. -/
theorem constantStalkHom_surjective : Function.Surjective (constantStalkHom K Ω M) := by
  -- A locally constant function is constant on the members of an étale cover, whose pullback to
  -- the Galois site covers.
  intro p
  obtain ⟨T, t, z, rfl⟩ := (ContAction.point Gal(Ω/K)).exists_grpGerm_eq _ p
  -- `z` as a section of the presheaf of sets of locally constant functions; it is `z` itself.
  let z' := (Scheme.etaleLocallyConstantGrpPresheafCompForgetIso (Spec (.of K)) M).hom.app
    (op ((galoisSiteFunctor K Ω).obj T)) z
  have hz : z' = z := Scheme.etaleLocallyConstantGrpPresheafCompForgetIso_hom_app_apply _ _ _ z
  have hR := Presheaf.imageSieve_mem (Scheme.smallEtaleTopology (Spec (.of K)))
    ((Scheme.constToEtaleLocallyConstantPresheaf (Spec (.of K))).app M) z'
  obtain ⟨T', f, ⟨m, hm⟩, t', rfl⟩ := ContAction.mem_jointlySurjectiveTopology_iff.1
    ((galoisSiteFunctor K Ω).cover_lift (ContAction.jointlySurjectiveTopology Gal(Ω/K))
      (Scheme.smallEtaleTopology _) hR) t
  refine ⟨m, ?_⟩
  have hm' : LocallyConstant.comap ((galoisSiteFunctor K Ω).map f).left.base.hom z =
      LocallyConstant.const _ m := by
    rw [hz] at hm
    simpa using hm.symm
  rw [← grpGerm_constantSection K Ω M T' t', ← GrothendieckTopology.Point.grpGerm_map,
    constantSection_apply, constantGaloisSheaf_obj_map_apply, hm']

/-- The germ of a constant function determines the constant. -/
theorem constantStalkHom_injective : Function.Injective (constantStalkHom K Ω M) := by
  -- The finite étale scheme over which two constant germs agree is nonempty.
  intro m m' h
  rw [constantStalkHom, MonoidHom.comp_apply, MonoidHom.comp_apply,
    GrothendieckTopology.Point.grpGerm_eq_iff'] at h
  obtain ⟨W, f, w, -, hf⟩ := h
  rw [map_constantSection, map_constantSection, constantSection_apply, constantSection_apply] at hf
  obtain ⟨y⟩ := nonempty_galoisSiteFunctor_obj_left K Ω w
  -- The constant functions with values `m` and `m'` take these values at `y`.
  simpa using LocallyConstant.congr_fun hf y

/-- **The stalk of the constant sheaf of groups at the Galois point.** The stalk at the point of
finite continuous `Gal(Ω/K)`-sets of the restriction of the constant étale sheaf of groups with
value `M` on `Spec K` is `M`, through the germs of constant functions. -/
noncomputable def constantStalkMulEquiv :
    M ≃* (ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj :=
  MulEquiv.ofBijective (constantStalkHom K Ω M)
    ⟨constantStalkHom_injective K Ω M, constantStalkHom_surjective K Ω M⟩

@[simp]
theorem constantStalkMulEquiv_apply (m : M) :
    constantStalkMulEquiv K Ω M m = constantStalkHom K Ω M m :=
  (rfl)

@[simp]
theorem constantStalkMulEquiv_symm_apply (m : M) :
    (constantStalkMulEquiv K Ω M).symm (constantStalkHom K Ω M m) = m :=
  (constantStalkMulEquiv K Ω M).symm_apply_apply m

/-- **`Gal(Ω/K)` acts trivially on the stalk of the constant sheaf of groups.** -/
@[simp]
theorem smul_constantStalk (g : Gal(Ω/K))
    (x : (ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj) : g • x = x := by
  -- `Gal(Ω/K)` acts on germs by moving the point, and constant germs do not depend on the point.
  obtain ⟨m, rfl⟩ := constantStalkHom_surjective K Ω M x
  rw [constantStalkHom, MonoidHom.comp_apply, ContAction.smul_grpGerm,
    grpGerm_constantSection, grpGerm_constantSection]

/-- The discrete topology on the stalk of `constantGaloisSheaf K Ω M`, the topology for which
`nonabelianH1EquivGalois` classifies its torsors by continuous Galois cohomology. -/
noncomputable instance :
    TopologicalSpace ((ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj) :=
  ⊥

instance :
    DiscreteTopology ((ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj) :=
  ⟨rfl⟩

variable [TopologicalSpace M] [DiscreteTopology M]

/-- `constantStalkMulEquiv K Ω M` as a topological isomorphism, for the discrete topologies. -/
noncomputable def constantStalkContinuousMulEquiv :
    M ≃ₜ* (ContAction.point Gal(Ω/K)).GrpStalk (constantGaloisSheaf K Ω M).obj where
  toMulEquiv := constantStalkMulEquiv K Ω M
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp]
theorem constantStalkContinuousMulEquiv_apply (m : M) :
    constantStalkContinuousMulEquiv K Ω M m = constantStalkHom K Ω M m :=
  (rfl)

@[simp]
theorem constantStalkContinuousMulEquiv_symm_apply (m : M) :
    (constantStalkContinuousMulEquiv K Ω M).symm (constantStalkHom K Ω M m) = m :=
  (constantStalkContinuousMulEquiv K Ω M).symm_apply_apply m

/-- **Étale torsors under a constant group over a field.** For a field `K` with separable closure
`Ω` and a group `M`, the classes of étale torsors over `Spec K` under the constant sheaf of groups
with value `M` are the continuous homomorphisms `Gal(Ω/K) → M` up to conjugation by `M`, for the
discrete topology on `M`. -/
noncomputable def constantNonabelianH1Equiv :
    Sheaf.NonabelianH1 (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of K)) M) ≃
      Quotient (NonabelianH1.conjSetoid Gal(Ω/K) M) :=
  (nonabelianH1EquivGalois K Ω _).trans <|
    (NonabelianH1.equivOfTrivial (smul_constantStalk K Ω M)).trans <|
      NonabelianH1.quotientConjSetoidCongr (constantStalkContinuousMulEquiv K Ω M).symm

/-- `constantNonabelianH1Equiv K Ω M` sends the class of a torsor to the conjugacy class of the
homomorphism given by the class of the stalk of its restriction to the Galois site
(`nonabelianH1EquivGalois_mk`), read in `M` through `constantStalkMulEquiv`. -/
@[simp]
theorem constantNonabelianH1Equiv_mk
    (P : Sheaf.Torsor (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of K)) M)) :
    constantNonabelianH1Equiv K Ω M (Sheaf.NonabelianH1.mk P) =
      NonabelianH1.quotientConjSetoidCongr (constantStalkContinuousMulEquiv K Ω M).symm
        (NonabelianH1.equivOfTrivial (smul_constantStalk K Ω M)
          (ContAction.torsorStalkSmoothTorsor (P.restrict _ (galoisSiteFunctor K Ω))).cls) := by
  rw [constantNonabelianH1Equiv, Equiv.trans_apply, Equiv.trans_apply, nonabelianH1EquivGalois_mk]

/-- `constantNonabelianH1Equiv K Ω M` sends the class of a torsor to the conjugacy class of
`g ↦ x /ₛ (g • x)`, read in `M` through `constantStalkMulEquiv`, for any point `x` of the stalk of
its restriction to the Galois site. -/
theorem constantNonabelianH1Equiv_mk_eq
    (P : Sheaf.Torsor (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of K)) M))
    (x : (ContAction.torsorStalkSmoothTorsor (P.restrict _ (galoisSiteFunctor K Ω))).carrier) :
    constantNonabelianH1Equiv K Ω M (Sheaf.NonabelianH1.mk P) =
      Quotient.mk _
        ((constantStalkContinuousMulEquiv K Ω M).symm.continuousMonoidHomCongrRightEquiv
          (NonabelianH1.Cocycle.equivOfTrivial (smul_constantStalk K Ω M)
            ((ContAction.torsorStalkSmoothTorsor _).cocycle x))) := by
  rw [constantNonabelianH1Equiv_mk, NonabelianH1.SmoothTorsor.cls_eq _ x,
    NonabelianH1.equivOfTrivial_mk, NonabelianH1.quotientConjSetoidCongr_mk]

/-- **Étale torsors under a constant commutative group over a field.** For a field `K` with
separable closure `Ω` and a commutative group `M`, the classes of étale torsors over `Spec K` under
the constant sheaf of groups with value `M` are the continuous homomorphisms `Gal(Ω/K) → M`, for
the discrete topology on `M`. -/
noncomputable def constantNonabelianH1EquivOfComm (M : Type u) [CommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] :
    Sheaf.NonabelianH1 (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of K)) M) ≃
      (Gal(Ω/K) →ₜ* M) :=
  (constantNonabelianH1Equiv K Ω M).trans NonabelianH1.quotientConjSetoidEquiv

/-- `constantNonabelianH1EquivOfComm K Ω M` sends the class of a torsor to the homomorphism given by
the class of the stalk of its restriction to the Galois site, read in `M` through
`constantStalkMulEquiv`. -/
@[simp]
theorem constantNonabelianH1EquivOfComm_mk (M : Type u) [CommGroup M] [TopologicalSpace M]
    [DiscreteTopology M]
    (P : Sheaf.Torsor (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of K)) M)) :
    constantNonabelianH1EquivOfComm K Ω M (Sheaf.NonabelianH1.mk P) =
      NonabelianH1.quotientConjSetoidEquiv
        (NonabelianH1.quotientConjSetoidCongr (constantStalkContinuousMulEquiv K Ω M).symm
          (NonabelianH1.equivOfTrivial (smul_constantStalk K Ω M)
            (ContAction.torsorStalkSmoothTorsor (P.restrict _ (galoisSiteFunctor K Ω))).cls)) := by
  rw [constantNonabelianH1EquivOfComm, Equiv.trans_apply, constantNonabelianH1Equiv_mk]

end TauCeti.FiniteEtaleScheme
