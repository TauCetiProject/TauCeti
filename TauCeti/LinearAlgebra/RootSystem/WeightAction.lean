/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.Algebra.Module.Equiv.IntLinear
public import TauCeti.LinearAlgebra.Reflection
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Which linear automorphisms of the weight space are automorphisms of a root pairing

An automorphism of a root pairing `P` is determined by its action on the weight space
(`RootPairing.Equiv.weightHom_injective`), so the group of automorphisms acts faithfully on it
(`RootPairing.Equiv.faithfulSMul_aut`). Likewise, homomorphisms and equivalences between two root
pairings are determined by their weight maps (`RootPairing.Hom.weightMap_injective`,
`RootPairing.Equiv.weightEquiv_injective`). This file describes the linear automorphisms `g` that
arise, for finitely many roots.

* `g` comes from an automorphism of `P` exactly when it carries each root to a root and the
  corresponding coroot functional to the coroot functional of that root
  (`RootPairing.mem_range_weightHom_iff`), or equivalently when it carries the roots to roots and
  conjugates their reflections accordingly
  (`RootPairing.mem_range_weightHom_iff_forall_reflection`).
* If the roots do not span the weight space, preserving the roots is not enough: on `ℤ²` with the
  roots `± (1, 0)`, the shear `(x, y) ↦ (x + y, y)` fixes the roots and moves the coroots. It is
  enough if `g` also normalizes a finite group containing the reflections
  (`RootPairing.mem_range_weightHom_of_conj_mem`). For the root datum of a reductive group with
  respect to a maximal torus, the Weyl group is such a group. It acts on the characters of the
  torus, so the finite group is allowed to live in any group containing the linear automorphisms.
* The same holds for a linear equivalence between the weight spaces of two root pairings, if a
  finite group contains the reflections of the second and the transported reflections of the first
  (`RootPairing.exists_weightEquiv_eq_of_conj_mem`). This compares the root data of two maximal
  tori.

The inverse of `TauCeti.mulAutMultiplicativeEquivIntLinearEquiv` identifies the linear
automorphisms of the lattice `M` with the automorphisms of the character group `Multiplicative M`
of a torus. We describe the images of automorphisms and reflections of a root
pairing (`RootPairing.Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_weightHom`,
`RootPairing.Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection`), and the action on
characters of an automorphism transported along an equivalence
(`RootPairing.Equiv.toMulAut_autCongr_eq_iff`).

A group acting on the weight space by such automorphisms acts on the root pairing
(`RootPairing.autOfWeightAction`). Conversely, an action on the root pairing gives a
representation on the weight space (`RootPairing.weightRepresentation`).

## References

* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §§1 and 6.
-/

public section

open TauCeti Module Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **A homomorphism of root pairings is determined by its weight map.** This is
`RootPairing.Hom.weightHom_injective` for two different root pairings. -/
theorem Hom.weightMap_injective {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} :
    Function.Injective (Hom.weightMap : P.Hom Q → M →ₗ[R] M₂) := by
  intro f g hfg
  ext x
  · rw [hfg]
  · apply P.flip.toPerfPair.injective
    simp_rw [← Hom.weight_coweight_transpose_apply, hfg]
  · apply Q.root.injective
    simp_rw [← Hom.root_weightMap_apply, hfg]

namespace Equiv

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  (P : RootPairing ι R M N) (Q : RootPairing ι₂ R M₂ N₂)

/-- An automorphism of a root pairing is determined by its action on the weight space. -/
instance faithfulSMul_aut : FaithfulSMul P.Aut M :=
  ⟨fun h ↦ weightHom_injective P (LinearEquiv.ext h)⟩

/-- An equivalence of root pairings from its action on weights and on indices: a linear equivalence
which carries roots to roots and coroot functionals to coroot functionals. In contrast to
`RootPairing.Equiv.mk'`, neither finiteness nor spanning is assumed. -/
noncomputable def ofWeightEquiv (g : M ≃ₗ[R] M₂) (e : ι ≃ ι₂)
    (hroot : ∀ i, g (P.root i) = Q.root (e i))
    (hcoroot : ∀ i x, Q.coroot' (e i) (g x) = P.coroot' i x) : P.Equiv Q where
  weightMap := g
  coweightMap := Q.flip.toPerfPair.trans (g.dualMap.trans P.flip.toPerfPair.symm)
  indexEquiv := e
  weight_coweight_transpose := by ext; simp
  root_weightMap := by ext; simp [hroot]
  coroot_coweightMap := by
    ext i
    apply P.flip.toPerfPair.injective
    ext x
    obtain ⟨j, rfl⟩ := e.surjective i
    simpa using hcoroot j x
  bijective_weightMap := g.bijective
  bijective_coweightMap := LinearEquiv.bijective _

variable {P Q} {g : M ≃ₗ[R] M₂} {e : ι ≃ ι₂} (hroot : ∀ i, g (P.root i) = Q.root (e i))
  (hcoroot : ∀ i x, Q.coroot' (e i) (g x) = P.coroot' i x)

@[simp]
theorem weightEquiv_ofWeightEquiv : (ofWeightEquiv P Q g e hroot hcoroot).weightEquiv = g :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp]
theorem weightMap_ofWeightEquiv : (ofWeightEquiv P Q g e hroot hcoroot).weightMap = g :=
  (rfl)

/-- The coweight map of `RootPairing.Equiv.ofWeightEquiv` is the transpose of the action on
weights. -/
@[simp]
theorem coweightMap_ofWeightEquiv : (ofWeightEquiv P Q g e hroot hcoroot).coweightMap =
    Q.flip.toPerfPair.trans (g.dualMap.trans P.flip.toPerfPair.symm) :=
  (rfl)

@[simp]
theorem indexEquiv_ofWeightEquiv : (ofWeightEquiv P Q g e hroot hcoroot).indexEquiv = e :=
  (rfl)

/-- **An equivalence of root pairings is determined by its action on weights.** This is
`RootPairing.Equiv.weightHom_injective` for two different root pairings. -/
theorem weightEquiv_injective :
    Function.Injective (weightEquiv : P.Equiv Q → M ≃ₗ[R] M₂) := by
  intro e e' h
  have hhom : e.toHom = e'.toHom :=
    Hom.weightMap_injective (LinearMap.ext fun x ↦ by
      rw [← weightEquiv_apply, ← weightEquiv_apply, h])
  exact Equiv.ext (congrArg Hom.weightMap hhom) (congrArg Hom.coweightMap hhom)
    (congrArg Hom.indexEquiv hhom)

/-- Let `e` be an equivalence of root pairings. The automorphism of the group `Multiplicative M₂` of
characters given by the transport of `v` along `e` is `w` exactly when `w` acts on the images of the
weights as `v` acts on the weights. -/
theorem toMulAut_autCongr_eq_iff (e : P.Equiv Q) {v : P.Aut} {w : MulAut (Multiplicative M₂)} :
    MulDistribMulAction.toMulAut Q.Aut (Multiplicative M₂) (e.autCongr v) = w ↔
      ∀ x, w (.ofAdd (e.weightEquiv x)) = .ofAdd (e.weightEquiv (v • x)) := by
  rw [DFunLike.ext_iff, Multiplicative.ofAdd.surjective.forall, e.weightEquiv.surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
    ← Multiplicative.ofAdd_smul, autCongr_smul, eq_comm]

end Equiv

variable {P : RootPairing ι R M N}

section Multiplicative

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ N] {P : RootPairing ι ℤ M N}

/-- An automorphism of an integral root pairing acts on the group `Multiplicative M` through its
action on the weight space. -/
theorem Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_weightHom (f : P.Aut) :
    (mulAutMultiplicativeEquivIntLinearEquiv M).symm (Equiv.weightHom P f) =
      MulDistribMulAction.toMulAut P.Aut (Multiplicative M) f :=
  MulEquiv.ext fun χ ↦ by
    rw [mulAutMultiplicativeEquivIntLinearEquiv_symm_apply_apply, weightHom_apply_eq_smul,
      Multiplicative.ofAdd_smul, ofAdd_toAdd, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply]

/-- A reflection of the weight space and the corresponding automorphism of an integral root pairing
act in the same way on the group `Multiplicative M`. -/
theorem Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection (i : ι) :
    (mulAutMultiplicativeEquivIntLinearEquiv M).symm (P.reflection i) =
      MulDistribMulAction.toMulAut P.Aut (Multiplicative M) (Equiv.reflection P i) := by
  rw [← Equiv.reflection_weightEquiv, ← Equiv.weightHom_apply,
    Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_weightHom]

end Multiplicative

section Finite

variable [Finite ι]

/-- **A linear automorphism of the weight space comes from an automorphism of the root pairing
exactly when it carries roots to roots and their coroot functionals to the corresponding coroot
functionals.** -/
theorem mem_range_weightHom_iff {g : M ≃ₗ[R] M} :
    g ∈ (Equiv.weightHom P).range ↔
      ∀ i, ∃ j, g (P.root i) = P.root j ∧ ∀ x, P.coroot' j (g x) = P.coroot' i x := by
  constructor
  · rintro ⟨φ, rfl⟩ i
    exact ⟨φ.indexEquiv i, φ.toHom.root_weightMap_apply P P i,
      fun x ↦ φ.toHom.coroot'_weightMap i x⟩
  · intro h
    choose e hroot hcoroot using h
    have he : Function.Injective e := fun i j hij ↦
      P.root.injective (g.injective (by rw [hroot, hroot, hij]))
    exact ⟨Equiv.ofWeightEquiv P P g (_root_.Equiv.ofBijective e he.bijective_of_finite)
      hroot hcoroot, by rw [Equiv.weightHom_apply, Equiv.weightEquiv_ofWeightEquiv]⟩

/-- A linear automorphism of the weight space comes from an automorphism of the root pairing exactly
when it carries each root to a root and conjugates the reflection in the one to the reflection in
the other. -/
theorem mem_range_weightHom_iff_forall_reflection [IsAddTorsionFree R]
    {g : M ≃ₗ[R] M} :
    g ∈ (Equiv.weightHom P).range ↔
      ∀ i, ∃ j, g (P.root i) = P.root j ∧ g * P.reflection i * g⁻¹ = P.reflection j := by
  rw [mem_range_weightHom_iff]
  refine forall_congr' fun i ↦ exists_congr fun j ↦ and_congr_right fun hij ↦ ?_
  rw [mul_inv_eq_iff_eq_mul, LinearEquiv.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [mul_apply_eq_comp, reflection_apply, map_sub, map_smul, hij, sub_right_inj]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  -- Evaluating the coroot functional on `a • P.root j = b • P.root j` gives `a * 2 = b * 2`.
  have h2 : 2 • (P.coroot' j (g x) - P.coroot' i x) = 0 := by
    rw [smul_sub, sub_eq_zero]
    simpa [mul_comm] using (congrArg (P.coroot' j) h).symm
  exact sub_eq_zero.mp ((nsmul_eq_zero_iff_right two_ne_zero).mp h2)

end Finite

/-- **Preserving the roots is enough for isomorphisms matching finite groups that contain the
reflections.** A linear equivalence `g` of weight spaces which carries the roots of `P` onto those
of `Q` is the weight map of an equivalence of root pairings if the reflections of `Q` and the
conjugates by `g` of the reflections of `P` lie in one finite group `W`: a finite group contains
only one reflection in a given vector. The finite group `W` is a subgroup of any group `G` into
which the linear automorphisms embed by `φ`, such as the automorphisms of a character group
identified with `M₂`. -/
theorem exists_weightEquiv_eq_of_conj_mem {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] [IsAddTorsionFree R] (P : RootPairing ι R M N)
    (Q : RootPairing ι₂ R M₂ N₂) {G : Type*} [Group G] {φ : (M₂ ≃ₗ[R] M₂) →* G}
    (hφ : Function.Injective φ) (W : Subgroup G) [Finite W] {g : M ≃ₗ[R] M₂}
    (hP : ∀ i, φ ((g.symm.trans (P.reflection i)).trans g) ∈ W)
    (hQ : ∀ j, φ (Q.reflection j) ∈ W) (hroot : g '' range P.root = range Q.root) :
    ∃ e : P.Equiv Q, e.weightEquiv = g := by
  have : Finite (W.comap φ) := ((W : Set G).toFinite.preimage hφ.injOn).to_subtype
  have hg (i : ι) : ∃ j, Q.root j = g (P.root i) :=
    hroot.subset (mem_image_of_mem _ (mem_range_self i))
  choose e he using hg
  have hbij : Function.Bijective e := by
    refine ⟨fun i j hij ↦ P.root.injective (g.injective (by rw [← he, ← he, hij])), fun j ↦ ?_⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hroot.superset (mem_range_self j)
    exact ⟨i, Q.root.injective ((he i).trans hi)⟩
  refine ⟨Equiv.ofWeightEquiv P Q g (_root_.Equiv.ofBijective e hbij) (fun i ↦ (he i).symm)
    fun i x ↦ ?_, Equiv.weightEquiv_ofWeightEquiv _ _⟩
  -- The coroot functional of `i`, transported by `g`, is that of a reflection in `Q.root (e i)`.
  let f : Dual R M₂ := P.coroot' i ∘ₗ g.symm.toLinearMap
  have hf : f (Q.root (e i)) = 2 := by
    simp only [f, he, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, g.symm_apply_apply]
    exact P.root_coroot'_eq_pairing i i ▸ P.pairing_same i
  have hfW : Module.reflection hf = (g.symm.trans (P.reflection i)).trans g := by
    ext y
    simp [f, reflection_apply, Module.reflection_apply, he]
  have hQW : Module.reflection (Q.coroot_root_two (e i)) = Q.reflection (e i) := by
    ext y
    simp [reflection_apply, Module.reflection_apply]
  have h := Dual.eq_of_reflection_mem (W.comap φ) (Q.coroot_root_two (e i)) hf
    (Subgroup.mem_comap.mpr (hQW ▸ hQ (e i))) (Subgroup.mem_comap.mpr (hfW ▸ hP i))
  simpa [f] using LinearMap.congr_fun h (g x)

section Finite

variable [Finite ι]

/-- **Preserving the roots is enough for automorphisms normalizing a finite group that contains the
reflections.** This is the case of an automorphism in
`RootPairing.exists_weightEquiv_eq_of_conj_mem`. -/
theorem mem_range_weightHom_of_conj_mem [IsAddTorsionFree R] {G : Type*} [Group G]
    {φ : (M ≃ₗ[R] M) →* G} (hφ : Function.Injective φ) (W : Subgroup G) [Finite W]
    (hW : ∀ i, φ (P.reflection i) ∈ W) {g : M ≃ₗ[R] M}
    (hg : ∀ w, φ w ∈ W → φ (g * w * g⁻¹) ∈ W) (hroot : ∀ i, g (P.root i) ∈ range P.root) :
    g ∈ (Equiv.weightHom P).range := by
  have hsub : g '' range P.root ⊆ range P.root :=
    image_subset_iff.mpr (range_subset_iff.mpr hroot)
  -- An injective map from the finite set of roots to itself is onto.
  have heq : g '' range P.root = range P.root :=
    eq_of_subset_of_ncard_le hsub (ncard_image_of_injective _ g.injective).ge
  have hconj (i : ι) : (g.symm.trans (P.reflection i)).trans g = g * P.reflection i * g⁻¹ := by
    ext x
    simp
  obtain ⟨e, he⟩ := exists_weightEquiv_eq_of_conj_mem P P hφ W
    (fun i ↦ hconj i ▸ hg _ (hW i)) hW heq
  exact ⟨e, by rw [Equiv.weightHom_apply, he]⟩

end Finite

section Action

variable {Γ : Type*} [Group Γ] (ρ : Γ →* (M ≃ₗ[R] M))
  (hρ : ∀ γ, ρ γ ∈ (Equiv.weightHom P).range)

/-- The action on a root pairing of a group which acts on the weight space through automorphisms of
the root pairing. -/
noncomputable def autOfWeightAction : Γ →* P.Aut :=
  (MonoidHom.ofInjective (Equiv.weightHom_injective P)).symm.toMonoidHom.comp
    (ρ.codRestrict _ hρ)

/-- The constructed action has the given weight maps, as a statement about
`RootPairing.Equiv.weightHom`. -/
theorem weightHom_autOfWeightAction (γ : Γ) :
    Equiv.weightHom P (autOfWeightAction ρ hρ γ) = ρ γ :=
  congrArg Subtype.val <|
    (MonoidHom.ofInjective (Equiv.weightHom_injective P)).apply_symm_apply
      ((ρ.codRestrict _ hρ) γ)

/-- The constructed action has the given weight maps. -/
@[simp]
theorem weightEquiv_autOfWeightAction (γ : Γ) :
    Equiv.weightEquiv (autOfWeightAction ρ hρ γ) = ρ γ := by
  rw [← Equiv.weightHom_apply, weightHom_autOfWeightAction]

/-- The constructed action on the root pairing extends the given action on the weight space. -/
@[simp]
theorem autOfWeightAction_smul (γ : Γ) (x : M) : autOfWeightAction ρ hρ γ • x = ρ γ x :=
  LinearEquiv.congr_fun (weightHom_autOfWeightAction ρ hρ γ) x

end Action

section Representation

variable (P) {Γ Γ' : Type*} [Monoid Γ] [Monoid Γ'] (μ : Γ →* P.Aut)

/-- The representation on weights attached to an action on a root pairing. -/
noncomputable def weightRepresentation : Representation R Γ M :=
  (Representation.ofDistribMulAction R P.Aut M).comp μ

@[simp]
theorem weightRepresentation_apply (σ : Γ) (x : M) :
    P.weightRepresentation μ σ x = μ σ • x :=
  (rfl)

/-- The action on weights permutes the roots via the permutation on indices. -/
theorem weightRepresentation_root (σ : Γ) (i : ι) :
    P.weightRepresentation μ σ (P.root i) = P.root ((μ σ).indexEquiv i) := by
  rw [weightRepresentation_apply, Equiv.root_indexEquiv_eq_smul]

/-- The weight representation of an action restricted along `f` is the restricted
representation. -/
@[simp]
theorem weightRepresentation_comp (f : Γ' →* Γ) :
    P.weightRepresentation (μ.comp f) = (P.weightRepresentation μ).comp f :=
  (rfl)

/-- The weight representation of the trivial action is trivial. -/
instance isTrivial_weightRepresentation_one :
    (P.weightRepresentation (1 : Γ →* P.Aut)).IsTrivial where
  out σ := LinearMap.ext fun x ↦ by simp

end Representation

end RootPairing
