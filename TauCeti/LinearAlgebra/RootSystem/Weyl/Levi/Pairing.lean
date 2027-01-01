/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Restrict
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# The root pairing of a standard Levi subgroup

Let `b` be a base of a root pairing `P` with weight space `M` and coweight space `N`, and let `J` be
a set of simple roots. The standard Levi subgroup `M_J` has the same maximal torus as the ambient
group, and its roots are the roots in the span of `J` (`TauCeti.leviRoots`). This file defines the
**root pairing of `M_J`** (`RootPairing.Base.leviPairing`): the spaces `M` and `N` and their pairing
are those of `P`, and only the roots and coroots are restricted. Its roots need not span, even if
those of `P` do.

If `P` is finite and crystallographic over a domain of characteristic zero, `J` is a base of this
root pairing (`RootPairing.Base.leviBase`), and a root of `M_J` is positive for it exactly when it
is positive for `b`. An automorphism of `P` which permutes the roots of `M_J` restricts to an
automorphism of the root pairing of `M_J` (`RootPairing.Base.leviAut`).

The construction restricts `P` to a reflection-stable set of roots (`RootPairing.restrictIdx`), as
does the root pairing of the indivisible roots, `RootPairing.indivisible` in
`TauCeti.LinearAlgebra.RootSystem.Indivisible`.

## Main definitions

* `RootPairing.Base.leviPairing`: the root pairing of `M_J`.
* `RootPairing.Base.leviBase`: its base `J`.
* `RootPairing.Base.leviAut`: the restriction of an automorphism.
* `RootPairing.Base.leviBasedAction`: the restriction of an action by based automorphisms which
  preserve `J`.

## Main results

* `RootPairing.Base.isPos_leviBase_iff`: positivity for `J` is positivity for `b`.
* `RootPairing.Base.corootSpan_leviPairing` and
  `RootPairing.Base.closure_range_coreflection_leviPairing`: the coroot lattice of `M_J` is spanned
  by the simple coroots of `J`, and its coreflections generate the same group as those of `J`.
* `RootPairing.Base.leviAut_mul`, `RootPairing.Base.leviAut_pow`, `RootPairing.Base.inv_leviAut`:
  restriction is compatible with the group operations.
* `RootPairing.Base.leviAut_mem_basedAut`: a based automorphism which permutes the roots of `M_J`
  restricts to a based one.
* `RootPairing.Base.exists_weylGroup_smul_eq_of_leviPairing`: the Weyl group of `M_J` acts on the
  weights through elements of the Weyl group of `P`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS (2003), II.1.7–1.8 (the root
  datum of a standard Levi subgroup).
-/

public section

open Function Set TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base) (J : Set b.support)

/-- **The root pairing of the standard Levi subgroup** of a set `J` of simple roots: the root
pairing on the same weight and coweight spaces, with the same pairing, whose roots are the roots in
the span of `J` and whose coroots are their coroots. -/
def leviPairing : RootPairing (leviRoots P b J) R M N :=
  P.restrictIdx (· ∈ leviRoots P b J) fun _ ↦ reflectionPerm_mem_leviRoots_iff

/-- The root pairing of `M_J` is the restriction of `P` to the roots of `M_J`. -/
theorem leviPairing_def : b.leviPairing J =
    P.restrictIdx (· ∈ leviRoots P b J) fun _ ↦ reflectionPerm_mem_leviRoots_iff :=
  (rfl)

@[simp]
theorem leviPairing_toLinearMap : (b.leviPairing J).toLinearMap = P.toLinearMap :=
  P.restrictIdx_toLinearMap _ _

@[simp]
theorem leviPairing_root (i : leviRoots P b J) : (b.leviPairing J).root i = P.root i :=
  P.restrictIdx_root _ _ i

@[simp]
theorem leviPairing_coroot (i : leviRoots P b J) : (b.leviPairing J).coroot i = P.coroot i :=
  P.restrictIdx_coroot _ _ i

@[simp]
theorem coe_leviPairing_reflectionPerm (i j : leviRoots P b J) :
    ((b.leviPairing J).reflectionPerm i j : ι) = P.reflectionPerm i j :=
  P.coe_restrictIdx_reflectionPerm _ _ i j

@[simp]
theorem leviPairing_pairing (i j : leviRoots P b J) :
    (b.leviPairing J).pairing i j = P.pairing i j :=
  P.restrictIdx_pairing _ _ i j

@[simp]
theorem leviPairing_root' (i : leviRoots P b J) : (b.leviPairing J).root' i = P.root' i :=
  P.restrictIdx_root' _ _ i

@[simp]
theorem leviPairing_coroot' (i : leviRoots P b J) : (b.leviPairing J).coroot' i = P.coroot' i :=
  P.restrictIdx_coroot' _ _ i

@[simp]
theorem leviPairing_reflection (i : leviRoots P b J) :
    (b.leviPairing J).reflection i = P.reflection i :=
  P.restrictIdx_reflection _ _ i

@[simp]
theorem leviPairing_coreflection (i : leviRoots P b J) :
    (b.leviPairing J).coreflection i = P.coreflection i :=
  P.restrictIdx_coreflection _ _ i

instance {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (b.leviPairing J).IsValuedIn S :=
  inferInstanceAs ((P.restrictIdx _ _).IsValuedIn S)

@[simp]
theorem leviPairing_pairingIn {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S]
    (i j : leviRoots P b J) : (b.leviPairing J).pairingIn S i j = P.pairingIn S i j :=
  P.restrictIdx_pairingIn _ _ i j

instance [P.IsReduced] : (b.leviPairing J).IsReduced :=
  inferInstanceAs (P.restrictIdx _ _).IsReduced

instance [P.flip.IsReduced] : (b.leviPairing J).flip.IsReduced :=
  inferInstanceAs (P.restrictIdx _ _).flip.IsReduced

/-! ### The base `J` -/

section Base

private theorem image_coe_preimage_leviRoots {X : Type*} (f : ι → X) :
    (fun i : leviRoots P b J ↦ f i) '' (Subtype.val ⁻¹' (Subtype.val '' J)) =
      f '' (Subtype.val '' J) := by
  have h : Subtype.val '' J ⊆ leviRoots P b J := image_subset_iff.mpr fun _ ↦ coe_mem_leviRoots
  rw [← image_image f, Subtype.image_preimage_coe, inter_eq_right.mpr h]

private theorem linearIndepOn_coe_preimage_leviRoots {X : Type*} [AddCommGroup X] [Module R X]
    {f : ι → X} (hf : LinearIndepOn R f b.support) :
    LinearIndepOn R (fun i : leviRoots P b J ↦ f i) (Subtype.val ⁻¹' (Subtype.val '' J)) := by
  refine LinearIndepOn.comp_of_image (hf.mono ?_) Subtype.val_injective.injOn
  exact (image_preimage_subset _ _).trans (image_subset_iff.mpr fun j _ ↦ j.property)

variable [CharZero R]

variable {b J} in
private theorem root_mem_or_neg_mem_closure_of_mem_leviRoots {i : ι} (hi : i ∈ leviRoots P b J) :
    P.root i ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J)) ∨
      -P.root i ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J)) := by
  let := P.indexNeg
  refine (IsPos.or_neg b i).imp (root_mem_closure_of_isPos_of_mem_leviRoots · hi) fun h ↦ ?_
  have h' := root_mem_closure_of_isPos_of_mem_leviRoots h (J := J) <|
    (reflectionPerm_mem_leviRoots_iff hi i).mpr hi
  simpa using h'

variable [Finite ι] [IsDomain R] [P.IsCrystallographic]

/-- **The base `J` of the root pairing of the standard Levi subgroup** of `J`. -/
noncomputable def leviBase : (b.leviPairing J).Base where
  support := (toFinite (Subtype.val ⁻¹' (Subtype.val '' J))).toFinset
  linearIndepOn_root := by
    rw [Finite.coe_toFinset, funext (b.leviPairing_root J)]
    exact b.linearIndepOn_coe_preimage_leviRoots J b.linearIndepOn_root
  linearIndepOn_coroot := by
    rw [Finite.coe_toFinset, funext (b.leviPairing_coroot J)]
    exact b.linearIndepOn_coe_preimage_leviRoots J b.linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    have h := root_mem_or_neg_mem_closure_of_mem_leviRoots i.property
    rw [← b.image_coe_preimage_leviRoots J] at h
    rwa [Finite.coe_toFinset, funext (b.leviPairing_root J)]
  coroot_mem_or_neg_mem i := by
    have := Fintype.ofFinite ι
    -- `J` is a set of simple roots for `b.flip` too, since `b.flip.support` is `b.support`.
    have h := root_mem_or_neg_mem_closure_of_mem_leviRoots (b := b.flip) (J := J)
      ((P.leviRoots_flip b J).ge i.property)
    rw [Finite.coe_toFinset, funext (b.leviPairing_coroot J), b.image_coe_preimage_leviRoots J]
    rwa [flip_root] at h

variable {b J} in
/-- The simple roots of the Levi subgroup of `J` are those of `J`. -/
@[simp]
theorem mem_support_leviBase {i : leviRoots P b J} :
    i ∈ (b.leviBase J).support ↔ (i : ι) ∈ Subtype.val '' J := by
  simp [leviBase]

/-- The simple roots of the Levi subgroup of `J`, as roots of `P`. -/
theorem image_coe_support_leviBase :
    Subtype.val '' ((b.leviBase J).support : Set (leviRoots P b J)) = Subtype.val '' J := by
  simpa [leviBase] using b.image_coe_preimage_leviRoots J id

/-- **A root of the Levi subgroup of `J` is positive for the base `J` exactly when it is positive
for `b`.** -/
@[simp]
theorem isPos_leviBase_iff (i : leviRoots P b J) : (b.leviBase J).IsPos i ↔ b.IsPos i := by
  have himage : (b.leviPairing J).root '' (b.leviBase J).support =
      P.root '' (Subtype.val '' J) := by
    rw [← b.image_coe_support_leviBase J, image_image]
    simp
  rw [isPos_iff_root_mem_closure, himage, leviPairing_root]
  refine ⟨fun h ↦ b.isPos_iff_root_mem_closure.mpr (AddSubmonoid.closure_mono ?_ h),
    fun h ↦ root_mem_closure_of_isPos_of_mem_leviRoots h i.property⟩
  exact image_mono (image_subset_iff.mpr fun j _ ↦ j.property)

/-- The coroot lattice of the Levi subgroup of `J` is spanned by the simple coroots of `J`. -/
theorem corootSpan_leviPairing :
    (b.leviPairing J).corootSpan ℤ = Submodule.span ℤ (P.coroot '' (Subtype.val '' J)) := by
  rw [← b.image_coe_support_leviBase J, image_image]
  simpa using (b.leviBase J).span_int_coroot_support.symm

/-- The coreflections of the Levi subgroup of `J` generate the same group as the simple
coreflections of `J`. -/
theorem closure_range_coreflection_leviPairing :
    Subgroup.closure (range (b.leviPairing J).coreflection) =
      Subgroup.closure (P.coreflection '' (Subtype.val '' J)) := by
  rw [← (b.leviBase J).closure_range_coreflection_support, ← b.image_coe_support_leviBase J,
    image_image, image_eq_range]
  simp

end Base

/-! ### Automorphisms -/

section Aut

variable {b J} {δ : P.Aut} (hδ : ∀ i, δ.indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)

/-- **The restriction to the Levi subgroup of `J`** of an automorphism of `P` which permutes the
roots of this subgroup. It acts as before on the weight and coweight spaces. -/
def leviAut : (b.leviPairing J).Aut :=
  Equiv.restrictIdx _ hδ

@[simp]
theorem weightMap_leviAut : (leviAut hδ).weightMap = δ.weightMap :=
  Equiv.weightMap_restrictIdx _ hδ

@[simp]
theorem coweightMap_leviAut : (leviAut hδ).coweightMap = δ.coweightMap :=
  Equiv.coweightMap_restrictIdx _ hδ

@[simp]
theorem weightEquiv_leviAut : (leviAut hδ).weightEquiv = δ.weightEquiv :=
  Equiv.weightEquiv_restrictIdx _ hδ

@[simp]
theorem coweightEquiv_leviAut : (leviAut hδ).coweightEquiv = δ.coweightEquiv :=
  Equiv.coweightEquiv_restrictIdx _ hδ

@[simp]
theorem coe_leviAut_indexEquiv (i : leviRoots P b J) :
    ((leviAut hδ).indexEquiv i : ι) = δ.indexEquiv i :=
  Equiv.coe_restrictIdx_indexEquiv _ hδ i

@[simp]
theorem coe_leviAut_indexEquiv_symm (i : leviRoots P b J) :
    ((leviAut hδ).indexEquiv.symm i : ι) = δ.indexEquiv.symm i :=
  Equiv.coe_restrictIdx_indexEquiv_symm _ hδ i

variable (b J) in
/-- The identity restricts to the identity. -/
@[simp]
theorem leviAut_one : leviAut (b := b) (J := J) (δ := 1) (fun _ ↦ by simp) = 1 :=
  Equiv.restrictIdx_one _

/-- Restriction to the Levi subgroup is multiplicative.

Not a `simp` lemma: `RootPairing.Equiv.mul_eq_comp` rewrites the product first, and
`RootPairing.Base.leviAut_comp_leviAut` then applies. -/
theorem leviAut_mul {ε : P.Aut} (hε : ∀ i, ε.indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J) :
    leviAut hδ * leviAut hε = leviAut (δ := δ * ε) fun i ↦ by simpa using (hδ _).trans (hε i) :=
  Equiv.restrictIdx_mul _ hδ hε

/-- Restriction to the Levi subgroup is multiplicative, stated with `RootPairing.Equiv.comp`, the
`simp` normal form of products of automorphisms. -/
@[simp]
theorem leviAut_comp_leviAut {ε : P.Aut}
    (hε : ∀ i, ε.indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J) :
    (leviAut hδ).comp (leviAut hε) =
      leviAut (δ := δ.comp ε) fun i ↦ by simpa using (hδ _).trans (hε i) :=
  Equiv.restrictIdx_comp_restrictIdx _ hδ hε

/-- Restriction to the Levi subgroup is compatible with powers. -/
@[simp]
theorem leviAut_pow (n : ℕ) :
    leviAut hδ ^ n = leviAut (δ := δ ^ n) fun i ↦ by
      simpa using Equiv.Perm.zpow_apply_iff_of_apply_iff δ.indexEquiv hδ n i :=
  Equiv.restrictIdx_pow _ hδ n

/-- Restriction to the Levi subgroup is compatible with inverses. -/
@[simp]
theorem inv_leviAut :
    (leviAut hδ)⁻¹ = leviAut (δ := δ⁻¹) fun i ↦ by
      simpa using Equiv.Perm.zpow_apply_iff_of_apply_iff δ.indexEquiv hδ (-1) i :=
  Equiv.inv_restrictIdx _ hδ

/-- The restriction to the Levi subgroup acts on the weights as the given automorphism. -/
@[simp]
theorem leviAut_smul (x : M) : leviAut hδ • x = δ • x := by
  rw [← Equiv.weightMap_apply_eq_smul, ← Equiv.weightMap_apply_eq_smul, weightMap_leviAut]

/-- An automorphism of finite order restricts to one of finite order. -/
theorem isOfFinOrder_leviAut (h : IsOfFinOrder δ) : IsOfFinOrder (leviAut hδ) :=
  Equiv.isOfFinOrder_restrictIdx _ hδ h

/-- **A based automorphism which permutes the roots of the Levi subgroup of `J`** restricts to a
based automorphism of this subgroup. -/
theorem leviAut_mem_basedAut [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
    (hb : δ ∈ b.basedAut) : leviAut hδ ∈ (b.leviBase J).basedAut := by
  rw [mem_basedAut_iff_forall_mem_support] at hb ⊢
  intro i hi
  obtain ⟨j, -, hj⟩ := mem_support_leviBase.mp hi
  have hmem : δ.indexEquiv i ∈ b.support := hb i (hj ▸ j.property)
  exact mem_support_leviBase.mpr
    ⟨⟨_, hmem⟩, coe_mem_leviRoots_iff.mp ((hδ i).mpr i.property),
      (coe_leviAut_indexEquiv hδ i).symm⟩

/-- A based automorphism which maps `J` into itself permutes the roots of the Levi subgroup of
`J`. -/
theorem indexEquiv_mem_leviRoots_iff {δ : b.basedAut} (hJ : MapsTo (b.basedAutSupportPerm δ) J J)
    (i : ι) : (δ : P.Aut).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J := by
  have hroot (i : ι) :
      P.root ((δ : P.Aut).indexEquiv i) = Equiv.weightEquiv (δ : P.Aut) (P.root i) := by
    rw [Equiv.root_indexEquiv_eq_smul, ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply]
  have h : b.basedAutSupportPerm δ '' J = J :=
    eq_of_subset_of_ncard_le hJ.image_subset (ncard_image_of_injective _ (Equiv.injective _)).ge
  have himage : P.root '' (Subtype.val '' J) =
      Equiv.weightEquiv (δ : P.Aut) '' (P.root '' (Subtype.val '' J)) := by
    conv_lhs => rw [← h]
    simp only [image_image, coe_basedAutSupportPerm_apply, hroot]
  rw [mem_leviRoots, mem_leviRoots, hroot]
  conv_lhs => rw [himage]
  exact Submodule.apply_mem_span_image_iff_mem_span (Equiv.weightEquiv (δ : P.Aut)).injective

section BasedAction

variable {W : Type*} [Monoid W] [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
  (a : W →* b.basedAut) (hJ : ∀ w, MapsTo (b.basedAutSupportPerm (a w)) J J)

/-- **Restriction of a based action to the Levi subgroup of `J`.** An action by based automorphisms
which map `J` into itself restricts to an action on the root pairing of this subgroup by based
automorphisms. On the weight and coweight spaces it is the given action. -/
noncomputable def leviBasedAction : W →* (b.leviBase J).basedAut where
  toFun w := ⟨leviAut (indexEquiv_mem_leviRoots_iff (hJ w)), leviAut_mem_basedAut _ (a w).property⟩
  map_one' := Subtype.ext <| Equiv.weightHom_injective _ <| by ext; simp
  map_mul' v w := Subtype.ext <| Equiv.weightHom_injective _ <| by ext; simp

/-- The restricted action is given by the restrictions of the automorphisms. -/
@[simp]
theorem coe_leviBasedAction_apply (w : W) : (leviBasedAction a hJ w : (b.leviPairing J).Aut) =
    leviAut (indexEquiv_mem_leviRoots_iff (hJ w)) :=
  (rfl)

/-- The restricted action on the weights is the given one. -/
theorem leviBasedAction_smul (w : W) (x : M) :
    (leviBasedAction a hJ w : (b.leviPairing J).Aut) • x = (a w : P.Aut) • x := by
  rw [coe_leviBasedAction_apply, leviAut_smul]

/-- The restricted action permutes the simple roots in `J` as the given action does. -/
theorem coe_basedAutSupportPerm_leviBasedAction (w : W) (j : (b.leviBase J).support) :
    ((b.leviBase J).basedAutSupportPerm (leviBasedAction a hJ w) j : ι) =
      (a w : P.Aut).indexEquiv j := by
  rw [coe_basedAutSupportPerm_apply, coe_leviBasedAction_apply, coe_leviAut_indexEquiv]

end BasedAction

end Aut

/-! ### The Weyl group -/

/-- **The Weyl group of the Levi subgroup of `J`** acts on the weights through elements of the Weyl
group of `P`. -/
theorem exists_weylGroup_smul_eq_of_leviPairing (v : (b.leviPairing J).weylGroup) :
    ∃ w : P.weylGroup, ∀ x : M, w • x = v • x := by
  have h : Equiv.weightHom _ (v : (b.leviPairing J).Aut) ∈
      Subgroup.closure (range P.reflection) := by
    refine Subgroup.closure_mono ?_ ((b.leviPairing J).range_weylGroup_weightHom ▸ ⟨v, rfl⟩ :
      Equiv.weightHom _ (v : (b.leviPairing J).Aut) ∈
        Subgroup.closure (range (b.leviPairing J).reflection))
    rintro _ ⟨i, rfl⟩
    exact ⟨i, (b.leviPairing_reflection J i).symm⟩
  rw [← P.range_weylGroup_weightHom] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun x ↦ LinearEquiv.congr_fun hw x⟩

end RootPairing.Base
