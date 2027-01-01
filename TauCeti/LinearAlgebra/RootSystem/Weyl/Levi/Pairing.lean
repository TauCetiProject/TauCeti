/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Restrict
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
* `RootPairing.Base.leviAutHom`: the restriction of an action of a group.

## Main results

* `RootPairing.Base.isPos_leviBase_iff`: positivity for `J` is positivity for `b`.
* `RootPairing.Base.corootSpan_leviPairing` and
  `RootPairing.Base.closure_range_coreflection_leviPairing`: the coroot lattice of `M_J` is spanned
  by the simple coroots of `J`, and its coreflections generate the same group as those of `J`.
* `RootPairing.Base.mem_dominantChamber_flip_leviBase_iff`: a cocharacter is dominant for `M_J`
  exactly when the simple roots of `J` are nonnegative on it.
* `RootPairing.Base.leviAut_mul`, `RootPairing.Base.leviAut_pow`, `RootPairing.Base.inv_leviAut`:
  restriction is compatible with the group operations.
* `RootPairing.Base.leviAut_mem_basedAut`: a based automorphism which permutes the roots of `M_J`
  restricts to a based one.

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

/-- The coroot span of the Levi subgroup of `J` lies in that of `P`. -/
theorem corootSpan_leviPairing_le_corootSpan (S : Type*) [CommRing S] [Module S N] :
    (b.leviPairing J).corootSpan S ≤ P.corootSpan S :=
  Submodule.span_mono <| range_subset_iff.mpr fun i ↦ ⟨i, (b.leviPairing_coroot J i).symm⟩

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

variable {b J} in
/-- **Dominance for the Levi subgroup of `J`**: a cocharacter is dominant for it exactly when the
simple roots of `J` are nonnegative on it. -/
theorem mem_dominantChamber_flip_leviBase_iff [Preorder R] {x : N} :
    x ∈ dominantChamber (b.leviPairing J).flip (b.leviBase J).flip ↔ ∀ j ∈ J, 0 ≤ P.root' j x := by
  simp only [mem_dominantChamber_flip_iff, mem_support_leviBase, leviPairing_root']
  exact ⟨fun h j hj ↦ h ⟨j, coe_mem_leviRoots hj⟩ ⟨j, hj, rfl⟩, fun h i ⟨j, hj, hji⟩ ↦ hji ▸ h j hj⟩

/-- A dominant cocharacter is dominant for every standard Levi subgroup. -/
theorem dominantChamber_flip_subset_dominantChamber_flip_leviBase [Preorder R] :
    dominantChamber P.flip b.flip ⊆ dominantChamber (b.leviPairing J).flip (b.leviBase J).flip :=
  fun x hx ↦ mem_dominantChamber_flip_leviBase_iff.mpr fun j _ ↦
    (mem_dominantChamber_flip_iff P b x).mp hx j j.property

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

/-! ### Actions of a group -/

section Action

variable {Γ : Type*} {b : P.Base} {J : Set b.support}

section Monoid

variable [Monoid Γ] {μ : Γ →* P.Aut}
  (hμ : ∀ γ i, (μ γ).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)

/-- **The action of `Γ` on the root pairing of the Levi subgroup of `J`**, for an action `μ` of `Γ`
on `P` under which every element permutes the roots of this subgroup. -/
def leviAutHom : Γ →* (b.leviPairing J).Aut where
  toFun γ := leviAut (hμ γ)
  map_one' := by simp only [map_one, leviAut_one]
  map_mul' γ γ' := by simp only [map_mul, leviAut_mul]

/-- An element of `Γ` acts on the Levi subgroup of `J` by the restriction of its action on `P`. -/
@[simp]
theorem leviAutHom_apply (γ : Γ) : leviAutHom hμ γ = leviAut (hμ γ) :=
  (rfl)

/-- **An element of `Γ` which preserves the base `b` of `P`** preserves the base `J` of the root
pairing of the Levi subgroup of `J`. -/
theorem leviAutHom_mem_basedAut [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] {γ : Γ}
    (hb : μ γ ∈ b.basedAut) : leviAutHom hμ γ ∈ (b.leviBase J).basedAut := by
  rw [leviAutHom_apply]
  exact leviAut_mem_basedAut _ hb

end Monoid

/-- If `γ` acts on `P` as a power of `φ`, it does so on the Levi subgroup of `J`. -/
theorem leviAutHom_mem_zpowers [Group Γ] {μ : Γ →* P.Aut}
    (hμ : ∀ γ i, (μ γ).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J) {φ γ : Γ}
    (hφ : μ γ ∈ Subgroup.zpowers (μ φ)) :
    leviAutHom hμ γ ∈ Subgroup.zpowers (leviAutHom hμ φ) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hφ
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  rw [← map_zpow] at hk ⊢
  simp only [leviAutHom_apply, hk]

end Action

end Aut

end RootPairing.Base
