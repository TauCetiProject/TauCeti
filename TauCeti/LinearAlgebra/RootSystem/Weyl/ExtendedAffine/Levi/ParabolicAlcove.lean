/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.RootLevel
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Shrunken
import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism.Length

/-!
# P-alcove elements of the extended affine Weyl group

Let `b` be a base of a root pairing `P` with Weyl group `W`, coweight space `N` and extended affine
Weyl group `W_ext = P∨ ⋊ W`, let `σ` be a based automorphism, and let `J` be a set of simple roots.
It determines a standard parabolic subgroup with Levi subgroup `M_J`, whose extended affine Weyl
group is `W_{ext,J} = P∨ ⋊ W_J`, and unipotent radical `N_J`, whose roots are
`TauCeti.unipotentRoots P b J`. For `x ∈ W`, an element `f` is a **`(J, x, σ)`-alcove element**
(`RootPairing.Base.IsParabolicAlcove`) when

* `x⁻¹ f σ(x) ∈ W_{ext,J}`, and
* `x N_J x⁻¹ ∩ f I f⁻¹ ⊆ x N_J x⁻¹ ∩ I`, where `I` is the Iwahori subgroup fixing the base alcove.

The second condition is stated on root groups, through the sets
`L_i(f) = {k ∈ ℤ | αᵢ + k ≥ 0 on f(-A)}` of `RootPairing.Base.affineRootLevels`: it says that
`L_{x i}(f) ⊆ L_{x i}(1)` for every root `αᵢ` of `N_J`. Here the base alcove is `-A`, with `A` the
fundamental alcove, as in `RootPairing.IsShrunken`. The twist `σ(x)` cannot be replaced by `x`.
The sources take `J` to be `σ`-stable; the definition does not need this, and the results that do
assume it.

The main example is an element in normal form. Let `λ ∈ P∨` be dominant and let `y ∈ W` be such
that `λ` is not orthogonal to any positive root made negative by `y⁻¹`. Write `t_v` for the
translation by `v`. Then `t_{-λ} y` maps `-A` into the antidominant chamber, and for a `σ`-stable
`J` the element `w = x t_{-λ} y` is a `(J, x, σ)`-alcove element exactly when `σ⁻¹(y) x ∈ W_J`
(`RootPairing.Base.isParabolicAlcove_iff_of_mem_dominantChamber`). The inclusions
`L_{x i}(w) ⊆ L_{x i}(1)` hold for *all* positive roots `αᵢ`, and they are all strict exactly when
`w` is shrunken (`RootPairing.Base.isShrunken_coweightAffineHom_mul_iff`). In the convention in
which a cocharacter `λ` acts on the apartment by `-λ`, the element `w` is written `x t^λ y`.

## Main definitions

* `RootPairing.Base.IsParabolicAlcove`: the `(J, x, σ)`-alcove elements.

## Main results

* `RootPairing.Base.isParabolicAlcove_iff_forall_root'_lt`: the condition as inequalities between
  the values of roots on `f(-A)`.
* `RootPairing.Base.isParabolicAlcove_univ_iff`: for `J` the set of all simple roots, every element
  of `W_ext` is a `(J, x, σ)`-alcove element.
* `RootPairing.Base.isParabolicAlcove_mul_right_iff`: for a `σ`-stable `J` the condition depends
  only on the coset `x W_J`.
* `RootPairing.Base.isParabolicAlcove_conj_iff`: the effect of conjugation by a based automorphism.
* `RootPairing.Base.isParabolicAlcove_constVAdd_iff`: the translations that are `(J, x, σ)`-alcove
  elements.
* `RootPairing.Base.isParabolicAlcove_iff_of_mem_dominantChamber`: the criterion for an element in
  normal form.
* `RootPairing.Base.isShrunken_coweightAffineHom_mul_iff`: shrunken elements are those for which all
  the inclusions are strict.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382 (P-alcoves).
* U. Görtz, X. He and S. Nie, *P-alcoves and nonemptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, §3.3 (the definition) and Lemma 3.6.3 (the normal
  form).
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.1 and §6.2.
-/

public section

open Set TauCeti

namespace RootPairing.Base

section Definition

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced]

/-- If a `σ`-conjugate of `f` by an element of the Weyl group lies in the extended affine Weyl group
of a Levi subgroup, then `f` lies in the extended affine Weyl group. -/
private lemma mem_extendedAffineWeylGroup_of_conj_mem {b : P.Base} {J : Set b.support}
    {σ : b.basedAut} {x : P.weylGroup} {f : N ≃ᵃ[R] N}
    (h : (P.coweightAffineHom x)⁻¹ * f * P.coweightAffineHom (b.conjWeylGroup σ x) ∈
      b.leviExtendedAffineWeylGroup J) : f ∈ P.extendedAffineWeylGroup := by
  have := leviExtendedAffineWeylGroup_le h
  rwa [Subgroup.mul_mem_cancel_right _
      (coweightAffineHom_mem_extendedAffineWeylGroup (Subtype.property _)),
    Subgroup.mul_mem_cancel_left _
      (inv_mem (coweightAffineHom_mem_extendedAffineWeylGroup x.property))] at this

variable [Nonempty ι] [Preorder R]

/-- An affine automorphism `f` of the coweight space is a **`(J, x, σ)`-alcove element**, or
**P-alcove element**, when `x⁻¹ f σ(x)` lies in the extended affine Weyl group `P∨ ⋊ W_J` of the
Levi subgroup of `J` and, for every root `α` of the unipotent radical of the standard parabolic
subgroup of `J`, the root group of `x α` meets `f I f⁻¹` inside the Iwahori subgroup `I` fixing the
base alcove `-A`. The second condition is expressed by `RootPairing.Base.affineRootLevels`. -/
@[mk_iff]
structure IsParabolicAlcove (b : P.Base) (J : Set b.support) (σ : b.basedAut) (x : P.weylGroup)
    (f : N ≃ᵃ[R] N) : Prop where
  /-- The `σ`-conjugate `x⁻¹ f σ(x)` lies in the extended affine Weyl group of the Levi
  subgroup. -/
  conj_mem : (P.coweightAffineHom x)⁻¹ * f * P.coweightAffineHom (b.conjWeylGroup σ x) ∈
    b.leviExtendedAffineWeylGroup J
  /-- For every root `α` of the unipotent radical, `U_{x α} ∩ f I f⁻¹ ⊆ I`. -/
  affineRootLevels_subset : ∀ i ∈ unipotentRoots P b J,
    b.affineRootLevels (P.weylGroupToPerm x i) f ⊆ b.affineRootLevels (P.weylGroupToPerm x i) 1

variable {b : P.Base} {J J' : Set b.support} {σ : b.basedAut} {x : P.weylGroup} {f : N ≃ᵃ[R] N}

/-- A P-alcove element lies in the extended affine Weyl group. -/
theorem IsParabolicAlcove.mem_extendedAffineWeylGroup (h : b.IsParabolicAlcove J σ x f) :
    f ∈ P.extendedAffineWeylGroup :=
  mem_extendedAffineWeylGroup_of_conj_mem h.conj_mem

/-- **When `J` is the set of all simple roots, every element of the extended affine Weyl group is a
P-alcove element**: the unipotent radical is trivial. -/
@[simp]
theorem isParabolicAlcove_univ_iff :
    b.IsParabolicAlcove univ σ x f ↔ f ∈ P.extendedAffineWeylGroup := by
  refine ⟨fun h ↦ h.mem_extendedAffineWeylGroup, fun hf ↦ ⟨?_, by simp⟩⟩
  rw [leviExtendedAffineWeylGroup_univ]
  exact mul_mem
    (mul_mem (inv_mem (coweightAffineHom_mem_extendedAffineWeylGroup x.property)) hf)
    (coweightAffineHom_mem_extendedAffineWeylGroup (Subtype.property _))

/-- Enlarging `J` weakens the P-alcove condition: the Levi subgroup grows and the unipotent radical
shrinks. -/
theorem IsParabolicAlcove.mono (h : b.IsParabolicAlcove J σ x f) (hJ : J ⊆ J') :
    b.IsParabolicAlcove J' σ x f where
  conj_mem := b.leviExtendedAffineWeylGroup_mono hJ h.conj_mem
  affineRootLevels_subset i hi := h.affineRootLevels_subset i (unipotentRoots_anti b hJ hi)

/-- **For a `σ`-stable `J`, the P-alcove condition depends only on the coset `x W_J`**, because
`W_J` permutes the roots of the unipotent radical. -/
theorem isParabolicAlcove_mul_right_iff {u : P.weylGroup}
    (hJ : b.supportPerm (mem_basedAut_iff_forall_mem_support.1 σ.property) '' J = J)
    (hu : u ∈ (weylCoxeterSystem P b).parabolic J) :
    b.IsParabolicAlcove J σ (x * u) f ↔ b.IsParabolicAlcove J σ x f := by
  have hconj : (P.coweightAffineHom ↑(x * u))⁻¹ * f *
        P.coweightAffineHom ↑(b.conjWeylGroup σ (x * u)) =
      (P.coweightAffineHom u)⁻¹ *
        ((P.coweightAffineHom x)⁻¹ * f * P.coweightAffineHom (b.conjWeylGroup σ x)) *
          P.coweightAffineHom (b.conjWeylGroup σ u) := by
    simp only [map_mul, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
  have hmem {w : P.weylGroup} (hw : w ∈ (weylCoxeterSystem P b).parabolic J) :
      P.coweightAffineHom w ∈ b.leviExtendedAffineWeylGroup J :=
    coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff.2 hw
  have hσu : b.conjWeylGroup σ u ∈ (weylCoxeterSystem P b).parabolic J := by
    rwa [← hJ, conjWeylGroup_eq_diagramAut, CoxeterSystem.diagramAut_mem_parabolic_image_iff]
  rw [isParabolicAlcove_iff, isParabolicAlcove_iff, hconj,
    Subgroup.mul_mem_cancel_right _ (hmem hσu),
    Subgroup.mul_mem_cancel_left _ (inv_mem (hmem hu))]
  refine and_congr_right fun _ ↦ ?_
  rw [← (P.weylGroupToPerm u).forall_congr_right (q := fun i ↦ i ∈ unipotentRoots P b J →
    b.affineRootLevels (P.weylGroupToPerm x i) f ⊆ b.affineRootLevels (P.weylGroupToPerm x i) 1)]
  simp only [weylGroupToPerm_mem_unipotentRoots_iff P b J hu, map_mul, Equiv.Perm.mul_apply]

variable [P.IsIrreducible]

/-- **Conjugation by a based automorphism `δ` transports the P-alcove condition**, changing all the
data: `J` to `δ J`, `σ` to `δ σ δ⁻¹` and `x` to `δ x δ⁻¹`. -/
theorem isParabolicAlcove_conj_iff {δ : b.basedAut} :
    b.IsParabolicAlcove (b.supportPerm (mem_basedAut_iff_forall_mem_support.1 δ.property) '' J)
        (δ * σ * δ⁻¹) (b.conjWeylGroup δ x)
        (P.coweightAffineHom δ * f * (P.coweightAffineHom δ)⁻¹) ↔
      b.IsParabolicAlcove J σ x f := by
  have hconj : (P.coweightAffineHom ↑(b.conjWeylGroup δ x))⁻¹ *
        (P.coweightAffineHom δ * f * (P.coweightAffineHom δ)⁻¹) *
          P.coweightAffineHom ↑(b.conjWeylGroup (δ * σ * δ⁻¹) (b.conjWeylGroup δ x)) =
      P.coweightAffineHom δ *
        ((P.coweightAffineHom x)⁻¹ * f * P.coweightAffineHom (b.conjWeylGroup σ x)) *
          (P.coweightAffineHom δ)⁻¹ := by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, MulAut.mul_apply]
    simp only [coe_conjWeylGroup_apply, map_mul, map_inv]
    group
  have hlevels (i : ι) (g : N ≃ᵃ[R] N) :
      b.affineRootLevels (P.weylGroupToPerm (b.conjWeylGroup δ x) ((δ : P.Aut).indexEquiv i))
          (P.coweightAffineHom δ * g * (P.coweightAffineHom δ)⁻¹) =
        b.affineRootLevels (P.weylGroupToPerm x i) g := by
    have hperm : P.weylGroupToPerm (b.conjWeylGroup δ x) ((δ : P.Aut).indexEquiv i) =
        (δ : P.Aut).indexEquiv (P.weylGroupToPerm x i) := by
      simp
    rw [hperm, ← map_inv, affineRootLevels_mul_coweightAffineHom _ _ (inv_mem δ.property),
      affineRootLevels_coweightAffineHom_mul]
  have hlevels_one (i : ι) := hlevels i 1
  rw [mul_one, mul_inv_cancel] at hlevels_one
  rw [isParabolicAlcove_iff, isParabolicAlcove_iff, hconj,
    conj_mem_leviExtendedAffineWeylGroup_iff, ← (δ : P.Aut).indexEquiv.forall_congr_right]
  simp only [indexEquiv_mem_unipotentRoots_iff δ.property, hlevels, hlevels_one]

end Definition

section Field

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {b : P.Base}
  {J : Set b.support} {σ : b.basedAut} {x y : P.weylGroup} {f z : N ≃ᵃ[R] N} {v lam : N}

/-- **The P-alcove condition in terms of root inequalities.** For every root `α` of the unipotent
radical the root `x α` is less than `0` on `f(-A)` if it is positive, and less than `1` if it is
negative. These are the upper bounds that `x α` satisfies on the base alcove `-A` itself. -/
theorem isParabolicAlcove_iff_forall_root'_lt :
    b.IsParabolicAlcove J σ x f ↔
      (P.coweightAffineHom x)⁻¹ * f * P.coweightAffineHom (b.conjWeylGroup σ x) ∈
        b.leviExtendedAffineWeylGroup J ∧
      ∀ i ∈ unipotentRoots P b J, ∀ v ∈ fundamentalAlcove P b,
        (b.IsPos (P.weylGroupToPerm x i) → P.root' (P.weylGroupToPerm x i) (f (-v)) < 0) ∧
        (¬ b.IsPos (P.weylGroupToPerm x i) → P.root' (P.weylGroupToPerm x i) (f (-v)) < 1) := by
  rw [isParabolicAlcove_iff]
  refine and_congr_right fun hf ↦ forall₂_congr fun i _ ↦ ?_
  have hf' := mem_extendedAffineWeylGroup_of_conj_mem hf
  generalize P.weylGroupToPerm x i = j
  by_cases hj : b.IsPos j
  · simp only [affineRootLevels_one_of_isPos hj, affineRootLevels_subset_Ici_iff hf', hj,
      Int.cast_one, sub_self, forall_const, not_true_eq_false, false_imp_iff, and_true]
  · simp only [affineRootLevels_one_of_not_isPos hj, affineRootLevels_subset_Ici_iff hf', hj,
      Int.cast_zero, sub_zero, forall_const, not_false_eq_true, false_imp_iff, true_and]

/-- **The translation by `v` is a `(J, x, σ)`-alcove element** exactly when `v` is a coweight,
`x⁻¹ σ(x) ∈ W_J`, and `⟨x α, v⟩ ≤ 0` for every root `α` of the unipotent radical. -/
theorem isParabolicAlcove_constVAdd_iff :
    b.IsParabolicAlcove J σ x (AffineEquiv.constVAdd R N v) ↔
      v ∈ P.coweightLattice ∧ x⁻¹ * b.conjWeylGroup σ x ∈ (weylCoxeterSystem P b).parabolic J ∧
        ∀ i ∈ unipotentRoots P b J, P.root' (P.weylGroupToPerm x i) v ≤ 0 := by
  have hconj : (P.coweightAffineHom x)⁻¹ * AffineEquiv.constVAdd R N v *
        P.coweightAffineHom (b.conjWeylGroup σ x) =
      AffineEquiv.constVAdd R N (((x⁻¹ : P.weylGroup) : P.Aut).coweightEquiv.symm v) *
        P.coweightAffineHom ↑(x⁻¹ * b.conjWeylGroup σ x) := by
    rw [← linear_coweightAffineHom, ← AffineEquiv.mul_constVAdd_mul_inv, Subgroup.coe_mul,
      InvMemClass.coe_inv, map_mul, map_inv]
    group
  constructor
  · intro h
    have hv := P.constVAdd_mem_extendedAffineWeylGroup_iff.1 h.mem_extendedAffineWeylGroup
    refine ⟨hv, ?_, fun i hi ↦ ?_⟩
    · have := h.conj_mem
      rw [hconj, constVAdd_mul_coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff] at this
      exact this.2
    · rw [← affineRootLevels_constVAdd_mul_subset_iff (b := b) (one_mem _) hv, mul_one]
      exact h.affineRootLevels_subset i hi
  · rintro ⟨hv, hx, h⟩
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hconj, constVAdd_mul_coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff]
      exact ⟨Equiv.coweightEquiv_symm_apply_mem_coweightLattice _ hv, hx⟩
    · simpa using (affineRootLevels_constVAdd_mul_subset_iff (one_mem _) hv).2 (h i hi)

/-- Suppose that every positive root is negative on `z(-A)`, and let `x ∈ W`. Then for every
positive root `α` the root group of `x α` meets `(x z) I (x z)⁻¹` inside `I`. -/
theorem affineRootLevels_coweightAffineHom_mul_subset
    (hneg : ∀ i, b.IsPos i → ∀ v ∈ fundamentalAlcove P b, P.root' i (z (-v)) < 0) {i : ι}
    (hi : b.IsPos i) (x : P.weylGroup) :
    b.affineRootLevels (P.weylGroupToPerm x i) (P.coweightAffineHom x * z) ⊆
      b.affineRootLevels (P.weylGroupToPerm x i) 1 := by
  rw [weylGroupToPerm_apply, affineRootLevels_coweightAffineHom_mul, ← weylGroupToPerm_apply]
  refine (affineRootLevels_subset_Ici (c := 1) (by simpa using hneg i hi)).trans ?_
  by_cases hxi : b.IsPos (P.weylGroupToPerm x i)
  · rw [affineRootLevels_one_of_isPos hxi]
  · rw [affineRootLevels_one_of_not_isPos hxi]
    exact Ici_subset_Ici.2 zero_le_one

/-- **Shrunkenness is strictness of the root-group inclusions.** Suppose that every positive root is
negative on `z(-A)`, and let `x ∈ W`. Then `x z` is shrunken exactly when, for every positive root
`α`, the inclusion of `RootPairing.Base.affineRootLevels_coweightAffineHom_mul_subset` for `x α` is
strict. -/
theorem isShrunken_coweightAffineHom_mul_iff (hz : z ∈ P.extendedAffineWeylGroup)
    (hneg : ∀ i, b.IsPos i → ∀ v ∈ fundamentalAlcove P b, P.root' i (z (-v)) < 0) :
    IsShrunken P b (P.coweightAffineHom x * z) ↔ ∀ i, b.IsPos i →
      b.affineRootLevels (P.weylGroupToPerm x i) (P.coweightAffineHom x * z) ⊂
        b.affineRootLevels (P.weylGroupToPerm x i) 1 := by
  have hval (i : ι) (u : N) : P.root' (P.weylGroupToPerm x i) ((P.coweightAffineHom x * z) u) =
      P.root' i (z u) := by
    simp [Equiv.root'_coweightEquiv_symm_apply]
  obtain ⟨v₀, hv₀⟩ := fundamentalAlcove_nonempty b
  rw [isShrunken_iff]
  constructor
  · refine fun h i hi ↦ ⟨affineRootLevels_coweightAffineHom_mul_subset hneg hi x, fun hsub ↦ ?_⟩
    have hlt := hneg i hi v₀ hv₀
    rw [weylGroupToPerm_apply, affineRootLevels_coweightAffineHom_mul, ← weylGroupToPerm_apply]
      at hsub
    by_cases hxi : b.IsPos (P.weylGroupToPerm x i)
    · -- `αᵢ + 1` is nonnegative on `z(-A)`, so `x αᵢ` takes values in `(-1, 0)` on `x z(-A)`.
      rw [affineRootLevels_one_of_isPos hxi] at hsub
      have hle := mem_affineRootLevels.1 (hsub self_mem_Ici) v₀ hv₀
      have hne := root'_apply_neg_ne_intCast hz hv₀ i (-1)
      push_cast at hle hne
      refine mem_shrunkenSet.1 (h v₀ hv₀) _ ((mem_posRoots P b _).2 hxi) ?_
      rw [hval]
      exact ⟨lt_of_le_of_ne (by linarith) hne.symm, hlt⟩
    · -- `αᵢ` itself is nonnegative on `z(-A)`, against the hypothesis on `z`.
      rw [affineRootLevels_one_of_not_isPos hxi] at hsub
      have hle := mem_affineRootLevels.1 (hsub self_mem_Ici) v₀ hv₀
      push_cast at hle
      linarith
  · refine fun h v hv ↦ mem_shrunkenSet.2 fun β hβ hmem ↦ ?_
    obtain ⟨i, rfl⟩ := (P.weylGroupToPerm x).surjective β
    rw [hval] at hmem
    rw [mem_posRoots] at hβ
    by_cases hi : b.IsPos i
    · refine (h i hi).2 fun k hk ↦ ?_
      rw [affineRootLevels_one_of_isPos hβ, mem_Ici] at hk
      have hk' : (1 : R) ≤ k := by exact_mod_cast hk
      rw [weylGroupToPerm_apply, affineRootLevels_coweightAffineHom_mul,
        mem_affineRootLevels_iff_of_mem hz hv]
      linarith [hmem.1]
    · -- The opposite root `-αᵢ` is positive, so it is negative on `z(-A)`.
      have := hneg _ ((isPos_reflectionPerm_self_iff_mem_negRoots P b i).2
        ((mem_negRoots P b i).2 hi)) v hv
      rw [root'_reflectionPerm_self, LinearMap.neg_apply] at this
      linarith [hmem.2]

/-- **The element `t_{-λ} y` maps the base alcove into the antidominant chamber** exactly when `λ`
is dominant and not orthogonal to any positive root made negative by `y⁻¹`. -/
theorem forall_root'_constVAdd_neg_mul_coweightAffineHom_apply_neg_neg_iff
    (hlam : lam ∈ P.coweightLattice) :
    (∀ i, b.IsPos i → ∀ v ∈ fundamentalAlcove P b,
        P.root' i ((AffineEquiv.constVAdd R N (-lam) * P.coweightAffineHom y) (-v)) < 0) ↔
      lam ∈ dominantChamber P.flip b.flip ∧ ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0 := by
  have hval (i : ι) (v : N) :
      P.root' i ((AffineEquiv.constVAdd R N (-lam) * P.coweightAffineHom y) (-v)) =
        -P.root' i lam - P.root' (P.weylGroupToPerm y⁻¹ i) v := by
    obtain ⟨j, rfl⟩ := (P.weylGroupToPerm y).surjective i
    simp [Equiv.root'_coweightEquiv_symm_apply, sub_eq_add_neg]
  obtain ⟨v₀, hv₀⟩ := fundamentalAlcove_nonempty b
  simp only [hval, mem_dominantChamber_iff_forall_mem_posRoots, mem_inversions, posRoots_flip,
    mem_posRoots]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi hlam0 ↦ ?_⟩
    · obtain ⟨n, hn⟩ := P.mem_coweightLattice.1 hlam i
      have hlt := h i hi v₀ hv₀
      have hlt' := root'_lt_one_of_mem_fundamentalAlcove hv₀ (P.weylGroupToPerm y⁻¹ i)
      rw [← P.flip.flip_root', P.flip_flip, hn]
      rw [hn] at hlt
      have : (-1 : R) < n := by linarith
      have : -1 < n := by exact_mod_cast this
      exact_mod_cast (show 0 ≤ n by omega)
    · have hlt := h i hi.1 v₀ hv₀
      have := root'_neg_of_not_isPos ((mem_fundamentalAlcove P b).1 hv₀).1 hi.2
      linarith
  · rintro ⟨hdom, hne⟩ i hi v hv
    have hnonneg : 0 ≤ P.root' i lam := hdom i hi
    by_cases hyi : b.IsPos (P.weylGroupToPerm y⁻¹ i)
    · linarith [root'_pos_of_isPos ((mem_fundamentalAlcove P b).1 hv).1 hyi]
    · -- The value of `αᵢ` at `lam` is a nonzero natural number, so it is at least `1`.
      obtain ⟨n, hn⟩ := P.mem_coweightLattice.1 hlam i
      have hpos := lt_of_le_of_ne hnonneg (hne i ⟨hi, hyi⟩).symm
      rw [hn] at hpos ⊢
      have : (1 : R) ≤ n := by exact_mod_cast hpos
      linarith [neg_one_lt_root'_of_mem_fundamentalAlcove hv (P.weylGroupToPerm y⁻¹ i)]

/-- Suppose that every positive root is negative on `t_v y (-A)`. Then `w = x t_v y` satisfies the
root-group condition of a `(J, x, σ)`-alcove element for every `J`, so it is one exactly when
`x⁻¹ w σ(x) = t_v y σ(x)` lies in `P∨ ⋊ W_J`. -/
theorem isParabolicAlcove_coweightAffineHom_mul_iff
    (hneg : ∀ i, b.IsPos i → ∀ u ∈ fundamentalAlcove P b,
      P.root' i ((AffineEquiv.constVAdd R N v * P.coweightAffineHom y) (-u)) < 0) :
    b.IsParabolicAlcove J σ x
        (P.coweightAffineHom x * (AffineEquiv.constVAdd R N v * P.coweightAffineHom y)) ↔
      v ∈ P.coweightLattice ∧
        y * b.conjWeylGroup σ x ∈ (weylCoxeterSystem P b).parabolic J := by
  have hconj : (P.coweightAffineHom x)⁻¹ * (P.coweightAffineHom x *
        (AffineEquiv.constVAdd R N v * P.coweightAffineHom y)) *
          P.coweightAffineHom (b.conjWeylGroup σ x) =
      AffineEquiv.constVAdd R N v * P.coweightAffineHom ↑(y * b.conjWeylGroup σ x) := by
    rw [Subgroup.coe_mul, map_mul]
    group
  rw [isParabolicAlcove_iff, hconj,
    constVAdd_mul_coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff]
  exact and_iff_left_of_imp fun _ i hi ↦
    affineRootLevels_coweightAffineHom_mul_subset hneg (mem_unipotentRoots.1 hi).1 x

/-- **The P-alcove condition for an element in normal form.** Let `λ ∈ P∨` be dominant and not
orthogonal to any positive root made negative by `y⁻¹`, and let `J` be `σ`-stable. Then
`x t_{-λ} y` is a `(J, x, σ)`-alcove element exactly when `σ⁻¹(y) x` lies in `W_J`. -/
theorem isParabolicAlcove_iff_of_mem_dominantChamber (hlam : lam ∈ P.coweightLattice)
    (hdom : lam ∈ dominantChamber P.flip b.flip) (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0)
    (hJ : b.supportPerm (mem_basedAut_iff_forall_mem_support.1 σ.property) '' J = J) :
    b.IsParabolicAlcove J σ x
        (P.coweightAffineHom x * (AffineEquiv.constVAdd R N (-lam) * P.coweightAffineHom y)) ↔
      b.conjWeylGroup σ⁻¹ y * x ∈ (weylCoxeterSystem P b).parabolic J := by
  have hσ : b.conjWeylGroup σ (b.conjWeylGroup σ⁻¹ y * x) = y * b.conjWeylGroup σ x := by
    rw [map_mul, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  rw [isParabolicAlcove_coweightAffineHom_mul_iff
      ((forall_root'_constVAdd_neg_mul_coweightAffineHom_apply_neg_neg_iff hlam).2 ⟨hdom, hy⟩),
    and_iff_right (neg_mem hlam), ← hσ, conjWeylGroup_eq_diagramAut σ]
  conv_lhs => rw [← hJ]
  exact CoxeterSystem.diagramAut_mem_parabolic_image_iff _ _ _

end Field

end RootPairing.Base
