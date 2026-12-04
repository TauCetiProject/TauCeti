/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Bruhat
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Basic

/-!
# Length and Bruhat order on the Iwahori–Weyl group of a root datum

Let `b` be a base of a reduced finite root datum `P` with cocharacter lattice `N`. The Iwahori–Weyl
group `N ⋊ W` (`RootPairing.extendedAffineWeylGroup`) is the semidirect product `W_aff ⋊ Ω` of a
Coxeter group and the subgroup `Ω` of the elements that stabilize the fundamental alcove of every
irreducible component (`RootPairing.componentAlcoveStabilizerMulEquiv`). The length of `wω` is the
Coxeter length of `w`, and `wω ≤ vτ` in the Bruhat order when `ω = τ` and `w ≤ v`.

Both are computed on the irreducible components. The length is the sum of the lengths
`RootPairing.Base.extendedAffineLength` of the images in the extended affine Weyl groups of the
components, and two elements with the same class in `N / Q∨` are comparable exactly when all
their images are. The length is given by the formula of Iwahori and Matsumoto
(`RootPairing.Base.iwahoriWeylLength_eq_sum_toNat`); the translation by a cocharacter `x` has
length `∑ |αⱼ(x)|`, the sum over the positive roots. For the root datum of a split reductive group
this is the dimension of the Iwahori orbit in the affine flag variety indexed by the element.

## Main definitions

* `RootPairing.Base.iwahoriWeylLength`: the length on `N ⋊ W`.
* `RootPairing.Base.IwahoriWeylBruhatLE` and `RootPairing.Base.iwahoriWeylBruhatPartialOrder`: the
  Bruhat order on `N ⋊ W`.

## Main results

* `RootPairing.Base.iwahoriWeylLength_eq_sum` and `RootPairing.Base.iwahoriWeylBruhatLE_iff_forall`:
  the length and the Bruhat order in terms of the irreducible components.
* `RootPairing.Base.iwahoriWeylLength_eq_zero_iff`: the elements of length zero are those of `Ω`.
* `RootPairing.Base.iwahoriWeylLength_eq_sum_toNat` and
  `RootPairing.Base.iwahoriWeylLength_constVAdd`: **the Iwahori–Matsumoto length formula** and the
  length of a translation.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
* G. Pappas and M. Rapoport, *Twisted loop groups and their affine flag varieties*, §8.
-/

public section

open Module Set

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] (b : P.Base)

/-- The image of `wω` in the extended affine Weyl group of a component is the product of the
component of `w` and the image of `ω`. -/
private theorem extendedAffineWeylGroupComponentHom_mulEquiv
    (x : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.componentAlcoveStabilizer b) (C : P.rationalRootSystem.Component) :
    P.extendedAffineWeylGroupComponentHom C (P.componentAlcoveStabilizerMulEquiv b x) =
      (P.rationalRootSystem.componentPairing C).extendedAffineWeylGroupMulEquiv
        (b.rationalBase.componentBase C) ⟨P.affineWeylGroupComponentEquiv x.left C,
          ⟨_, (coe_mem_componentAlcoveStabilizer_iff b (f := Subgroup.inclusion
            (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) x.right)).mp
              x.right.property C⟩⟩ := by
  have hx : P.componentAlcoveStabilizerMulEquiv b x =
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup x.left *
        Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) x.right :=
    Subtype.ext (by simp)
  refine Subtype.ext ?_
  rw [hx, map_mul, Subgroup.coe_mul, coe_extendedAffineWeylGroupMulEquiv_apply,
    coe_affineWeylGroupComponentEquiv_apply]

variable [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component]

/-! ### The length -/

/-- The **length on the Iwahori–Weyl group** `N ⋊ W` of a reduced root datum: the Coxeter length of
the affine factor in `N ⋊ W = W_aff ⋊ Ω`. -/
noncomputable def iwahoriWeylLength (f : P.extendedAffineWeylGroup) : ℕ :=
  b.componentAffineWeylCoxeterSystem.length ((P.componentAlcoveStabilizerMulEquiv b).symm f).left

/-- The affine factor computes the length. -/
theorem iwahoriWeylLength_def (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f = b.componentAffineWeylCoxeterSystem.length
      ((P.componentAlcoveStabilizerMulEquiv b).symm f).left :=
  (rfl)

/-- The length of `wω` is the Coxeter length of `w`. -/
@[simp]
theorem iwahoriWeylLength_mulEquiv
    (x : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.componentAlcoveStabilizer b) :
    b.iwahoriWeylLength (P.componentAlcoveStabilizerMulEquiv b x) =
      b.componentAffineWeylCoxeterSystem.length x.left := by
  simp [iwahoriWeylLength]

/-- The length restricts to the Coxeter length on the affine Weyl group. -/
@[simp]
theorem iwahoriWeylLength_inclusion_affineWeylGroup (w : P.affineWeylGroup) :
    b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w) =
      b.componentAffineWeylCoxeterSystem.length w := by
  rw [inclusion_affineWeylGroup_eq_componentAlcoveStabilizerMulEquiv_inl b,
    iwahoriWeylLength_mulEquiv, SemidirectProduct.left_inl]

/-- **The length is the sum over the irreducible components** of the lengths of the images in their
extended affine Weyl groups. -/
theorem iwahoriWeylLength_eq_sum (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f = ∑ C, (b.rationalBase.componentBase C).extendedAffineLength
      (P.extendedAffineWeylGroupComponentHom C f) := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  simp only [iwahoriWeylLength_mulEquiv, extendedAffineWeylGroupComponentHom_mulEquiv,
    extendedAffineLength_mulEquiv, componentAffineWeylCoxeterSystem_length]

/-- **The elements of length zero are those of `Ω`.** -/
@[simp]
theorem iwahoriWeylLength_eq_zero_iff (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f = 0 ↔ (f : N ≃ᵃ[ℤ] N) ∈ P.componentAlcoveStabilizer b := by
  simp only [iwahoriWeylLength_eq_sum, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff,
    extendedAffineLength_eq_zero_iff, coe_mem_componentAlcoveStabilizer_iff]

/-- The identity has length zero. -/
@[simp]
theorem iwahoriWeylLength_one : b.iwahoriWeylLength 1 = 0 := by
  simp [iwahoriWeylLength_eq_sum]

/-- An element of `Ω` has length zero. -/
@[simp]
theorem iwahoriWeylLength_inclusion_componentAlcoveStabilizer
    (ω : P.componentAlcoveStabilizer b) :
    b.iwahoriWeylLength
      (Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω) = 0 :=
  (b.iwahoriWeylLength_eq_zero_iff _).mpr ω.property

/-- For a torus, a root datum without roots, every element has length zero. -/
theorem iwahoriWeylLength_eq_zero_of_isEmpty [IsEmpty ι] (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f = 0 := by
  rw [iwahoriWeylLength_eq_zero_iff, componentAlcoveStabilizer_eq_of_isEmpty]
  exact f.property

/-- Inversion preserves the length. -/
@[simp]
theorem iwahoriWeylLength_inv (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f⁻¹ = b.iwahoriWeylLength f := by
  simp [iwahoriWeylLength_eq_sum]

/-- Right multiplication by an element of `Ω` preserves the length. -/
@[simp]
theorem iwahoriWeylLength_mul_inclusion_componentAlcoveStabilizer
    (f : P.extendedAffineWeylGroup) (ω : P.componentAlcoveStabilizer b) :
    b.iwahoriWeylLength (f *
      Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω) =
      b.iwahoriWeylLength f := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  rw [inclusion_componentAlcoveStabilizer_eq_componentAlcoveStabilizerMulEquiv_inr b, ← map_mul,
    iwahoriWeylLength_mulEquiv, iwahoriWeylLength_mulEquiv]
  simp

/-- Left multiplication by an element of `Ω` preserves the length. -/
@[simp]
theorem iwahoriWeylLength_inclusion_componentAlcoveStabilizer_mul
    (f : P.extendedAffineWeylGroup) (ω : P.componentAlcoveStabilizer b) :
    b.iwahoriWeylLength
      (Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω * f) =
      b.iwahoriWeylLength f := by
  rw [← iwahoriWeylLength_inv, mul_inv_rev, ← map_inv,
    iwahoriWeylLength_mul_inclusion_componentAlcoveStabilizer, iwahoriWeylLength_inv]

/-! ### The Iwahori–Matsumoto formula -/

/-- **The Iwahori–Matsumoto length formula.** Let `f` be an element of `N ⋊ W` whose linear part
carries the root functional `αⱼ` to `α_{π j}`, so that `αⱼ ∘ f = α_{π j} + αⱼ(f 0)`, and let `nⱼ` be
`0` for a positive root `αⱼ` and `-1` for a negative one. Then the length of `f` is the sum over all
roots of the positive parts of `nⱼ - n_{π j} - αⱼ(f 0)`. -/
theorem iwahoriWeylLength_eq_sum_toNat [Fintype ι] [DecidablePred b.IsPos]
    (f : P.extendedAffineWeylGroup) {π : ι → ι}
    (hπ : ∀ j x, P.root' j (f.val.linear x) = P.root' (π j) x) :
    b.iwahoriWeylLength f =
      ∑ j, ((if b.IsPos j then 0 else -1) - (if b.IsPos (π j) then 0 else -1) -
        P.root' j (f.val 0)).toNat := by
  classical
  have hf (j : ι) (x : N) : P.root' j (f.val x) = P.root' (π j) x + P.root' j (f.val 0) := by
    rw [AffineEquiv.apply_eq_linear_add f.val x, map_add, hπ]
  choose hC hroot using fun (C : P.rationalRootSystem.Component) (j : C.supp) ↦
    exists_root'_extendedAffineWeylGroupComponentHom_apply_eq (hf j)
  have hlen (C : P.rationalRootSystem.Component) :=
    (b.rationalBase.componentBase C).extendedAffineLength_eq_sum_toNat
      (P.extendedAffineWeylGroupComponentHom C f) (hroot C)
  set F : ι → ℕ := fun j ↦ ((if b.IsPos j then 0 else -1) - (if b.IsPos (π j) then 0 else -1) -
    P.root' j (f.val 0)).toNat
  -- The supports of the components are the fibres of `componentOf`.
  have hF (C : P.rationalRootSystem.Component) :
      ∑ j : C.supp, F j = ∑ j : {j // P.rationalRootSystem.componentOf j = C}, F j :=
    Fintype.sum_equiv (_root_.Equiv.subtypeEquivRight fun _ ↦ C.mem_supp_iff _) _ _ fun _ ↦ rfl
  rw [← Fintype.sum_fiberwise P.rationalRootSystem.componentOf, iwahoriWeylLength_eq_sum]
  refine Fintype.sum_congr _ _ fun C ↦ ?_
  rw [hlen, ← hF]
  simp only [isPos_componentBase_iff, isPos_rationalBase_iff, F]

/-- **The length of the translation by a cocharacter `x`** is the sum of the positive parts of the
integers `-αⱼ(x)` over all roots. Since the roots come in pairs `±αⱼ`, this is `∑ |αⱼ(x)|` over the
positive roots. -/
theorem iwahoriWeylLength_constVAdd [Fintype ι] (x : N)
    (h : AffineEquiv.constVAdd ℤ N x ∈ P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength ⟨_, h⟩ = ∑ j, (-P.root' j x).toNat := by
  classical
  rw [b.iwahoriWeylLength_eq_sum_toNat ⟨_, h⟩ (π := id) (by simp)]
  simp

/-! ### The Bruhat order -/

/-- The **Bruhat order on the Iwahori–Weyl group** `N ⋊ W = W_aff ⋊ Ω` of a reduced root datum:
equal factors in `Ω` and Bruhat-comparable factors in the affine Weyl group. -/
def IwahoriWeylBruhatLE (f g : P.extendedAffineWeylGroup) : Prop :=
  ((P.componentAlcoveStabilizerMulEquiv b).symm f).right =
      ((P.componentAlcoveStabilizerMulEquiv b).symm g).right ∧
    b.componentAffineWeylCoxeterSystem.BruhatLE
      ((P.componentAlcoveStabilizerMulEquiv b).symm f).left
      ((P.componentAlcoveStabilizerMulEquiv b).symm g).left

/-- The affine and length-zero factors characterize the Bruhat order. -/
theorem iwahoriWeylBruhatLE_def (f g : P.extendedAffineWeylGroup) :
    b.IwahoriWeylBruhatLE f g ↔
      ((P.componentAlcoveStabilizerMulEquiv b).symm f).right =
          ((P.componentAlcoveStabilizerMulEquiv b).symm g).right ∧
        b.componentAffineWeylCoxeterSystem.BruhatLE
          ((P.componentAlcoveStabilizerMulEquiv b).symm f).left
          ((P.componentAlcoveStabilizerMulEquiv b).symm g).left :=
  Iff.rfl

/-- The defining comparison `wω ≤ vτ ↔ ω = τ ∧ w ≤ v`. -/
@[simp]
theorem iwahoriWeylBruhatLE_mulEquiv_iff
    (x y : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.componentAlcoveStabilizer b) :
    b.IwahoriWeylBruhatLE (P.componentAlcoveStabilizerMulEquiv b x)
        (P.componentAlcoveStabilizerMulEquiv b y) ↔
      x.right = y.right ∧ b.componentAffineWeylCoxeterSystem.BruhatLE x.left y.left := by
  simp [IwahoriWeylBruhatLE]

/-- The Bruhat order restricts to that of the affine Weyl group. -/
@[simp]
theorem iwahoriWeylBruhatLE_inclusion_affineWeylGroup_iff (u w : P.affineWeylGroup) :
    b.IwahoriWeylBruhatLE (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup u)
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w) ↔
      b.componentAffineWeylCoxeterSystem.BruhatLE u w := by
  simp only [inclusion_affineWeylGroup_eq_componentAlcoveStabilizerMulEquiv_inl b,
    iwahoriWeylBruhatLE_mulEquiv_iff, SemidirectProduct.right_inl, SemidirectProduct.left_inl,
    true_and]

/-- **The Bruhat order in terms of the irreducible components**: `f ≤ g` exactly when `f 0` and
`g 0` are congruent modulo the coroot lattice and the images of `f` and `g` in the extended affine
Weyl group of every component are comparable. -/
theorem iwahoriWeylBruhatLE_iff_forall (f g : P.extendedAffineWeylGroup) :
    b.IwahoriWeylBruhatLE f g ↔ f.val 0 - g.val 0 ∈ P.corootSpan ℤ ∧
      ∀ C, (b.rationalBase.componentBase C).ExtendedAffineBruhatLE
        (P.extendedAffineWeylGroupComponentHom C f)
        (P.extendedAffineWeylGroupComponentHom C g) := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  -- The classes modulo the coroot lattice determine the factors in `Ω`.
  have hΩ : x.right = y.right ↔ (P.componentAlcoveStabilizerMulEquiv b x).val 0 -
      (P.componentAlcoveStabilizerMulEquiv b y).val 0 ∈ P.corootSpan ℤ := by
    have hx := componentAlcoveStabilizerMulEquiv_symm_apply_right b
      (P.componentAlcoveStabilizerMulEquiv b x)
    have hy := componentAlcoveStabilizerMulEquiv_symm_apply_right b
      (P.componentAlcoveStabilizerMulEquiv b y)
    rw [MulEquiv.symm_apply_apply] at hx hy
    rw [hx, hy, EmbeddingLike.apply_eq_iff_eq, Multiplicative.ofAdd.injective.eq_iff,
      Submodule.Quotient.eq]
  rw [iwahoriWeylBruhatLE_mulEquiv_iff, ← hΩ, componentAffineWeylCoxeterSystem_bruhatLE_iff]
  refine and_congr_right fun h ↦ forall_congr' fun C ↦ ?_
  rw [extendedAffineWeylGroupComponentHom_mulEquiv, extendedAffineWeylGroupComponentHom_mulEquiv,
    extendedAffineBruhatLE_mulEquiv_iff]
  simp [h]

/-- The Bruhat relation on the Iwahori–Weyl group is a partial order. It is provided as data, since
it depends on the base. -/
@[instance_reducible]
def iwahoriWeylBruhatPartialOrder : PartialOrder P.extendedAffineWeylGroup where
  le := b.IwahoriWeylBruhatLE
  le_refl _ := ⟨rfl, b.componentAffineWeylCoxeterSystem.bruhatLE_refl _⟩
  le_trans _ _ _ hfg hgh := ⟨hfg.1.trans hgh.1, hfg.2.trans hgh.2⟩
  le_antisymm _ _ hfg hgf := (P.componentAlcoveStabilizerMulEquiv b).symm.injective
    (SemidirectProduct.ext (hfg.2.antisymm hgf.2) hfg.1)

/-- The order relation of `iwahoriWeylBruhatPartialOrder` is `IwahoriWeylBruhatLE`. -/
@[simp]
theorem iwahoriWeylBruhatPartialOrder_le_iff (f g : P.extendedAffineWeylGroup) :
    @LE.le _ b.iwahoriWeylBruhatPartialOrder.toLE f g ↔ b.IwahoriWeylBruhatLE f g :=
  Iff.rfl

/-- The strict Bruhat order is the Bruhat comparison between distinct elements. -/
@[simp]
theorem iwahoriWeylBruhatPartialOrder_lt_iff (f g : P.extendedAffineWeylGroup) :
    @LT.lt _ b.iwahoriWeylBruhatPartialOrder.toLT f g ↔ b.IwahoriWeylBruhatLE f g ∧ f ≠ g :=
  @lt_iff_le_and_ne _ b.iwahoriWeylBruhatPartialOrder f g

/-- The length is monotone in the Bruhat order. -/
theorem IwahoriWeylBruhatLE.length_le {f g : P.extendedAffineWeylGroup}
    (h : b.IwahoriWeylBruhatLE f g) : b.iwahoriWeylLength f ≤ b.iwahoriWeylLength g := by
  simpa only [iwahoriWeylLength_def] using h.2.length_le

/-- Every length-zero element is minimal in the Bruhat order. In particular distinct elements of
`Ω` are incomparable. -/
theorem iwahoriWeylBruhatLE_iff_eq_of_length_eq_zero {f g : P.extendedAffineWeylGroup}
    (hg : b.iwahoriWeylLength g = 0) : b.IwahoriWeylBruhatLE f g ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ b.iwahoriWeylBruhatPartialOrder.le_refl _⟩
  have hg' := b.componentAffineWeylCoxeterSystem.length_eq_zero_iff.mp hg
  have hf := h.2
  rw [hg', CoxeterSystem.bruhatLE_one_iff] at hf
  exact (P.componentAlcoveStabilizerMulEquiv b).symm.injective
    (SemidirectProduct.ext (hf.trans hg'.symm) h.1)

end RootPairing.Base
