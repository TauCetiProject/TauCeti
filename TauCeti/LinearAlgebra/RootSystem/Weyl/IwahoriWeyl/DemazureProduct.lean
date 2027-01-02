/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Length

/-!
# The Demazure product on the Iwahori–Weyl group of a root datum

Let `b` be a base of a reduced finite root datum `P` with cocharacter lattice `N`. The Iwahori–Weyl
group `N ⋊ W` is the semidirect product `W_aff ⋊ Ω` of the affine Weyl group, a Coxeter group, and
the subgroup `Ω` of the elements of length zero, which acts on `W_aff` by automorphisms of the
Coxeter system. So the Demazure product `⋆` of `W_aff` (`CoxeterSystem.demazureMul`) extends to
`N ⋊ W` by the formula

`(w ω) ⋆ (v τ) = (w ⋆ ω v ω⁻¹) ω τ`.

It is associative with unit `1`. For a simple reflection `s` of the affine Weyl group, `f ⋆ s` is
the longer one of `f` and `f s`, and `f ⋆ ω = f ω` for `ω` of length zero. The product `f ⋆ g`
is `f g` exactly when `ℓ(f g) = ℓ(f) + ℓ(g)`.

For a split reductive group with Iwahori subgroup `I`, the closure of the product of the double
cosets of `f` and `g` is the closure of the double coset of `f ⋆ g`.

## Main definitions

* `RootPairing.Base.iwahoriWeylDemazureMul`: the Demazure product on `N ⋊ W`.

## Main results

* `RootPairing.Base.iwahoriWeylDemazureMul_inclusion_simple_of_lt` and
  `RootPairing.Base.iwahoriWeylDemazureMul_inclusion_simple_of_gt`: the product with a simple
  reflection on the right; `RootPairing.Base.inclusion_simple_iwahoriWeylDemazureMul_of_lt` and
  `RootPairing.Base.inclusion_simple_iwahoriWeylDemazureMul_of_gt` are the versions on the left.
* `RootPairing.Base.iwahoriWeylDemazureMul_eq_mul_of_length_eq_zero`: the product with an element of
  length zero.
* `RootPairing.Base.iwahoriWeylDemazureMul_mul_inclusion_simple_of_lt` and
  `RootPairing.Base.iwahoriWeylDemazureMul_mul_inclusion_simple_of_gt`: the product `f ⋆ (g s)` for
  a simple reflection `s`, if `s` lengthens `f ⋆ g`, or if it shortens `f ⋆ g` and lengthens `g`.
* `RootPairing.Base.iwahoriWeylDemazureMul_mul_of_length_eq_zero`: the product `f ⋆ (g τ)`, for `τ`
  of length zero.
* `RootPairing.Base.iwahoriWeylDemazureMul_assoc` and
  `RootPairing.Base.iwahoriWeylDemazureMul_inv_rev`: associativity, and the inverse of a product.
* `RootPairing.Base.iwahoriWeylDemazureMul_eq_mul_iff`: the product is `f g` exactly when the
  lengths add up.
* `RootPairing.Base.iwahoriWeylLength_iwahoriWeylDemazureMul` and
  `RootPairing.Base.iwahoriWeylLength_iwahoriWeylDemazureMul_le`: the length of `f ⋆ g` is
  `ℓ(f) + ℓ(f⁻¹ (f ⋆ g))`, and it is subadditive.
* `RootPairing.Base.iwahoriWeylBruhatLE_iwahoriWeylDemazureMul_iff` and
  `RootPairing.Base.eq_iwahoriWeylDemazureMul_iff`: `f ⋆ g` is the greatest product `x y` with
  `x ≤ f` and `y ≤ g` for the Bruhat order.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
-/

public section

open Module TauCeti

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] (b : P.Base)
  [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component]

/-- Conjugation by an element of `Ω` preserves the Demazure product on the affine Weyl group. -/
@[simp]
theorem normalizerMonoidHom_componentAlcoveStabilizer_demazureMul
    (ω : P.componentAlcoveStabilizer b) (u w : P.affineWeylGroup) :
    P.affineWeylGroup.normalizerMonoidHom
        (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω)
        (b.componentAffineWeylCoxeterSystem.demazureMul u w) =
      b.componentAffineWeylCoxeterSystem.demazureMul
        (P.affineWeylGroup.normalizerMonoidHom
          (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω) u)
        (P.affineWeylGroup.normalizerMonoidHom
          (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω)
          w) := by
  -- The automorphism preserves the length, so it permutes the simple reflections.
  have h (s) := b.componentAffineWeylCoxeterSystem.length_eq_one_iff.mp
    ((b.length_normalizerMonoidHom_componentAlcoveStabilizer ω _).trans
      (b.componentAffineWeylCoxeterSystem.length_simple s))
  choose f hf using h
  exact CoxeterSystem.map_demazureMul_of_injective _
    (φ := (P.affineWeylGroup.normalizerMonoidHom (Subgroup.inclusion
      (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω)).toMonoidHom)
    (MulEquiv.injective _) hf u w

/-- **The Demazure product on the Iwahori–Weyl group** `N ⋊ W = W_aff ⋊ Ω` of a reduced root datum:
`(w ω) ⋆ (v τ) = (w ⋆ ω v ω⁻¹) ω τ` for `w` and `v` in the affine Weyl group and `ω` and `τ` in the
subgroup `Ω` of the elements of length zero. -/
noncomputable def iwahoriWeylDemazureMul (f g : P.extendedAffineWeylGroup) :
    P.extendedAffineWeylGroup :=
  P.componentAlcoveStabilizerMulEquiv b
    ⟨b.componentAffineWeylCoxeterSystem.demazureMul
      ((P.componentAlcoveStabilizerMulEquiv b).symm f).left
      (P.affineWeylGroup.normalizerMonoidHom (Subgroup.inclusion
        (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b)
          ((P.componentAlcoveStabilizerMulEquiv b).symm f).right)
        ((P.componentAlcoveStabilizerMulEquiv b).symm g).left),
      ((P.componentAlcoveStabilizerMulEquiv b).symm f).right *
        ((P.componentAlcoveStabilizerMulEquiv b).symm g).right⟩

/-- The defining formula `(w ω) ⋆ (v τ) = (w ⋆ ω v ω⁻¹) ω τ`. -/
@[simp]
theorem iwahoriWeylDemazureMul_mulEquiv
    (x y : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.componentAlcoveStabilizer b) :
    b.iwahoriWeylDemazureMul (P.componentAlcoveStabilizerMulEquiv b x)
        (P.componentAlcoveStabilizerMulEquiv b y) =
      P.componentAlcoveStabilizerMulEquiv b
        ⟨b.componentAffineWeylCoxeterSystem.demazureMul x.left
          (P.affineWeylGroup.normalizerMonoidHom (Subgroup.inclusion
            (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) x.right) y.left),
          x.right * y.right⟩ := by
  simp [iwahoriWeylDemazureMul]

/-- The Demazure product restricts to that of the affine Weyl group. -/
@[simp]
theorem iwahoriWeylDemazureMul_inclusion_affineWeylGroup (u w : P.affineWeylGroup) :
    b.iwahoriWeylDemazureMul
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup u)
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w) =
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.demazureMul u w) := by
  simp only [inclusion_affineWeylGroup_eq_componentAlcoveStabilizerMulEquiv_inl b,
    iwahoriWeylDemazureMul_mulEquiv]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

/-- **The Demazure product is the product exactly when the lengths add up.** -/
@[simp]
theorem iwahoriWeylDemazureMul_eq_mul_iff {f g : P.extendedAffineWeylGroup} :
    b.iwahoriWeylDemazureMul f g = f * g ↔
      b.iwahoriWeylLength (f * g) = b.iwahoriWeylLength f + b.iwahoriWeylLength g := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  rw [iwahoriWeylDemazureMul_mulEquiv, ← map_mul, EmbeddingLike.apply_eq_iff_eq]
  simp only [iwahoriWeylLength_mulEquiv, SemidirectProduct.ext_iff, SemidirectProduct.mul_left,
    SemidirectProduct.mul_right, MonoidHom.comp_apply, and_true,
    CoxeterSystem.demazureMul_eq_mul_iff, length_normalizerMonoidHom_componentAlcoveStabilizer]

/-- **The length of a Demazure product**: `ℓ(f ⋆ g) = ℓ(f) + ℓ(f⁻¹ (f ⋆ g))`. -/
theorem iwahoriWeylLength_iwahoriWeylDemazureMul (f g : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (b.iwahoriWeylDemazureMul f g) =
      b.iwahoriWeylLength f + b.iwahoriWeylLength (f⁻¹ * b.iwahoriWeylDemazureMul f g) := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  rw [iwahoriWeylDemazureMul_mulEquiv, ← map_inv, ← map_mul]
  simp only [iwahoriWeylLength_mulEquiv, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.inv_right, MonoidHom.comp_apply, ← map_mul,
    length_normalizerMonoidHom_componentAlcoveStabilizer]
  exact CoxeterSystem.length_demazureMul _ _ _

/-- The length is subadditive for the Demazure product. -/
theorem iwahoriWeylLength_iwahoriWeylDemazureMul_le (f g : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (b.iwahoriWeylDemazureMul f g) ≤
      b.iwahoriWeylLength f + b.iwahoriWeylLength g := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  rw [iwahoriWeylDemazureMul_mulEquiv]
  simp only [iwahoriWeylLength_mulEquiv]
  exact (CoxeterSystem.length_demazureMul_le _ _ _).trans_eq <| by
    rw [length_normalizerMonoidHom_componentAlcoveStabilizer]

/-- **The Demazure product is associative.** -/
theorem iwahoriWeylDemazureMul_assoc (f g h : P.extendedAffineWeylGroup) :
    b.iwahoriWeylDemazureMul (b.iwahoriWeylDemazureMul f g) h =
      b.iwahoriWeylDemazureMul f (b.iwahoriWeylDemazureMul g h) := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  obtain ⟨z, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective h
  simp only [iwahoriWeylDemazureMul_mulEquiv, map_mul, MulAut.mul_apply, mul_assoc,
    normalizerMonoidHom_componentAlcoveStabilizer_demazureMul, CoxeterSystem.demazureMul_assoc]

/-- **Inversion reverses the Demazure product**: `(f ⋆ g)⁻¹ = g⁻¹ ⋆ f⁻¹`. -/
@[simp]
theorem iwahoriWeylDemazureMul_inv_rev (f g : P.extendedAffineWeylGroup) :
    (b.iwahoriWeylDemazureMul f g)⁻¹ = b.iwahoriWeylDemazureMul g⁻¹ f⁻¹ := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  rw [← map_inv, ← map_inv, iwahoriWeylDemazureMul_mulEquiv, iwahoriWeylDemazureMul_mulEquiv,
    ← map_inv, EmbeddingLike.apply_eq_iff_eq]
  refine SemidirectProduct.ext ?_ (mul_inv_rev _ _)
  simp only [SemidirectProduct.inv_left, SemidirectProduct.inv_right, MonoidHom.comp_apply,
    mul_inv_rev, CoxeterSystem.demazureMul_inv_rev, ← map_inv (P.affineWeylGroup.normalizerMonoidHom
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) x.right)),
    normalizerMonoidHom_componentAlcoveStabilizer_demazureMul]
  simp only [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]

/-- The Demazure product with an element `g` of length zero on the right is the product `f g`. -/
theorem iwahoriWeylDemazureMul_eq_mul_of_length_eq_zero (f : P.extendedAffineWeylGroup)
    {g : P.extendedAffineWeylGroup} (hg : b.iwahoriWeylLength g = 0) :
    b.iwahoriWeylDemazureMul f g = f * g := by
  rw [iwahoriWeylDemazureMul_eq_mul_iff, hg, add_zero,
    b.iwahoriWeylLength_mul_of_right_eq_zero f hg]

/-- The Demazure product with an element `f` of length zero on the left is the product `f g`. -/
theorem iwahoriWeylDemazureMul_eq_mul_of_length_eq_zero_left {f : P.extendedAffineWeylGroup}
    (hf : b.iwahoriWeylLength f = 0) (g : P.extendedAffineWeylGroup) :
    b.iwahoriWeylDemazureMul f g = f * g := by
  rw [iwahoriWeylDemazureMul_eq_mul_iff, hf, zero_add, b.iwahoriWeylLength_mul_of_left_eq_zero hf]

/-- The identity is a right unit for the Demazure product. -/
@[simp]
theorem iwahoriWeylDemazureMul_one (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylDemazureMul f 1 = f := by
  rw [b.iwahoriWeylDemazureMul_eq_mul_of_length_eq_zero f b.iwahoriWeylLength_one, mul_one]

/-- The identity is a left unit for the Demazure product. -/
@[simp]
theorem one_iwahoriWeylDemazureMul (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylDemazureMul 1 f = f := by
  rw [b.iwahoriWeylDemazureMul_eq_mul_of_length_eq_zero_left b.iwahoriWeylLength_one, one_mul]

/-- An element `τ` of length zero can be moved out of a Demazure product:
`f ⋆ (g τ) = (f ⋆ g) τ`. -/
theorem iwahoriWeylDemazureMul_mul_of_length_eq_zero (f g : P.extendedAffineWeylGroup)
    {τ : P.extendedAffineWeylGroup} (hτ : b.iwahoriWeylLength τ = 0) :
    b.iwahoriWeylDemazureMul f (g * τ) = b.iwahoriWeylDemazureMul f g * τ := by
  rw [← b.iwahoriWeylDemazureMul_eq_mul_of_length_eq_zero _ hτ, ← iwahoriWeylDemazureMul_assoc,
    b.iwahoriWeylDemazureMul_eq_mul_of_length_eq_zero _ hτ]

/-- The Demazure product with a simple reflection `s` that lengthens `f` is `f s`. -/
@[simp]
theorem iwahoriWeylDemazureMul_inclusion_simple_of_lt {f : P.extendedAffineWeylGroup}
    {s : b.AffineDynkinNode}
    (h : b.iwahoriWeylLength f <
      b.iwahoriWeylLength (f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s))) :
    b.iwahoriWeylDemazureMul f (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) =
      f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) := by
  rw [iwahoriWeylDemazureMul_eq_mul_iff, iwahoriWeylLength_inclusion_affineWeylGroup,
    CoxeterSystem.length_simple]
  have := b.iwahoriWeylLength_mul_inclusion_simple f s
  omega

/-- The Demazure product with a simple reflection `s` that shortens `f` is `f`. -/
@[simp]
theorem iwahoriWeylDemazureMul_inclusion_simple_of_gt {f : P.extendedAffineWeylGroup}
    {s : b.AffineDynkinNode}
    (h : b.iwahoriWeylLength (f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s)) < b.iwahoriWeylLength f) :
    b.iwahoriWeylDemazureMul f (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) = f := by
  set t := Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
    (b.componentAffineWeylCoxeterSystem.simple s) with ht
  have htt : b.iwahoriWeylDemazureMul t t = t := by
    rw [ht, iwahoriWeylDemazureMul_inclusion_affineWeylGroup,
      CoxeterSystem.simple_demazureMul_simple_self]
  have hft : f * t * t = f := by rw [mul_assoc, ht, inclusion_simple_mul_self, mul_one]
  -- Write `f = (f t) ⋆ t`.
  have hf := b.iwahoriWeylDemazureMul_inclusion_simple_of_lt (f := f * t) (s := s)
    (by rwa [← ht, hft])
  rw [← ht, hft] at hf
  rw [← hf, iwahoriWeylDemazureMul_assoc, htt]

/-- If the simple reflection `s` lengthens `f ⋆ g`, then `f ⋆ (g s) = (f ⋆ g) s`. -/
theorem iwahoriWeylDemazureMul_mul_inclusion_simple_of_lt {f g : P.extendedAffineWeylGroup}
    {s : b.AffineDynkinNode}
    (h : b.iwahoriWeylLength (b.iwahoriWeylDemazureMul f g) <
      b.iwahoriWeylLength (b.iwahoriWeylDemazureMul f g *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s))) :
    b.iwahoriWeylDemazureMul f (g *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) =
      b.iwahoriWeylDemazureMul f g *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) := by
  have hfg := b.iwahoriWeylDemazureMul_inclusion_simple_of_lt h
  obtain hg | hg := b.iwahoriWeylLength_mul_inclusion_simple g s
  · rw [← hfg, ← b.iwahoriWeylDemazureMul_inclusion_simple_of_lt (by omega),
      iwahoriWeylDemazureMul_assoc]
  · -- If `s` shortened `g`, then `g = g ⋆ s`, and hence `f ⋆ g = (f ⋆ g) ⋆ s = (f ⋆ g) s`.
    rw [iwahoriWeylDemazureMul_assoc, b.iwahoriWeylDemazureMul_inclusion_simple_of_gt (by omega)]
      at hfg
    exact absurd (congrArg b.iwahoriWeylLength hfg) h.ne

/-- If the simple reflection `s` lengthens `g` and shortens `f ⋆ g`, then `f ⋆ (g s) = f ⋆ g`. -/
theorem iwahoriWeylDemazureMul_mul_inclusion_simple_of_gt {f g : P.extendedAffineWeylGroup}
    {s : b.AffineDynkinNode}
    (hg : b.iwahoriWeylLength g <
      b.iwahoriWeylLength (g * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)))
    (h : b.iwahoriWeylLength (b.iwahoriWeylDemazureMul f g *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) <
      b.iwahoriWeylLength (b.iwahoriWeylDemazureMul f g)) :
    b.iwahoriWeylDemazureMul f (g *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) =
      b.iwahoriWeylDemazureMul f g := by
  rw [← b.iwahoriWeylDemazureMul_inclusion_simple_of_lt hg, ← iwahoriWeylDemazureMul_assoc,
    b.iwahoriWeylDemazureMul_inclusion_simple_of_gt h]

/-- The Demazure product of a simple reflection `s` with an element `f` that it lengthens is
`s f`. -/
@[simp]
theorem inclusion_simple_iwahoriWeylDemazureMul_of_lt {f : P.extendedAffineWeylGroup}
    {s : b.AffineDynkinNode}
    (h : b.iwahoriWeylLength f <
      b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f)) :
    b.iwahoriWeylDemazureMul (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) f =
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f := by
  rw [← b.iwahoriWeylLength_inv f, ← b.iwahoriWeylLength_inv (_ * f), mul_inv_rev,
    inv_inclusion_simple] at h
  rw [← inv_inj, iwahoriWeylDemazureMul_inv_rev, mul_inv_rev, inv_inclusion_simple,
    iwahoriWeylDemazureMul_inclusion_simple_of_lt _ h]

/-- The Demazure product of a simple reflection `s` with an element `f` that it shortens is `f`. -/
@[simp]
theorem inclusion_simple_iwahoriWeylDemazureMul_of_gt {f : P.extendedAffineWeylGroup}
    {s : b.AffineDynkinNode}
    (h : b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s) * f) < b.iwahoriWeylLength f) :
    b.iwahoriWeylDemazureMul (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) f = f := by
  rw [← b.iwahoriWeylLength_inv f, ← b.iwahoriWeylLength_inv (_ * f), mul_inv_rev,
    inv_inclusion_simple] at h
  rw [← inv_inj, iwahoriWeylDemazureMul_inv_rev, inv_inclusion_simple,
    iwahoriWeylDemazureMul_inclusion_simple_of_gt _ h]

/-! ### The Demazure product and the Bruhat order -/

/-- **The Bruhat lower set of a Demazure product**: `h ≤ f ⋆ g` exactly when `h = x y` for some
`x ≤ f` and `y ≤ g`. -/
theorem iwahoriWeylBruhatLE_iwahoriWeylDemazureMul_iff {f g h : P.extendedAffineWeylGroup} :
    b.IwahoriWeylBruhatLE h (b.iwahoriWeylDemazureMul f g) ↔
      ∃ x y, b.IwahoriWeylBruhatLE x f ∧ b.IwahoriWeylBruhatLE y g ∧ x * y = h := by
  obtain ⟨f, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨g, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  obtain ⟨h, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective h
  simp only [(P.componentAlcoveStabilizerMulEquiv b).surjective.exists,
    iwahoriWeylDemazureMul_mulEquiv, iwahoriWeylBruhatLE_mulEquiv_iff,
    CoxeterSystem.bruhatLE_demazureMul_iff, ← map_mul, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨hr, x, y, hx, hy, hxy⟩
    -- Conjugation by the part `ω` of `f` in `Ω` moves `y` to the right factor.
    obtain ⟨y, rfl⟩ := (P.affineWeylGroup.normalizerMonoidHom (Subgroup.inclusion
      (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) f.right)).surjective y
    exact ⟨⟨x, f.right⟩, ⟨y, g.right⟩, ⟨rfl, hx⟩,
      ⟨rfl, (b.bruhatLE_normalizerMonoidHom_componentAlcoveStabilizer_iff _).1 hy⟩,
      SemidirectProduct.ext hxy hr.symm⟩
  · rintro ⟨x, y, ⟨hxr, hx⟩, ⟨hyr, hy⟩, rfl⟩
    refine ⟨by rw [SemidirectProduct.mul_right, hxr, hyr], x.left, _, hx,
      (b.bruhatLE_normalizerMonoidHom_componentAlcoveStabilizer_iff _).2 hy, ?_⟩
    rw [SemidirectProduct.mul_left, hxr, MonoidHom.comp_apply]

/-- A product of elements below `f` and `g` lies below `f ⋆ g`. -/
theorem mul_iwahoriWeylBruhatLE_iwahoriWeylDemazureMul {f g x y : P.extendedAffineWeylGroup}
    (hx : b.IwahoriWeylBruhatLE x f) (hy : b.IwahoriWeylBruhatLE y g) :
    b.IwahoriWeylBruhatLE (x * y) (b.iwahoriWeylDemazureMul f g) :=
  b.iwahoriWeylBruhatLE_iwahoriWeylDemazureMul_iff.2 ⟨x, y, hx, hy, rfl⟩

/-- **The Demazure product is monotone in both factors** for the Bruhat order. -/
theorem iwahoriWeylDemazureMul_mono {f f' g g' : P.extendedAffineWeylGroup}
    (hf : b.IwahoriWeylBruhatLE f f') (hg : b.IwahoriWeylBruhatLE g g') :
    b.IwahoriWeylBruhatLE (b.iwahoriWeylDemazureMul f g) (b.iwahoriWeylDemazureMul f' g') := by
  obtain ⟨x, y, hx, hy, hxy⟩ := b.iwahoriWeylBruhatLE_iwahoriWeylDemazureMul_iff.1
    (b.iwahoriWeylBruhatLE_refl (b.iwahoriWeylDemazureMul f g))
  exact hxy ▸ b.mul_iwahoriWeylBruhatLE_iwahoriWeylDemazureMul (hx.trans hf) (hy.trans hg)

/-- **The Demazure product is the greatest product of Bruhat-lower factors**: `h = f ⋆ g` exactly
when `h = x y` for some `x ≤ f` and `y ≤ g`, and `x y ≤ h` for all such `x` and `y`. -/
theorem eq_iwahoriWeylDemazureMul_iff {f g h : P.extendedAffineWeylGroup} :
    h = b.iwahoriWeylDemazureMul f g ↔
      (∃ x y, b.IwahoriWeylBruhatLE x f ∧ b.IwahoriWeylBruhatLE y g ∧ x * y = h) ∧
        ∀ x y, b.IwahoriWeylBruhatLE x f → b.IwahoriWeylBruhatLE y g →
          b.IwahoriWeylBruhatLE (x * y) h := by
  refine ⟨?_, fun ⟨hmem, hge⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨b.iwahoriWeylBruhatLE_iwahoriWeylDemazureMul_iff.1 (b.iwahoriWeylBruhatLE_refl _),
      fun x y ↦ b.mul_iwahoriWeylBruhatLE_iwahoriWeylDemazureMul⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := b.iwahoriWeylBruhatLE_iwahoriWeylDemazureMul_iff.1
      (b.iwahoriWeylBruhatLE_refl (b.iwahoriWeylDemazureMul f g))
    exact b.iwahoriWeylBruhatPartialOrder.le_antisymm _ _
      ((iwahoriWeylBruhatPartialOrder_le_iff b _ _).2
        (b.iwahoriWeylBruhatLE_iwahoriWeylDemazureMul_iff.2 hmem))
      ((iwahoriWeylBruhatPartialOrder_le_iff b _ _).2 (hxy ▸ hge x y hx hy))

end RootPairing.Base
