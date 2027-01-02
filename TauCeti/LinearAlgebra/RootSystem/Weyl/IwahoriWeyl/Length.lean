/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Bruhat
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.FiniteWeyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.Data.Set.Card
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Reduced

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
(`RootPairing.Base.iwahoriWeylLength_eq_sum_toNat`). For the product `w tₓ` of an element of `W` and
the translation by a cocharacter `x` it is the sum over the positive roots `αⱼ` of `|αⱼ(x)|` if
`w αⱼ` is positive and of `|αⱼ(x) + 1|` if it is negative. In particular the length of `w` is its
number of inversions, and `tₓ` has length `∑ |αⱼ(x)|`. For the root datum of a split reductive group
the length is the dimension of the Iwahori orbit in the affine flag variety indexed by the element.

## Main definitions

* `RootPairing.Base.iwahoriWeylLength`: the length on `N ⋊ W`.
* `RootPairing.Base.IwahoriWeylBruhatLE` and `RootPairing.Base.iwahoriWeylBruhatPartialOrder`: the
  Bruhat order on `N ⋊ W`.

## Main results

* `RootPairing.Base.iwahoriWeylLength_eq_sum` and `RootPairing.Base.iwahoriWeylBruhatLE_iff_forall`:
  the length and the Bruhat order in terms of the irreducible components.
* `RootPairing.Base.iwahoriWeylLength_eq_zero_iff`: the elements of length zero are those of `Ω`.
* `RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero` and
  `RootPairing.Base.iwahoriWeylLength_mul_of_left_eq_zero`: multiplication by an element of length
  zero preserves the length.
* `RootPairing.Base.iwahoriWeylLength_inclusion_simple_mul` and
  `RootPairing.Base.iwahoriWeylLength_mul_inclusion_simple`: multiplication by a simple reflection
  of the affine Weyl group changes the length by one.
* `RootPairing.Base.exists_iwahoriWeylLength_inclusion_simple_mul_add_one`: an element of positive
  length is shortened by some simple reflection.
* `RootPairing.Base.iwahoriWeylLength_eq_sum_toNat` and
  `RootPairing.Base.iwahoriWeylLength_cocharacterTranslation`: **the Iwahori–Matsumoto length
  formula** and the length of a translation.
* `RootPairing.Base.iwahoriWeylLength_cocharacterTranslation_of_mem_dominantChamber` and
  `iwahoriWeylLength_cocharacterTranslation_eq_toLinearMap_dominantRepresentative`: the length of a
  translation as a value of the sum `2ρ` of the positive roots.
* `RootPairing.Base.iwahoriWeylLength_cocharacterTranslation_eq_zero_iff`: a translation has length
  zero exactly when every root vanishes on its cocharacter.
* `RootPairing.Base.iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation`: the
  length of `w tₓ` as a sum over the positive roots.
* `RootPairing.Base.iwahoriWeylLength_weylGroupToExtendedAffine`: the length restricts to the
  number of inversions on the Weyl group.
* `iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_add_ncard_inversions`:
  the length of `w tₓ` in terms of the element whose inversions are the positive roots that are
  negative on `x`.
* `RootPairing.Base.iwahoriWeylLength_mul_le` and
  `RootPairing.Base.iwahoriWeylLength_cocharacterTranslation_nsmul`: the length is subadditive, and
  additive on the multiples of a translation.
* `RootPairing.Base.iwahoriWeylLength_mul_mod_two`: the length is additive modulo two.
* `RootPairing.Base.iwahoriWeylLength_mul_eq_add_and_mul_mul_eq_add`: if the lengths add up in a
  product of three elements, then they also do for the other bracketing.
* `RootPairing.Base.conjExtendedAffineWeylGroup_mem_componentAlcoveStabilizer`: conjugation by an
  automorphism which preserves the base preserves `Ω`.
* `RootPairing.Base.iwahoriWeylBruhatLE_iff_of_length_eq_add_one`: below an element one longer, the
  Bruhat order is multiplication by a single affine reflection.
* `RootPairing.Base.iwahoriWeylBruhatLE_inv_iff`: inversion preserves the Bruhat order.
* `RootPairing.Base.inclusion_simple_mul_iwahoriWeylBruhatLE` and
  `RootPairing.Base.mul_inclusion_simple_iwahoriWeylBruhatLE`: multiplication by a simple reflection
  that lowers the length gives a smaller element of the Bruhat order.
* `RootPairing.Base.IwahoriWeylBruhatLE.iwahoriWeylBruhatLE_or_mul_mul_of_length_eq` and
  `RootPairing.Base.IwahoriWeylBruhatLE.iwahoriWeylBruhatLE_or_mul_mul_of_length_lt`: how the Bruhat
  order behaves under `f ↦ s f t` for simple reflections `s` and `t`.
* `RootPairing.Base.iwahoriWeylBruhatLE_inclusion_simple_mul_iff`: the elements below `s g`, if the
  simple reflection `s` lengthens `g`.
* `RootPairing.Base.iwahoriWeylBruhatLE_mul_left_iff_of_length_eq_zero` and
  `RootPairing.Base.iwahoriWeylBruhatLE_mul_right_iff_of_length_eq_zero`: multiplication by an
  element of length zero preserves the Bruhat order.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
* G. Pappas and M. Rapoport, *Twisted loop groups and their affine flag varieties*, §8.
-/

public section

open Module Set TauCeti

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

/-- The image of the simple reflection at a node of a component `C` in the extended affine Weyl
group of `C` is the affine simple reflection at that node. -/
@[simp]
theorem extendedAffineWeylGroupComponentHom_inclusion_simple_self
    (C : P.rationalRootSystem.Component)
    (k : Option (b.rationalBase.componentBase C).support) :
    P.extendedAffineWeylGroupComponentHom C
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple ⟨C, k⟩)) =
      (b.rationalBase.componentBase C).extendedAffineSimple k := by
  refine Subtype.ext ?_
  rw [← coe_affineWeylGroupComponentEquiv_apply,
    affineWeylGroupComponentEquiv_componentAffineWeylCoxeterSystem_simple, Pi.mulSingle_eq_same,
    extendedAffineSimple_def, Subgroup.coe_inclusion]

/-- The image of the simple reflection at a node of a component in the extended affine Weyl group of
another component is trivial. -/
@[simp]
theorem extendedAffineWeylGroupComponentHom_inclusion_simple_of_ne
    {C : P.rationalRootSystem.Component} {s : b.AffineDynkinNode} (hs : C ≠ s.1) :
    P.extendedAffineWeylGroupComponentHom C
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s)) = 1 := by
  refine Subtype.ext ?_
  rw [← coe_affineWeylGroupComponentEquiv_apply,
    affineWeylGroupComponentEquiv_componentAffineWeylCoxeterSystem_simple,
    Pi.mulSingle_eq_of_ne hs, Subgroup.coe_one, Subgroup.coe_one]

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

/-- A simple reflection of the affine Weyl group is its own inverse in the Iwahori–Weyl group. -/
@[simp]
theorem inv_inclusion_simple (s : b.AffineDynkinNode) :
    (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s))⁻¹ =
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) := by
  rw [← map_inv, CoxeterSystem.inv_simple]

/-- A simple reflection of the affine Weyl group squares to the identity in the Iwahori–Weyl
group. -/
@[simp]
theorem inclusion_simple_mul_self (s : b.AffineDynkinNode) :
    Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) *
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) = 1 :=
  mul_eq_one_iff_eq_inv.mpr (b.inv_inclusion_simple s).symm

/-- Left multiplication by a simple reflection of the affine Weyl group changes the length by
one. -/
theorem iwahoriWeylLength_inclusion_simple_mul (s : b.AffineDynkinNode)
    (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f) = b.iwahoriWeylLength f + 1 ∨
      b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f) + 1 = b.iwahoriWeylLength f := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  rw [inclusion_affineWeylGroup_eq_componentAlcoveStabilizerMulEquiv_inl b, ← map_mul,
    iwahoriWeylLength_mulEquiv, iwahoriWeylLength_mulEquiv]
  simpa using b.componentAffineWeylCoxeterSystem.length_simple_mul x.left s

/-- Right multiplication by a simple reflection of the affine Weyl group changes the length by
one. -/
theorem iwahoriWeylLength_mul_inclusion_simple (f : P.extendedAffineWeylGroup)
    (s : b.AffineDynkinNode) :
    b.iwahoriWeylLength (f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) = b.iwahoriWeylLength f + 1 ∨
      b.iwahoriWeylLength (f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s)) + 1 = b.iwahoriWeylLength f := by
  rw [← b.iwahoriWeylLength_inv (f * _), mul_inv_rev, inv_inclusion_simple,
    ← b.iwahoriWeylLength_inv f]
  exact b.iwahoriWeylLength_inclusion_simple_mul s f⁻¹

/-- An element of positive length is shortened by left multiplication by some simple reflection of
the affine Weyl group. -/
theorem exists_iwahoriWeylLength_inclusion_simple_mul_add_one {f : P.extendedAffineWeylGroup}
    (hf : b.iwahoriWeylLength f ≠ 0) :
    ∃ s, b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s) * f) + 1 = b.iwahoriWeylLength f := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  simp only [inclusion_affineWeylGroup_eq_componentAlcoveStabilizerMulEquiv_inl b, ← map_mul,
    iwahoriWeylLength_mulEquiv] at hf ⊢
  obtain ⟨s, hs⟩ := b.componentAffineWeylCoxeterSystem.exists_leftDescent_of_ne_one
    (mt (CoxeterSystem.length_eq_zero_iff _).2 hf)
  exact ⟨s, by simpa using (CoxeterSystem.isLeftDescent_iff _).1 hs⟩

/-- The reflection in a simple root, as an element of the Iwahori–Weyl group, is one of the simple
reflections of the affine Weyl group. -/
theorem exists_inclusion_simple_eq_weylGroupToExtendedAffine_ofIdx {i : ι} (hi : i ∈ b.support) :
    ∃ s, Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s) =
        P.weylGroupToExtendedAffine (weylGroup.ofIdx P i) :=
  ⟨⟨P.rationalRootSystem.componentOf i, some ⟨⟨i, rfl⟩, by simpa using hi⟩⟩, Subtype.ext (by simp)⟩

/-- Conjugation by an element of `Ω` preserves the Coxeter length on the affine Weyl group. -/
@[simp]
theorem length_normalizerMonoidHom_componentAlcoveStabilizer (ω : P.componentAlcoveStabilizer b)
    (w : P.affineWeylGroup) :
    b.componentAffineWeylCoxeterSystem.length (P.affineWeylGroup.normalizerMonoidHom
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω) w) =
      b.componentAffineWeylCoxeterSystem.length w := by
  set e := P.affineWeylGroup.normalizerMonoidHom
    (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω) with he
  have h : Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup (e w) *
        Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω =
      Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w :=
    Subtype.ext (by simp [he])
  rw [← iwahoriWeylLength_inclusion_affineWeylGroup,
    ← b.iwahoriWeylLength_mul_inclusion_componentAlcoveStabilizer _ ω, h,
    iwahoriWeylLength_inclusion_componentAlcoveStabilizer_mul,
    iwahoriWeylLength_inclusion_affineWeylGroup]

/-- The length is subadditive. -/
theorem iwahoriWeylLength_mul_le (f g : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (f * g) ≤ b.iwahoriWeylLength f + b.iwahoriWeylLength g := by
  simp only [iwahoriWeylLength_eq_sum, map_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun C _ ↦ extendedAffineLength_mul_le _ _ _

/-- The length is additive modulo two. -/
theorem iwahoriWeylLength_mul_mod_two (f g : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (f * g) % 2 = (b.iwahoriWeylLength f + b.iwahoriWeylLength g) % 2 := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  rw [← map_mul, iwahoriWeylLength_mulEquiv, iwahoriWeylLength_mulEquiv,
    iwahoriWeylLength_mulEquiv, SemidirectProduct.mul_left, CoxeterSystem.length_mul_mod_two,
    MonoidHom.comp_apply, length_normalizerMonoidHom_componentAlcoveStabilizer]

/-- If the lengths add up in the products `f (g h)` and `g h`, then they add up in the products
`f g` and `(f g) h`. -/
theorem iwahoriWeylLength_mul_eq_add_and_mul_mul_eq_add {f g h : P.extendedAffineWeylGroup}
    (hf : b.iwahoriWeylLength (f * (g * h)) = b.iwahoriWeylLength f + b.iwahoriWeylLength (g * h))
    (hg : b.iwahoriWeylLength (g * h) = b.iwahoriWeylLength g + b.iwahoriWeylLength h) :
    b.iwahoriWeylLength (f * g) = b.iwahoriWeylLength f + b.iwahoriWeylLength g ∧
      b.iwahoriWeylLength (f * g * h) = b.iwahoriWeylLength (f * g) + b.iwahoriWeylLength h := by
  have h₁ := b.iwahoriWeylLength_mul_le f g
  have h₂ := b.iwahoriWeylLength_mul_le (f * g) h
  rw [← mul_assoc] at hf
  omega

/-- Right multiplication by an element of length zero preserves the length. -/
theorem iwahoriWeylLength_mul_of_right_eq_zero (f : P.extendedAffineWeylGroup)
    {g : P.extendedAffineWeylGroup} (hg : b.iwahoriWeylLength g = 0) :
    b.iwahoriWeylLength (f * g) = b.iwahoriWeylLength f := by
  have h := b.iwahoriWeylLength_mul_inclusion_componentAlcoveStabilizer f
    ⟨g, (b.iwahoriWeylLength_eq_zero_iff g).1 hg⟩
  have hg' : Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b)
      ⟨g, (b.iwahoriWeylLength_eq_zero_iff g).1 hg⟩ = g :=
    Subtype.ext (Subgroup.coe_inclusion _ _)
  rwa [hg'] at h

/-- Left multiplication by an element of length zero preserves the length. -/
theorem iwahoriWeylLength_mul_of_left_eq_zero {f : P.extendedAffineWeylGroup}
    (hf : b.iwahoriWeylLength f = 0) (g : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (f * g) = b.iwahoriWeylLength g := by
  have h := b.iwahoriWeylLength_inclusion_componentAlcoveStabilizer_mul g
    ⟨f, (b.iwahoriWeylLength_eq_zero_iff f).1 hf⟩
  have hf' : Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b)
      ⟨f, (b.iwahoriWeylLength_eq_zero_iff f).1 hf⟩ = f :=
    Subtype.ext (Subgroup.coe_inclusion _ _)
  rwa [hf'] at h

/-- **Conjugation by an element of `N ⋊ W` preserves the reflections** of the Coxeter group
`Q∨ ⋊ W`. -/
theorem isReflection_normalizerMonoidHom {t : P.affineWeylGroup}
    (ht : b.componentAffineWeylCoxeterSystem.IsReflection t) (f : P.extendedAffineWeylGroup) :
    b.componentAffineWeylCoxeterSystem.IsReflection (P.affineWeylGroup.normalizerMonoidHom
      (Subgroup.inclusion P.extendedAffineWeylGroup_le_normalizer_affineWeylGroup f) t) := by
  obtain ⟨⟨v, ω⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨w, s, rfl⟩ := ht
  set e := P.affineWeylGroup.normalizerMonoidHom
    (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω) with he
  -- Conjugation by `ω` preserves the length, so it permutes the simple reflections.
  have hlen : b.componentAffineWeylCoxeterSystem.length
      (e (b.componentAffineWeylCoxeterSystem.simple s)) = 1 := by
    rw [he, length_normalizerMonoidHom_componentAlcoveStabilizer, CoxeterSystem.length_simple]
  obtain ⟨s', hs'⟩ := b.componentAffineWeylCoxeterSystem.length_eq_one_iff.mp hlen
  refine ⟨v * e w, s', ?_⟩
  rw [← hs']
  refine Subtype.ext ?_
  simp [he, mul_assoc]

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
@[simp]
theorem iwahoriWeylLength_cocharacterTranslation [Fintype ι] (x : N) :
    b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) = ∑ j, (-P.root' j x).toNat := by
  classical
  rw [b.iwahoriWeylLength_eq_sum_toNat _ (π := id) (by simp)]
  simp

/-- A cocharacter translation has length zero exactly when every root vanishes on it. -/
theorem iwahoriWeylLength_cocharacterTranslation_eq_zero_iff (x : N) :
    b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) = 0 ↔
      ∀ j, P.root' j x = 0 := by
  classical
  let := Fintype.ofFinite ι
  rw [iwahoriWeylLength_cocharacterTranslation,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [Finset.mem_univ, true_implies, Int.toNat_eq_zero, neg_nonpos]
  constructor
  · intro h j
    have hn := h (P.reflectionPerm j j)
    simp only [P.root'_reflectionPerm_self, LinearMap.neg_apply] at hn
    exact le_antisymm (by omega) (h j)
  · intro h j
    rw [h j]

/-- **The Iwahori–Matsumoto formula for a product `w tₓ`**: a positive root `αᵢ` contributes
`|αᵢ(x)|` if `w αᵢ` is positive, and `|αᵢ(x) + 1|` if `w αᵢ` is negative. -/
theorem iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation
    [DecidablePred b.IsPos] (w : P.weylGroup) (x : N) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd x)) =
      ∑ i ∈ posRootsFinset P b,
        (P.root' i x + if b.IsPos (P.weylGroupToPerm w i) then 0 else 1).natAbs := by
  have := Fintype.ofFinite ι
  let := P.indexNeg
  have hlin (j : ι) (y : N) :
      P.root' j ((P.weylGroupToExtendedAffine w *
        P.cocharacterTranslation (.ofAdd x)).val.linear y) =
      P.root' ((P.weylGroupToPerm w).symm j) y := by
    rw [Subgroup.coe_mul, ← AffineEquiv.linearHom_apply, map_mul]
    simp [Equiv.root'_coweightEquiv_symm_apply]
  have hzero (j : ι) : P.root' (P.weylGroupToPerm w j) ((P.weylGroupToExtendedAffine w *
      P.cocharacterTranslation (.ofAdd x)).val 0) = P.root' j x := by
    simp [Equiv.root'_coweightEquiv_symm_apply]
  -- Index the sum over all roots by `w αᵢ`. The terms of `αᵢ` and `-αᵢ` are then opposite.
  rw [b.iwahoriWeylLength_eq_sum_toNat _ hlin, ← Equiv.sum_comp (P.weylGroupToPerm w),
    sum_toNat_eq_sum_posRootsFinset_natAbs P b fun i ↦ ?_]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : b.IsPos i := by simpa using hi
    simp only [hzero, _root_.Equiv.symm_apply_apply, hi]
    split_ifs <;> omega
  · simp only [hzero, _root_.Equiv.symm_apply_apply, root'_reflectionPerm_self, LinearMap.neg_apply]
    simp only [← P.indexNeg_neg, P.weylGroupToPerm_neg, IsPos.neg_iff_not]
    split_ifs <;> omega

/-- **The length of the translation by `x`** is the sum of `|αᵢ(x)|` over the positive roots. -/
theorem iwahoriWeylLength_cocharacterTranslation_eq_sum_natAbs (x : N) :
    b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) =
      ∑ i ∈ posRootsFinset P b, (P.root' i x).natAbs := by
  classical
  have h := b.iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation 1 x
  rw [map_one, one_mul] at h
  refine h.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hi : b.IsPos i := by simpa using hi
  simp [hi]

/-- **The length of the translation by a dominant cocharacter `x`** is `⟨2ρ, x⟩`, for the sum `2ρ`
of the positive roots. -/
theorem iwahoriWeylLength_cocharacterTranslation_of_mem_dominantChamber {x : N}
    (hx : x ∈ dominantChamber P.flip b.flip) :
    (b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) : ℤ) =
      P.toLinearMap (twoWeylVector P b) x := by
  rw [iwahoriWeylLength_cocharacterTranslation_eq_sum_natAbs, twoWeylVector_def, map_sum,
    LinearMap.sum_apply, Nat.cast_sum]
  have := P.flip_isReduced
  have := P.flip.flip_isReduced
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h := coroot'_nonneg_of_mem_posRoots P.flip b.flip hx (i := i) (by
    simpa [isPos_flip_iff] using hi)
  rw [flip_coroot'] at h
  rw [Int.natAbs_of_nonneg h]

/-- **The length restricts to the length on the Weyl group**, the number of inversions. -/
@[simp]
theorem iwahoriWeylLength_weylGroupToExtendedAffine (w : P.weylGroup) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine w) = (inversions P b w).ncard := by
  classical
  have h := b.iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation w 0
  rw [ofAdd_zero, map_one, mul_one] at h
  have hsub : inversions P b w ⊆ posRootsFinset P b :=
    coe_inversionsFinset P b w ▸
      Finset.coe_subset.mpr (inversionsFinset_subset_posRootsFinset P b w)
  rw [h, ncard_eq_sum_ite_of_subset hsub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : b.IsPos i := by simpa using hi
  simp only [mem_inversions, hi, map_zero]
  split_ifs <;> tauto

open scoped symmDiff in
/-- **The length of `w tₓ` in terms of the inversions prescribed by `x`.** Let `v` be the element of
the Weyl group whose inversions are the positive roots that are negative on `x`
(`TauCeti.existsUnique_inversions_eq_setOf_isPos_and_root'_neg`). Then
`ℓ(w tₓ) + ℓ(v) = ℓ(w v⁻¹) + ℓ(tₓ)`. -/
theorem iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_add_ncard_inversions
    {v : P.weylGroup} {x : N} (hv : inversions P b v = {i | b.IsPos i ∧ P.root' i x < 0})
    (w : P.weylGroup) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd x)) +
        (inversions P b v).ncard =
      (inversions P b (w * v⁻¹)).ncard +
        b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) := by
  classical
  have hsub (u : P.weylGroup) : inversions P b u ⊆ posRootsFinset P b :=
    coe_inversionsFinset P b u ▸
      Finset.coe_subset.mpr (inversionsFinset_subset_posRootsFinset P b u)
  -- By `TauCeti.ncard_inversions_mul_inv` both sides are sums over the positive roots.
  rw [iwahoriWeylLength_cocharacterTranslation_eq_sum_natAbs,
    iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation,
    ncard_inversions_mul_inv,
    ncard_eq_sum_ite_of_subset (symmDiff_subset_union.trans (union_subset (hsub w) (hsub v))),
    ncard_eq_sum_ite_of_subset (hsub v), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : b.IsPos i := by simpa using hi
  simp only [mem_symmDiff, hv, mem_inversions, mem_ofPred_eq, hi, true_and]
  split_ifs <;> first | omega | tauto

/-- **The length of a translation is constant on the orbits of the Weyl group.** -/
theorem iwahoriWeylLength_cocharacterTranslation_of_mem_orbit {x y : N}
    (hy : y ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) x) :
    b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd y)) =
      b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) := by
  have := Fintype.ofFinite ι
  obtain ⟨⟨w, hw⟩, rfl⟩ := hy
  simp only [Subgroup.mk_smul, LinearEquiv.smul_def]
  induction hw using Subgroup.closure_induction generalizing x with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    simp only [iwahoriWeylLength_cocharacterTranslation, P.root'_coreflection]
    exact Equiv.sum_comp (P.reflectionPerm i) fun j ↦ (-P.root' j x).toNat
  | one => simp
  | mul w w' _ _ h h' => rw [mul_apply_eq_comp, h, h']
  | inv w _ h => rw [← h, ← mul_apply_eq_comp, mul_inv_cancel, one_apply_eq_self]

/-- The Weyl group preserves the length of a translation. -/
@[simp]
theorem iwahoriWeylLength_cocharacterTranslation_coweightEquiv_symm (w : P.weylGroup) (x : N) :
    b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd ((w : P.Aut).coweightEquiv.symm x))) =
      b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) :=
  b.iwahoriWeylLength_cocharacterTranslation_of_mem_orbit
    ⟨⟨_, P.mem_closure_range_coreflection_iff.mpr ⟨w, w.property, rfl⟩⟩, rfl⟩

/-- The translation by `x` has the same length as the translation by the dominant element of the
Weyl orbit of `x`. -/
@[simp]
theorem iwahoriWeylLength_cocharacterTranslation_dominantRepresentative [P.flip.IsReduced] (x : N) :
    b.iwahoriWeylLength (P.cocharacterTranslation
      (.ofAdd (P.flip.dominantRepresentative b.flip x))) =
      b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) := by
  obtain ⟨u, hu⟩ := P.flip.dominantRepresentative_mem_orbit b.flip x
  obtain ⟨w, rfl⟩ := (weylGroupFlipEquiv P).surjective u
  beta_reduce at hu
  rw [← hu, weylGroupFlipEquiv_smul, iwahoriWeylLength_cocharacterTranslation_coweightEquiv_symm]

/-- **The length of the translation by `x`** is `⟨2ρ, x⁺⟩`, for the dominant element `x⁺` of the
Weyl orbit of `x` and the sum `2ρ` of the positive roots. -/
theorem iwahoriWeylLength_cocharacterTranslation_eq_toLinearMap_dominantRepresentative
    [P.flip.IsReduced] (x : N) :
    (b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) : ℤ) =
      P.toLinearMap (twoWeylVector P b) (P.flip.dominantRepresentative b.flip x) := by
  rw [← b.iwahoriWeylLength_cocharacterTranslation_of_mem_dominantChamber
    (P.flip.dominantRepresentative_mem_dominantChamber b.flip x),
    iwahoriWeylLength_cocharacterTranslation_dominantRepresentative]

omit [P.IsReduced] [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] in
/-- **A based automorphism preserves the length-zero subgroup `Ω`**, acting on `N ⋊ W` by
conjugation. -/
theorem conjExtendedAffineWeylGroup_mem_componentAlcoveStabilizer {δ : P.Aut} (hδ : δ ∈ b.basedAut)
    {f : P.extendedAffineWeylGroup} (hf : f.val ∈ P.componentAlcoveStabilizer b) :
    (P.conjExtendedAffineWeylGroup δ f).val ∈ P.componentAlcoveStabilizer b := by
  classical
  have := b.isReduced
  have := Fintype.ofFinite P.rationalRootSystem.Component
  obtain ⟨w, x, rfl⟩ := exists_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq f
  have hpos := δ.toHom.isPos_indexEquiv_iff (mem_basedAut_iff_forall_mem_support.mp hδ)
  rw [← iwahoriWeylLength_eq_zero_iff,
    iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation,
    Finset.sum_eq_zero_iff] at hf
  rw [← iwahoriWeylLength_eq_zero_iff, map_mul,
    conjExtendedAffineWeylGroup_cocharacterTranslation, toAdd_ofAdd,
    ← P.weylGroupToExtendedAffine_conjWeylGroup ⟨δ, hδ⟩,
    iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation,
    Finset.sum_eq_zero_iff]
  -- The term of `δ i` for `δ f δ⁻¹` is the term of `i` for `f`.
  refine (δ.indexEquiv.forall_congr_right (q := fun i ↦ i ∈ posRootsFinset P b → _)).mp
    fun i hi ↦ ?_
  rw [b.weylGroupToPerm_conjWeylGroup ⟨δ, hδ⟩ w]
  simpa [hpos, Equiv.root'_coweightEquiv_symm_apply] using hf i (by simpa [hpos] using hi)

/-- **The length is additive on the multiples of a translation**: `ℓ(tₙₓ) = n ℓ(tₓ)`. -/
theorem iwahoriWeylLength_cocharacterTranslation_nsmul (n : ℕ) (x : N) :
    b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd (n • x))) =
      n * b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) := by
  have := Fintype.ofFinite ι
  simp only [iwahoriWeylLength_cocharacterTranslation, Finset.mul_sum, map_nsmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_neg]
  rcases le_total 0 (-P.root' j x) with h | h
  · rw [nsmul_eq_mul, Int.toNat_mul (Int.natCast_nonneg n) h, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos h, Int.toNat_of_nonpos (nsmul_nonpos h n), mul_zero]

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

/-- Left multiplication by elements of the affine Weyl group does not change the factors in `Ω`:
`v(wω) ≤ v'(w'ω')` exactly when `ω = ω'` and `vw ≤ v'w'`. -/
@[simp]
theorem iwahoriWeylBruhatLE_inclusion_mul_mulEquiv_iff (v w : P.affineWeylGroup)
    (x y : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.componentAlcoveStabilizer b) :
    b.IwahoriWeylBruhatLE
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup v *
          P.componentAlcoveStabilizerMulEquiv b x)
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w *
          P.componentAlcoveStabilizerMulEquiv b y) ↔
      x.right = y.right ∧
        b.componentAffineWeylCoxeterSystem.BruhatLE (v * x.left) (w * y.left) := by
  rw [inclusion_mul_componentAlcoveStabilizerMulEquiv,
    inclusion_mul_componentAlcoveStabilizerMulEquiv, iwahoriWeylBruhatLE_mulEquiv_iff]

/-- The Bruhat order restricts to that of the affine Weyl group. -/
@[simp]
theorem iwahoriWeylBruhatLE_inclusion_affineWeylGroup_iff (u w : P.affineWeylGroup) :
    b.IwahoriWeylBruhatLE (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup u)
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w) ↔
      b.componentAffineWeylCoxeterSystem.BruhatLE u w := by
  simpa using b.iwahoriWeylBruhatLE_inclusion_mul_mulEquiv_iff u w 1 1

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

/-- The Bruhat order is reflexive. -/
@[refl, simp]
theorem iwahoriWeylBruhatLE_refl (f : P.extendedAffineWeylGroup) : b.IwahoriWeylBruhatLE f f :=
  ⟨rfl, b.componentAffineWeylCoxeterSystem.bruhatLE_refl _⟩

/-- The Bruhat order is transitive. -/
@[trans]
theorem IwahoriWeylBruhatLE.trans {b : P.Base} {f g h : P.extendedAffineWeylGroup}
    (hfg : b.IwahoriWeylBruhatLE f g) (hgh : b.IwahoriWeylBruhatLE g h) :
    b.IwahoriWeylBruhatLE f h :=
  ⟨hfg.1.trans hgh.1, hfg.2.trans hgh.2⟩

/-- The Bruhat relation on the Iwahori–Weyl group is a partial order. It is provided as data, since
it depends on the base. -/
@[instance_reducible]
def iwahoriWeylBruhatPartialOrder : PartialOrder P.extendedAffineWeylGroup where
  le := b.IwahoriWeylBruhatLE
  le_refl := b.iwahoriWeylBruhatLE_refl
  le_trans _ _ _ := IwahoriWeylBruhatLE.trans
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
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ b.iwahoriWeylBruhatLE_refl _⟩
  have hg' := b.componentAffineWeylCoxeterSystem.length_eq_zero_iff.mp hg
  have hf := h.2
  rw [hg', CoxeterSystem.bruhatLE_one_iff] at hf
  exact (P.componentAlcoveStabilizerMulEquiv b).symm.injective
    (SemidirectProduct.ext (hf.trans hg'.symm) h.1)

/-- Elements comparable in the Bruhat order are equal if the larger one is not longer. -/
theorem IwahoriWeylBruhatLE.eq_of_length_le {b : P.Base} {f g : P.extendedAffineWeylGroup}
    (h : b.IwahoriWeylBruhatLE f g) (hl : b.iwahoriWeylLength g ≤ b.iwahoriWeylLength f) :
    f = g := by
  obtain ⟨hr, hle⟩ := (b.iwahoriWeylBruhatLE_def f g).mp h
  rw [iwahoriWeylLength_def, iwahoriWeylLength_def] at hl
  by_contra hne
  refine hl.not_gt (hle.length_lt_of_ne fun h ↦ hne ?_)
  exact (P.componentAlcoveStabilizerMulEquiv b).symm.injective (SemidirectProduct.ext h hr)

/-- The Bruhat order on the Iwahori–Weyl group is well-founded: it strictly increases the length. -/
theorem wellFoundedLT_iwahoriWeylBruhatPartialOrder :
    @WellFoundedLT _ b.iwahoriWeylBruhatPartialOrder.toLT := by
  let := b.iwahoriWeylBruhatPartialOrder
  have h : StrictMono b.iwahoriWeylLength := fun f g h ↦ by
    obtain ⟨hle, hne⟩ := (b.iwahoriWeylBruhatPartialOrder_lt_iff f g).mp h
    exact lt_of_not_ge fun hl ↦ hne (hle.eq_of_length_le hl)
  exact h.wellFoundedLT

/-- Conjugation by an element of `Ω` preserves the Bruhat order on the affine Weyl group. -/
@[simp]
theorem bruhatLE_normalizerMonoidHom_componentAlcoveStabilizer_iff
    (ω : P.componentAlcoveStabilizer b) {u w : P.affineWeylGroup} :
    b.componentAffineWeylCoxeterSystem.BruhatLE
        (P.affineWeylGroup.normalizerMonoidHom
          (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω) u)
        (P.affineWeylGroup.normalizerMonoidHom
          (Subgroup.inclusion (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω) w) ↔
      b.componentAffineWeylCoxeterSystem.BruhatLE u w :=
  CoxeterSystem.bruhatLE_apply_iff_of_length_eq _ _ _
    (b.length_normalizerMonoidHom_componentAlcoveStabilizer ω)

/-- **Inversion preserves the Bruhat order.** -/
theorem IwahoriWeylBruhatLE.inv {b : P.Base} {f g : P.extendedAffineWeylGroup}
    (h : b.IwahoriWeylBruhatLE f g) : b.IwahoriWeylBruhatLE f⁻¹ g⁻¹ := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  obtain ⟨hr, hl⟩ := (b.iwahoriWeylBruhatLE_mulEquiv_iff x y).mp h
  rw [← map_inv, ← map_inv, iwahoriWeylBruhatLE_mulEquiv_iff]
  simp only [SemidirectProduct.inv_left, SemidirectProduct.inv_right, hr, MonoidHom.comp_apply,
    bruhatLE_normalizerMonoidHom_componentAlcoveStabilizer_iff, true_and]
  exact hl.inv

/-- Two elements are comparable in the Bruhat order exactly when their inverses are. -/
@[simp]
theorem iwahoriWeylBruhatLE_inv_iff {f g : P.extendedAffineWeylGroup} :
    b.IwahoriWeylBruhatLE f⁻¹ g⁻¹ ↔ b.IwahoriWeylBruhatLE f g :=
  ⟨fun h ↦ by simpa using h.inv, .inv⟩

/-- Every element of `N ⋊ W` lies above an element of length zero, its factor in `Ω`. -/
theorem exists_length_eq_zero_and_iwahoriWeylBruhatLE (f : P.extendedAffineWeylGroup) :
    ∃ x, b.iwahoriWeylLength x = 0 ∧ b.IwahoriWeylBruhatLE x f := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  refine ⟨P.componentAlcoveStabilizerMulEquiv b (.inr x.right), ?_, ?_⟩
  · rw [iwahoriWeylLength_mulEquiv, SemidirectProduct.left_inr, CoxeterSystem.length_one]
  · rw [iwahoriWeylBruhatLE_mulEquiv_iff, SemidirectProduct.left_inr, SemidirectProduct.right_inr]
    exact ⟨rfl, b.componentAffineWeylCoxeterSystem.one_bruhatLE _⟩

/-- **Below an element one longer, the Bruhat order is multiplication by a single reflection** of
the Coxeter group `Q∨ ⋊ W`. -/
theorem iwahoriWeylBruhatLE_iff_of_length_eq_add_one {f g : P.extendedAffineWeylGroup}
    (h : b.iwahoriWeylLength g = b.iwahoriWeylLength f + 1) :
    b.IwahoriWeylBruhatLE f g ↔ ∃ t, b.componentAffineWeylCoxeterSystem.IsReflection t ∧
      (g : N ≃ᵃ[ℤ] N) = t * f := by
  obtain ⟨⟨u, ω⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨⟨v, τ⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  simp only [iwahoriWeylLength_mulEquiv] at h
  simp only [iwahoriWeylBruhatLE_mulEquiv_iff, coe_componentAlcoveStabilizerMulEquiv_apply,
    b.componentAffineWeylCoxeterSystem.bruhatLE_iff_bruhatStep_of_length_eq_add_one h,
    CoxeterSystem.bruhatStep_iff]
  constructor
  · rintro ⟨rfl, t, ht, rfl, -⟩
    exact ⟨t, ht, by simp [mul_assoc]⟩
  · rintro ⟨t, ht, hg⟩
    have : (⟨v, τ⟩ : P.affineWeylGroup ⋊[_] P.componentAlcoveStabilizer b) = ⟨t * u, ω⟩ :=
      (P.componentAlcoveStabilizerMulEquiv b).injective (Subtype.ext (by simp [hg, mul_assoc]))
    obtain ⟨hl, hr⟩ := SemidirectProduct.ext_iff.mp this
    exact ⟨hr.symm, t, ht, hl, by omega⟩

/-- The lower intervals of the Bruhat order are finite. -/
theorem finite_setOf_iwahoriWeylBruhatLE (g : P.extendedAffineWeylGroup) :
    {f | b.IwahoriWeylBruhatLE f g}.Finite := by
  refine ((b.componentAffineWeylCoxeterSystem.finite_setOf_bruhatLE
    ((P.componentAlcoveStabilizerMulEquiv b).symm g).left).image fun w ↦
      P.componentAlcoveStabilizerMulEquiv b
        ⟨w, ((P.componentAlcoveStabilizerMulEquiv b).symm g).right⟩).subset fun f hf ↦ ?_
  obtain ⟨hr, hl⟩ := (b.iwahoriWeylBruhatLE_def f g).mp hf
  refine ⟨((P.componentAlcoveStabilizerMulEquiv b).symm f).left, hl, ?_⟩
  simp only [← hr]
  exact MulEquiv.apply_symm_apply _ f

/-! ### Two-sided multiplication by simple reflections -/

/-- Multiplication on the right by a simple reflection `s` of the affine Weyl group acts on the
affine factor `w` of `w ω` as the simple reflection `ω s ω⁻¹`, which depends only on `ω` and `s`. -/
theorem exists_mulEquiv_mul_inclusion_simple_eq (ω : P.componentAlcoveStabilizer b)
    (s : b.AffineDynkinNode) :
    ∃ t, ∀ w : P.affineWeylGroup, P.componentAlcoveStabilizerMulEquiv b ⟨w, ω⟩ *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) =
      P.componentAlcoveStabilizerMulEquiv b
        ⟨w * b.componentAffineWeylCoxeterSystem.simple t, ω⟩ := by
  obtain ⟨t, ht⟩ := b.componentAffineWeylCoxeterSystem.length_eq_one_iff.mp
    ((b.length_normalizerMonoidHom_componentAlcoveStabilizer ω _).trans
      (b.componentAffineWeylCoxeterSystem.length_simple s))
  exact ⟨t, fun w ↦ Subtype.ext (by simp [← ht, mul_assoc])⟩

/-- A simple reflection `s` that shortens `f` moves it down in the Bruhat order. -/
theorem inclusion_simple_mul_iwahoriWeylBruhatLE {s : b.AffineDynkinNode}
    {f : P.extendedAffineWeylGroup}
    (h : b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s) * f) < b.iwahoriWeylLength f) :
    b.IwahoriWeylBruhatLE (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s) * f) f := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  rw [inclusion_mul_componentAlcoveStabilizerMulEquiv, iwahoriWeylLength_mulEquiv,
    iwahoriWeylLength_mulEquiv] at h
  rw [inclusion_mul_componentAlcoveStabilizerMulEquiv, iwahoriWeylBruhatLE_mulEquiv_iff]
  exact ⟨rfl, (b.componentAffineWeylCoxeterSystem.bruhatLE_refl _).simple_mul_of_isLeftDescent s h⟩

/-- A simple reflection `s` that shortens `f` from the right moves it down in the Bruhat order. -/
theorem mul_inclusion_simple_iwahoriWeylBruhatLE {s : b.AffineDynkinNode}
    {f : P.extendedAffineWeylGroup}
    (h : b.iwahoriWeylLength (f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s)) < b.iwahoriWeylLength f) :
    b.IwahoriWeylBruhatLE (f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s)) f := by
  rw [← iwahoriWeylLength_inv, ← b.iwahoriWeylLength_inv f, mul_inv_rev,
    inv_inclusion_simple] at h
  rw [← iwahoriWeylBruhatLE_inv_iff, mul_inv_rev, inv_inclusion_simple]
  exact b.inclusion_simple_mul_iwahoriWeylBruhatLE h

/-- Let `s` and `t` be simple reflections of the affine Weyl group with `ℓ(s g t) = ℓ(g)`. If
`f ≤ g`, then `f ≤ s g t`, or `s f t` is not longer than `f` and `s f t ≤ s g t`. -/
theorem IwahoriWeylBruhatLE.iwahoriWeylBruhatLE_or_mul_mul_of_length_eq {b : P.Base}
    {f g : P.extendedAffineWeylGroup} (h : b.IwahoriWeylBruhatLE f g) {s t : b.AffineDynkinNode}
    (hg : b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * g *
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t)) = b.iwahoriWeylLength g) :
    b.IwahoriWeylBruhatLE f (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * g *
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t)) ∨
      b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) * f *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple t)) ≤ b.iwahoriWeylLength f ∧
      b.IwahoriWeylBruhatLE (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) * f *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple t))
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) * g *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple t)) := by
  obtain ⟨⟨x, ω⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨⟨y, τ⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  obtain ⟨rfl, hxy⟩ := (b.iwahoriWeylBruhatLE_mulEquiv_iff _ _).mp h
  obtain ⟨m, hm⟩ := b.exists_mulEquiv_mul_inclusion_simple_eq ω t
  simp only [inclusion_mul_componentAlcoveStabilizerMulEquiv, hm, iwahoriWeylLength_mulEquiv,
    iwahoriWeylBruhatLE_mulEquiv_iff, true_and] at hg ⊢
  exact hxy.bruhatLE_or_simple_mul_mul_simple_of_length_eq hg

/-- Let `s` and `t` be simple reflections of the affine Weyl group with `ℓ(s g t) < ℓ(g)`. If
`f ≤ g`, then `f ≤ s g`, or `s f t` is not longer than `f` and `s f t ≤ s g`. -/
theorem IwahoriWeylBruhatLE.iwahoriWeylBruhatLE_or_mul_mul_of_length_lt {b : P.Base}
    {f g : P.extendedAffineWeylGroup} (h : b.IwahoriWeylBruhatLE f g) {s t : b.AffineDynkinNode}
    (hg : b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * g *
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t)) < b.iwahoriWeylLength g) :
    b.IwahoriWeylBruhatLE f (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * g) ∨
      b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) * f *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple t)) ≤ b.iwahoriWeylLength f ∧
      b.IwahoriWeylBruhatLE (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) * f *
        Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple t))
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) * g) := by
  obtain ⟨⟨x, ω⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨⟨y, τ⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  obtain ⟨rfl, hxy⟩ := (b.iwahoriWeylBruhatLE_mulEquiv_iff _ _).mp h
  obtain ⟨m, hm⟩ := b.exists_mulEquiv_mul_inclusion_simple_eq ω t
  simp only [inclusion_mul_componentAlcoveStabilizerMulEquiv, hm, iwahoriWeylLength_mulEquiv,
    iwahoriWeylBruhatLE_mulEquiv_iff, true_and] at hg ⊢
  exact hxy.bruhatLE_or_simple_mul_mul_simple_of_length_lt hg

/-- **The lifting property.** If the simple reflection `s` of the affine Weyl group lengthens `g`,
then the elements below `s g` are those `f` for which `f` or `s f` lies below `g`. -/
theorem iwahoriWeylBruhatLE_inclusion_simple_mul_iff {s : b.AffineDynkinNode}
    {f g : P.extendedAffineWeylGroup}
    (hg : b.iwahoriWeylLength g < b.iwahoriWeylLength
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * g)) :
    b.IwahoriWeylBruhatLE f (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * g) ↔
      b.IwahoriWeylBruhatLE f g ∨ b.IwahoriWeylBruhatLE
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) * f) g := by
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  simp only [inclusion_mul_componentAlcoveStabilizerMulEquiv, iwahoriWeylLength_mulEquiv,
    iwahoriWeylBruhatLE_mulEquiv_iff, ← and_or_left] at hg ⊢
  exact and_congr_right fun _ ↦ CoxeterSystem.bruhatLE_simple_mul_iff hg.not_gt

/-- Left multiplication by an element of length zero preserves the Bruhat order. -/
theorem iwahoriWeylBruhatLE_mul_left_iff_of_length_eq_zero {t : P.extendedAffineWeylGroup}
    (ht : b.iwahoriWeylLength t = 0) {f g : P.extendedAffineWeylGroup} :
    b.IwahoriWeylBruhatLE (t * f) (t * g) ↔ b.IwahoriWeylBruhatLE f g := by
  obtain ⟨⟨w, ω⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective t
  obtain ⟨x, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective g
  rw [iwahoriWeylLength_mulEquiv, CoxeterSystem.length_eq_zero_iff] at ht
  subst ht
  rw [← map_mul, ← map_mul, iwahoriWeylBruhatLE_mulEquiv_iff, iwahoriWeylBruhatLE_mulEquiv_iff]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, one_mul, mul_right_inj,
    MonoidHom.comp_apply, bruhatLE_normalizerMonoidHom_componentAlcoveStabilizer_iff]

/-- Right multiplication by an element of length zero preserves the Bruhat order. -/
theorem iwahoriWeylBruhatLE_mul_right_iff_of_length_eq_zero {t : P.extendedAffineWeylGroup}
    (ht : b.iwahoriWeylLength t = 0) {f g : P.extendedAffineWeylGroup} :
    b.IwahoriWeylBruhatLE (f * t) (g * t) ↔ b.IwahoriWeylBruhatLE f g := by
  rw [← iwahoriWeylBruhatLE_inv_iff, mul_inv_rev, mul_inv_rev,
    iwahoriWeylBruhatLE_mul_left_iff_of_length_eq_zero _ (by rwa [iwahoriWeylLength_inv]),
    iwahoriWeylBruhatLE_inv_iff]

end RootPairing.Base
