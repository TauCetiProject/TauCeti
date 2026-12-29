/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Length
public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import Mathlib.Analysis.Convex.Hull
import TauCeti.GroupTheory.Coxeter.DemazureProduct
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Descent
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.ConvexHull
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Dominance

/-!
# Bruhat order on extended affine Weyl groups

The Bruhat order compares `wω` and `vτ` precisely when `ω = τ` and `w ≤ v` in the affine Coxeter
system. Thus each component is a copy of the affine Bruhat order. Distinct elements of the
fundamental alcove stabilizer are incomparable. The order for every intermediate lattice is the
restriction of the extended affine order, compatibly with its own semidirect decomposition.

The partial orders are provided as data, as for `CoxeterSystem.bruhatPartialOrder`: the choice of
base determines the order.

The lifting property of the affine simple reflections and the monotonicity of length-additive
products carry over from the affine Coxeter system. The order bounds translation parts: if `f ≤ g`,
the vector `f 0` lies in the convex hull of the Weyl orbit of `g 0`. For this it suffices to compare
`g` with a shorter element `f = s g`, where `s` is the reflection in an affine root hyperplane `H`.
As `f` is shorter, `H` separates the fundamental alcove `A` from `g(A)` and not from `f(A)`. So `0`
and `f 0` lie on the same closed side of `H`, whence `f 0` lies on the segment from `g 0` to its
image under the linear part of `s`.

## Main results

* `RootPairing.Base.ExtendedAffineBruhatLE.inv`,
  `RootPairing.Base.extendedAffineBruhatLE_conjExtendedAffineWeylGroup_iff`: inversion and
  conjugation by a based automorphism preserve the order.
* `RootPairing.Base.ExtendedAffineBruhatLE.mul_of_length_mul`: **products are monotone where
  lengths add.**
* `RootPairing.Base.ExtendedAffineBruhatLE.extendedAffineBruhatLE_extendedAffineSimple_mul`,
  `RootPairing.Base.ExtendedAffineBruhatLE.extendedAffineSimple_mul_extendedAffineSimple_mul`,
  `RootPairing.Base.ExtendedAffineBruhatLE.extendedAffineSimple_mul` and their right-hand
  counterparts: the lifting property along an affine simple reflection.
* `RootPairing.Base.ExtendedAffineBruhatLE.extendedAffineBruhatLE_or_mul_mul_of_length_eq` and
  `RootPairing.Base.ExtendedAffineBruhatLE.extendedAffineBruhatLE_or_mul_mul_of_length_lt`:
  if `v ≤ w` and `s`, `t` are affine simple reflections, one of `v` and `s v t` lies below `s w t`
  when this has the length of `w`, and below `s w` when `s w t` is shorter than `w`.
* `RootPairing.Base.ExtendedAffineBruhatLE.apply_zero_mem_convexHull_orbit`: **if `f ≤ g`, then
  `f 0` lies in the convex hull of the Weyl orbit of `g 0`.**

## References

* G. Pappas and M. Rapoport, *Twisted loop groups and their affine flag varieties*, §8.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, §§2.1–2.2.
-/

public section

namespace RootPairing.Base

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [Nonempty ι] [DecidableEq ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Archimedean R] (b : P.Base)

/-- Bruhat order on the extended affine Weyl group: equal alcove-stabilizer factors and
Bruhat-comparable affine factors in the semidirect decomposition. -/
def ExtendedAffineBruhatLE (f g : P.extendedAffineWeylGroup) : Prop :=
  ((P.extendedAffineWeylGroupMulEquiv b).symm f).right =
      ((P.extendedAffineWeylGroupMulEquiv b).symm g).right ∧
    b.affineWeylCoxeterSystem.BruhatLE
      ((P.extendedAffineWeylGroupMulEquiv b).symm f).left
      ((P.extendedAffineWeylGroupMulEquiv b).symm g).left

/-- The affine and stabilizer components characterize extended affine Bruhat order. -/
theorem extendedAffineBruhatLE_def (f g : P.extendedAffineWeylGroup) :
    b.ExtendedAffineBruhatLE f g ↔
      ((P.extendedAffineWeylGroupMulEquiv b).symm f).right =
          ((P.extendedAffineWeylGroupMulEquiv b).symm g).right ∧
        b.affineWeylCoxeterSystem.BruhatLE
          ((P.extendedAffineWeylGroupMulEquiv b).symm f).left
          ((P.extendedAffineWeylGroupMulEquiv b).symm g).left :=
  Iff.rfl

/-- The defining comparison `wω ≤ vτ ↔ ω = τ ∧ w ≤ v`. -/
@[simp]
theorem extendedAffineBruhatLE_mulEquiv_iff
    (x y : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (fundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.fundamentalAlcoveStabilizer b) :
    b.ExtendedAffineBruhatLE (P.extendedAffineWeylGroupMulEquiv b x)
        (P.extendedAffineWeylGroupMulEquiv b y) ↔
      x.right = y.right ∧ b.affineWeylCoxeterSystem.BruhatLE x.left y.left := by
  simp [ExtendedAffineBruhatLE]

/-- Left multiplication by elements of the affine Weyl group does not change the alcove-stabilizer
factors: `v(wω) ≤ v'(w'ω')` exactly when `ω = ω'` and `vw ≤ v'w'`. -/
@[simp]
theorem extendedAffineBruhatLE_inclusion_mul_mulEquiv_iff (v w : P.affineWeylGroup)
    (x y : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (fundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.fundamentalAlcoveStabilizer b) :
    b.ExtendedAffineBruhatLE
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup v *
          P.extendedAffineWeylGroupMulEquiv b x)
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w *
          P.extendedAffineWeylGroupMulEquiv b y) ↔
      x.right = y.right ∧ b.affineWeylCoxeterSystem.BruhatLE (v * x.left) (w * y.left) := by
  simp only [inclusion_affineWeylGroup_eq_mulEquiv_inl b, ← map_mul,
    extendedAffineBruhatLE_mulEquiv_iff]
  simp

/-- Extended affine Bruhat order restricts to Coxeter Bruhat order on the affine subgroup. -/
@[simp]
theorem extendedAffineBruhatLE_inclusion_affineWeylGroup_iff (u w : P.affineWeylGroup) :
    b.ExtendedAffineBruhatLE
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup u)
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w) ↔
      b.affineWeylCoxeterSystem.BruhatLE u w := by
  simp only [inclusion_affineWeylGroup_eq_mulEquiv_inl b, extendedAffineBruhatLE_mulEquiv_iff,
    SemidirectProduct.right_inl, SemidirectProduct.left_inl, true_and]

/-- The extended affine Bruhat relation is reflexive. -/
@[refl]
theorem extendedAffineBruhatLE_refl (f : P.extendedAffineWeylGroup) :
    b.ExtendedAffineBruhatLE f f :=
  ⟨rfl, b.affineWeylCoxeterSystem.bruhatLE_refl _⟩

/-- The extended affine Bruhat relation is transitive. -/
@[trans]
theorem ExtendedAffineBruhatLE.trans {b : P.Base} {f g h : P.extendedAffineWeylGroup}
    (hfg : b.ExtendedAffineBruhatLE f g) (hgh : b.ExtendedAffineBruhatLE g h) :
    b.ExtendedAffineBruhatLE f h :=
  ⟨hfg.1.trans hgh.1, hfg.2.trans hgh.2⟩

/-- The extended affine Bruhat relation is a partial order. -/
@[instance_reducible]
def extendedAffineBruhatPartialOrder : PartialOrder P.extendedAffineWeylGroup where
  le := b.ExtendedAffineBruhatLE
  le_refl := b.extendedAffineBruhatLE_refl
  le_trans _ _ _ := ExtendedAffineBruhatLE.trans
  le_antisymm f g hfg hgf := (P.extendedAffineWeylGroupMulEquiv b).symm.injective
    (SemidirectProduct.ext (hfg.2.antisymm hgf.2) hfg.1)

/-- The order relation of `extendedAffineBruhatPartialOrder` is `ExtendedAffineBruhatLE`. -/
@[simp]
theorem extendedAffineBruhatPartialOrder_le_iff (f g : P.extendedAffineWeylGroup) :
    @LE.le _ b.extendedAffineBruhatPartialOrder.toLE f g ↔ b.ExtendedAffineBruhatLE f g :=
  Iff.rfl

/-- Strict extended affine Bruhat order is Bruhat comparison between distinct elements. -/
@[simp]
theorem extendedAffineBruhatPartialOrder_lt_iff (f g : P.extendedAffineWeylGroup) :
    @LT.lt _ b.extendedAffineBruhatPartialOrder.toLT f g ↔
      b.ExtendedAffineBruhatLE f g ∧ f ≠ g :=
  @lt_iff_le_and_ne _ b.extendedAffineBruhatPartialOrder f g

/-- Extended affine length is monotone in Bruhat order. -/
theorem ExtendedAffineBruhatLE.length_le {f g : P.extendedAffineWeylGroup}
    (h : b.ExtendedAffineBruhatLE f g) : b.extendedAffineLength f ≤ b.extendedAffineLength g := by
  simpa only [extendedAffineLength_def] using h.2.length_le

/-- Elements comparable in the extended affine Bruhat order are equal if the larger one is not
longer. -/
theorem ExtendedAffineBruhatLE.eq_of_length_le {b : P.Base} {f g : P.extendedAffineWeylGroup}
    (h : b.ExtendedAffineBruhatLE f g) (hl : b.extendedAffineLength g ≤ b.extendedAffineLength f) :
    f = g := by
  rw [extendedAffineLength_def, extendedAffineLength_def] at hl
  exact (P.extendedAffineWeylGroupMulEquiv b).symm.injective
    (SemidirectProduct.ext (h.2.eq_of_length_le hl) h.1)

/-- Every length-zero element is minimal in the extended affine Bruhat order. -/
theorem extendedAffineBruhatLE_iff_eq_of_length_eq_zero {f g : P.extendedAffineWeylGroup}
    (hg : b.extendedAffineLength g = 0) : b.ExtendedAffineBruhatLE f g ↔ f = g := by
  rw [extendedAffineLength_def] at hg
  have hg' := b.affineWeylCoxeterSystem.length_eq_zero_iff.mp hg
  constructor
  · intro h
    apply (P.extendedAffineWeylGroupMulEquiv b).symm.injective
    refine SemidirectProduct.ext ?_ h.1
    have hf := h.2
    rw [hg', b.affineWeylCoxeterSystem.bruhatLE_one_iff] at hf
    exact hf.trans hg'.symm
  · rintro rfl
    exact b.extendedAffineBruhatPartialOrder.le_refl _

/-- An element lies below an alcove stabilizer exactly when it equals that stabilizer.
In particular, distinct stabilizers are incomparable. -/
@[simp]
theorem extendedAffineBruhatLE_inclusion_fundamentalAlcoveStabilizer_iff
    (f : P.extendedAffineWeylGroup)
    (ω : P.fundamentalAlcoveStabilizer b) :
    b.ExtendedAffineBruhatLE f (Subgroup.inclusion
      (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b) ω) ↔
      f = Subgroup.inclusion (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b) ω :=
  b.extendedAffineBruhatLE_iff_eq_of_length_eq_zero
    (b.extendedAffineLength_inclusion_fundamentalAlcoveStabilizer ω)

/-! ### Inversion, products and based automorphisms -/

omit [Archimedean R] in
/-- Conjugation by an alcove stabilizer preserves the Bruhat order on the affine Weyl group. -/
@[simp]
theorem bruhatLE_normalizerMonoidHom_fundamentalAlcoveStabilizer_iff
    (ω : P.fundamentalAlcoveStabilizer b) {u w : P.affineWeylGroup} :
    b.affineWeylCoxeterSystem.BruhatLE
        (P.affineWeylGroup.normalizerMonoidHom
          (Subgroup.inclusion (fundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω) u)
        (P.affineWeylGroup.normalizerMonoidHom
          (Subgroup.inclusion (fundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω) w) ↔
      b.affineWeylCoxeterSystem.BruhatLE u w :=
  CoxeterSystem.bruhatLE_apply_iff_of_length_eq _ _ _ (b.affineWeylCoxeterSystem_length_conj ω)

/-- **Inversion preserves the extended affine Bruhat order.** -/
theorem ExtendedAffineBruhatLE.inv {b : P.Base} {f g : P.extendedAffineWeylGroup}
    (h : b.ExtendedAffineBruhatLE f g) : b.ExtendedAffineBruhatLE f⁻¹ g⁻¹ := by
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective g
  obtain ⟨hr, hl⟩ := (b.extendedAffineBruhatLE_mulEquiv_iff x y).mp h
  rw [← map_inv, ← map_inv, extendedAffineBruhatLE_mulEquiv_iff]
  simp only [SemidirectProduct.inv_left, SemidirectProduct.inv_right, hr, MonoidHom.comp_apply,
    bruhatLE_normalizerMonoidHom_fundamentalAlcoveStabilizer_iff, true_and]
  exact hl.inv

/-- Two elements are comparable in the extended affine Bruhat order exactly when their inverses
are. -/
@[simp]
theorem extendedAffineBruhatLE_inv_iff {f g : P.extendedAffineWeylGroup} :
    b.ExtendedAffineBruhatLE f⁻¹ g⁻¹ ↔ b.ExtendedAffineBruhatLE f g :=
  ⟨fun h ↦ by simpa using h.inv, .inv⟩

/-- **Where lengths add, the product is monotone for the extended affine Bruhat order**: if
`f ≤ f'`, `g ≤ g'` and `ℓ(f' g') = ℓ(f') + ℓ(g')`, then `f g ≤ f' g'`. -/
theorem ExtendedAffineBruhatLE.mul_of_length_mul {b : P.Base}
    {f f' g g' : P.extendedAffineWeylGroup} (hf : b.ExtendedAffineBruhatLE f f')
    (hg : b.ExtendedAffineBruhatLE g g')
    (h : b.extendedAffineLength (f' * g') = b.extendedAffineLength f' + b.extendedAffineLength g') :
    b.ExtendedAffineBruhatLE (f * g) (f' * g') := by
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  obtain ⟨x', rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f'
  obtain ⟨y, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective g
  obtain ⟨y', rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective g'
  rw [extendedAffineBruhatLE_mulEquiv_iff] at hf hg
  rw [← map_mul] at h ⊢
  rw [← map_mul, extendedAffineBruhatLE_mulEquiv_iff]
  simp only [extendedAffineLength_mulEquiv, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    MonoidHom.comp_apply] at h ⊢
  refine ⟨by rw [hf.1, hg.1], ?_⟩
  rw [hf.1]
  refine CoxeterSystem.mul_bruhatLE_mul_of_length_mul _ hf.2 ?_ (by
    rw [h, affineWeylCoxeterSystem_length_conj])
  exact (b.bruhatLE_normalizerMonoidHom_fundamentalAlcoveStabilizer_iff _).mpr hg.2

/-- **Conjugation by a based automorphism preserves the extended affine Bruhat order.** -/
@[simp]
theorem extendedAffineBruhatLE_conjExtendedAffineWeylGroup_iff {δ : P.Aut} (hδ : δ ∈ b.basedAut)
    {f g : P.extendedAffineWeylGroup} :
    b.ExtendedAffineBruhatLE
        (P.conjExtendedAffineWeylGroup δ f) (P.conjExtendedAffineWeylGroup δ g) ↔
      b.ExtendedAffineBruhatLE f g := by
  -- `δ` acts on the affine Weyl group and on the alcove stabilizer by conjugation.
  let φ : MulAut P.affineWeylGroup := P.affineWeylGroup.normalizerMonoidHom
    ⟨P.coweightAffineHom δ, P.range_coweightAffineHom_le_normalizer_affineWeylGroup ⟨δ, rfl⟩⟩
  have hφ (w : P.affineWeylGroup) :
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup (φ w) =
        P.conjExtendedAffineWeylGroup δ
          (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w) :=
    Subtype.ext <| by simp [φ]
  have hlen (w : P.affineWeylGroup) :
      b.affineWeylCoxeterSystem.length (φ w) = b.affineWeylCoxeterSystem.length w := by
    rw [← extendedAffineLength_inclusion_affineWeylGroup, hφ,
      b.extendedAffineLength_conjExtendedAffineWeylGroup hδ,
      extendedAffineLength_inclusion_affineWeylGroup]
  have hconj (x) : P.conjExtendedAffineWeylGroup δ (P.extendedAffineWeylGroupMulEquiv b x) =
      P.extendedAffineWeylGroupMulEquiv b
        ⟨φ x.left, b.conjFundamentalAlcoveStabilizer ⟨δ, hδ⟩ x.right⟩ :=
    Subtype.ext <| by simp [φ, mul_assoc]
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective g
  rw [hconj, hconj, extendedAffineBruhatLE_mulEquiv_iff, extendedAffineBruhatLE_mulEquiv_iff,
    EmbeddingLike.apply_eq_iff_eq, CoxeterSystem.bruhatLE_apply_iff_of_length_eq _ _ φ hlen]

/-! ### Lifting along an affine simple reflection -/

section Simple

variable {b} {f g : P.extendedAffineWeylGroup} {k : Option b.support}

/-- **Lifting, for a reflection that lengthens the lower element**: if `f ≤ g` and `sₖ f` is not
shorter than `f`, then `f ≤ sₖ g`. -/
theorem ExtendedAffineBruhatLE.extendedAffineBruhatLE_extendedAffineSimple_mul
    (h : b.ExtendedAffineBruhatLE f g)
    (hf : b.extendedAffineLength f ≤ b.extendedAffineLength (b.extendedAffineSimple k * f)) :
    b.ExtendedAffineBruhatLE f (b.extendedAffineSimple k * g) := by
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective g
  rw [← not_lt, ← isLeftDescent_left_iff, MulEquiv.symm_apply_apply] at hf
  rw [extendedAffineBruhatLE_mulEquiv_iff] at h
  have := (b.extendedAffineBruhatLE_inclusion_mul_mulEquiv_iff 1 _ x y).mpr
    ⟨h.1, by simpa using h.2.bruhatLE_simple_mul hf⟩
  simpa [extendedAffineSimple_def] using this

/-- **Lifting, for a reflection that shortens the lower element**: if `f ≤ g` and `sₖ f` is shorter
than `f`, then `sₖ f ≤ sₖ g`. -/
theorem ExtendedAffineBruhatLE.extendedAffineSimple_mul_extendedAffineSimple_mul
    (h : b.ExtendedAffineBruhatLE f g)
    (hf : b.extendedAffineLength (b.extendedAffineSimple k * f) < b.extendedAffineLength f) :
    b.ExtendedAffineBruhatLE (b.extendedAffineSimple k * f) (b.extendedAffineSimple k * g) := by
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective g
  rw [← isLeftDescent_left_iff, MulEquiv.symm_apply_apply] at hf
  rw [extendedAffineBruhatLE_mulEquiv_iff] at h
  rw [extendedAffineSimple_def, extendedAffineBruhatLE_inclusion_mul_mulEquiv_iff]
  exact ⟨h.1, h.2.simple_mul_simple_mul_of_isLeftDescent hf⟩

/-- **Lifting, for a reflection that shortens the upper element**: if `f ≤ g` and `sₖ g` is shorter
than `g`, then `sₖ f ≤ g`. -/
theorem ExtendedAffineBruhatLE.extendedAffineSimple_mul (h : b.ExtendedAffineBruhatLE f g)
    (hg : b.extendedAffineLength (b.extendedAffineSimple k * g) < b.extendedAffineLength g) :
    b.ExtendedAffineBruhatLE (b.extendedAffineSimple k * f) g := by
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective g
  rw [← isLeftDescent_left_iff, MulEquiv.symm_apply_apply] at hg
  rw [extendedAffineBruhatLE_mulEquiv_iff] at h
  have := (b.extendedAffineBruhatLE_inclusion_mul_mulEquiv_iff _ 1 x y).mpr
    ⟨h.1, by simpa using h.2.simple_mul_of_isLeftDescent k hg⟩
  simpa [extendedAffineSimple_def] using this

/-- **Lifting on the right, for a reflection that lengthens the lower element**: if `f ≤ g` and
`f sₖ` is not shorter than `f`, then `f ≤ g sₖ`. -/
theorem ExtendedAffineBruhatLE.extendedAffineBruhatLE_mul_extendedAffineSimple
    (h : b.ExtendedAffineBruhatLE f g)
    (hf : b.extendedAffineLength f ≤ b.extendedAffineLength (f * b.extendedAffineSimple k)) :
    b.ExtendedAffineBruhatLE f (g * b.extendedAffineSimple k) := by
  rw [← b.extendedAffineLength_inv f, ← b.extendedAffineLength_inv (f * _), mul_inv_rev,
    inv_extendedAffineSimple] at hf
  simpa using (h.inv.extendedAffineBruhatLE_extendedAffineSimple_mul hf).inv

/-- **Lifting on the right, for a reflection that shortens the lower element**: if `f ≤ g` and
`f sₖ` is shorter than `f`, then `f sₖ ≤ g sₖ`. -/
theorem ExtendedAffineBruhatLE.mul_extendedAffineSimple_mul_extendedAffineSimple
    (h : b.ExtendedAffineBruhatLE f g)
    (hf : b.extendedAffineLength (f * b.extendedAffineSimple k) < b.extendedAffineLength f) :
    b.ExtendedAffineBruhatLE (f * b.extendedAffineSimple k) (g * b.extendedAffineSimple k) := by
  rw [← b.extendedAffineLength_inv f, ← b.extendedAffineLength_inv (f * _), mul_inv_rev,
    inv_extendedAffineSimple] at hf
  simpa using (h.inv.extendedAffineSimple_mul_extendedAffineSimple_mul hf).inv

/-- **Lifting on the right, for a reflection that shortens the upper element**: if `f ≤ g` and
`g sₖ` is shorter than `g`, then `f sₖ ≤ g`. -/
theorem ExtendedAffineBruhatLE.mul_extendedAffineSimple (h : b.ExtendedAffineBruhatLE f g)
    (hg : b.extendedAffineLength (g * b.extendedAffineSimple k) < b.extendedAffineLength g) :
    b.ExtendedAffineBruhatLE (f * b.extendedAffineSimple k) g := by
  rw [← b.extendedAffineLength_inv g, ← b.extendedAffineLength_inv (g * _), mul_inv_rev,
    inv_extendedAffineSimple] at hg
  simpa using (h.inv.extendedAffineSimple_mul hg).inv

/-! ### Two-sided multiplication by affine simple reflections -/

variable {v w w' : P.extendedAffineWeylGroup} {l : Option b.support}

/-- Let `s` and `t` be affine simple reflections, and let `a t ≤ w'` for all `a ≤ s w`. If `v ≤ w`,
then `v ≤ w'`, or `s v t` is not longer than `v` and `s v t ≤ w'`. -/
private lemma extendedAffineBruhatLE_or_simple_mul_mul_simple
    (ht : ∀ a, b.ExtendedAffineBruhatLE a (b.extendedAffineSimple k * w) →
      b.ExtendedAffineBruhatLE (a * b.extendedAffineSimple l) w')
    (h : b.ExtendedAffineBruhatLE v w) :
    b.ExtendedAffineBruhatLE v w' ∨
      b.extendedAffineLength (b.extendedAffineSimple k * v * b.extendedAffineSimple l) ≤
        b.extendedAffineLength v ∧
      b.ExtendedAffineBruhatLE (b.extendedAffineSimple k * v * b.extendedAffineSimple l) w' := by
  -- The hypothesis for `a = s w` or for `a = s w t` gives `s w ≤ w'`.
  have hsw : b.ExtendedAffineBruhatLE (b.extendedAffineSimple k * w) w' := by
    have hr := b.extendedAffineBruhatLE_refl (b.extendedAffineSimple k * w)
    rcases lt_or_ge
      (b.extendedAffineLength (b.extendedAffineSimple k * w * b.extendedAffineSimple l))
      (b.extendedAffineLength (b.extendedAffineSimple k * w)) with hlt | hle
    · simpa only [mul_assoc, extendedAffineSimple_mul_self, mul_one] using
        ht _ (hr.mul_extendedAffineSimple hlt)
    · exact (hr.extendedAffineBruhatLE_mul_extendedAffineSimple hle).trans (ht _ hr)
  by_cases hv : b.extendedAffineLength (b.extendedAffineSimple k * v) < b.extendedAffineLength v
  · refine .inr ⟨?_, ht _ (h.extendedAffineSimple_mul_extendedAffineSimple_mul hv)⟩
    have := b.extendedAffineLength_mul_extendedAffineSimple (b.extendedAffineSimple k * v) l
    omega
  · exact .inl ((h.extendedAffineBruhatLE_extendedAffineSimple_mul (not_lt.mp hv)).trans hsw)

/-- Let `s` and `t` be affine simple reflections with `ℓ(s w t) = ℓ(w)`. If `v ≤ w`, then
`v ≤ s w t`, or `s v t` is not longer than `v` and `s v t ≤ s w t`. -/
theorem ExtendedAffineBruhatLE.extendedAffineBruhatLE_or_mul_mul_of_length_eq
    (h : b.ExtendedAffineBruhatLE v w)
    (hw : b.extendedAffineLength (b.extendedAffineSimple k * w * b.extendedAffineSimple l) =
      b.extendedAffineLength w) :
    b.ExtendedAffineBruhatLE v (b.extendedAffineSimple k * w * b.extendedAffineSimple l) ∨
      b.extendedAffineLength (b.extendedAffineSimple k * v * b.extendedAffineSimple l) ≤
        b.extendedAffineLength v ∧
      b.ExtendedAffineBruhatLE (b.extendedAffineSimple k * v * b.extendedAffineSimple l)
        (b.extendedAffineSimple k * w * b.extendedAffineSimple l) := by
  have hsw := b.extendedAffineLength_extendedAffineSimple_mul w k
  have hwt := b.extendedAffineLength_mul_extendedAffineSimple w l
  rcases hsw with hsw | hsw
  · rcases hwt with hwt | hwt
    · -- Both `s` and `t` lengthen `w`, so `s w t = w`.
      have hswt := (b.extendedAffineBruhatLE_refl
        (b.extendedAffineSimple k * w)).mul_extendedAffineSimple (k := l) (by omega)
      have hle := hswt.extendedAffineBruhatLE_extendedAffineSimple_mul (k := k) (by
        rw [mul_assoc _ w] at hw ⊢
        rw [b.extendedAffineSimple_mul_extendedAffineSimple_cancel_left]
        omega)
      rw [b.extendedAffineSimple_mul_extendedAffineSimple_cancel_left] at hle
      exact .inl (by rwa [hle.eq_of_length_le hw.ge])
    · -- `t` shortens `w`, and `s` lengthens `w t`.
      rw [mul_assoc _ w] at hw ⊢
      by_cases hv : b.extendedAffineLength (v * b.extendedAffineSimple l) < b.extendedAffineLength v
      · have := b.extendedAffineLength_extendedAffineSimple_mul (v * b.extendedAffineSimple l) k
        rw [mul_assoc _ v]
        exact .inr ⟨by omega, (b.extendedAffineBruhatLE_refl _).mul_of_length_mul
          (h.mul_extendedAffineSimple_mul_extendedAffineSimple hv)
          (by rw [extendedAffineLength_extendedAffineSimple]; omega)⟩
      · exact .inl ((h.extendedAffineBruhatLE_mul_extendedAffineSimple (not_lt.mp hv)).trans
          ((b.extendedAffineBruhatLE_refl _).extendedAffineBruhatLE_extendedAffineSimple_mul
            (by omega)))
  · -- `s` shortens `w`, and `t` lengthens `s w`.
    exact extendedAffineBruhatLE_or_simple_mul_mul_simple
      (fun a ha ↦ ha.mul_of_length_mul (b.extendedAffineBruhatLE_refl _)
        (by rw [extendedAffineLength_extendedAffineSimple]; omega)) h

/-- Let `s` and `t` be affine simple reflections with `ℓ(s w t) < ℓ(w)`. If `v ≤ w`, then
`v ≤ s w`, or `s v t` is not longer than `v` and `s v t ≤ s w`. -/
theorem ExtendedAffineBruhatLE.extendedAffineBruhatLE_or_mul_mul_of_length_lt
    (h : b.ExtendedAffineBruhatLE v w)
    (hw : b.extendedAffineLength (b.extendedAffineSimple k * w * b.extendedAffineSimple l) <
      b.extendedAffineLength w) :
    b.ExtendedAffineBruhatLE v (b.extendedAffineSimple k * w) ∨
      b.extendedAffineLength (b.extendedAffineSimple k * v * b.extendedAffineSimple l) ≤
        b.extendedAffineLength v ∧
      b.ExtendedAffineBruhatLE (b.extendedAffineSimple k * v * b.extendedAffineSimple l)
        (b.extendedAffineSimple k * w) := by
  have hsw := b.extendedAffineLength_extendedAffineSimple_mul w k
  have hswt := b.extendedAffineLength_mul_extendedAffineSimple (b.extendedAffineSimple k * w) l
  exact extendedAffineBruhatLE_or_simple_mul_mul_simple
    (fun a ha ↦ ha.mul_extendedAffineSimple (by omega)) h

end Simple

/-! ### Translation parts -/

/-- If `f = s_{αᵢ,k} g` is shorter than `g`, for an affine reflection `s_{αᵢ,k}`, then `f 0` lies in
the convex hull of the Weyl orbit of `g 0`. -/
theorem apply_zero_mem_convexHull_orbit_of_eq_affineCoreflection_mul
    {f g : P.extendedAffineWeylGroup} {i : ι} {k : ℤ}
    (hf : (f : N ≃ᵃ[R] N) = P.affineCoreflection i k * g)
    (hl : b.extendedAffineLength f < b.extendedAffineLength g) :
    f.val 0 ∈ convexHull R (MulAction.orbit P.flip.weylGroup (g.val 0)) := by
  obtain ⟨x, hx⟩ := fundamentalAlcove_nonempty b
  -- Replacing `αᵢ` by `-αᵢ` we may assume that the affine root `αᵢ - k` is positive on the alcove.
  wlog hik : (k : R) < P.root' i x generalizing i k
  · refine this (i := P.reflectionPerm i i) (k := -k) ?_ ?_
    · rw [hf]
      congr 1
      ext y
      simp only [affineCoreflection_apply_eq_sub, Int.cast_neg, root'_reflectionPerm_self,
        LinearMap.neg_apply, coroot_reflectionPerm, coreflection_apply_self]
      module
    · have := (not_lt.mp hik).lt_of_ne (root'_ne_intCast_of_mem_fundamentalAlcove hx i k)
      simpa using this
  have hfg : (g : N ≃ᵃ[R] N) = P.affineCoreflection i k * f := by
    rw [hf, ← mul_assoc]
    ext y
    simp
  have hperm := P.exists_root'_apply_eq_add_intCast_of_mem_extendedAffineWeylGroup f.property
  -- It is positive on the image of the alcove under `f`, as otherwise `g` would be shorter.
  have hfx : (k : R) < P.root' i (f.val x) := by
    by_contra! hle
    refine hl.not_ge ?_
    rw [b.extendedAffineLength_eq_ncard f hx, b.extendedAffineLength_eq_ncard g hx, hfg]
    refine (P.ncard_separatingAffineRoots_affineCoreflection_lt
      (P.mem_separatingAffineRoots.mpr ⟨hik, hle.lt_of_ne ?_⟩)
      (finite_separatingAffineRoots (fun _ ↦ exists_int_gt _) fun _ ↦ exists_int_lt _)).le
    exact P.root'_apply_ne_intCast_of_exists_root'_apply_eq_add_intCast hperm
      (root'_ne_intCast_of_mem_fundamentalAlcove hx) i k
  -- So it is nonnegative at the points `0` and `f 0` in the closures of these alcoves.
  have hx' := fundamentalAlcove_subset_closedFundamentalAlcove P b hx
  have h0 : (k : R) ≤ 0 := by
    simpa using b.intCast_le_root'_apply_of_exists_root'_apply_eq_add_intCast
      (f := id) (fun j ↦ ⟨j, 0, by simp⟩) hx' zero_mem_closedFundamentalAlcove hik
  have hf0 := b.intCast_le_root'_apply_of_exists_root'_apply_eq_add_intCast hperm hx'
    zero_mem_closedFundamentalAlcove hfx
  have hg0 : g.val 0 = f.val 0 - (P.root' i (f.val 0) - k) • P.coroot i := by
    rw [hfg, AffineEquiv.coe_mul, Function.comp_apply, affineCoreflection_apply_eq_sub]
  have hroot : P.root' i (g.val 0) = 2 * k - P.root' i (f.val 0) := by
    rw [hfg, AffineEquiv.coe_mul, Function.comp_apply, root'_affineCoreflection_self]
  have key := P.flip.sub_smul_root_mem_convexHull_orbit_weylGroup (x := g.val 0) (i := i)
    (c := k - P.root' i (f.val 0)) (by
      rw [flip_coroot', hroot, Set.uIcc_of_ge (by linarith)]
      exact ⟨by linarith, by linarith⟩)
  convert key using 1
  rw [hg0, flip_root]
  module

/-- **The translation parts of Bruhat comparable elements**: if `f ≤ g`, then `f 0` lies in the
convex hull of the Weyl orbit of `g 0`. In other words the dominant element of the Weyl orbit of
`f 0` lies below that of `g 0` in cone dominance. -/
theorem ExtendedAffineBruhatLE.apply_zero_mem_convexHull_orbit {b : P.Base}
    {f g : P.extendedAffineWeylGroup} (h : b.ExtendedAffineBruhatLE f g) :
    f.val 0 ∈ convexHull R (MulAction.orbit P.flip.weylGroup (g.val 0)) := by
  obtain ⟨⟨u, ω⟩, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  obtain ⟨⟨w, ω'⟩, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective g
  obtain ⟨hω, hl⟩ := (b.extendedAffineBruhatLE_mulEquiv_iff _ _).mp h
  obtain rfl : ω = ω' := hω
  replace hl : b.affineWeylCoxeterSystem.BruhatLE u w := hl
  rw [CoxeterSystem.bruhatLE_iff_reflTransGen] at hl
  clear h
  induction hl with
  | refl => exact subset_convexHull _ _ (MulAction.mem_orbit_self _)
  | @tail v w _ hvw ih =>
    obtain ⟨t, ht, rfl, hlt⟩ := (CoxeterSystem.bruhatStep_iff _).mp hvw
    obtain ⟨i, k, hik⟩ := b.exists_affineCoreflection_of_affineWeylCoxeterSystem_isReflection ht
    rw [← weylOrbitLE_mk_iff] at ih ⊢
    refine weylOrbitLE_trans ih (weylOrbitLE_mk_iff.mpr
      (b.apply_zero_mem_convexHull_orbit_of_eq_affineCoreflection_mul (i := i) (k := k) ?_
        (by simpa only [extendedAffineLength_mulEquiv])))
    have htt : (t : N ≃ᵃ[R] N) * t = 1 := by rw [← Subgroup.coe_mul, ht.mul_self, Subgroup.coe_one]
    simp only [← hik, coe_extendedAffineWeylGroupMulEquiv_apply, Subgroup.coe_mul, ← mul_assoc, htt,
      one_mul]

section Lattice

variable (Y : Submodule ℤ N) (hQ : P.corootSpan ℤ ≤ Y) (hP : Y ≤ P.coweightLattice)

/-- Bruhat order for an intermediate lattice, restricted from the extended affine Weyl group. -/
def LatticeAffineBruhatLE (f g : P.latticeAffineWeylGroup Y hQ hP) : Prop :=
  b.ExtendedAffineBruhatLE
    (Subgroup.inclusion (P.latticeAffineWeylGroup_le_extendedAffineWeylGroup hQ hP) f)
    (Subgroup.inclusion (P.latticeAffineWeylGroup_le_extendedAffineWeylGroup hQ hP) g)

/-- Lattice and extended affine Bruhat orders agree under the canonical inclusion. -/
theorem latticeAffineBruhatLE_iff_extendedAffineBruhatLE
    (f g : P.latticeAffineWeylGroup Y hQ hP) :
    b.LatticeAffineBruhatLE Y hQ hP f g ↔ b.ExtendedAffineBruhatLE
      (Subgroup.inclusion (P.latticeAffineWeylGroup_le_extendedAffineWeylGroup hQ hP) f)
      (Subgroup.inclusion (P.latticeAffineWeylGroup_le_extendedAffineWeylGroup hQ hP) g) :=
  Iff.rfl

/-- Lattice affine Bruhat order restricts to Coxeter Bruhat order on the affine subgroup. -/
@[simp]
theorem latticeAffineBruhatLE_inclusion_affineWeylGroup_iff (u w : P.affineWeylGroup) :
    b.LatticeAffineBruhatLE Y hQ hP
      (Subgroup.inclusion (P.affineWeylGroup_le_latticeAffineWeylGroup hQ hP) u)
      (Subgroup.inclusion (P.affineWeylGroup_le_latticeAffineWeylGroup hQ hP) w) ↔
      b.affineWeylCoxeterSystem.BruhatLE u w := by
  rw [latticeAffineBruhatLE_iff_extendedAffineBruhatLE, inclusion_inclusion_affineWeylGroup,
    inclusion_inclusion_affineWeylGroup, extendedAffineBruhatLE_inclusion_affineWeylGroup_iff]

/-- For every intermediate lattice, `wω ≤ vτ` exactly when `ω = τ` and `w ≤ v`. -/
@[simp]
theorem latticeAffineBruhatLE_mulEquiv_iff
    (x y : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion
        (latticeFundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b hQ hP))]
      P.latticeFundamentalAlcoveStabilizer b Y hQ hP) :
    b.LatticeAffineBruhatLE Y hQ hP (P.latticeAffineWeylGroupMulEquiv b Y hQ hP x)
        (P.latticeAffineWeylGroupMulEquiv b Y hQ hP y) ↔
      x.right = y.right ∧ b.affineWeylCoxeterSystem.BruhatLE x.left y.left := by
  rw [latticeAffineBruhatLE_iff_extendedAffineBruhatLE,
    inclusion_latticeAffineWeylGroupMulEquiv, inclusion_latticeAffineWeylGroupMulEquiv,
    extendedAffineBruhatLE_mulEquiv_iff]
  exact and_congr_left fun _ ↦ (Subgroup.inclusion_injective _).eq_iff

/-- The Bruhat partial order for an intermediate lattice. -/
@[instance_reducible]
def latticeAffineBruhatPartialOrder : PartialOrder (P.latticeAffineWeylGroup Y hQ hP) :=
  letI := b.extendedAffineBruhatPartialOrder
  PartialOrder.lift
    (Subgroup.inclusion (P.latticeAffineWeylGroup_le_extendedAffineWeylGroup hQ hP))
    (Subgroup.inclusion_injective _)

/-- The order relation of `latticeAffineBruhatPartialOrder` is `LatticeAffineBruhatLE`. -/
@[simp]
theorem latticeAffineBruhatPartialOrder_le_iff (f g : P.latticeAffineWeylGroup Y hQ hP) :
    @LE.le _ (b.latticeAffineBruhatPartialOrder Y hQ hP).toLE f g ↔
      b.LatticeAffineBruhatLE Y hQ hP f g :=
  Iff.rfl

/-- Strict lattice affine Bruhat order is Bruhat comparison between distinct elements. -/
@[simp]
theorem latticeAffineBruhatPartialOrder_lt_iff (f g : P.latticeAffineWeylGroup Y hQ hP) :
    @LT.lt _ (b.latticeAffineBruhatPartialOrder Y hQ hP).toLT f g ↔
      b.LatticeAffineBruhatLE Y hQ hP f g ∧ f ≠ g :=
  @lt_iff_le_and_ne _ (b.latticeAffineBruhatPartialOrder Y hQ hP) f g

/-- Lattice affine length is monotone in Bruhat order. -/
theorem LatticeAffineBruhatLE.length_le {f g : P.latticeAffineWeylGroup Y hQ hP}
    (h : b.LatticeAffineBruhatLE Y hQ hP f g) :
    b.latticeAffineLength Y hQ hP f ≤ b.latticeAffineLength Y hQ hP g := by
  simpa only [latticeAffineLength_eq_extendedAffineLength] using
    ((b.latticeAffineBruhatLE_iff_extendedAffineBruhatLE Y hQ hP f g).mp h).length_le

/-- Every length-zero element is minimal in the lattice affine Bruhat order. -/
theorem latticeAffineBruhatLE_iff_eq_of_length_eq_zero
    {f g : P.latticeAffineWeylGroup Y hQ hP} (hg : b.latticeAffineLength Y hQ hP g = 0) :
    b.LatticeAffineBruhatLE Y hQ hP f g ↔ f = g := by
  rw [latticeAffineLength_eq_extendedAffineLength] at hg
  rw [latticeAffineBruhatLE_iff_extendedAffineBruhatLE,
    b.extendedAffineBruhatLE_iff_eq_of_length_eq_zero hg]
  exact (Subgroup.inclusion_injective _).eq_iff

/-- An element lies below a lattice alcove stabilizer exactly when it equals that stabilizer. -/
@[simp]
theorem latticeAffineBruhatLE_inclusion_latticeFundamentalAlcoveStabilizer_iff
    (f : P.latticeAffineWeylGroup Y hQ hP)
    (ω : P.latticeFundamentalAlcoveStabilizer b Y hQ hP) :
    b.LatticeAffineBruhatLE Y hQ hP f (Subgroup.inclusion
      (latticeFundamentalAlcoveStabilizer_le_latticeAffineWeylGroup b hQ hP) ω) ↔
      f = Subgroup.inclusion
        (latticeFundamentalAlcoveStabilizer_le_latticeAffineWeylGroup b hQ hP) ω :=
  b.latticeAffineBruhatLE_iff_eq_of_length_eq_zero Y hQ hP
    (b.latticeAffineLength_inclusion_latticeFundamentalAlcoveStabilizer Y hQ hP ω)

end Lattice

end RootPairing.Base
