/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Bruhat
import TauCeti.Analysis.Convex.Polyhedron.Displacement
import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.LinearAlgebra.AffineSpace.Displacement
import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.UniqueScale
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Stabilizer
import TauCeti.LinearAlgebra.RootSystem.Weyl.CorootForm

/-!
# Reduction of extended affine Weyl group elements to minimal displacement

Let `b` be a base of an irreducible root system `P` over an archimedean ordered field, let `A` be
the fundamental alcove in the coweight space `N`, and let `δ` be a based automorphism of `P`. It
acts linearly on `N` and by the conjugation `σ(f) = δ f δ⁻¹` on the extended affine Weyl group
`W_ext`, preserving the length.

This file proves the first half of the theorem of He and Nie on elements of minimal length in the
`σ`-conjugacy classes of `W_ext`: every `f` reduces, by `σ`-conjugations with affine simple
reflections that do not increase the length, to some `g` for which the affine map `h = g ∘ δ` has a
point `p` in the closed fundamental alcove whose displacement `h p - p` is fixed by the linear part
of `h` (`RootPairing.Base.exists_twistedReduces_linear_apply_sub_eq`). Such a point has minimal
displacement among all points of `N` (`RootPairing.corootForm_apply_sub_self_le`), and
`hⁿ p = p + n (h p - p)`. Hence, if the twisted norm `g · σ g ⋯ σ^(n-1) g` is the translation by `x`
and `δⁿ = 1`, then `h p - p = x / n` is the Newton point of `g`
(`RootPairing.nsmul_apply_sub_eq_of_twistedNorm_eq_constVAdd`).

One can also arrange that no wall of the alcove through `p` separates `h p` from the alcove
(`RootPairing.Base.exists_twistedReduces_affineSimpleRoot_apply_nonneg`). The second half of the
theorem, in `TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.StraightFiniteParabolic`, starts
from such a pair of `g` and `p`.

Every reduction of a `σ`-straight element is `σ`-straight
(`RootPairing.Base.isStraight_of_twistedReduces`). So when `f` is `σ`-straight, all steps preserve
the length and `g` is `σ`-straight (`RootPairing.Base.exists_isStraight_linear_apply_sub_eq`).

The reduction is compatible with the Bruhat order. Let `v ≤ w`, and let `s` be an affine simple
reflection for which `s w σ(s)⁻¹` is not longer than `w`. Then `v` reduces to an element below
`s w σ(s)⁻¹` if this has the length of `w`
(`RootPairing.Base.ExtendedAffineBruhatLE.exists_twistedReduces_of_length_eq`), and to an element
below `s w` if it is shorter
(`RootPairing.Base.ExtendedAffineBruhatLE.exists_twistedReduces_of_length_lt`).

## Implementation notes

He and Nie move a point along the gradient flow of the squared displacement and conjugate whenever
it crosses a wall. Here `g` is instead chosen among the finitely many elements to which `f`
reduces, see `TauCeti.exists_mem_polyhedron_linear_apply_sub_eq`. This works over every archimedean
ordered field.

## References

* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), §2.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §2.
-/

public section

open Set TauCeti

namespace RootPairing

/-! ### Displacements fixed by the linear part -/

section Displacement

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {δ : P.Aut}

/-- **The displacement is the Newton point.** Suppose that the linear part of `h = g ∘ δ` fixes the
displacement `h p - p`. If `δⁿ = 1` and the twisted norm `g · σ g ⋯ σ^(n-1) g` is the translation
by `x`, then `n (h p - p) = x`. -/
theorem nsmul_apply_sub_eq_of_twistedNorm_eq_constVAdd {g : P.extendedAffineWeylGroup} {p x : N}
    {n : ℕ} (hp : (g.val * P.coweightAffineHom δ).linear
      ((g.val * P.coweightAffineHom δ) p - p) = (g.val * P.coweightAffineHom δ) p - p)
    (hn : δ ^ n = 1)
    (hx : ((P.conjExtendedAffineWeylGroup δ).toMonoidHom.twistedNorm n g).val =
      AffineEquiv.constVAdd R N x) :
    n • ((g.val * P.coweightAffineHom δ) p - p) = x := by
  have hpow := MonoidHom.map_mul_pow_eq_map_twistedNorm_mul_pow
    (τ := (P.conjExtendedAffineWeylGroup δ).toMonoidHom) (f := P.extendedAffineWeylGroup.subtype)
    (d := P.coweightAffineHom δ) (fun _ ↦ by simp) g n
  rw [← map_pow, hn, map_one, mul_one, Subgroup.subtype_apply, Subgroup.subtype_apply, hx] at hpow
  have h := iterate_apply_eq_nsmul_vadd_of_linear_apply_vsub_eq
    (h := (g.val * P.coweightAffineHom δ).toAffineMap) (p := p) (by
      simpa only [AffineEquiv.linear_toAffineMap, AffineEquiv.coe_toAffineMap,
        LinearEquiv.coe_toLinearMap, vsub_eq_sub] using hp) n
  rw [AffineEquiv.coe_toAffineMap, ← hom_coe_pow _ AffineEquiv.coe_one AffineEquiv.coe_mul, hpow,
    AffineEquiv.constVAdd_apply] at h
  exact (vadd_right_cancel p h).symm

/-- The linear part of `g ∘ δ`, for `g` in the extended affine Weyl group and an automorphism `δ`,
preserves the coroot form. -/
theorem corootForm_linear_mul_coweightAffineHom [Fintype ι] (g : P.extendedAffineWeylGroup)
    (δ : P.Aut) (x y : N) :
    P.CorootForm ((g.val * P.coweightAffineHom δ).linear x)
      ((g.val * P.coweightAffineHom δ).linear y) = P.CorootForm x y := by
  simp only [AffineEquiv.linear_mul, linear_coweightAffineHom, mul_apply_eq_comp]
  rw [P.corootForm_apply_apply_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp g.property).1, δ.corootForm_coweightEquiv_symm]

/-- **The displacement is minimal.** If the linear part of `h = g ∘ δ` fixes the displacement
`h p - p`, then `p` has the least displacement among all points, for the coroot form. -/
theorem corootForm_apply_sub_self_le [Fintype ι] [LinearOrder R] [IsStrictOrderedRing R]
    {g : P.extendedAffineWeylGroup} {p : N}
    (hp : (g.val * P.coweightAffineHom δ).linear
      ((g.val * P.coweightAffineHom δ) p - p) = (g.val * P.coweightAffineHom δ) p - p) (x : N) :
    P.CorootForm ((g.val * P.coweightAffineHom δ) p - p) ((g.val * P.coweightAffineHom δ) p - p) ≤
      P.CorootForm ((g.val * P.coweightAffineHom δ) x - x)
        ((g.val * P.coweightAffineHom δ) x - x) := by
  simpa using apply_vsub_self_le_of_linear_apply_vsub_eq (Q := P.CorootForm.toQuadraticMap)
    (h := (g.val * P.coweightAffineHom δ).toAffineMap) (by simpa using P.zero_le_corootForm)
    (fun y ↦ by simpa using corootForm_linear_mul_coweightAffineHom g δ y y) (p := p)
    (by simpa using hp) x

end Displacement

namespace Base

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  [DecidableEq ι] (b : P.Base) {δ : P.Aut}

/-! ### Conjugations that do not increase the length -/

/-- The case `aₖ(h p) < 0` of `extendedAffineLength_twistedConj_le`. -/
private lemma extendedAffineLength_twistedConj_le_of_apply_neg (hδ : δ ∈ b.basedAut)
    (g : P.extendedAffineWeylGroup) {k : Option b.support} {p : N}
    (hp : p ∈ closedFundamentalAlcove P b)
    (h : b.affineSimpleRoot k ((g.val * P.coweightAffineHom δ) p) < 0) :
    b.extendedAffineLength (b.extendedAffineSimple k * g *
      (P.conjExtendedAffineWeylGroup δ (b.extendedAffineSimple k))⁻¹) ≤
        b.extendedAffineLength g := by
  have hδp : P.coweightAffineHom δ p ∈ closedFundamentalAlcove P b :=
    image_coweightAffineHom_closedFundamentalAlcove hδ ▸ mem_image_of_mem _ hp
  refine (b.extendedAffineLength_mul_le _ _).trans ?_
  rw [extendedAffineLength_inv, b.extendedAffineLength_conjExtendedAffineWeylGroup hδ,
    extendedAffineLength_extendedAffineSimple]
  exact (b.extendedAffineLength_extendedAffineSimple_mul_add_one g hδp h).le

/-- **A sign condition for conjugations that do not increase the length.** Let `h = g ∘ δ` and let
`p` be a point of the closed fundamental alcove. If the affine simple root `aₖ` is negative at `h p`
or at `h⁻¹ p`, the `σ`-conjugate of `g` by the reflection in the wall `aₖ = 0` is not longer than
`g`. -/
theorem extendedAffineLength_twistedConj_le (hδ : δ ∈ b.basedAut)
    (g : P.extendedAffineWeylGroup) {k : Option b.support} {p : N}
    (hp : p ∈ closedFundamentalAlcove P b)
    (h : b.affineSimpleRoot k ((g.val * P.coweightAffineHom δ) p) < 0 ∨
      b.affineSimpleRoot k ((g.val * P.coweightAffineHom δ)⁻¹ p) < 0) :
    b.extendedAffineLength (b.extendedAffineSimple k * g *
      (P.conjExtendedAffineWeylGroup δ (b.extendedAffineSimple k))⁻¹) ≤
        b.extendedAffineLength g := by
  rcases h with h | h
  · exact b.extendedAffineLength_twistedConj_le_of_apply_neg hδ g hp h
  -- The inverse of `g ∘ δ` is `g' ∘ δ⁻¹` with `g' = δ⁻¹ g⁻¹ δ`, which has the length of `g`.
  · set σ := P.conjExtendedAffineWeylGroup
    have hg' : (σ δ⁻¹ g⁻¹).val * P.coweightAffineHom δ⁻¹ =
        (g.val * P.coweightAffineHom δ)⁻¹ := by
      rw [coe_conjExtendedAffineWeylGroup_apply, map_inv, inv_inv, Subgroup.coe_inv,
        mul_inv_cancel_right, mul_inv_rev]
    have hconj : (b.extendedAffineSimple k * g * (σ δ (b.extendedAffineSimple k))⁻¹)⁻¹ =
        σ δ (b.extendedAffineSimple k * σ δ⁻¹ g⁻¹ * (σ δ⁻¹ (b.extendedAffineSimple k))⁻¹) := by
      simp [mul_assoc]
    rw [← extendedAffineLength_inv, hconj, b.extendedAffineLength_conjExtendedAffineWeylGroup hδ]
    refine (b.extendedAffineLength_twistedConj_le_of_apply_neg (inv_mem hδ) (σ δ⁻¹ g⁻¹) hp
      (by rwa [hg'])).trans_eq ?_
    rw [b.extendedAffineLength_conjExtendedAffineWeylGroup (inv_mem hδ), extendedAffineLength_inv]

/-! ### Bruhat order and twisted conjugation by an affine simple reflection -/

section Bruhat

variable {b} {v w : P.extendedAffineWeylGroup}

omit [Archimedean R] in
/-- The twisted conjugate `s v σ(s)⁻¹` by `s = sₖ` is `s v t` for an affine simple reflection
`t`. -/
private lemma exists_twistedConj_eq_simple_mul_mul_simple (hδ : δ ∈ b.basedAut)
    (k : Option b.support) :
    ∃ l, ∀ v, b.extendedAffineSimple k * v *
      ((P.conjExtendedAffineWeylGroup δ).toMonoidHom (b.extendedAffineSimple k))⁻¹ =
        b.extendedAffineSimple k * v * b.extendedAffineSimple l :=
  ⟨k.map (b.basedAutSupportPerm ⟨δ, hδ⟩), fun v ↦ by
    rw [MulEquiv.coe_toMonoidHom, b.conjExtendedAffineWeylGroup_extendedAffineSimple hδ,
      inv_extendedAffineSimple]⟩

/-- **Bruhat order and cyclic shifts.** Let `σ` be the conjugation by a based automorphism `δ`, and
let `s` be an affine simple reflection with `ℓ(s w σ(s)⁻¹) = ℓ(w)`. If `v ≤ w`, then `v` reduces to
some `v' ≤ s w σ(s)⁻¹`. -/
theorem ExtendedAffineBruhatLE.exists_twistedReduces_of_length_eq (hδ : δ ∈ b.basedAut)
    (h : b.ExtendedAffineBruhatLE v w) {k : Option b.support}
    (hw : b.extendedAffineLength (b.extendedAffineSimple k * w *
      ((P.conjExtendedAffineWeylGroup δ).toMonoidHom (b.extendedAffineSimple k))⁻¹) =
        b.extendedAffineLength w) :
    ∃ v', (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
        b.extendedAffineSimple v v' ∧
      b.ExtendedAffineBruhatLE v' (b.extendedAffineSimple k * w *
        ((P.conjExtendedAffineWeylGroup δ).toMonoidHom (b.extendedAffineSimple k))⁻¹) := by
  obtain ⟨l, hl⟩ := exists_twistedConj_eq_simple_mul_mul_simple hδ k
  rw [hl] at hw ⊢
  rcases h.extendedAffineBruhatLE_or_mul_mul_of_length_eq hw with h | ⟨hv, h⟩
  · exact ⟨v, .refl v, h⟩
  · rw [← hl v] at hv h
    exact ⟨_, (MonoidHom.TwistedReduces.refl v).conj k hv, h⟩

/-- Let `σ` be the conjugation by a based automorphism `δ`, and let `s` be an affine simple
reflection with `ℓ(s w σ(s)⁻¹) < ℓ(w)`. If `v ≤ w`, then `v` reduces to some `v' ≤ s w`. -/
theorem ExtendedAffineBruhatLE.exists_twistedReduces_of_length_lt (hδ : δ ∈ b.basedAut)
    (h : b.ExtendedAffineBruhatLE v w) {k : Option b.support}
    (hw : b.extendedAffineLength (b.extendedAffineSimple k * w *
      ((P.conjExtendedAffineWeylGroup δ).toMonoidHom (b.extendedAffineSimple k))⁻¹) <
        b.extendedAffineLength w) :
    ∃ v', (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
        b.extendedAffineSimple v v' ∧
      b.ExtendedAffineBruhatLE v' (b.extendedAffineSimple k * w) := by
  obtain ⟨l, hl⟩ := exists_twistedConj_eq_simple_mul_mul_simple hδ k
  rw [hl] at hw
  rcases h.extendedAffineBruhatLE_or_mul_mul_of_length_lt hw with h | ⟨hv, h⟩
  · exact ⟨v, .refl v, h⟩
  · rw [← hl v] at hv h
    exact ⟨_, (MonoidHom.TwistedReduces.refl v).conj k hv, h⟩

/-- If `s w σ(s)⁻¹` is shorter than `w`, for an affine simple reflection `s` and the conjugation `σ`
by a based automorphism, then `s w` is shorter than `w`. -/
theorem extendedAffineLength_extendedAffineSimple_mul_lt_of_twistedConj_lt
    (hδ : δ ∈ b.basedAut) {k : Option b.support}
    (hw : b.extendedAffineLength (b.extendedAffineSimple k * w *
      ((P.conjExtendedAffineWeylGroup δ).toMonoidHom (b.extendedAffineSimple k))⁻¹) <
        b.extendedAffineLength w) :
    b.extendedAffineLength (b.extendedAffineSimple k * w) < b.extendedAffineLength w := by
  obtain ⟨l, hl⟩ := exists_twistedConj_eq_simple_mul_mul_simple hδ k
  rw [hl] at hw
  have := b.extendedAffineLength_extendedAffineSimple_mul w k
  have := b.extendedAffineLength_mul_extendedAffineSimple (b.extendedAffineSimple k * w) l
  omega

end Bruhat

/-! ### Reduction to minimal displacement -/

/-- **Reduction to minimal displacement.** Let `δ` be a based automorphism and `σ` the conjugation
by it. Every element `f` of the extended affine Weyl group reduces, by `σ`-conjugations with affine
simple reflections that do not increase the length, to an element `g` such that the linear part of
`h = g ∘ δ` fixes the displacement `h p - p` of a point `p` of the closed fundamental alcove. -/
theorem exists_twistedReduces_linear_apply_sub_eq (hδ : δ ∈ b.basedAut)
    (f : P.extendedAffineWeylGroup) :
    ∃ g, (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
        b.extendedAffineSimple f g ∧
      ∃ p ∈ closedFundamentalAlcove P b, (g.val * P.coweightAffineHom δ).linear
        ((g.val * P.coweightAffineHom δ) p - p) = (g.val * P.coweightAffineHom δ) p - p := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional R N := P.flip.finite_weight_of_isRootSystem
  set σ := (P.conjExtendedAffineWeylGroup δ).toMonoidHom
  let X : Set (N ≃ᵃ[R] N) := (fun g ↦ g.val * P.coweightAffineHom δ) ''
    {g | σ.TwistedReduces b.extendedAffineLength b.extendedAffineSimple f g}
  -- The closed fundamental alcove as a polyhedron.
  let φ (k : Option b.support) : Module.Dual R N := P.root' (b.affineSimpleRootIndex k)
  let c (k : Option b.support) : R := -b.affineSimpleRoot k 0
  have hroot (k : Option b.support) (x : N) : φ k x = b.affineSimpleRoot k x + c k := by
    simp only [φ, c]
    rw [b.affineSimpleRoot_eq_root'_add k x, add_neg_cancel_right]
  have hC : polyhedron φ c = closedFundamentalAlcove P b := by
    ext x
    rw [mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg]
    simp [mem_polyhedron, hroot]
  obtain ⟨z, hz⟩ := fundamentalAlcove_nonempty b
  rw [mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos] at hz
  -- The set `X` contains the conjugates that are not longer.
  have hconj : ∀ h ∈ X, ∀ p ∈ polyhedron φ c, ∀ k ∈ activeSet φ c p,
      φ k (h p) + φ k (h⁻¹ p) < 2 * c k →
        b.affineSimpleReflection k * h * (b.affineSimpleReflection k)⁻¹ ∈ X := by
    rintro _ ⟨g, hg, rfl⟩ p hp k - hk
    have hle := b.extendedAffineLength_twistedConj_le hδ g (k := k) (hC ▸ hp) <| by
      by_contra! h
      rw [hroot, hroot] at hk
      linarith [h.1, h.2]
    refine ⟨_, hg.conj k (by simpa only [σ, MulEquiv.coe_toMonoidHom] using hle), ?_⟩
    simp [σ, mul_assoc]
  -- The coroots and the coroot form are by definition the roots and the root form of `P.flip`.
  obtain ⟨_, ⟨g, hg, rfl⟩, p, hp, hgp⟩ := exists_mem_polyhedron_linear_apply_sub_eq
    (Q := P.CorootForm.toQuadraticMap) P.flip.rootForm_posDef (f := φ)
    (v := fun k ↦ P.coroot (b.affineSimpleRootIndex k)) (z := z) (fun k ↦ P.flip.ne_zero _)
    (fun k x ↦ by
      rw [LinearMap.BilinMap.polar_toQuadraticMap, P.corootForm_comm x, ← two_mul,
        LinearMap.BilinMap.toQuadraticMap_apply]
      exact P.two_mul_corootForm_coroot_apply _ x)
    (fun k x ↦ by rw [affineSimpleReflection_apply, hroot, add_sub_cancel_right])
    (fun k ↦ by simpa [hroot] using hz k)
    (((b.finite_setOf_extendedAffineLength_le _).subset
      fun _ hg ↦ MonoidHom.TwistedReduces.length_le hg).image _)
    ⟨_, f, MonoidHom.TwistedReduces.refl f, rfl⟩ (by
      rintro _ ⟨g, -, rfl⟩ x
      simp only [LinearMap.BilinMap.toQuadraticMap_apply]
      exact corootForm_linear_mul_coweightAffineHom g δ x x) hconj
  exact ⟨g, hg, p, hC ▸ hp, hgp⟩

/-- **Reduction to a point of minimal displacement whose image is not beyond a wall.** In
`exists_twistedReduces_linear_apply_sub_eq` the element `g` and the point `p` can be chosen such
that moreover every affine simple root vanishing at `p` is nonnegative at `h p`, for `h = g ∘ δ`.
Thus `h p` lies in the cone with apex `p` generated by the closed fundamental alcove. -/
theorem exists_twistedReduces_affineSimpleRoot_apply_nonneg (hδ : δ ∈ b.basedAut)
    (f : P.extendedAffineWeylGroup) :
    ∃ g, (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
        b.extendedAffineSimple f g ∧
      ∃ p ∈ closedFundamentalAlcove P b, (g.val * P.coweightAffineHom δ).linear
          ((g.val * P.coweightAffineHom δ) p - p) = (g.val * P.coweightAffineHom δ) p - p ∧
        ∀ k, b.affineSimpleRoot k p = 0 →
          0 ≤ b.affineSimpleRoot k ((g.val * P.coweightAffineHom δ) p) := by
  have := Fintype.ofFinite ι
  obtain ⟨g₀, hg₀, p, hp, hv₀⟩ := b.exists_twistedReduces_linear_apply_sub_eq hδ f
  obtain ⟨z, hz⟩ := fundamentalAlcove_nonempty b
  set D := P.coweightAffineHom δ
  -- Among the reductions of `f` for which `p` has the required displacement, take `g` with `h p`
  -- closest to a point `z` of the fundamental alcove.
  let S : Set P.extendedAffineWeylGroup :=
    {g | (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
        b.extendedAffineSimple f g ∧ (g.val * D).linear ((g.val * D) p - p) = (g.val * D) p - p}
  obtain ⟨g, ⟨hg, hv⟩, hmin⟩ := exists_min_image S
    (fun g ↦ P.CorootForm ((g.val * D) p - z) ((g.val * D) p - z))
    ((b.finite_setOf_extendedAffineLength_le _).subset fun _ hg ↦ hg.1.length_le) ⟨g₀, hg₀, hv₀⟩
  refine ⟨g, hg, p, hp, hv, fun k hk ↦ not_lt.mp fun hneg ↦ ?_⟩
  -- Otherwise conjugation by the reflection `s` in the wall `aₖ = 0`, which contains `p`, replaces
  -- `h p` by `s (h p)`, and this is closer to `z`.
  set s := b.affineSimpleReflection k
  have hval : (b.extendedAffineSimple k * g * ((P.conjExtendedAffineWeylGroup δ).toMonoidHom
      (b.extendedAffineSimple k))⁻¹).val * D = s * (g.val * D) * s⁻¹ := by simp [D, s, mul_assoc]
  have hsp : s p = p := by simp [s, affineSimpleReflection_apply, hk]
  have happ : (s * (g.val * D) * s⁻¹) p = s ((g.val * D) p) := by
    have hsp' : s⁻¹ p = p := by rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, hsp]
    simp only [AffineEquiv.coe_mul, Function.comp_apply, hsp']
  have hle := hmin _ ⟨hg.conj k (b.extendedAffineLength_twistedConj_le hδ g hp (.inl hneg)), by
    have hs : s ((g.val * D) p) - p = s.linear ((g.val * D) p - p) := by
      simpa only [hsp, happ, vsub_eq_sub] using s.conj_apply_vsub_self (g.val * D) p
    have hlin (v : N) : (s * (g.val * D) * s⁻¹).linear (s.linear v) =
        s.linear ((g.val * D).linear v) := by simp [AffineEquiv.linear_mul, AffineEquiv.inv_def]
    rw [hval, happ, hs, hlin, hv]⟩
  simp only [hval, happ, s] at hle
  have hdist := P.two_mul_corootForm_affineCoreflection_sub (b.affineSimpleRootIndex k)
    (-b.affineSimpleRoot k 0) ((g.val * D) p) z
  rw [← affineSimpleReflection_eq_affineCoreflection, sub_neg_eq_add, sub_neg_eq_add,
    ← affineSimpleRoot_eq_root'_add, ← affineSimpleRoot_eq_root'_add] at hdist
  -- The coroots and the coroot form are by definition the roots and the root form of `P.flip`.
  have hpos : 0 < P.CorootForm (P.coroot (b.affineSimpleRootIndex k))
      (P.coroot (b.affineSimpleRootIndex k)) := P.flip.rootForm_posDef _ (P.flip.ne_zero _)
  have := mul_neg_of_pos_of_neg hpos (mul_neg_of_neg_of_pos hneg
    ((mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos b).mp hz k))
  linarith

variable {b} in
/-- **A reduction of a straight element of the extended affine Weyl group is straight**, for the
conjugation by a based automorphism `δ`. -/
theorem isStraight_of_twistedReduces (hδ : δ ∈ b.basedAut) {f g : P.extendedAffineWeylGroup}
    (hf : (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsStraight b.extendedAffineLength f)
    (hfg : (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
      b.extendedAffineSimple f g) :
    (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsStraight b.extendedAffineLength g :=
  hf.of_twistedReduces b.extendedAffineLength_mul_le
    (fun f ↦ (b.extendedAffineLength_conjExtendedAffineWeylGroup hδ f).le) hfg

/-- **A `σ`-straight element reduces, by `σ`-conjugations with affine simple reflections that
preserve the length, to a `σ`-straight element `g` such that the linear part of `h = g ∘ δ` fixes
the displacement `h p - p` of a point `p` of the closed fundamental alcove.** Here `δ` is a based
automorphism and `σ` is the conjugation by it. -/
theorem exists_isStraight_linear_apply_sub_eq (hδ : δ ∈ b.basedAut) {f : P.extendedAffineWeylGroup}
    (hf : (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsStraight b.extendedAffineLength f) :
    ∃ g, (P.conjExtendedAffineWeylGroup δ).toMonoidHom.TwistedReduces b.extendedAffineLength
        b.extendedAffineSimple f g ∧ b.extendedAffineLength g = b.extendedAffineLength f ∧
      (P.conjExtendedAffineWeylGroup δ).toMonoidHom.IsStraight b.extendedAffineLength g ∧
      ∃ p ∈ closedFundamentalAlcove P b, (g.val * P.coweightAffineHom δ).linear
        ((g.val * P.coweightAffineHom δ) p - p) = (g.val * P.coweightAffineHom δ) p - p := by
  obtain ⟨g, hfg, hg⟩ := b.exists_twistedReduces_linear_apply_sub_eq hδ f
  exact ⟨g, hfg, hf.length_eq_of_twistedReduces b.extendedAffineLength_mul_le
    (fun f ↦ (b.extendedAffineLength_conjExtendedAffineWeylGroup hδ f).le) hfg,
    isStraight_of_twistedReduces hδ hf hfg, hg⟩

end Base

end RootPairing
