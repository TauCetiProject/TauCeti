/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Hom
public import TauCeti.Algebra.Group.Hom.TwistedNorm.CyclicTuple
public import TauCeti.GroupTheory.TwistedConjClasses
import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Hom.TwistedNorm.CyclicGauge

/-!
# Twisted conjugation on a cyclic product of groups

Let `σ` be an endomorphism of a group `H` and `d` a positive integer. The *cyclic shift*
`F (x₀, …, x_{d-1}) = (σ x₁, …, σ x_{d-1}, σ x₀)` is an endomorphism of `H ^ d`. For an unramified
extension `E / F` of degree `d`, this is the form that the Frobenius takes on the points of a
restriction of scalars `Res_{E/F} H` over the completed maximal unramified extension, after these
points are decomposed into `d` factors.

This file compares `F`-twisted conjugation on `H ^ d` with `σ ^ d`-twisted conjugation on `H`
through the norm `N b = b₀ * σ b₁ * ⋯ * σ ^ (d-1) b_{d-1}`. The elements which conjugate `b` to `c`
correspond to the elements which conjugate `N b` to `N c`, by the projection to the factor `0`.
So the norm is a bijection on twisted conjugacy classes, and the projection is an isomorphism of
twisted centralizers.

In the statements `d = n + 1`, and the iterate is a homomorphism `τ` with `⇑τ = (⇑σ)^[n + 1]`.
This applies to the power `σ ^ (n + 1)` in `Monoid.End H` by `Monoid.End.coe_pow`, and also to a
given endomorphism such as the Frobenius of `E`. For `d = 0` the group `H ^ d` has one class, but
conjugation twisted by `σ ^ 0 = 1` is ordinary conjugation on `H`, which can have more classes.

## Main definitions

* `MonoidHom.cyclicShift`: the endomorphism `F` of `H ^ d`.
* `MonoidHom.cyclicShiftTwistedConjClassesEquiv`: the bijection of the `F`-twisted conjugacy
  classes of `H ^ d` with the `σ ^ d`-twisted conjugacy classes of `H`, given by the norm. Its
  inverse sends the class of `a` to the class of `(a, 1, …, 1)`.
* `MonoidHom.cyclicShiftStabilizerEquiv`: the isomorphism of the `F`-twisted centralizer of `b`
  with the `σ ^ d`-twisted centralizer of `N b`, given by the projection to the factor `0`.

## Main results

* `MonoidHom.twistedProd_mul_mul_cyclicShift_inv`: the norm carries `F`-twisted conjugation by `g`
  to `σ ^ d`-twisted conjugation by `g 0`.
* `MonoidHom.existsUnique_mul_mul_cyclicShift_inv_eq`: each `h` which conjugates `N b` to `N c` is
  the entry `g 0` of exactly one `g` which conjugates `b` to `c`.
* `MonoidHom.map_cyclicShiftTwistedConjClassesEquiv`: the bijection of classes is natural for
  homomorphisms which intertwine two endomorphisms.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  Section 6.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

namespace MonoidHom

section CyclicShift

variable {M N : Type*} [MulOneClass M] [MulOneClass N]

/-- The **cyclic shift** `(x₀, …, x_{n-1}) ↦ (σ x₁, …, σ x_{n-1}, σ x₀)` of `n` copies of `M`
along an endomorphism `σ` of `M`. -/
def cyclicShift (σ : M →* M) (n : ℕ) : (Fin n → M) →* (Fin n → M) :=
  MonoidHom.pi fun i ↦ σ.comp (Pi.evalMonoidHom (fun _ ↦ M) (finRotate n i))

/-- The entry of the cyclic shift at `i` is the image of the next entry. -/
@[simp]
theorem cyclicShift_apply (σ : M →* M) {n : ℕ} (x : Fin n → M) (i : Fin n) :
    σ.cyclicShift n x i = σ (x (finRotate n i)) :=
  (rfl)

/-- If `κ` intertwines `σ` with `τ`, then the power of `κ` intertwines their cyclic shifts. -/
theorem compLeft_comp_cyclicShift {κ : M →* N} {σ : M →* M} {τ : N →* N}
    (hκ : κ.comp σ = τ.comp κ) (n : ℕ) :
    (κ.compLeft (Fin n)).comp (σ.cyclicShift n) =
      (τ.cyclicShift n).comp (κ.compLeft (Fin n)) := by
  ext x i
  simpa using DFunLike.congr_fun hκ (x (finRotate n i))

end CyclicShift

variable {H : Type*} [Group H] (σ : H →* H) {n : ℕ}

/-- The norm `N b = b₀ * σ b₁ * ⋯ * σ ^ n bₙ` carries twisted conjugation by `g` for the cyclic
shift to twisted conjugation by `g 0` for the iterate `σ ^ (n + 1)`. -/
theorem twistedProd_mul_mul_cyclicShift_inv (g b : Fin (n + 1) → H) :
    σ.twistedProd (g * b * (σ.cyclicShift (n + 1) g)⁻¹) =
      g 0 * σ.twistedProd b * ((⇑σ)^[n + 1] (g 0))⁻¹ := by
  -- Continue `g` by `g 0` at the position `n + 1`, so that the factors telescope.
  have h : g * b * (σ.cyclicShift (n + 1) g)⁻¹ = fun i ↦
      (Fin.snoc g (g 0) : Fin (n + 2) → H) i.castSucc * b i *
        (σ ((Fin.snoc g (g 0) : Fin (n + 2) → H) i.succ))⁻¹ := by
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, cyclicShift_apply, Fin.snoc_castSucc]
    induction i using Fin.lastCases with
    | last => rw [finRotate_last, Fin.succ_last, Fin.snoc_last]
    | cast i =>
      rw [finRotate_apply, Fin.coeSucc_eq_succ, Fin.succ_castSucc, Fin.snoc_castSucc]
  rw [h, twistedProd_mul_mul_map_inv, Fin.snoc_last, Fin.snoc_apply_zero]

/-- The based gauge of a cyclic tuple, in terms of the cyclic shift. -/
private theorem existsUnique_gauge (b : Fin (n + 1) → H) :
    ∃! g : Fin (n + 1) → H, g 0 = 1 ∧
      g * b * (σ.cyclicShift (n + 1) g)⁻¹ = Pi.mulSingle 0 (σ.twistedProd b) := by
  simpa only [funext_iff, Pi.mul_apply, Pi.inv_apply, cyclicShift_apply, finRotate_apply,
    Pi.mulSingle_apply, twistedProd_def] using σ.existsUnique_cyclicGauge b

/-- Let `h` conjugate the norm of `b` to the norm of `c`, for conjugation twisted by the iterate
`σ ^ (n + 1)`. Then there is exactly one `g` with `g 0 = h` which conjugates `b` to `c`, for
conjugation twisted by the cyclic shift. -/
theorem existsUnique_mul_mul_cyclicShift_inv_eq {b c : Fin (n + 1) → H} {h : H}
    (hh : h * σ.twistedProd b * ((⇑σ)^[n + 1] h)⁻¹ = σ.twistedProd c) :
    ∃! g : Fin (n + 1) → H, g 0 = h ∧ g * b * (σ.cyclicShift (n + 1) g)⁻¹ = c := by
  have conj_mul (x y a : Fin (n + 1) → H) :
      x * y * a * (σ.cyclicShift (n + 1) (x * y))⁻¹ =
        x * (y * a * (σ.cyclicShift (n + 1) y)⁻¹) * (σ.cyclicShift (n + 1) x)⁻¹ := by
    simp only [map_mul, mul_inv_rev, mul_assoc]
  -- Conjugate `b` by some `u` with `u 0 = h`. The result `b'` has the same norm as `c`.
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 1) → H, u 0 = h := ⟨fun _ ↦ h, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', u * b * (σ.cyclicShift (n + 1) u)⁻¹ = b' := ⟨_, rfl⟩
  have hN : σ.twistedProd b' = σ.twistedProd c := by
    rw [← hb', twistedProd_mul_mul_cyclicShift_inv, hu, hh]
  -- So the based gauges `p` of `c` and `q` of `b'` lead to the same tuple.
  obtain ⟨p, ⟨hp0, hp⟩, -⟩ := σ.existsUnique_gauge c
  obtain ⟨q, ⟨hq0, hq⟩, hq_unique⟩ := σ.existsUnique_gauge b'
  rw [hN] at hq hq_unique
  refine ⟨p⁻¹ * q * u, ⟨by simp [hp0, hq0, hu], ?_⟩, fun g ⟨hg0, hg⟩ ↦ ?_⟩
  · rw [conj_mul, hb', conj_mul, hq, ← hp, ← conj_mul, inv_mul_cancel, map_one, inv_one, one_mul,
      mul_one]
  · have hgq : p * g * u⁻¹ = q := by
      refine hq_unique _ ⟨by simp [hp0, hg0, hu], ?_⟩
      rw [← hb', ← conj_mul, inv_mul_cancel_right, conj_mul, hg, hp]
    rw [← hgq]
    group

/-- **Twisted conjugacy classes of a cyclic product.** Let `τ` be the iterate `σ ^ (n + 1)`. The
norm `b ↦ b₀ * σ b₁ * ⋯ * σ ^ n bₙ` is a bijection from the conjugacy classes of `H ^ (n + 1)`
twisted by the cyclic shift along `σ` to the conjugacy classes of `H` twisted by `τ`. The inverse
sends the class of `a` to the class of `(a, 1, …, 1)`. -/
def cyclicShiftTwistedConjClassesEquiv {τ : H →* H} (hτ : ⇑τ = (⇑σ)^[n + 1]) :
    (σ.cyclicShift (n + 1)).TwistedConjClasses ≃ τ.TwistedConjClasses where
  toFun := TwistedConjClasses.lift (fun b ↦ .mk τ (σ.twistedProd b)) fun g b ↦ by
    rw [twistedProd_mul_mul_cyclicShift_inv, ← hτ, TwistedConjClasses.mk_mul_mul_inv]
  invFun := TwistedConjClasses.lift (fun a ↦ .mk _ (Pi.mulSingle 0 a)) fun h a ↦ by
    obtain ⟨g, ⟨-, hg⟩, -⟩ := σ.existsUnique_mul_mul_cyclicShift_inv_eq (n := n) (h := h)
      (b := Pi.mulSingle 0 a) (c := Pi.mulSingle 0 (h * a * (τ h)⁻¹))
      (by rw [twistedProd_mulSingle_zero, twistedProd_mulSingle_zero, hτ])
    exact TwistedConjClasses.mk_eq_mk_iff.mpr ⟨g, hg⟩
  left_inv c := by
    obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    obtain ⟨g, ⟨-, hg⟩, -⟩ := σ.existsUnique_gauge b
    rw [TwistedConjClasses.lift_mk, TwistedConjClasses.lift_mk]
    exact TwistedConjClasses.mk_eq_mk_iff.mpr ⟨g, hg⟩
  right_inv c := by
    obtain ⟨a, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    rw [TwistedConjClasses.lift_mk, TwistedConjClasses.lift_mk, twistedProd_mulSingle_zero]

/-- The bijection sends the class of `b` to the class of its norm. -/
@[simp]
theorem cyclicShiftTwistedConjClassesEquiv_mk {τ : H →* H} (hτ : ⇑τ = (⇑σ)^[n + 1])
    (b : Fin (n + 1) → H) :
    σ.cyclicShiftTwistedConjClassesEquiv hτ (.mk _ b) = .mk τ (σ.twistedProd b) :=
  TwistedConjClasses.lift_mk _ _ b

/-- The inverse bijection sends the class of `a` to the class of `(a, 1, …, 1)`. -/
@[simp]
theorem cyclicShiftTwistedConjClassesEquiv_symm_mk {τ : H →* H} (hτ : ⇑τ = (⇑σ)^[n + 1]) (a : H) :
    (σ.cyclicShiftTwistedConjClassesEquiv hτ).symm (.mk τ a) = .mk _ (Pi.mulSingle 0 a) :=
  TwistedConjClasses.lift_mk _ _ a

/-- **Naturality.** Let `κ` intertwine `σ` with `σ'`, and so their iterates `τ` and `τ'`. The maps
which `κ` induces on twisted conjugacy classes commute with the bijections given by the norms. -/
theorem map_cyclicShiftTwistedConjClassesEquiv {H' : Type*} [Group H'] {σ τ : H →* H}
    {σ' τ' : H' →* H'} (hτ : ⇑τ = (⇑σ)^[n + 1]) (hτ' : ⇑τ' = (⇑σ')^[n + 1]) (κ : H →* H')
    (hκ : κ.comp σ = σ'.comp κ) (hκτ : κ.comp τ = τ'.comp κ)
    (c : (σ.cyclicShift (n + 1)).TwistedConjClasses) :
    TwistedConjClasses.map κ hκτ (σ.cyclicShiftTwistedConjClassesEquiv hτ c) =
      σ'.cyclicShiftTwistedConjClassesEquiv hτ'
        (TwistedConjClasses.map (κ.compLeft _) (compLeft_comp_cyclicShift hκ (n + 1)) c) := by
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  have hb : κ.compLeft (Fin (n + 1)) b = κ ∘ b := funext fun i ↦ κ.compLeft_apply _ b i
  rw [cyclicShiftTwistedConjClassesEquiv_mk, TwistedConjClasses.map_mk, TwistedConjClasses.map_mk,
    cyclicShiftTwistedConjClassesEquiv_mk, map_twistedProd κ (DFunLike.congr_fun hκ), hb]

/-- **Twisted centralizers in a cyclic product.** Let `τ` be the iterate `σ ^ (n + 1)`. The
projection to the factor `0` is an isomorphism from the centralizer of `b` twisted by the cyclic
shift along `σ` to the centralizer of the norm `b₀ * σ b₁ * ⋯ * σ ^ n bₙ` twisted by `τ`. -/
noncomputable def cyclicShiftStabilizerEquiv {τ : H →* H} (hτ : ⇑τ = (⇑σ)^[n + 1])
    (b : Fin (n + 1) → H) :
    @MulAction.stabilizer _ _ _ (σ.cyclicShift (n + 1)).twistedConjAction b ≃*
      @MulAction.stabilizer _ _ _ τ.twistedConjAction (σ.twistedProd b) :=
  MulEquiv.ofBijective
    (((Pi.evalMonoidHom (fun _ ↦ H) 0).comp (Subgroup.subtype _)).codRestrict _ fun g ↦ by
      have hg := (mem_stabilizer_twistedConjAction_iff _ _ _).mp g.property
      rw [mem_stabilizer_twistedConjAction_iff, hτ]
      exact (σ.twistedProd_mul_mul_cyclicShift_inv g b).symm.trans (congrArg _ hg))
    ⟨fun g g' h ↦ by
      have hg := (mem_stabilizer_twistedConjAction_iff _ _ _).mp g.property
      have hg' := (mem_stabilizer_twistedConjAction_iff _ _ _).mp g'.property
      have h0 : (g : Fin (n + 1) → H) 0 = (g' : Fin (n + 1) → H) 0 := congrArg Subtype.val h
      have hN := (σ.twistedProd_mul_mul_cyclicShift_inv g' b).symm.trans (congrArg _ hg')
      exact Subtype.ext
        ((σ.existsUnique_mul_mul_cyclicShift_inv_eq hN).unique ⟨h0, hg⟩ ⟨rfl, hg'⟩),
    fun h ↦ by
      have hh := (mem_stabilizer_twistedConjAction_iff _ _ _).mp h.property
      rw [hτ] at hh
      obtain ⟨g, ⟨hg0, hg⟩, -⟩ := σ.existsUnique_mul_mul_cyclicShift_inv_eq hh
      exact ⟨⟨g, (mem_stabilizer_twistedConjAction_iff _ _ _).mpr hg⟩, Subtype.ext hg0⟩⟩

/-- The isomorphism of twisted centralizers is the projection to the factor `0`. -/
@[simp]
theorem coe_cyclicShiftStabilizerEquiv_apply {τ : H →* H} (hτ : ⇑τ = (⇑σ)^[n + 1])
    (b : Fin (n + 1) → H)
    (g : @MulAction.stabilizer _ _ _ (σ.cyclicShift (n + 1)).twistedConjAction b) :
    (σ.cyclicShiftStabilizerEquiv hτ b g : H) = (g : Fin (n + 1) → H) 0 :=
  (rfl)

/-- The factor `0` of the inverse isomorphism is the given element. The other factors are
determined by it. -/
@[simp]
theorem coe_cyclicShiftStabilizerEquiv_symm_apply_zero {τ : H →* H} (hτ : ⇑τ = (⇑σ)^[n + 1])
    (b : Fin (n + 1) → H)
    (h : @MulAction.stabilizer _ _ _ τ.twistedConjAction (σ.twistedProd b)) :
    ((σ.cyclicShiftStabilizerEquiv hτ b).symm h : Fin (n + 1) → H) 0 = h := by
  rw [← coe_cyclicShiftStabilizerEquiv_apply σ hτ, MulEquiv.apply_symm_apply]

end MonoidHom
