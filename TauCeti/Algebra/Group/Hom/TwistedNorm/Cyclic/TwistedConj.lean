/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.Tuple
public import TauCeti.Algebra.Group.Pi.Lemmas
public import TauCeti.GroupTheory.TwistedConjClasses
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Data.Fin.PartialProd

/-!
# Twisted conjugation on a cyclic product of groups

Let `θ₀, …, θ_{d-1}` be endomorphisms of a group `H`, for a positive integer `d`. The *cyclic shift*
`F (x₀, …, x_{d-1}) = (θ₀ x₁, …, θ_{d-2} x_{d-1}, θ_{d-1} x₀)` is an endomorphism of `H ^ d`. This
file compares `F`-twisted conjugation on `H ^ d` with conjugation on `H` twisted by the composite
`τ = θ₀ ∘ ⋯ ∘ θ_{d-1}` around the cycle, through the *cyclic twisted norm*
`N b = b₀ * θ₀ b₁ * ⋯ * (θ₀ ∘ ⋯ ∘ θ_{d-2}) b_{d-1}`. The elements which conjugate `b` to `c`
correspond to the elements which conjugate `N b` to `N c`, by the projection to the factor `0`.
So the norm is a bijection on twisted conjugacy classes, and the projection is an isomorphism of
twisted centralizers. The `θᵢ` need not be injective.

The motivation is a restriction of scalars `Res_{E/F} H` along an unramified extension `E / F` of
degree `d`. Its points over the completed maximal unramified extension of `F` are a product over the
`d` embeddings of `E`, and the factors are the points of the conjugates of `H`. The Frobenius of `F`
sends the factors to each other by `d` maps, which can be different, and their composite around the
cycle is the Frobenius of `E` on the factor `0`. After an identification of each factor with one
group, this is the cyclic shift along a family `θ`. A single endomorphism `σ` with `θᵢ = σ` for all
`i` need not exist, because the Frobenius of `E` need not be a `d`-th power. The decomposition of
the points is not proved here.

In the statements about classes and centralizers `d = n + 1`, and the composite is a homomorphism
`τ` with `Fin.partialProd θ (Fin.last (n + 1)) = τ`, so that they apply to a given `τ`. For `d = 0`
the group `H ^ d` has one class, but conjugation twisted by the empty composite is ordinary
conjugation on `H`, which can have more classes.

## Main definitions

* `TauCeti.cyclicShift`: the endomorphism `F` of `H ^ d`.
* `TauCeti.cyclicTwistedNorm`: the norm `N : H ^ d → H`.
* `TauCeti.cyclicShiftTwistedConjClassesEquiv`: the bijection of the `F`-twisted conjugacy classes
  of `H ^ d` with the `τ`-twisted conjugacy classes of `H`, given by the norm. Its inverse sends the
  class of `a` to the class of `(a, 1, …, 1)`.
* `TauCeti.cyclicShiftStabilizerEquiv`: the isomorphism of the `F`-twisted centralizer of `b` with
  the `τ`-twisted centralizer of `N b`, given by the projection to the factor `0`.

## Main results

* `TauCeti.cyclicTwistedNorm_const`: for a constant family `σ`, the norm is
  `MonoidHom.twistedProd`. The composite is then `σ ^ d` by `Fin.partialProd_const`.
* `TauCeti.cyclicTwistedNorm_mul_mul_cyclicShift_inv`: the norm carries `F`-twisted conjugation by
  `g` to `τ`-twisted conjugation by `g 0`.
* `TauCeti.existsUnique_mul_mul_cyclicShift_inv_eq`: each `h` which conjugates `N b` to `N c` is the
  entry `g 0` of exactly one `g` which conjugates `b` to `c`.
* `TauCeti.map_cyclicShiftTwistedConjClassesEquiv`: the bijection of classes is natural for families
  of homomorphisms which intertwine two families of endomorphisms. In particular, it is compatible
  with a change of the identifications of the factors.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  Section 6.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

open MonoidHom

namespace TauCeti

section Shift

variable {M N : Type*} [MulOneClass M] [MulOneClass N] {n : ℕ}

/-- The **cyclic shift** `(x₀, …, x_{n-1}) ↦ (θ₀ x₁, …, θ_{n-2} x_{n-1}, θ_{n-1} x₀)` of `n` copies
of `M` along endomorphisms `θ₀, …, θ_{n-1}` of `M`. -/
def cyclicShift (θ : Fin n → Monoid.End M) : (Fin n → M) →* (Fin n → M) :=
  (MonoidHom.piMap θ).comp (funLeftMonoidHom M (finRotate n))

/-- The entry of the cyclic shift at `i` is the image of the next entry under `θ i`. -/
@[simp]
theorem cyclicShift_apply (θ : Fin n → Monoid.End M) (x : Fin n → M) (i : Fin n) :
    cyclicShift θ x i = θ i (x (finRotate n i)) :=
  congrArg (θ i) (congrFun (funLeftMonoidHom_apply M (finRotate n) x) i)

/-- If `κ i` intertwines `θ i` with `θ' i` for each step `i ↦ i + 1` of the cycle, then the product
of the `κ i` intertwines the cyclic shifts. -/
theorem piMap_comp_cyclicShift {κ : Fin n → M →* N} {θ : Fin n → Monoid.End M}
    {θ' : Fin n → Monoid.End N}
    (hκ : ∀ i, (κ i).comp (θ i) = (θ' i).comp (κ (finRotate n i))) :
    (MonoidHom.piMap κ).comp (cyclicShift θ) = (cyclicShift θ').comp (MonoidHom.piMap κ) := by
  refine MonoidHom.ext fun x ↦ funext fun i ↦ ?_
  rw [comp_apply, comp_apply, piMap_apply, cyclicShift_apply, cyclicShift_apply, piMap_apply]
  exact DFunLike.congr_fun (hκ i) _

end Shift

/-- Continue a cyclic tuple by its entry at `0`. The entry after `i` is then the next entry of the
cycle. -/
private theorem snoc_zero_succ {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (Fin.snoc x (x 0) : Fin (n + 2) → α) i.succ = x (finRotate (n + 1) i) := by
  induction i using Fin.lastCases with
  | last => rw [finRotate_last, Fin.succ_last, Fin.snoc_last]
  | cast i => rw [finRotate_apply, Fin.coeSucc_eq_succ, Fin.succ_castSucc, Fin.snoc_castSucc]

section Norm

variable {M N : Type*} [Monoid M] [Monoid N] {n : ℕ}

/-- The **cyclic twisted norm** `b₀ * θ₀ b₁ * ⋯ * (θ₀ ∘ ⋯ ∘ θ_{n-2}) b_{n-1}` of a tuple,
for endomorphisms `θ₀, …, θ_{n-1}`. The last endomorphism does not occur in it. -/
def cyclicTwistedNorm (θ : Fin n → Monoid.End M) (b : Fin n → M) : M :=
  (List.ofFn fun i ↦ Fin.partialProd θ i.castSucc (b i)).prod

/-- The defining formula of the cyclic norm, as the product of a list. -/
theorem cyclicTwistedNorm_def (θ : Fin n → Monoid.End M) (b : Fin n → M) :
    cyclicTwistedNorm θ b = (List.ofFn fun i ↦ Fin.partialProd θ i.castSucc (b i)).prod :=
  (rfl)

/-- For a constant family `σ`, the cyclic norm is the twisted product
`b₀ * σ b₁ * ⋯ * σ ^ (n-1) b_{n-1}`. -/
@[simp]
theorem cyclicTwistedNorm_const (σ : Monoid.End M) (b : Fin n → M) :
    cyclicTwistedNorm (fun _ ↦ σ) b = MonoidHom.twistedProd σ b := by
  simp only [cyclicTwistedNorm_def, Fin.partialProd_const, Monoid.End.coe_pow, Fin.val_castSucc]
  exact (twistedProd_def σ b).symm

/-- The cyclic norm of a tuple whose only nontrivial entry is the first one is that entry. -/
@[simp]
theorem cyclicTwistedNorm_mulSingle_zero (θ : Fin (n + 1) → Monoid.End M) (a : M) :
    cyclicTwistedNorm θ (Pi.mulSingle 0 a) = a := by
  simp [cyclicTwistedNorm_def, List.ofFn_succ]

/-- Partial composites of two intertwined families: `κ 0` intertwines the composites of the first
`j` steps with the homomorphism at the end of these steps. -/
private theorem apply_partialProd {κ : Fin (n + 1) → M →* N} {θ : Fin (n + 1) → Monoid.End M}
    {θ' : Fin (n + 1) → Monoid.End N}
    (hκ : ∀ i, (κ i).comp (θ i) = (θ' i).comp (κ (finRotate (n + 1) i))) (j : Fin (n + 2))
    (x : M) : κ 0 (Fin.partialProd θ j x) =
      Fin.partialProd θ' j ((Fin.snoc κ (κ 0) : Fin (n + 2) → M →* N) j x) := by
  induction j using Fin.induction generalizing x with
  | zero =>
    rw [Fin.partialProd_zero, Fin.partialProd_zero, Fin.snoc_apply_zero, Monoid.End.coe_one,
      Monoid.End.coe_one, id_eq, id_eq]
  | succ i ih =>
    have h : κ i (θ i x) = θ' i (κ (finRotate (n + 1) i) x) := DFunLike.congr_fun (hκ i) x
    rw [Fin.partialProd_succ, Fin.partialProd_succ, Monoid.End.coe_mul, Monoid.End.coe_mul,
      Function.comp_apply, Function.comp_apply, ih, Fin.snoc_castSucc, h, snoc_zero_succ]

/-- If the `κ i` intertwine the endomorphisms `θ i` with the `θ' i` around the cycle, then `κ 0`
intertwines their composites. -/
theorem comp_partialProd_last {κ : Fin (n + 1) → M →* N} {θ : Fin (n + 1) → Monoid.End M}
    {θ' : Fin (n + 1) → Monoid.End N}
    (hκ : ∀ i, (κ i).comp (θ i) = (θ' i).comp (κ (finRotate (n + 1) i))) :
    (κ 0).comp (Fin.partialProd θ (Fin.last (n + 1)) : Monoid.End M) =
      MonoidHom.comp (Fin.partialProd θ' (Fin.last (n + 1)) : Monoid.End N) (κ 0) :=
  MonoidHom.ext fun x ↦ by
    have h := apply_partialProd hκ (Fin.last (n + 1)) x
    rw [Fin.snoc_last] at h
    -- Both sides of `h` are the values of the two composites at `x`.
    exact h

/-- If the `κ i` intertwine the endomorphisms `θ i` with the `θ' i` around the cycle, then they
carry cyclic norms to cyclic norms. -/
theorem map_cyclicTwistedNorm {κ : Fin (n + 1) → M →* N} {θ : Fin (n + 1) → Monoid.End M}
    {θ' : Fin (n + 1) → Monoid.End N}
    (hκ : ∀ i, (κ i).comp (θ i) = (θ' i).comp (κ (finRotate (n + 1) i))) (b : Fin (n + 1) → M) :
    κ 0 (cyclicTwistedNorm θ b) = cyclicTwistedNorm θ' (MonoidHom.piMap κ b) := by
  simp only [cyclicTwistedNorm_def, map_list_prod, List.map_ofFn, Function.comp_def,
    apply_partialProd hκ, Fin.snoc_castSucc, piMap_apply]

end Norm

variable {H : Type*} [Group H]

/-- Changing the entries of a tuple by `b i ↦ u i * b i * (θ i (u (i + 1)))⁻¹` changes the cyclic
norm only through the first and the last entry of `u`: the inner factors cancel. -/
theorem cyclicTwistedNorm_mul_mul_map_inv {n : ℕ} (θ : Fin n → Monoid.End H) (u : Fin (n + 1) → H)
    (b : Fin n → H) :
    cyclicTwistedNorm θ (fun i ↦ u i.castSucc * b i * (θ i (u i.succ))⁻¹) =
      u 0 * cyclicTwistedNorm θ b * (Fin.partialProd θ (Fin.last n) (u (Fin.last n)))⁻¹ := by
  simpa only [cyclicTwistedNorm_def, map_mul, map_inv, Fin.partialProd_succ, Fin.partialProd_zero,
    Monoid.End.coe_mul, Monoid.End.coe_one, Function.comp_apply, id_eq] using
    List.prod_ofFn_mul_mul_inv (fun j ↦ Fin.partialProd θ j (u j))
      fun i ↦ Fin.partialProd θ i.castSucc (b i)

variable {n : ℕ} {θ : Fin (n + 1) → Monoid.End H} {τ : H →* H}

/-- Let `τ` be the composite of the `θ i` around the cycle. The cyclic norm carries twisted
conjugation by `g` for the cyclic shift to twisted conjugation by `g 0` for `τ`. -/
theorem cyclicTwistedNorm_mul_mul_cyclicShift_inv (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    (g b : Fin (n + 1) → H) :
    cyclicTwistedNorm θ (g * b * (cyclicShift θ g)⁻¹) =
      g 0 * cyclicTwistedNorm θ b * (τ (g 0))⁻¹ := by
  subst hτ
  -- Continue `g` by `g 0` at the position `n + 1`, so that the factors telescope.
  have h := cyclicTwistedNorm_mul_mul_map_inv θ (Fin.snoc g (g 0) : Fin (n + 2) → H) b
  simp only [Fin.snoc_castSucc, snoc_zero_succ, Fin.snoc_last, Fin.snoc_apply_zero] at h
  refine Eq.trans (congrArg _ (funext fun i ↦ ?_)) h
  rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, cyclicShift_apply]

/-- A tuple `u` which conjugates `b` to `c` step by step is determined by its last entry, and this
entry is arbitrary. -/
private theorem existsUnique_mul_mul_map_inv_eq {m : ℕ} (θ : Fin m → Monoid.End H) (b c : Fin m → H)
    (h : H) : ∃! u : Fin (m + 1) → H,
      u (Fin.last m) = h ∧ ∀ i, u i.castSucc * b i * (θ i (u i.succ))⁻¹ = c i := by
  -- The equation at `i` gives `u i` from `u (i + 1)`.
  refine ⟨fun j ↦ Fin.reverseInduction (motive := fun _ ↦ H) h
    (fun i x ↦ c i * θ i x * (b i)⁻¹) j, ⟨by simp, fun i ↦ by simp⟩, fun u ⟨hu, hu'⟩ ↦ ?_⟩
  funext j
  induction j using Fin.reverseInduction with
  | last => simp [hu]
  | cast i ih =>
    rw [Fin.reverseInduction_castSucc, ← ih, ← hu' i]
    simp

/-- Let `τ` be the composite of the `θ i` around the cycle, and let `h` conjugate the cyclic norm of
`b` to the cyclic norm of `c`, for conjugation twisted by `τ`. Then there is exactly one `g` with
`g 0 = h` which conjugates `b` to `c`, for conjugation twisted by the cyclic shift. -/
theorem existsUnique_mul_mul_cyclicShift_inv_eq (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    {b c : Fin (n + 1) → H} {h : H}
    (hh : h * cyclicTwistedNorm θ b * (τ h)⁻¹ = cyclicTwistedNorm θ c) :
    ∃! g : Fin (n + 1) → H, g 0 = h ∧ g * b * (cyclicShift θ g)⁻¹ = c := by
  subst hτ
  obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ := existsUnique_mul_mul_map_inv_eq θ b c h
  -- The condition on the norms closes the cycle.
  have hu0 : u 0 = h := by
    have hN := cyclicTwistedNorm_mul_mul_map_inv θ u b
    rw [funext hu', ← hh, hu] at hN
    exact (mul_right_cancel (mul_right_cancel hN)).symm
  have hsnoc : (Fin.snoc (Fin.init u) (Fin.init u 0) : Fin (n + 2) → H) = u := by
    have h0 : Fin.init u 0 = u (Fin.last (n + 1)) := hu0.trans hu.symm
    rw [h0, Fin.snoc_init_self]
  refine ⟨Fin.init u, ⟨hu0, funext fun i ↦ ?_⟩, fun g ⟨hg0, hg⟩ ↦ ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, cyclicShift_apply,
      ← snoc_zero_succ (Fin.init u) i, hsnoc]
    exact hu' i
  · have hs : (Fin.snoc g (g 0) : Fin (n + 2) → H) = u :=
      huniq _ ⟨by rw [Fin.snoc_last, hg0], fun i ↦ by
        rw [Fin.snoc_castSucc, snoc_zero_succ, ← hg, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
          cyclicShift_apply]⟩
    rw [← hs, Fin.init_snoc]

/-- **Twisted conjugacy classes of a cyclic product.** Let `τ` be the composite of the `θ i` around
the cycle. The cyclic norm is a bijection from the conjugacy classes of `H ^ (n + 1)` twisted by the
cyclic shift along `θ` to the conjugacy classes of `H` twisted by `τ`. The inverse sends the class
of `a` to the class of `(a, 1, …, 1)`. -/
def cyclicShiftTwistedConjClassesEquiv (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ) :
    (cyclicShift θ).TwistedConjClasses ≃ τ.TwistedConjClasses where
  toFun := TwistedConjClasses.lift (fun b ↦ .mk τ (cyclicTwistedNorm θ b)) fun g b ↦ by
    rw [cyclicTwistedNorm_mul_mul_cyclicShift_inv hτ, TwistedConjClasses.mk_mul_mul_inv]
  invFun := TwistedConjClasses.lift (fun a ↦ .mk _ (Pi.mulSingle 0 a)) fun h a ↦ by
    obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_mul_mul_cyclicShift_inv_eq hτ (h := h)
      (b := Pi.mulSingle 0 a) (c := Pi.mulSingle 0 (h * a * (τ h)⁻¹))
      (by rw [cyclicTwistedNorm_mulSingle_zero, cyclicTwistedNorm_mulSingle_zero])
    exact TwistedConjClasses.mk_eq_mk_iff.mpr ⟨g, hg⟩
  left_inv c := by
    obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_mul_mul_cyclicShift_inv_eq hτ (h := 1)
      (b := b) (c := Pi.mulSingle 0 (cyclicTwistedNorm θ b)) (by simp)
    rw [TwistedConjClasses.lift_mk, TwistedConjClasses.lift_mk]
    exact TwistedConjClasses.mk_eq_mk_iff.mpr ⟨g, hg⟩
  right_inv c := by
    obtain ⟨a, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    rw [TwistedConjClasses.lift_mk, TwistedConjClasses.lift_mk, cyclicTwistedNorm_mulSingle_zero]

/-- The bijection sends the class of `b` to the class of its norm. -/
@[simp]
theorem cyclicShiftTwistedConjClassesEquiv_mk (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    (b : Fin (n + 1) → H) :
    cyclicShiftTwistedConjClassesEquiv hτ (.mk _ b) = .mk τ (cyclicTwistedNorm θ b) :=
  TwistedConjClasses.lift_mk _ _ b

/-- The inverse bijection sends the class of `a` to the class of `(a, 1, …, 1)`. -/
@[simp]
theorem cyclicShiftTwistedConjClassesEquiv_symm_mk (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    (a : H) :
    (cyclicShiftTwistedConjClassesEquiv hτ).symm (.mk τ a) = .mk _ (Pi.mulSingle 0 a) :=
  TwistedConjClasses.lift_mk _ _ a

/-- **Naturality.** Let the `κ i` intertwine the endomorphisms `θ i` with the `θ' i` around the
cycle, so that `κ 0` intertwines the composites `τ` and `τ'`. The maps which the product of the
`κ i` and `κ 0` induce on twisted conjugacy classes commute with the bijections given by the
norms. -/
theorem map_cyclicShiftTwistedConjClassesEquiv {H' : Type*} [Group H']
    {θ' : Fin (n + 1) → Monoid.End H'} {τ' : H' →* H'}
    (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    (hτ' : Fin.partialProd θ' (Fin.last (n + 1)) = τ') {κ : Fin (n + 1) → H →* H'}
    (hκ : ∀ i, (κ i).comp (θ i) = (θ' i).comp (κ (finRotate (n + 1) i)))
    (c : (cyclicShift θ).TwistedConjClasses) :
    TwistedConjClasses.map (κ 0) (hτ ▸ hτ' ▸ comp_partialProd_last hκ)
        (cyclicShiftTwistedConjClassesEquiv hτ c) =
      cyclicShiftTwistedConjClassesEquiv hτ'
        (TwistedConjClasses.map (MonoidHom.piMap κ) (piMap_comp_cyclicShift hκ) c) := by
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  simp only [cyclicShiftTwistedConjClassesEquiv_mk, TwistedConjClasses.map_mk,
    map_cyclicTwistedNorm hκ]

/-- **Twisted centralizers in a cyclic product.** Let `τ` be the composite of the `θ i` around the
cycle. The projection to the factor `0` is an isomorphism from the centralizer of `b` twisted by the
cyclic shift along `θ` to the centralizer of the cyclic norm of `b` twisted by `τ`. -/
noncomputable def cyclicShiftStabilizerEquiv (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    (b : Fin (n + 1) → H) :
    @MulAction.stabilizer _ _ _ (cyclicShift θ).twistedConjAction b ≃*
      @MulAction.stabilizer _ _ _ τ.twistedConjAction (cyclicTwistedNorm θ b) :=
  MulEquiv.ofBijective
    (((Pi.evalMonoidHom (fun _ ↦ H) 0).comp (Subgroup.subtype _)).codRestrict _ fun g ↦ by
      have hg := (mem_stabilizer_twistedConjAction_iff _ _ _).mp g.property
      rw [mem_stabilizer_twistedConjAction_iff]
      exact (cyclicTwistedNorm_mul_mul_cyclicShift_inv hτ g b).symm.trans (congrArg _ hg))
    ⟨fun g g' h ↦ by
      have hg := (mem_stabilizer_twistedConjAction_iff _ _ _).mp g.property
      have hg' := (mem_stabilizer_twistedConjAction_iff _ _ _).mp g'.property
      have h0 : (g : Fin (n + 1) → H) 0 = (g' : Fin (n + 1) → H) 0 := congrArg Subtype.val h
      have hN := (cyclicTwistedNorm_mul_mul_cyclicShift_inv hτ g' b).symm.trans (congrArg _ hg')
      exact Subtype.ext
        ((existsUnique_mul_mul_cyclicShift_inv_eq hτ hN).unique ⟨h0, hg⟩ ⟨rfl, hg'⟩),
    fun h ↦ by
      have hh := (mem_stabilizer_twistedConjAction_iff _ _ _).mp h.property
      obtain ⟨g, ⟨hg0, hg⟩, -⟩ := existsUnique_mul_mul_cyclicShift_inv_eq hτ hh
      exact ⟨⟨g, (mem_stabilizer_twistedConjAction_iff _ _ _).mpr hg⟩, Subtype.ext hg0⟩⟩

/-- The isomorphism of twisted centralizers is the projection to the factor `0`. -/
@[simp]
theorem coe_cyclicShiftStabilizerEquiv_apply (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    (b : Fin (n + 1) → H)
    (g : @MulAction.stabilizer _ _ _ (cyclicShift θ).twistedConjAction b) :
    (cyclicShiftStabilizerEquiv hτ b g : H) = (g : Fin (n + 1) → H) 0 :=
  (rfl)

/-- The factor `0` of the inverse isomorphism is the given element. The other factors are
determined by it. -/
@[simp]
theorem coe_cyclicShiftStabilizerEquiv_symm_apply_zero
    (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ) (b : Fin (n + 1) → H)
    (h : @MulAction.stabilizer _ _ _ τ.twistedConjAction (cyclicTwistedNorm θ b)) :
    ((cyclicShiftStabilizerEquiv hτ b).symm h : Fin (n + 1) → H) 0 = h := by
  rw [← coe_cyclicShiftStabilizerEquiv_apply hτ, MulEquiv.apply_symm_apply]

end TauCeti
