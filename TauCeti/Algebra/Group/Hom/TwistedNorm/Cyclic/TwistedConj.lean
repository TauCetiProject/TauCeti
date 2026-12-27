/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Take
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.Tuple
public import TauCeti.Algebra.Group.Pi.Lemmas
public import TauCeti.GroupTheory.TwistedConjClasses
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Twisted conjugation on a cyclic product of groups

Let `θ₀, …, θ_{d-1}` be endomorphisms of a group `H`, for a positive integer `d`. The *cyclic shift*
`F (x₀, …, x_{d-1}) = (θ₀ x₁, …, θ_{d-2} x_{d-1}, θ_{d-1} x₀)` is an endomorphism of `H ^ d`. This
file compares `F`-twisted conjugation on `H ^ d` with conjugation on `H` twisted by the composite
`τ = θ₀ ∘ ⋯ ∘ θ_{d-1}` around the cycle, through the *twisted product*
`N b = b₀ * θ₀ b₁ * ⋯ * (θ₀ ∘ ⋯ ∘ θ_{d-2}) b_{d-1}`. The elements which conjugate `b` to `c`
correspond to the elements which conjugate `N b` to `N c`, by the projection to the factor `0`.
So the twisted product is a bijection on twisted conjugacy classes, and the projection is an
isomorphism of twisted centralizers. The `θᵢ` need not be injective.

The motivation is a restriction of scalars `Res_{E/F} H` along an unramified extension `E / F` of
degree `d`. Its points over the completed maximal unramified extension of `F` are a product over the
`d` embeddings of `E`, and the factors are the points of the conjugates of `H`. The Frobenius of `F`
sends the factors to each other by `d` maps, which can be different, and their composite around the
cycle is the Frobenius of `E` on the factor `0`. After an identification of each factor with one
group, this is the cyclic shift along a family `θ`. A single endomorphism `σ` with `θᵢ = σ` for all
`i` need not exist, because the Frobenius of `E` need not be a `d`-th power. The decomposition of
the points is not proved here; for the points of a Weil restriction see
`TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj.WeilRestriction`.

In the statements about classes and centralizers `d = n + 1`, and the composite is a homomorphism
`τ` with `Fin.partialProd θ (Fin.last (n + 1)) = τ`, so that they apply to a given `τ`. For `d = 0`
the group `H ^ d` has one class, but conjugation twisted by the empty composite is ordinary
conjugation on `H`, which can have more classes.

## Main definitions

* `TauCeti.cyclicShift`: the endomorphism `F` of `H ^ d`.
* `TauCeti.familyTwistedProd`: the twisted product `N : H ^ d → H`.
* `TauCeti.cyclicShiftTwistedConjClassesEquiv`: the bijection of the `F`-twisted conjugacy classes
  of `H ^ d` with the `τ`-twisted conjugacy classes of `H`, given by the twisted product. Its
  inverse sends the class of `a` to the class of `(a, 1, …, 1)`.
* `TauCeti.cyclicShiftStabilizerEquiv`: the isomorphism of the `F`-twisted centralizer of `b` with
  the `τ`-twisted centralizer of `N b`, given by the projection to the factor `0`.

## Main results

* `TauCeti.familyTwistedProd_succ`, `TauCeti.familyTwistedProd_snoc`: the twisted product, split at
  the first or at the last entry.
* `Monoid.End.familyTwistedProd_const`: for a constant family `σ`, the twisted product is
  `MonoidHom.twistedProd`. The composite is then `σ ^ d` by `Fin.partialProd_const`.
* `TauCeti.familyTwistedProd_mul_mul_cyclicShift_inv`: the twisted product carries
  `F`-twisted conjugation by `g` to `τ`-twisted conjugation by `g 0`. For the twisted product of the
  first `i` entries, see `TauCeti.familyTwistedProd_take_mul_mul_cyclicShift_inv`, and for a
  constant family `MonoidHom.twistedProd_take_mul_mul_cyclicShift_inv`.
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

section TwistedProd

variable {M N : Type*} [Monoid M] [Monoid N] {n : ℕ}

/-- The **twisted product** `b₀ * θ₀ b₁ * ⋯ * (θ₀ ∘ ⋯ ∘ θ_{n-2}) b_{n-1}` of a tuple,
for endomorphisms `θ₀, …, θ_{n-1}`. The last endomorphism does not occur in it. -/
def familyTwistedProd (θ : Fin n → Monoid.End M) (b : Fin n → M) : M :=
  (List.ofFn fun i ↦ Fin.partialProd θ i.castSucc (b i)).prod

/-- The defining formula of the twisted product, as the product of a list. -/
theorem familyTwistedProd_def (θ : Fin n → Monoid.End M) (b : Fin n → M) :
    familyTwistedProd θ b = (List.ofFn fun i ↦ Fin.partialProd θ i.castSucc (b i)).prod :=
  (rfl)

/-- The twisted product of the empty tuple is `1`. -/
@[simp]
theorem familyTwistedProd_zero (θ : Fin 0 → Monoid.End M) (b : Fin 0 → M) :
    familyTwistedProd θ b = 1 := by
  simp [familyTwistedProd_def]

/-- The twisted product, split at the first entry. -/
theorem familyTwistedProd_succ (θ : Fin (n + 1) → Monoid.End M) (b : Fin (n + 1) → M) :
    familyTwistedProd θ b = b 0 * θ 0 (familyTwistedProd (Fin.tail θ) (Fin.tail b)) := by
  simp [familyTwistedProd_def, List.ofFn_succ, map_list_prod, List.map_ofFn, Function.comp_def,
    Fin.tail, Fin.partialProd_succ']

/-- The twisted product of a tuple with one more entry at the end: this entry is moved by the
composite of all the earlier endomorphisms. -/
theorem familyTwistedProd_snoc (θ : Fin n → Monoid.End M) (φ : Monoid.End M) (b : Fin n → M)
    (x : M) :
    familyTwistedProd (Fin.snoc θ φ : Fin (n + 1) → Monoid.End M) (Fin.snoc b x : Fin (n + 1) → M) =
      familyTwistedProd θ b * Fin.partialProd θ (Fin.last n) x := by
  rw [familyTwistedProd_def, familyTwistedProd_def, List.ofFn_succ_last]
  simp [← Fin.partialProd_init]

/-- For a constant family `σ`, the twisted product is `MonoidHom.twistedProd`:
`b₀ * σ b₁ * ⋯ * σ ^ (n-1) b_{n-1}`. -/
@[simp]
theorem _root_.Monoid.End.familyTwistedProd_const (σ : Monoid.End M) (b : Fin n → M) :
    TauCeti.familyTwistedProd (fun _ ↦ σ) b = MonoidHom.twistedProd σ b := by
  simp only [familyTwistedProd_def, Fin.partialProd_const, Monoid.End.coe_pow, Fin.val_castSucc]
  exact (twistedProd_def σ b).symm

/-- The twisted product of a tuple whose only nontrivial entry is the first one is that entry. -/
@[simp]
theorem familyTwistedProd_mulSingle_zero (θ : Fin (n + 1) → Monoid.End M) (a : M) :
    familyTwistedProd θ (Pi.mulSingle 0 a) = a := by
  simp [familyTwistedProd_def, List.ofFn_succ]

end TwistedProd

section Intertwine

variable {M N : Type*} [MulOne M] [MulOne N] {n : ℕ}

/-- A cyclic intertwining family, continued by `κ 0` after the last entry, intertwines the two
families step by step. -/
private theorem snoc_comp_eq {κ : Fin (n + 1) → M →* N} {θ : Fin (n + 1) → Monoid.End M}
    {θ' : Fin (n + 1) → Monoid.End N}
    (hκ : ∀ i, (κ i).comp (θ i) = (θ' i).comp (κ (finRotate (n + 1) i))) (i : Fin (n + 1)) :
    ((Fin.snoc κ (κ 0) : Fin (n + 2) → M →* N) i.castSucc).comp (θ i) =
      MonoidHom.comp (θ' i) ((Fin.snoc κ (κ 0) : Fin (n + 2) → M →* N) i.succ) := by
  rw [Fin.snoc_castSucc, Fin.snoc_self_zero_succ, ← finRotate_apply]
  exact hκ i

/-- If the `κ i` intertwine the endomorphisms `θ i` with the `θ' i` around the cycle, then `κ 0`
intertwines their composites. -/
theorem comp_partialProd_last {κ : Fin (n + 1) → M →* N} {θ : Fin (n + 1) → Monoid.End M}
    {θ' : Fin (n + 1) → Monoid.End N}
    (hκ : ∀ i, (κ i).comp (θ i) = (θ' i).comp (κ (finRotate (n + 1) i))) :
    (κ 0).comp (Fin.partialProd θ (Fin.last (n + 1)) : Monoid.End M) =
      MonoidHom.comp (Fin.partialProd θ' (Fin.last (n + 1)) : Monoid.End N) (κ 0) :=
  MonoidHom.ext fun x ↦ by
    have h := Fin.apply_partialProd_of_forall_comp_eq (snoc_comp_eq hκ) (Fin.last (n + 1)) x
    rw [Fin.snoc_apply_zero, Fin.snoc_last] at h
    -- Both sides of `h` are the values of the two composites at `x`.
    exact h

end Intertwine

section TwistedProdMap

variable {M N : Type*} [Monoid M] [Monoid N] {n : ℕ}

/-- If `κ i` intertwines `θ i` with `θ' i` for every `i` before the last index, then the `κ i`
carry twisted products to twisted products. -/
theorem map_familyTwistedProd {κ : Fin (n + 1) → M →* N} {θ : Fin (n + 1) → Monoid.End M}
    {θ' : Fin (n + 1) → Monoid.End N}
    (hκ : ∀ i : Fin n,
      (κ i.castSucc).comp (θ i.castSucc) = MonoidHom.comp (θ' i.castSucc) (κ i.succ))
    (b : Fin (n + 1) → M) :
    κ 0 (familyTwistedProd θ b) = familyTwistedProd θ' (MonoidHom.piMap κ b) := by
  have h (i : Fin (n + 1)) (x : M) : κ 0 (Fin.partialProd θ i.castSucc x) =
      Fin.partialProd θ' i.castSucc (κ i x) := by
    have h := Fin.apply_partialProd_of_forall_comp_eq (θ := Fin.init θ) (θ' := Fin.init θ') hκ i x
    rwa [Fin.partialProd_init, Fin.partialProd_init] at h
  simp only [familyTwistedProd_def, map_list_prod, List.map_ofFn, Function.comp_def, h,
    piMap_apply]

end TwistedProdMap

variable {H : Type*} [Group H]

/-- Changing the entries of a tuple by `b i ↦ u i * b i * (θ i (u (i + 1)))⁻¹` changes the
twisted product only through the first and the last entry of `u`: the inner factors cancel. -/
theorem familyTwistedProd_mul_mul_map_inv {n : ℕ} (θ : Fin n → Monoid.End H) (u : Fin (n + 1) → H)
    (b : Fin n → H) :
    familyTwistedProd θ (fun i ↦ u i.castSucc * b i * (θ i (u i.succ))⁻¹) =
      u 0 * familyTwistedProd θ b * (Fin.partialProd θ (Fin.last n) (u (Fin.last n)))⁻¹ := by
  simpa only [familyTwistedProd_def, map_mul, map_inv, Fin.partialProd_succ, Fin.partialProd_zero,
    Monoid.End.coe_mul, Monoid.End.coe_one, Function.comp_apply, id_eq] using
    List.prod_ofFn_mul_mul_inv (fun j ↦ Fin.partialProd θ j (u j))
      fun i ↦ Fin.partialProd θ i.castSucc (b i)

variable {n : ℕ} {θ : Fin (n + 1) → Monoid.End H} {τ : H →* H}

variable (θ) in
/-- Twisted conjugation by `g` for the cyclic shift changes the twisted product `N_i` of the first
`i` entries to `g 0 * N_i * ((θ₀ ∘ ⋯ ∘ θ_{i-1}) (g i))⁻¹`, where `g (n + 1)` means `g 0`. -/
theorem familyTwistedProd_take_mul_mul_cyclicShift_inv (g b : Fin (n + 1) → H) (i : Fin (n + 2)) :
    familyTwistedProd (Fin.take i i.is_le θ) (Fin.take i i.is_le (g * b * (cyclicShift θ g)⁻¹)) =
      g 0 * familyTwistedProd (Fin.take i i.is_le θ) (Fin.take i i.is_le b) *
        (Fin.partialProd θ i ((Fin.snoc g (g 0) : Fin (n + 2) → H) i))⁻¹ := by
  -- Continue `g` by `g 0` at the position `n + 1`, so that the factors telescope.
  have h := familyTwistedProd_mul_mul_map_inv (Fin.take i i.is_le θ)
    (Fin.take (i + 1) i.is_lt (Fin.snoc g (g 0) : Fin (n + 2) → H)) (Fin.take i i.is_le b)
  have hθ : Fin.partialProd (Fin.take i i.is_le θ) (Fin.last i) = Fin.partialProd θ i := by
    rw [Fin.partialProd_last_eq_prod_ofFn, Fin.ofFn_take_eq_take_ofFn, Fin.partialProd]
  have hcast (j : Fin i) : j.castSucc.castLE i.is_lt = (j.castLE i.is_le).castSucc := Fin.ext rfl
  have hlast : (Fin.last i).castLE i.is_lt = i := Fin.ext rfl
  simp only [Fin.take_apply, hcast, Fin.castLE_succ, Fin.castLE_zero, hlast, hθ, Fin.snoc_castSucc,
    Fin.snoc_self_zero_succ, Fin.snoc_apply_zero] at h
  refine Eq.trans (congrArg _ (funext fun j ↦ ?_)) h
  rw [Fin.take_apply, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, cyclicShift_apply, finRotate_apply]

/-- For the cyclic shift along one endomorphism `σ`, twisted conjugation by `g` changes the twisted
product `N_i` of the first `i` entries to `g 0 * N_i * (σ ^ i (g i))⁻¹`, where `g (n + 1)` means
`g 0`. -/
theorem _root_.MonoidHom.twistedProd_take_mul_mul_cyclicShift_inv (σ : H →* H)
    (g b : Fin (n + 1) → H) (i : Fin (n + 2)) :
    σ.twistedProd (Fin.take i i.is_le (g * b * (cyclicShift (fun _ ↦ σ) g)⁻¹)) =
      g 0 * σ.twistedProd (Fin.take i i.is_le b) *
        (σ^[i] ((Fin.snoc g (g 0) : Fin (n + 2) → H) i))⁻¹ := by
  let σ' : Monoid.End H := σ
  have h := familyTwistedProd_take_mul_mul_cyclicShift_inv (fun _ ↦ σ') g b i
  have hσ : Fin.take i i.is_le (fun _ : Fin (n + 1) ↦ σ') = fun _ ↦ σ' :=
    funext fun _ ↦ Fin.take_apply _ _ _ _
  rw [hσ, Monoid.End.familyTwistedProd_const, Monoid.End.familyTwistedProd_const,
    Fin.partialProd_const, Monoid.End.coe_pow] at h
  -- `σ'` is `σ`, regarded as an element of `Monoid.End H`.
  exact h

/-- Let `τ` be the composite of the `θ i` around the cycle. The twisted product carries twisted
conjugation by `g` for the cyclic shift to twisted conjugation by `g 0` for `τ`. -/
theorem familyTwistedProd_mul_mul_cyclicShift_inv (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    (g b : Fin (n + 1) → H) :
    familyTwistedProd θ (g * b * (cyclicShift θ g)⁻¹) =
      g 0 * familyTwistedProd θ b * (τ (g 0))⁻¹ := by
  subst hτ
  have h := familyTwistedProd_take_mul_mul_cyclicShift_inv θ g b (Fin.last (n + 1))
  rw [Fin.snoc_last] at h
  simp only [Fin.val_last, Fin.take_eq_self] at h
  -- The composite is an element of `Monoid.End H` in `h` and a homomorphism `H →* H` in the goal.
  exact h

/-- A tuple `u` which conjugates `b` to `c` step by step is determined by its last entry, and this
entry is arbitrary. -/
private theorem existsUnique_mul_mul_map_inv_eq {m : ℕ} (θ : Fin m → Monoid.End H) (b c : Fin m → H)
    (h : H) : ∃! u : Fin (m + 1) → H,
      u (Fin.last m) = h ∧ ∀ i, u i.castSucc * b i * (θ i (u i.succ))⁻¹ = c i := by
  have key (u : Fin (m + 1) → H) (i : Fin m) :
      u i.castSucc = c i * θ i (u i.succ) * (b i)⁻¹ ↔
        u i.castSucc * b i * (θ i (u i.succ))⁻¹ = c i := by
    rw [eq_mul_inv_iff_mul_eq, ← mul_inv_eq_iff_eq_mul]
  simpa only [key] using Fin.existsUnique_last_eq_and_forall_castSucc_eq (α := fun _ ↦ H) h
    fun i x ↦ c i * θ i x * (b i)⁻¹

/-- Let `τ` be the composite of the `θ i` around the cycle, and let `h` conjugate the twisted
product of `b` to the twisted product of `c`, for conjugation twisted by `τ`. Then there is exactly
one `g` with `g 0 = h` which conjugates `b` to `c`, for conjugation twisted by the cyclic shift. -/
theorem existsUnique_mul_mul_cyclicShift_inv_eq (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    {b c : Fin (n + 1) → H} {h : H}
    (hh : h * familyTwistedProd θ b * (τ h)⁻¹ = familyTwistedProd θ c) :
    ∃! g : Fin (n + 1) → H, g 0 = h ∧ g * b * (cyclicShift θ g)⁻¹ = c := by
  subst hτ
  obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ := existsUnique_mul_mul_map_inv_eq θ b c h
  -- The condition on the twisted products closes the cycle.
  have hu0 : u 0 = h := by
    have hN := familyTwistedProd_mul_mul_map_inv θ u b
    rw [funext hu', ← hh, hu] at hN
    exact (mul_right_cancel (mul_right_cancel hN)).symm
  have hsnoc : (Fin.snoc (Fin.init u) (Fin.init u 0) : Fin (n + 2) → H) = u := by
    have h0 : Fin.init u 0 = u (Fin.last (n + 1)) := hu0.trans hu.symm
    rw [h0, Fin.snoc_init_self]
  refine ⟨Fin.init u, ⟨hu0, funext fun i ↦ ?_⟩, fun g ⟨hg0, hg⟩ ↦ ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, cyclicShift_apply, finRotate_apply,
      ← Fin.snoc_self_zero_succ (Fin.init u) i, hsnoc]
    exact hu' i
  · have hs : (Fin.snoc g (g 0) : Fin (n + 2) → H) = u :=
      huniq _ ⟨by rw [Fin.snoc_last, hg0], fun i ↦ by
        rw [Fin.snoc_castSucc, Fin.snoc_self_zero_succ, ← hg, Pi.mul_apply, Pi.mul_apply,
          Pi.inv_apply, cyclicShift_apply, finRotate_apply]⟩
    rw [← hs, Fin.init_snoc]

/-- **Twisted conjugacy classes of a cyclic product.** Let `τ` be the composite of the `θ i` around
the cycle. The twisted product is a bijection from the conjugacy classes of `H ^ (n + 1)` twisted by
the cyclic shift along `θ` to the conjugacy classes of `H` twisted by `τ`. The inverse sends the
class of `a` to the class of `(a, 1, …, 1)`. -/
def cyclicShiftTwistedConjClassesEquiv (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ) :
    (cyclicShift θ).TwistedConjClasses ≃ τ.TwistedConjClasses where
  toFun := TwistedConjClasses.lift (fun b ↦ .mk τ (familyTwistedProd θ b)) fun g b ↦ by
    rw [familyTwistedProd_mul_mul_cyclicShift_inv hτ, TwistedConjClasses.mk_mul_mul_inv]
  invFun := TwistedConjClasses.lift (fun a ↦ .mk _ (Pi.mulSingle 0 a)) fun h a ↦ by
    obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_mul_mul_cyclicShift_inv_eq hτ (h := h)
      (b := Pi.mulSingle 0 a) (c := Pi.mulSingle 0 (h * a * (τ h)⁻¹))
      (by rw [familyTwistedProd_mulSingle_zero, familyTwistedProd_mulSingle_zero])
    exact TwistedConjClasses.mk_eq_mk_iff.mpr ⟨g, hg⟩
  left_inv c := by
    obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_mul_mul_cyclicShift_inv_eq hτ (h := 1)
      (b := b) (c := Pi.mulSingle 0 (familyTwistedProd θ b)) (by simp)
    rw [TwistedConjClasses.lift_mk, TwistedConjClasses.lift_mk]
    exact TwistedConjClasses.mk_eq_mk_iff.mpr ⟨g, hg⟩
  right_inv c := by
    obtain ⟨a, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    rw [TwistedConjClasses.lift_mk, TwistedConjClasses.lift_mk, familyTwistedProd_mulSingle_zero]

/-- The bijection sends the class of `b` to the class of its twisted product. -/
@[simp]
theorem cyclicShiftTwistedConjClassesEquiv_mk (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    (b : Fin (n + 1) → H) :
    cyclicShiftTwistedConjClassesEquiv hτ (.mk _ b) = .mk τ (familyTwistedProd θ b) :=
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
twisted products. -/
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
    map_familyTwistedProd (κ := κ) (θ := θ) (θ' := θ')
      fun i ↦ by rw [← Fin.coeSucc_eq_succ, ← finRotate_apply]; exact hκ i.castSucc]

/-- **Twisted centralizers in a cyclic product.** Let `τ` be the composite of the `θ i` around the
cycle. The projection to the factor `0` is an isomorphism from the centralizer of `b` twisted by the
cyclic shift along `θ` to the centralizer of the twisted product of `b` twisted by `τ`. -/
noncomputable def cyclicShiftStabilizerEquiv (hτ : Fin.partialProd θ (Fin.last (n + 1)) = τ)
    (b : Fin (n + 1) → H) :
    @MulAction.stabilizer _ _ _ (cyclicShift θ).twistedConjAction b ≃*
      @MulAction.stabilizer _ _ _ τ.twistedConjAction (familyTwistedProd θ b) :=
  MulEquiv.ofBijective
    (((Pi.evalMonoidHom (fun _ ↦ H) 0).comp (Subgroup.subtype _)).codRestrict _ fun g ↦ by
      have hg := (mem_stabilizer_twistedConjAction_iff _ _ _).mp g.property
      rw [mem_stabilizer_twistedConjAction_iff]
      exact (familyTwistedProd_mul_mul_cyclicShift_inv hτ g b).symm.trans (congrArg _ hg))
    ((Function.bijective_iff_existsUnique _).mpr fun h ↦ by
      have hh := (mem_stabilizer_twistedConjAction_iff _ _ _).mp h.property
      obtain ⟨g, ⟨hg0, hg⟩, huniq⟩ := existsUnique_mul_mul_cyclicShift_inv_eq hτ hh
      refine ⟨⟨g, (mem_stabilizer_twistedConjAction_iff _ _ _).mpr hg⟩, Subtype.ext hg0,
        fun g' hg' ↦ Subtype.ext (huniq _ ⟨congrArg Subtype.val hg', ?_⟩)⟩
      exact (mem_stabilizer_twistedConjAction_iff _ _ _).mp g'.property)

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
    (h : @MulAction.stabilizer _ _ _ τ.twistedConjAction (familyTwistedProd θ b)) :
    ((cyclicShiftStabilizerEquiv hτ b).symm h : Fin (n + 1) → H) 0 = h := by
  rw [← coe_cyclicShiftStabilizerEquiv_apply hτ, MulEquiv.apply_symm_apply]

end TauCeti
