/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sum
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Unknot

/-!
# The surgery mapping cone of the Borromean knots

The boundary of the disc bundle of Euler number `n` over a closed oriented surface `Σ` of genus `g`
is the circle bundle of Euler number `n` over `Σ`. It is the plumbed manifold of a graph with a
single vertex of genus `g` and framing `n`, and it is the `n`-surgery on the **Borromean knot**
`B_g ⊆ #²ᵍ (S¹ × S²)`: the connected sum of `g` copies of the Borromean rings along one component,
with zero-surgery on the `2 g` other components. This file constructs the completed surgery mapping
cone of `B_g`; for `g = 0` it is the cone of the unknot (`TauCeti.unknotSurgeryConeMap`).

**The knot complex.** Ozsváth and Szabó compute it over `ℤ`: `CFK^∞(B_g) = Λ^* H¹(Σ) ⊗ ℤ[U, U⁻¹]`
with zero differential, where `Λ^k H¹(Σ)` has Alexander grading `k - g`. Over `𝔽₂` a symplectic
basis `a_i, b_i` of `H¹(Σ)` gives the monomial basis `x_S` of `Λ^* H¹(Σ)`, indexed by the sets `S`
of basis elements. Here the handles are indexed by a finite type `ι`, `a_i` and `b_i` are
`Sum.inl i` and `Sum.inr i` in `ι ⊕ ι`, and the Alexander grading of `x_S` is `|S| - |ι|`
(`TauCeti.borromeanAlexander`).

**The flip.** The horizontal maps of the surgery cone involve the homotopy equivalence between the
complexes of the two basepoints. Over `𝔽₂` it is the only isomorphism commuting with `U` and with
`H₁(Σ)`, and it exchanges the two filtrations; it is the Hodge star composed with the rotation
`a_i ↔ b_i`. On the monomial basis it sends `x_S` to `U ^ (-A(S)) x_{S*}`, where `S*` contains `a_i`
exactly when `S` does not contain `b_i`, and `b_i` exactly when `S` does not contain `a_i`
(`TauCeti.borromeanFlip`). So in a handle it fixes `a_i` and `b_i` and exchanges `1` with `a_i b_i`,
and `A(S*) = -A(S)` (`TauCeti.borromeanAlexander_borromeanFlip`). Over `ℤ` the equivalence is not
monomial up to sign in this way, and the complexes below are models of the knot complexes for
`R = 𝔽₂` only; the definitions and the algebra make sense over any commutative ring.

**The cone.** As for every knot, the subcomplex `A_s = C{max(i, j - s) ≤ 0}` is free over `𝔽₂[U]` on
one cell for each `S`, the vertical map multiplies the coordinate at `S` by `U ^ max(A(S) - s, 0)`
and the horizontal map multiplies it by `U ^ max(s - A(S), 0)` and moves it to `S*`. Completing over
power series, all `𝔄_s` and `𝔅_s` are the families `Finset (ι ⊕ ι) → R⟦U⟧`, with zero differential,
and `𝔻 = ∏ v_s + ∏ h_s` (`TauCeti.surgeryConeMap`) is `TauCeti.borromeanSurgeryConeMap`, with

`(𝔻 a)_{t, S} = U ^ max(A(S) - t, 0) a_{t, S} + U ^ max(t - n + A(S), 0) a_{t - n, S*}`.

The knot complex is taken from the computation of Ozsváth and Szabó. That the surgery cone computes
the Heegaard Floer homology of the circle bundle is the integer surgery formula. Neither is
formalized here.

## Main definitions

* `TauCeti.borromeanAlexander S`: the Alexander grading `|S| - |ι|` of `x_S`.
* `TauCeti.borromeanFlip`: the involution `S ↦ S*`.
* `TauCeti.borromeanVerticalMap`, `TauCeti.borromeanHorizontalMap`: the maps `v_s` and `h_s`.
* `TauCeti.borromeanSurgeryConeMap R ι n`: the map `𝔻` of the completed `n`-surgery cone.

## Main results

* `TauCeti.borromeanSurgeryConeMap_apply`: the formula for `𝔻`.
* `TauCeti.X_pow_dvd_borromeanSurgeryConeMap_apply`: the coordinate of `𝔻 a` at `(t, S)` is
  divisible by `U ^ max(A(S) - max(t, n - t), 0)`.
* `TauCeti.borromeanSurgeryConeMap_apply_of_isEmpty`: in genus zero, `𝔻` is the map of the unknot.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  58–116, [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), Section 9 (the knot complex of
  the Borromean knots, and the action of `H₁(Σ)`).
* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300), Section 5.2 (the flip
  over `𝔽₂`, and the surgery cone of circle bundles over surfaces).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the completed mapping cone over power
  series, in the minus convention).
-/

public section

open PowerSeries

namespace TauCeti

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-! ### Alexander gradings and the vertical maps -/

/-- The Alexander grading `|S| - g` of the monomial `x_S` of the knot complex of the Borromean knot
of genus `g = |ι|`, for a set `S` of basis elements `a_i = Sum.inl i` and `b_i = Sum.inr i` of
`H¹(Σ)`. -/
def borromeanAlexander (S : Finset (ι ⊕ ι)) : ℤ := S.card - Fintype.card ι

theorem borromeanAlexander_def (S : Finset (ι ⊕ ι)) :
    borromeanAlexander S = S.card - Fintype.card ι :=
  (rfl)

theorem neg_card_le_borromeanAlexander (S : Finset (ι ⊕ ι)) :
    -(Fintype.card ι : ℤ) ≤ borromeanAlexander S := by
  rw [borromeanAlexander_def]
  omega

theorem borromeanAlexander_le_card (S : Finset (ι ⊕ ι)) :
    borromeanAlexander S ≤ Fintype.card ι := by
  have := S.card_le_univ
  rw [Fintype.card_sum] at this
  rw [borromeanAlexander_def]
  omega

variable (R) in
/-- The vertical map `v_s : 𝔄_s → 𝔅_s` of the completed surgery mapping cone of the Borromean knot:
it multiplies the coordinate at `x_S` by `U ^ max(A(S) - s, 0)`. -/
noncomputable def borromeanVerticalMap (s : ℤ) :
    (Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] Finset (ι ⊕ ι) → R⟦X⟧ :=
  LinearMap.pi fun S => (X : R⟦X⟧) ^ (borromeanAlexander S - s).toNat • LinearMap.proj S

@[simp]
theorem borromeanVerticalMap_apply (s : ℤ) (a : Finset (ι ⊕ ι) → R⟦X⟧) (S : Finset (ι ⊕ ι)) :
    borromeanVerticalMap R s a S = X ^ (borromeanAlexander S - s).toNat * a S := by
  simp [borromeanVerticalMap]

/-- The vertical maps are injective: they are multiplications by powers of `U`. -/
theorem borromeanVerticalMap_injective (s : ℤ) :
    Function.Injective (borromeanVerticalMap (ι := ι) R s) := fun a b hab => funext fun S =>
  X_pow_mul_cancel (by simpa using congrFun hab S)

variable [DecidableEq ι]

/-! ### The flip -/

theorem borromeanAlexander_insert {S : Finset (ι ⊕ ι)} {e : ι ⊕ ι} (he : e ∉ S) :
    borromeanAlexander (insert e S) = borromeanAlexander S + 1 := by
  rw [borromeanAlexander_def, borromeanAlexander_def, Finset.card_insert_of_notMem he]
  push_cast
  ring

theorem borromeanAlexander_erase {S : Finset (ι ⊕ ι)} {e : ι ⊕ ι} (he : e ∈ S) :
    borromeanAlexander (S.erase e) = borromeanAlexander S - 1 := by
  rw [eq_sub_iff_add_eq, ← borromeanAlexander_insert (Finset.notMem_erase e S),
    Finset.insert_erase he]

private theorem borromeanFlip_involutive :
    Function.Involutive fun S : Finset (ι ⊕ ι) => ({e | e.swap ∉ S} : Finset (ι ⊕ ι)) :=
  fun S => by ext; simp

/-- The involution `S ↦ S*` through which the flip of the knot complex of the Borromean knot acts
on the monomials `x_S`: `S*` consists of the basis elements whose symplectic partner is not in
`S`, where `a_i = Sum.inl i` and `b_i = Sum.inr i` are partners. -/
def borromeanFlip : Equiv.Perm (Finset (ι ⊕ ι)) :=
  borromeanFlip_involutive.toPerm _

@[simp]
theorem mem_borromeanFlip {S : Finset (ι ⊕ ι)} {e : ι ⊕ ι} : e ∈ borromeanFlip S ↔ e.swap ∉ S := by
  simp [borromeanFlip]

@[simp]
theorem borromeanFlip_borromeanFlip (S : Finset (ι ⊕ ι)) : borromeanFlip (borromeanFlip S) = S := by
  ext
  simp

@[simp]
theorem borromeanFlip_symm : (borromeanFlip (ι := ι)).symm = borromeanFlip :=
  Function.Involutive.toPerm_symm _

theorem borromeanFlip_insert (S : Finset (ι ⊕ ι)) (e : ι ⊕ ι) :
    borromeanFlip (insert e S) = (borromeanFlip S).erase e.swap := by
  ext x
  simp [← Sum.swap_inj (x := x) (y := e.swap)]

theorem borromeanFlip_erase (S : Finset (ι ⊕ ι)) (e : ι ⊕ ι) :
    borromeanFlip (S.erase e) = insert e.swap (borromeanFlip S) := by
  rw [← borromeanFlip.injective.eq_iff, borromeanFlip_insert]
  simp

/-- The flip reverses the Alexander grading. -/
@[simp]
theorem borromeanAlexander_borromeanFlip (S : Finset (ι ⊕ ι)) :
    borromeanAlexander (borromeanFlip S) = -borromeanAlexander S := by
  have h : borromeanFlip S = (S.map (Equiv.sumComm ι ι).toEmbedding)ᶜ := by
    ext x
    simp [Finset.mem_map_equiv]
  have hle := S.card_le_univ
  rw [Fintype.card_sum] at hle
  rw [borromeanAlexander_def, borromeanAlexander_def, h, Finset.card_compl, Finset.card_map,
    Fintype.card_sum, Nat.cast_sub hle]
  push_cast
  ring

/-- A monomial fixed by the flip has Alexander grading zero. -/
theorem borromeanAlexander_eq_zero_of_borromeanFlip_eq {S : Finset (ι ⊕ ι)}
    (hS : borromeanFlip S = S) : borromeanAlexander S = 0 := by
  have h := borromeanAlexander_borromeanFlip S
  rw [hS] at h
  omega

/-- A set fixed by the flip contains exactly one of `a_i` and `b_i` for each `i`, so there are
`2 ^ g` of them. -/
theorem card_filter_borromeanFlip_eq_self :
    (Finset.univ.filter fun S : Finset (ι ⊕ ι) => borromeanFlip S = S).card =
      2 ^ Fintype.card ι := by
  rw [← Fintype.card_finset, ← Finset.card_univ]
  refine Finset.card_nbij' (fun S => S.toLeft) (fun T => T.disjSum Tᶜ) (by simp)
    (fun T _ => ?_) (fun S hS => ?_) (fun T _ => Finset.toLeft_disjSum)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    ext (i | i) <;> simp
  · have h (e : ι ⊕ ι) : e ∈ S ↔ e.swap ∉ S := by
      rw [← mem_borromeanFlip, (Finset.mem_filter.1 hS).2]
    ext (i | i)
    · simp
    · simp [h (Sum.inr i)]

/-! ### The surgery mapping cone -/

variable (R) in
/-- The horizontal map `h_s : 𝔄_s → 𝔅_{s + n}` of the completed surgery mapping cone of the
Borromean knot: it multiplies the coordinate at `x_S` by `U ^ max(s - A(S), 0)` and moves it to
`x_{S*}`. So the coordinate of the image at `S` comes from `S*`, whose Alexander grading is
`-A(S)`. -/
noncomputable def borromeanHorizontalMap (s : ℤ) :
    (Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] Finset (ι ⊕ ι) → R⟦X⟧ :=
  LinearMap.pi fun S =>
    (X : R⟦X⟧) ^ (s + borromeanAlexander S).toNat • LinearMap.proj (borromeanFlip S)

@[simp]
theorem borromeanHorizontalMap_apply (s : ℤ) (a : Finset (ι ⊕ ι) → R⟦X⟧) (S : Finset (ι ⊕ ι)) :
    borromeanHorizontalMap R s a S =
      X ^ (s + borromeanAlexander S).toNat * a (borromeanFlip S) := by
  simp [borromeanHorizontalMap]

variable (R ι) in
/-- The map `𝔻 = ∏ v_s + ∏ h_s : ∏_s 𝔄_s → ∏_s 𝔅_s` of the completed `n`-surgery mapping cone of
the Borromean knot `B_g ⊆ #²ᵍ (S¹ × S²)` of genus `g = |ι|`, over `R⟦U⟧`. Every `𝔄_s` and `𝔅_s` has
zero differential, so the cone is `LinearMap.mappingCone 0 0 𝔻`. For `R = 𝔽₂` this is the surgery
cone of the circle bundle of Euler number `n` over a surface of genus `g`. -/
noncomputable def borromeanSurgeryConeMap (n : ℤ) :
    (ℤ → Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] ℤ → Finset (ι ⊕ ι) → R⟦X⟧ :=
  surgeryConeMap (A := fun _ : ℤ => Finset (ι ⊕ ι) → R⟦X⟧)
    (B := fun _ : ℤ => Finset (ι ⊕ ι) → R⟦X⟧) (n := n)
    (borromeanVerticalMap R) (borromeanHorizontalMap R)

/-- `𝔻` is the surgery cone map `TauCeti.surgeryConeMap` of the vertical maps `v_s` and the
horizontal maps `h_s`. -/
theorem borromeanSurgeryConeMap_def (n : ℤ) :
    borromeanSurgeryConeMap R ι n =
      surgeryConeMap (A := fun _ : ℤ => Finset (ι ⊕ ι) → R⟦X⟧)
        (B := fun _ : ℤ => Finset (ι ⊕ ι) → R⟦X⟧) (n := n)
        (borromeanVerticalMap R) (borromeanHorizontalMap R) := by
  rfl

/-- The component of `𝔻 a` at `t` is `v_t (a_t) + h_{t - n} (a_{t - n})`. -/
theorem borromeanSurgeryConeMap_eq_add (n : ℤ) (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) (t : ℤ) :
    borromeanSurgeryConeMap R ι n a t =
      borromeanVerticalMap R t (a t) + borromeanHorizontalMap R (t - n) (a (t - n)) := by
  have h := surgeryConeMap_apply_add (A := fun _ : ℤ => Finset (ι ⊕ ι) → R⟦X⟧)
    (B := fun _ : ℤ => Finset (ι ⊕ ι) → R⟦X⟧) (n := n)
    (borromeanVerticalMap R) (borromeanHorizontalMap R) a (t - n)
  rwa [sub_add_cancel] at h

/-- The coordinate of `𝔻 a` at `t` and `S` is
`U ^ max(A(S) - t, 0) a_{t, S} + U ^ max(t - n + A(S), 0) a_{t - n, S*}`. -/
@[simp]
theorem borromeanSurgeryConeMap_apply (n : ℤ) (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) (t : ℤ)
    (S : Finset (ι ⊕ ι)) :
    borromeanSurgeryConeMap R ι n a t S =
      X ^ (borromeanAlexander S - t).toNat * a t S +
        X ^ (t - n + borromeanAlexander S).toNat * a (t - n) (borromeanFlip S) := by
  rw [borromeanSurgeryConeMap_eq_add, Pi.add_apply, borromeanVerticalMap_apply,
    borromeanHorizontalMap_apply]

/-- For `2 t > n`, the coordinate of `𝔻 a` at `(t, S)` is `U ^ max(A(S) - max(t, n - t), 0)` times
a combination in which `a_{t, S}` has coefficient `1`. -/
theorem borromeanSurgeryConeMap_apply_of_lt {n : ℤ} (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) {t : ℤ}
    (ht : n < 2 * t) (S : Finset (ι ⊕ ι)) :
    borromeanSurgeryConeMap R ι n a t S =
      X ^ (borromeanAlexander S - max t (n - t)).toNat *
        (a t S + X ^ ((t - n + borromeanAlexander S).toNat - (borromeanAlexander S - t).toNat) *
          a (t - n) (borromeanFlip S)) := by
  rw [borromeanSurgeryConeMap_apply, max_eq_left (by omega), mul_add, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (by omega)]

/-- For `2 t ≤ n`, the coordinate of `𝔻 a` at `(t, S)` is `U ^ max(A(S) - max(t, n - t), 0)` times
a combination in which `a_{t - n, S*}` has coefficient `1`. -/
theorem borromeanSurgeryConeMap_apply_of_le {n : ℤ} (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) {t : ℤ}
    (ht : 2 * t ≤ n) (S : Finset (ι ⊕ ι)) :
    borromeanSurgeryConeMap R ι n a t S =
      X ^ (borromeanAlexander S - max t (n - t)).toNat *
        (a (t - n) (borromeanFlip S) +
          X ^ ((borromeanAlexander S - t).toNat - (t - n + borromeanAlexander S).toNat) *
            a t S) := by
  rw [borromeanSurgeryConeMap_apply, max_eq_right (by omega), mul_add, ← mul_assoc, ← pow_add,
    show borromeanAlexander S - (n - t) = t - n + borromeanAlexander S by ring,
    Nat.add_sub_cancel' (by omega), add_comm]

/-- The coordinate of `𝔻 a` at `(t, S)` is divisible by `U ^ max(A(S) - max(t, n - t), 0)`, the
smaller of the two powers of `U` in it. -/
theorem X_pow_dvd_borromeanSurgeryConeMap_apply (n : ℤ) (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) (t : ℤ)
    (S : Finset (ι ⊕ ι)) :
    (X : R⟦X⟧) ^ (borromeanAlexander S - max t (n - t)).toNat ∣
      borromeanSurgeryConeMap R ι n a t S := by
  rcases lt_or_ge n (2 * t) with ht | ht
  · exact ⟨_, borromeanSurgeryConeMap_apply_of_lt a ht S⟩
  · exact ⟨_, borromeanSurgeryConeMap_apply_of_le a ht S⟩

/-- **In genus zero the Borromean knot is the unknot**: without handles there is only the monomial
of the empty set, and `𝔻` is the map of the surgery mapping cone of the unknot. -/
theorem borromeanSurgeryConeMap_apply_of_isEmpty [IsEmpty ι] (n : ℤ)
    (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) (t : ℤ) (S : Finset (ι ⊕ ι)) :
    borromeanSurgeryConeMap R ι n a t S = unknotSurgeryConeMap R n (fun s => a s S) t := by
  have hS : borromeanAlexander S = 0 := by simp [borromeanAlexander_def, Finset.eq_empty_of_isEmpty]
  rw [borromeanSurgeryConeMap_apply, unknotSurgeryConeMap_apply, hS, zero_sub, add_zero,
    Subsingleton.elim (borromeanFlip S) S]

end TauCeti
