/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Borromean.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.LinearAlgebra.FixedSubmodule.Permutation
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# The homology of the surgery cone of the Borromean knots, for framing zero

Let `B_g ⊆ #²ᵍ (S¹ × S²)` be the Borromean knot of genus `g`. Its zero-surgery is the product
`S¹ × Σ` with a closed oriented surface `Σ` of genus `g`. This file computes the homology of the
completed surgery mapping cone (`TauCeti.borromeanSurgeryConeMap`) for framing zero and every genus,
over a ring of characteristic two.

For framing zero the horizontal map `h_t` lands in the same `𝔅_t` as the vertical map `v_t`, so `𝔻`
is the product over the integers `t` of the maps `v_t + h_t` (`TauCeti.borromeanZeroSurgeryMap`,
`TauCeti.borromeanSurgeryConeMap_zero_eq_piMap`), with

`((v_t + h_t) a)_S = U ^ max(A(S) - t, 0) a_S + U ^ max(t + A(S), 0) a_{S*}`.

The integer `t` stands for the spinᶜ structure of `S¹ × Σ` whose first Chern class is `2 t` on `Σ`
and zero on the tori `S¹ × γ`.

* **For `t ≠ 0`** the smaller of the two powers of `U` is `U ^ max(A(S) - |t|, 0)`. After division
  by it, the two equations at `S` and `S*` have determinant `±(1 - U ^ (2 |t|))`, which is a
  unit. So `v_t + h_t` is injective, its image is given by divisibility by these
  powers, and its cokernel is the product of the modules `R⟦U⟧ ⧸ (U ^ max(A(S) - |t|, 0))`. This
  part holds over every commutative ring. The cokernel vanishes exactly when `g ≤ |t|`.
* **For `t = 0`** the two powers of `U` agree and the equations at `S` and `S*` are proportional:
  `((v_0 + h_0) a)_S = U ^ max(A(S), 0) (a_S + a_{S*})`. In characteristic two the kernel consists
  of the families invariant under the flip `S ↦ S*`, and the cokernel is free of the same rank,
  with one generator for each orbit of the flip.

Hence the homology of the cone is the product of two free modules on the orbits of the flip and of
the torsion modules at all `t ≠ 0` (`TauCeti.borromeanSurgeryConeMapZeroHomologyEquiv`). The flip
fixes `2 ^ g` of the `4 ^ g` monomials, so the rank of the homology is `4 ^ g + 2 ^ g`
(`TauCeti.finrank_homology_mappingCone_borromeanSurgeryConeMap_zero`). For `g > 0` this is less
than the rank `2 * 4 ^ g` of the exterior algebra `Λ^* H¹(S¹ × Σ; ℤ)`; for the three-torus,
`g = 1`, it is `6`.

`𝔻` is the surgery cone of `S¹ × Σ` only for `R = 𝔽₂` (see `TauCeti.borromeanSurgeryConeMap`),
and only then do these statements concern its Heegaard Floer homology. The integer surgery formula
itself is not formalized here. The summand at `t ≠ 0` has the shape of the computation of Ozsváth
and Szabó for `S¹ × Σ`: there are `binom (2 g) i` monomials of Alexander grading `g - i`, and each
contributes `R⟦U⟧ ⧸ (U ^ (g - |t| - i))` for `i < g - |t|`.

## Main definitions

* `TauCeti.BorromeanFlipOrbit ι`: the orbits of the flip `S ↦ S*`.
* `TauCeti.borromeanZeroSurgeryMap R ι t`: the summand `v_t + h_t` of `𝔻` at `t`.
* `TauCeti.borromeanSurgeryConeMapZeroKerEquiv`: the kernel of `𝔻` is free on the orbits of the
  flip.
* `TauCeti.borromeanSurgeryConeMapZeroQuotientRangeEquiv`: the cokernel of `𝔻`.
* `TauCeti.borromeanSurgeryConeMapZeroHomologyEquiv`: the homology of the cone.

## Main results

* `TauCeti.borromeanZeroSurgeryMap_injective`, `TauCeti.mem_range_borromeanZeroSurgeryMap_iff`,
  `TauCeti.borromeanZeroSurgeryMap_surjective_iff`: the summand at `t ≠ 0`.
* `TauCeti.mem_ker_borromeanZeroSurgeryMap_zero_iff`,
  `TauCeti.mem_range_borromeanZeroSurgeryMap_zero_iff`: the kernel and the image at `t = 0`.
* `TauCeti.two_mul_card_borromeanFlipOrbit`: the flip has `(4 ^ g + 2 ^ g) / 2` orbits.
* `TauCeti.finrank_homology_mappingCone_borromeanSurgeryConeMap_zero`: the homology has rank
  `4 ^ g + 2 ^ g`.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300), Section 5.2 (the
  knot complex and the flip of the Borromean knots over `𝔽₂`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  58–116, [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), Section 9 (the Heegaard Floer
  homology of `S¹ × Σ` in the nontorsion spinᶜ structures).
-/

public section

open LinearMap PowerSeries

namespace TauCeti

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The orbits of the flip -/

variable (ι) in
/-- The orbits of the flip `S ↦ S*` on the monomials `x_S` of the knot complex of the Borromean
knot of genus `|ι|`. They index the free part of the homology of its zero-surgery cone. -/
abbrev BorromeanFlipOrbit : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid (borromeanFlip (ι := ι)))

/-- The orbit of `S*` is the orbit of `S`. -/
@[simp]
theorem borromeanFlipOrbit_mk_borromeanFlip (S : Finset (ι ⊕ ι)) :
    (Quotient.mk _ (borromeanFlip S) : BorromeanFlipOrbit ι) = Quotient.mk _ S :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ S))

/-- Two monomials are in the same orbit of the flip exactly when they are equal or exchanged. -/
theorem borromeanFlipOrbit_mk_eq_mk_iff {S T : Finset (ι ⊕ ι)} :
    (Quotient.mk _ S : BorromeanFlipOrbit ι) = Quotient.mk _ T ↔ S = T ∨ S = borromeanFlip T :=
  Quotient.eq.trans (Function.Involutive.sameCycle_iff borromeanFlip_borromeanFlip S T)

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

/-- The flip has `(4 ^ g + 2 ^ g) / 2` orbits. -/
theorem two_mul_card_borromeanFlipOrbit :
    2 * Nat.card (BorromeanFlipOrbit ι) = 4 ^ Fintype.card ι + 2 ^ Fintype.card ι := by
  have hσ : (borromeanFlip (ι := ι)) ^ 2 = 1 := by
    ext1 S
    simp [sq]
  rw [← orbitCount_def, Equiv.Perm.mul_orbitCount_of_pow_prime_eq_one hσ,
    card_filter_borromeanFlip_eq_self, Fintype.card_finset, Fintype.card_sum, ← two_mul, pow_mul]
  norm_num

/-! ### The summands of the zero-surgery cone -/

variable (R ι) in
/-- The summand `v_t + h_t : 𝔄_t → 𝔅_t` at the integer `t` of the map `𝔻` of the completed
zero-surgery cone of the Borromean knot of genus `|ι|`: for framing zero, `h_t` has the same target
as `v_t`. For `R = 𝔽₂` it belongs to the spinᶜ structure of `S¹ × Σ` whose first Chern class is
`2 t` on `Σ`. -/
noncomputable def borromeanZeroSurgeryMap (t : ℤ) :
    (Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] Finset (ι ⊕ ι) → R⟦X⟧ :=
  borromeanVerticalMap R t + borromeanHorizontalMap R t

theorem borromeanZeroSurgeryMap_def (t : ℤ) :
    borromeanZeroSurgeryMap R ι t = borromeanVerticalMap R t + borromeanHorizontalMap R t :=
  (rfl)

/-- The coordinate of `(v_t + h_t) a` at `S` is
`U ^ max(A(S) - t, 0) a_S + U ^ max(t + A(S), 0) a_{S*}`. -/
@[simp]
theorem borromeanZeroSurgeryMap_apply (t : ℤ) (a : Finset (ι ⊕ ι) → R⟦X⟧) (S : Finset (ι ⊕ ι)) :
    borromeanZeroSurgeryMap R ι t a S =
      X ^ (borromeanAlexander S - t).toNat * a S +
        X ^ (t + borromeanAlexander S).toNat * a (borromeanFlip S) := by
  simp [borromeanZeroSurgeryMap_def]

variable (R ι) in
/-- **For framing zero, `𝔻` is the product over all integers `t` of the maps `v_t + h_t`.** -/
theorem borromeanSurgeryConeMap_zero_eq_piMap :
    borromeanSurgeryConeMap R ι 0 = piMap (borromeanZeroSurgeryMap R ι) := by
  ext1 a
  ext1 t
  ext1 S
  simp

/-! ### The summand at `t ≠ 0` -/

/-- The flip exchanges the summands of the zero-surgery cone at `t` and at `-t`. -/
theorem borromeanZeroSurgeryMap_neg_apply (t : ℤ) (a : Finset (ι ⊕ ι) → R⟦X⟧) :
    borromeanZeroSurgeryMap R ι (-t) a = borromeanZeroSurgeryMap R ι t (a ∘ borromeanFlip) := by
  ext1 S
  simp only [borromeanZeroSurgeryMap_apply, Function.comp_apply, borromeanFlip_borromeanFlip]
  rw [add_comm, neg_add_eq_sub, sub_neg_eq_add, add_comm t]

/-- For `t > 0`, the coordinate of `(v_t + h_t) a` at `S` is `U ^ max(A(S) - t, 0)` times a
combination in which `a_S` has coefficient `1`. -/
private theorem borromeanZeroSurgeryMap_apply_of_pos {t : ℤ} (ht : 0 < t)
    (a : Finset (ι ⊕ ι) → R⟦X⟧) (S : Finset (ι ⊕ ι)) :
    borromeanZeroSurgeryMap R ι t a S =
      X ^ (borromeanAlexander S - |t|).toNat *
        (a S + X ^ ((t + borromeanAlexander S).toNat - (borromeanAlexander S - t).toNat) *
          a (borromeanFlip S)) := by
  rw [borromeanZeroSurgeryMap_apply, abs_of_pos ht, mul_add, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (by omega)]

/-- The powers of `U` in the equations at `S` and at `S*` multiply to `U ^ (2 t)`. -/
private theorem X_pow_mul_X_pow_borromeanFlip {t : ℤ} (ht : 0 < t) (S : Finset (ι ⊕ ι)) :
    (X : R⟦X⟧) ^ ((t + borromeanAlexander S).toNat - (borromeanAlexander S - t).toNat) *
      X ^ ((t + borromeanAlexander (borromeanFlip S)).toNat -
        (borromeanAlexander (borromeanFlip S) - t).toNat) = X ^ (2 * t).toNat := by
  rw [← pow_add, borromeanAlexander_borromeanFlip]
  congr 1
  omega

/-- **The summand `v_t + h_t` of the zero-surgery cone of the Borromean knot is injective** for
`t ≠ 0`, in every genus. -/
theorem borromeanZeroSurgeryMap_injective {t : ℤ} (ht : t ≠ 0) :
    Function.Injective (borromeanZeroSurgeryMap R ι t) := by
  wlog h : 0 < t generalizing t
  · intro a b hab
    have hab' := @this (-t) (by omega) (by omega) (a ∘ borromeanFlip) (b ∘ borromeanFlip) (by
      rw [← borromeanZeroSurgeryMap_neg_apply,
        ← borromeanZeroSurgeryMap_neg_apply, neg_neg, hab])
    exact borromeanFlip.surjective.injective_comp_right hab'
  refine (injective_iff_map_eq_zero _).2 fun a ha => funext fun S => ?_
  have key (T : Finset (ι ⊕ ι)) :
      a T + X ^ ((t + borromeanAlexander T).toNat - (borromeanAlexander T - t).toNat) *
        a (borromeanFlip T) = 0 := by
    have hT := congrFun ha T
    rw [borromeanZeroSurgeryMap_apply_of_pos h] at hT
    exact X_pow_mul_cancel (hT.trans (mul_zero _).symm)
  have h₁ := key S
  have h₂ := key (borromeanFlip S)
  rw [borromeanFlip_borromeanFlip] at h₂
  -- Eliminating `a_{S*}` leaves `(1 - U ^ (2 t)) a_S = 0`.
  refine (isUnit_one_sub_X_pow (R := R) (n := (2 * t).toNat) (by omega)).mul_right_eq_zero.1 ?_
  rw [← X_pow_mul_X_pow_borromeanFlip h S]
  linear_combination h₁ - X ^ ((t + borromeanAlexander S).toNat -
    (borromeanAlexander S - t).toNat) * h₂

/-- **The image of the summand `v_t + h_t` of the zero-surgery cone of the Borromean knot**, for
`t ≠ 0`, consists of the families whose coordinate at `S` is divisible by
`U ^ max(A(S) - |t|, 0)`. -/
theorem mem_range_borromeanZeroSurgeryMap_iff {t : ℤ} (ht : t ≠ 0)
    {b : Finset (ι ⊕ ι) → R⟦X⟧} :
    b ∈ range (borromeanZeroSurgeryMap R ι t) ↔
      ∀ S, (X : R⟦X⟧) ^ (borromeanAlexander S - |t|).toNat ∣ b S := by
  wlog h : 0 < t generalizing t
  · rw [← abs_neg, ← this (t := -t) (by omega) (by omega)]
    refine ⟨?_, ?_⟩ <;> rintro ⟨a, rfl⟩ <;> refine ⟨a ∘ borromeanFlip, ?_⟩
    · rw [← borromeanZeroSurgeryMap_neg_apply, neg_neg]
    · rw [← borromeanZeroSurgeryMap_neg_apply]
  refine ⟨?_, fun hb => ?_⟩
  · rintro ⟨a, rfl⟩ S
    rw [borromeanZeroSurgeryMap_apply_of_pos h]
    exact dvd_mul_right _ _
  · choose y hy using hb
    obtain ⟨c, hc⟩ := (isUnit_one_sub_X_pow (R := R) (n := (2 * t).toNat)
      (by omega)).exists_left_inv
    -- Cramer's rule for the equations at `S` and `S*`.
    refine ⟨fun S => c * (y S - X ^ ((t + borromeanAlexander S).toNat -
      (borromeanAlexander S - t).toNat) * y (borromeanFlip S)), funext fun S => ?_⟩
    rw [borromeanZeroSurgeryMap_apply_of_pos h, hy, borromeanFlip_borromeanFlip]
    rw [← X_pow_mul_X_pow_borromeanFlip h S] at hc
    linear_combination X ^ (borromeanAlexander S - |t|).toNat * y S * hc

/-- **The summand of the zero-surgery cone of the Borromean knot of genus `g` at `t ≠ 0` is onto**,
and so contributes nothing to the homology, exactly when `g ≤ |t|`. -/
theorem borromeanZeroSurgeryMap_surjective_iff [Nontrivial R] {t : ℤ} (ht : t ≠ 0) :
    Function.Surjective (borromeanZeroSurgeryMap R ι t) ↔ (Fintype.card ι : ℤ) ≤ |t| := by
  rw [← range_eq_top, Submodule.eq_top_iff']
  simp only [mem_range_borromeanZeroSurgeryMap_iff ht]
  refine ⟨fun h => ?_, fun h b S => ?_⟩
  · by_contra! hg
    have hA : borromeanAlexander (Finset.univ : Finset (ι ⊕ ι)) = Fintype.card ι := by
      rw [borromeanAlexander_def, Finset.card_univ, Fintype.card_sum]
      push_cast
      ring
    have hX := (dvd_pow_self (X : R⟦X⟧) (by rw [hA]; omega)).trans (h (fun _ => 1) Finset.univ)
    simpa using X_dvd_iff.1 hX
  · have := borromeanAlexander_le_card S
    rw [show (borromeanAlexander S - |t|).toNat = 0 by omega, pow_zero]
    exact one_dvd _

/-! ### The summand at `t = 0` -/

/-- The coordinate of `(v_0 + h_0) a` at `S` is `U ^ max(A(S), 0) (a_S + a_{S*})`. -/
theorem borromeanZeroSurgeryMap_zero_apply
    (a : Finset (ι ⊕ ι) → R⟦X⟧) (S : Finset (ι ⊕ ι)) :
    borromeanZeroSurgeryMap R ι 0 a S =
      X ^ (borromeanAlexander S).toNat * (a S + a (borromeanFlip S)) := by
  simp [mul_add]

/-- A monomial of nonnegative Alexander grading in each orbit of the flip. -/
private noncomputable def orbitRep (o : BorromeanFlipOrbit ι) : Finset (ι ⊕ ι) :=
  if 0 ≤ borromeanAlexander o.out then o.out else borromeanFlip o.out

private theorem borromeanAlexander_orbitRep_nonneg (o : BorromeanFlipOrbit ι) :
    0 ≤ borromeanAlexander (orbitRep o) := by
  unfold orbitRep
  split_ifs with h
  · exact h
  · rw [borromeanAlexander_borromeanFlip]
    omega

private theorem mk_orbitRep (o : BorromeanFlipOrbit ι) : Quotient.mk _ (orbitRep o) = o := by
  unfold orbitRep
  split_ifs
  · exact o.out_eq
  · rw [borromeanFlipOrbit_mk_borromeanFlip, o.out_eq]

private theorem eq_orbitRep_or_borromeanFlip_eq_orbitRep (S : Finset (ι ⊕ ι)) :
    S = orbitRep (Quotient.mk _ S) ∨ borromeanFlip S = orbitRep (Quotient.mk _ S) := by
  refine (borromeanFlipOrbit_mk_eq_mk_iff.1 (mk_orbitRep (Quotient.mk _ S)).symm).imp_right
    fun h => ?_
  conv_lhs => rw [h]
  exact borromeanFlip_borromeanFlip _

/-- **The kernel of the summand `v_0 + h_0`** consists, in characteristic two, of the families
invariant under the flip. -/
theorem mem_ker_borromeanZeroSurgeryMap_zero_iff [CharP R 2]
    {a : Finset (ι ⊕ ι) → R⟦X⟧} :
    a ∈ ker (borromeanZeroSurgeryMap R ι 0) ↔ ∀ S, a (borromeanFlip S) = a S := by
  rw [mem_ker, funext_iff]
  refine forall_congr' fun S => ?_
  rw [borromeanZeroSurgeryMap_zero_apply, Pi.zero_apply]
  exact ⟨fun h => (CharTwo.add_eq_zero.1 (X_pow_mul_cancel (h.trans (mul_zero _).symm))).symm,
    fun h => by rw [h, CharTwo.add_self_eq_zero, mul_zero]⟩

variable (R ι) in
/-- The orbit coordinates of a family `b` at `t = 0`: at the orbit of `S` this is `b_S` if
`S* = S`, and `U ^ max(-A(S), 0) b_S + U ^ max(A(S), 0) b_{S*}` otherwise. -/
private noncomputable def orbitCoordinates :
    (Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] BorromeanFlipOrbit ι → R⟦X⟧ :=
  LinearMap.pi fun o =>
    (X : R⟦X⟧) ^ (-borromeanAlexander o.out).toNat • LinearMap.proj o.out +
      if borromeanFlip o.out = o.out then 0
      else (X : R⟦X⟧) ^ (borromeanAlexander o.out).toNat • LinearMap.proj (borromeanFlip o.out)

private theorem orbitCoordinates_mk (b : Finset (ι ⊕ ι) → R⟦X⟧) (S : Finset (ι ⊕ ι)) :
    orbitCoordinates R ι b (Quotient.mk _ S) =
      X ^ (-borromeanAlexander S).toNat * b S +
        if borromeanFlip S = S then 0
        else X ^ (borromeanAlexander S).toNat * b (borromeanFlip S) := by
  let f (T : Finset (ι ⊕ ι)) : R⟦X⟧ := X ^ (-borromeanAlexander T).toNat * b T +
    if borromeanFlip T = T then 0 else X ^ (borromeanAlexander T).toNat * b (borromeanFlip T)
  have h : orbitCoordinates R ι b (Quotient.mk _ S) =
      f (Quotient.mk _ S : BorromeanFlipOrbit ι).out := by
    dsimp only [orbitCoordinates, f]
    rw [LinearMap.pi_apply]
    split_ifs <;> simp
  refine h.trans (Equiv.Perm.SameCycle.apply_eq_of_apply_eq (f := f)
    (Quotient.exact (Quotient.out_eq (Quotient.mk _ S : BorromeanFlipOrbit ι))) fun T => ?_)
  dsimp only [f]
  -- The expression is symmetric in `T` and `T*`.
  by_cases hT : borromeanFlip T = T
  · simp [hT]
  · have hT' : T ≠ borromeanFlip T := fun h => hT h.symm
    simp [hT, hT', add_comm]

private theorem orbitCoordinates_surjective :
    Function.Surjective (orbitCoordinates R ι) := by
  refine fun c => ⟨fun S => if S = orbitRep (Quotient.mk _ S) then c (Quotient.mk _ S) else 0,
    funext fun o => ?_⟩
  have h := borromeanAlexander_orbitRep_nonneg o
  have ho := mk_orbitRep o
  conv_lhs => rw [← ho]
  rw [orbitCoordinates_mk, borromeanFlipOrbit_mk_borromeanFlip, ho, ite_eq_left rfl,
    show (-borromeanAlexander (orbitRep o)).toNat = 0 by omega, pow_zero, one_mul]
  split_ifs <;> simp

/-- **The image of the summand `v_0 + h_0`** of the zero-surgery cone of the Borromean knot, in
characteristic two: `b` is in the image exactly when `b_S = 0` for the `S` fixed by the flip, and
`U ^ max(-A(S), 0) b_S = U ^ max(A(S), 0) b_{S*}` for the others. -/
theorem mem_range_borromeanZeroSurgeryMap_zero_iff [CharP R 2]
    {b : Finset (ι ⊕ ι) → R⟦X⟧} :
    b ∈ range (borromeanZeroSurgeryMap R ι 0) ↔
      ∀ S, (borromeanFlip S = S → b S = 0) ∧ (X : R⟦X⟧) ^ (-borromeanAlexander S).toNat * b S =
        X ^ (borromeanAlexander S).toNat * b (borromeanFlip S) := by
  refine ⟨?_, fun hb => ?_⟩
  · rintro ⟨a, rfl⟩ S
    simp only [borromeanZeroSurgeryMap_zero_apply,
      borromeanAlexander_borromeanFlip, borromeanFlip_borromeanFlip]
    exact ⟨fun h => by rw [h, CharTwo.add_self_eq_zero, mul_zero], by ring⟩
  · -- The preimage vanishes on the chosen monomials, so it is read off at the other ones.
    refine ⟨fun S => if S = orbitRep (Quotient.mk _ S) then 0 else b S, funext fun S => ?_⟩
    rw [borromeanZeroSurgeryMap_zero_apply, borromeanFlipOrbit_mk_borromeanFlip]
    have h0 := borromeanAlexander_orbitRep_nonneg (Quotient.mk _ S)
    obtain ⟨h₁, h₂⟩ := hb S
    by_cases hS : borromeanFlip S = S
    · simp [hS, h₁ hS]
    rcases eq_orbitRep_or_borromeanFlip_eq_orbitRep S with h | h
    · rw [← h] at h0 ⊢
      rw [show (-borromeanAlexander S).toNat = 0 by omega, pow_zero, one_mul] at h₂
      simp [hS, h₂]
    · rw [← h] at h0 ⊢
      rw [borromeanAlexander_borromeanFlip] at h0
      rw [show (borromeanAlexander S).toNat = 0 by omega]
      simp [Ne.symm hS]

private theorem ker_orbitCoordinates [CharP R 2] :
    ker (orbitCoordinates R ι) = range (borromeanZeroSurgeryMap R ι 0) := by
  ext b
  rw [mem_range_borromeanZeroSurgeryMap_zero_iff, mem_ker,
    funext_iff, Quotient.forall]
  refine forall_congr' fun S => ?_
  rw [orbitCoordinates_mk, Pi.zero_apply]
  by_cases hS : borromeanFlip S = S
  · simp [hS, borromeanAlexander_eq_zero_of_borromeanFlip_eq hS]
  · simp [hS, CharTwo.add_eq_zero]

/-! ### The kernel, the cokernel and the homology of the cone -/

variable (R ι) in
/-- The family with the value `c o` at `t = 0` on the orbit `o`, and zero at all `t ≠ 0`. -/
private noncomputable def orbitFamily :
    (BorromeanFlipOrbit ι → R⟦X⟧) →ₗ[R⟦X⟧] ℤ → Finset (ι ⊕ ι) → R⟦X⟧ :=
  LinearMap.single R⟦X⟧ (fun _ : ℤ => Finset (ι ⊕ ι) → R⟦X⟧) 0 ∘ₗ
    Submodule.subtype _ ∘ₗ (Equiv.Perm.permutationFixedEquiv borromeanFlip).toLinearMap

private theorem orbitFamily_apply (c : BorromeanFlipOrbit ι → R⟦X⟧) :
    orbitFamily R ι c = Pi.single 0 fun S => c (Quotient.mk _ S) := by
  simp only [orbitFamily, LinearMap.coe_comp, LinearMap.coe_single, Submodule.coe_subtype,
    LinearEquiv.coe_toLinearMap, Function.comp_apply]
  exact congrArg (Pi.single 0) (funext fun S => Equiv.Perm.permutationFixedEquiv_apply _ c S)

private theorem orbitFamily_injective : Function.Injective (orbitFamily R ι) := by
  intro c c' h
  rw [orbitFamily_apply, orbitFamily_apply] at h
  funext o
  induction o using Quotient.inductionOn with
  | h S => exact congrFun (Pi.single_injective 0 h) S

private theorem range_orbitFamily [CharP R 2] :
    range (orbitFamily R ι) = ker (borromeanSurgeryConeMap R ι 0) := by
  ext a
  rw [borromeanSurgeryConeMap_zero_eq_piMap, mem_ker_piMap]
  refine ⟨?_, fun ha => ?_⟩
  · rintro ⟨c, rfl⟩ t
    rw [orbitFamily_apply]
    obtain rfl | ht := eq_or_ne t 0
    · rw [Pi.single_eq_same, mem_ker_borromeanZeroSurgeryMap_zero_iff]
      exact fun S => congrArg c (borromeanFlipOrbit_mk_borromeanFlip S)
    · rw [Pi.single_eq_of_ne ht]
      exact zero_mem _
  · have h0 := Equiv.Perm.mem_fixedSubmodule_funCongrLeft_iff (R := R⟦X⟧).2
      (funext (mem_ker_borromeanZeroSurgeryMap_zero_iff.1 (ha 0)))
    refine ⟨(Equiv.Perm.permutationFixedEquiv borromeanFlip).symm ⟨a 0, h0⟩, ?_⟩
    rw [orbitFamily_apply]
    funext t
    obtain rfl | ht := eq_or_ne t 0
    · rw [Pi.single_eq_same]
      exact funext fun S => Equiv.Perm.permutationFixedEquiv_symm_apply _ _ S
    · rw [Pi.single_eq_of_ne ht]
      exact (borromeanZeroSurgeryMap_injective ht
        ((mem_ker.1 (ha t)).trans (map_zero _).symm)).symm

variable (R ι) in
/-- **The kernel of the map `𝔻` of the completed zero-surgery cone of the Borromean knot**, in
characteristic two, is free on the orbits of the flip: an element `a` of the kernel vanishes at all
`t ≠ 0`, and at `t = 0` it is a family invariant under the flip. -/
noncomputable def borromeanSurgeryConeMapZeroKerEquiv [CharP R 2] :
    ker (borromeanSurgeryConeMap R ι 0) ≃ₗ[R⟦X⟧] (BorromeanFlipOrbit ι → R⟦X⟧) :=
  (LinearEquiv.ofInjective _ orbitFamily_injective ≪≫ₗ LinearEquiv.ofEq _ _ range_orbitFamily).symm

/-- The element of the kernel of `𝔻` with the coordinates `c` has the value `c ⟦S⟧` at `(0, S)`, and
vanishes at all `t ≠ 0`. -/
@[simp]
theorem coe_borromeanSurgeryConeMapZeroKerEquiv_symm_apply [CharP R 2]
    (c : BorromeanFlipOrbit ι → R⟦X⟧) :
    ((borromeanSurgeryConeMapZeroKerEquiv R ι).symm c : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) =
      Pi.single 0 fun S => c (Quotient.mk _ S) :=
  orbitFamily_apply c

/-- The coordinate of an element `a` of the kernel of `𝔻` at the orbit of `S` is `a_{0, S}`. -/
@[simp]
theorem borromeanSurgeryConeMapZeroKerEquiv_apply_mk [CharP R 2]
    (a : ker (borromeanSurgeryConeMap R ι 0)) (S : Finset (ι ⊕ ι)) :
    borromeanSurgeryConeMapZeroKerEquiv R ι a (Quotient.mk _ S) =
      (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) 0 S := by
  obtain ⟨c, rfl⟩ := (borromeanSurgeryConeMapZeroKerEquiv R ι).symm.surjective a
  simp

variable (R ι) in
/-- The orbit coordinates of a family at `t = 0`, together with the classes of its coordinates at
all `t ≠ 0`. -/
private noncomputable def cokernelCoordinates :
    (ℤ → Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] (BorromeanFlipOrbit ι → R⟦X⟧) ×
      ((t : {t : ℤ // t ≠ 0}) → (S : Finset (ι ⊕ ι)) →
        R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ (borromeanAlexander S - |(t : ℤ)|).toNat}) :=
  (orbitCoordinates R ι ∘ₗ LinearMap.proj 0).prod <| LinearMap.pi fun t => LinearMap.pi fun S =>
    (Ideal.span {(X : R⟦X⟧) ^ (borromeanAlexander S - |(t : ℤ)|).toNat}).mkQ ∘ₗ
      LinearMap.proj S ∘ₗ LinearMap.proj (t : ℤ)

private theorem cokernelCoordinates_apply (b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) :
    cokernelCoordinates R ι b =
      (orbitCoordinates R ι (b 0),
        fun (t : {t : ℤ // t ≠ 0}) S => Ideal.Quotient.mk _ (b (t : ℤ) S)) :=
  (rfl)

private theorem cokernelCoordinates_surjective :
    Function.Surjective (cokernelCoordinates R ι) := by
  rintro ⟨c, q⟩
  obtain ⟨b, rfl⟩ := orbitCoordinates_surjective c
  choose y hy using fun t S => Ideal.Quotient.mk_surjective (q t S)
  refine ⟨fun t => if h : t = 0 then b else y ⟨t, h⟩, ?_⟩
  rw [cokernelCoordinates_apply]
  refine Prod.ext (by simp) (funext fun t => funext fun S => ?_)
  simp [t.property, hy]

private theorem ker_cokernelCoordinates [CharP R 2] :
    ker (cokernelCoordinates R ι) = range (borromeanSurgeryConeMap R ι 0) := by
  ext b
  have h : orbitCoordinates R ι (b 0) = 0 ↔ b 0 ∈ range (borromeanZeroSurgeryMap R ι 0) := by
    rw [← ker_orbitCoordinates, mem_ker]
  rw [borromeanSurgeryConeMap_zero_eq_piMap, range_piMap, mem_ker, cokernelCoordinates_apply,
    Prod.mk_eq_zero, h]
  simp only [Submodule.mem_pi, Set.mem_univ, true_imp_iff, funext_iff, Pi.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Subtype.forall]
  refine ⟨fun hb t => ?_, fun hb => ⟨hb 0, fun t ht =>
    (mem_range_borromeanZeroSurgeryMap_iff ht).1 (hb t)⟩⟩
  obtain rfl | ht := eq_or_ne t 0
  · exact hb.1
  · exact (mem_range_borromeanZeroSurgeryMap_iff ht).2 (hb.2 t ht)

variable (R ι) in
/-- **The cokernel of the map `𝔻` of the completed zero-surgery cone of the Borromean knot**, in
characteristic two, is the product of a free `R⟦U⟧`-module on the orbits of the flip, coming from
`t = 0`, and of the torsion modules `R⟦U⟧ ⧸ (U ^ max(A(S) - |t|, 0))` over all `t ≠ 0` and all `S`.
The factors with `A(S) ≤ |t|` vanish, so only finitely many do not. -/
noncomputable def borromeanSurgeryConeMapZeroQuotientRangeEquiv [CharP R 2] :
    ((ℤ → Finset (ι ⊕ ι) → R⟦X⟧) ⧸ range (borromeanSurgeryConeMap R ι 0)) ≃ₗ[R⟦X⟧]
      (BorromeanFlipOrbit ι → R⟦X⟧) × ((t : {t : ℤ // t ≠ 0}) → (S : Finset (ι ⊕ ι)) →
        R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ (borromeanAlexander S - |(t : ℤ)|).toNat}) :=
  Submodule.quotEquivOfEq _ _ ker_cokernelCoordinates.symm ≪≫ₗ
    (cokernelCoordinates R ι).quotKerEquivOfSurjective cokernelCoordinates_surjective

private theorem borromeanSurgeryConeMapZeroQuotientRangeEquiv_mk [CharP R 2]
    (b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) :
    borromeanSurgeryConeMapZeroQuotientRangeEquiv R ι (Submodule.Quotient.mk b) =
      cokernelCoordinates R ι b := by
  rw [borromeanSurgeryConeMapZeroQuotientRangeEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, quotKerEquivOfSurjective_apply_mk]

/-- The free coordinate of the class of `b` at the orbit of `S` is `b_{0, S}` if `S* = S`, where
`A(S) = 0`, and `U ^ max(-A(S), 0) b_{0, S} + U ^ max(A(S), 0) b_{0, S*}` otherwise. -/
@[simp]
theorem borromeanSurgeryConeMapZeroQuotientRangeEquiv_mk_fst [CharP R 2]
    (b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) (S : Finset (ι ⊕ ι)) :
    (borromeanSurgeryConeMapZeroQuotientRangeEquiv R ι (Submodule.Quotient.mk b)).1
        (Quotient.mk _ S) =
      X ^ (-borromeanAlexander S).toNat * b 0 S +
        if borromeanFlip S = S then 0
        else X ^ (borromeanAlexander S).toNat * b 0 (borromeanFlip S) := by
  rw [borromeanSurgeryConeMapZeroQuotientRangeEquiv_mk, cokernelCoordinates_apply]
  exact orbitCoordinates_mk _ _

/-- The torsion coordinate of the class of `b` at `t ≠ 0` and `S` is the class of `b_{t, S}`. -/
@[simp]
theorem borromeanSurgeryConeMapZeroQuotientRangeEquiv_mk_snd [CharP R 2]
    (b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) (t : {t : ℤ // t ≠ 0}) (S : Finset (ι ⊕ ι)) :
    (borromeanSurgeryConeMapZeroQuotientRangeEquiv R ι (Submodule.Quotient.mk b)).2 t S =
      Ideal.Quotient.mk _ (b t S) := by
  rw [borromeanSurgeryConeMapZeroQuotientRangeEquiv_mk, cokernelCoordinates_apply]

/-- **The free generators of the cokernel**: for `A(S) ≥ 0`, the generator at the orbit of `S` is
the class of the coordinate `(0, S)`. Every orbit contains such an `S`. -/
theorem borromeanSurgeryConeMapZeroQuotientRangeEquiv_symm_single_zero [CharP R 2]
    [DecidableEq (BorromeanFlipOrbit ι)] {S : Finset (ι ⊕ ι)} (hS : 0 ≤ borromeanAlexander S)
    (c : R⟦X⟧) :
    (borromeanSurgeryConeMapZeroQuotientRangeEquiv R ι).symm
        (Pi.single (Quotient.mk _ S) c, 0) =
      Submodule.Quotient.mk (Pi.single 0 (Pi.single S c)) := by
  rw [LinearEquiv.symm_apply_eq]
  refine Prod.ext (funext fun o => ?_) (funext fun t => funext fun T => ?_)
  · obtain ⟨T, rfl⟩ := Quotient.exists_rep o
    rw [borromeanSurgeryConeMapZeroQuotientRangeEquiv_mk_fst, Pi.single_eq_same]
    by_cases hT : T = S
    · subst hT
      rw [show (-borromeanAlexander T).toNat = 0 by omega]
      split_ifs with h <;> simp [h]
    by_cases hT' : borromeanFlip T = S
    · subst hT'
      rw [borromeanAlexander_borromeanFlip] at hS
      rw [show (borromeanAlexander T).toNat = 0 by omega, borromeanFlipOrbit_mk_borromeanFlip]
      simp [hT, Ne.symm hT]
    · have h : (Quotient.mk _ T : BorromeanFlipOrbit ι) ≠ Quotient.mk _ S := by
        rw [Ne, borromeanFlipOrbit_mk_eq_mk_iff, not_or]
        exact ⟨hT, fun h => hT' (by rw [h, borromeanFlip_borromeanFlip])⟩
      simp [h, hT, hT']
  · rw [borromeanSurgeryConeMapZeroQuotientRangeEquiv_mk_snd, Pi.single_eq_of_ne t.property]
    simp

/-- **The torsion part of the cokernel**: the classes of the coordinates `b_{t, S}` at `t ≠ 0`
correspond to the class of the family with these coordinates which vanishes at `t = 0`. -/
@[simp]
theorem borromeanSurgeryConeMapZeroQuotientRangeEquiv_symm_zero_mk [CharP R 2]
    (b : {t : ℤ // t ≠ 0} → Finset (ι ⊕ ι) → R⟦X⟧) :
    (borromeanSurgeryConeMapZeroQuotientRangeEquiv R ι).symm
        (0, fun t S => Ideal.Quotient.mk _ (b t S)) =
      Submodule.Quotient.mk fun t => if h : t = 0 then 0 else b ⟨t, h⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  refine Prod.ext (funext fun o => ?_) (funext fun t => funext fun S => ?_)
  · obtain ⟨S, rfl⟩ := Quotient.exists_rep o
    simp
  · simp [t.property]

variable (R ι) in
/-- **The homology of the completed zero-surgery cone of the Borromean knot of genus `g`**, in
characteristic two, is the product of two free `R⟦U⟧`-modules on the orbits of the flip and of the
torsion modules `R⟦U⟧ ⧸ (U ^ max(A(S) - |t|, 0))` over all `t ≠ 0` and all `S`. The first factor
is the kernel of `𝔻` and the other two are its cokernel. For `R = 𝔽₂` this is the surgery cone of
`S¹ × Σ`; the free modules belong to its torsion spinᶜ structure `t = 0`. -/
noncomputable def borromeanSurgeryConeMapZeroHomologyEquiv [CharP R 2] :
    (mappingCone 0 0 (borromeanSurgeryConeMap R ι 0)).homology
        (mappingCone_zero_zero_comp_self _) ≃ₗ[R⟦X⟧]
      (BorromeanFlipOrbit ι → R⟦X⟧) × (BorromeanFlipOrbit ι → R⟦X⟧) ×
        ((t : {t : ℤ // t ≠ 0}) → (S : Finset (ι ⊕ ι)) →
          R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ (borromeanAlexander S - |(t : ℤ)|).toNat}) :=
  mappingConeZeroZeroHomologyEquiv _ ≪≫ₗ
    (borromeanSurgeryConeMapZeroKerEquiv R ι).prodCongr
      (borromeanSurgeryConeMapZeroQuotientRangeEquiv R ι)

/-- The class of a cycle `(a, b)` of the cone goes to the coordinates of `a` in the kernel of `𝔻`
and of the class of `b` in its cokernel. -/
@[simp]
theorem borromeanSurgeryConeMapZeroHomologyEquiv_mk [CharP R 2]
    (z : ker (mappingCone 0 0 (borromeanSurgeryConeMap R ι 0))) :
    borromeanSurgeryConeMapZeroHomologyEquiv R ι (Submodule.Quotient.mk z) =
      (borromeanSurgeryConeMapZeroKerEquiv R ι
          ⟨(z : (ℤ → Finset (ι ⊕ ι) → R⟦X⟧) × (ℤ → Finset (ι ⊕ ι) → R⟦X⟧)).1,
            mem_ker_mappingCone_zero_zero_iff.1 z.property⟩,
        borromeanSurgeryConeMapZeroQuotientRangeEquiv R ι (Submodule.Quotient.mk
          (z : (ℤ → Finset (ι ⊕ ι) → R⟦X⟧) × (ℤ → Finset (ι ⊕ ι) → R⟦X⟧)).2)) := by
  rw [borromeanSurgeryConeMapZeroHomologyEquiv, LinearEquiv.trans_apply,
    mappingConeZeroZeroHomologyEquiv_mk, LinearEquiv.prodCongr_apply]

/-- The coordinates `c` in the kernel and the coordinates of the class of `b` in the cokernel
correspond to the class of the cycle `(a, b)`, where `a` is the element of the kernel of `𝔻` with
the coordinates `c`. -/
theorem borromeanSurgeryConeMapZeroHomologyEquiv_symm_mk [CharP R 2]
    (c : BorromeanFlipOrbit ι → R⟦X⟧) (b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) :
    (borromeanSurgeryConeMapZeroHomologyEquiv R ι).symm
        (c, borromeanSurgeryConeMapZeroQuotientRangeEquiv R ι (Submodule.Quotient.mk b)) =
      Submodule.Quotient.mk ⟨((borromeanSurgeryConeMapZeroKerEquiv R ι).symm c, b),
        mem_ker_mappingCone_zero_zero_iff.2 (Subtype.property _)⟩ := by
  rw [LinearEquiv.symm_apply_eq, borromeanSurgeryConeMapZeroHomologyEquiv_mk]
  simp only [Subtype.coe_eta, LinearEquiv.apply_symm_apply]

/-- **The homology of the completed zero-surgery cone of the Borromean knot of genus `g` has rank
`4 ^ g + 2 ^ g`**, in characteristic two and for every genus: the summands at `t ≠ 0` are killed by
`U ^ g`, and the kernel and the cokernel at `t = 0` both have rank `(4 ^ g + 2 ^ g) / 2`. For
`R = 𝔽₂` this is the cone of `S¹ × Σ`; in genus zero the rank is `2`, for `S¹ × S²`, and in genus
one it is `6`, for the three-torus. -/
theorem finrank_homology_mappingCone_borromeanSurgeryConeMap_zero [CharP R 2] :
    Module.finrank R⟦X⟧ ((mappingCone 0 0 (borromeanSurgeryConeMap R ι 0)).homology
      (mappingCone_zero_zero_comp_self _)) = 4 ^ Fintype.card ι + 2 ^ Fintype.card ι := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (v := 2) (by norm_num)
  have := Fintype.ofFinite (BorromeanFlipOrbit ι)
  rw [(borromeanSurgeryConeMapZeroHomologyEquiv R ι ≪≫ₗ
      (LinearEquiv.prodAssoc R⟦X⟧ _ _ _).symm).finrank_eq,
    Module.finrank_prod_of_isTorsion ?_, Module.finrank_prod_self,
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, two_mul_card_borromeanFlipOrbit]
  refine fun q => ⟨⟨X ^ Fintype.card ι, pow_mem MvPowerSeries.X_mem_nonZeroDivisors _⟩,
    funext fun t => Module.isTorsionBy_pi_quotient_span_pow X (fun S => ?_) (x := q t)⟩
  have := borromeanAlexander_le_card S
  have := abs_nonneg (t : ℤ)
  omega

end TauCeti
