/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Borromean.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.Linarith
import TauCeti.RingTheory.PowerSeries.Zigzag.Basic

/-!
# The homology of the surgery cone of the Borromean knots, for negative framings

Let `B_g ⊆ #²ᵍ (S¹ × S²)` be the Borromean knot of genus `g`, whose `(-m)`-surgery is the circle
bundle of Euler number `-m` over a surface of genus `g`. This file computes the homology of its
completed surgery mapping cone (`TauCeti.borromeanSurgeryConeMap`) for every `m ≥ 1` and every
genus. The map `𝔻` is injective (`TauCeti.borromeanSurgeryConeMap_injective`), so the homology of
the cone is the cokernel of `𝔻`. It is the product of

* a free `R⟦U⟧`-module of rank `m * 4 ^ g`, with one generator for each residue modulo `m` and each
  monomial of `Λ^* H¹(Σ)`, and
* the torsion modules `R⟦U⟧ ⧸ (U ^ e(t, T))`, one for each coordinate `(t, T)`, that is, each
  integer `t` and each monomial `x_T`. Here `e(t, T) = 0` if `t` is the representative of its
  residue modulo `m` with `-m < 2 t ≤ m`, and otherwise `e(t, T) = max(A(T) - t, 0)` for `t > 0` and
  `e(t, T) = max(t - A(T), 0)` for `t ≤ 0` (`TauCeti.borromeanSurgeryConeTorsionExponent`)

(`TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv`,
`TauCeti.borromeanSurgeryConeMapHomologyEquiv`). Explicit generators are given for all these
summands. The exponents are at most `g` and vanish for `|t| ≥ g`, so the torsion part is nonzero in
only finitely many coordinates. It vanishes exactly when `2 g ≤ m + 1`
(`TauCeti.forall_borromeanSurgeryConeTorsionExponent_eq_zero_iff`), in particular for every negative
framing in genus zero and one, and then the homology is free.

These statements hold over any commutative ring `R`, but `𝔻` is the surgery cone of the circle
bundle only for `R = 𝔽₂` (see `TauCeti.borromeanSurgeryConeMap`), and only then do they compute its
Heegaard Floer homology, the residues modulo `m` being its torsion spinᶜ structures. The shape of
the answer agrees, up to reversing the orientation, with the computation of Ozsváth and Szabó for
the circle bundles of Euler number `m > 0`, where the reduced part is the sum over the `s` in a
residue class, other than one of smallest absolute value, of modules that vanish for `|s| ≥ g`.

**The cone is a product of zigzags.** The coordinate of `𝔻 a` at `(t, S)` involves the coordinates
of `a` at `(t, S)` and at `(t + m, S*)`. So the coordinates are partitioned into the paths
`(r + k m, S), k even`, `(r + k m, S*), k odd`, one for each `0 ≤ r < m` and each `S`, and on each
path `𝔻` is the map of a weighted zigzag (`PowerSeries.zigzagMap`), whose weight increases by
`d k = r + k m - (-1) ^ k A(S)` along the edge `k`. It is positive for `k > g`, so each zigzag
map, and with it `𝔻`, is injective (`PowerSeries.injective_of_zigzag`).

The weight can have several local minima, but since the signs of `A(S)` alternate, two successive
increments add up to `d k + d (k + 1) = 2 r + (2 k + 1) m`, which is negative for `k ≤ -2` and
positive for `k ≥ 0`. So away from the middle of the path every step up towards the ends is
at least as large as the step down which may follow it, and the peaks are isolated
(`PowerSeries.IsZigzagBasin`). The bottom is at the node `0` if `r < A(S)` and `2 r ≤ m`, and
otherwise at `-1` if `r + A(S) < m` and at `-2` if not. The cokernel is then computed by
`PowerSeries.zigzagQuotientRangeEquiv`: every step down away from the bottom contributes a torsion
summand, and since `d k = t - A(T)` at the coordinate `(t, T)`, its size is `e(t, T)`.

The statements about the cokernel and the homology take the framing as an integer `n` with a proof
of `n = -m`, so they apply directly to a cone at a literal framing such as `-1`.

## Main definitions

* `TauCeti.borromeanSurgeryConeGenerator m (r, S)`: a node of minimal weight on the path through
  `(r, S)`.
* `TauCeti.borromeanSurgeryConeTorsionExponent m (t, T)`: the exponent of the torsion summand at the
  coordinate `(t, T)`.
* `TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv`: the cokernel of `𝔻` is the product of the
  free module on `Fin m × Finset (ι ⊕ ι)` and of the torsion summands.
* `TauCeti.borromeanSurgeryConeMapHomologyEquiv`: so is the homology of the cone.
* `TauCeti.borromeanSurgeryConeMapHomologyEquivOfLe`: the homology is free when `2 g ≤ m + 1`.

## Main results

* `TauCeti.borromeanSurgeryConeMap_injective`: `𝔻` is injective, for every negative framing
  and every genus.
* `TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv_symm_single_zero` and
  `TauCeti.borromeanSurgeryConeMapHomologyEquiv_symm_single_zero`: the free generators of the
  cokernel and of the homology are the classes of the coordinates
  `TauCeti.borromeanSurgeryConeGenerator`.
* `TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv_symm_zero_single_of_neg` and
  `TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv_symm_zero_single_of_pos`: the torsion
  generators of the cokernel are differences of two coordinates on the same path.
* `TauCeti.borromeanSurgeryConeMapHomologyEquiv_symm_zero_single_of_neg` and
  `TauCeti.borromeanSurgeryConeMapHomologyEquiv_symm_zero_single_of_pos`: so are the torsion
  generators of the homology.
* `TauCeti.borromeanSurgeryConeMapHomologyEquivOfLe_symm_single`: for `2 g ≤ m + 1`, the classes of
  the coordinates `TauCeti.borromeanSurgeryConeGenerator` form a basis of the homology.
* `TauCeti.forall_borromeanSurgeryConeTorsionExponent_eq_zero_iff`: the torsion part vanishes
  exactly when `2 g ≤ m + 1`.
* `TauCeti.finrank_homology_mappingCone_borromeanSurgeryConeMap`: the rank of the homology is
  `m * 4 ^ g`.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300), Section 5.2 (the
  Heegaard Floer homology of circle bundles over surfaces).
-/

public section

open Filter LinearMap PowerSeries

namespace TauCeti

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The paths -/

/-- The set at the node `k` of the path starting at `S`: it is `S` for even `k` and `S*` for odd
`k`. -/
private def pathSet (S : Finset (ι ⊕ ι)) (k : ℤ) : Finset (ι ⊕ ι) :=
  if Even k then S else borromeanFlip S

private theorem pathSet_pathSet (S : Finset (ι ⊕ ι)) (k : ℤ) : pathSet (pathSet S k) k = S := by
  unfold pathSet
  split_ifs <;> simp

private theorem borromeanFlip_pathSet (S : Finset (ι ⊕ ι)) (k : ℤ) :
    borromeanFlip (pathSet S k) = pathSet S (k + 1) := by
  by_cases hk : Even k <;> simp [pathSet, hk]

private theorem borromeanAlexander_pathSet_add_one (S : Finset (ι ⊕ ι)) (k : ℤ) :
    borromeanAlexander (pathSet S (k + 1)) = -borromeanAlexander (pathSet S k) := by
  rw [← borromeanFlip_pathSet, borromeanAlexander_borromeanFlip]

/-- The coordinates `(t, S)` are partitioned into paths: the node `k` of the path of the residue `r`
and the set `S` is `(k m + r, S)` for even `k` and `(k m + r, S*)` for odd `k`. -/
private def pathEquiv (m : ℕ) [NeZero m] :
    (Fin m × Finset (ι ⊕ ι)) × ℤ ≃ ℤ × Finset (ι ⊕ ι) where
  toFun x := ((Int.divModEquiv m).symm (x.2, x.1.1), pathSet x.1.2 x.2)
  invFun y := (((Int.divModEquiv m y.1).2, pathSet y.2 (Int.divModEquiv m y.1).1),
    (Int.divModEquiv m y.1).1)
  left_inv x := by simp only [Equiv.apply_symm_apply, pathSet_pathSet]
  right_inv y := by simp only [Prod.mk.eta, Equiv.symm_apply_apply, pathSet_pathSet]

private theorem pathEquiv_apply (m : ℕ) [NeZero m] (r : Fin m) (S : Finset (ι ⊕ ι)) (k : ℤ) :
    pathEquiv m ((r, S), k) = (k * m + r, pathSet S k) := by
  simp [pathEquiv]

private theorem pathEquiv_add_one (m : ℕ) [NeZero m] (i : Fin m × Finset (ι ⊕ ι)) (k : ℤ) :
    pathEquiv m (i, k + 1) =
      ((pathEquiv m (i, k)).1 + m, borromeanFlip (pathEquiv m (i, k)).2) := by
  rw [pathEquiv_apply, pathEquiv_apply, borromeanFlip_pathSet]
  exact Prod.ext (by ring) rfl

private theorem pathEquiv_sub_one (m : ℕ) [NeZero m] (i : Fin m × Finset (ι ⊕ ι)) (k : ℤ) :
    pathEquiv m (i, k - 1) =
      ((pathEquiv m (i, k)).1 - m, borromeanFlip (pathEquiv m (i, k)).2) := by
  have h := pathEquiv_add_one m i (k - 1)
  rw [sub_add_cancel] at h
  simp [h]

/-- The increment of the weight along the edge `k` of the path of `r` and `S`. -/
private def pathIncrement (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) (k : ℤ) : ℤ :=
  k * m + i.1 - borromeanAlexander (pathSet i.2 k)

/-- **The weight of every path increases strictly after the node `g`**, for every genus. -/
private theorem eventually_pos_pathIncrement (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) :
    ∀ᶠ k in atTop, 0 < pathIncrement m i k := by
  have hm : (1 : ℤ) ≤ m := by have := i.1.pos; omega
  refine (eventually_gt_atTop (Fintype.card ι : ℤ)).mono fun k hk => ?_
  have := borromeanAlexander_le_card (pathSet i.2 k)
  have : k ≤ k * m := by nlinarith
  simp only [pathIncrement]
  omega

/-- **The weight of every path decreases strictly up to the node `-g - 2`**, for every genus. -/
private theorem pathIncrement_neg (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) {k : ℤ}
    (hk : k < -Fintype.card ι - 1) : pathIncrement m i k < 0 := by
  have hr : (i.1 : ℤ) < m := by exact_mod_cast i.1.isLt
  have := neg_card_le_borromeanAlexander (pathSet i.2 k)
  have : (k + 1) * m ≤ k + 1 := by nlinarith
  have : (k + 1) * m = k * m + m := by ring
  simp only [pathIncrement]
  omega

/-- The increment of the weight along the edge which ends at the coordinate `(t, T)` is
`t - A(T)`. -/
private theorem pathIncrement_eq (m : ℕ) [NeZero m] (i : Fin m × Finset (ι ⊕ ι)) (k : ℤ) :
    pathIncrement m i k = (pathEquiv m (i, k)).1 - borromeanAlexander (pathEquiv m (i, k)).2 := by
  rw [pathEquiv_apply, pathIncrement]

/-- Every coordinate `(t, T)` is a node `k` of a path, with `t = k m + r` for the residue `r` of the
path, and the edge ending there has increment `t - A(T)`. -/
private theorem exists_pathEquiv_eq (m : ℕ) [NeZero m] (t : ℤ) (T : Finset (ι ⊕ ι)) :
    ∃ (i : Fin m × Finset (ι ⊕ ι)) (k : ℤ), pathEquiv m (i, k) = (t, T) ∧ t = k * m + i.1 ∧
      pathIncrement m i k = t - borromeanAlexander T := by
  obtain ⟨⟨i, k⟩, hik⟩ := (pathEquiv m).surjective (t, T)
  refine ⟨i, k, hik, ?_, by rw [pathIncrement_eq, hik]⟩
  have h := congrArg Prod.fst hik
  rw [pathEquiv_apply] at h
  exact h.symm

/-- The weight increases by `2 t + m` along the two edges after the node before `(t, T)`. -/
private theorem pathIncrement_add (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) (k : ℤ) :
    pathIncrement m i k + pathIncrement m i (k + 1) = 2 * (k * m + i.1) + m := by
  simp only [pathIncrement, borromeanAlexander_pathSet_add_one]
  ring

/-- A node of minimal weight on the path of `r` and `S`: one of the nodes `0`, `-1` and `-2`. -/
private def pathMinimum (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) : ℤ :=
  if (i.1 : ℤ) < borromeanAlexander i.2 ∧ 2 * (i.1 : ℤ) ≤ m then 0
  else if i.1 + borromeanAlexander i.2 < m then -1 else -2

private theorem pathIncrement_zero (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) :
    pathIncrement m i 0 = i.1 - borromeanAlexander i.2 := by
  simp [pathIncrement, pathSet]

private theorem pathIncrement_neg_one (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) :
    pathIncrement m i (-1) = i.1 - m + borromeanAlexander i.2 := by
  simp [pathIncrement, pathSet]
  ring

/-- **Every path is a basin with isolated peaks**, for every genus, with its bottom at
`pathMinimum m i`: the increments along two successive edges add up to `2 r + (2 k + 1) m`, which
increases with `k`. -/
private theorem isZigzagBasin_pathIncrement (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) :
    IsZigzagBasin (pathIncrement m i) (pathMinimum m i) := by
  have hr : (i.1 : ℤ) < m := by exact_mod_cast i.1.isLt
  have h0 := pathIncrement_zero m i
  have h1 := pathIncrement_neg_one m i
  have hs := pathIncrement_add m i
  have hs0 := hs 0
  have hs1 := hs (-1)
  have hs2 := hs (-2)
  norm_num at hs0 hs1 hs2
  have hj : pathMinimum m i = 0 ∧ (i.1 : ℤ) < borromeanAlexander i.2 ∧ 2 * (i.1 : ℤ) ≤ m ∨
      pathMinimum m i = -1 ∧ borromeanAlexander i.2 ≤ i.1 ∧ i.1 + borromeanAlexander i.2 < m ∨
      pathMinimum m i = -2 ∧ m ≤ i.1 + borromeanAlexander i.2 ∧
        (borromeanAlexander i.2 ≤ i.1 ∨ (m : ℤ) < 2 * i.1) := by
    unfold pathMinimum
    split_ifs <;> omega
  refine ⟨?_, ?_, fun k hk hd => ?_, fun k hk hd => ?_, ?_, ?_⟩
  · rcases hj with ⟨h, hj⟩ | ⟨h, hj⟩ | ⟨h, hj⟩ <;> rw [h] <;> omega
  · rcases hj with ⟨h, hj⟩ | ⟨h, hj⟩ | ⟨h, hj⟩ <;> rw [h] <;> norm_num <;> omega
  · obtain hk' | rfl : k ≤ -2 ∨ k = -1 := by omega
    · have : k * m ≤ -2 * m := by nlinarith
      rw [hs]
      omega
    · norm_num
      omega
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by ring⟩
    rw [add_sub_cancel_right]
    obtain hl | rfl : 0 ≤ l ∨ l = -1 := by omega
    · have : 0 ≤ l * m := by positivity
      rw [hs]
      omega
    · norm_num at hd ⊢
      omega
  · refine ((eventually_ge_atTop (0 : ℤ)).and (eventually_pos_pathIncrement m i)).frequently.mono
      fun k hk => ⟨hk.2, ?_⟩
    have : 0 ≤ k * m := by have := hk.1; positivity
    rw [hs]
    omega
  · refine ((eventually_lt_atBot (-Fintype.card ι - 1 : ℤ)).mono fun k hk => ?_).frequently
    have := pathIncrement_neg m i hk
    have := pathIncrement_neg m i (k := k - 1) (by omega)
    omega

/-- On each path, `𝔻` is the map of a weighted zigzag. -/
private theorem borromeanSurgeryConeMap_pathEquiv {n : ℤ} (m : ℕ) [NeZero m] (hn : n = -m)
    (a : ℤ × Finset (ι ⊕ ι) → R⟦X⟧) (i : Fin m × Finset (ι ⊕ ι)) (k : ℤ) :
    borromeanSurgeryConeMap R ι n (Function.curry a) (pathEquiv m (i, k)).1
        (pathEquiv m (i, k)).2 =
      zigzagMap (pathIncrement m i) (fun l => a (pathEquiv m (i, l))) k := by
  obtain ⟨r, S⟩ := i
  have h := borromeanAlexander_pathSet_add_one S k
  simp only [pathEquiv_apply, borromeanSurgeryConeMap_apply, zigzagMap_apply, pathIncrement,
    Function.curry_apply, borromeanFlip_pathSet, h]
  rw [show k * (m : ℤ) + r - n = (k + 1) * m + r by rw [hn]; ring, neg_sub, sub_neg_eq_add]

/-! ### The kernel and the cokernel -/

/-- The map `𝔻` read on families indexed by pairs. -/
private noncomputable def uncurriedConeMap (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]
    (n : ℤ) : (ℤ × Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] ℤ × Finset (ι ⊕ ι) → R⟦X⟧ :=
  (LinearEquiv.curry R⟦X⟧ R⟦X⟧ ℤ (Finset (ι ⊕ ι))).symm.toLinearMap ∘ₗ
    borromeanSurgeryConeMap R ι n ∘ₗ
      (LinearEquiv.curry R⟦X⟧ R⟦X⟧ ℤ (Finset (ι ⊕ ι))).toLinearMap

@[simp]
private theorem uncurriedConeMap_apply (n : ℤ) (a : ℤ × Finset (ι ⊕ ι) → R⟦X⟧)
    (x : ℤ × Finset (ι ⊕ ι)) :
    uncurriedConeMap R ι n a x = borromeanSurgeryConeMap R ι n (Function.curry a) x.1 x.2 := by
  simp [uncurriedConeMap, Function.uncurry_def, -borromeanSurgeryConeMap_apply]

/-- On each path, the map `𝔻` read on families indexed by pairs is the map of a weighted zigzag. -/
private theorem uncurriedConeMap_pathEquiv {n : ℤ} (m : ℕ) [NeZero m] (hn : n = -m)
    (a : ℤ × Finset (ι ⊕ ι) → R⟦X⟧) (i : Fin m × Finset (ι ⊕ ι)) (k : ℤ) :
    uncurriedConeMap R ι n a (pathEquiv m (i, k)) =
      zigzagMap (pathIncrement m i) (fun l => a (pathEquiv m (i, l))) k :=
  (uncurriedConeMap_apply n a _).trans (borromeanSurgeryConeMap_pathEquiv m hn a i k)

/-- **The map `𝔻` of the completed `n`-surgery cone of the Borromean knot of genus `g` is
injective** for every negative framing `n` and every genus `g`: the homology of the cone is
concentrated in the cokernel. -/
theorem borromeanSurgeryConeMap_injective {n : ℤ} (hn : n < 0) :
    Function.Injective (borromeanSurgeryConeMap R ι n) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have : NeZero m := ⟨by omega⟩
  have h := injective_of_zigzag (T := uncurriedConeMap R ι n) (pathEquiv m) (pathEquiv m)
    (fun i => (eventually_pos_pathIncrement m i).mono fun _ => le_of_lt)
    (fun i => (eventually_pos_pathIncrement m i).frequently) (uncurriedConeMap_pathEquiv m hm)
  let c := LinearEquiv.curry R⟦X⟧ R⟦X⟧ ℤ (Finset (ι ⊕ ι))
  intro a b hab
  refine c.symm.injective (h (funext fun x => ?_))
  simp only [uncurriedConeMap_apply, c, LinearEquiv.coe_curry_symm, Function.curry_uncurry, hab]

/-- The coordinate `(t, T)` whose class generates the free summand of the residue `r` and the
monomial `x_S` in the cokernel of the completed `(-m)`-surgery cone of the Borromean knot: it is
`(r, S)` if `r < A(S)` and `2 r ≤ m`, and otherwise `(r - m, S*)` if `r + A(S) < m` and
`(r - 2 m, S)` if not. It is a node of minimal weight on the path through `(r, S)`. -/
def borromeanSurgeryConeGenerator (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) : ℤ × Finset (ι ⊕ ι) :=
  if (i.1 : ℤ) < borromeanAlexander i.2 ∧ 2 * (i.1 : ℤ) ≤ m then (i.1, i.2)
  else if i.1 + borromeanAlexander i.2 < m then (i.1 - m, borromeanFlip i.2)
  else (i.1 - 2 * m, i.2)

theorem borromeanSurgeryConeGenerator_def (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) :
    borromeanSurgeryConeGenerator m i =
      if (i.1 : ℤ) < borromeanAlexander i.2 ∧ 2 * (i.1 : ℤ) ≤ m then ((i.1 : ℤ), i.2)
      else if i.1 + borromeanAlexander i.2 < m then (i.1 - m, borromeanFlip i.2)
      else (i.1 - 2 * m, i.2) :=
  (rfl)

private theorem pathEquiv_pathMinimum (m : ℕ) [NeZero m] (i : Fin m × Finset (ι ⊕ ι)) :
    pathEquiv m (i, pathMinimum m i) = borromeanSurgeryConeGenerator m i := by
  rw [pathEquiv_apply, pathMinimum, borromeanSurgeryConeGenerator_def]
  split_ifs <;> simp [pathSet] <;> ring

omit [DecidableEq ι] in
/-- The exponent of the `U`-torsion summand which the coordinate `(t, T)` contributes to the
homology of the completed `(-m)`-surgery cone of the Borromean knot. It is `0` if `t` is the
representative of its residue modulo `m` with `-m < 2 t ≤ m`, one of smallest absolute value, and
otherwise it is `max(A(T) - t, 0)` for `t > 0` and `max(t - A(T), 0)` for `t ≤ 0`. -/
def borromeanSurgeryConeTorsionExponent (m : ℕ) (y : ℤ × Finset (ι ⊕ ι)) : ℕ :=
  if -(m : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ m then 0
  else if 0 < y.1 then (borromeanAlexander y.2 - y.1).toNat
  else (y.1 - borromeanAlexander y.2).toNat

omit [DecidableEq ι] in
theorem borromeanSurgeryConeTorsionExponent_def (m : ℕ) (y : ℤ × Finset (ι ⊕ ι)) :
    borromeanSurgeryConeTorsionExponent m y =
      if -(m : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ m then 0
      else if 0 < y.1 then (borromeanAlexander y.2 - y.1).toNat
      else (y.1 - borromeanAlexander y.2).toNat :=
  (rfl)

omit [DecidableEq ι] in
/-- The torsion exponents are at most the genus. -/
theorem borromeanSurgeryConeTorsionExponent_le_card (m : ℕ) (y : ℤ × Finset (ι ⊕ ι)) :
    borromeanSurgeryConeTorsionExponent m y ≤ Fintype.card ι := by
  have := neg_card_le_borromeanAlexander y.2
  have := borromeanAlexander_le_card y.2
  rw [borromeanSurgeryConeTorsionExponent_def]
  split_ifs <;> omega

omit [DecidableEq ι] in
/-- **There is no torsion at `(t, T)` for `|t| ≥ g`**, so only finitely many of the torsion summands
of the homology of the surgery cone are nonzero. -/
theorem borromeanSurgeryConeTorsionExponent_eq_zero_of_card_le (m : ℕ) {y : ℤ × Finset (ι ⊕ ι)}
    (hy : (Fintype.card ι : ℤ) ≤ |y.1|) : borromeanSurgeryConeTorsionExponent m y = 0 := by
  have := neg_card_le_borromeanAlexander y.2
  have := borromeanAlexander_le_card y.2
  rw [borromeanSurgeryConeTorsionExponent_def]
  rcases le_abs.1 hy with hy | hy <;> split_ifs <;> omega

omit [DecidableEq ι] in
/-- **All torsion exponents vanish exactly when `2 g ≤ m + 1`.** For larger genus the exponent at
`(1 - g, ∅)` is `1`. -/
theorem forall_borromeanSurgeryConeTorsionExponent_eq_zero_iff (m : ℕ) :
    (∀ y : ℤ × Finset (ι ⊕ ι), borromeanSurgeryConeTorsionExponent m y = 0) ↔
      2 * Fintype.card ι ≤ m + 1 := by
  refine ⟨fun h => ?_, fun hg y => ?_⟩
  · have h1 := h (1 - Fintype.card ι, ∅)
    rw [borromeanSurgeryConeTorsionExponent_def, borromeanAlexander_def, Finset.card_empty] at h1
    split_ifs at h1 <;> omega
  · have := neg_card_le_borromeanAlexander y.2
    have := borromeanAlexander_le_card y.2
    rw [borromeanSurgeryConeTorsionExponent_def]
    split_ifs <;> omega

private theorem borromeanSurgeryConeTorsionExponent_pathEquiv (m : ℕ) [NeZero m]
    (i : Fin m × Finset (ι ⊕ ι)) (k : ℤ) :
    borromeanSurgeryConeTorsionExponent m (pathEquiv m (i, k)) =
      zigzagTorsionExponent (pathIncrement m i) (pathMinimum m i) k := by
  have hr : (i.1 : ℤ) < m := by exact_mod_cast i.1.isLt
  have h0 := pathIncrement_zero m i
  have h1 := pathIncrement_neg_one m i
  have hd := pathIncrement_eq m i k
  have ht : (pathEquiv m (i, k)).1 = k * m + i.1 := by rw [pathEquiv_apply]
  have he : zigzagTorsionExponent (pathIncrement m i) (pathMinimum m i) k =
      if k ≤ pathMinimum m i then (pathIncrement m i k).toNat
        else (-pathIncrement m i k).toNat := by
    split_ifs with hk
    · exact zigzagTorsionExponent_of_le _ hk
    · exact zigzagTorsionExponent_of_lt _ (not_le.1 hk)
  rw [borromeanSurgeryConeTorsionExponent_def, he]
  obtain hk | rfl | rfl | hk : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ 1 ≤ k := by omega
  · have : k * m ≤ -2 * m := by nlinarith
    unfold pathMinimum
    split_ifs <;> omega
  · unfold pathMinimum
    split_ifs <;> omega
  · unfold pathMinimum
    split_ifs <;> omega
  · have : (m : ℤ) ≤ k * m := by nlinarith
    unfold pathMinimum
    split_ifs <;> omega

private theorem map_curry_range_uncurriedConeMap (n : ℤ) :
    (range (uncurriedConeMap R ι n)).map
        (LinearEquiv.curry R⟦X⟧ R⟦X⟧ ℤ (Finset (ι ⊕ ι))).toLinearMap =
      range (borromeanSurgeryConeMap R ι n) := by
  rw [← range_comp, uncurriedConeMap, ← comp_assoc, ← comp_assoc, LinearEquiv.comp_symm, id_comp,
    range_comp_of_range_eq_top _ (LinearEquiv.range _)]

omit [Fintype ι] in
private theorem curry_single_sub_single (y y' : ℤ × Finset (ι ⊕ ι)) (c c' : R⟦X⟧) :
    Function.curry (Pi.single y c - Pi.single y' c' : ℤ × Finset (ι ⊕ ι) → R⟦X⟧) =
      Pi.single y.1 (Pi.single y.2 c) - Pi.single y'.1 (Pi.single y'.2 c') := by
  rw [← Pi.curry_single, ← Pi.curry_single]
  rfl

variable (R) in
/-- **The cokernel of the completed `n`-surgery cone of the Borromean knot of genus `g`**, for
`n = -m` and `m ≥ 1`, is the product of one copy of `R⟦U⟧` for each residue modulo `m` and each
monomial of `Λ^* H¹(Σ)`, and of the torsion modules `R⟦U⟧ ⧸ (U ^ e(t, T))` for all coordinates
`(t, T)`, where `e` is `TauCeti.borromeanSurgeryConeTorsionExponent`. The free summands are
generated by the classes of the coordinates `TauCeti.borromeanSurgeryConeGenerator`
(`TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv_symm_single_zero`), and the generators of the
torsion summands are given in
`TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv_symm_zero_single_of_neg` and
`TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv_symm_zero_single_of_pos`. -/
noncomputable def borromeanSurgeryConeMapQuotientRangeEquiv {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) :
    ((ℤ → Finset (ι ⊕ ι) → R⟦X⟧) ⧸ range (borromeanSurgeryConeMap R ι n)) ≃ₗ[R⟦X⟧]
      (Fin m × Finset (ι ⊕ ι) → R⟦X⟧) × ((y : ℤ × Finset (ι ⊕ ι)) →
        R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ borromeanSurgeryConeTorsionExponent m y}) :=
  (Submodule.Quotient.equiv _ _ (LinearEquiv.curry R⟦X⟧ R⟦X⟧ ℤ (Finset (ι ⊕ ι)))
      (map_curry_range_uncurriedConeMap n)).symm ≪≫ₗ
    zigzagQuotientRangeEquiv (T := uncurriedConeMap R ι n) (pathEquiv m) (pathEquiv m)
      (isZigzagBasin_pathIncrement m) (borromeanSurgeryConeTorsionExponent_pathEquiv m)
      (uncurriedConeMap_pathEquiv m hn)

/-- The inverse of `borromeanSurgeryConeMapQuotientRangeEquiv`, read on families indexed by
pairs. -/
private theorem borromeanSurgeryConeMapQuotientRangeEquiv_symm_eq {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) {x} {b : ℤ × Finset (ι ⊕ ι) → R⟦X⟧}
    (hx : (zigzagQuotientRangeEquiv (T := uncurriedConeMap R ι n) (pathEquiv m) (pathEquiv m)
      (isZigzagBasin_pathIncrement m) (borromeanSurgeryConeTorsionExponent_pathEquiv m)
      (uncurriedConeMap_pathEquiv m hn)).symm x = Submodule.Quotient.mk b) :
    (borromeanSurgeryConeMapQuotientRangeEquiv R m hn).symm x =
      Submodule.Quotient.mk (Function.curry b) := by
  rw [borromeanSurgeryConeMapQuotientRangeEquiv, LinearEquiv.symm_trans_apply, hx,
    LinearEquiv.symm_symm, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_curry]

/-- **The free generator of the residue `r` and the monomial `x_S`** of the cokernel of the
completed `(-m)`-surgery cone is the class of the coordinate
`TauCeti.borromeanSurgeryConeGenerator m (r, S)`. -/
@[simp]
theorem borromeanSurgeryConeMapQuotientRangeEquiv_symm_single_zero {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) (i : Fin m × Finset (ι ⊕ ι)) (c : R⟦X⟧) :
    (borromeanSurgeryConeMapQuotientRangeEquiv R m hn).symm (Pi.single i c, 0) =
      Submodule.Quotient.mk (Pi.single (borromeanSurgeryConeGenerator m i).1
        (Pi.single (borromeanSurgeryConeGenerator m i).2 c)) := by
  rw [borromeanSurgeryConeMapQuotientRangeEquiv_symm_eq m hn
    (zigzagQuotientRangeEquiv_symm_single_zero _ _ _ _ _ i c), pathEquiv_pathMinimum,
    Pi.curry_single]

/-- **The torsion generators at negative `t`**: if `2 t ≤ -m` and `A(T) < t`, the generator of the
summand `R⟦U⟧ ⧸ (U ^ (t - A(T)))` of the cokernel at `(t, T)` is the class
`[t - m, T*] - U ^ (-2 t - m) [t + m, T*]`. -/
theorem borromeanSurgeryConeMapQuotientRangeEquiv_symm_zero_single_of_neg {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) {t : ℤ} {S : Finset (ι ⊕ ι)} (ht : 2 * t ≤ -m) (hS : borromeanAlexander S < t)
    (c : R⟦X⟧) :
    (borromeanSurgeryConeMapQuotientRangeEquiv R m hn).symm
        (0, Pi.single (t, S) (Submodule.Quotient.mk c)) =
      Submodule.Quotient.mk (Pi.single (t - m) (Pi.single (borromeanFlip S) c) -
        Pi.single (t + m) (Pi.single (borromeanFlip S) (X ^ (-(2 * t + m)).toNat * c))) := by
  obtain ⟨i, k, hik, ht', hd⟩ := exists_pathEquiv_eq m t S
  have hr : (i.1 : ℤ) < m := by exact_mod_cast i.1.isLt
  have hs := pathIncrement_add m i k
  rw [← ht'] at hs
  have hk : k < pathMinimum m i := by
    have h1 := pathIncrement_neg_one m i
    have h2 := pathIncrement_add m i (-2)
    norm_num at h2
    obtain hk | rfl | rfl | hk : k ≤ -3 ∨ k = -2 ∨ k = -1 ∨ 0 ≤ k := by omega
    · unfold pathMinimum
      split_ifs <;> omega
    · unfold pathMinimum
      split_ifs <;> omega
    · unfold pathMinimum
      split_ifs <;> omega
    · have : 0 ≤ k * m := by positivity
      omega
  rw [← hik, borromeanSurgeryConeMapQuotientRangeEquiv_symm_eq m hn
    (zigzagQuotientRangeEquiv_symm_zero_single_of_lt _ _ _ _ _ hk (by omega) c), hs,
    pathEquiv_sub_one, pathEquiv_add_one, hik]
  rw [curry_single_sub_single]

/-- **The torsion generators at positive `t`**: if `m < 2 t` and `t < A(T)`, the generator of the
summand `R⟦U⟧ ⧸ (U ^ (A(T) - t))` of the cokernel at `(t, T)` is the class
`[t, T] - U ^ (2 t - m) [t - 2 m, T]`. -/
theorem borromeanSurgeryConeMapQuotientRangeEquiv_symm_zero_single_of_pos {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) {t : ℤ} {S : Finset (ι ⊕ ι)} (ht : m < 2 * t) (hS : t < borromeanAlexander S)
    (c : R⟦X⟧) :
    (borromeanSurgeryConeMapQuotientRangeEquiv R m hn).symm
        (0, Pi.single (t, S) (Submodule.Quotient.mk c)) =
      Submodule.Quotient.mk (Pi.single t (Pi.single S c) -
        Pi.single (t - 2 * m) (Pi.single S (X ^ (2 * t - m).toNat * c))) := by
  obtain ⟨i, k, hik, ht', hd⟩ := exists_pathEquiv_eq m t S
  have hr : (i.1 : ℤ) < m := by exact_mod_cast i.1.isLt
  have hs : pathIncrement m i (k - 1) + pathIncrement m i k = 2 * t - m := by
    have h := pathIncrement_add m i (k - 1)
    rw [sub_add_cancel] at h
    rw [h, ht']
    ring
  have hk : pathMinimum m i + 1 < k := by
    have h0 := pathIncrement_zero m i
    have h1 := pathIncrement_add m i 0
    norm_num at h1
    obtain hk | rfl | rfl | hk : k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    · have : k * m ≤ -1 * m := by nlinarith
      omega
    · unfold pathMinimum
      split_ifs <;> omega
    · unfold pathMinimum
      split_ifs <;> omega
    · unfold pathMinimum
      split_ifs <;> omega
  have hk2 : pathEquiv m (i, k - 2) = (t - 2 * m, S) := by
    rw [show k - 2 = k - 1 - 1 by ring, pathEquiv_sub_one, pathEquiv_sub_one, hik,
      borromeanFlip_borromeanFlip]
    exact Prod.ext (by ring) rfl
  rw [← hik, borromeanSurgeryConeMapQuotientRangeEquiv_symm_eq m hn
    (zigzagQuotientRangeEquiv_symm_zero_single_of_gt _ _ _ _ _ hk (by omega) c), hs, hk2, hik]
  rw [curry_single_sub_single]

variable (R) in
/-- **The homology of the completed `n`-surgery cone of the Borromean knot of genus `g`**, for
`n = -m` and `m ≥ 1`, is the product of one copy of `R⟦U⟧` for each residue modulo `m` and each
monomial of `Λ^* H¹(Σ)`, and of the torsion modules `R⟦U⟧ ⧸ (U ^ e(t, T))` for all coordinates
`(t, T)`, where `e` is `TauCeti.borromeanSurgeryConeTorsionExponent`: since `𝔻` is injective, it is
the cokernel of `𝔻` (`TauCeti.borromeanSurgeryConeMapHomologyEquiv_mk`). -/
noncomputable def borromeanSurgeryConeMapHomologyEquiv {n : ℤ} (m : ℕ) [NeZero m] (hn : n = -m) :
    (mappingCone 0 0 (borromeanSurgeryConeMap R ι n)).homology
        (mappingCone_zero_zero_comp_self _) ≃ₗ[R⟦X⟧]
      (Fin m × Finset (ι ⊕ ι) → R⟦X⟧) × ((y : ℤ × Finset (ι ⊕ ι)) →
        R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ borromeanSurgeryConeTorsionExponent m y}) :=
  haveI : Subsingleton (ker (borromeanSurgeryConeMap R ι n)) :=
    (Submodule.subsingleton_iff_eq_bot).2 (ker_eq_bot.2 (borromeanSurgeryConeMap_injective
      (by have := NeZero.pos m; omega)))
  letI : Unique (ker (borromeanSurgeryConeMap R ι n)) := uniqueOfSubsingleton 0
  mappingConeZeroZeroHomologyEquiv _ ≪≫ₗ LinearEquiv.uniqueProd ≪≫ₗ
    borromeanSurgeryConeMapQuotientRangeEquiv R m hn

/-- The class of a cycle `(a, b)` of the cone has the coordinates of the class of `b` in the
cokernel of `𝔻`. -/
@[simp]
theorem borromeanSurgeryConeMapHomologyEquiv_mk {n : ℤ} (m : ℕ) [NeZero m] (hn : n = -m)
    (z : ker (mappingCone 0 0 (borromeanSurgeryConeMap R ι n))) :
    borromeanSurgeryConeMapHomologyEquiv R m hn (Submodule.Quotient.mk z) =
      borromeanSurgeryConeMapQuotientRangeEquiv R m hn
        (Submodule.Quotient.mk (z : (ℤ → Finset (ι ⊕ ι) → R⟦X⟧) × (ℤ → _ → R⟦X⟧)).2) := by
  simp only [borromeanSurgeryConeMapHomologyEquiv, LinearEquiv.trans_apply,
    mappingConeZeroZeroHomologyEquiv_mk, LinearEquiv.uniqueProd_apply]

/-- **The free generator of the residue `r` and the monomial `x_S`** of the homology of the
completed `(-m)`-surgery cone is the class of the coordinate
`TauCeti.borromeanSurgeryConeGenerator m (r, S)` of `∏_s 𝔅_s`. -/
@[simp]
theorem borromeanSurgeryConeMapHomologyEquiv_symm_single_zero {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) (i : Fin m × Finset (ι ⊕ ι)) (c : R⟦X⟧) :
    (borromeanSurgeryConeMapHomologyEquiv R m hn).symm (Pi.single i c, 0) =
      Submodule.Quotient.mk ⟨(0, Pi.single (borromeanSurgeryConeGenerator m i).1
        (Pi.single (borromeanSurgeryConeGenerator m i).2 c)),
          mem_ker_mappingCone_zero_zero_iff.2 (zero_mem _)⟩ := by
  rw [LinearEquiv.symm_apply_eq, borromeanSurgeryConeMapHomologyEquiv_mk,
    ← LinearEquiv.symm_apply_eq, borromeanSurgeryConeMapQuotientRangeEquiv_symm_single_zero]

/-- **The torsion generators of the homology at negative `t`**: if `2 t ≤ -m` and `A(T) < t`, the
generator of the summand `R⟦U⟧ ⧸ (U ^ (t - A(T)))` of the homology at `(t, T)` is the class of the
cycle `[t - m, T*] - U ^ (-2 t - m) [t + m, T*]` in `∏_s 𝔅_s`. -/
theorem borromeanSurgeryConeMapHomologyEquiv_symm_zero_single_of_neg {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) {t : ℤ} {S : Finset (ι ⊕ ι)} (ht : 2 * t ≤ -m) (hS : borromeanAlexander S < t)
    (c : R⟦X⟧) :
    (borromeanSurgeryConeMapHomologyEquiv R m hn).symm
        (0, Pi.single (t, S) (Submodule.Quotient.mk c)) =
      Submodule.Quotient.mk ⟨(0, Pi.single (t - m) (Pi.single (borromeanFlip S) c) -
        Pi.single (t + m) (Pi.single (borromeanFlip S) (X ^ (-(2 * t + m)).toNat * c))),
          mem_ker_mappingCone_zero_zero_iff.2 (zero_mem _)⟩ := by
  rw [LinearEquiv.symm_apply_eq, borromeanSurgeryConeMapHomologyEquiv_mk,
    ← LinearEquiv.symm_apply_eq,
    borromeanSurgeryConeMapQuotientRangeEquiv_symm_zero_single_of_neg m hn ht hS]

/-- **The torsion generators of the homology at positive `t`**: if `m < 2 t` and `t < A(T)`, the
generator of the summand `R⟦U⟧ ⧸ (U ^ (A(T) - t))` of the homology at `(t, T)` is the class of the
cycle `[t, T] - U ^ (2 t - m) [t - 2 m, T]` in `∏_s 𝔅_s`. -/
theorem borromeanSurgeryConeMapHomologyEquiv_symm_zero_single_of_pos {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) {t : ℤ} {S : Finset (ι ⊕ ι)} (ht : m < 2 * t) (hS : t < borromeanAlexander S)
    (c : R⟦X⟧) :
    (borromeanSurgeryConeMapHomologyEquiv R m hn).symm
        (0, Pi.single (t, S) (Submodule.Quotient.mk c)) =
      Submodule.Quotient.mk ⟨(0, Pi.single t (Pi.single S c) -
        Pi.single (t - 2 * m) (Pi.single S (X ^ (2 * t - m).toNat * c))),
          mem_ker_mappingCone_zero_zero_iff.2 (zero_mem _)⟩ := by
  rw [LinearEquiv.symm_apply_eq, borromeanSurgeryConeMapHomologyEquiv_mk,
    ← LinearEquiv.symm_apply_eq,
    borromeanSurgeryConeMapQuotientRangeEquiv_symm_zero_single_of_pos m hn ht hS]

variable (R) in
/-- **The homology of the completed `n`-surgery cone of the Borromean knot of genus `g` is free**,
for `n = -m`, when `m ≥ 1` and `2 g ≤ m + 1`, with one generator for each residue modulo `m` and
each monomial of `Λ^* H¹(Σ)`: these are the coordinates of
`TauCeti.borromeanSurgeryConeMapHomologyEquiv` in the free summands, since the torsion summands
vanish. -/
noncomputable def borromeanSurgeryConeMapHomologyEquivOfLe {n : ℤ} (m : ℕ) [NeZero m] (hn : n = -m)
    (hg : 2 * Fintype.card ι ≤ m + 1) :
    (mappingCone 0 0 (borromeanSurgeryConeMap R ι n)).homology
        (mappingCone_zero_zero_comp_self _) ≃ₗ[R⟦X⟧] (Fin m × Finset (ι ⊕ ι) → R⟦X⟧) :=
  haveI (y : ℤ × Finset (ι ⊕ ι)) : Subsingleton
      (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ borromeanSurgeryConeTorsionExponent m y}) := by
    rw [(forall_borromeanSurgeryConeTorsionExponent_eq_zero_iff m).2 hg y, pow_zero,
      Ideal.span_singleton_one]
    infer_instance
  letI : Unique ((y : ℤ × Finset (ι ⊕ ι)) →
      R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ borromeanSurgeryConeTorsionExponent m y}) :=
    uniqueOfSubsingleton 0
  borromeanSurgeryConeMapHomologyEquiv R m hn ≪≫ₗ LinearEquiv.prodUnique

@[simp]
theorem borromeanSurgeryConeMapHomologyEquivOfLe_apply {n : ℤ} (m : ℕ) [NeZero m] (hn : n = -m)
    (hg : 2 * Fintype.card ι ≤ m + 1)
    (z : (mappingCone 0 0 (borromeanSurgeryConeMap R ι n)).homology
      (mappingCone_zero_zero_comp_self _)) :
    borromeanSurgeryConeMapHomologyEquivOfLe R m hn hg z =
      (borromeanSurgeryConeMapHomologyEquiv R m hn z).1 := by
  simp only [borromeanSurgeryConeMapHomologyEquivOfLe, LinearEquiv.trans_apply,
    LinearEquiv.prodUnique_apply]

/-- The inverse of `TauCeti.borromeanSurgeryConeMapHomologyEquivOfLe` is the inverse of
`TauCeti.borromeanSurgeryConeMapHomologyEquiv` on the free summands. -/
theorem borromeanSurgeryConeMapHomologyEquivOfLe_symm_apply {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) (hg : 2 * Fintype.card ι ≤ m + 1) (φ : Fin m × Finset (ι ⊕ ι) → R⟦X⟧) :
    (borromeanSurgeryConeMapHomologyEquivOfLe R m hn hg).symm φ =
      (borromeanSurgeryConeMapHomologyEquiv R m hn).symm (φ, 0) := by
  rw [LinearEquiv.symm_apply_eq, borromeanSurgeryConeMapHomologyEquivOfLe_apply,
    LinearEquiv.apply_symm_apply]

/-- **The basis of the free homology for `2 g ≤ m + 1`**: the generator of the residue `r` and the
monomial `x_S` is the class of the coordinate `TauCeti.borromeanSurgeryConeGenerator m (r, S)` of
`∏_s 𝔅_s`. -/
@[simp]
theorem borromeanSurgeryConeMapHomologyEquivOfLe_symm_single {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) (hg : 2 * Fintype.card ι ≤ m + 1) (i : Fin m × Finset (ι ⊕ ι)) (c : R⟦X⟧) :
    (borromeanSurgeryConeMapHomologyEquivOfLe R m hn hg).symm (Pi.single i c) =
      Submodule.Quotient.mk ⟨(0, Pi.single (borromeanSurgeryConeGenerator m i).1
        (Pi.single (borromeanSurgeryConeGenerator m i).2 c)),
          mem_ker_mappingCone_zero_zero_iff.2 (zero_mem _)⟩ := by
  rw [borromeanSurgeryConeMapHomologyEquivOfLe_symm_apply,
    borromeanSurgeryConeMapHomologyEquiv_symm_single_zero]

/-- The homology of the completed `n`-surgery cone of the Borromean knot of genus `g`, for `n = -m`
and `m ≥ 1`, has rank `m * 4 ^ g`: the summands other than the free ones are killed by `U ^ g`. For
`R = 𝔽₂`, where the cone computes the Heegaard Floer homology of the circle bundle of Euler number
`-m`, this is rank `4 ^ g` for each of its `m` torsion spinᶜ structures; over other rings `R` the
cone is the same formula, not a surgery cone. -/
theorem finrank_homology_mappingCone_borromeanSurgeryConeMap [Nontrivial R] {n : ℤ} (m : ℕ)
    [NeZero m] (hn : n = -m) :
    Module.finrank R⟦X⟧ ((mappingCone 0 0 (borromeanSurgeryConeMap R ι n)).homology
      (mappingCone_zero_zero_comp_self _)) = m * 4 ^ Fintype.card ι := by
  let f := LinearMap.fst R⟦X⟧ (Fin m × Finset (ι ⊕ ι) → R⟦X⟧) ((y : ℤ × Finset (ι ⊕ ι)) →
    R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ borromeanSurgeryConeTorsionExponent m y})
  have hf : ker f ≤ Submodule.torsion R⟦X⟧ _ := by
    rintro ⟨φ, q⟩ hφ
    obtain rfl : φ = 0 := by rwa [LinearMap.mem_ker, LinearMap.fst_apply] at hφ
    have hX : (X : R⟦X⟧) ^ Fintype.card ι ∈ nonZeroDivisors R⟦X⟧ :=
      pow_mem MvPowerSeries.X_mem_nonZeroDivisors _
    refine (Submodule.mem_torsion_iff _).2 ⟨⟨_, hX⟩, Prod.ext (smul_zero _) (funext fun y => ?_)⟩
    obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (q y)
    simp only [Submonoid.mk_smul, Prod.smul_mk, Pi.smul_apply, Prod.snd_zero, Pi.zero_apply]
    rw [← hp, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton]
    exact (pow_dvd_pow X (borromeanSurgeryConeTorsionExponent_le_card m y)).mul_right p
  rw [(borromeanSurgeryConeMapHomologyEquiv R m hn).finrank_eq,
    ← finrank_quotient_eq_of_le_torsion hf,
    (f.quotKerEquivOfSurjective LinearMap.fst_surjective).finrank_eq, Module.finrank_pi,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_sum, ← two_mul, pow_mul]
  norm_num

end TauCeti
