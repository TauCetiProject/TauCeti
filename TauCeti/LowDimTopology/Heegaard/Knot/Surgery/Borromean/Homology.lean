/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Borromean.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import TauCeti.RingTheory.PowerSeries.Zigzag

/-!
# The homology of the surgery cone of the Borromean knots, for negative framings

Let `B_g ⊆ #²ᵍ (S¹ × S²)` be the Borromean knot of genus `g`, whose `(-m)`-surgery is the circle
bundle of Euler number `-m` over a surface of genus `g`. This file computes the homology of its
completed surgery mapping cone (`TauCeti.borromeanSurgeryConeMap`) for `m ≥ 1` and `2 g ≤ m + 1`, in
particular for every negative framing in genus zero and one. For every negative framing and every
genus, the map `𝔻` is injective (`TauCeti.borromeanSurgeryConeMap_injective`), so the homology of
the cone is the cokernel of `𝔻`. When `2 g ≤ m + 1`, this cokernel is a free `R⟦U⟧`-module of rank
`m * 4 ^ g`, with one generator for each residue modulo `m` and each monomial of `Λ^* H¹(Σ)`
(`TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv`,
`TauCeti.borromeanSurgeryConeMapHomologyEquiv`). The generator of `(r, S)` is the class of an
explicit coordinate (`TauCeti.borromeanSurgeryConeGenerator`). There is no `U`-torsion, so no
reduced part.

These statements hold over any commutative ring `R`, but `𝔻` is the surgery cone of the circle
bundle only for `R = 𝔽₂` (see `TauCeti.borromeanSurgeryConeMap`), and only then do they compute its
Heegaard Floer homology, the residues modulo `m` being its torsion spinᶜ structures. This agrees,
up to reversing the orientation, with the computation of Ozsváth and Szabó for the circle bundles
of Euler number `m > 0`, where the reduced part is the sum over the `s` in a residue class, other
than one of smallest absolute value, of modules that vanish for `|s| ≥ g`.

**The cone is a product of zigzags.** The coordinate of `𝔻 a` at `(t, S)` involves the coordinates
of `a` at `(t, S)` and at `(t + m, S*)`. So the coordinates are partitioned into the paths
`(r + k m, S), k even`, `(r + k m, S*), k odd`, one for each `0 ≤ r < m` and each `S`, and on each
path `𝔻` is the map of a weighted zigzag (`PowerSeries.zigzagMap`), whose weight increases by
`d k = r + k m - (-1) ^ k A(S)` along the edge `k`. It is positive for `k > g`, so each zigzag
map, and with it `𝔻`, is injective (`PowerSeries.injective_of_zigzag`). When
`2 |A(S)| ≤ 2 g ≤ m + 1`, it is nonnegative for `k ≥ 1` and negative for `k ≤ -2`, and `d 0 < 0`
implies `d (-1) ≤ 0`. So the weight is unimodal (`PowerSeries.IsZigzagMinimum`), with a minimum
at the node `0` if `r < A(S)`, and otherwise at `-1` if `r + A(S) < m` and at `-2` if not. If the
minimum is attained at several nodes, as at `-1` and `0` when `r = A(S) < m / 2`, this is the first
of them. The cokernel is computed by `PowerSeries.zigzagQuotientRangeEquiv`. For larger genus the
weight can have several local minima on a path, separated by nodes of larger weight, which give the
torsion.

The statements about the cokernel and the homology take the framing as an integer `n` with a proof
of `n = -m`, so they apply directly to a cone at a literal framing such as `-1`.

## Main definitions

* `TauCeti.borromeanSurgeryConeGenerator m (r, S)`: a node of minimal weight on the path through
  `(r, S)` when `2 g ≤ m + 1`, the first one if there are several.
* `TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv`: the cokernel of `𝔻` is free with basis
  `Fin m × Finset (ι ⊕ ι)`.
* `TauCeti.borromeanSurgeryConeMapHomologyEquiv`: so is the homology of the cone.

## Main results

* `TauCeti.borromeanSurgeryConeMap_injective`: `𝔻` is injective, for every negative framing
  and every genus.
* `TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv_symm_single` and
  `TauCeti.borromeanSurgeryConeMapHomologyEquiv_symm_single`: the generators of the cokernel and of
  the homology are the classes of the coordinates `TauCeti.borromeanSurgeryConeGenerator`.
* `TauCeti.finrank_homology_mappingCone_borromeanSurgeryConeMap`: its rank is `m * 4 ^ g`.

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
  simp [pathEquiv, Int.divModEquiv]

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

/-- A node of minimal weight on the path of `r` and `S`, when `2 g ≤ m + 1`: the last edge along
which the weight strictly decreases is the edge `0`, `-1` or `-2`, and this is its right end. So it
is the first node of minimal weight if there are several. -/
private def pathMinimum (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) : ℤ :=
  if (i.1 : ℤ) < borromeanAlexander i.2 then 0
  else if i.1 + borromeanAlexander i.2 < m then -1 else -2

/-- **The weight of every path is unimodal** when `2 g ≤ m + 1`, with a minimum at
`pathMinimum m i`. -/
private theorem isZigzagMinimum_pathIncrement (m : ℕ) (hg : 2 * Fintype.card ι ≤ m + 1)
    (i : Fin m × Finset (ι ⊕ ι)) : IsZigzagMinimum (pathIncrement m i) (pathMinimum m i) := by
  have hm : (1 : ℤ) ≤ m := by have := i.1.pos; omega
  have hr : (i.1 : ℤ) < m := by exact_mod_cast i.1.isLt
  have hA := borromeanAlexander_le_card i.2
  -- The weight increases weakly after the node `0`, and strictly after the node `1`.
  have hright (k : ℤ) (hk : 1 ≤ k) : k - 1 ≤ pathIncrement m i k := by
    have := neg_card_le_borromeanAlexander (pathSet i.2 k)
    have := borromeanAlexander_le_card (pathSet i.2 k)
    have : m + (k - 1) ≤ k * m := by nlinarith
    simp only [pathIncrement]
    omega
  -- The weight decreases up to the node `-2`.
  have hleft (k : ℤ) (hk : k ≤ -2) : pathIncrement m i k < 0 := by
    have := neg_card_le_borromeanAlexander (pathSet i.2 k)
    have : k * m ≤ -2 * m := by nlinarith
    simp only [pathIncrement]
    omega
  have hzero : pathIncrement m i 0 = i.1 - borromeanAlexander i.2 := by
    simp [pathIncrement, pathSet]
  have hneg_one : pathIncrement m i (-1) = i.1 - m + borromeanAlexander i.2 := by
    simp [pathIncrement, pathSet]
    ring
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_⟩
  · obtain h | rfl | rfl | h : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ 1 ≤ k := by omega
    · exact (hleft k h).le
    all_goals
      rw [pathMinimum] at hk
      split_ifs at hk <;> omega
  · obtain h | rfl | rfl | h : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ 1 ≤ k := by omega
    rotate_right
    · have := hright k h
      omega
    all_goals
      rw [pathMinimum] at hk
      split_ifs at hk <;> omega
  · refine ((eventually_ge_atTop 2).mono fun k hk => ?_).frequently
    have := hright k (by omega)
    omega
  · exact ((eventually_le_atBot (-2)).mono hleft).frequently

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

/-- The coordinate `(t, T)` whose class generates the summand of the residue `r` and the monomial
`x_S` in the cokernel of the completed `(-m)`-surgery cone of the Borromean knot, when
`2 g ≤ m + 1`: it is `(r, S)` if `r < A(S)`, and otherwise `(r - m, S*)` if `r + A(S) < m` and
`(r - 2 m, S)` if not. It is a node of minimal weight on the path through `(r, S)`; if there are
several, it is the one with the smallest `t`. -/
def borromeanSurgeryConeGenerator (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) : ℤ × Finset (ι ⊕ ι) :=
  if (i.1 : ℤ) < borromeanAlexander i.2 then (i.1, i.2)
  else if i.1 + borromeanAlexander i.2 < m then (i.1 - m, borromeanFlip i.2)
  else (i.1 - 2 * m, i.2)

theorem borromeanSurgeryConeGenerator_def (m : ℕ) (i : Fin m × Finset (ι ⊕ ι)) :
    borromeanSurgeryConeGenerator m i =
      if (i.1 : ℤ) < borromeanAlexander i.2 then ((i.1 : ℤ), i.2)
      else if i.1 + borromeanAlexander i.2 < m then (i.1 - m, borromeanFlip i.2)
      else (i.1 - 2 * m, i.2) :=
  (rfl)

private theorem pathEquiv_pathMinimum (m : ℕ) [NeZero m] (i : Fin m × Finset (ι ⊕ ι)) :
    pathEquiv m (i, pathMinimum m i) = borromeanSurgeryConeGenerator m i := by
  rw [pathEquiv_apply, pathMinimum, borromeanSurgeryConeGenerator_def]
  split_ifs <;> simp [pathSet] <;> ring

private theorem map_curry_range_uncurriedConeMap (n : ℤ) :
    (range (uncurriedConeMap R ι n)).map
        (LinearEquiv.curry R⟦X⟧ R⟦X⟧ ℤ (Finset (ι ⊕ ι))).toLinearMap =
      range (borromeanSurgeryConeMap R ι n) := by
  rw [← range_comp, uncurriedConeMap, ← comp_assoc, ← comp_assoc, LinearEquiv.comp_symm, id_comp,
    range_comp_of_range_eq_top _ (LinearEquiv.range _)]

variable (R) in
/-- **The cokernel of the completed `n`-surgery cone of the Borromean knot of genus `g`**, for `n =
-m`, is a free `R⟦U⟧`-module when `m ≥ 1` and `2 g ≤ m + 1`, with one generator for each residue
modulo `m` and each monomial of `Λ^* H¹(Σ)`: the class of the coordinate
`TauCeti.borromeanSurgeryConeGenerator`
(`TauCeti.borromeanSurgeryConeMapQuotientRangeEquiv_symm_single`). -/
noncomputable def borromeanSurgeryConeMapQuotientRangeEquiv {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) (hg : 2 * Fintype.card ι ≤ m + 1) :
    ((ℤ → Finset (ι ⊕ ι) → R⟦X⟧) ⧸ range (borromeanSurgeryConeMap R ι n)) ≃ₗ[R⟦X⟧]
      (Fin m × Finset (ι ⊕ ι) → R⟦X⟧) :=
  (Submodule.Quotient.equiv _ _ (LinearEquiv.curry R⟦X⟧ R⟦X⟧ ℤ (Finset (ι ⊕ ι)))
      (map_curry_range_uncurriedConeMap n)).symm ≪≫ₗ
    zigzagQuotientRangeEquiv (T := uncurriedConeMap R ι n) (pathEquiv m) (pathEquiv m)
      (isZigzagMinimum_pathIncrement m hg) (uncurriedConeMap_pathEquiv m hn)

/-- **The generator of the residue `r` and the monomial `x_S`** of the cokernel of the completed
`(-m)`-surgery cone is the class of the coordinate
`TauCeti.borromeanSurgeryConeGenerator m (r, S)`. -/
@[simp]
theorem borromeanSurgeryConeMapQuotientRangeEquiv_symm_single {n : ℤ} (m : ℕ) [NeZero m]
    (hn : n = -m) (hg : 2 * Fintype.card ι ≤ m + 1) (i : Fin m × Finset (ι ⊕ ι)) (c : R⟦X⟧) :
    (borromeanSurgeryConeMapQuotientRangeEquiv R m hn hg).symm (Pi.single i c) =
      Submodule.Quotient.mk (Pi.single (borromeanSurgeryConeGenerator m i).1
        (Pi.single (borromeanSurgeryConeGenerator m i).2 c)) := by
  rw [borromeanSurgeryConeMapQuotientRangeEquiv, LinearEquiv.symm_trans_apply,
    zigzagQuotientRangeEquiv_symm_single, pathEquiv_pathMinimum, LinearEquiv.symm_symm,
    Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply]
  refine congrArg _ (funext fun t => funext fun S => ?_)
  by_cases ht : t = (borromeanSurgeryConeGenerator m i).1 <;>
    simp [Pi.single_apply, Prod.ext_iff, ht]

variable (R) in
/-- **The homology of the completed `n`-surgery cone of the Borromean knot of genus `g`**, for `n =
-m`, is a free `R⟦U⟧`-module when `m ≥ 1` and `2 g ≤ m + 1`, with one generator for each residue
modulo `m` and each monomial of `Λ^* H¹(Σ)`: since `𝔻` is injective, it is the cokernel of `𝔻`
(`TauCeti.borromeanSurgeryConeMapHomologyEquiv_mk`,
`TauCeti.borromeanSurgeryConeMapHomologyEquiv_symm_single`). -/
noncomputable def borromeanSurgeryConeMapHomologyEquiv {n : ℤ} (m : ℕ) [NeZero m] (hn : n = -m)
    (hg : 2 * Fintype.card ι ≤ m + 1) :
    (mappingCone 0 0 (borromeanSurgeryConeMap R ι n)).homology
        (mappingCone_zero_zero_comp_self _) ≃ₗ[R⟦X⟧] (Fin m × Finset (ι ⊕ ι) → R⟦X⟧) :=
  haveI : Subsingleton (ker (borromeanSurgeryConeMap R ι n)) :=
    (Submodule.subsingleton_iff_eq_bot).2 (ker_eq_bot.2 (borromeanSurgeryConeMap_injective
      (by have := NeZero.pos m; omega)))
  letI : Unique (ker (borromeanSurgeryConeMap R ι n)) := uniqueOfSubsingleton 0
  mappingConeZeroZeroHomologyEquiv _ ≪≫ₗ LinearEquiv.uniqueProd ≪≫ₗ
    borromeanSurgeryConeMapQuotientRangeEquiv R m hn hg

/-- The class of a cycle `(a, b)` of the cone has the coordinates of the class of `b` in the
cokernel of `𝔻`. -/
@[simp]
theorem borromeanSurgeryConeMapHomologyEquiv_mk {n : ℤ} (m : ℕ) [NeZero m] (hn : n = -m)
    (hg : 2 * Fintype.card ι ≤ m + 1)
    (z : ker (mappingCone 0 0 (borromeanSurgeryConeMap R ι n))) :
    borromeanSurgeryConeMapHomologyEquiv R m hn hg (Submodule.Quotient.mk z) =
      borromeanSurgeryConeMapQuotientRangeEquiv R m hn hg
        (Submodule.Quotient.mk (z : (ℤ → Finset (ι ⊕ ι) → R⟦X⟧) × (ℤ → _ → R⟦X⟧)).2) := by
  simp only [borromeanSurgeryConeMapHomologyEquiv, LinearEquiv.trans_apply,
    mappingConeZeroZeroHomologyEquiv_mk, LinearEquiv.uniqueProd_apply]

/-- **The generator of the residue `r` and the monomial `x_S`** of the homology of the completed
`(-m)`-surgery cone is the class of the coordinate
`TauCeti.borromeanSurgeryConeGenerator m (r, S)` of `∏_s 𝔅_s`. -/
@[simp]
theorem borromeanSurgeryConeMapHomologyEquiv_symm_single {n : ℤ} (m : ℕ) [NeZero m] (hn : n = -m)
    (hg : 2 * Fintype.card ι ≤ m + 1) (i : Fin m × Finset (ι ⊕ ι)) (c : R⟦X⟧) :
    (borromeanSurgeryConeMapHomologyEquiv R m hn hg).symm (Pi.single i c) =
      Submodule.Quotient.mk ⟨(0, Pi.single (borromeanSurgeryConeGenerator m i).1
        (Pi.single (borromeanSurgeryConeGenerator m i).2 c)),
          mem_ker_mappingCone_zero_zero_iff.2 (zero_mem _)⟩ := by
  rw [LinearEquiv.symm_apply_eq, borromeanSurgeryConeMapHomologyEquiv_mk,
    ← LinearEquiv.symm_apply_eq, borromeanSurgeryConeMapQuotientRangeEquiv_symm_single]

/-- The homology of the completed `n`-surgery cone of the Borromean knot of genus `g`, for `n = -m`,
has rank `m * 4 ^ g` when `m ≥ 1` and `2 g ≤ m + 1`. For `R = 𝔽₂`, where the cone computes the
Heegaard Floer homology of the circle bundle of Euler number `-m`, this is rank `4 ^ g` for each of
its `m` torsion spinᶜ structures; over other rings `R` the cone is the same formula, not a surgery
cone. -/
theorem finrank_homology_mappingCone_borromeanSurgeryConeMap [Nontrivial R] {n : ℤ} (m : ℕ)
    [NeZero m] (hn : n = -m) (hg : 2 * Fintype.card ι ≤ m + 1) :
    Module.finrank R⟦X⟧ ((mappingCone 0 0 (borromeanSurgeryConeMap R ι n)).homology
      (mappingCone_zero_zero_comp_self _)) = m * 4 ^ Fintype.card ι := by
  rw [(borromeanSurgeryConeMapHomologyEquiv R m hn hg).finrank_eq, Module.finrank_pi,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_sum, ← two_mul, pow_mul]
  norm_num

end TauCeti
