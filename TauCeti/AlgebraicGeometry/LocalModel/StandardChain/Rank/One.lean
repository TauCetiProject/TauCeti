/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.KnotTheory.Grid.CyclicInterval.Basic
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.CyclicMatrix
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Flatness of the standard chain incidence scheme in quotient rank one

Let `O` be a commutative ring, `π ∈ O`, and let `a : Fin r → Fin h` be strictly increasing. The
incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme O π 1 a` classifies the families
`F_i ⊆ A^h`, `i ∈ ℤ/r`, of kernels of quotients of rank one that are compatible with the
transitions of the standard periodic lattice chain `a`. For the full chain in `O^h` over a
discrete valuation ring this is the Drinfeld case, the Iwahori local model of `GL_h` with
one-dimensional quotients. This file proves that the scheme is flat over `O` and that its base
change to every reduced `O`-algebra is reduced. There is no hypothesis on `O` or `π`: the ring need
not be a discrete valuation ring, and `π` may be zero, a zero divisor or a unit.

## The proof

For the empty chain, `r = 0`, there are no equations, and the scheme is `Spec O`. Let `r ≥ 1`. Over
a local `O`-algebra `A`, every `F_i` is the kernel of a linear form, given by a row
`U_i : Fin h → A` with an invertible entry, and compatibility with the `i`th transition says that
`D_i(k) U_i(k) = c_i U_{i+1}(k)` for all `k` and some `c_i ∈ A`, where `D_i(k)` is `π` if `i` is
the unique step `s(k)` that rescales the basis vector `e_k`, and `1` otherwise. Following the
equations around the period from `s(k)` gives

`U_i(k) = (∏ c_t) y_k`, `y_k = U_{s(k)}(k)`,

where `t` runs over the half-open cyclic interval from `i` to `s(k)`, and going once around the
period gives `∏ c_i = π`. Conversely, any `c` with `∏ c_i = π` and any `y` give rows satisfying
the equations.

These are the columns `TauCeti.AlgebraicGeometry.standardChainColumn` and the cyclic families of
matrices of `TauCeti.AlgebraicGeometry.LocalModel.StandardChain.CyclicMatrix` for matrices of size
one, and flatness and reducedness follow from the results there, since `O[c]/(∏ c_i - π)` is flat,
and reduced when `O` is. Normalizing the rows gives charts that are open subschemes; see
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.SemistableChart`.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardChainRow s c y`: the rows with coordinates `c` and `y`.

## Main results

* `TauCeti.AlgebraicGeometry.algebraMap_standardChainDiag_mul_standardChainRow`,
  `TauCeti.AlgebraicGeometry.prod_eq_and_eq_standardChainRow`: rows with such coordinates and
  `∏ c_i = π` satisfy the equations of the chain; conversely, rows satisfying these equations have
  such coordinates if the entries of one of the rows generate the unit ideal.
* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_one_hom`: the incidence scheme in quotient
  rank one is flat over `O`.
* `TauCeti.AlgebraicGeometry.isReduced_pullback_standardChainScheme_one_hom`,
  `TauCeti.AlgebraicGeometry.geometricallyReduced_standardChainScheme_one_hom`,
  `TauCeti.AlgebraicGeometry.isReduced_standardChainScheme_one_left`: its base change to a reduced
  algebra is reduced; in particular its geometric fibres are reduced, and it is reduced when `O`
  is.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the coordinate description of the chain and the flatness theorem in every rank.
* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), for the role of the rank-one case in the Drinfeld moduli problem.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry

variable {h r : ℕ}

/-! ### Rows satisfying the equations of the chain -/

section Row

/-- The rows with coordinates `c` and `y`: if the basis vector `k` is rescaled at the step `s k`,
the `k`th entry of the `i`th row is `y k` times the product of the `c t` over the half-open cyclic
interval from `i` to `s k`. -/
noncomputable def standardChainRow {A : Type*} [CommMonoid A] (s : Fin h → Fin r) (c : Fin r → A)
    (y : Fin h → A) (i : Fin r) (k : Fin h) : A :=
  (∏ t ∈ Grid.cIco i (s k), c t) * y k

/-- The entries of the rows with given coordinates. -/
theorem standardChainRow_apply {A : Type*} [CommMonoid A] (s : Fin h → Fin r) (c : Fin r → A)
    (y : Fin h → A) (i : Fin r) (k : Fin h) :
    standardChainRow s c y i k = (∏ t ∈ Grid.cIco i (s k), c t) * y k :=
  (rfl)

/-- The entry of the row at the step rescaling the basis vector `k` is the coordinate `y k`. -/
@[simp]
theorem standardChainRow_apply_self {A : Type*} [CommMonoid A] (s : Fin h → Fin r) (c : Fin r → A)
    (y : Fin h → A) (k : Fin h) : standardChainRow s c y (s k) k = y k := by
  simp [standardChainRow_apply]

/-- Multiplying a row by `c i` moves it back one place along the cycle, except that the entries
rescaled at the step `i` are multiplied by the product of all the coordinates `c`. -/
theorem mul_standardChainRow_finRotate {A : Type*} [CommMonoid A] (s : Fin h → Fin r)
    (c : Fin r → A) (y : Fin h → A) (i : Fin r) (k : Fin h) :
    c i * standardChainRow s c y (finRotate r i) k =
      (if i = s k then ∏ t, c t else 1) * standardChainRow s c y i k := by
  simp only [standardChainRow_apply, ← mul_assoc]
  congr 1
  split_ifs with hik
  · rw [← hik, Grid.cIco_self, Finset.prod_empty, mul_one, Grid.cIco_finRotate_self,
      Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  · rw [one_mul, Grid.cIco_eq_insert_cIco_finRotate hik, Finset.prod_insert (by simp)]

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] (π : O) {a : Fin r → Fin h}
  {s : Fin h → Fin r}

/-- If the coordinates `c` multiply to `π`, then the rows with coordinates `c` and `y` satisfy the
equations of the chain: the `i`th transition pulls the `i`th row back to `c i` times the next
row. -/
theorem algebraMap_standardChainDiag_mul_standardChainRow
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) {c : Fin r → A}
    (hc : ∏ i, c i = algebraMap O A π) (y : Fin h → A) (i : Fin r) (k : Fin h) :
    algebraMap O A (standardChainDiag π a i k) * standardChainRow s c y i k =
      c i * standardChainRow s c y (finRotate r i) k := by
  rw [mul_standardChainRow_finRotate, hc]
  split_ifs with hik
  · rw [standardChainDiag_of_mem π ((hs i k).2 hik)]
  · rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one]

/-- **Coordinates of a chain of rows.** If the rows `U` satisfy the equations of the chain with
coefficients `c`, and the entries of one of them generate the unit ideal, then `c` multiplies to
`π` and `U` is the family of rows with coordinates `c` and `k ↦ U (s k) k`. -/
theorem prod_eq_and_eq_standardChainRow (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    {U : Fin r → Fin h → A} {c : Fin r → A}
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) * U i k = c i * U (finRotate r i) k)
    {i₀ : Fin r} (hu : Ideal.span (Set.range (U i₀)) = ⊤) :
    ∏ i, c i = algebraMap O A π ∧ U = standardChainRow s c fun k ↦ U (s k) k := by
  -- away from the step `s k` the transitions do not rescale `e_k`, so each equation moves the
  -- entry one place along the cycle
  have key (i : Fin r) (k : Fin h) : U i k = (∏ t ∈ Grid.cIco i (s k), c t) * U (s k) k := by
    induction i using Fin.finRotate_induction (s k) with
    | self => simp
    | step i hik ih =>
      have := hU i k
      rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_mul] at this
      rw [this, ih, Grid.cIco_eq_insert_cIco_finRotate hik, Finset.prod_insert (by simp), mul_assoc]
  refine ⟨?_, funext₂ key⟩
  -- once around the cycle from `s k` compares `π` and `∏ c` on the entry at `s k`
  have hy (k : Fin h) : (∏ i, c i) * U (s k) k = algebraMap O A π * U (s k) k := by
    have := hU (s k) k
    rw [standardChainDiag_of_mem π ((hs _ _).2 rfl), key (finRotate r _), ← mul_assoc,
      Grid.cIco_finRotate_self, Finset.mul_prod_erase _ _ (Finset.mem_univ _)] at this
    exact this.symm
  have : LinearMap.mulLeft A (∏ i, c i) = LinearMap.mulLeft A (algebraMap O A π) :=
    LinearMap.ext_on_range hu fun k ↦ by
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, key, mul_left_comm, hy, mul_left_comm]
  simpa using LinearMap.congr_fun this 1

end Row

/-! ### Flatness and reducedness -/

section Main

variable {O : Type u} [CommRing O] (K : Type u) [CommRing K] [Algebra O K] (π : O)
  {a : Fin r → Fin h}

/-- **Flatness in quotient rank one.** The incidence scheme of a standard periodic lattice chain
in quotient rank one is flat over the base, for every commutative ring `O` and every `π`. The chain
has to be strictly increasing; see
`TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_flat`. -/
theorem flat_standardChainScheme_one_hom (ha : StrictMono a) :
    Flat (standardChainScheme O π 1 a).hom :=
  flat_standardChainScheme_hom_of_flat π ha

/-- The base change of the incidence scheme in quotient rank one to a reduced algebra over the
base is reduced. -/
theorem isReduced_pullback_standardChainScheme_one_hom [_root_.IsReduced K] (ha : StrictMono a) :
    IsReduced (pullback (standardChainScheme O π 1 a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) :=
  isReduced_pullback_standardChainScheme_hom_of_isReduced K π ha

/-- The geometric fibres of the incidence scheme in quotient rank one are reduced. In particular,
over a discrete valuation ring its geometric special fibre is reduced. -/
theorem geometricallyReduced_standardChainScheme_one_hom (ha : StrictMono a) :
    GeometricallyReduced (standardChainScheme O π 1 a).hom :=
  geometricallyReduced_standardChainScheme_hom_of_isReduced π ha fun _ _ _ ↦ inferInstance

/-- The incidence scheme in quotient rank one over a reduced ring is reduced. -/
theorem isReduced_standardChainScheme_one_left [_root_.IsReduced O] (ha : StrictMono a) :
    IsReduced (standardChainScheme O π 1 a).left :=
  isReduced_standardChainScheme_left_of_isReduced π ha

end Main

end TauCeti.AlgebraicGeometry
