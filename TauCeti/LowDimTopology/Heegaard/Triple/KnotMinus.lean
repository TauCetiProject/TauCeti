/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Monomial.Finsupp
public import TauCeti.Algebra.Polynomial.Coeff.Basic
public import TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap

/-!
# The minus knot triangle maps and the Alexander filtration of the minus triangle maps

Let `(Σ, α, β, γ, w, z)` be a doubly pointed Heegaard triple: each of its three diagrams is a
doubly pointed diagram of a knot. Ozsváth and Szabó prove the invariance of the knot filtration
under Heegaard moves away from the basepoints with the triangle maps of such triples. The minus
triangle map of the triple pointed at `w` alone counts the Whitney triangles `ψ` of Maslov index
zero with weight `U ^ n_w(ψ)`, whatever their multiplicity at `z`, and Ozsváth and Szabó show that
it respects the Alexander filtrations of the three diagrams: for a triangle `ψ` with corners `x`,
`y`, `v`,

`A(x) + A(y) - A(v) = n_z(ψ) - n_w(ψ)`,

so that the term `U ^ n_w(ψ) v` lies in Alexander level `A(v) - n_w(ψ) = A(x) + A(y) - n_z(ψ)`,
where the chain `U ^ k x` has level `A(x) - k`. The terms that keep the level are those of the
triangles with `n_z(ψ) = 0`: they form the minus triangle map of the knot complexes `CFK⁻`, the
map induced on the associated graded objects.

This file proves this for the combinatorial counts of domains of
`TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap`, in the conventions of the Alexander filtration
of `CF⁻` in `TauCeti.LowDimTopology.Heegaard.Knot.AlexanderFiltration`, of which it is the triangle
counterpart. It is the `U`-weighted version of the Alexander filtration of the hat triangle maps in
`TauCeti.LowDimTopology.Heegaard.Triple.Alexander`. Here `T` may carry further basepoints, and
`w z : Basepoint` are the two of the knot; `T.withBasepoints fun _ : Unit => T.basepoint w` is the
triple pointed at `w` alone, whose minus triangle map weights `n_w`.

* The **minus knot triangle coefficient** `T.knotMinusTriangleCoefficient χ w z x y v` is the sum of
  `U ^ n_w(D)`, `U = X`, over the nonnegative triangle domains `D` with corners `x`, `y`, `v`,
  Maslov index zero and `n_z(D) = 0`; its coefficient of `U ^ k` counts those with `n_w(D) = k`
  (`coeff_knotMinusTriangleCoefficient`), and, when finitely many triangle domains are counted,
  its constant coefficient is the hat triangle coefficient of the triple pointed at `w` and `z`
  (`coeff_zero_knotMinusTriangleCoefficient`). The **minus knot triangle map**
  `T.knotMinusTriangleMap χ w z` is the bilinear map with these coefficients, and when finitely
  many triangle domains are counted for all corners, setting `U = 0` turns it into the hat
  triangle map of the triple pointed at `w` and `z`
  (`mapRange_constantCoeff_knotMinusTriangleMap`).
* **Alexander functions.** `A₁`, `A₂`, `A₃` on the generators of the three diagrams are Alexander
  functions of the knot (`TauCeti.HeegaardTripleRegionSystem.IsKnotAlexanderFunction`) when every
  triangle domain `D` with corners `x`, `y`, `v` has `A₁(x) + A₂(y) - A₃(v) = n_z(D) - n_w(D)`.
In the namespace `TauCeti.HeegaardTripleRegionSystem.IsKnotAlexanderFunction`:

* **Filtration.** A nonzero coefficient of `U ^ k` in the minus triangle coefficient of the triple
  pointed at `w` from `x ⊗ y` to `v` forces `A₃(v) - k ≤ A₁(x) + A₂(y)`
  (`sub_le_of_coeff_minusTriangleCoefficient_withBasepoints_ne_zero`), so
  the minus triangle map sends chains in Alexander levels at most `a` and at most `b` to a chain in
  level at most `a + b`
  (`sub_le_add_of_coeff_minusTriangleMap_withBasepoints_ne_zero`).
* **Grading.** The minus knot triangle map is homogeneous: a nonzero coefficient of `U ^ k` from
  `x ⊗ y` to `v` forces `A₃(v) - k = A₁(x) + A₂(y)`
  (`sub_eq_of_coeff_knotMinusTriangleCoefficient_ne_zero`), and it sends
  chains of Alexander degrees `a` and `b` to chains of degree `a + b`
  (`knotMinusTriangleMap_mem_monomialGradedPiece`).
* **Associated graded.** The terms that keep the level have the same coefficients in both maps
  (`coeff_minusTriangleCoefficient_withBasepoints_of_le`): a counted domain with
  `A₃(v) - n_w(D) = A₁(x) + A₂(y)` has `n_z(D) = 0`. So on chains in levels at most `a` and at
  most `b` the two maps agree up to chains in levels below `a + b`
  (`sub_lt_add_of_coeff_minusTriangleMap_withBasepoints_sub_knotMinusTriangleMap_ne_zero`):
  the map induced on the associated graded objects is the minus knot triangle map.

The levels are written out as conditions on the coefficients of chains, `(c x).coeff k ≠ 0 →
A₁(x) - k ≤ a`, which on the chains of a diagram is membership in the level `F_a` of
`TauCeti.HeegaardRegionSystem.knotMinusAlexanderFiltration`; the degrees are the pieces of the
monomial grading `TauCeti.monomialGradedPiece` in which `U ^ k x` has degree `A(x) - k`, as for
`TauCeti.HeegaardRegionSystem.knotMinusAlexanderPiece`.

As for the other triangle maps of `TauCeti.HeegaardTripleRegionSystem`, these are counts of domains,
not of holomorphic triangles, and the maps are not shown to be chain maps.

## Main definitions

In the namespace `TauCeti.HeegaardTripleRegionSystem`:

* `knotMinusTriangleCoefficient`, `knotMinusTriangleMap`: the minus triangle map of the knot
  complexes `CFK⁻`.
* `IsKnotAlexanderFunction`: Alexander functions of a doubly pointed triple.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §2 (the relative Alexander grading
  `A(x) - A(y) = n_z(φ) - n_w(φ)` and the filtered complex `CFK^∞`, whose differential sends
  `[x, i, j]` to `[y, i - n_w(φ), j - n_z(φ)]`) and §3 (invariance under Heegaard moves away from
  the basepoints through filtered triangle maps).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8 (the triangle maps `F̂` and `F⁻`).
-/

public section

open Polynomial

namespace TauCeti

namespace HeegaardTripleRegionSystem

variable {n : ℕ} {PointAB PointBC PointAC Region Basepoint : Type*}
  {T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint}
  [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region]

section Coefficient

variable (T) in
open Classical in
/-- The coefficient of `v` in the image of `x ⊗ y` under the minus triangle map of the knot
complexes `CFK⁻` of a doubly pointed triple: the sum of `U ^ n_w(D)`, with `U = X`, over the
nonnegative triangle domains `D` with corners `x`, `y`, `v`, Maslov index zero and `n_z(D) = 0`.
This is meaningful when finitely many triangle domains are counted; as for the minus knot
coefficient of a diagram, the coefficient is `0` when infinitely many are
(`knotMinusTriangleCoefficient_eq_zero_of_infinite`). -/
noncomputable def knotMinusTriangleCoefficient (χ : Region → ℤ) (w z : Basepoint)
    (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator) (v : T.alphaGamma.Generator) :
    (ZMod 2)[X] :=
  if h : (T.minusTriangleDomains χ x y v).Finite then
    ∑ D ∈ h.toFinset with D (T.basepoint z) = 0, X ^ (D (T.basepoint w)).toNat
  else 0

variable {χ : Region → ℤ} {w z : Basepoint} {x : T.alphaBeta.Generator}
  {y : T.betaGamma.Generator} {v : T.alphaGamma.Generator}

open Classical in
theorem knotMinusTriangleCoefficient_def : T.knotMinusTriangleCoefficient χ w z x y v =
    if h : (T.minusTriangleDomains χ x y v).Finite then
      ∑ D ∈ h.toFinset with D (T.basepoint z) = 0, X ^ (D (T.basepoint w)).toNat
    else 0 :=
  (rfl)

/-- When infinitely many domains are counted, the minus knot triangle coefficient is `0`. -/
theorem knotMinusTriangleCoefficient_eq_zero_of_infinite
    (h : (T.minusTriangleDomains χ x y v).Infinite) :
    T.knotMinusTriangleCoefficient χ w z x y v = 0 := by
  rw [knotMinusTriangleCoefficient_def, dite_eq_right h]

/-- When finitely many domains are counted, the minus knot triangle coefficient is the sum of
`X ^ n_w(D)` over the counted domains `D` with `n_z(D) = 0`. -/
theorem knotMinusTriangleCoefficient_eq_sum (hfin : (T.minusTriangleDomains χ x y v).Finite) :
    T.knotMinusTriangleCoefficient χ w z x y v =
      ∑ D ∈ hfin.toFinset with D (T.basepoint z) = 0, X ^ (D (T.basepoint w)).toNat := by
  rw [knotMinusTriangleCoefficient_def, dite_eq_left hfin]

/-- When finitely many domains are counted, the minus knot triangle coefficient is the sum of
`X ^ n_w(D)` over the set of counted domains `D` with `n_z(D) = 0`. -/
theorem knotMinusTriangleCoefficient_eq_finsum (hfin : (T.minusTriangleDomains χ x y v).Finite) :
    T.knotMinusTriangleCoefficient χ w z x y v =
      ∑ᶠ D ∈ {D ∈ T.minusTriangleDomains χ x y v | D (T.basepoint z) = 0},
        X ^ (D (T.basepoint w)).toNat := by
  classical
  rw [knotMinusTriangleCoefficient_eq_sum hfin,
    finsum_mem_eq_finite_toFinset_sum _ (hfin.subset (Set.sep_subset _ _))]
  congr 1
  ext D
  simp

/-- The minus knot triangle coefficient vanishes when no domain is counted. -/
theorem knotMinusTriangleCoefficient_eq_zero_of_minusTriangleDomains_eq_empty
    (h : T.minusTriangleDomains χ x y v = ∅) : T.knotMinusTriangleCoefficient χ w z x y v = 0 := by
  rw [knotMinusTriangleCoefficient_eq_sum (h ▸ Set.finite_empty)]
  simp [h]

/-- The coefficient of `U ^ k` in the minus knot triangle coefficient is the number, modulo two, of
counted domains with `n_z(D) = 0` and `n_w(D) = k`. -/
theorem coeff_knotMinusTriangleCoefficient (hfin : (T.minusTriangleDomains χ x y v).Finite)
    (k : ℕ) : (T.knotMinusTriangleCoefficient χ w z x y v).coeff k =
      {D ∈ T.minusTriangleDomains χ x y v |
        D (T.basepoint z) = 0 ∧ D (T.basepoint w) = k}.ncard := by
  rw [knotMinusTriangleCoefficient_eq_finsum hfin, coeff_finsum_mem_X_pow_toNat
    (hfin.subset (Set.sep_subset _ _)) _
    (fun _ hD => basepoint_nonneg_of_mem_minusTriangleDomains hD.1 w)]
  congr 2
  ext D
  simp [and_assoc]

/-- A nonzero coefficient of `U ^ k` in the minus knot triangle coefficient comes from a counted
domain with `n_z(D) = 0` and `n_w(D) = k`. -/
theorem exists_mem_minusTriangleDomains_of_coeff_knotMinusTriangleCoefficient_ne_zero {k : ℕ}
    (h : (T.knotMinusTriangleCoefficient χ w z x y v).coeff k ≠ 0) :
    ∃ D ∈ T.minusTriangleDomains χ x y v, D (T.basepoint z) = 0 ∧ D (T.basepoint w) = k := by
  by_cases hfin : (T.minusTriangleDomains χ x y v).Finite
  · rw [knotMinusTriangleCoefficient_eq_finsum hfin] at h
    obtain ⟨D, ⟨hD, hz⟩, hw⟩ := exists_mem_of_coeff_finsum_mem_X_pow_toNat_ne_zero _
      (fun _ (hD : _ ∧ _) => basepoint_nonneg_of_mem_minusTriangleDomains hD.1 w) h
    exact ⟨D, hD, hz, hw⟩
  · rw [knotMinusTriangleCoefficient_eq_zero_of_infinite hfin] at h
    exact absurd (coeff_zero k) h

/-- When finitely many triangle domains are counted, the constant coefficient of the minus knot
triangle coefficient is the hat triangle coefficient of the triple pointed at `w` and `z` alone:
the counted domains with `n_w(D) = n_z(D) = 0` are those counted by its hat triangle map. -/
theorem coeff_zero_knotMinusTriangleCoefficient (hfin : (T.minusTriangleDomains χ x y v).Finite) :
    (T.knotMinusTriangleCoefficient χ w z x y v).coeff 0 =
      (T.withBasepoints ![T.basepoint w, T.basepoint z]).hatTriangleCoefficient χ x y v := by
  rw [coeff_knotMinusTriangleCoefficient hfin, hatTriangleCoefficient_def,
    hatTriangleDomains_eq_setOf_mem_minusTriangleDomains]
  congr 3
  ext D
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, CharP.cast_eq_zero,
    minusTriangleDomains_withBasepoints]
  tauto

end Coefficient

section Map

variable (T) in
/-- The minus triangle map of the knot complexes `CFK⁻` of a doubly pointed triple: the
`(ZMod 2)[X]`-bilinear map `CFK⁻(α, β) × CFK⁻(β, γ) → CFK⁻(α, γ)` on the free `(ZMod 2)[X]`-modules
on generators whose coefficient of `v` on `x ⊗ y` is the sum of `U ^ n_w(D)`, with `U = X`, over the
nonnegative triangle domains `D` with corners `x`, `y`, `v`, Maslov index zero and `n_z(D) = 0`
(`TauCeti.HeegaardTripleRegionSystem.knotMinusTriangleCoefficient`). -/
noncomputable def knotMinusTriangleMap (χ : Region → ℤ) (w z : Basepoint) :
    (T.alphaBeta.Generator →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]]
      (T.betaGamma.Generator →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]]
        T.alphaGamma.Generator →₀ (ZMod 2)[X] :=
  Finsupp.linearCombination (ZMod 2)[X] fun x => Finsupp.linearCombination (ZMod 2)[X] fun y =>
    Finsupp.equivFunOnFinite.symm (T.knotMinusTriangleCoefficient χ w z x y)

theorem knotMinusTriangleMap_def (χ : Region → ℤ) (w z : Basepoint) :
    T.knotMinusTriangleMap χ w z = Finsupp.linearCombination (ZMod 2)[X] fun x =>
      Finsupp.linearCombination (ZMod 2)[X] fun y =>
        Finsupp.equivFunOnFinite.symm (T.knotMinusTriangleCoefficient χ w z x y) :=
  (rfl)

variable {χ : Region → ℤ} {w z : Basepoint}

/-- The matrix coefficients of the minus knot triangle map are the polynomials
`TauCeti.HeegaardTripleRegionSystem.knotMinusTriangleCoefficient`. -/
@[simp]
theorem knotMinusTriangleMap_single_single_apply (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (v : T.alphaGamma.Generator) (a b : (ZMod 2)[X]) :
    T.knotMinusTriangleMap χ w z (Finsupp.single x a) (Finsupp.single y b) v =
      a * b * T.knotMinusTriangleCoefficient χ w z x y v :=
  Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_single_single_apply _ x y v a b

/-- The coefficient of `v` in the image of a pair of chains under the minus knot triangle map. -/
theorem knotMinusTriangleMap_apply (c : T.alphaBeta.Generator →₀ (ZMod 2)[X])
    (d : T.betaGamma.Generator →₀ (ZMod 2)[X]) (v : T.alphaGamma.Generator) :
    T.knotMinusTriangleMap χ w z c d v =
      c.sum fun x a => d.sum fun y b => a * b * T.knotMinusTriangleCoefficient χ w z x y v :=
  Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_apply _ c d v

/-- The minus knot triangle map vanishes exactly when all of its coefficients vanish. -/
theorem knotMinusTriangleMap_eq_zero_iff :
    T.knotMinusTriangleMap χ w z = 0 ↔ ∀ x y v, T.knotMinusTriangleCoefficient χ w z x y v = 0 :=
  Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_eq_zero_iff

/-- **Setting `U = 0` gives the hat triangle map of the knot triple.** When the counts are finite,
reducing the coefficients of chains modulo `U` (taking constant coefficients) intertwines the minus
knot triangle map with the hat triangle map of the triple pointed at `w` and `z` alone. -/
theorem mapRange_constantCoeff_knotMinusTriangleMap
    (hfin : ∀ x y v, (T.minusTriangleDomains χ x y v).Finite)
    (c : T.alphaBeta.Generator →₀ (ZMod 2)[X]) (d : T.betaGamma.Generator →₀ (ZMod 2)[X]) :
    Finsupp.mapRange constantCoeff (map_zero _) (T.knotMinusTriangleMap χ w z c d) =
      (T.withBasepoints ![T.basepoint w, T.basepoint z]).hatTriangleMap χ
        (Finsupp.mapRange constantCoeff (map_zero _) c)
        (Finsupp.mapRange constantCoeff (map_zero _) d) := by
  ext v
  rw [Finsupp.mapRange_apply, knotMinusTriangleMap_apply, hatTriangleMap_apply,
    Finsupp.sum_mapRange_index fun _ => by simp, map_finsuppSum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.sum_mapRange_index fun _ => by simp, map_finsuppSum]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [map_mul, map_mul, constantCoeff_apply (p := T.knotMinusTriangleCoefficient χ w z x y v),
    coeff_zero_knotMinusTriangleCoefficient (hfin x y v)]

end Map

section Alexander

variable (T) in
/-- `A₁`, `A₂` and `A₃` are Alexander functions of the knot on the generators of the diagrams
`(α, β)`, `(β, γ)` and `(α, γ)` of a doubly pointed triple `T` with basepoints `w` and `z`: every
triangle domain `D` with corners `x`, `y`, `v` has `A₁(x) + A₂(y) - A₃(v) = n_z(D) - n_w(D)`. -/
def IsKnotAlexanderFunction (w z : Basepoint) (A₁ : T.alphaBeta.Generator → ℤ)
    (A₂ : T.betaGamma.Generator → ℤ) (A₃ : T.alphaGamma.Generator → ℤ) : Prop :=
  ∀ x y v D, T.IsTriangleDomain x y v D →
    A₁ x + A₂ y - A₃ v = D (T.basepoint z) - D (T.basepoint w)

variable {w z : Basepoint} {A₁ : T.alphaBeta.Generator → ℤ} {A₂ : T.betaGamma.Generator → ℤ}
  {A₃ : T.alphaGamma.Generator → ℤ}

omit [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region] in
/-- Unfold the definition of Alexander functions of a doubly pointed triple. -/
theorem isKnotAlexanderFunction_iff :
    T.IsKnotAlexanderFunction w z A₁ A₂ A₃ ↔ ∀ x y v D, T.IsTriangleDomain x y v D →
      A₁ x + A₂ y - A₃ v = D (T.basepoint z) - D (T.basepoint w) :=
  Iff.rfl

namespace IsKnotAlexanderFunction

variable {χ : Region → ℤ} {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator}
  {v : T.alphaGamma.Generator} {D : Region → ℤ}

/-! ### Coefficients -/

/-- A domain counted by the minus triangle map places its term `U ^ n_w(D) v` in Alexander level
`A₃(v) - n_w(D) = A₁(x) + A₂(y) - n_z(D)`, at most the level `A₁(x) + A₂(y)` of `x ⊗ y`. -/
theorem sub_le_of_mem_minusTriangleDomains (hA : T.IsKnotAlexanderFunction w z A₁ A₂ A₃)
    (hD : D ∈ T.minusTriangleDomains χ x y v) :
    A₃ v - D (T.basepoint w) ≤ A₁ x + A₂ y := by
  have := hA x y v D (mem_minusTriangleDomains_iff.mp hD).1
  have := basepoint_nonneg_of_mem_minusTriangleDomains hD z
  omega

/-- **The minus triangle map of the triple pointed at `w` is filtered by the Alexander gradings**:
a nonzero coefficient of `U ^ k` from `x ⊗ y` to `v` forces `A₃(v) - k ≤ A₁(x) + A₂(y)`. -/
theorem sub_le_of_coeff_minusTriangleCoefficient_withBasepoints_ne_zero
    (hA : T.IsKnotAlexanderFunction w z A₁ A₂ A₃) {k : ℕ}
    (h : ((T.withBasepoints fun _ : Unit => T.basepoint w).minusTriangleCoefficient χ x y v).coeff
      k ≠ 0) :
    A₃ v - k ≤ A₁ x + A₂ y := by
  obtain ⟨D, hD, hk⟩ := exists_mem_minusTriangleDomains_of_coeff_minusTriangleCoefficient_ne_zero h
  rw [minusTriangleDomains_withBasepoints] at hD
  simp only [Finset.univ_unique, Finset.sum_singleton] at hk
  have := hA.sub_le_of_mem_minusTriangleDomains hD
  omega

/-- **The minus knot triangle map preserves the Alexander gradings**: a nonzero coefficient of
`U ^ k` from `x ⊗ y` to `v` forces `A₃(v) - k = A₁(x) + A₂(y)`. -/
theorem sub_eq_of_coeff_knotMinusTriangleCoefficient_ne_zero
    (hA : T.IsKnotAlexanderFunction w z A₁ A₂ A₃) {k : ℕ}
    (h : (T.knotMinusTriangleCoefficient χ w z x y v).coeff k ≠ 0) :
    A₃ v - k = A₁ x + A₂ y := by
  obtain ⟨D, hD, hz, hk⟩ :=
    exists_mem_minusTriangleDomains_of_coeff_knotMinusTriangleCoefficient_ne_zero h
  have := hA x y v D (mem_minusTriangleDomains_iff.mp hD).1
  omega

/-- **The level-preserving terms of the minus triangle map are those of `CFK⁻`.** When the term
`U ^ k v` does not lie in a lower Alexander level than `x ⊗ y`, the coefficient of `U ^ k` from
`x ⊗ y` to `v` in the minus triangle map of the triple pointed at `w` is that of the minus knot
triangle map: the domains with `n_w(D) = k` and
`A₁(x) + A₂(y) ≤ A₃(v) - k` have `n_z(D) = 0`. -/
theorem coeff_minusTriangleCoefficient_withBasepoints_of_le
    (hA : T.IsKnotAlexanderFunction w z A₁ A₂ A₃) {k : ℕ} (h : A₁ x + A₂ y ≤ A₃ v - k) :
    ((T.withBasepoints fun _ : Unit => T.basepoint w).minusTriangleCoefficient χ x y v).coeff k =
      (T.knotMinusTriangleCoefficient χ w z x y v).coeff k := by
  by_cases hfin : (T.minusTriangleDomains χ x y v).Finite
  swap
  · rw [minusTriangleCoefficient_eq_zero_of_infinite (by rwa [minusTriangleDomains_withBasepoints]),
      knotMinusTriangleCoefficient_eq_zero_of_infinite hfin]
  rw [coeff_minusTriangleCoefficient (by rwa [minusTriangleDomains_withBasepoints]),
    coeff_knotMinusTriangleCoefficient hfin, minusTriangleDomains_withBasepoints]
  congr 3
  ext D
  simp only [Finset.univ_unique, Finset.sum_singleton]
  refine and_congr_right fun hD => ⟨fun hk => ⟨?_, hk⟩, And.right⟩
  have := hA x y v D (mem_minusTriangleDomains_iff.mp hD).1
  have := basepoint_nonneg_of_mem_minusTriangleDomains hD z
  omega

/-! ### Chains -/

/-- **The Alexander filtration.** The minus triangle map of the triple pointed at `w` sends chains
in Alexander levels at most `a` and at most `b`, all of whose terms `U ^ i x` and `U ^ j y` have
`A₁(x) - i ≤ a` and `A₂(y) - j ≤ b`, to a chain in level at most `a + b`: each of its terms
`U ^ k v` has `A₃(v) - k ≤ a + b`. -/
theorem sub_le_add_of_coeff_minusTriangleMap_withBasepoints_ne_zero
    (hA : T.IsKnotAlexanderFunction w z A₁ A₂ A₃) {a b : ℤ}
    {c : T.alphaBeta.Generator →₀ (ZMod 2)[X]} (hc : ∀ x (i : ℕ), (c x).coeff i ≠ 0 → A₁ x - i ≤ a)
    {d : T.betaGamma.Generator →₀ (ZMod 2)[X]} (hd : ∀ y (j : ℕ), (d y).coeff j ≠ 0 → A₂ y - j ≤ b)
    {k : ℕ}
    (h : ((T.withBasepoints fun _ : Unit => T.basepoint w).minusTriangleMap χ c d v).coeff k ≠ 0) :
    A₃ v - k ≤ a + b := by
  rw [minusTriangleMap_apply] at h
  obtain ⟨x, y, i, j, l, hi, hj, hl, hk⟩ :=
    exists_coeff_ne_zero_of_coeff_finsuppSum_finsuppSum_mul_ne_zero h
  have := hc x i hi
  have := hd y j hj
  have := hA.sub_le_of_coeff_minusTriangleCoefficient_withBasepoints_ne_zero hl
  omega

/-- **The minus knot triangle map is homogeneous.** It sends chains of Alexander degrees `a` and
`b` of `CFK⁻`, in which `U ^ k x` has degree `A(x) - k`, to a chain of degree `a + b`. -/
theorem knotMinusTriangleMap_mem_monomialGradedPiece
    (hA : T.IsKnotAlexanderFunction w z A₁ A₂ A₃) {a b : ℤ}
    {c : T.alphaBeta.Generator →₀ (ZMod 2)[X]}
    (hc : c ∈ monomialGradedPiece (ZMod 2) (fun x k => A₁ x - k) a)
    {d : T.betaGamma.Generator →₀ (ZMod 2)[X]}
    (hd : d ∈ monomialGradedPiece (ZMod 2) (fun y k => A₂ y - k) b) :
    T.knotMinusTriangleMap χ w z c d ∈
      monomialGradedPiece (ZMod 2) (fun v k => A₃ v - k) (a + b) := by
  rw [mem_monomialGradedPiece_iff] at hc hd ⊢
  intro v k h
  rw [knotMinusTriangleMap_apply] at h
  obtain ⟨x, y, i, j, l, hi, hj, hl, hk⟩ :=
    exists_coeff_ne_zero_of_coeff_finsuppSum_finsuppSum_mul_ne_zero h
  have := hc x i hi
  have := hd y j hj
  have := hA.sub_eq_of_coeff_knotMinusTriangleCoefficient_ne_zero hl
  omega

/-- **The associated graded of the Alexander filtration.** On chains in Alexander levels at most
`a` and at most `b` the minus triangle map of the triple pointed at `w` and the minus knot triangle
map agree up to a chain in levels below `a + b`: each term `U ^ k v` of their difference has
`A₃(v) - k < a + b`. So the map induced on the associated graded objects is the minus knot triangle
map, which keeps the domains with `n_z = 0` and discards those that lower the Alexander level. -/
theorem sub_lt_add_of_coeff_minusTriangleMap_withBasepoints_sub_knotMinusTriangleMap_ne_zero
    (hA : T.IsKnotAlexanderFunction w z A₁ A₂ A₃) {a b : ℤ}
    {c : T.alphaBeta.Generator →₀ (ZMod 2)[X]} (hc : ∀ x (i : ℕ), (c x).coeff i ≠ 0 → A₁ x - i ≤ a)
    {d : T.betaGamma.Generator →₀ (ZMod 2)[X]} (hd : ∀ y (j : ℕ), (d y).coeff j ≠ 0 → A₂ y - j ≤ b)
    {k : ℕ}
    (h : ((T.withBasepoints fun _ : Unit => T.basepoint w).minusTriangleMap χ c d v -
      T.knotMinusTriangleMap χ w z c d v).coeff k ≠ 0) :
    A₃ v - k < a + b := by
  rw [minusTriangleMap_apply, knotMinusTriangleMap_apply, ← Finsupp.sum_sub] at h
  simp only [← Finsupp.sum_sub, ← mul_sub] at h
  obtain ⟨x, y, i, j, l, hi, hj, hl, hk⟩ :=
    exists_coeff_ne_zero_of_coeff_finsuppSum_finsuppSum_mul_ne_zero h
  have := hc x i hi
  have := hd y j hj
  -- A term that keeps the level has the same coefficient in both maps.
  by_contra hlt
  rw [coeff_sub, hA.coeff_minusTriangleCoefficient_withBasepoints_of_le (by omega),
    sub_self] at hl
  exact hl rfl

end IsKnotAlexanderFunction

end Alexander

end HeegaardTripleRegionSystem

end TauCeti
