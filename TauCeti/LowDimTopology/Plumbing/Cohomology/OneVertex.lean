/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.LowDimTopology.Plumbing.Cohomology.Basic
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Algebra.Polynomial.DivX

/-!
# Némethi's lattice cohomology of a single vertex

This file computes Némethi's lattice cohomology `H^*(Γ, k)` (Némethi, §3.1.4 and §3.2.1;
`TauCeti.PlumbingGraph.genusLatticeCohomology`) for graphs with one vertex: in every degree but
zero, in degree zero for a vertex of genus zero, and in degree zero for the `(-1)`-vertex of genus
one of Némethi's Example 4.2.4.

**Rank one: concentration in degree zero.** When the lattice has rank one, its cubes are the
lattice points `[n]` and the edges `[n, n + 1]`, so the cochains of every dimension other than `0`
and `1` vanish. Every `1`-cochain is a coboundary, for every weight: the coboundary of a
`0`-cochain `φ` on the edge `[n, n + 1]` is `U ^ b φ[n + 1] - U ^ a φ[n]` for exponents `a, b ≥ 0`,
and every power of `U` acts surjectively on the tower `T⁺`
(`TauCeti.TowerPlus.X_pow_smul_surjective`). So a preimage can be built point by point, starting
from `φ[0] = 0` and solving for `φ[n + 1]` to the right and for `φ[-n - 1]` to the left. Hence the
cohomology vanishes in every degree but zero
(`TauCeti.PlumbingCube.isZero_latticeCohomology_of_unique`), for any face-monotone weight, and in
particular for every one-vertex plumbing graph of any framing and genus
(`TauCeti.PlumbingGraph.isZero_genusLatticeCohomology_of_unique`).

**Genus zero.** Take the vertex of framing `-p` with a characteristic covector `k` such that
`|k(E)| ≤ p`. The characteristic weight `χ(n E) = (p n² - k(E) n) / 2` is nonnegative, vanishes at
`0`, and does not decrease along the edge `[n, n + 1]` for `n ≥ 0` nor along `[n - 1, n]` for
`n ≤ 0`. In genus zero the edge weighs the larger weight of its ends, so along every edge the end
further from `0` carries no power of `U` in the coboundary and the value of a cocycle there is a
multiple of its value at the end nearer to `0`. So a cocycle is determined by its value at `[0]`,
and `H⁰`, the module of cocycles (`TauCeti.PlumbingGraph.genusLatticeCohomologyZeroEquiv`), is
`T⁺` (`TauCeti.genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv`), the class of a cocycle going
to its value `φ[0]`. The inverse is Némethi's augmentation `T⁺ → H⁰`
(`TauCeti.PlumbingCube.latticeCochainAugmentation` for the minimal weight `0`), so the reduced
cohomology `H⁰_red` vanishes. For the `(-1)`-vertex this is the check of Némethi's genus-zero
`(-1)`-vertex with the canonical covector `k(E) = -1`, whose weight `χ(n E) = n (n + 1) / 2` has the
minima `[-1]` and `[0]`; it also covers the conjugate covector `k(E) = 1`.

**The genus-one `(-1)`-vertex.** Take the vertex of framing `-1` with the characteristic covector
`k(E) = 1`. The characteristic weight `χ(n E) = n (n - 1) / 2` increases by `n` along the edge
`[n, n + 1]`, so its jump vanishes only on the edge `[0, 1]`, between the two minima `[0]` and
`[1]` of weight `0`. For genus `g ≤ 1` the genus correction `M^g(|n|)` vanishes on every other edge,
and the edge `[0, 1]` weighs `M^g(0)`, which is `1` in genus one. So a `0`-cochain `φ` is a cocycle
exactly when

* `φ[n + 1] = U ^ n φ[n]` for `n ≥ 1`,
* `φ[n] = U ^ (-n) φ[n + 1]` for `n ≤ -1`,
* `U φ[0] = U φ[1]`.

A cocycle is thus determined by its values at the two minima, subject to the last relation: the
difference `φ[1] - φ[0]` is a multiple of `1 = U⁰`, the element of `T⁺` killed by `U`, and
`H⁰ ≅ T⁺ ⊕ R[U] / (U)` (`TauCeti.genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv`), the
class of a cocycle going to `(φ[0], c)` where `φ[1] - φ[0] = c U⁰`. The tower summand is again the
image of the augmentation, so the reduced cohomology `H⁰_red` is `R[U] / (U)`, a copy of `R` in
degree `0`. This is Némethi's `H⁰ = T⁺₀ ⊕ T₀(1)` of Example 4.2.4: a cocycle of degree `d` has
values of degree `d` at the two lattice points of weight `0`. The spherical rule, which forgets the
genus, gives the genus-zero answer `T⁺₀` and loses the summand `T₀(1)`; the homological counterpart
is `TauCeti.genusLatticeHomologyOneVertexPlumbingNegOneGenusOneEquiv`.

## Main definitions

* `TauCeti.genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv`: `H⁰ ≅ T⁺` for a genus-zero
  vertex of framing `-p` and a characteristic covector with `|k(E)| ≤ p`.
* `TauCeti.genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv`: `H⁰ ≅ T⁺ ⊕ R[U] / (U)` for
  the genus-one `(-1)`-vertex.

## Main results

* `TauCeti.PlumbingCube.isZero_latticeCohomology_of_unique`: in rank one, the cohomology vanishes
  outside degree zero.
* `TauCeti.PlumbingGraph.isZero_genusLatticeCohomology_of_unique`: so does Némethi's cohomology of
  a one-vertex plumbing graph.
* `TauCeti.genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv_apply`,
  `TauCeti.genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv_apply`: the isomorphisms on
  a cocycle.
* `TauCeti.genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv_symm_apply`,
  `TauCeti.genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv_symm_apply_mk_zero`: the tower
  summand is the image of the augmentation.
* `TauCeti.genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv_symm_apply_mk`: the inverse
  in genus one, whose second summand `T₀(1)` is generated by the cocycle `U⁰` at the lattice
  point `E`.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*, Publ. RIMS **44** (2008),
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §3.1.4 (the cochain complex), §3.2.1 (the
  weights with genus correction) and Example 4.2.4 (the genus-one `(-1)`-vertex).
-/

public section

open CategoryTheory Limits Polynomial

namespace TauCeti

/-- The lattice point after `-(k + 1)` is `-k`. -/
private theorem neg_natCast_add_one_add_one (k : ℕ) : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by
  lia

/-! ### Rank one -/

namespace PlumbingCube

variable {V : Type*} [Unique V] {R : Type*} [CommRing R]

variable (R) in
/-- A preimage under `U ^ j`, which acts surjectively on the tower. -/
private noncomputable def lift (j : ℕ) : TowerPlus R → TowerPlus R :=
  Function.surjInv (TowerPlus.X_pow_smul_surjective j)

private theorem X_pow_smul_lift (j : ℕ) (y : TowerPlus R) : (X : R[X]) ^ j • lift R j y = y :=
  Function.surjInv_eq (TowerPlus.X_pow_smul_surjective j) y

/-- The power of `U` on the lower end `[n]` of the edge `[n, n + 1]` in the coboundary. -/
private noncomputable def lowerExp (w : PlumbingCube V → ℤ) (n : ℤ) : ℕ :=
  (w ⟨fun _ => n, {default}⟩ - w ⟨fun _ => n, ∅⟩).toNat

/-- The power of `U` on the upper end `[n + 1]` of the edge `[n, n + 1]` in the coboundary. -/
private noncomputable def upperExp (w : PlumbingCube V → ℤ) (n : ℤ) : ℕ :=
  (w ⟨fun _ => n, {default}⟩ - w ⟨fun _ => n + 1, ∅⟩).toNat

/-- The values `φ[0], φ[1], …` of the preimage of `ψ`, solving for `φ[k + 1]` along the edge
`[k, k + 1]`. -/
private noncomputable def posValue (w : PlumbingCube V → ℤ) (ψ : PlumbingCube V → TowerPlus R) :
    ℕ → TowerPlus R
  | 0 => 0
  | k + 1 => lift R (upperExp w k)
      (ψ ⟨fun _ => k, {default}⟩ + (X : R[X]) ^ lowerExp w k • posValue w ψ k)

/-- The values `φ[0], φ[-1], …` of the preimage of `ψ`, solving for `φ[-k - 1]` along the edge
`[-k - 1, -k]`. -/
private noncomputable def negValue (w : PlumbingCube V → ℤ) (ψ : PlumbingCube V → TowerPlus R) :
    ℕ → TowerPlus R
  | 0 => 0
  | k + 1 => lift R (lowerExp w (-(k + 1 : ℕ)))
      ((X : R[X]) ^ upperExp w (-(k + 1 : ℕ)) • negValue w ψ k -
        ψ ⟨fun _ => -(k + 1 : ℕ), {default}⟩)

/-- The value `φ[n]` of the preimage of `ψ`. -/
private noncomputable def value (w : PlumbingCube V → ℤ) (ψ : PlumbingCube V → TowerPlus R)
    (n : ℤ) : TowerPlus R :=
  if 0 ≤ n then posValue w ψ n.toNat else negValue w ψ (-n).toNat

private theorem value_natCast (w : PlumbingCube V → ℤ) (ψ : PlumbingCube V → TowerPlus R)
    (k : ℕ) : value w ψ k = posValue w ψ k := by
  simp [value]

private theorem value_neg_natCast (w : PlumbingCube V → ℤ) (ψ : PlumbingCube V → TowerPlus R)
    (k : ℕ) : value w ψ (-k) = negValue w ψ k := by
  rcases k with _ | k
  · simp [value, posValue, negValue]
  · have h : ¬(0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
    simp only [value, h, ↓reduceIte, neg_neg, Int.toNat_natCast]

/-- The preimage of `ψ` takes the right values on both ends of every edge. -/
private theorem upperExp_smul_value_sub (w : PlumbingCube V → ℤ) (ψ : PlumbingCube V → TowerPlus R)
    (n : ℤ) :
    (X : R[X]) ^ upperExp w n • value w ψ (n + 1) - (X : R[X]) ^ lowerExp w n • value w ψ n =
      ψ ⟨fun _ => n, {default}⟩ := by
  rcases le_or_gt 0 n with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [← Nat.cast_add_one, value_natCast, value_natCast,
      posValue, X_pow_smul_lift, add_sub_cancel_right]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k + 1 : ℕ) := ⟨(-n - 1).toNat, by omega⟩
    rw [neg_natCast_add_one_add_one, value_neg_natCast,
      value_neg_natCast, negValue, X_pow_smul_lift, sub_sub_cancel]

/-- The `0`-cochain with the values `value w ψ` at the lattice points. -/
private noncomputable def primitive (w : PlumbingCube V → ℤ) (ψ : PlumbingCube V → TowerPlus R)
    (C : PlumbingCube V) : TowerPlus R :=
  if C.directions = ∅ then value w ψ (C.base default) else 0

private theorem primitive_mem_latticeCochains (w : PlumbingCube V → ℤ)
    (ψ : PlumbingCube V → TowerPlus R) : primitive w ψ ∈ latticeCochains R 0 :=
  mem_latticeCochains_iff.2 fun C hC => by
    rw [primitive, ite_eq_right_iff]
    intro h
    simp [h] at hC

variable [LinearOrder V]

/-- **In rank one every `1`-cochain is a coboundary.** -/
private theorem latticeCoboundary_primitive (w : PlumbingCube V → ℤ)
    {ψ : PlumbingCube V → TowerPlus R} (hψ : ψ ∈ latticeCochains R 1) :
    latticeCoboundary R w (primitive w ψ) = ψ := funext fun C => by
  obtain ⟨n, rfl | rfl⟩ := C.exists_eq_mk_empty_or_eq_mk_singleton
  · rw [latticeCoboundary_apply_mk_empty, mem_latticeCochains_iff.1 hψ _ (by simp)]
  · rw [latticeCoboundary_apply_mk_singleton, const_add_single_of_subsingleton,
      ← upperExp_smul_value_sub w ψ]
    simp [primitive, upperExp, lowerExp]

/-- **In rank one Némethi's lattice cohomology vanishes outside degree zero**, for every
face-monotone weight: there are no cochains of dimension other than `0` and `1`, and every
`1`-cochain is a coboundary since every power of `U` acts surjectively on the tower. -/
theorem isZero_latticeCohomology_of_unique {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    {q : ℤ} (hq : q ≠ 0) : IsZero (latticeCohomology R hw q) := by
  -- The terms of the cochain complex vanish outside the degrees `0` and `1`.
  have hsub : ∀ p : ℤ, p ≠ 0 → p ≠ 1 → Subsingleton ((latticeCochainComplex R hw).X p) :=
    fun p hp0 hp1 => subsingleton_latticeCochainComplex_X hw fun C => by
      have hC : C.dimension ≤ 1 := Finset.card_le_one.2 fun a _ b _ => Subsingleton.elim a b
      omega
  rw [latticeCohomology_def, ← HomologicalComplex.exactAt_iff_isZero_homology]
  by_cases hq1 : q = 1
  · subst hq1
    refine (HomologicalComplex.exactAt_iff_range_eq_ker _ (i := 0) (k := 2) (by simp)
      (by simp)).2 ?_
    have := hsub 2 (by norm_num) (by norm_num)
    refine (eq_top_iff.2 fun y _ => ?_).trans
      (eq_top_iff.2 fun y _ => LinearMap.mem_ker.2 (Subsingleton.elim _ _)).symm
    let φ : latticeCochains R 0 :=
      ⟨primitive w (latticeCochainComplexXEquiv hw 1 y), primitive_mem_latticeCochains w _⟩
    -- The equivalence in degree `0 + 1` applies to the target of `d 0 1`: the integer `0 + 1`
    -- reduces to `1` by evaluation.
    refine ⟨(latticeCochainComplexXEquiv hw 0).symm φ,
      (latticeCochainComplexXEquiv hw (0 + 1)).injective (Subtype.ext ?_)⟩
    exact (latticeCochainComplexXEquiv_d_symm_apply hw 0 φ).trans
      (latticeCoboundary_primitive w (latticeCochainComplexXEquiv hw 1 y).property)
  · have := hsub q hq hq1
    refine (HomologicalComplex.exactAt_iff_range_eq_ker _ (i := q - 1) (k := q + 1) (by simp)
      (by simp)).2 ?_
    exact Subsingleton.elim _ _

end PlumbingCube

/-- **Némethi's lattice cohomology of a one-vertex plumbing graph vanishes outside degree
zero**, for every framing, characteristic covector and genus. -/
theorem PlumbingGraph.isZero_genusLatticeCohomology_of_unique {V : Type*} [LinearOrder V]
    [Fintype V] [Unique V] (P : PlumbingGraph V) (k : P.characteristicVectors) (g : V → ℕ)
    (R : Type*) [CommRing R] {q : ℤ} (hq : q ≠ 0) : IsZero (P.genusLatticeCohomology k g R q) := by
  rw [genusLatticeCohomology_def, genusLatticeCochainComplex_def,
    ← PlumbingCube.latticeCohomology_def]
  exact PlumbingCube.isZero_latticeCohomology_of_unique _ hq

/-! ### A single vertex of genus zero, and the `(-1)`-vertex of genus one -/

section OneVertex

open PlumbingGraph PlumbingCube

variable (R : Type*) [CommRing R]

/-- The lattice point `n E`, as a cube. -/
private abbrev vtx (n : ℤ) : PlumbingCube (Fin 1) := ⟨fun _ => n, ∅⟩

/-- The coboundary of a cochain on the edge `[n, n + 1]`. -/
private theorem latticeCoboundary_apply_edge {P : PlumbingGraph (Fin 1)}
    (k : P.characteristicVectors) (g : Fin 1 → ℕ) (φ : PlumbingCube (Fin 1) → TowerPlus R)
    (n : ℤ) :
    latticeCoboundary R (P.genusCubeWeight k g) φ ⟨fun _ => n, {0}⟩ =
      (X : R[X]) ^ P.genusUpperEdgeExponent k g (fun _ => n) 0 • φ (vtx (n + 1)) -
        (X : R[X]) ^ P.genusLowerEdgeExponent k g (fun _ => n) 0 • φ (vtx n) := by
  simp [latticeCoboundary_apply_mk_singleton, const_add_single_of_subsingleton,
    genusLowerEdgeExponent_def, genusUpperEdgeExponent_def]

/-- Along the edge `[n, n + 1]`, the values of a cocycle at its two ends are related by the
exponents of the edge. -/
private theorem cocycle_edge {P : PlumbingGraph (Fin 1)} {k : P.characteristicVectors}
    {g : Fin 1 → ℕ} {φ : PlumbingCube (Fin 1) → TowerPlus R}
    (hφ : latticeCoboundary R (P.genusCubeWeight k g) φ = 0) (n : ℤ) :
    (X : R[X]) ^ P.genusUpperEdgeExponent k g (fun _ => n) 0 • φ (vtx (n + 1)) =
      (X : R[X]) ^ P.genusLowerEdgeExponent k g (fun _ => n) 0 • φ (vtx n) := by
  rw [← sub_eq_zero, ← latticeCoboundary_apply_edge, hφ, Pi.zero_apply]

/-- When the characteristic weights of the lattice points are nonnegative, so are the weights of
all cubes. -/
private theorem genusCubeWeight_nonneg {P : PlumbingGraph (Fin 1)} {k : P.characteristicVectors}
    (hk : ∀ n : ℤ, 0 ≤ P.characteristicWeight k (fun _ => n)) (g : Fin 1 → ℕ)
    (C : PlumbingCube (Fin 1)) : 0 ≤ P.genusCubeWeight k g C := by
  obtain ⟨n, rfl | rfl⟩ := C.exists_eq_mk_empty_or_eq_mk_singleton <;>
    exact (hk n).trans (P.characteristicWeight_base_le_genusCubeWeight k g _)

/-- The augmentation for the minimal weight `0`, a `0`-cocycle. -/
private theorem augmentation_mem_latticeZeroCocycles {P : PlumbingGraph (Fin 1)}
    {k : P.characteristicVectors} (hk : ∀ n : ℤ, 0 ≤ P.characteristicWeight k (fun _ => n))
    (g : Fin 1 → ℕ) (t : TowerPlus R) :
    latticeCochainAugmentation R (P.genusCubeWeight k g) 0 t ∈
      latticeZeroCocycles R (P.genusCubeWeight k g) :=
  mem_latticeZeroCocycles_iff.2 ⟨latticeCochainAugmentation_mem_latticeCochains _ _ t,
    LinearMap.congr_fun (latticeCoboundary_comp_latticeCochainAugmentation
      (P.isFaceMonotone_genusCubeWeight k g) fun C _ => genusCubeWeight_nonneg hk g C) t⟩

/-- The augmentation takes the value `t` at a lattice point of weight `0`. -/
private theorem augmentation_apply_vtx {P : PlumbingGraph (Fin 1)} {k : P.characteristicVectors}
    (g : Fin 1 → ℕ) (t : TowerPlus R) {n : ℤ} (hn : P.characteristicWeight k (fun _ => n) = 0) :
    latticeCochainAugmentation R (P.genusCubeWeight k g) 0 t (vtx n) = t := by
  rw [latticeCochainAugmentation_apply_of_dimension_eq_zero _ _ _ (by simp [vtx]), vtx,
    genusCubeWeight_mk_empty, hn]
  simp

/-! #### Genus zero -/

variable {p : ℤ} {k : (oneVertexPlumbing (-p)).characteristicVectors}

/-- On the vertex of framing `-p`, the lattice point `n E` has the weight
`χ(n E) = (p n² - k(E) n) / 2`. -/
private theorem two_mul_characteristicWeight_vtx (n : ℤ) :
    2 * (oneVertexPlumbing (-p)).characteristicWeight k (fun _ => n) =
      p * n ^ 2 - k.val 0 * n := by
  rw [PlumbingGraph.two_mul_characteristicWeight, PlumbingGraph.characteristicWeightNumerator_def,
    PlumbingGraph.intersectionForm_apply, oneVertexPlumbing_intersectionMatrix]
  simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_fin_one]
  ring

/-- For `|k(E)| ≤ p` the weight does not decrease along the edge `[n, n + 1]` for `n ≥ 0`. -/
private theorem characteristicWeight_vtx_le_add_one (hk : |k.val 0| ≤ p) {n : ℤ} (hn : 0 ≤ n) :
    (oneVertexPlumbing (-p)).characteristicWeight k (fun _ => n) ≤
      (oneVertexPlumbing (-p)).characteristicWeight k ((fun _ => n) + Pi.single 0 1) := by
  rw [const_add_single_of_subsingleton]
  have h := two_mul_characteristicWeight_vtx (k := k) n
  have h1 := two_mul_characteristicWeight_vtx (k := k) (n + 1)
  obtain ⟨-, hk₂⟩ := abs_le.1 hk
  nlinarith [mul_nonneg ((abs_nonneg _).trans hk) hn]

/-- For `|k(E)| ≤ p` the weight does not increase along the edge `[n, n + 1]` for `n ≤ -1`. -/
private theorem characteristicWeight_vtx_add_one_le (hk : |k.val 0| ≤ p) {n : ℤ} (hn : n ≤ -1) :
    (oneVertexPlumbing (-p)).characteristicWeight k ((fun _ => n) + Pi.single 0 1) ≤
      (oneVertexPlumbing (-p)).characteristicWeight k (fun _ => n) := by
  rw [const_add_single_of_subsingleton]
  have h := two_mul_characteristicWeight_vtx (k := k) n
  have h1 := two_mul_characteristicWeight_vtx (k := k) (n + 1)
  obtain ⟨hk₁, -⟩ := abs_le.1 hk
  nlinarith [mul_nonneg ((abs_nonneg _).trans hk) (by omega : (0 : ℤ) ≤ -n - 1)]

/-- **In genus zero a cocycle is determined by its value at `[0]`**, for `|k(E)| ≤ p`: the weight
does not decrease away from `0`, so along every edge the end further from `0` carries no power of
`U` and its value is that of the nearer end, multiplied by a power of `U`. -/
private theorem eq_zero_of_mem_latticeZeroCocycles_genus_zero (hk : |k.val 0| ≤ p)
    {φ : PlumbingCube (Fin 1) → TowerPlus R}
    (hφ : φ ∈ latticeZeroCocycles R ((oneVertexPlumbing (-p)).genusCubeWeight k 0))
    (h0 : φ (vtx 0) = 0) : φ = 0 := by
  have hpos : ∀ j : ℕ, φ (vtx j) = 0 := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have h := cocycle_edge R (mem_latticeZeroCocycles_iff.1 hφ).2 j
      rw [genusUpperEdgeExponent_eq_zero_of_le _ _ _
          (characteristicWeight_vtx_le_add_one hk (Nat.cast_nonneg j)) (Nat.zero_le _),
        pow_zero, one_smul, ih, smul_zero] at h
      rw [Nat.cast_succ, h]
  have hneg : ∀ j : ℕ, φ (vtx (-j)) = 0 := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have h := cocycle_edge R (mem_latticeZeroCocycles_iff.1 hφ).2 (-(j + 1 : ℕ))
      rw [genusLowerEdgeExponent_eq_zero_of_le _ _ _
          (characteristicWeight_vtx_add_one_le hk (by omega)) (Nat.zero_le _), pow_zero, one_smul,
        neg_natCast_add_one_add_one, ih, smul_zero] at h
      exact h.symm
  funext C
  obtain ⟨n, rfl | rfl⟩ := C.exists_eq_mk_empty_or_eq_mk_singleton
  · rcases le_or_gt 0 n with hn | hn
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact hpos j
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -j := ⟨(-n).toNat, by omega⟩
      exact hneg j
  · exact mem_latticeCochains_iff.1 (mem_latticeZeroCocycles_iff.1 hφ).1 _ (by simp)

variable (k) in
/-- In genus zero, a cocycle is read off at `[0]`. -/
private noncomputable def readZero :
    latticeZeroCocycles R ((oneVertexPlumbing (-p)).genusCubeWeight k 0) →ₗ[R[X]] TowerPlus R :=
  (LinearMap.proj (vtx 0)).comp (Submodule.subtype _)

private theorem readZero_apply
    (φ : latticeZeroCocycles R ((oneVertexPlumbing (-p)).genusCubeWeight k 0)) :
    readZero R k φ = (φ : PlumbingCube (Fin 1) → TowerPlus R) (vtx 0) :=
  rfl

private theorem readZero_bijective (hk : |k.val 0| ≤ p) : Function.Bijective (readZero R k) :=
  ⟨(injective_iff_map_eq_zero _).2 fun φ h0 => Subtype.ext <|
      eq_zero_of_mem_latticeZeroCocycles_genus_zero R hk φ.property
        ((readZero_apply R φ).symm.trans h0),
    fun t => ⟨⟨_, augmentation_mem_latticeZeroCocycles R
        (fun _ => characteristicWeight_oneVertexPlumbing_nonneg k hk _) 0 t⟩,
      augmentation_apply_vtx R 0 t (n := 0) ((oneVertexPlumbing (-p)).characteristicWeight_zero k)⟩⟩

variable (k) in
/-- **Némethi's `H⁰` of a vertex of genus zero** and framing `-p`, for a characteristic covector
with `|k(E)| ≤ p`, is the tower `T⁺`. The weight `χ(n E) = (p n² - k(E) n) / 2` is nonnegative,
vanishes at `0` and does not decrease away from `0`, so a cocycle is determined by its value at
`[0]`, and its class goes to that value
(`TauCeti.genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv_apply`). This covers both
characteristic covectors `k(E) = ±1` of the `(-1)`-vertex: the canonical one `k(E) = -1`, with
`χ(n E) = n (n + 1) / 2` and minima `[-1]` and `[0]`, and its conjugate `k(E) = 1`, with
`χ(n E) = n (n - 1) / 2` and minima `[0]` and `[1]`. -/
noncomputable def genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv (hk : |k.val 0| ≤ p) :
    (oneVertexPlumbing (-p)).genusLatticeCohomology k 0 R 0 ≃ₗ[R[X]] TowerPlus R :=
  (oneVertexPlumbing (-p)).genusLatticeCohomologyZeroEquiv k 0 R ≪≫ₗ
    LinearEquiv.ofBijective (readZero R k) (readZero_bijective R hk)

/-- The isomorphism `H⁰ ≅ T⁺` of a genus-zero vertex reads a cocycle at the lattice point `0`. -/
theorem genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv_apply (hk : |k.val 0| ≤ p)
    (x : (oneVertexPlumbing (-p)).genusLatticeCohomology k 0 R 0) :
    genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv R k hk x =
      ((oneVertexPlumbing (-p)).genusLatticeCohomologyZeroEquiv k 0 R x :
          PlumbingCube (Fin 1) → TowerPlus R) ⟨fun _ => 0, ∅⟩ := by
  rw [genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, readZero_apply]

/-- The inverse of `H⁰ ≅ T⁺` for a genus-zero vertex is Némethi's augmentation for the minimal
weight `0`: the class of `t` is the cocycle `l ↦ U ^ χ(l) t`. So the reduced cohomology vanishes. -/
theorem genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv_symm_apply (hk : |k.val 0| ≤ p)
    (t : TowerPlus R) :
    ((oneVertexPlumbing (-p)).genusLatticeCohomologyZeroEquiv k 0 R
        ((genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv R k hk).symm t) :
          PlumbingCube (Fin 1) → TowerPlus R) =
      latticeCochainAugmentation R ((oneVertexPlumbing (-p)).genusCubeWeight k 0) 0 t := by
  have h : (LinearEquiv.ofBijective (readZero R k) (readZero_bijective R hk)).symm t =
      ⟨_, augmentation_mem_latticeZeroCocycles R
        (fun _ => characteristicWeight_oneVertexPlumbing_nonneg k hk _) 0 t⟩ := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, readZero_apply,
      Submodule.coe_mk,
      augmentation_apply_vtx R 0 t (n := 0) ((oneVertexPlumbing (-p)).characteristicWeight_zero k)]
  rw [genusLatticeCohomologyOneVertexPlumbingGenusZeroEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, h]

/-! #### Genus one -/

/-- The characteristic covector `1` of the `(-1)`-framed vertex. -/
private abbrev κ : (oneVertexPlumbing (-1)).characteristicVectors :=
  ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩

/-- **A cocycle is determined by its values at the two minima** `[0]` and `[1]`, in genus at most
one. -/
private theorem eq_zero_of_mem_latticeZeroCocycles {g : Fin 1 → ℕ} (hg : g 0 ≤ 1)
    {φ : PlumbingCube (Fin 1) → TowerPlus R}
    (hφ : φ ∈ latticeZeroCocycles R ((oneVertexPlumbing (-1)).genusCubeWeight κ g))
    (h0 : φ (vtx 0) = 0) (h1 : φ (vtx 1) = 0) : φ = 0 := by
  have hpos : ∀ k : ℕ, φ (vtx (k + 1)) = 0 := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have h := cocycle_edge R (mem_latticeZeroCocycles_iff.1 hφ).2 (k + 1)
      rw [genusUpperEdgeExponent_oneVertexPlumbing_neg_one_eq_zero_of_genus_le (by omega),
        pow_zero, one_smul] at h
      rw [Nat.cast_succ, h, ih, smul_zero]
  have hneg : ∀ k : ℕ, φ (vtx (-k)) = 0 := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h := cocycle_edge R (mem_latticeZeroCocycles_iff.1 hφ).2 (-(k + 1 : ℕ))
      rw [genusLowerEdgeExponent_oneVertexPlumbing_neg_one_eq_zero_of_le_neg_genus (by omega),
        pow_zero, one_smul, neg_natCast_add_one_add_one, ih, smul_zero] at h
      exact h.symm
  funext C
  obtain ⟨n, rfl | rfl⟩ := C.exists_eq_mk_empty_or_eq_mk_singleton
  · rcases le_or_gt 1 n with hn | hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
      exact hpos k
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨(-n).toNat, by omega⟩
      exact hneg k
  · exact mem_latticeCochains_iff.1 (mem_latticeZeroCocycles_iff.1 hφ).1 _ (by simp)

/-- The augmentation takes the value `t` at the minimum `[0]`. -/
private theorem augmentation_apply_vtx_zero (g : Fin 1 → ℕ) (t : TowerPlus R) :
    latticeCochainAugmentation R ((oneVertexPlumbing (-1)).genusCubeWeight κ g) 0 t (vtx 0) = t :=
  augmentation_apply_vtx R g t characteristicWeight_oneVertexPlumbing_neg_one_one_zero

/-- The augmentation takes the value `t` at the minimum `[1]`. -/
private theorem augmentation_apply_vtx_one (g : Fin 1 → ℕ) (t : TowerPlus R) :
    latticeCochainAugmentation R ((oneVertexPlumbing (-1)).genusCubeWeight κ g) 0 t (vtx 1) = t :=
  augmentation_apply_vtx R g t characteristicWeight_oneVertexPlumbing_neg_one_one_one

/-- In genus one, `U` kills the difference of the values of a cocycle at the two minima. -/
private theorem X_smul_sub_eq_zero {φ : PlumbingCube (Fin 1) → TowerPlus R}
    (hφ : φ ∈ latticeZeroCocycles R ((oneVertexPlumbing (-1)).genusCubeWeight κ (fun _ => 1))) :
    (X : R[X]) • (φ (vtx 1) - φ (vtx 0)) = 0 := by
  have h := cocycle_edge R (mem_latticeZeroCocycles_iff.1 hφ).2 0
  rw [genusLowerEdgeExponent_oneVertexPlumbing_neg_one_zero,
    genusUpperEdgeExponent_oneVertexPlumbing_neg_one_zero, genusCorrection_one_zero, pow_one,
    zero_add] at h
  rw [smul_sub, h, sub_self]

/-- In genus one, the multiple of `U⁰` by which a cocycle jumps from `[0]` to `[1]`, modulo `U`. -/
private noncomputable def readJump :
    latticeZeroCocycles R ((oneVertexPlumbing (-1)).genusCubeWeight κ (fun _ => 1)) →ₗ[R[X]]
      R[X] ⧸ Ideal.span {(X : R[X])} where
  toFun φ := Ideal.Quotient.mk _ (Polynomial.C
    (TowerPlus.coeff 0 ((φ : PlumbingCube (Fin 1) → TowerPlus R) (vtx 1) -
      (φ : PlumbingCube (Fin 1) → TowerPlus R) (vtx 0))))
  map_add' φ ψ := by
    simp only [Submodule.coe_add, Pi.add_apply, add_sub_add_comm, map_add]
  map_smul' p φ := by
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, ← smul_sub,
      smul_eq_C_coeff_zero_smul (X_smul_sub_eq_zero R φ.property) p, TowerPlus.C_smul,
      map_smul, smul_eq_mul, map_mul]
    rw [mk_span_X_C_coeff_zero, ← Ideal.Quotient.algebraMap_eq]
    exact (Algebra.smul_def _ _).symm

private theorem readJump_apply
    (φ : latticeZeroCocycles R ((oneVertexPlumbing (-1)).genusCubeWeight κ (fun _ => 1))) :
    readJump R φ = Ideal.Quotient.mk _ (Polynomial.C
      (TowerPlus.coeff 0 ((φ : PlumbingCube (Fin 1) → TowerPlus R) (vtx 1) -
        (φ : PlumbingCube (Fin 1) → TowerPlus R) (vtx 0)))) :=
  rfl

/-- In genus one, a cocycle is read off at `[0]` and by its jump from `[0]` to `[1]`. -/
private noncomputable def readOne :
    latticeZeroCocycles R ((oneVertexPlumbing (-1)).genusCubeWeight κ (fun _ => 1)) →ₗ[R[X]]
      TowerPlus R × (R[X] ⧸ Ideal.span {(X : R[X])}) :=
  ((LinearMap.proj (vtx 0)).comp (Submodule.subtype _)).prod (readJump R)

private theorem readOne_apply
    (φ : latticeZeroCocycles R ((oneVertexPlumbing (-1)).genusCubeWeight κ (fun _ => 1))) :
    readOne R φ = ((φ : PlumbingCube (Fin 1) → TowerPlus R) (vtx 0), readJump R φ) :=
  rfl

/-- The `0`-cochain with the value `a U⁰` at `[1]` and `0` elsewhere. -/
private noncomputable def jumpCochain (a : R) : PlumbingCube (Fin 1) → TowerPlus R :=
  fun C => if C.directions = ∅ ∧ C.base 0 = 1 then TowerPlus.single 0 a else 0

/-- In genus one, the cochain with the value `a U⁰` at `[1]` is a cocycle: `U` kills `a U⁰`. -/
private theorem jumpCochain_mem_latticeZeroCocycles (a : R) :
    jumpCochain R a ∈ latticeZeroCocycles R
      ((oneVertexPlumbing (-1)).genusCubeWeight κ (fun _ => 1)) := by
  have hX : (X : R[X]) • TowerPlus.single 0 a = 0 := by
    simpa using TowerPlus.X_pow_smul_single_of_lt (R := R) (j := 1) Nat.one_pos a
  refine mem_latticeZeroCocycles_iff.2
    ⟨mem_latticeCochains_iff.2 fun C hC => ?_, funext fun C => ?_⟩
  · rw [jumpCochain, ite_eq_right_iff]
    rintro ⟨h, -⟩
    simp [h] at hC
  obtain ⟨n, rfl | rfl⟩ := C.exists_eq_mk_empty_or_eq_mk_singleton
  · exact latticeCoboundary_apply_mk_empty _ _ _
  · rw [Fin.default_eq_zero, latticeCoboundary_apply_edge R κ]
    by_cases h0 : n = 0
    · simp [jumpCochain, h0, genusUpperEdgeExponent_oneVertexPlumbing_neg_one_zero, hX]
    by_cases h1 : n = 1
    · simp [jumpCochain, h1,
        genusLowerEdgeExponent_oneVertexPlumbing_neg_one_one (g := fun _ => 1) le_rfl, hX]
    · simp [jumpCochain, h0, h1]

private theorem jumpCochain_vtx_zero (a : R) : jumpCochain R a (vtx 0) = 0 := by
  simp [jumpCochain]

private theorem jumpCochain_vtx_one (a : R) : jumpCochain R a (vtx 1) = TowerPlus.single 0 a := by
  simp [jumpCochain]

/-- The cochain `jumpCochain R a` is `a U⁰` at the lattice point `E`, as a `Pi.single`. -/
private theorem jumpCochain_eq_single [DecidableEq (PlumbingCube (Fin 1))] (a : R) :
    jumpCochain R a = Pi.single (vtx 1) (TowerPlus.single 0 a) := by
  funext C
  by_cases h : C = vtx 1
  · rw [h, jumpCochain_vtx_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, jumpCochain, ite_eq_right_iff]
    rintro ⟨hS, hx⟩
    exact absurd (PlumbingCube.ext (funext fun i => by rw [Subsingleton.elim i 0, hx]) hS) h

/-- In genus one, the cocycle `l ↦ U ^ χ(l) t` plus the cochain with the value `q(0) U⁰` at `[1]`
is read off as `(t, q mod U)`. -/
private theorem readOne_augmentation_add_jumpCochain (t : TowerPlus R) (q : R[X]) :
    readOne R ⟨_, add_mem (augmentation_mem_latticeZeroCocycles R
        characteristicWeight_oneVertexPlumbing_neg_one_one_nonneg _ t)
      (jumpCochain_mem_latticeZeroCocycles R (q.coeff 0))⟩ = (t, Ideal.Quotient.mk _ q) := by
  refine Prod.ext ?_ ?_
  · rw [readOne_apply, Submodule.coe_mk, Pi.add_apply, augmentation_apply_vtx_zero R _ t,
      jumpCochain_vtx_zero, add_zero]
  · simp only [readOne_apply, readJump_apply, Pi.add_apply, augmentation_apply_vtx_zero,
      augmentation_apply_vtx_one, jumpCochain_vtx_zero, jumpCochain_vtx_one, add_zero,
      add_sub_cancel_left, TowerPlus.coeff_single_self]
    exact mk_span_X_C_coeff_zero q

private theorem readOne_bijective : Function.Bijective (readOne R) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ0 => Subtype.ext ?_, fun ⟨t, r⟩ => ?_⟩
  · rw [readOne_apply, Prod.mk_eq_zero, readJump_apply] at hφ0
    obtain ⟨h0, hj⟩ := hφ0
    rw [h0, sub_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_dvd_iff,
      coeff_C_zero] at hj
    have hX := X_smul_sub_eq_zero R φ.property
    rw [h0, sub_zero] at hX
    refine eq_zero_of_mem_latticeZeroCocycles R le_rfl φ.property h0 (TowerPlus.ext fun d => ?_)
    rcases d with _ | d
    · simpa using hj
    · simpa using congrArg (TowerPlus.coeff d) hX
  · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨_, readOne_augmentation_add_jumpCochain R t q⟩

/-- **Némethi's `H⁰` of the genus-one `(-1)`-vertex** with `k(E) = 1` (Némethi, Example 4.2.4) is
`T⁺ ⊕ R[U] / (U)`: a cocycle is determined by its values at the two minima `[0]` and `[1]`, which
`U` identifies since the edge between them has weight `M¹(0) = 1` above its ends. Its class goes
to its value at `[0]` and the multiple of `U⁰` by which it jumps from `[0]` to `[1]`
(`TauCeti.genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv_apply`). The second summand,
Némethi's `T₀(1)`, is the reduced cohomology created by the genus correction. -/
noncomputable def genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv :
    (oneVertexPlumbing (-1)).genusLatticeCohomology
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R 0 ≃ₗ[R[X]]
      TowerPlus R × (R[X] ⧸ Ideal.span {(X : R[X])}) :=
  (oneVertexPlumbing (-1)).genusLatticeCohomologyZeroEquiv κ (fun _ => 1) R ≪≫ₗ
    LinearEquiv.ofBijective (readOne R) (readOne_bijective R)

/-- The isomorphism `H⁰ ≅ T⁺ ⊕ R[U] / (U)` of the genus-one `(-1)`-vertex sends the class of a
cocycle `φ` to `(φ[0], c mod U)`, where `c` is the coefficient of `U⁰` in `φ[1] - φ[0]`. -/
theorem genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv_apply
    (x : (oneVertexPlumbing (-1)).genusLatticeCohomology
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R 0) :
    genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv R x =
      (((oneVertexPlumbing (-1)).genusLatticeCohomologyZeroEquiv
          ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R x :
            PlumbingCube (Fin 1) → TowerPlus R) ⟨fun _ => 0, ∅⟩,
        Ideal.Quotient.mk _ (Polynomial.C (TowerPlus.coeff 0
          (((oneVertexPlumbing (-1)).genusLatticeCohomologyZeroEquiv
              ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R x :
                PlumbingCube (Fin 1) → TowerPlus R) ⟨fun _ => 1, ∅⟩ -
            ((oneVertexPlumbing (-1)).genusLatticeCohomologyZeroEquiv
              ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R x :
                PlumbingCube (Fin 1) → TowerPlus R) ⟨fun _ => 0, ∅⟩)))) := by
  rw [genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, readOne_apply, readJump_apply]

/-- The tower summand of `H⁰ ≅ T⁺ ⊕ R[U] / (U)` for the genus-one `(-1)`-vertex is Némethi's
augmentation: the class of `(t, 0)` is the cocycle `l ↦ U ^ χ(l) t`. -/
theorem genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv_symm_apply_mk_zero
    (t : TowerPlus R) :
    ((oneVertexPlumbing (-1)).genusLatticeCohomologyZeroEquiv
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R
        ((genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv R).symm (t, 0)) :
          PlumbingCube (Fin 1) → TowerPlus R) =
      latticeCochainAugmentation R
        ((oneVertexPlumbing (-1)).genusCubeWeight
          ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1)) 0 t := by
  have h : (LinearEquiv.ofBijective (readOne R) (readOne_bijective R)).symm (t, 0) =
      ⟨_, augmentation_mem_latticeZeroCocycles R
        characteristicWeight_oneVertexPlumbing_neg_one_one_nonneg _ t⟩ := by
    simp [LinearEquiv.symm_apply_eq, readOne_apply, readJump_apply, augmentation_apply_vtx_zero,
      augmentation_apply_vtx_one]
  rw [genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, h]

/-- The class of `(t, q mod U)` under `H⁰ ≅ T⁺ ⊕ R[U] / (U)` for the genus-one `(-1)`-vertex is
Némethi's augmentation `l ↦ U ^ χ(l) t` plus the cocycle with the value `q(0) U⁰` at the lattice
point `E` and `0` elsewhere. For `t = 0` and `q = 1` this cocycle generates the summand `T₀(1)`, the
reduced cohomology created by the genus correction. -/
theorem genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv_symm_apply_mk
    [DecidableEq (PlumbingCube (Fin 1))] (t : TowerPlus R) (q : R[X]) :
    ((oneVertexPlumbing (-1)).genusLatticeCohomologyZeroEquiv
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R
        ((genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv R).symm
          (t, Ideal.Quotient.mk _ q)) :
          PlumbingCube (Fin 1) → TowerPlus R) =
      latticeCochainAugmentation R
          ((oneVertexPlumbing (-1)).genusCubeWeight
            ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1)) 0 t +
        Pi.single (⟨fun _ => 1, ∅⟩ : PlumbingCube (Fin 1)) (TowerPlus.single 0 (q.coeff 0)) := by
  have h : (LinearEquiv.ofBijective (readOne R) (readOne_bijective R)).symm
      (t, Ideal.Quotient.mk _ q) = ⟨_, add_mem (augmentation_mem_latticeZeroCocycles R
        characteristicWeight_oneVertexPlumbing_neg_one_one_nonneg _ t)
        (jumpCochain_mem_latticeZeroCocycles R (q.coeff 0))⟩ := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply,
      readOne_augmentation_add_jumpCochain]
  rw [genusLatticeCohomologyOneVertexPlumbingNegOneGenusOneEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, h, Submodule.coe_mk,
    jumpCochain_eq_single]

end OneVertex

end TauCeti
