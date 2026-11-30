/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Homology

/-!
# The minus, infinity and plus complexes of connected sums with `S¹ × S²`

The connected sum `Y # (S¹ × S²)` of a pointed Heegaard diagram with the genus-one diagram of
`S¹ × S²`, taken in a region `r₀` (`TauCeti.HeegaardRegionSystem.sumCircleTimesSphere`), has the
generators `(x, i)` of the original diagram paired with one of the two new intersection points
`p = 0` and `q = 1`, and two new regions, the bigons `B₁` and `B₂`. Its hat complex is the hat
complex of `Y` tensored with the two-dimensional space `W` on `p` and `q` with zero differential
(`TauCeti.HeegaardRegionSystem.hatDifferential_sumCircleTimesSphere_comp_addBasepointChainEquiv`),
when `r₀` contains a basepoint. This file shows that the same holds for the combinatorial minus,
infinity and plus complexes of `TauCeti.LowDimTopology.Heegaard.MinusDifferential`, which
count domains with any multiplicity at the basepoints, and in any region `r₀`.

**Lifting domains.** A domain of the connected sum from `(x, i)` to `(y, j)` is counted by the
minus differential exactly when its restriction `E` to the old regions is a nonnegative domain from
`x` to `y` of Maslov index `1 - (j - i)` and its multiplicities `a` and `b` on the two bigons are
nonnegative with `a + b = 2 E(r₀) + (j - i)`
(`TauCeti.HeegaardRegionSystem.mem_minusDomains_sumCircleTimesSphere_iff`). So each old domain `E`
has `2 E(r₀) + (j - i) + 1` lifts, all with the multiplicities of `E` at the basepoints
(`TauCeti.HeegaardRegionSystem.minusDomains_sumCircleTimesSphere`).

* Between generators with the same new point, the lifted domains are the domains counted by the
  minus differential of `Y`, each lifting in an odd number `2 E(r₀) + 1` of ways. In particular
  the connected sum has finitely many of them exactly when `Y` has
  (`TauCeti.HeegaardRegionSystem.finite_minusDomains_sumCircleTimesSphere_self_iff`).
* From `p` to `q`, the lifted domains have Maslov index `0` and lift in `2 E(r₀) + 2` ways; from
  `q` to `p` they have Maslov index `2` and lift in `2 E(r₀)` ways. Both numbers are even.

Modulo two, the minus coefficient of the connected sum from `(x, i)` to `(y, j)` is therefore that
of `Y` from `x` to `y` when `i = j` and zero otherwise
(`TauCeti.HeegaardRegionSystem.minusCoefficient_sumCircleTimesSphere`). This holds also when
infinitely many domains are counted, as the coefficient is then zero on both sides. Under the
splitting of the chains into their components at the generators `(x, p)` and `(x, q)`
(`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`), the minus and the infinity
differentials of the connected sum are two copies of those of `Y`, and the plus differential acts
on the classes of chains componentwise. This is the chain-level form of
`HF°(Y # (S¹ × S²)) ≅ HF°(Y) ⊗ W` for the flavors `° = -, ∞, +`.

Iterating, the minus coefficient of the `k`-fold connected sum from `(x, ε)` to `(y, δ)`, for
`ε, δ : Fin k → Fin 2`, is that of `Y` when `ε = δ` and zero otherwise
(`TauCeti.HeegaardRegionSystem.minusCoefficient_iterateSumCircleTimesSphere`). Starting from the
genus-one diagram of a lens space `L(p, q)`, whose minus differential vanishes, the minus, infinity
and plus differentials of the diagrams of `L(p, q) # #ᵏ (S¹ × S²)` vanish. So their complex `CF⁻`
is the free `(ZMod 2)[U]`-module on the `p * 2 ^ k` generators with zero differential, and is its
own homology. For `p = 1` the diagram is one of `#ᵏ (S¹ × S²)`, with `2 ^ k` generators; this is
the rank that `HF⁻(#ᵏ (S¹ × S²)) ≅ Λ^* 𝔽₂ᵏ ⊗ 𝔽₂[U]` predicts, and the relative gradings of these
generators are the exterior-algebra degrees
(`TauCeti.HeegaardRegionSystem.relativeGrading_iterateSumCircleTimesSphere_lensSpace`). This file
proves only the vanishing of the differentials; it does not compute the homology as a module.

As in `TauCeti.LowDimTopology.Heegaard.MinusDifferential`, these are counts of domains rather than
of holomorphic disks.

## Main results

In the namespace `TauCeti.HeegaardRegionSystem`:

* `mem_minusDomains_sumCircleTimesSphere_iff`, `minusDomains_sumCircleTimesSphere`: the domains
  counted by the minus differential of the connected sum, as lifts of old domains.
* `image_minusDomains_sumCircleTimesSphere_self` and
  `finite_minusDomains_sumCircleTimesSphere_self_iff`: between generators with the same new point,
  they restrict to the counted domains of the original diagram.
* `minusCoefficient_sumCircleTimesSphere`: the minus coefficients of the connected sum.
* `addBasepointChainProdEquiv_comp_minusDifferential_sumCircleTimesSphere` and
  `addBasepointChainProdEquiv_comp_infinityDifferential_sumCircleTimesSphere`: its minus and
  infinity differentials are two copies of those of the original diagram.
* `plusDifferential_sumCircleTimesSphere_mk`: so is its plus differential, on classes of chains.
* `minusDifferential_sumCircleTimesSphere_comp_self_eq_zero_iff`: its minus differential squares to
  zero exactly when that of the original diagram does.
* `minusCoefficient_iterateSumCircleTimesSphere`: the minus coefficients of the `k`-fold connected
  sum.
* `minusDifferential_iterateSumCircleTimesSphere_lensSpace`,
  `infinityDifferential_iterateSumCircleTimesSphere_lensSpace` and
  `plusDifferential_iterateSumCircleTimesSphere_lensSpace`: the differentials of the diagrams of
  `L(p, q) # #ᵏ (S¹ × S²)` vanish.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complexes `CF^∞`, `CF⁻`,
  `CF⁺`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202) (the connected sum formulas and
  `HF⁺(#ᵏ (S¹ × S²))`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Domains

variable [Fintype Point] [DecidableEq Region] [Fintype Region] (r₀ : Region) {χ : Region → ℤ}

/-- A domain of the connected sum with `S¹ × S²` in `r₀` is counted by its minus differential
from `(x, i)` to `(y, j)` exactly when its restriction `E` to the old regions is a nonnegative
domain from `x` to `y` of Maslov index `1 - (j - i)`, and its multiplicities on the two bigons are
nonnegative with sum `2 E(r₀) + (j - i)`. -/
theorem mem_minusDomains_sumCircleTimesSphere_iff {x y : H.Generator} {i j : Fin 2}
    {D : Region ⊕ Fin 2 → ℤ} :
    D ∈ (H.sumCircleTimesSphere r₀).minusDomains (sumCircleTimesSphereEuler χ r₀)
        (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y j) ↔
      (H.IsDomainBetween x y (D ∘ Sum.inl) ∧ 0 ≤ D ∘ Sum.inl ∧
        H.maslovIndex χ x y (D ∘ Sum.inl) = 1 - ((j : ℚ) - i)) ∧
      0 ≤ D (Sum.inr 0) ∧ 0 ≤ D (Sum.inr 1) ∧
        D (Sum.inr 0) + D (Sum.inr 1) = 2 * D (Sum.inl r₀) + ((j : ℤ) - i) := by
  have hnonneg : 0 ≤ D ↔ 0 ≤ D ∘ Sum.inl ∧ 0 ≤ D (Sum.inr 0) ∧ 0 ≤ D (Sum.inr 1) := by
    simp only [Pi.le_def, Sum.forall, Fin.forall_fin_two, Pi.zero_apply, Function.comp_apply]
  rw [mem_minusDomains_iff, isDomainBetween_sumCircleTimesSphere_iff,
    maslovIndex_sumCircleTimesSphere, hnonneg]
  constructor
  · rintro ⟨⟨hD, hs⟩, ⟨hD₀, h₀, h₁⟩, hμ⟩
    have hs' : (D (Sum.inr 0) : ℚ) + D (Sum.inr 1) - 2 * D (Sum.inl r₀) = (j : ℚ) - i := by
      exact_mod_cast hs
    exact ⟨⟨hD, hD₀, by linarith⟩, h₀, h₁, by linarith⟩
  · rintro ⟨⟨hD, hD₀, hμ⟩, h₀, h₁, hs⟩
    have hs' : (D (Sum.inr 0) : ℚ) + D (Sum.inr 1) = 2 * D (Sum.inl r₀) + ((j : ℚ) - i) := by
      exact_mod_cast hs
    exact ⟨⟨hD, by linarith⟩, ⟨hD₀, h₀, h₁⟩, by linarith⟩

/-- **The counted domains of the connected sum are lifts of old domains.** The domains counted by
the minus differential of the connected sum with `S¹ × S²` in `r₀` from `(x, i)` to `(y, j)` are
the extensions of the nonnegative domains `E` from `x` to `y` of Maslov index `1 - (j - i)` by
multiplicities `a` and `2 E(r₀) + (j - i) - a` on the two bigons, for `0 ≤ a ≤ 2 E(r₀) + (j - i)`.
-/
theorem minusDomains_sumCircleTimesSphere (x y : H.Generator) (i j : Fin 2) :
    (H.sumCircleTimesSphere r₀).minusDomains (sumCircleTimesSphereEuler χ r₀)
        (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y j) =
      ⋃ E ∈ {E | H.IsDomainBetween x y E ∧ 0 ≤ E ∧ H.maslovIndex χ x y E = 1 - ((j : ℚ) - i)},
        (fun a => (Sum.elim E ![a, 2 * E r₀ + ((j : ℤ) - i) - a] : Region ⊕ Fin 2 → ℤ)) ''
          Set.Icc 0 (2 * E r₀ + ((j : ℤ) - i)) := by
  ext D
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, exists_prop,
    H.mem_minusDomains_sumCircleTimesSphere_iff r₀]
  constructor
  · rintro ⟨hE, h₀, h₁, hs⟩
    refine ⟨D ∘ Sum.inl, hE, D (Sum.inr 0), ⟨h₀, by simp only [Function.comp_apply]; omega⟩, ?_⟩
    funext s
    rcases s with r | k
    · rfl
    · fin_cases k
      · rfl
      · simp only [Function.comp_apply, Fin.mk_one, Fin.isValue, Sum.elim_inr,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
  · rintro ⟨E, hE, a, ⟨ha₀, ha⟩, rfl⟩
    simp only [Sum.elim_comp_inl, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨hE, ha₀, by omega, by omega⟩

/-- Between generators with the same new point, the restrictions to the old regions of the domains
counted by the minus differential of the connected sum with `S¹ × S²` are exactly the domains
counted by the minus differential of the original diagram. -/
theorem image_minusDomains_sumCircleTimesSphere_self (x y : H.Generator) (i : Fin 2) :
    (· ∘ Sum.inl) '' (H.sumCircleTimesSphere r₀).minusDomains (sumCircleTimesSphereEuler χ r₀)
        (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y i) =
      H.minusDomains χ x y := by
  ext E
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨⟨hD, hD₀, hμ⟩, -⟩ := (H.mem_minusDomains_sumCircleTimesSphere_iff r₀).mp hD
    exact mem_minusDomains_iff.mpr ⟨hD, hD₀, by simpa using hμ⟩
  · intro hE
    obtain ⟨hD, hE₀, hμ⟩ := mem_minusDomains_iff.mp hE
    -- Lift `E` with multiplicities `0` on `B₁` and `2 E(r₀)` on `B₂`.
    refine ⟨Sum.elim E ![0, 2 * E r₀ - 0], ?_, Sum.elim_comp_inl _ _⟩
    rw [H.mem_minusDomains_sumCircleTimesSphere_iff r₀]
    have := hE₀ r₀
    simp only [Pi.zero_apply] at this
    simp only [Sum.elim_comp_inl, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, add_zero]
    exact ⟨⟨hD, hE₀, by simpa using hμ⟩, le_rfl, by omega, by omega⟩

/-- Between generators with the same new point, the connected sum with `S¹ × S²` has finitely many
domains counted by its minus differential exactly when the original diagram has. -/
theorem finite_minusDomains_sumCircleTimesSphere_self_iff (x y : H.Generator) (i : Fin 2) :
    ((H.sumCircleTimesSphere r₀).minusDomains (sumCircleTimesSphereEuler χ r₀)
        (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y i)).Finite ↔
      (H.minusDomains χ x y).Finite := by
  refine ⟨fun h => H.image_minusDomains_sumCircleTimesSphere_self r₀ x y i ▸ h.image _,
    fun hT => ?_⟩
  -- Each old domain `E` has the finitely many lifts given by the multiplicities `a ≤ 2 E(r₀)` on
  -- the bigon `B₁`.
  rw [minusDomains_sumCircleTimesSphere]
  refine Set.Finite.biUnion (hT.subset fun E hE => ?_) fun E _ => (Set.finite_Icc _ _).image _
  obtain ⟨hD, hE₀, hμ⟩ := hE
  exact mem_minusDomains_iff.mpr ⟨hD, hE₀, by simpa using hμ⟩

/-- The fibre over an old domain `E` of the domains counted by the minus differential of the
connected sum from `(x, i)` to `(y, j)` has `2 E(r₀) + (j - i) + 1` elements, the possible
multiplicities on the bigon `B₁`. -/
private theorem card_filter_minusDomains_sumCircleTimesSphere {x y : H.Generator} {i j : Fin 2}
    [DecidableEq (Region → ℤ)]
    (hS : ((H.sumCircleTimesSphere r₀).minusDomains (sumCircleTimesSphereEuler χ r₀)
        (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y j)).Finite)
    {E : Region → ℤ} (hE : E ∈ hS.toFinset.image (· ∘ Sum.inl)) :
    (hS.toFinset.filter fun D => D ∘ Sum.inl = E).card =
      (2 * E r₀ + ((j : ℤ) - i) + 1).toNat := by
  obtain ⟨D₀, hD₀, rfl⟩ := Finset.mem_image.mp hE
  rw [Set.Finite.mem_toFinset, H.mem_minusDomains_sumCircleTimesSphere_iff r₀] at hD₀
  obtain ⟨hE₀, -, -, -⟩ := hD₀
  set m := 2 * (D₀ ∘ Sum.inl) r₀ + ((j : ℤ) - i)
  have hfib : (hS.toFinset.filter fun D => D ∘ Sum.inl = D₀ ∘ Sum.inl) =
      (Finset.Icc 0 m).image fun a => (Sum.elim (D₀ ∘ Sum.inl) ![a, m - a] :
        Region ⊕ Fin 2 → ℤ) := by
    ext D
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_Icc,
      minusDomains_sumCircleTimesSphere, Set.mem_iUnion, Set.mem_image, Set.mem_Icc,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨⟨E, -, a, ha, rfl⟩, hE⟩
      rw [Sum.elim_comp_inl] at hE
      subst hE
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨_, hE₀, a, ha, rfl⟩, Sum.elim_comp_inl _ _⟩
  rw [hfib, Finset.card_image_of_injective _ fun a b h => by simpa using congrFun h (Sum.inr 0),
    Int.card_Icc, sub_zero]

/-- The parity of the number `2 E(r₀) + (j - i) + 1` of lifts of an old domain: odd when `i = j`
and even otherwise. -/
private theorem natCast_toNat_two_mul_add_sub_add_one {e : ℤ} {i j : Fin 2}
    (h : 0 ≤ 2 * e + ((j : ℤ) - i) + 1) :
    (((2 * e + ((j : ℤ) - i) + 1).toNat : ℕ) : ZMod 2) = if i = j then 1 else 0 := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  push_cast
  fin_cases i <;> fin_cases j <;> simp [CharTwo.two_eq_zero, CharTwo.add_self_eq_zero]

/-- Modulo two, the fibre over an old domain of the domains counted by the minus differential of
the connected sum from `(x, i)` to `(y, j)` counts once when `i = j` and not at all otherwise. -/
private theorem card_filter_minusDomains_sumCircleTimesSphere_smul {x y : H.Generator}
    {i j : Fin 2} [DecidableEq (Region → ℤ)]
    (hS : ((H.sumCircleTimesSphere r₀).minusDomains (sumCircleTimesSphereEuler χ r₀)
        (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y j)).Finite)
    {E : Region → ℤ} (hE : E ∈ hS.toFinset.image (· ∘ Sum.inl)) (c : (ZMod 2)[X]) :
    (hS.toFinset.filter fun D => D ∘ Sum.inl = E).card • c = if i = j then c else 0 := by
  rw [H.card_filter_minusDomains_sumCircleTimesSphere r₀ hS hE,
    ← Nat.cast_smul_eq_nsmul (ZMod 2)]
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE
  rw [Set.Finite.mem_toFinset, H.mem_minusDomains_sumCircleTimesSphere_iff r₀] at hD
  obtain ⟨-, h₀, h₁, hs⟩ := hD
  rw [natCast_toNat_two_mul_add_sub_add_one (by simp only [Function.comp_apply]; omega)]
  split_ifs <;> simp

end Domains

section Coefficient

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ}

/-- **The minus coefficients of the connected sum with `S¹ × S²`.** The coefficient of the minus
differential of the connected sum with `S¹ × S²` in any region `r₀`, from `(x, i)` to `(y, j)`, is
that of the original diagram from `x` to `y` when `i = j`, and zero otherwise. -/
@[simp]
theorem minusCoefficient_sumCircleTimesSphere (x y : H.Generator) (i j : Fin 2) :
    (H.sumCircleTimesSphere r₀).minusCoefficient (sumCircleTimesSphereEuler χ r₀)
        (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y j) =
      if i = j then H.minusCoefficient χ x y else 0 := by
  classical
  -- A counted domain `E` of the original diagram lifts in `2 E(r₀) + 1` ways, an odd number,
  -- between generators with the same new point. Between `p` and `q`, an old domain of Maslov
  -- index `0` or `2` lifts in `2 E(r₀) + 2` or `2 E(r₀)` ways, an even number, so these lifts
  -- cancel modulo two. All lifts have the multiplicities of `E` at the basepoints.
  by_cases hS : ((H.sumCircleTimesSphere r₀).minusDomains (sumCircleTimesSphereEuler χ r₀)
      (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y j)).Finite
  · rw [minusCoefficient_eq_sum hS]
    let g : (Region → ℤ) → (ZMod 2)[X] := fun E => X ^ (∑ z, E (H.basepoint z)).toNat
    -- The basepoints of the connected sum are the old ones, so the summand at a lift `D` is `g` of
    -- its restriction `D ∘ Sum.inl` to the old regions.
    rw [Finset.sum_congr rfl fun D _ => show _ = g (D ∘ Sum.inl) by
        rw [sumCircleTimesSphere_basepoint]; simp only [g, Function.comp_apply],
      Finset.sum_comp g (· ∘ Sum.inl), Finset.sum_congr rfl fun E hE =>
      H.card_filter_minusDomains_sumCircleTimesSphere_smul r₀ hS hE (g E)]
    split_ifs with hij
    · subst hij
      rw [minusCoefficient_eq_sum ((H.finite_minusDomains_sumCircleTimesSphere_self_iff r₀ x y i).mp
        hS)]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext E
      rw [Finset.mem_image, Set.Finite.mem_toFinset,
        ← H.image_minusDomains_sumCircleTimesSphere_self r₀ x y i]
      simp only [Set.Finite.mem_toFinset, Set.mem_image]
    · exact Finset.sum_const_zero
  · rw [minusCoefficient_eq_zero_of_infinite hS]
    split_ifs with hij
    · subst hij
      exact (minusCoefficient_eq_zero_of_infinite fun hT =>
        hS ((H.finite_minusDomains_sumCircleTimesSphere_self_iff r₀ x y i).mpr hT)).symm
    · rfl

/-! ### The minus, infinity and plus differentials -/

/-- **The minus complex of the connected sum with `S¹ × S²`.** Under the splitting of the chains
of the connected sum with `S¹ × S²` in any region into their components at the generators
`(x, p)` and `(x, q)` (`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`), its minus
differential is the minus differential of the original diagram on each component. So
`CF⁻(Y # (S¹ × S²))` is `CF⁻(Y) ⊗_{𝔽₂} W`, with `W` the two-dimensional space on `p` and `q`
carrying the zero differential. -/
theorem addBasepointChainProdEquiv_comp_minusDifferential_sumCircleTimesSphere :
    (H.addBasepointChainProdEquiv r₀).toLinearMap ∘ₗ
        (H.sumCircleTimesSphere r₀).minusDifferential (sumCircleTimesSphereEuler χ r₀) =
      (H.minusDifferential χ).prodMap (H.minusDifferential χ) ∘ₗ
        (H.addBasepointChainProdEquiv r₀).toLinearMap := by
  refine Finsupp.lhom_ext fun g a => ?_
  obtain ⟨⟨x, k⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
  rw [addBasepointGeneratorEquiv_apply]
  refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
    fin_cases k <;> simp

/-- **The infinity complex of the connected sum with `S¹ × S²`.** Under the splitting of the chains
of the connected sum with `S¹ × S²` in any region into their components at the generators
`(x, p)` and `(x, q)`, its infinity differential is the infinity differential of the original
diagram on each component. -/
theorem addBasepointChainProdEquiv_comp_infinityDifferential_sumCircleTimesSphere :
    (H.addBasepointChainProdEquiv r₀).toLinearMap ∘ₗ
        (H.sumCircleTimesSphere r₀).infinityDifferential (sumCircleTimesSphereEuler χ r₀) =
      (H.infinityDifferential χ).prodMap (H.infinityDifferential χ) ∘ₗ
        (H.addBasepointChainProdEquiv r₀).toLinearMap := by
  refine Finsupp.lhom_ext fun g a => ?_
  obtain ⟨⟨x, k⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
  rw [addBasepointGeneratorEquiv_apply]
  refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
    fin_cases k <;> simp

/-- **The plus complex of the connected sum with `S¹ × S²`.** The plus differential of the
connected sum with `S¹ × S²` in any region sends the class of the chain of `CF^∞` with components
`c₁` at the generators `(x, p)` and `c₂` at the generators `(x, q)` to the class of the chain with
components `∂^∞ c₁` and `∂^∞ c₂`, where `∂^∞` is the infinity differential of the original
diagram. -/
theorem plusDifferential_sumCircleTimesSphere_mk (c₁ c₂ : H.Generator →₀ (ZMod 2)[T;T⁻¹]) :
    (H.sumCircleTimesSphere r₀).plusDifferential (sumCircleTimesSphereEuler χ r₀)
        (Submodule.Quotient.mk ((H.addBasepointChainProdEquiv r₀).symm (c₁, c₂))) =
      Submodule.Quotient.mk ((H.addBasepointChainProdEquiv r₀).symm
        (H.infinityDifferential χ c₁, H.infinityDifferential χ c₂)) := by
  rw [plusDifferential_mk]
  congr 1
  rw [LinearEquiv.eq_symm_apply]
  simpa using LinearMap.congr_fun
    (H.addBasepointChainProdEquiv_comp_infinityDifferential_sumCircleTimesSphere (χ := χ) r₀)
    ((H.addBasepointChainProdEquiv r₀).symm (c₁, c₂))

/-- The minus differential of the connected sum with `S¹ × S²` in any region vanishes exactly when
that of the original diagram does. -/
theorem minusDifferential_sumCircleTimesSphere_eq_zero_iff :
    (H.sumCircleTimesSphere r₀).minusDifferential (sumCircleTimesSphereEuler χ r₀) = 0 ↔
      H.minusDifferential χ = 0 := by
  rw [minusDifferential_eq_zero_iff, minusDifferential_eq_zero_iff]
  constructor
  · intro h x y
    simpa using
      h (H.addBasepointGenerator r₀ x 0) (H.addBasepointGenerator r₀ y 0)
  · intro h g g'
    obtain ⟨⟨x, i⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
    obtain ⟨⟨y, j⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g'
    simp [h]

/-- The infinity differential of the connected sum with `S¹ × S²` in any region vanishes exactly
when that of the original diagram does. -/
theorem infinityDifferential_sumCircleTimesSphere_eq_zero_iff :
    (H.sumCircleTimesSphere r₀).infinityDifferential (sumCircleTimesSphereEuler χ r₀) = 0 ↔
      H.infinityDifferential χ = 0 := by
  rw [infinityDifferential_eq_zero_iff, infinityDifferential_eq_zero_iff,
    ← minusDifferential_eq_zero_iff, ← minusDifferential_eq_zero_iff,
    minusDifferential_sumCircleTimesSphere_eq_zero_iff]

/-- The minus differential of the connected sum with `S¹ × S²` in any region squares to zero
exactly when that of the original diagram does. -/
theorem minusDifferential_sumCircleTimesSphere_comp_self_eq_zero_iff :
    (H.sumCircleTimesSphere r₀).minusDifferential (sumCircleTimesSphereEuler χ r₀) ∘ₗ
        (H.sumCircleTimesSphere r₀).minusDifferential (sumCircleTimesSphereEuler χ r₀) = 0 ↔
      H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0 := by
  have hd := H.addBasepointChainProdEquiv_comp_minusDifferential_sumCircleTimesSphere (χ := χ) r₀
  -- Conjugating by the splitting turns the square of the minus differential of the connected sum
  -- into the product of two copies of the square of the original one.
  have key : (H.addBasepointChainProdEquiv r₀).toLinearMap ∘ₗ
      ((H.sumCircleTimesSphere r₀).minusDifferential (sumCircleTimesSphereEuler χ r₀) ∘ₗ
        (H.sumCircleTimesSphere r₀).minusDifferential (sumCircleTimesSphereEuler χ r₀)) =
      ((H.minusDifferential χ ∘ₗ H.minusDifferential χ).prodMap
        (H.minusDifferential χ ∘ₗ H.minusDifferential χ)) ∘ₗ
          (H.addBasepointChainProdEquiv r₀).toLinearMap := by
    rw [← LinearMap.comp_assoc, hd, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc,
      LinearMap.prodMap_comp]
  constructor
  · intro h
    refine LinearMap.ext fun c => ?_
    have := congrArg Prod.fst
      (LinearMap.congr_fun key ((H.addBasepointChainProdEquiv r₀).symm (c, 0)))
    simpa [h] using this.symm
  · intro h
    refine LinearMap.ext fun c => (H.addBasepointChainProdEquiv r₀).injective ?_
    simpa [h] using LinearMap.congr_fun key c

end Coefficient

/-! ### The `k`-fold connected sum -/

section Iterate

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  (χ : Region → ℤ)

/-- **The minus coefficients of the `k`-fold connected sum with `S¹ × S²`.** The coefficient of the
minus differential of the `k`-fold connected sum with `S¹ × S²` in the region `r₀` from `(x, ε)` to
`(y, δ)` is that of the original diagram from `x` to `y` when `ε = δ`, and zero otherwise. -/
@[simp]
theorem minusCoefficient_iterateSumCircleTimesSphere (x y : H.Generator) :
    ∀ k (ε δ : Fin k → Fin 2),
      (H.iterateSumCircleTimesSphere r₀ k).minusCoefficient
          (iterateSumCircleTimesSphereEuler χ r₀ k)
          (H.iterateSumCircleTimesSphereGenerator r₀ x k ε)
          (H.iterateSumCircleTimesSphereGenerator r₀ y k δ) =
        if ε = δ then H.minusCoefficient χ x y else 0
  | 0, ε, δ => by
    rw [ite_eq_left_iff.mpr fun h => absurd (Subsingleton.elim ε δ) h,
      iterateSumCircleTimesSphereEuler_zero, iterateSumCircleTimesSphereGenerator_zero,
      iterateSumCircleTimesSphereGenerator_zero]
    -- The `0`-fold sum is by definition the original diagram (`iterateSumCircleTimesSphere_zero`);
    -- rewriting with that lemma is blocked by the generators of the goal, whose types depend on
    -- the diagram, so this closes by definitional unfolding.
    rfl
  | k + 1, ε, δ => by
    rw [iterateSumCircleTimesSphereGenerator_succ, iterateSumCircleTimesSphereGenerator_succ,
      iterateSumCircleTimesSphereEuler_succ]
    -- The `(k + 1)`-fold sum is by definition the connected sum of the `k`-fold one
    -- (`iterateSumCircleTimesSphere_succ`); rewriting with that lemma is blocked by the generators
    -- of the goal, whose types depend on the diagram.
    refine ((H.iterateSumCircleTimesSphere r₀ k).minusCoefficient_sumCircleTimesSphere
      (iterateSumCircleTimesSphereRegion r₀ k) _ _ _ _).trans ?_
    rw [minusCoefficient_iterateSumCircleTimesSphere x y k]
    -- `ε = δ` exactly when they agree before the last entry and at the last entry.
    have hεδ : ε = δ ↔ Fin.init ε = Fin.init δ ∧ ε (Fin.last k) = δ (Fin.last k) := by
      refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => ?_⟩
      rw [← Fin.snoc_init_self ε, ← Fin.snoc_init_self δ, h₁, h₂]
    by_cases h₁ : Fin.init ε = Fin.init δ <;> by_cases h₂ : ε (Fin.last k) = δ (Fin.last k) <;>
      simp [hεδ, h₁, h₂]

/-- The minus differential of the `k`-fold connected sum with `S¹ × S²` in any region vanishes
exactly when that of the original diagram does. -/
theorem minusDifferential_iterateSumCircleTimesSphere_eq_zero_iff :
    ∀ k, (H.iterateSumCircleTimesSphere r₀ k).minusDifferential
        (iterateSumCircleTimesSphereEuler χ r₀ k) = 0 ↔ H.minusDifferential χ = 0
  | 0 => by
    rw [iterateSumCircleTimesSphereEuler_zero]
    -- As above, the `0`-fold sum is by definition the original diagram; rewriting with
    -- `iterateSumCircleTimesSphere_zero` is blocked by the types of the chains, which depend on
    -- the diagram, so this closes by definitional unfolding.
    exact Iff.rfl
  | k + 1 => by
    -- As above, the `(k + 1)`-fold sum is by definition the connected sum of the `k`-fold one.
    rw [iterateSumCircleTimesSphereEuler_succ]
    exact ((H.iterateSumCircleTimesSphere r₀ k).minusDifferential_sumCircleTimesSphere_eq_zero_iff
      (iterateSumCircleTimesSphereRegion r₀ k)).trans
        (minusDifferential_iterateSumCircleTimesSphere_eq_zero_iff k)

/-- The infinity differential of the `k`-fold connected sum with `S¹ × S²` in any region vanishes
exactly when that of the original diagram does. -/
theorem infinityDifferential_iterateSumCircleTimesSphere_eq_zero_iff (k : ℕ) :
    (H.iterateSumCircleTimesSphere r₀ k).infinityDifferential
        (iterateSumCircleTimesSphereEuler χ r₀ k) = 0 ↔ H.infinityDifferential χ = 0 := by
  rw [infinityDifferential_eq_zero_iff, infinityDifferential_eq_zero_iff,
    ← minusDifferential_eq_zero_iff, ← minusDifferential_eq_zero_iff,
    minusDifferential_iterateSumCircleTimesSphere_eq_zero_iff]

/-- The minus differential of the `k`-fold connected sum with `S¹ × S²` in any region squares to
zero exactly when that of the original diagram does. -/
theorem minusDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero_iff :
    ∀ k, (H.iterateSumCircleTimesSphere r₀ k).minusDifferential
          (iterateSumCircleTimesSphereEuler χ r₀ k) ∘ₗ
        (H.iterateSumCircleTimesSphere r₀ k).minusDifferential
          (iterateSumCircleTimesSphereEuler χ r₀ k) = 0 ↔
      H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0
  | 0 => by
    rw [iterateSumCircleTimesSphereEuler_zero]
    -- As above, the `0`-fold sum is by definition the original diagram; rewriting with
    -- `iterateSumCircleTimesSphere_zero` is blocked by the types of the chains, which depend on
    -- the diagram, so this closes by definitional unfolding.
    exact Iff.rfl
  | k + 1 => by
    -- As above, the `(k + 1)`-fold sum is by definition the connected sum of the `k`-fold one.
    rw [iterateSumCircleTimesSphereEuler_succ]
    exact (minusDifferential_sumCircleTimesSphere_comp_self_eq_zero_iff
      (H.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereRegion r₀ k)).trans
        (minusDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero_iff k)

end Iterate

/-! ### The diagrams of `L(p, q) # #ᵏ (S¹ × S²)` -/

section LensSpace

variable (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r r₀ : ZMod p) (k : ℕ)

/-- The minus differential of the `k`-fold connected sum of the genus-one diagram of `L(p, q)` with
`S¹ × S²`, a diagram of `L(p, q) # #ᵏ (S¹ × S²)`, vanishes. So the `(ZMod 2)[X]`-chain module on
its `p * 2 ^ k` generators is its own homology. -/
@[simp]
theorem minusDifferential_iterateSumCircleTimesSphere_lensSpace :
    ((lensSpace p q r).iterateSumCircleTimesSphere r₀ k).minusDifferential
      (iterateSumCircleTimesSphereEuler 1 r₀ k) = 0 :=
  (minusDifferential_iterateSumCircleTimesSphere_eq_zero_iff _ r₀ 1 k).mpr
    (minusDifferential_lensSpace (r := r))

/-- The infinity differential of the `k`-fold connected sum of the genus-one diagram of `L(p, q)`
with `S¹ × S²` vanishes. -/
@[simp]
theorem infinityDifferential_iterateSumCircleTimesSphere_lensSpace :
    ((lensSpace p q r).iterateSumCircleTimesSphere r₀ k).infinityDifferential
      (iterateSumCircleTimesSphereEuler 1 r₀ k) = 0 :=
  (infinityDifferential_iterateSumCircleTimesSphere_eq_zero_iff _ r₀ 1 k).mpr
    (infinityDifferential_lensSpace (r := r))

/-- The plus differential of the `k`-fold connected sum of the genus-one diagram of `L(p, q)` with
`S¹ × S²` vanishes. -/
@[simp]
theorem plusDifferential_iterateSumCircleTimesSphere_lensSpace :
    ((lensSpace p q r).iterateSumCircleTimesSphere r₀ k).plusDifferential
      (iterateSumCircleTimesSphereEuler 1 r₀ k) = 0 :=
  Submodule.linearMap_qext _ (LinearMap.ext fun c => by simp)

end LensSpace

end HeegaardRegionSystem

end TauCeti
