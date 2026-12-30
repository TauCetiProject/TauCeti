/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Pow
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# Pushforward kills Chern class operations below the relative dimension

Let `p : P ⟶ X` be a flat proper morphism of pure relative dimension `e` between schemes locally of
finite type over a field. For a class `α ∈ CH_k(X)` and a line bundle `L` on `P`, this file proves

`p_* (c₁(L)^i ∩ p^* α) = 0` in `CH_{k+e-i}(X)` for `i < e`

(`Chow.properPushforward_c1Pow_flatPullback_eq_zero`). For a projective bundle `p : ℙ(E) ⟶ X` of a
vector bundle of rank `e + 1` and `L = 𝒪(1)`, this is the vanishing half of Fulton, *Intersection
Theory*, Proposition 3.1 (a): the Segre classes `s_j(E) ∩ α = p_* (c₁(𝒪(1))^{e+j} ∩ p^* α)` vanish
for `j < 0`. It is the triangularity that makes the projective bundle map
`⊕_{i ≤ e} CH_{k-e+i}(X) → CH_k(ℙ(E))` injective (Fulton, Theorem 3.3 (b)).

The proof is the dimension count of Fulton's: everything happens over the closure of the support of
`α`, which has dimension `k`, while the classes pushed forward have dimension `k + e - i > k`. To
make this precise, a cycle on `P` *lies over the points of `X` of dimension at most `k`* if each of
its points with nonzero coefficient maps to a point of `X` whose closure has dimension at most `k`
(`Chow.cyclesLyingOver p k`). These cycles are stable under intersection with Cartier divisors,
since the points of `[D_v]` specialize `v` and their images specialize `p v`. Their classes form a
subgroup `Chow.ChowGroup.lyingOver p k m` of `CH_m(P)` which contains the flat pullbacks of
`k`-cycles (`Chow.ChowGroup.flatPullback_mem_lyingOver`) and is preserved by every `c₁(L) ∩ -`
(`Chow.ChowGroup.c1_mem_lyingOver`). Proper pushforward kills it when `k < m`
(`Chow.ChowGroup.properPushforward_eq_zero_of_mem_lyingOver`): a point of dimension `m` with image
of dimension less than `m` has a residue field extension of positive transcendence degree, so it has
residue degree `0`.

## Main declarations

* `Chow.cyclesLyingOver p k`: the cycles on `P` lying over the points of `X` of dimension at most
  `k`, and `Chow.cartierIntersection_mem_cyclesLyingOver`: their stability under intersection with
  Cartier divisors;
* `Chow.ChowGroup.lyingOver p k m`: the classes in `CH_m(P)` of such cycles, with
  `Chow.ChowGroup.mem_lyingOver_iff`, `Chow.ChowGroup.flatPullback_mem_lyingOver`,
  `Chow.ChowGroup.c1_mem_lyingOver`,
  `Chow.ChowGroup.c1Pow_mem_lyingOver` and
  `Chow.ChowGroup.properPushforward_eq_zero_of_mem_lyingOver`;
* `Chow.properPushforward_c1Pow_flatPullback_eq_zero`: `p_* (c₁(L)^i ∩ p^* α) = 0` for `i < e`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 3.1 (a) and Theorem 3.3.
* [The Stacks Project, Section 42.36](https://stacks.math.columbia.edu/tag/02TV).
-/

public section

open AlgebraicGeometry Order Topology Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section Cycles

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The cycles on `X` lying over the points of `Y` of dimension at most `k`: the cycles whose points
with nonzero coefficient map to points of `Y` whose closure has dimension at most `k`. -/
def cyclesLyingOver (k : ℤ) : AddSubgroup (AlgebraicCycle X ℤ) :=
  Function.locallyFinsuppWithin.supported ℤ Set.univ
    (f ⁻¹' {y | ∃ n : ℕ, height y = n ∧ (n : ℤ) ≤ k})

variable {f} in
/-- A cycle lies over the points of dimension at most `k` exactly when each point of its support
maps to a point of dimension at most `k`. -/
@[simp]
theorem mem_cyclesLyingOver_iff {k : ℤ} {β : AlgebraicCycle X ℤ} :
    β ∈ cyclesLyingOver f k ↔ ∀ x ∈ β.support, ∃ n : ℕ, height (f x) = n ∧ (n : ℤ) ≤ k :=
  Iff.rfl

/-- **Intersecting with Cartier divisors keeps cycles over the points of dimension at most `k`**:
the points of `Σ_v β(v) [D_v]` specialize points `v` of the support of `β`. -/
theorem cartierIntersection_mem_cyclesLyingOver [IsLocallyNoetherian X]
    (D : ∀ v : X, Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme)
    {k : ℤ} {β : AlgebraicCycle X ℤ} (hβ : β ∈ cyclesLyingOver f k) :
    cartierIntersection D β ∈ cyclesLyingOver f k := by
  rw [mem_cyclesLyingOver_iff]
  intro x hx
  rw [Function.mem_support, cartierIntersection_apply] at hx
  obtain ⟨v, hv⟩ : ∃ v, β v • AlgebraicCycle.map
      (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι height height
        (D v).toAlgebraicCycle x ≠ 0 := by
    by_contra! h
    exact hx (finsum_eq_zero_of_forall_eq_zero h)
  have hvx : v ⤳ x := specializes_iff_mem_closure.mpr
    (AlgebraicCycle.support_map_subschemeι_vanishingIdeal_subset _ _ _ _
      (Function.mem_support.mpr (right_ne_zero_of_smul hv)))
  -- `f x` specializes `f v`, so its closure has dimension at most that of the closure of `f v`.
  obtain ⟨n, hn, hnk⟩ :=
    mem_cyclesLyingOver_iff.mp hβ v (Function.mem_support.mpr (left_ne_zero_of_smul hv))
  obtain ⟨n', hn', hn'n⟩ := ENat.le_natCast_iff.mp
    (hn ▸ height_mono (Scheme.le_iff_specializes.mpr (hvx.map f.continuous)))
  exact ⟨n', hn', by omega⟩

end Cycles

namespace ChowGroup

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X]

/-- The classes in `CH_m(X)` of `m`-cycles lying over the points of `Y` of dimension at most `k`
(`Chow.cyclesLyingOver`). -/
noncomputable def lyingOver (f : X ⟶ Y) (k m : ℤ) : AddSubgroup (ChowGroup X m) :=
  ((cyclesLyingOver f k).comap (cyclesOfDimension X m).subtype).map cycleClass

/-- A class lies over the points of dimension at most `k` exactly when it is the class of a cycle
lying over them. -/
theorem mem_lyingOver_iff {f : X ⟶ Y} {k m : ℤ} {γ : ChowGroup X m} :
    γ ∈ lyingOver f k m ↔
      ∃ β : cyclesOfDimension X m, (β : AlgebraicCycle X ℤ) ∈ cyclesLyingOver f k ∧
        cycleClass β = γ :=
  Iff.rfl

/-- The identification `Chow.ChowGroup.congr` of Chow groups in equal dimensions preserves the
classes lying over the points of dimension at most `k`. -/
@[simp]
theorem congr_mem_lyingOver_iff {f : X ⟶ Y} {k m m' : ℤ} (h : m = m') {γ : ChowGroup X m} :
    congr h γ ∈ lyingOver f k m' ↔ γ ∈ lyingOver f k m := by
  subst h
  simp

variable (κ : Type u) [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- **`c₁(L) ∩ -` preserves the classes lying over the points of dimension at most `k`**, for every
line bundle `L` on `X`. -/
theorem c1_mem_lyingOver {f : X ⟶ Y} {k m : ℤ} (a : LineBundleClass X) {γ : ChowGroup X (m + 1)}
    (hγ : γ ∈ lyingOver f k (m + 1)) : c1 κ m a γ ∈ lyingOver f k m := by
  obtain ⟨β, hβ, rfl⟩ := mem_lyingOver_iff.mp hγ
  choose D hD using fun v : X ↦ Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι a)
  rw [c1_cycleClass, cyclesC1_eq_cycleClass κ fun v _ ↦ hD v]
  refine mem_lyingOver_iff.mpr ⟨_, ?_, rfl⟩
  rw [coe_cyclesCartierIntersection]
  exact cartierIntersection_mem_cyclesLyingOver f D hβ

/-- **`c₁(L)^i ∩ -` preserves the classes lying over the points of dimension at most `k`**. -/
theorem c1Pow_mem_lyingOver {f : X ⟶ Y} {k m : ℤ} (a : LineBundleClass X) (i : ℕ)
    {γ : ChowGroup X m} (hγ : γ ∈ lyingOver f k m) : c1Pow κ a i γ ∈ lyingOver f k (m - i) := by
  induction i with
  | zero =>
    rwa [c1Pow_zero, congr_mem_lyingOver_iff]
  | succ i ih =>
    rw [c1Pow_succ]
    exact c1_mem_lyingOver κ a ((congr_mem_lyingOver_iff _).mpr ih)

/-- **Flat pullbacks lie over the dimension of the cycle pulled back**: for `f` flat of pure
relative dimension `n` and `α ∈ CH_k(Y)`, the class `f^* α ∈ CH_{k+n}(X)` lies over the points of
`Y` of dimension at most `k`. -/
theorem flatPullback_mem_lyingOver [IsLocallyNoetherian Y] [Y.Over (Spec (.of κ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of κ))] (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of κ))] (n : ℕ)
    [PureRelativeDimension n f] {k : ℤ} (α : ChowGroup Y k) :
    flatPullback κ f n α ∈ lyingOver f k (k + n) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective α
  rw [flatPullback_cycleClass]
  refine mem_lyingOver_iff.mpr ⟨_, mem_cyclesLyingOver_iff.mpr fun x hx ↦ ?_, rfl⟩
  rw [Function.mem_support, cyclesPullback_apply] at hx
  obtain ⟨j, hj, rfl⟩ :=
    mem_pointsOfDimension.mp (mem_cyclesOfDimension_iff.mp α.property (left_ne_zero_of_mul hx))
  exact ⟨j, hj, le_rfl⟩

/-- **Proper pushforward kills the classes lying over lower-dimensional points**: if `f` is proper
and `k < m`, then `f_*` vanishes on the classes in `CH_m(X)` lying over the points of `Y` of
dimension at most `k`. A point of `X` of dimension `m` whose image has smaller dimension has
infinite residue field extension, hence residue degree `0`. -/
theorem properPushforward_eq_zero_of_mem_lyingOver [IsLocallyNoetherian Y] [Y.Over (Spec (.of κ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of κ))] (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    {k m : ℤ} (hkm : k < m) {γ : ChowGroup X m} (hγ : γ ∈ lyingOver f k m) :
    properPushforward κ f γ = 0 := by
  obtain ⟨β, hβ, rfl⟩ := mem_lyingOver_iff.mp hγ
  rw [properPushforward_cycleClass, ← map_zero cycleClass]
  congr 1
  refine Subtype.ext (Function.locallyFinsuppWithin.ext fun y ↦ ?_)
  rw [cyclesMap_apply]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  by_cases hx : (β : AlgebraicCycle X ℤ) x = 0
  · rw [hx, zero_mul]
  · have hd : f.residueDegree x = 0 := by
      by_contra hd
      have h := height_apply_eq_height_of_residueDegree_ne_zero κ f hd
      obtain ⟨n, hn, hnk⟩ := mem_cyclesLyingOver_iff.mp hβ x (Function.mem_support.mpr hx)
      obtain ⟨j, hj, rfl⟩ := mem_pointsOfDimension.mp (mem_cyclesOfDimension_iff.mp β.property hx)
      rw [hn, hj, ENat.natCast_inj] at h
      omega
    rw [hd, Nat.cast_zero, mul_zero]

end ChowGroup

variable {X P : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian P] (κ : Type u) [Field κ]
  [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [P.Over (Spec (.of κ))] [LocallyOfFiniteType (P ↘ Spec (.of κ))]

/-- **Pushforward kills Chern class operations below the relative dimension** (Fulton,
*Intersection Theory*, Proposition 3.1 (a), first half): for a flat proper morphism `p : P ⟶ X` of
pure relative dimension `e` between schemes locally of finite type over a field, a line bundle `L`
on `P`, `i < e` and `α ∈ CH_k(X)`, the class `p_* (c₁(L)^i ∩ p^* α) ∈ CH_{k+e-i}(X)` vanishes. -/
theorem properPushforward_c1Pow_flatPullback_eq_zero (p : P ⟶ X) [Flat p] [IsProper p]
    [p.IsOver (Spec (.of κ))] (e : ℕ) [PureRelativeDimension e p] (a : LineBundleClass P)
    {i : ℕ} (hi : i < e) {k : ℤ} (α : ChowGroup X k) :
    ChowGroup.properPushforward κ p (c1Pow κ a i (ChowGroup.flatPullback κ p e α)) = 0 :=
  ChowGroup.properPushforward_eq_zero_of_mem_lyingOver κ p (by omega)
    (ChowGroup.c1Pow_mem_lyingOver κ a i (ChowGroup.flatPullback_mem_lyingOver κ p e α))

end TauCeti.AlgebraicGeometry.Chow
