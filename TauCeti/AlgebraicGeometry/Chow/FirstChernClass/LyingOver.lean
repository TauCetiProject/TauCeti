/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Pow
public import TauCeti.AlgebraicGeometry.Chow.LyingOver

/-!
# Pushforward kills Chern class operations below the relative dimension

Let `p : P ⟶ X` be a flat proper morphism of pure relative dimension `e` between schemes locally of
finite type over a field. For a class `α ∈ CH_k(X)` and a line bundle `L` on `P`, this file proves

`p_* (c₁(L)^i ∩ p^* α) = 0` in `CH_{k+e-i}(X)` for `i < e`

(`Chow.properPushforward_c1Pow_flatPullback_eq_zero`). For a projective bundle `p : ℙ(E) ⟶ X` of a
vector bundle of rank `e + 1` and `L = 𝒪(1)`, this is the vanishing half of Fulton, *Intersection
Theory*, Proposition 3.1 (a): the Segre classes `s_j(E) ∩ α = p_* (c₁(𝒪(1))^{e+j} ∩ p^* α)` vanish
for `-e ≤ j < 0` (for `j < -e` the exponent `e + j` is negative, and `s_j(E) = 0` holds by
convention). It is the triangularity that makes the projective bundle map
`⊕_{i ≤ e} CH_{k-e+i}(X) → CH_k(ℙ(E))` injective (Fulton, Theorem 3.3 (b)).

The proof is the dimension count of Fulton's: write `α` as the class of a `k`-cycle; everything
happens over the closure of the support of that cycle, which has dimension at most `k`, while the
classes pushed forward have dimension `k + e - i > k`. To make this precise, the cycles on `P`
lying over the points of `X` of dimension at most `k`
(`AlgebraicGeometry.Scheme.Hom.cyclesLyingOver`) are stable under intersection with Cartier
divisors, since the points of `[D_v]` specialize `v` and their images specialize `p v`. Hence the
subgroup `AlgebraicGeometry.Scheme.Hom.chowClassesLyingOver p k m` of `CH_m(P)` of their classes,
which contains the flat pullbacks of `k`-cycles and is killed by proper pushforward when `k < m`,
is preserved by every `c₁(L) ∩ -` (`Chow.ChowGroup.c1_mem_chowClassesLyingOver`).

## Main declarations

* `Chow.cartierIntersection_mem_cyclesLyingOver`: the cycles lying over the points of dimension at
  most `k` are stable under intersection with Cartier divisors;
* `Chow.ChowGroup.c1_mem_chowClassesLyingOver` and
  `Chow.ChowGroup.c1Pow_mem_chowClassesLyingOver`: `c₁(L) ∩ -` and `c₁(L)^i ∩ -` preserve the
  classes lying over the points of dimension at most `k`;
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

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

/-- **Intersecting with Cartier divisors keeps cycles over the points of dimension at most `k`**:
the set of points mapping to points of dimension at most `k` is stable under specialization. -/
theorem cartierIntersection_mem_cyclesLyingOver [IsLocallyNoetherian X]
    (D : ∀ v : X, Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme)
    {k : ℤ} {β : AlgebraicCycle X ℤ} (hβ : β ∈ f.cyclesLyingOver k) :
    cartierIntersection D β ∈ f.cyclesLyingOver k := by
  -- A specialization `y'` of `y` has closure of dimension at most that of the closure of `y`.
  have hS : StableUnderSpecialization {y : Y | ∃ n : ℕ, height y = n ∧ (n : ℤ) ≤ k} := by
    rintro y y' h ⟨n, hn, hnk⟩
    obtain ⟨n', hn', hn'n⟩ :=
      ENat.le_natCast_iff.mp (hn ▸ height_mono (Scheme.le_iff_specializes.mpr h))
    exact ⟨n', hn', by omega⟩
  exact Scheme.Hom.mem_cyclesLyingOver_iff.mpr fun x hx ↦
    support_cartierIntersection_subset_of_stableUnderSpecialization D (hS.preimage f.continuous)
      (fun v hv ↦ Scheme.Hom.mem_cyclesLyingOver_iff.mp hβ v hv) hx

end Cycles

namespace ChowGroup

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] (κ : Type u) [Field κ] [X.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- **`c₁(L) ∩ -` preserves the classes lying over the points of dimension at most `k`**, for every
line bundle `L` on `X`. -/
theorem c1_mem_chowClassesLyingOver {f : X ⟶ Y} {k m : ℤ} (a : LineBundleClass X)
    {γ : ChowGroup X (m + 1)} (hγ : γ ∈ f.chowClassesLyingOver k (m + 1)) :
    c1 κ m a γ ∈ f.chowClassesLyingOver k m := by
  obtain ⟨β, hβ, rfl⟩ := Scheme.Hom.mem_chowClassesLyingOver_iff.mp hγ
  choose D hD using fun v : X ↦ Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι a)
  rw [c1_cycleClass, cyclesC1_eq_cycleClass κ fun v _ ↦ hD v]
  refine Scheme.Hom.mem_chowClassesLyingOver_iff.mpr ⟨_, ?_, rfl⟩
  rw [coe_cyclesCartierIntersection]
  exact cartierIntersection_mem_cyclesLyingOver D hβ

/-- **`c₁(L)^i ∩ -` preserves the classes lying over the points of dimension at most `k`**. -/
theorem c1Pow_mem_chowClassesLyingOver {f : X ⟶ Y} {k m : ℤ} (a : LineBundleClass X) (i : ℕ)
    {γ : ChowGroup X m} (hγ : γ ∈ f.chowClassesLyingOver k m) :
    c1Pow κ a i γ ∈ f.chowClassesLyingOver k (m - i) := by
  induction i with
  | zero =>
    rwa [c1Pow_zero, Scheme.Hom.congr_mem_chowClassesLyingOver_iff]
  | succ i ih =>
    rw [c1Pow_succ]
    exact c1_mem_chowClassesLyingOver κ a
      ((Scheme.Hom.congr_mem_chowClassesLyingOver_iff _).mpr ih)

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
  ChowGroup.properPushforward_eq_zero_of_mem_chowClassesLyingOver κ p (by omega)
    (ChowGroup.c1Pow_mem_chowClassesLyingOver κ a i
      (ChowGroup.flatPullback_mem_chowClassesLyingOver κ p e α))

end TauCeti.AlgebraicGeometry.Chow
