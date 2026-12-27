/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.Module.Presentation.Quadratic

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.End.SquareZero
import TauCeti.LinearAlgebra.Submodule.Fin
import TauCeti.RingTheory.Valuation.ValuationRing.Free

/-!
# Finitely presented modules over a valuation ring

Over a valuation ring `V`, every finitely generated submodule `N` of `V^n` is carried by an
automorphism of `V^n` onto a diagonal submodule `∏ i, (x i)` (the stacked bases theorem), so every
finitely presented `V`-module is a finite product of cyclic modules `V ⧸ (x i)`; it is torsion
exactly when all the `x i` are nonzero. No noetherian or discreteness hypothesis is needed, so
this applies to the ring of integers `O_C` of a complete algebraically closed nonarchimedean field,
where finitely generated ideals are principal although `O_C` is not noetherian.

The proof diagonalizes one row and column at a time. The coordinates of the elements of `N`
generate finitely generated ideals of `V`, which are principal and totally ordered, so there is a
pivot: an element `k₀ ∈ N` and a coordinate `j₀` with `a = k₀ j₀` dividing every coordinate of
every element of `N`. Writing `k₀ = a • u` with `u j₀ = 1`, a transvection followed by a
transposition of coordinates moves `u` to the first basis vector, and then `N` splits as
`(a) × N₂` with `N₂` a finitely generated submodule of `V^(n-1)`.

A finitely presented torsion module is moreover quadratically presented, by a direct argument:
for a surjection `π : V^n → M`, the kernel of `π` is finitely generated and torsion-free, hence flat
and free over the local Bézout domain `V`, and of rank `n` because `M` has rank zero.

## Main results

* `TauCeti.IsQuadraticallyPresented.of_isTorsion`: a finitely presented torsion `V`-module is
  quadratically presented.
* `Submodule.exists_linearEquiv_map_eq_pi_span_singleton`: a finitely generated submodule of
  `V^n` is diagonal after an automorphism of `V^n`.
* `TauCeti.exists_linearEquiv_pi_quotient_span_singleton`: a finitely presented `V`-module is
  isomorphic to `∏ i : Fin n, V ⧸ (x i)`.
* `TauCeti.exists_linearEquiv_pi_quotient_span_singleton_of_isTorsion`: a finitely presented
  torsion `V`-module is isomorphic to `∏ i : Fin n, V ⧸ (x i)` with all `x i ≠ 0`.
* `TauCeti.exists_reflTransGen_submodule_eq`: in a family of submodules `⊇ 𝔪 M` of a finitely
  presented module `M`, no two of them strictly comparable, which is closed under moves by
  square-zero endomorphisms, any two members are linked by chains of moves to members which are
  equal as submodules.

## References

* R. B. Warfield, Jr., *Decomposability of finitely presented modules*, Proc. Amer. Math. Soc.
  25 (1970), 167–172.
* [Stacks Project, Tag 0539](https://stacks.math.columbia.edu/tag/0539): torsion-free modules over
  valuation rings are flat.
-/

public section

open Module LinearMap Submodule

namespace TauCeti

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]

/-- A pivot of a finitely generated submodule `N` of `V^(n+1)`: an element `k₀ ∈ N` and a
coordinate `j₀` such that `k₀ j₀` divides every coordinate of every element of `N`. -/
private theorem exists_pivot {n : ℕ} {N : Submodule V (Fin (n + 1) → V)} (hN : N.FG) :
    ∃ j₀, ∃ k₀ ∈ N, ∀ k ∈ N, ∀ j, k₀ j₀ ∣ k j := by
  classical
  -- The ideals of `j`-th coordinates are totally ordered; take a largest one.
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ N.map (proj j : (Fin (n + 1) → V) →ₗ[V] V)) Finset.univ_nonempty
  obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG _ (hN.map (proj j₀))).principal
  obtain ⟨k₀, hk₀, rfl⟩ : a ∈ N.map (proj j₀) := ha ▸ mem_span_singleton_self a
  refine ⟨j₀, k₀, hk₀, fun k hk j ↦ ?_⟩
  have hkj := hj₀ j (Finset.mem_univ j) (mem_map_of_mem (f := proj j) hk)
  rw [ha] at hkj
  obtain ⟨c, hc⟩ := mem_span_singleton.1 hkj
  exact ⟨c, by simpa [mul_comm] using hc.symm⟩

omit [ValuationRing V] in
/-- Moving a pivot to the first coordinate: if `a = k₀ j₀ ≠ 0` divides every coordinate of every
element of `N`, an automorphism of `V^(n+1)` sends `k₀` to `a` times the first basis vector and
keeps the coordinates of the elements of `N` divisible by `a`. -/
private theorem exists_linearEquiv_pivot {n : ℕ} {N : Submodule V (Fin (n + 1) → V)}
    {j₀ : Fin (n + 1)} {k₀ : Fin (n + 1) → V} (ha : k₀ j₀ ≠ 0) (hdvd : ∀ k ∈ N, ∀ j, k₀ j₀ ∣ k j)
    (hk₀ : k₀ ∈ N) :
    ∃ Φ : (Fin (n + 1) → V) ≃ₗ[V] (Fin (n + 1) → V), Pi.single 0 (k₀ j₀) ∈ N.map Φ.toLinearMap ∧
      ∀ k ∈ N.map Φ.toLinearMap, k₀ j₀ ∣ k 0 := by
  classical
  -- Write `k₀ = k₀ j₀ • u`; then `u j₀ = 1`.
  choose u hu using hdvd k₀ hk₀
  have hu₀ : u j₀ = 1 := mul_left_cancel₀ ha (by rw [mul_one, ← hu])
  -- The transvection `y ↦ y + y j₀ • (e_{j₀} - u)` sends `u` to `e_{j₀}`.
  let T : (Fin (n + 1) → V) ≃ₗ[V] (Fin (n + 1) → V) :=
    ((proj j₀).smulRight (Pi.single j₀ 1 - u)).idAddEquiv (by ext; simp [hu₀])
  have hT (y : Fin (n + 1) → V) (j) :
      T y j = y j + y j₀ * ((Pi.single j₀ (1 : V) : Fin (n + 1) → V) j - u j) := by
    simp [T]
  -- The transposition of the coordinates `0` and `j₀` then moves `e_{j₀}` to `e_0`.
  let P : (Fin (n + 1) → V) ≃ₗ[V] (Fin (n + 1) → V) :=
    LinearEquiv.funCongrLeft V V (Equiv.swap j₀ 0)
  refine ⟨T.trans P, ⟨k₀, hk₀, ?_⟩, ?_⟩
  · ext j
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, P,
        LinearEquiv.funCongrLeft_apply,
      funLeft_apply, hT]
    rw [hu (Equiv.swap j₀ 0 j)]
    by_cases hj : j = 0
    · subst hj
      simp [hu₀]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (by simpa [Equiv.swap_apply_eq_iff] using hj)]
      ring
  · rintro _ ⟨k, hk, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, P,
        LinearEquiv.funCongrLeft_apply,
      funLeft_apply, hT]
    exact dvd_add (hdvd k hk _) (dvd_mul_of_dvd_left (hdvd k hk j₀) _)

/-- **Stacked bases over a valuation ring.** A finitely generated submodule `N` of `V^n` over a
valuation ring `V` is carried by an automorphism of `V^n` onto the diagonal submodule
`∏ i, (x i)`. -/
theorem _root_.Submodule.exists_linearEquiv_map_eq_pi_span_singleton {n : ℕ}
    (N : Submodule V (Fin n → V)) (hN : N.FG) :
    ∃ (E : (Fin n → V) ≃ₗ[V] (Fin n → V)) (x : Fin n → V),
      N.map E.toLinearMap = Submodule.pi Set.univ fun i ↦ Ideal.span {x i} := by
  induction n with
  | zero => exact ⟨.refl V _, 0, by ext y; simp [Subsingleton.elim y 0]⟩
  | succ n ih =>
    classical
    obtain ⟨j₀, k₀, hk₀, hdvd⟩ := exists_pivot hN
    by_cases ha : k₀ j₀ = 0
    · -- Then every coordinate of every element of `N` vanishes, so `N = 0`.
      refine ⟨.refl V _, 0, ?_⟩
      have hN0 : N = ⊥ := eq_bot_iff.2 fun k hk ↦ (mem_bot V).2 <| funext fun j ↦
        zero_dvd_iff.1 (ha ▸ hdvd k hk j)
      rw [hN0, Submodule.map_bot]
      ext y
      simp only [mem_bot, Submodule.mem_pi, Set.mem_univ, true_implies, Pi.zero_apply,
        Ideal.span_singleton_eq_bot.2 rfl]
      exact funext_iff
    obtain ⟨Φ, hΦ, hΦdvd⟩ := exists_linearEquiv_pivot ha hdvd hk₀
    set N₁ := N.map Φ.toLinearMap
    obtain ⟨E₂, y, hE₂⟩ := ih (N₁.map (funLeft V V Fin.succ)) ((hN.map _).map _)
    -- Apply `E₂` to the tail of a vector, keeping its first coordinate.
    let E₃ : (Fin (n + 1) → V) ≃ₗ[V] (Fin (n + 1) → V) :=
      ((Fin.consLinearEquiv V fun _ ↦ V).symm.trans ((LinearEquiv.refl V V).prodCongr E₂)).trans
        (Fin.consLinearEquiv V fun _ ↦ V)
    refine ⟨Φ.trans E₃, Fin.cons (k₀ j₀) y, ?_⟩
    ext z
    rw [LinearEquiv.coe_trans, Submodule.map_comp, mem_map_equiv,
      mem_iff_dvd_apply_zero_and_funLeft_succ_mem_map hΦ hΦdvd, mem_pi, Fin.forall_fin_succ]
    simp only [Set.mem_univ, true_implies, Fin.cons_zero, Fin.cons_succ, Ideal.mem_span_singleton]
    refine and_congr (by simp [E₃]) ?_
    have hz : funLeft V V Fin.succ (E₃.symm z) = E₂.symm (funLeft V V Fin.succ z) := by
      have ht : Fin.tail z = funLeft V V Fin.succ z := by
        ext i
        rw [funLeft_apply, Fin.tail_def]
      ext i
      simp [E₃, funLeft_apply, ht]
    rw [hz, ← mem_map_equiv, hE₂]
    simp [mem_pi, Ideal.mem_span_singleton, funLeft_apply]

variable {M : Type*} [AddCommGroup M] [Module V M]

/-- **Finitely presented torsion modules over a valuation ring are quadratically presented**: such
a module is the cokernel of a square matrix. -/
theorem IsQuadraticallyPresented.of_isTorsion [Module.FinitePresentation V M]
    (hM : Module.IsTorsion V M) : IsQuadraticallyPresented V M := by
  -- For a surjection `π : V^n → M`, the kernel of `π` is finitely generated and torsion-free,
  -- hence free over the local Bézout domain `V`, of rank `n` since `M` has rank zero.
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' V M
  have : Module.Finite V (ker π) := .of_fg (Module.FinitePresentation.fg_ker π hπ)
  have : Module.Free V (ker π) := Module.free_of_finite_of_isTorsionFree_of_valuationRing
  have hrank : finrank V (ker π) = n := by
    -- The quotient `V^n ⧸ ker π ≃ M` is torsion, so it has rank zero.
    have hQ : Module.IsTorsion V ((Fin n → V) ⧸ ker π) :=
      hM.of_surjective (f := (π.quotKerEquivOfSurjective hπ).symm.toLinearMap)
        (π.quotKerEquivOfSurjective hπ).symm.surjective
    have h := rank_quotient_add_rank_of_isDomain (ker π)
    rw [Module.rank_eq_zero_iff_isTorsion.2 hQ, zero_add, rank_fin_fun] at h
    exact finrank_eq_of_rank_eq h
  exact of_exact (Module.finBasisOfFinrankEq V (ker π) hrank) (Pi.basisFun V (Fin n))
    (exact_subtype_ker_map π) hπ

/-- **Finitely presented modules over a valuation ring are products of cyclic modules**
(Warfield). A finitely presented module `M` over a valuation ring `V` is isomorphic to
`∏ i : Fin n, V ⧸ (x i)` for some `x : Fin n → V`. -/
theorem exists_linearEquiv_pi_quotient_span_singleton [Module.FinitePresentation V M] :
    ∃ (n : ℕ) (x : Fin n → V), Nonempty (M ≃ₗ[V] ((i : Fin n) → V ⧸ Ideal.span {x i})) := by
  classical
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' V M
  obtain ⟨E, x, hE⟩ := (ker π).exists_linearEquiv_map_eq_pi_span_singleton
    (Module.FinitePresentation.fg_ker π hπ)
  exact ⟨n, x, ⟨(π.quotKerEquivOfSurjective hπ).symm.trans <|
    (Submodule.Quotient.equiv _ _ E hE).trans (quotientPi _)⟩⟩

/-- A finitely presented torsion module `M` over a valuation ring `V` is isomorphic to
`∏ i : Fin n, V ⧸ (x i)` for some `x : Fin n → V` with all `x i ≠ 0`. -/
theorem exists_linearEquiv_pi_quotient_span_singleton_of_isTorsion [Module.FinitePresentation V M]
    (hM : Module.IsTorsion V M) : ∃ (n : ℕ) (x : Fin n → V), (∀ i, x i ≠ 0) ∧
      Nonempty (M ≃ₗ[V] ((i : Fin n) → V ⧸ Ideal.span {x i})) := by
  classical
  obtain ⟨n, x, ⟨e⟩⟩ := exists_linearEquiv_pi_quotient_span_singleton (V := V) (M := M)
  refine ⟨n, x, fun i hi ↦ ?_, ⟨e⟩⟩
  -- The class of `1` in the factor `V ⧸ (x i) = V ⧸ 0` is not torsion.
  obtain ⟨⟨a, ha⟩, h⟩ :=
    hM (x := e.symm (Pi.single i (Submodule.Quotient.mk (1 : V) : V ⧸ Ideal.span {x i})))
  rw [Submonoid.mk_smul, ← map_smul, LinearEquiv.map_eq_zero_iff] at h
  have h' : x i ∣ a := by
    simpa [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using
      congr_fun h i
  exact nonZeroDivisors.ne_zero ha (zero_dvd_iff.1 (hi ▸ h'))

/-! ### Submodules moved by square-zero endomorphisms -/

/-- Generators `e 0, e 1, …` of a finitely presented module `M` over a valuation ring, of
decreasing annihilators, with their coordinates: every `m : M` is `∑ i, y i • e i`, and if the
coefficient of `e l` in some expression of `m` is a unit, then `m` can be moved to any earlier
generator `e j` by a square-zero endomorphism that kills the generators before `e l`. -/
private theorem exists_generators [Module.FinitePresentation V M] :
    ∃ (n : ℕ) (e : Fin n → M) (coord : M → Fin n → V), (∀ m, m = ∑ i, coord m i • e i) ∧
      ∀ m, ∀ j l, j < l → IsUnit (coord m l) →
        ∃ φ : M →ₗ[V] M, φ ∘ₗ φ = 0 ∧ (∀ i < l, φ (e i) = 0) ∧ φ m = e j := by
  classical
  obtain ⟨n, x, ⟨E⟩⟩ := exists_linearEquiv_pi_quotient_span_singleton (V := V) (M := M)
  -- Order the factors `V ⧸ (x i)` so that the ideals `(x i)` decrease.
  let σ := Tuple.sort fun i ↦ OrderDual.toDual (Ideal.span {x i})
  have hσ {i j : Fin n} (h : i ≤ j) : Ideal.span {x (σ j)} ≤ Ideal.span {x (σ i)} :=
    Tuple.monotone_sort (fun i ↦ OrderDual.toDual (Ideal.span {x i})) h
  choose coord hcoord using fun (m : M) (i : Fin n) ↦ Ideal.Quotient.mk_surjective (E m (σ i))
  refine ⟨n, fun i ↦ E.symm (Pi.single (σ i) 1), coord, fun m ↦ E.injective ?_,
    fun m j l hjl hu ↦ ?_⟩
  · rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    ext k
    obtain ⟨k, rfl⟩ := σ.surjective k
    rw [← hcoord, Finset.sum_apply, Finset.sum_eq_single k _ (by simp)]
    · simp [Algebra.smul_def]
    · intro b _ hb
      simp [Pi.single_eq_of_ne (σ.injective.ne hb.symm)]
  · obtain ⟨u, hu⟩ := hu
    -- Project to the `l`-th factor, divide by `u`, and map to the `j`-th factor.
    refine ⟨E.symm.toLinearMap ∘ₗ LinearMap.single V _ (σ j) ∘ₗ
      (((u⁻¹ : Vˣ) : V) • (Ideal.Quotient.factorₐ V (hσ hjl.le)).toLinearMap) ∘ₗ
        LinearMap.proj (σ l) ∘ₗ E.toLinearMap, ?_, fun i hi ↦ ?_, ?_⟩
    · ext m
      simp [Pi.single_eq_of_ne (σ.injective.ne hjl.ne')]
    · simp [Pi.single_eq_of_ne (σ.injective.ne hi.ne')]
    · simp [← hcoord, ← hu, Algebra.smul_def, ← map_mul]

open IsLocalRing in
/-- **Moving submodules by square-zero endomorphisms.** A finitely presented module `M` over a
valuation ring `V` has generators `e 0, e 1, …` such that for a submodule `L ⊇ 𝔪 M` which contains
the `e i` with `i < j` but not `e j`, either `L` is the smallest submodule containing `𝔪 M` and the
`e i` with `i < j`, or some square-zero endomorphism of `M` kills these `e i` and sends an element
of `L` to `e j`. -/
private theorem exists_generators_le_or_exists_apply_eq [Module.FinitePresentation V M] :
    ∃ (n : ℕ) (e : Fin n → M), span V (Set.range e) = ⊤ ∧
      ∀ (L : Submodule V M) (j : Fin n), maximalIdeal V • ⊤ ≤ L → (∀ i < j, e i ∈ L) → e j ∉ L →
        (∀ L' : Submodule V M, maximalIdeal V • ⊤ ≤ L' → (∀ i < j, e i ∈ L') → L ≤ L') ∨
        ∃ φ : M →ₗ[V] M, φ ∘ₗ φ = 0 ∧ (∀ i < j, φ (e i) = 0) ∧ ∃ w ∈ L, φ w = e j := by
  classical
  obtain ⟨n, e, coord, hcoord, hφ⟩ := exists_generators (V := V) (M := M)
  refine ⟨n, e, top_le_iff.1 fun m _ ↦ ?_, fun L j hL hlt hj ↦ ?_⟩
  · rw [hcoord m]
    exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩)
  by_cases hw : ∃ w ∈ L, ∃ l > j, IsUnit (coord w l)
  · obtain ⟨w, hw, l, hl, hu⟩ := hw
    obtain ⟨φ, hφ, hφ', hφw⟩ := hφ w j l hl hu
    exact .inr ⟨φ, hφ, fun i hi ↦ hφ' i (hi.trans hl), w, hw, hφw⟩
  push Not at hw
  refine .inl fun L' hL' hlt' m hm ↦ ?_
  -- The coordinates of `m` after `j` lie in the maximal ideal, and hence so does the `j`-th one.
  have hmem {i} (hi : coord m i ∈ maximalIdeal V) :
      coord m i • e i ∈ (maximalIdeal V • ⊤ : Submodule V M) :=
    smul_mem_smul hi trivial
  have hjj : coord m j ∈ maximalIdeal V := fun hu ↦ hj <| (L.smul_mem_iff_of_isUnit hu).1 <| by
    have := hcoord m
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← sub_eq_iff_eq_add] at this
    rw [← this]
    refine L.sub_mem hm (sum_mem fun i hi ↦ ?_)
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
    · exact L.smul_mem _ (hlt i h)
    · exact hL (hmem (hw m hm i h))
  rw [hcoord m]
  refine sum_mem fun i _ ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · exact L'.smul_mem _ (hlt' i h)
  · exact hL' (hmem hjj)
  · exact hL' (hmem (hw m hm i h))

open IsLocalRing in
/-- **Linking submodules by square-zero endomorphisms.** Let `M` be a finitely presented module over
a valuation ring `V`, and let `s x ⊇ 𝔪 M` be submodules of `M` indexed by a type `X`, no two of them
strictly comparable. Let `r` be a relation on `X` such that for every `x` and every square-zero
endomorphism `φ` of `M`, there is `y` with `r x y`, `φ (s x) ⊆ s y` and `s x ∩ ker φ ⊆ s y`. Then
from any `x` and `y` chains of `r` lead to elements `x'` and `y'` with `s x' = s y'`.

For the subspaces of a fixed dimension of a vector space, the hypothesis holds for `s y` the limit
of `(1 + t φ) (s x)` as `t → ∞`. -/
theorem exists_reflTransGen_submodule_eq [Module.FinitePresentation V M] {X : Type*}
    {r : X → X → Prop} (s : X → Submodule V M) (hs : ∀ x, maximalIdeal V • ⊤ ≤ s x)
    (hs' : ∀ x y, s x ≤ s y → s x = s y)
    (H : ∀ φ : M →ₗ[V] M, φ ∘ₗ φ = 0 → ∀ x, ∃ y, r x y ∧
      ∀ w ∈ s x, φ w ∈ s y ∧ (φ w = 0 → w ∈ s y)) (x y : X) :
    ∃ x' y', Relation.ReflTransGen r x x' ∧ Relation.ReflTransGen r y y' ∧ s x' = s y' := by
  obtain ⟨n, e, he, h⟩ := exists_generators_le_or_exists_apply_eq (V := V) (M := M)
  by_contra! hne
  -- If `s x` and `s y` are different and contain `e i` for `i < j`, then a chain leads from
  -- `x` to some `x'` for which `s x'` also contains `e j`.
  have move (j : Fin n) (x y) (hxy : s x ≠ s y) (hx : ∀ i < j, e i ∈ s x)
      (hy : ∀ i < j, e i ∈ s y) : ∃ x', Relation.ReflTransGen r x x' ∧ ∀ i ≤ j, e i ∈ s x' := by
    by_cases hj : e j ∈ s x
    · exact ⟨x, .refl, fun i hi ↦ hi.eq_or_lt.elim (· ▸ hj) (hx i)⟩
    obtain h | ⟨φ, hφ, hφ', w, hw, hwj⟩ := h (s x) j (hs x) hx hj
    · exact (hxy (hs' _ _ (h _ (hs y) hy))).elim
    · obtain ⟨x', hx', H⟩ := H φ hφ x
      exact ⟨x', .single hx', fun i hi ↦ hi.eq_or_lt.elim (fun h ↦ h ▸ hwj ▸ (H w hw).1)
        fun hi ↦ (H _ (hx i hi)).2 (hφ' i hi)⟩
  have key (m : ℕ) : ∃ x' y', Relation.ReflTransGen r x x' ∧ Relation.ReflTransGen r y y' ∧
      ∀ i : Fin n, i < m → e i ∈ s x' ∧ e i ∈ s y' := by
    induction m with
    | zero => exact ⟨x, y, .refl, .refl, by simp⟩
    | succ m ih =>
      obtain ⟨x', y', hx, hy, hxy⟩ := ih
      by_cases hm : m < n
      · obtain ⟨x'', hx', hx''⟩ := move ⟨m, hm⟩ x' y' (hne _ _ hx hy) (fun i hi ↦ (hxy i hi).1)
          fun i hi ↦ (hxy i hi).2
        obtain ⟨y'', hy', hy''⟩ := move ⟨m, hm⟩ y' x' (hne _ _ hx hy).symm
          (fun i hi ↦ (hxy i hi).2) fun i hi ↦ (hxy i hi).1
        exact ⟨x'', y'', hx.trans hx', hy.trans hy', fun i hi ↦
          ⟨hx'' i (Nat.le_of_lt_succ hi), hy'' i (Nat.le_of_lt_succ hi)⟩⟩
      · exact ⟨x', y', hx, hy, fun i _ ↦ hxy i (by omega)⟩
  -- At the end both submodules contain all generators, so they are equal.
  obtain ⟨x', y', hx, hy, hxy⟩ := key n
  have top (z) (hz : ∀ i, e i ∈ s z) : s z = ⊤ :=
    top_le_iff.1 (he ▸ span_le.2 (Set.range_subset_iff.2 hz))
  exact hne x' y' hx hy
    ((top x' fun i ↦ (hxy i i.isLt).1).trans (top y' fun i ↦ (hxy i i.isLt).2).symm)

end TauCeti
