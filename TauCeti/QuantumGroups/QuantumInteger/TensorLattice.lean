/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Module
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.RepresentationTheory.Crystal.Basis.WordLattice
import TauCeti.Algebra.Group.Action.Basic
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.Span.GroupAction

/-!
# Words in divided powers on tensor products of lattices

Let `B` and `C` be algebras over a field `K`, with elements `xᵢ ∈ B` and `yᵢ, κᵢ ∈ C` such that `κᵢ`
and `yᵢ` commute up to `pᵢ²`. Then `xᵢ ⊗ κᵢ` and `1 ⊗ yᵢ` also commute up to `pᵢ²`, and the
`q`-binomial theorem gives the divided powers `Dᵢ^(n)` of `Dᵢ = xᵢ ⊗ κᵢ + 1 ⊗ yᵢ` for the parameter
`pᵢ` when `[n]!` is nonzero for `pᵢ`. Otherwise `Dᵢ^(n) = 0` and `yᵢ^(n) = 0` by convention. The
coproducts of the Chevalley generators of a quantized enveloping algebra have this form.

Let `V` be a `B`-module and `W` a `C`-module, and let `A` be a commutative ring with a map to `K`
whose image contains the `pᵢ`. Let `P ⊆ W` be the `A`-span of the words in the divided powers of the
`yᵢ` on a vector `w`, and suppose that every `κᵢ` acts on each of these words by a scalar from `A`.
Let `L ⊆ V` be an `A`-submodule stable under the divided powers of the `xᵢ`. Then the `A`-span
`L ⊗ P` of the vectors `v ⊗ z` with `v ∈ L` and `z ∈ P` is the `A`-span of the words in the divided
powers of the `Dᵢ` on the vectors `v ⊗ w` with `v ∈ L`, or only with `v` in a set that spans `L`.

The reason is that `Dᵢ^(n) (v ⊗ z) = v ⊗ yᵢ^(n) z + ∑_(a ≥ 1) cₐ xᵢ^(a) v ⊗ yᵢ^(n-a) z` with
`cₐ ∈ A` for a word `z`, also when `[n]! = 0`, with all `cₐ = 0`. So the vectors `v ⊗ yᵢ^(n) z` are
found by induction on `n`.

## Main results

* `TauCeti.exists_tensorPairAction_quantumDividedPower_tmul_eq_sum`: the expansion of
  `Dᵢ^(n) (v ⊗ z)` with coefficients in `A`.
* `TauCeti.map₂_mk_wordLattice_right_eq_iSup`: the description of `L ⊗ P`.
* `TauCeti.map₂_mk_wordLattice_left_eq_iSup`: the description of `P ⊗ L`, for
  `Dᵢ = yᵢ ⊗ 1 + κᵢ ⊗ xᵢ`.

## References

* H. Bao and W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  Lemmas 2.2 and 2.3.
-/

public section

open Finset Submodule TensorProduct TauCeti.BialgebraModule

namespace TauCeti

variable {ι K A B C V W : Type*} [Field K] [Semiring B] [Algebra K B] [Semiring C] [Algebra K C]

section Expansion

variable [CommSemiring A] [Algebra A K]
  [AddCommMonoid V] [Module K V] [Module B V] [IsScalarTower K B V] [Module A V]
  [IsScalarTower A K V]
  [AddCommMonoid W] [Module K W] [Module C W] [IsScalarTower K C W]

/-- Let `p` come from `A`, let `κ` and `y` commute up to `p²`, in one of the two orders, and let `κ`
act on all `y^(m) z` by scalars from `A`. Then `(x ⊗ κ + 1 ⊗ y)^(n) (v ⊗ z)` is the sum of the
`cₐ x^(a) v ⊗ y^(n-a) z` with `cₐ ∈ A` and `c₀ = 1`. The `cₐ` do not depend on `v`. -/
theorem exists_tensorPairAction_quantumDividedPower_tmul_eq_sum {p : K}
    (hp : p ∈ Set.range (algebraMap A K)) (x : B) {y κ : C}
    (hκy : κ * y = p ^ 2 • (y * κ) ∨ y * κ = p ^ 2 • (κ * y)) {z : W}
    (hκ : ∀ m, ∃ a : A, κ • quantumDividedPower p y m • z =
      algebraMap A K a • quantumDividedPower p y m • z) (n : ℕ) :
    ∃ c : ℕ → A, c 0 = 1 ∧ ∀ v : V,
      tensorPairAction K V W (quantumDividedPower p (x ⊗ₜ[K] κ + 1 ⊗ₜ y) n) (v ⊗ₜ z) =
        ∑ a ∈ range (n + 1), c a •
          ((quantumDividedPower p x a • v) ⊗ₜ[K] (quantumDividedPower p y (n - a) • z)) := by
  by_cases hn : quantumFactorial p n = 0
  · -- Both sides are zero: `y^(n) = 0` for the term with `a = 0`.
    refine ⟨Pi.single 0 1, Pi.single_eq_same .., fun v => ?_⟩
    rw [quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero hn, map_zero,
      LinearMap.zero_apply]
    refine (sum_eq_zero fun a _ => ?_).symm
    rcases eq_or_ne a 0 with rfl | ha
    · rw [Nat.sub_zero, quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero hn, zero_smul,
        tmul_zero, smul_zero]
    · rw [Pi.single_eq_of_ne ha, zero_smul]
  obtain ⟨r, rfl⟩ := hp
  choose e he using hκ
  have hx (a : ℕ) := quantumDividedPower_tmul_left (algebraMap A K r) x κ a
  have hy (m : ℕ) : quantumDividedPower (algebraMap A K r) ((1 : B) ⊗ₜ[K] y) m =
      1 ⊗ₜ quantumDividedPower (algebraMap A K r) y m := by
    rw [quantumDividedPower_tmul_right, one_pow]
  have hcoeff (a m j : ℕ) (t : V ⊗[K] W) :
      (r ^ (a * m) * e j ^ a) • t =
        algebraMap A K r ^ (a * m) • algebraMap A K (e j) ^ a • t := by
    rw [← algebraMap_smul K, map_mul, map_pow, map_pow, mul_smul]
  rcases hκy with h | h
  · refine ⟨fun a => r ^ (a * (n - a)) * e 0 ^ a, by simp, fun v => ?_⟩
    rw [add_comm (x ⊗ₜ[K] κ), quantumDividedPower_add (by simp [h]) hn, ← sum_range_reflect,
      map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun a ha => ?_
    have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hz : κ ^ a • z = algebraMap A K (e 0) ^ a • z :=
      pow_smul_eq_of_smul_eq (by simpa using he 0) a
    rw [Nat.add_sub_cancel, Nat.sub_sub_self han, hcoeff, mul_comm (n - a) a]
    simp [hx, hy, mul_smul, hz, smul_comm (quantumDividedPower _ _ _)]
  · refine ⟨fun a => r ^ (a * (n - a)) * e (n - a) ^ a, by simp, fun v => ?_⟩
    rw [quantumDividedPower_add (by simp [h]) hn, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [hcoeff]
    simp [hx, hy, mul_smul, pow_smul_eq_of_smul_eq (he (n - a)) a]

end Expansion

variable [CommRing A] [Algebra A K]
  [AddCommGroup V] [Module K V] [Module B V] [IsScalarTower K B V] [Module A V]
  [IsScalarTower A K V]
  [AddCommGroup W] [Module K W] [Module C W] [IsScalarTower K C W] [Module A W]
  [IsScalarTower A K W]
/-- The lattice `L ⊗ P`, for the span `P` of the words in the `Yₖ` on `w`, lies in an `A`-submodule
if the vectors `v ⊗ z` with `v ∈ L` and a word `z` do. -/
private theorem map₂_mk_wordLattice_le {J : Type*} {L : Submodule A V} {Y : J → Module.End K W}
    {w : W} {S : Submodule A (V ⊗[K] W)}
    (h : ∀ v ∈ L, ∀ l : List J, v ⊗ₜ[K] (l.map Y).prod w ∈ S) :
    map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ A A) L (wordLattice A Y w) ≤ S := by
  refine map₂_le.2 fun v hv z hz => ?_
  have hP : wordLattice A Y w ≤ S.comap ((TensorProduct.mk K V W v).restrictScalars A) :=
    wordLattice_le_iff.2 fun l => by
      simpa only [mem_comap, LinearMap.restrictScalars_apply, TensorProduct.mk_apply] using h v hv l
  simpa only [mem_comap, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
    LinearMap.restrictScalars₁₂_apply_apply] using hP hz

variable {p : ι → K} {x : ι → B} {y κ : ι → C} {s : Set V} {w : W}

section

variable (hp : ∀ i, p i ∈ Set.range (algebraMap A K))
  (hκy : ∀ i, κ i * y i = p i ^ 2 • (y i * κ i) ∨ y i * κ i = p i ^ 2 • (κ i * y i))
  (hs : ∀ i n, ∀ v ∈ s, quantumDividedPower (p i) (x i) n • v ∈ span A s)
  (hκ : ∀ (i : ι) (l : List (ι × ℕ)), ∃ a : A,
    κ i • (l.map fun k => Algebra.lsmul K K W (quantumDividedPower (p k.1) (y k.1) k.2)).prod w =
      algebraMap A K a •
        (l.map fun k => Algebra.lsmul K K W (quantumDividedPower (p k.1) (y k.1) k.2)).prod w)
include hp hκy hs hκ

/-- **Words on a tensor product of lattices.** For a ring `A` with a map to the field `K`, let `P`
be the `A`-span of the words in the divided powers of the `yᵢ`, for the parameters `pᵢ`, on a vector
`w`. Suppose that each `κᵢ` commutes with `yᵢ` up to `pᵢ²`, in one of the two orders, and acts on
each of these words by a scalar from `A`, and that the `pᵢ` come from `A`. Let the `A`-span `L` of a
set `s` be stable under the divided powers of the `xᵢ`. Then `L ⊗ P` is the `A`-span of the words in
the divided powers of the `xᵢ ⊗ κᵢ + 1 ⊗ yᵢ` on the vectors `v ⊗ w` with `v ∈ s`. -/
theorem map₂_mk_wordLattice_right_eq_iSup :
    map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ A A) (span A s) (wordLattice A
        (fun k : ι × ℕ => Algebra.lsmul K K W (quantumDividedPower (p k.1) (y k.1) k.2)) w) =
      ⨆ v ∈ s, wordLattice A (fun k : ι × ℕ => tensorPairAction K V W
        (quantumDividedPower (p k.1) (x k.1 ⊗ₜ[K] κ k.1 + 1 ⊗ₜ y k.1) k.2)) (v ⊗ₜ w) := by
  set Y := fun k : ι × ℕ => Algebra.lsmul K K W (quantumDividedPower (p k.1) (y k.1) k.2)
  set D := fun k : ι × ℕ => tensorPairAction K V W
    (quantumDividedPower (p k.1) (x k.1 ⊗ₜ[K] κ k.1 + 1 ⊗ₜ y k.1) k.2)
  have : SMulCommClass B A V := smulCommClass_of_isScalarTower K
  have hL (i : ι) (n : ℕ) : ∀ v ∈ span A s, quantumDividedPower (p i) (x i) n • v ∈ span A s :=
    fun _ => smul_mem_span_of_forall_smul_mem (hs i n)
  have hY (i : ι) (n : ℕ) (l : List (ι × ℕ)) : (((i, n) :: l).map Y).prod w =
      quantumDividedPower (p i) (y i) n • (l.map Y).prod w := by
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, Algebra.lsmul_apply]
  have hexp (i : ι) (l : List (ι × ℕ)) :=
    exists_tensorPairAction_quantumDividedPower_tmul_eq_sum (V := V) (hp i) (x i) (hκy i)
      (z := (l.map Y).prod w) fun m => by simpa only [hY] using hκ i ((i, m) :: l)
  set S := ⨆ v ∈ s, wordLattice A D (v ⊗ₜ[K] w)
  set T := map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ A A) (span A s) (wordLattice A Y w)
  have hS₀ {v : V} (hv : v ∈ s) : v ⊗ₜ[K] w ∈ S :=
    mem_iSup_of_mem v (mem_iSup_of_mem hv mem_wordLattice_self)
  have hT₀ {v : V} {z : W} (hv : v ∈ span A s) (hz : z ∈ wordLattice A Y w) : v ⊗ₜ[K] z ∈ T := by
    simpa only [LinearMap.restrictScalars₁₂_apply_apply, TensorProduct.mk_apply] using
      apply_mem_map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ A A) hv hz
  -- Both sides are stable under the `Dᵢ^(n)`.
  have hS (k : ι × ℕ) : S ≤ S.comap ((D k).restrictScalars A) := iSup₂_le fun v hv t ht => by
    rw [mem_comap, LinearMap.restrictScalars_apply]
    exact mem_iSup_of_mem v (mem_iSup_of_mem hv (apply_mem_wordLattice k ht))
  have hT (k : ι × ℕ) : T ≤ T.comap ((D k).restrictScalars A) := by
    obtain ⟨i, n⟩ := k
    refine map₂_mk_wordLattice_le fun v hv l => ?_
    obtain ⟨c, -, h⟩ := hexp i l n
    rw [mem_comap, LinearMap.restrictScalars_apply, h v]
    exact sum_mem fun a _ => smul_mem _ _ (hT₀ (hL i a v hv)
      (hY i (n - a) l ▸ list_prod_apply_mem_wordLattice _))
  refine le_antisymm (map₂_mk_wordLattice_le fun v hv l => ?_) (iSup₂_le fun v hv =>
    wordLattice_le (hT₀ (subset_span hv) mem_wordLattice_self) fun k t ht => by
      simpa only [mem_comap, LinearMap.restrictScalars_apply] using hT k ht)
  induction l generalizing v with
  | nil =>
    have h : span A s ≤ S.comap (((TensorProduct.mk K V W).flip w).restrictScalars A) :=
      span_le.2 fun v hv => by simpa using hS₀ hv
    simpa using h hv
  | cons k l ih =>
    obtain ⟨i, n⟩ := k
    induction n using Nat.strong_induction_on generalizing v with
    | _ n ihn =>
      obtain ⟨c, hc, h⟩ := hexp i l n
      have hmem := hS (i, n) (ih v hv)
      rw [mem_comap, LinearMap.restrictScalars_apply, h v, sum_range_succ'] at hmem
      simp only [hc, one_smul, quantumDividedPower_zero, Nat.sub_zero, ← hY] at hmem
      refine (add_mem_cancel_left (sum_mem fun a ha => S.smul_mem _ ?_)).1 hmem
      exact ihn (n - (a + 1)) (by have := mem_range.1 ha; omega) _ (hL i (a + 1) v hv)

/-- **Words on a tensor product of lattices, with the factors exchanged.** In the situation of
`TauCeti.map₂_mk_wordLattice_right_eq_iSup`, the lattice `P ⊗ L` is the `A`-span of the words in the
divided powers of the `yᵢ ⊗ 1 + κᵢ ⊗ xᵢ` on the vectors `w ⊗ v` with `v ∈ s`. -/
theorem map₂_mk_wordLattice_left_eq_iSup :
    map₂ ((TensorProduct.mk K W V).restrictScalars₁₂ A A) (wordLattice A
        (fun k : ι × ℕ => Algebra.lsmul K K W (quantumDividedPower (p k.1) (y k.1) k.2)) w)
        (span A s) =
      ⨆ v ∈ s, wordLattice A (fun k : ι × ℕ => tensorPairAction K W V
        (quantumDividedPower (p k.1) (y k.1 ⊗ₜ[K] 1 + κ k.1 ⊗ₜ x k.1) k.2)) (w ⊗ₜ v) := by
  have h := congrArg (map ((TensorProduct.comm K V W).toLinearMap.restrictScalars A))
    (map₂_mk_wordLattice_right_eq_iSup hp hκy hs hκ)
  rw [map_map₂, ← map₂_flip] at h
  refine (congrArg (Submodule.map₂ · _ _) (LinearMap.ext₂ fun _ _ => ?_)).trans (h.trans ?_)
  · simp
  · refine (map_iSup_wordLattice (F' := fun k => tensorPairAction K W V
      (quantumDividedPower (p k.1) (y k.1 ⊗ₜ[K] 1 + κ k.1 ⊗ₜ x k.1) k.2)) _ (fun k t => ?_) s
        _).trans (by simp only [LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul])
    rw [LinearEquiv.coe_toLinearMap, comm_tensorPairAction,
      ← Algebra.TensorProduct.comm_toLinearEquiv, AlgEquiv.toLinearEquiv_apply]
    simp [map_quantumDividedPower, add_comm (κ k.1 ⊗ₜ[K] x k.1)]

end

end TauCeti
