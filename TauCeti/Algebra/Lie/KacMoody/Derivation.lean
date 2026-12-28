/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Lie.KacMoody.Basic
import TauCeti.Algebra.Lie.Extension.Basic
import TauCeti.Algebra.Lie.KacMoody.Integrable
import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# Derivations of a Kac–Moody algebra into an integrable module

Let `𝔤` be the Kac–Moody algebra `TauCeti.KacMoody.PresentedLieAlgebra R` of a realization of a
generalized Cartan matrix over a field of characteristic zero. Let `M` be a `𝔤`-module on which
every `eᵢ` and `fᵢ` acts locally nilpotently. This file determines the Lie derivations `D : 𝔤 → M`
(1-cocycles of `𝔤` with values in `M`) from their values on the generators. Prescribed values extend
to a unique derivation as soon as they are compatible with the Chevalley relations. The Serre
relations impose no further condition.

The reason is that a derivation is a splitting of the semidirect product `𝔤 ⋉ M`. Prescribed values
satisfying the Chevalley relations lift the generators to `𝔤 ⋉ M`, and there a raising Serre element
is a vector of `M` killed by `fᵢ`, of weight `2 - aᵢⱼ > 0` for `hᵢ`. Since `eᵢ` acts locally
nilpotently on `M`, representation theory of `sl₂` makes this vector zero.

## Main results

* `TauCeti.KacMoody.existsUnique_lieDerivation`: existence and uniqueness of the derivation with
  prescribed values on the generators.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Cambridge University Press, 1990,
  §§3.2–3.3, for the vanishing of the Serre elements by `sl₂`-theory.
-/

open LieAlgebra LieModule LieModule.Cohomology

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]

variable (R M) in
/-- The semidirect product `𝔤 ⋉ M`, with `M` an abelian ideal. -/
private abbrev Semidirect : Type _ :=
  LieAlgebra.ofTwoCocycle (0 : twoCocycle K (PresentedLieAlgebra R) M)

/-- An element of the semidirect product. -/
private noncomputable abbrev pair (x : PresentedLieAlgebra R) (m : M) : Semidirect R M :=
  ofProd _ (x, m)

private theorem lie_pair (x y : PresentedLieAlgebra R) (m n : M) :
    ⁅pair x m, pair y n⁆ = pair ⁅x, y⁆ (⁅x, n⁆ - ⁅y, m⁆) := by
  simp [bracket_ofTwoCocycle]

private theorem smul_pair (c : K) (x : PresentedLieAlgebra R) (m : M) :
    c • pair x m = pair (c • x) (c • m) := by
  simp [← of_smul]

private theorem neg_pair (x : PresentedLieAlgebra R) (m : M) : -pair x m = pair (-x) (-m) := by
  simpa using smul_pair (-1 : K) x m

private theorem pair_eq_zero {m : M} (h : m = 0) : pair (0 : PresentedLieAlgebra R) m = 0 := by
  subst h
  exact of_zero _

private theorem exists_eq_pair {θ : Semidirect R M} (h : ofTwoCocycle.proj _ θ = 0) :
    ∃ s : M, θ = pair 0 s :=
  ⟨((ofProd _).symm θ).2, (ofProd _).symm.injective <| Prod.ext (by simpa using h) (by simp)⟩

/-- A Serre element built from lifts to `𝔤 ⋉ M` of generators of `𝔤` vanishes if it is killed by a
lift of `y ∈ 𝔤` and `M` has no nonzero vector killed by `y` on which `h` acts by `2 - aᵢⱼ`. -/
private theorem ad_pow_lie_pair_eq_zero {h y : PresentedLieAlgebra R} {m n : M}
    {x : I → PresentedLieAlgebra R} {X : I → M} {i j : I} (hdiag : A i i = 2) (hneg : A i j ≤ 0)
    (hw : ∀ k, ⁅pair h m, pair (x k) (X k)⁆ = (A i k : K) • pair (x k) (X k))
    (hx : (ad K _ (x i) ^ (-A i j).toNat) ⁅x i, x j⁆ = 0)
    (hy : ⁅pair y n, (ad K _ (pair (x i) (X i)) ^ (-A i j).toNat)
      ⁅pair (x i) (X i), pair (x j) (X j)⁆⁆ = 0)
    (hM : ∀ s : M, ⁅h, s⁆ = ((2 - A i j : ℤ) : K) • s → ⁅y, s⁆ = 0 → s = 0) :
    (ad K _ (pair (x i) (X i)) ^ (-A i j).toNat)
      ⁅pair (x i) (X i), pair (x j) (X j)⁆ = 0 := by
  have h1 : ⁅pair h m, ⁅pair (x i) (X i), pair (x j) (X j)⁆⁆ =
      ((A i i : K) + A i j) • ⁅pair (x i) (X i), pair (x j) (X j)⁆ := by
    rw [leibniz_lie, hw, hw, smul_lie, lie_smul, add_smul]
  have hc : (A i i : K) + A i j + ((-A i j).toNat : K) * A i i = ((2 - A i j : ℤ) : K) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), hdiag]
    push_cast
    ring
  have h2 : ⁅pair h m, (ad K _ (pair (x i) (X i)) ^ (-A i j).toNat)
      ⁅pair (x i) (X i), pair (x j) (X j)⁆⁆ = ((2 - A i j : ℤ) : K) •
        (ad K _ (pair (x i) (X i)) ^ (-A i j).toNat) ⁅pair (x i) (X i), pair (x j) (X j)⁆ := by
    rw [← hc, ad_eq_toEnd]
    exact lie_pow_toEnd_eq_smul h1 (hw i) (-A i j).toNat
  obtain ⟨s, hs⟩ := exists_eq_pair (θ := (ad K _ (pair (x i) (X i)) ^ (-A i j).toNat)
      ⁅pair (x i) (X i), pair (x j) (X j)⁆) (by
    rw [LieHom.map_ad_pow, LieHom.map_lie]
    simpa using hx)
  rw [hs] at h2 hy ⊢
  rw [lie_pair, lie_zero, zero_lie, sub_zero] at h2 hy
  rw [smul_pair, smul_zero] at h2
  exact pair_eq_zero (hM s (by simpa using congrArg (fun z => ((ofProd _).symm z).2) h2)
    (by simpa using congrArg (fun z => ((ofProd _).symm z).2) hy))

variable (R) in
/-- The lift of `H` to the semidirect product. -/
private noncomputable def cartanLift (φ : H →ₗ[K] M) : H →ₗ[K] Semidirect R M :=
  (ofProdLinearEquiv _).toLinearMap ∘ₗ (cartanElement R).prod φ

private theorem cartanLift_apply (φ : H →ₗ[K] M) (x : H) :
    cartanLift R φ x = pair (cartanElement R x) (φ x) := by
  simp [cartanLift]

/-- A lowest weight vector for the `i`-th `sl₂` in an integrable module does not have weight
`2 - aᵢⱼ > 0`. -/
private theorem eq_zero_of_lie_negativeGenerator_eq_zero [CharZero K] {i j : I} (hdiag : A i i = 2)
    (hneg : A i j ≤ 0) (hE : ∀ m : M, ∃ n : ℕ,
      (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ n) m = 0) (s : M)
    (h1 : ⁅cartanElement R (R.coroot i), s⁆ = ((2 - A i j : ℤ) : K) • s)
    (h2 : ⁅negativeGenerator R i, s⁆ = 0) : s = 0 := by
  by_contra h0
  obtain ⟨k, hk⟩ := hE s
  obtain ⟨n, hn⟩ := exists_nat_of_pow_positiveGenerator_eq_zero hdiag h0 h1 h2 hk
  have : (2 - A i j : ℤ) = -n := by exact_mod_cast hn
  omega

/-- A highest weight vector for the `i`-th `sl₂` in an integrable module does not have weight
`-(2 - aᵢⱼ) < 0`. -/
private theorem eq_zero_of_lie_positiveGenerator_eq_zero [CharZero K] {i j : I} (hdiag : A i i = 2)
    (hneg : A i j ≤ 0) (hF : ∀ m : M, ∃ n : ℕ,
      (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) m = 0) (s : M)
    (h1 : ⁅-cartanElement R (R.coroot i), s⁆ = ((2 - A i j : ℤ) : K) • s)
    (h2 : ⁅positiveGenerator R i, s⁆ = 0) : s = 0 := by
  by_contra h0
  obtain ⟨k, hk⟩ := hF s
  obtain ⟨n, hn⟩ := exists_nat_of_pow_negativeGenerator_eq_zero hdiag h0
    (μ := -((2 - A i j : ℤ) : K)) (by rw [neg_smul, ← h1, neg_lie, neg_neg]) h2 hk
  have : (-(2 - A i j) : ℤ) = n := by exact_mod_cast hn
  omega

variable [CharZero K] (hdiag : ∀ i, A i i = 2) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
  (hE : ∀ i (m : M), ∃ n : ℕ,
    (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ n) m = 0)
  (hF : ∀ i (m : M), ∃ n : ℕ,
    (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) m = 0)
  {φ : H →ₗ[K] M} {E F : I → M}
  (hφ : ∀ x y, ⁅cartanElement R x, φ y⁆ = ⁅cartanElement R y, φ x⁆)
  (hφE : ∀ x i, ⁅cartanElement R x, E i⁆ - ⁅positiveGenerator R i, φ x⁆ = R.root i x • E i)
  (hφF : ∀ x i, ⁅cartanElement R x, F i⁆ - ⁅negativeGenerator R i, φ x⁆ = -(R.root i x • F i))
  (hself : ∀ i, ⁅positiveGenerator R i, F i⁆ - ⁅negativeGenerator R i, E i⁆ = φ (R.coroot i))
  (hne : ∀ i j, i ≠ j → ⁅positiveGenerator R i, F j⁆ = ⁅negativeGenerator R j, E i⁆)

include hdiag hneg hE hF hφ hφE hφF hself hne in
/-- Compatible values on the generators lift them to the semidirect product. -/
private theorem satisfiesRelations_pair :
    SatisfiesRelations R (cartanLift R φ) (fun i => pair (positiveGenerator R i) (E i))
      (fun i => pair (negativeGenerator R i) (F i)) := by
  have hE1 (x : H) (j : I) : ⁅cartanLift R φ x, pair (positiveGenerator R j) (E j)⁆ =
      R.root j x • pair (positiveGenerator R j) (E j) := by
    rw [cartanLift_apply, lie_pair, hφE, lie_cartanElement_positiveGenerator, smul_pair]
  have hF1 (x : H) (j : I) : ⁅cartanLift R φ x, pair (negativeGenerator R j) (F j)⁆ =
      -(R.root j x • pair (negativeGenerator R j) (F j)) := by
    rw [cartanLift_apply, lie_pair, hφF, lie_cartanElement_negativeGenerator, smul_pair, neg_pair]
  have hs (i : I) : ⁅pair (positiveGenerator R i) (E i), pair (negativeGenerator R i) (F i)⁆ =
      cartanLift R φ (R.coroot i) := by
    rw [cartanLift_apply, lie_pair, hself, lie_positiveGenerator_negativeGenerator_self]
  have hn (i j : I) (hij : i ≠ j) :
      ⁅pair (positiveGenerator R i) (E i), pair (negativeGenerator R j) (F j)⁆ = 0 := by
    rw [lie_pair, hne i j hij, lie_positiveGenerator_negativeGenerator_of_ne R hij, sub_self,
      pair_eq_zero rfl]
  have hs' (i : I) : ⁅pair (negativeGenerator R i) (F i), pair (positiveGenerator R i) (E i)⁆ =
      (-cartanLift R φ) (R.coroot i) := by rw [← lie_skew, hs, LinearMap.neg_apply]
  have hn' (i j : I) (hij : i ≠ j) :
      ⁅pair (negativeGenerator R i) (F i), pair (positiveGenerator R j) (E j)⁆ = 0 := by
    rw [← lie_skew, hn j i hij.symm, neg_zero]
  refine ⟨fun x y => ?_, hE1, hF1, hs, hn, fun i j => ?_, fun i j => ?_⟩
  · rw [cartanLift_apply, cartanLift_apply, lie_pair, hφ, lie_cartanElement_cartanElement, sub_self,
      pair_eq_zero rfl]
  · obtain rfl | hij := eq_or_ne i j
    · simp
    refine ad_pow_lie_pair_eq_zero (hdiag i) (hneg i j hij)
      (fun k => by rw [← cartanLift_apply, hE1, R.root_coroot, Matrix.map_apply])
      (ad_pow_lie_positiveGenerator_positiveGenerator R i j)
      (lie_ad_pow_lie_eq_zero_same (R := R) (φ := cartanLift R φ)
        (E := fun k => pair (positiveGenerator R k) (E k))
        (F := fun k => pair (negativeGenerator R k) (F k))
        i j (hdiag i) (hneg i j hij) hE1 (hF1 _ _) (hs i) (hn j i hij.symm))
      (eq_zero_of_lie_negativeGenerator_eq_zero (hdiag i) (hneg i j hij) (hE i))
  · obtain rfl | hij := eq_or_ne i j
    · simp
    refine ad_pow_lie_pair_eq_zero (h := -cartanElement R (R.coroot i)) (m := -φ (R.coroot i))
      (hdiag i) (hneg i j hij)
      (fun k => by
        rw [← neg_pair, ← cartanLift_apply, neg_lie, hF1, R.root_coroot, Matrix.map_apply, neg_neg])
      (ad_pow_lie_negativeGenerator_negativeGenerator R i j)
      (lie_ad_pow_lie_eq_zero_same (R := R) (φ := -cartanLift R φ)
        (E := fun k => pair (negativeGenerator R k) (F k))
        (F := fun k => pair (positiveGenerator R k) (E k))
        i j (hdiag i) (hneg i j hij) (fun x k => by rw [LinearMap.neg_apply, neg_lie, hF1, neg_neg])
        (by rw [LinearMap.neg_apply, neg_lie, hE1]) (hs' i) (hn' j i hij.symm))
      (eq_zero_of_lie_positiveGenerator_eq_zero (hdiag i) (hneg i j hij) (hF i))

public section

include hdiag hneg hE hF hφ hφE hφF hself hne in
/-- **Derivations of a Kac–Moody algebra into an integrable module.** Let `M` be a module over the
Kac–Moody algebra of a generalized Cartan matrix over a field of characteristic zero. Suppose every
`eᵢ` and `fᵢ` acts locally nilpotently on `M`. Prescribed values on `H`, `eᵢ`, and `fᵢ` extend to a
unique Lie derivation into `M` if they satisfy the Leibniz rule on the Chevalley relations.
The Serre relations impose no further condition. -/
theorem existsUnique_lieDerivation :
    ∃! D : LieDerivation K (PresentedLieAlgebra R) M,
      (∀ x, D (cartanElement R x) = φ x) ∧ (∀ i, D (positiveGenerator R i) = E i) ∧
        ∀ i, D (negativeGenerator R i) = F i := by
  have h := satisfiesRelations_pair hdiag hneg hE hF hφ hφE hφF hself hne
  let g : PresentedLieAlgebra R →ₗ⁅K⁆ Semidirect R M := lift h
  have hg : (ofTwoCocycle.proj _).comp g = LieHom.id :=
    hom_ext (by simp [g, cartanLift_apply]) (by simp [g]) (by simp [g])
  have hg1 (x : PresentedLieAlgebra R) : ((ofProd _).symm (g x)).1 = x := by
    simpa using LieHom.congr_fun hg x
  let D : LieDerivation K (PresentedLieAlgebra R) M :=
    { toLinearMap := LinearMap.snd K _ _ ∘ₗ
        (ofProdLinearEquiv _).symm.toLinearMap ∘ₗ (g : _ →ₗ[K] Semidirect R M)
      leibniz' := fun x y => by simp [bracket_ofTwoCocycle, hg1] }
  have hD (x : PresentedLieAlgebra R) : D x = ((ofProd _).symm (g x)).2 := by simp [D]
  refine ⟨D, ⟨fun x => ?_, fun i => ?_, fun i => ?_⟩, fun D' hD' => ?_⟩
  · simp [hD, g, cartanLift_apply]
  · simp [hD, g]
  · simp [hD, g]
  · refine LieDerivation.ext_of_lieSpan_eq_top _ (lieSpan_generators_eq_top R) ?_
    rintro _ ((⟨x, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simp [hD, g, cartanLift_apply, hD'.1]
    · simp [hD, g, hD'.2.1]
    · simp [hD, g, hD'.2.2]

end

end TauCeti.KacMoody
