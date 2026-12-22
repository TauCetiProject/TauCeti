/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
import TauCeti.Algebra.Module.DiscreteValuationRing.Basic
import TauCeti.Combinatorics.Hall.Threshold
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Length

/-!
# Module lemmas for the self-dual induction over a discrete valuation ring

Let `R` be a discrete valuation ring with maximal ideal `𝔪`. In the self-dual Kolyvagin-system
bound of Castella, Grossi, Lee and Skinner, the Selmer modules at two adjacent vertices of the
Kolyvagin-system graph are compared through a common submodule `X` sitting in two exact sequences
of modules of finite length

  `0 → X → R ⧸ 𝔪 ^ k × M → R ⧸ 𝔪 ^ (k - a) × R ⧸ 𝔪 ^ b → 0`,
  `0 → X → R ⧸ 𝔪 ^ k × M' → R ⧸ 𝔪 ^ a' × R ⧸ 𝔪 ^ (k - b') → 0`,

where `M ≃ N × N` and `M' ≃ N' × N'` are doubled modules. Let `e` be a bound for the exponent of
`M`, that is `𝔪 ^ e M = 0`, and suppose that `e + a < k`. This file proves the comparisons of
`M` and `M'` that drive the induction:

* (i) the numbers of generators `s` of `N` and `s'` of `N'` satisfy `s ≤ s' + 1` (and so, by
  symmetry, `|s - s'| ≤ 1`);
* (ii) `b ≤ e`;
* (iii) `𝔪 ^ (e + a)` kills `X`;
* (iv) for every decomposition `M ≃ ∏ i, R ⧸ 𝔪 ^ d i`, there is an index `i₀` such that the
  product of the other factors embeds in `X`;
* (v) if `𝔪 ^ e'` kills `X`, then `X` embeds in `R ⧸ 𝔪 ^ e' × M'`;
* (vi) the sorted elementary divisors satisfy `d_{i + 2}(M) ≤ d_i(M')`.

Only (i) uses the second sequence beyond the embedding `X → R ⧸ 𝔪 ^ k × M'`, and only (i) uses
the doubling. The proofs count generators: by
`TauCeti.IsDiscreteValuationRing.exists_injective_iff_forall_spanFinrank_le`, a module of finite
length embeds in another exactly when each `𝔪 ^ j` of it needs at most as many generators, and a
quotient of a module of finite length embeds in it
(`TauCeti.IsDiscreteValuationRing.exists_injective_of_surjective`); this replaces the Pontryagin
self-duality used in the source.

The key point is that the image `c` of `(1, 0)` in `R ⧸ 𝔪 ^ (k - a) × R ⧸ 𝔪 ^ b` has annihilator
inside `𝔪 ^ (k - a)`: the image of `M` is killed by `𝔪 ^ e` with `e < k - a`, so `c` must account
for the factor `R ⧸ 𝔪 ^ (k - a)`.

## Main results

* `TauCeti.IsDiscreteValuationRing.spanFinrank_le_spanFinrank_add_one_of_exact`: (i).
* `TauCeti.IsDiscreteValuationRing.le_of_surjective_prod_quotient_pow`: (ii).
* `TauCeti.IsDiscreteValuationRing.pow_add_le_annihilator_of_exact`: (iii).
* `TauCeti.IsDiscreteValuationRing.exists_injective_pi_ne_of_exact`: (iv).
* `TauCeti.IsDiscreteValuationRing.exists_injective_quotient_pow_prod_of_injective`: (v).
* `TauCeti.IsDiscreteValuationRing.spanFinrank_pow_maximalIdeal_smul_top_le_add_two_of_exact` and
  `TauCeti.IsDiscreteValuationRing.exists_lt_and_le_of_exact`: (vi), as a count of generators and
  for sorted elementary divisors.

## References

* F. Castella, G. Grossi, J. Lee, C. Skinner, *On the anticyclotomic Iwasawa theory of rational
  elliptic curves at Eisenstein primes*, Invent. Math. 227 (2022), arXiv:2008.02571v2, §3.3.2,
  (3.11)–(3.13), Lemma 3.3.10 and Proposition 3.3.11.
-/

public section

namespace TauCeti.IsDiscreteValuationRing

open Finset IsLocalRing _root_.Module _root_.Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X M : Type*} [AddCommGroup X] [Module R X] [AddCommGroup M] [Module R M]

/-! ### The image of `(1, 0)` -/

variable {B : Type*} [AddCommGroup B] [Module R B] {k : ℕ}

/-- Every element of `R ⧸ 𝔪 ^ k × M` is `ρ • (1, 0) + (0, m)`, so its image under a linear map
`g` is `ρ • g (1, 0) + g (0, m)`. -/
private theorem exists_map_eq_smul_add (g : (R ⧸ maximalIdeal R ^ k) × M →ₗ[R] B)
    (x : (R ⧸ maximalIdeal R ^ k) × M) : ∃ ρ : R, g x = ρ • g (1, 0) + g (0, x.2) := by
  obtain ⟨ρ, hρ⟩ := Ideal.Quotient.mk_surjective x.1
  refine ⟨ρ, ?_⟩
  rw [← map_smul, ← map_add]
  congr 1
  ext
  · simp [← hρ, Algebra.smul_def]
  · simp

variable {a b e : ℕ}
  {g : (R ⧸ maximalIdeal R ^ k) × M →ₗ[R] (R ⧸ maximalIdeal R ^ (k - a)) × (R ⧸ maximalIdeal R ^ b)}

/-- The image `c` of `(1, 0)` satisfies `ϖ ^ (k - a - 1) c ≠ 0`: it must account for the factor
`R ⧸ 𝔪 ^ (k - a)`, as the image of `M` is killed by `𝔪 ^ e` with `e < k - a`. -/
private theorem pow_smul_map_ne_zero {ϖ : R} (hϖ : Irreducible ϖ) (hg : Function.Surjective g)
    (hM : maximalIdeal R ^ e ≤ Module.annihilator R M) (hk : e + a < k) :
    ϖ ^ (k - a - 1) • g (1, 0) ≠ 0 := by
  have hϖm : ϖ ∈ maximalIdeal R := (mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  obtain ⟨x, hx⟩ := hg (1, 0)
  obtain ⟨ρ, hρ⟩ := exists_map_eq_smul_add g x
  have hm : ϖ ^ (k - a - 1) • x.2 = 0 := Module.mem_annihilator.1
    (hM (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hϖm _))) x.2
  intro h
  -- then `ϖ ^ (k - a - 1)` kills `(1, 0)`, which it does not
  have h1 : ϖ ^ (k - a - 1) •
      ((1, 0) : (R ⧸ maximalIdeal R ^ (k - a)) × (R ⧸ maximalIdeal R ^ b)) = 0 := by
    rw [← hx, hρ, smul_add, smul_comm, h, smul_zero, zero_add, ← map_smul, Prod.smul_mk,
      smul_zero, hm, Prod.mk_zero_zero, map_zero]
  have h2 := congrArg Prod.fst h1
  rw [Prod.smul_fst, Prod.fst_zero, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem, show k - a = k - a - 1 + 1 by omega, ← one_mul (ϖ ^ _)] at h2
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2
    (mem_maximalIdeal_of_mul_pow_mem_maximalIdeal_pow_succ hϖ h2))

/-- The annihilator of the image of `(1, 0)` lies in `𝔪 ^ (k - a)`. -/
private theorem mem_maximalIdeal_pow_of_smul_map_eq_zero (hg : Function.Surjective g)
    (hM : maximalIdeal R ^ e ≤ Module.annihilator R M) (hk : e + a < k) {ρ : R}
    (hρ : ρ • g (1, 0) = 0) : ρ ∈ maximalIdeal R ^ (k - a) := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  have := TauCeti.Module.torsionOf_le_maximalIdeal_pow_succ hϖ (pow_smul_map_ne_zero hϖ hg hM hk)
    ((Ideal.mem_torsionOf_iff _ _).2 hρ)
  rwa [show k - a - 1 + 1 = k - a by omega] at this

/-! ### The comparisons -/

/-- **(ii) The second exponent is bounded by the exponent of `M`.** If
`R ⧸ 𝔪 ^ k × M` maps onto `R ⧸ 𝔪 ^ (k - a) × R ⧸ 𝔪 ^ b`, where `𝔪 ^ e` kills `M` and
`e + a < k`, then `b ≤ e`. -/
theorem le_of_surjective_prod_quotient_pow (hg : Function.Surjective g)
    (hM : maximalIdeal R ^ e ≤ Module.annihilator R M) (hk : e + a < k) : b ≤ e := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  have hϖm : ϖ ∈ maximalIdeal R := (mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  -- `𝔪 ^ e` of the target is cyclic, generated by `ϖ ^ e • g (1, 0)`
  have hspan : (maximalIdeal R ^ e • ⊤ : Submodule R ((R ⧸ maximalIdeal R ^ (k - a)) ×
      (R ⧸ maximalIdeal R ^ b))) = span R {ϖ ^ e • g (1, 0)} := by
    refine le_antisymm (smul_le.2 fun r hr y _ ↦ ?_)
      (span_le.2 (Set.singleton_subset_iff.2 (smul_mem_smul (Ideal.pow_mem_pow hϖm e) mem_top)))
    obtain ⟨x, rfl⟩ := hg y
    obtain ⟨ρ, hρ⟩ := exists_map_eq_smul_add g x
    have h0 : r • g (0, x.2) = 0 := by
      rw [← map_smul, Prod.smul_mk, smul_zero, Module.mem_annihilator.1 (hM hr) x.2,
        Prod.mk_zero_zero, map_zero]
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 (hϖ.span_pow_eq_maximalIdeal_pow e ▸ hr)
    have h1 : (t * ϖ ^ e) • ρ • g (1, 0) = (t * ρ) • ϖ ^ e • g (1, 0) := by
      rw [smul_smul, smul_smul, mul_right_comm]
    rw [hρ, smul_add, h0, add_zero, h1]
    exact smul_mem _ _ (mem_span_singleton_self _)
  have hle : (maximalIdeal R ^ e • ⊤ : Submodule R ((R ⧸ maximalIdeal R ^ (k - a)) ×
      (R ⧸ maximalIdeal R ^ b))).spanFinrank ≤ 1 := by
    rw [hspan]
    exact (spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _)).trans
      (Set.ncard_singleton _).le
  rw [spanFinrank_pow_maximalIdeal_smul_top_prod (isFiniteLength_quotient_maximalIdeal_pow _)
    (isFiniteLength_quotient_maximalIdeal_pow _), spanFinrank_pow_maximalIdeal_smul_top_quotient,
    spanFinrank_pow_maximalIdeal_smul_top_quotient] at hle
  split_ifs at hle <;> omega

variable {f : X →ₗ[R] (R ⧸ maximalIdeal R ^ k) × M}

/-- **(iii) The exponent of `X`.** In an exact sequence
`0 → X → R ⧸ 𝔪 ^ k × M → R ⧸ 𝔪 ^ (k - a) × R ⧸ 𝔪 ^ b → 0` in which `𝔪 ^ e` kills `M`, the
ideal `𝔪 ^ (e + a)` kills `X`. When `k ≤ e + a` this already holds for `R ⧸ 𝔪 ^ k × M`. -/
theorem pow_add_le_annihilator_of_exact (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hM : maximalIdeal R ^ e ≤ Module.annihilator R M) :
    maximalIdeal R ^ (e + a) ≤ Module.annihilator R X := by
  rcases le_or_gt k (e + a) with hk | hk
  · -- `𝔪 ^ (e + a)` kills `R ⧸ 𝔪 ^ k × M`
    intro r hr
    refine Module.mem_annihilator.2 fun x ↦ hf ?_
    rw [map_smul, map_zero]
    refine Module.mem_annihilator.1 ?_ (f x)
    rw [Module.annihilator_prod, Ideal.annihilator_quotient]
    exact ⟨Ideal.pow_le_pow_right hk hr, hM (Ideal.pow_le_pow_right (by omega) hr)⟩
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  have hϖm : ϖ ∈ maximalIdeal R := (mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  rw [← hϖ.span_pow_eq_maximalIdeal_pow, Ideal.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, Module.mem_annihilator]
  intro x
  apply hf
  obtain ⟨ρ, hρ⟩ := Ideal.Quotient.mk_surjective (f x).1
  have hm : ϖ ^ e • (f x).2 = 0 :=
    Module.mem_annihilator.1 (hM (Ideal.pow_mem_pow hϖm e)) _
  -- `ϖ ^ e • f x = (ϖ ^ e ρ, 0)` lies in the kernel of `g`, so `ϖ ^ e ρ ∈ 𝔪 ^ (k - a)`
  have hfx : ϖ ^ e • f x = (ϖ ^ e * ρ) • ((1, 0) : (R ⧸ maximalIdeal R ^ k) × M) := by
    ext
    · simp [← hρ, Algebra.smul_def]
    · simp [hm]
  have hker : (ϖ ^ e * ρ) • g (1, 0) = 0 := by
    rw [← map_smul, ← hfx, ← map_smul]
    exact (hfg _).2 ⟨_, rfl⟩
  have hmem := mem_maximalIdeal_pow_of_smul_map_eq_zero hg hM hk hker
  rw [map_smul, map_zero, pow_add, mul_comm, ← smul_smul, hfx, smul_smul]
  ext
  · rw [Prod.smul_fst, Prod.fst_zero, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    have := Ideal.mul_mem_mul (Ideal.pow_mem_pow hϖm a) hmem
    rwa [← pow_add, show a + (k - a) = k by omega] at this
  · simp

/-! ### The doubled modules -/

/-- The number of generators of `R ⧸ 𝔪 ^ k × (P × P)`. -/
private theorem spanFinrank_top_quotient_pow_prod_prod {P : Type*} [AddCommGroup P] [Module R P]
    (hP : IsFiniteLength R P) :
    (⊤ : Submodule R ((R ⧸ maximalIdeal R ^ k) × (P × P))).spanFinrank =
      (if 0 < k then 1 else 0) + 2 * (⊤ : Submodule R P).spanFinrank := by
  have h := spanFinrank_pow_maximalIdeal_smul_top_prod (isFiniteLength_quotient_maximalIdeal_pow
    (A := R) k) (hP.prod hP) 0
  rw [spanFinrank_pow_maximalIdeal_smul_top_quotient,
    spanFinrank_pow_maximalIdeal_smul_top_prod hP hP] at h
  simp only [pow_zero, Ideal.one_eq_top, top_smul] at h
  omega

/-- **(i) The numbers of generators of the doubled modules.** Suppose that `X` sits in an exact
sequence `0 → X → R ⧸ 𝔪 ^ k × (N × N) → B → 0` with `B` generated by two elements, and that `X`
also embeds in `R ⧸ 𝔪 ^ k × (N' × N')`. Then `N` needs at most one more generator than `N'`.
Applied to both exact sequences, this gives `s - 1 ≤ s' ≤ s + 1` for the numbers of generators
`s` and `s'` of `N` and `N'`, which are the halves of the dimensions of the socles of the doubled
modules. -/
theorem spanFinrank_le_spanFinrank_add_one_of_exact {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (hN : IsFiniteLength R N) (hN' : IsFiniteLength R N')
    {f : X →ₗ[R] (R ⧸ maximalIdeal R ^ k) × (N × N)}
    {g : (R ⧸ maximalIdeal R ^ k) × (N × N) →ₗ[R] B} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hB : (⊤ : Submodule R B).spanFinrank ≤ 2) {f' : X →ₗ[R] (R ⧸ maximalIdeal R ^ k) × (N' × N')}
    (hf' : Function.Injective f') :
    (⊤ : Submodule R N).spanFinrank ≤ (⊤ : Submodule R N').spanFinrank + 1 := by
  have hA := (isFiniteLength_quotient_maximalIdeal_pow (A := R) k).prod (hN.prod hN)
  have hA' := (isFiniteLength_quotient_maximalIdeal_pow (A := R) k).prod (hN'.prod hN')
  -- `R ⧸ 𝔪 ^ k × (N × N)` is generated by the generators of `B` and of `ker g ≃ X`
  have h1 := spanFinrank_pow_maximalIdeal_smul_top_le_add_spanFinrank_ker g hA
    (hA.of_surjective hg) 0
  simp only [pow_zero, Ideal.one_eq_top, top_smul] at h1
  rw [LinearMap.exact_iff.1 hfg, LinearMap.range_eq_map, spanFinrank_map_eq_of_injective _ hf,
    spanFinrank_top_quotient_pow_prod_prod hN] at h1
  have h2 := spanFinrank_top_le_of_injective hf' hA'
  rw [spanFinrank_top_quotient_pow_prod_prod hN'] at h2
  omega

/-! ### Embeddings into `X` and of `X` -/

/-- Every element of `R ⧸ 𝔪 ^ (k - a) × R ⧸ 𝔪 ^ b` is `ρ • c + σ • (0, 1)`, where `c` is the
image of `(1, 0)`: the first coordinate of `c` is a unit, since `b ≤ e < k - a`. -/
private theorem exists_eq_smul_add_smul (hg : Function.Surjective g)
    (hM : maximalIdeal R ^ e ≤ Module.annihilator R M) (hk : e + a < k)
    (y : (R ⧸ maximalIdeal R ^ (k - a)) × (R ⧸ maximalIdeal R ^ b)) :
    ∃ ρ σ : R, y = ρ • g (1, 0) + σ • ((0, 1) : (R ⧸ maximalIdeal R ^ (k - a)) × _) := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  have hϖm : ϖ ∈ maximalIdeal R := (mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  have hb := le_of_surjective_prod_quotient_pow hg hM hk
  obtain ⟨γ, hγ⟩ := Ideal.Quotient.mk_surjective (g (1, 0)).1
  have hγu : IsUnit γ := by
    by_contra hγu
    apply pow_smul_map_ne_zero hϖ hg hM hk
    ext
    · rw [Prod.smul_fst, Prod.fst_zero, ← hγ, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      have := Ideal.mul_mem_mul (Ideal.pow_mem_pow hϖm (k - a - 1))
        ((IsLocalRing.mem_maximalIdeal _).2 hγu)
      rwa [← pow_succ, show k - a - 1 + 1 = k - a by omega] at this
    · refine Module.mem_annihilator.1 ?_ _
      rw [Ideal.annihilator_quotient]
      exact Ideal.pow_le_pow_right (by omega)
        (Ideal.pow_mem_pow hϖm _)
  obtain ⟨η, hη⟩ := Ideal.Quotient.mk_surjective y.1
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.mk_surjective (y.2 - (η * ↑hγu.unit⁻¹) • (g (1, 0)).2)
  refine ⟨η * ↑hγu.unit⁻¹, σ, ?_⟩
  ext
  · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_zero, add_zero, ← hγ, ← hη,
      Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_assoc,
      IsUnit.val_inv_mul, mul_one]
  · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, Algebra.smul_def (σ : R), mul_one,
      Ideal.Quotient.algebraMap_eq, hσ]
    abel

variable {ι : Type*} [Finite ι] {d : ι → ℕ}

/-- There is an index `i₀` such that the target is spanned by `c = g (1, 0)` and the image of the
factor of index `i₀` of `M`. -/
private theorem exists_forall_eq_smul_add_map [DecidableEq ι] [Nonempty ι]
    (φ : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ d i) (hg : Function.Surjective g)
    (hM : maximalIdeal R ^ e ≤ Module.annihilator R M) (hk : e + a < k) :
    ∃ i₀, ∀ y, ∃ (ρ : R) (z : R ⧸ maximalIdeal R ^ d i₀),
      y = ρ • g (1, 0) + g (0, φ.symm (Pi.single i₀ z)) := by
  have := Fintype.ofFinite ι
  set c := g (1, 0) with hc
  set q : (R ⧸ maximalIdeal R ^ (k - a)) × (R ⧸ maximalIdeal R ^ b) := (0, 1) with hqdef
  -- the image `L v = g (0, φ⁻¹ v)` of `M`
  let L : (∀ i, R ⧸ maximalIdeal R ^ d i) →ₗ[R] _ :=
    g ∘ₗ LinearMap.inr R _ M ∘ₗ φ.symm.toLinearMap
  have hL (v : ∀ i, R ⧸ maximalIdeal R ^ d i) : L v = g (0, φ.symm v) := rfl
  -- write `q = ρ₀ • c + ∑ i, w i` with `w i` in the image of the factor of index `i`, and each
  -- `w i = ρ i • c + σ i • q`
  obtain ⟨x, hx⟩ := hg q
  obtain ⟨ρ₀, hρ₀⟩ := exists_map_eq_smul_add g x
  have hw : g (0, x.2) = ∑ i, L (Pi.single i (φ x.2 i)) := by
    rw [← map_sum, Finset.univ_sum_single, hL, LinearEquiv.symm_apply_apply]
  choose ρ σ hρσ using fun i ↦ exists_eq_smul_add_smul hg hM hk (L (Pi.single i (φ x.2 i)))
  simp only [← hc, ← hqdef] at hρσ
  have hq : q = (ρ₀ + ∑ i, ρ i) • c + (∑ i, σ i) • q := by
    conv_lhs => rw [← hx, hρ₀, hw]
    simp_rw [hρσ]
    rw [Finset.sum_add_distrib, add_smul, Finset.sum_smul, Finset.sum_smul]
    abel
  by_cases hunit : ∃ i₀, IsUnit (σ i₀)
  · -- some `σ i₀` is a unit, so `q` lies in the span of `c` and the factor of index `i₀`
    obtain ⟨i₀, hu⟩ := hunit
    have hq' : q = (↑hu.unit⁻¹ : R) • (L (Pi.single i₀ (φ x.2 i₀)) - ρ i₀ • c) := by
      rw [hρσ i₀, add_sub_cancel_left, smul_smul, IsUnit.val_inv_mul, one_smul]
    refine ⟨i₀, fun y ↦ ?_⟩
    obtain ⟨ρ', σ', hy⟩ := exists_eq_smul_add_smul hg hM hk y
    rw [← hc, ← hqdef] at hy
    refine ⟨ρ' - σ' * ↑hu.unit⁻¹ * ρ i₀, (σ' * ↑hu.unit⁻¹) • φ x.2 i₀, ?_⟩
    rw [← hL, Pi.single_smul, map_smul, hy, hq']
    module
  · -- otherwise `1 - ∑ i, σ i` is a unit, and `q` is a multiple of `c`
    push Not at hunit
    have hv : IsUnit (1 - ∑ i, σ i) := (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left
      fun h ↦ (IsLocalRing.mem_maximalIdeal _).1
        (Ideal.sum_mem _ fun i _ ↦ (IsLocalRing.mem_maximalIdeal _).2 (hunit i)) h
    have h2 : (1 - ∑ i, σ i) • q = (ρ₀ + ∑ i, ρ i) • c := by
      rw [sub_smul, one_smul, sub_eq_iff_eq_add]
      exact hq
    have hq' : q = (↑hv.unit⁻¹ * (ρ₀ + ∑ i, ρ i)) • c := by
      rw [mul_smul, ← h2, smul_smul, IsUnit.val_inv_mul, one_smul]
    refine ⟨Classical.arbitrary ι, fun y ↦ ?_⟩
    obtain ⟨ρ', σ', hy⟩ := exists_eq_smul_add_smul hg hM hk y
    rw [← hc, ← hqdef] at hy
    refine ⟨ρ' + σ' * (↑hv.unit⁻¹ * (ρ₀ + ∑ i, ρ i)), 0, ?_⟩
    rw [Pi.single_zero, map_zero, Prod.mk_zero_zero, map_zero, add_zero, hy, hq']
    module

/-- **(iv) All but one factor of `M` embed in `X`.** Consider an exact sequence
`0 → X → R ⧸ 𝔪 ^ k × M → R ⧸ 𝔪 ^ (k - a) × R ⧸ 𝔪 ^ b → 0` in which `𝔪 ^ e` kills `M` and
`e + a < k`, and a decomposition `M ≃ ∏ i, R ⧸ 𝔪 ^ d i` with at least one factor. Then there is an
index `i₀` such that the product of the other factors embeds in `X`. -/
theorem exists_injective_pi_ne_of_exact [Nonempty ι] (φ : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ d i)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hM : maximalIdeal R ^ e ≤ Module.annihilator R M) (hk : e + a < k) :
    ∃ i₀ : ι, ∃ h : (∀ i : {i // i ≠ i₀}, R ⧸ maximalIdeal R ^ d i) →ₗ[R] X,
      Function.Injective h := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_eq_smul_add_map φ hg hM hk
  refine ⟨i₀, ?_⟩
  -- `X` maps onto the product of the factors other than `i₀`
  let S : X →ₗ[R] ∀ i : {i // i ≠ i₀}, R ⧸ maximalIdeal R ^ d (i : ι) :=
    (LinearMap.pi fun i ↦ LinearMap.proj (i : ι)) ∘ₗ φ.toLinearMap ∘ₗ LinearMap.snd R _ _ ∘ₗ f
  have hS : Function.Surjective S := by
    intro t
    let m := φ.symm fun i ↦ if h : i = i₀ then 0 else t ⟨i, h⟩
    obtain ⟨ρ, z, hρz⟩ := hi₀ (g (0, m))
    -- `(-ρ, m - φ⁻¹ (single i₀ z))` lies in the kernel of `g`, so it comes from `X`
    obtain ⟨x, hx⟩ := (hfg ((-ρ) • ((1, 0) : (R ⧸ maximalIdeal R ^ k) × M) +
        (0, m - φ.symm (Pi.single i₀ z)))).1 (by
      rw [map_add, map_smul, show ((0 : R ⧸ maximalIdeal R ^ k), m - φ.symm (Pi.single i₀ z)) =
        (0, m) - (0, φ.symm (Pi.single i₀ z)) by simp, map_sub, hρz, neg_smul]
      abel)
    refine ⟨x, funext fun i ↦ ?_⟩
    have hi : (i : ι) ≠ i₀ := i.property
    simp [S, hx, m, hi]
  have hMfl : IsFiniteLength R M := (IsFiniteLength.pi fun i ↦
    isFiniteLength_quotient_maximalIdeal_pow (A := R) (d i)).of_injective φ.injective
  exact exists_injective_of_surjective hS
    (((isFiniteLength_quotient_maximalIdeal_pow (A := R) k).prod hMfl).of_injective hf)

/-- **(v) An embedding of `X` along its exponent.** If `X` embeds in `R ⧸ 𝔪 ^ k × M'` with `M'` of
finite length, and `𝔪 ^ e'` kills `X`, then `X` embeds in `R ⧸ 𝔪 ^ e' × M'`. -/
theorem exists_injective_quotient_pow_prod_of_injective {M' : Type*} [AddCommGroup M']
    [Module R M'] (hM' : IsFiniteLength R M') {f' : X →ₗ[R] (R ⧸ maximalIdeal R ^ k) × M'}
    (hf' : Function.Injective f') {e' : ℕ} (hX : maximalIdeal R ^ e' ≤ Module.annihilator R X) :
    ∃ h : X →ₗ[R] (R ⧸ maximalIdeal R ^ e') × M', Function.Injective h := by
  have hXfl := ((isFiniteLength_quotient_maximalIdeal_pow (A := R) k).prod hM').of_injective hf'
  refine (exists_injective_iff_forall_spanFinrank_le hXfl
    ((isFiniteLength_quotient_maximalIdeal_pow (A := R) e').prod hM')).2 fun j ↦ ?_
  rw [spanFinrank_pow_maximalIdeal_smul_top_prod (isFiniteLength_quotient_maximalIdeal_pow _) hM',
    spanFinrank_pow_maximalIdeal_smul_top_quotient]
  split_ifs with hj
  · -- the kernel of `X → M'` embeds in the cyclic module `R ⧸ 𝔪 ^ k`
    set K := LinearMap.ker (LinearMap.snd R _ M' ∘ₗ f') with hKdef
    have hinj : Function.Injective ((LinearMap.fst R _ M' ∘ₗ f') ∘ₗ K.subtype) := by
      intro u v huv
      apply Subtype.val_injective
      apply hf'
      have hu : (f' u).2 = 0 := u.property
      have hv : (f' v).2 = 0 := v.property
      exact Prod.ext huv (hu.trans hv.symm)
    have hK := spanFinrank_top_le_of_injective hinj (isFiniteLength_quotient_maximalIdeal_pow _)
    have h0 := spanFinrank_pow_maximalIdeal_smul_top_quotient (R := R) k 0
    simp only [pow_zero, Ideal.one_eq_top, top_smul] at h0
    rw [spanFinrank_top, h0] at hK
    have := spanFinrank_pow_maximalIdeal_smul_top_le_add_spanFinrank_ker
      (LinearMap.snd R _ M' ∘ₗ f') hXfl hM' j
    rw [← hKdef] at this
    split_ifs at hK <;> omega
  · -- `𝔪 ^ j` kills `X`
    have : (maximalIdeal R ^ j • ⊤ : Submodule R X) = ⊥ := le_annihilator_iff.1 (by
      rw [annihilator_top]
      exact (Ideal.pow_le_pow_right (by omega)).trans hX)
    simp [this]

/-- **(vi) Comparison of the doubled modules: counting generators.** Consider an exact sequence
`0 → X → R ⧸ 𝔪 ^ k × M → R ⧸ 𝔪 ^ (k - a) × R ⧸ 𝔪 ^ b → 0` of modules of finite length in which
`𝔪 ^ e` kills `M` and `e + a < k`, and an embedding of `X` in `R ⧸ 𝔪 ^ k' × M'`. Then for every
`j`, `𝔪 ^ j M` needs at most two more generators than `𝔪 ^ j M'`. -/
theorem spanFinrank_pow_maximalIdeal_smul_top_le_add_two_of_exact {M' : Type*} [AddCommGroup M']
    [Module R M'] (hM : IsFiniteLength R M) (hM' : IsFiniteLength R M')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hMe : maximalIdeal R ^ e ≤ Module.annihilator R M) (hk : e + a < k) {k' : ℕ}
    {f' : X →ₗ[R] (R ⧸ maximalIdeal R ^ k') × M'} (hf' : Function.Injective f') (j : ℕ) :
    (maximalIdeal R ^ j • ⊤ : Submodule R M).spanFinrank ≤
      (maximalIdeal R ^ j • ⊤ : Submodule R M').spanFinrank + 2 := by
  have hXfl := ((isFiniteLength_quotient_maximalIdeal_pow (A := R) k').prod hM').of_injective hf'
  -- `X` embeds in `R ⧸ 𝔪 ^ (e + a) × M'`, so `𝔪 ^ j X` needs at most one more generator than
  -- `𝔪 ^ j M'`
  obtain ⟨h, hh⟩ := exists_injective_quotient_pow_prod_of_injective hM' hf'
    (pow_add_le_annihilator_of_exact hf hg hfg hMe)
  have hX := spanFinrank_pow_maximalIdeal_smul_top_le_of_injective hh
    ((isFiniteLength_quotient_maximalIdeal_pow _).prod hM') j
  rw [spanFinrank_pow_maximalIdeal_smul_top_prod (isFiniteLength_quotient_maximalIdeal_pow _) hM',
    spanFinrank_pow_maximalIdeal_smul_top_quotient] at hX
  -- all but one factor of `M` embed in `X`
  obtain ⟨n, d, -, ⟨φ⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  rw [spanFinrank_pow_maximalIdeal_smul_top φ]
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp
  obtain ⟨i₀, ι', hι'⟩ := exists_injective_pi_ne_of_exact φ hf hg hfg hMe hk
  have hP := spanFinrank_pow_maximalIdeal_smul_top_le_of_injective hι' hXfl j
  rw [spanFinrank_pow_maximalIdeal_smul_top (e := fun i : {i // i ≠ i₀} ↦ d i)
    (LinearEquiv.refl R _) j] at hP
  -- dropping the factor `i₀` loses at most one exponent above `j`
  have hsub : ({i : {i // i ≠ i₀} | j < d i} : Finset _) =
      ({i | j < d i} : Finset (Fin n)).subtype (· ≠ i₀) := by
    ext i
    simp
  rw [hsub, Finset.card_subtype, Finset.filter_ne'] at hP
  have := Finset.card_sub_one_le_card_erase (s := ({i | j < d i} : Finset (Fin n))) (a := i₀)
  split_ifs at hX <;> omega

/-- If the counts of the decreasing family `d` exceed those of `d'` by at most two, then the
`i + 2`-th member of `d` is at most the `i`-th member of `d'`. -/
private theorem exists_lt_and_le_of_forall_card_le_add_two {t t' : ℕ} {d : Fin t → ℕ}
    {d' : Fin t' → ℕ} (hd : Antitone d) (hd' : Antitone d') (hpos : ∀ l, 0 < d l)
    (h : ∀ j, #{l | j < d l} ≤ #{l | j < d' l} + 2) (i : ℕ) (hi : i + 2 < t) :
    ∃ hi' : i < t', d ⟨i + 2, hi⟩ ≤ d' ⟨i, hi'⟩ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  -- the family `d` with its two largest members removed
  let D : Fin s → ℕ := fun l ↦ d l.succ.succ
  have hD : Antitone D := fun l l' hll' ↦ hd (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 hll'))
  have hcount (a : ℕ) : #{l | a ≤ D l} ≤ #{l | a ≤ d' l} := by
    rcases Nat.eq_zero_or_pos #{l | a ≤ D l} with h0 | hpos'
    · omega
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.1 hpos'
    have hl₀ : a ≤ d l₀.succ.succ := by simpa [D] using hl₀
    -- the two largest members of `d` are also at least `a`
    have h0 : a ≤ d 0 := hl₀.trans (hd (Fin.zero_le _))
    have h1 : a ≤ d (0 : Fin (s + 1)).succ :=
      hl₀.trans (hd (Fin.succ_le_succ_iff.2 (Fin.zero_le _)))
    have hsplit : #{l | a ≤ d l} = #{l | a ≤ D l} + 2 := by
      rw [Fin.card_filter_univ_succ', Fin.card_filter_univ_succ']
      simp only [h0, h1, ↓reduceIte, D]
      omega
    have hd'' : #{l | a ≤ d l} ≤ #{l | a ≤ d' l} + 2 := by
      rcases a with _ | j
      · calc #{l | 0 ≤ d l} = #{l | 0 < d l} := by simp [hpos]
          _ ≤ #{l | 0 < d' l} + 2 := h 0
          _ ≤ #{l | 0 ≤ d' l} + 2 :=
            Nat.add_le_add_right (card_le_card (monotone_filter_right _ fun _ _ ↦ le_of_lt)) _
      · simpa only [Nat.add_one_le_iff] using h j
    omega
  obtain ⟨hi', hle⟩ := Fin.exists_lt_and_le_of_forall_card_le hD hd' hcount ⟨i, by omega⟩
  exact ⟨hi', hle⟩

/-- **(vi) Comparison of the doubled modules: sorted elementary divisors.** Consider an exact
sequence `0 → X → R ⧸ 𝔪 ^ k × M → R ⧸ 𝔪 ^ (k - a) × R ⧸ 𝔪 ^ b → 0` in which `𝔪 ^ e` kills `M` and
`e + a < k`, and an embedding of `X` in `R ⧸ 𝔪 ^ k' × M'`. Write `M ≃ ∏ i < t, R ⧸ 𝔪 ^ d i` and
`M' ≃ ∏ i < t', R ⧸ 𝔪 ^ d' i` with `d` and `d'` decreasing and `d` positive. Then
`d (i + 2) ≤ d' i` whenever `i + 2 < t`; in particular `i < t'`. -/
theorem exists_lt_and_le_of_exact {M' : Type*} [AddCommGroup M'] [Module R M'] {t t' : ℕ}
    {d : Fin t → ℕ} {d' : Fin t' → ℕ} (hd : Antitone d) (hd' : Antitone d') (hpos : ∀ l, 0 < d l)
    (φ : M ≃ₗ[R] ∀ l, R ⧸ maximalIdeal R ^ d l) (φ' : M' ≃ₗ[R] ∀ l, R ⧸ maximalIdeal R ^ d' l)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hMe : maximalIdeal R ^ e ≤ Module.annihilator R M) (hk : e + a < k) {k' : ℕ}
    {f' : X →ₗ[R] (R ⧸ maximalIdeal R ^ k') × M'} (hf' : Function.Injective f') (i : ℕ)
    (hi : i + 2 < t) : ∃ hi' : i < t', d ⟨i + 2, hi⟩ ≤ d' ⟨i, hi'⟩ := by
  have hM : IsFiniteLength R M := (IsFiniteLength.pi fun l ↦
    isFiniteLength_quotient_maximalIdeal_pow (A := R) (d l)).of_injective φ.injective
  have hM' : IsFiniteLength R M' := (IsFiniteLength.pi fun l ↦
    isFiniteLength_quotient_maximalIdeal_pow (A := R) (d' l)).of_injective φ'.injective
  refine exists_lt_and_le_of_forall_card_le_add_two hd hd' hpos (fun j ↦ ?_) i hi
  have := spanFinrank_pow_maximalIdeal_smul_top_le_add_two_of_exact hM hM' hf hg hfg hMe hk hf' j
  rwa [spanFinrank_pow_maximalIdeal_smul_top φ, spanFinrank_pow_maximalIdeal_smul_top φ'] at this

end TauCeti.IsDiscreteValuationRing
