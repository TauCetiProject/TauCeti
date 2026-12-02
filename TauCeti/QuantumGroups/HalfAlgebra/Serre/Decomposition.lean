/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Kernel

/-!
# The decomposition of the Serre half algebra along a simple generator

Let `H = K⟨θᵢ⟩ / I_S` be the Serre half algebra of a Cartan datum (`TauCeti.HalfSerre`), with
`χ = cartanBraiding D q`, right skew derivatives `Rᵢ` and diagonal scalings `σᵢ : θⱼ ↦ χ i j θⱼ`.
Fix a simple root `i` and let `Cᵢ = ker Rᵢ`. This file proves

  `H = ⊕_(n ≥ 0) Cᵢ θᵢⁿ`,

the first step of the proof of the Serre presentation theorem.

The braided adjoint action `ad θᵢ (x) = θᵢ x - σᵢ(x) θᵢ`, which on a homogeneous `x` of degree `β`
is `θᵢ x - χ(αᵢ, β) x θᵢ`, is a skew derivation for `σᵢ` and preserves `Cᵢ`. Since
`θᵢ c = ad θᵢ (c) + σᵢ(c) θᵢ`, the span of the `Cᵢ θᵢⁿ` is a left ideal containing `1`, hence all
of `H`. For directness, `Rᵢ (c θᵢⁿ⁺¹) = (n + 1)_t c θᵢⁿ` for `c ∈ Cᵢ`, with `t = χ i i` and
`(n + 1)_t = 1 + t + ⋯ + tⁿ`; applying `Rᵢ` to a vanishing sum and inducting on its length shows
that every coefficient vanishes, provided these geometric sums are nonzero.

## Main definitions

* `TauCeti.halfSerreAd D q i`: the braided adjoint action `x ↦ θᵢ x - σᵢ(x) θᵢ` of `θᵢ` on `H`, a
  skew derivation for `σᵢ`.
* `TauCeti.halfSerreDecomposition`: the linear equivalence `(ℕ →₀ Cᵢ) ≃ H`,
  `c ↦ ∑ₙ cₙ θᵢⁿ`.

## Main results

* `TauCeti.halfSerreAd_iterate_mul_eq_zero`: if `(ad θᵢ)^a` kills `σᵢᵏ x` and `(ad θᵢ)^b` kills
  `σᵢᵏ y` for every `k`, then `(ad θᵢ)^(a + b)` kills `x y`.
* `TauCeti.halfSerreRemoveRight_halfSerreAd_eq_zero`: `ad θᵢ` preserves `Cᵢ = ker Rᵢ`.
* `TauCeti.halfSerreRemoveRight_mul_generator_pow_succ`: `Rᵢ (c θᵢⁿ⁺¹) = (n + 1)_t c θᵢⁿ` on `Cᵢ`.
* `TauCeti.exists_eq_sum_mul_halfSerreGenerator_pow`: every element of `H` is a sum `∑ₙ cₙ θᵢⁿ`
  with `cₙ ∈ Cᵢ`.
* `TauCeti.eq_zero_of_sum_mul_halfSerreGenerator_pow_eq_zero`: such a sum vanishes only if every
  `cₙ` does.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Lemmas 4.30 and 4.31.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §38.1.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Finset QuantizedEnvelopingAlgebra

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable (D : CartanDatum I X Y) (q : K)

/-! ### The braided adjoint action of a simple generator -/

/-- The braided adjoint action of the simple generator `θᵢ` on the Serre half algebra,
`ad θᵢ (x) = θᵢ x - σᵢ(x) θᵢ`, where `σᵢ` is the diagonal scaling `θⱼ ↦ χ i j θⱼ`. On a homogeneous
`x` of degree `β` it is the braided commutator `θᵢ x - χ(αᵢ, β) x θᵢ`. It is a skew derivation for
`σᵢ`: `ad θᵢ (x y) = σᵢ(x) ad θᵢ (y) + ad θᵢ (x) y`. -/
def halfSerreAd (i : I) : SigmaDerivation (halfSerreScale D q (cartanBraiding D q i)) where
  toLinearMap := LinearMap.mulLeft K (halfSerreGenerator D q i) -
    LinearMap.mulRight K (halfSerreGenerator D q i) ∘ₗ
      (halfSerreScale D q (cartanBraiding D q i)).toLinearMap
  leibniz' x y := by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_mul, mul_sub, sub_mul, mul_assoc]
    abel
  map_one' := by simp

theorem halfSerreAd_apply (i : I) (x : HalfSerre D q) :
    halfSerreAd D q i x = halfSerreGenerator D q i * x -
      halfSerreScale D q (cartanBraiding D q i) x * halfSerreGenerator D q i := by rfl

/-- The braided adjoint action on a generator: `ad θᵢ (θⱼ) = θᵢ θⱼ - χ i j θⱼ θᵢ`. -/
@[simp]
theorem halfSerreAd_generator (i j : I) :
    halfSerreAd D q i (halfSerreGenerator D q j) = halfSerreGenerator D q i *
      halfSerreGenerator D q j - cartanBraiding D q i j •
        (halfSerreGenerator D q j * halfSerreGenerator D q i) := by
  rw [halfSerreAd_apply, halfSerreScale_generator, smul_mul_assoc]

/-- Left multiplication by `θᵢ` moves past `x` as `θᵢ x = ad θᵢ (x) + σᵢ(x) θᵢ`. -/
theorem halfSerreGenerator_mul_eq_halfSerreAd_add (i : I) (x : HalfSerre D q) :
    halfSerreGenerator D q i * x = halfSerreAd D q i x +
      halfSerreScale D q (cartanBraiding D q i) x * halfSerreGenerator D q i := by
  rw [halfSerreAd_apply, sub_add_cancel]

variable {D q}

/-- A diagonal scaling `σ_c` commutes with the braided adjoint action of `θᵢ` up to `cᵢ`:
`σ_c (ad θᵢ x) = cᵢ ad θᵢ (σ_c x)`. -/
theorem halfSerreScale_halfSerreAd (c : I → K) (i : I) (x : HalfSerre D q) :
    halfSerreScale D q c (halfSerreAd D q i x) =
      c i • halfSerreAd D q i (halfSerreScale D q c x) := by
  obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q x
  simp only [halfSerreAd_apply, map_sub, map_mul, halfSerreScale_generator, smul_sub,
    halfSerreScale_halfSerreMk, freeHalfScale_freeHalfScale, mul_comm (cartanBraiding D q i) c,
    smul_mul_assoc, mul_smul_comm]

/-- If `σᵢ x = s x`, then `σᵢ (ad θᵢ x) = χ i i s (ad θᵢ x)`. -/
theorem halfSerreScale_halfSerreAd_of_eq_smul (i : I) {s : K} {x : HalfSerre D q}
    (hx : halfSerreScale D q (cartanBraiding D q i) x = s • x) :
    halfSerreScale D q (cartanBraiding D q i) (halfSerreAd D q i x) =
      (cartanBraiding D q i i * s) • halfSerreAd D q i x := by
  rw [halfSerreScale_halfSerreAd, hx, map_smul, smul_smul]

/-- If `σᵢ x = s x`, then `σᵢ (eᵢ^n x) = χᵢᵢⁿ s (eᵢ^n x)` for `eᵢ = ad θᵢ`. -/
theorem halfSerreScale_halfSerreAd_iterate_of_eq_smul (i : I) {s : K} {x : HalfSerre D q}
    (hx : halfSerreScale D q (cartanBraiding D q i) x = s • x) (n : ℕ) :
    halfSerreScale D q (cartanBraiding D q i) ((halfSerreAd D q i)^[n] x) =
      (cartanBraiding D q i i ^ n * s) • (halfSerreAd D q i)^[n] x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', halfSerreScale_halfSerreAd_of_eq_smul i ih, ← mul_assoc,
      ← pow_succ']

/-- Iterating `σᵢ` past the braided adjoint action: `σᵢᵏ (ad θᵢ x) = χᵢᵢᵏ ad θᵢ (σᵢᵏ x)`. -/
theorem halfSerreScale_iterate_halfSerreAd (i : I) (k : ℕ) (x : HalfSerre D q) :
    (halfSerreScale D q (cartanBraiding D q i))^[k] (halfSerreAd D q i x) =
      cartanBraiding D q i i ^ k •
        halfSerreAd D q i ((halfSerreScale D q (cartanBraiding D q i))^[k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, halfSerreScale_halfSerreAd, smul_smul,
      pow_succ, Function.iterate_succ_apply']

/-- Iterates of the braided adjoint action commute with scalars. -/
private theorem halfSerreAd_iterate_smul (i : I) (n : ℕ) (c : K) (x : HalfSerre D q) :
    (halfSerreAd D q i)^[n] (c • x) = c • (halfSerreAd D q i)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

/-- The induction behind `halfSerreAd_iterate_mul_eq_zero`, on the total order `n = a + b`. -/
private theorem halfSerreAd_iterate_mul_eq_zero_aux (i : I) (n : ℕ) :
    ∀ a b (x y : HalfSerre D q), a + b = n →
      (∀ k, (halfSerreAd D q i)^[a] ((halfSerreScale D q (cartanBraiding D q i))^[k] x) = 0) →
      (∀ k, (halfSerreAd D q i)^[b] ((halfSerreScale D q (cartanBraiding D q i))^[k] y) = 0) →
      (halfSerreAd D q i)^[n] (x * y) = 0 := by
  set σ := halfSerreScale D q (cartanBraiding D q i)
  set e := halfSerreAd D q i
  -- `ad θᵢ` lowers the nilpotency order, and `σᵢ` keeps it.
  have had : ∀ a (z : HalfSerre D q), (∀ k, e^[a + 1] (σ^[k] z) = 0) →
      ∀ k, e^[a] (σ^[k] (e z)) = 0 := fun a z hz k => by
    rw [halfSerreScale_iterate_halfSerreAd, halfSerreAd_iterate_smul,
      ← Function.iterate_succ_apply, hz, smul_zero]
  have hσ : ∀ a (z : HalfSerre D q), (∀ k, e^[a] (σ^[k] z) = 0) →
      ∀ k, e^[a] (σ^[k] (σ z)) = 0 := fun a z hz k => by
    rw [← Function.iterate_succ_apply]; exact hz (k + 1)
  induction n with
  | zero =>
    intro a b x y hab hx _
    obtain ⟨rfl, -⟩ : a = 0 ∧ b = 0 := by omega
    have h0 : x = 0 := by simpa using hx 0
    simp [h0]
  | succ n ih =>
    intro a b x y hab hx hy
    rcases a with _ | a
    · have h0 : x = 0 := by simpa using hx 0
      simp [h0]
    rcases b with _ | b
    · have h0 : y = 0 := by simpa using hy 0
      simp [h0]
    rw [Function.iterate_succ_apply, SigmaDerivation.leibniz, iterate_map_add,
      ih (a + 1) b _ _ (by omega) (hσ _ x hx) (had b y hy),
      ih a (b + 1) _ _ (by omega) (had a x hx) hy, add_zero]

/-- **Products of `ad θᵢ`-nilpotent elements are `ad θᵢ`-nilpotent.** If `(ad θᵢ)^a` kills every
`σᵢᵏ x` and `(ad θᵢ)^b` kills every `σᵢᵏ y`, then `(ad θᵢ)^(a + b)` kills `x y`. This follows from
the skew Leibniz rule `ad θᵢ (x y) = σᵢ(x) ad θᵢ (y) + ad θᵢ (x) y`; it is the step of the local
nilpotence of `ad θᵢ` that does not use the Serre relations. -/
theorem halfSerreAd_iterate_mul_eq_zero (i : I) {a b : ℕ} {x y : HalfSerre D q}
    (hx : ∀ k, (halfSerreAd D q i)^[a] ((halfSerreScale D q (cartanBraiding D q i))^[k] x) = 0)
    (hy : ∀ k, (halfSerreAd D q i)^[b] ((halfSerreScale D q (cartanBraiding D q i))^[k] y) = 0) :
    (halfSerreAd D q i)^[a + b] (x * y) = 0 :=
  halfSerreAd_iterate_mul_eq_zero_aux i (a + b) a b x y rfl hx hy

variable [DecidableEq I]
variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

/-! ### The kernel of a right skew derivative -/

/-- **The braided adjoint action of `θᵢ` preserves the kernel of `Rᵢ`.** -/
theorem halfSerreRemoveRight_halfSerreAd_eq_zero {i : I} {x : HalfSerre D q}
    (hx : halfSerreRemoveRight D q hfac i x = 0) :
    halfSerreRemoveRight D q hfac i (halfSerreAd D q i x) = 0 := by
  rw [halfSerreAd_apply, map_sub, halfSerreRemoveRight_mul, halfSerreRemoveRight_mul, hx,
    halfSerreRemoveRight_halfSerreScale, hx]
  simp

/-- On the kernel of `Rᵢ`, `Rᵢ (c θᵢⁿ⁺¹) = (1 + t + ⋯ + tⁿ) c θᵢⁿ` with `t = χ i i`. -/
theorem halfSerreRemoveRight_mul_generator_pow_succ {i : I} {c : HalfSerre D q}
    (hc : halfSerreRemoveRight D q hfac i c = 0) (n : ℕ) :
    halfSerreRemoveRight D q hfac i (c * halfSerreGenerator D q i ^ (n + 1)) =
      (∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m) • (c * halfSerreGenerator D q i ^ n) := by
  induction n with
  | zero => simp [halfSerreRemoveRight_mul, hc]
  | succ n ih =>
    rw [pow_succ _ (n + 1), ← mul_assoc, halfSerreRemoveRight_mul, ih, geom_sum_succ (n := n + 1)]
    simp only [halfSerreRemoveRight_generator, ↓reduceIte, halfSerreScale_generator,
      smul_mul_smul_comm, mul_one, mul_assoc, ← pow_succ]
    module

/-! ### Spanning -/

/-- The span of the products `c θᵢⁿ` with `c ∈ ker Rᵢ`. -/
private def kerMulPowSpan (i : I) : Submodule K (HalfSerre D q) :=
  Submodule.span K {y | ∃ c n, halfSerreRemoveRight D q hfac i c = 0 ∧
    y = c * halfSerreGenerator D q i ^ n}

/-- Left multiplication by a generator preserves the span of the `c θᵢⁿ`. -/
private theorem generator_mul_mem_kerMulPowSpan (i j : I) {y : HalfSerre D q}
    (hy : y ∈ kerMulPowSpan hfac i) :
    halfSerreGenerator D q j * y ∈ kerMulPowSpan hfac i := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, n, hc, rfl⟩ := hy
    by_cases hij : i = j
    · subst hij
      rw [← mul_assoc, halfSerreGenerator_mul_eq_halfSerreAd_add, add_mul, mul_assoc, ← pow_succ']
      exact add_mem (Submodule.subset_span ⟨_, n, halfSerreRemoveRight_halfSerreAd_eq_zero hfac hc,
          rfl⟩)
        (Submodule.subset_span ⟨_, n + 1, halfSerreRemoveRight_halfSerreScale_eq_zero hfac _ hc,
          rfl⟩)
    · rw [← mul_assoc]
      exact Submodule.subset_span ⟨_, n, halfSerreRemoveRight_mul_eq_zero hfac
        (halfSerreRemoveRight_generator_of_ne hfac hij) hc, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- The products `c θᵢⁿ` with `c ∈ ker Rᵢ` span the Serre half algebra. -/
private theorem kerMulPowSpan_eq_top (i : I) : kerMulPowSpan hfac (D := D) (q := q) i = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q y
  suffices h : ∀ v ∈ kerMulPowSpan hfac i, halfSerreMk D q x * v ∈ kerMulPowSpan hfac i by
    simpa using h 1 (Submodule.subset_span ⟨1, 0, halfSerreRemoveRight_one hfac i, by simp⟩)
  induction x using FreeAlgebra.induction with
  | grade0 r => intro v hv; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ r hv
  | grade1 j => intro v hv; simpa using generator_mul_mem_kerMulPowSpan hfac i j hv
  | mul x y hx hy => intro v hv; rw [map_mul, mul_assoc]; exact hx _ (hy v hv)
  | add x y hx hy => intro v hv; rw [map_add, add_mul]; exact add_mem (hx v hv) (hy v hv)

/-- **The `c θᵢⁿ` span the Serre half algebra**: every element is a finite sum `∑ₙ cₙ θᵢⁿ` with
each `cₙ` in the kernel of `Rᵢ`. -/
theorem exists_eq_sum_mul_halfSerreGenerator_pow (i : I) (y : HalfSerre D q) :
    ∃ c : ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i),
      y = c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n := by
  have hy : y ∈ kerMulPowSpan hfac i := kerMulPowSpan_eq_top hfac i ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, n, hc, rfl⟩ := hy
    exact ⟨Finsupp.single n ⟨c, hc⟩, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, (Finsupp.sum_add_index' (by simp) fun _ _ _ => by simp [add_mul]).symm⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨a • c, ?_⟩
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    simp

/-! ### Directness -/

/-- A vanishing finite sum `∑_(n < N) cₙ θᵢⁿ` with each `cₙ` in the kernel of `Rᵢ` has all
coefficients zero, when the geometric sums `1 + t + ⋯ + tⁿ`, `t = χ i i`, are nonzero. -/
private theorem eq_zero_of_sum_range_eq_zero {i : I}
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0) (N : ℕ) :
    ∀ c : ℕ → HalfSerre D q, (∀ n, halfSerreRemoveRight D q hfac i (c n) = 0) →
      ∑ n ∈ range N, c n * halfSerreGenerator D q i ^ n = 0 → ∀ n < N, c n = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    intro c hc hsum
    have hR := congrArg (halfSerreRemoveRight D q hfac i) hsum
    rw [map_sum, sum_range_succ', pow_zero, mul_one, hc 0, add_zero, map_zero] at hR
    simp only [halfSerreRemoveRight_mul_generator_pow_succ hfac (hc _)] at hR
    have hsucc := ih (fun n => (∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m) • c (n + 1))
      (fun n => by rw [map_smul, hc, smul_zero]) (by simpa only [smul_mul_assoc] using hR)
    have hsucc' : ∀ n < N, c (n + 1) = 0 := fun n hn =>
      (smul_eq_zero.mp (hsucc n hn)).resolve_left (hgeom n)
    have h0 : c 0 = 0 := by
      rw [sum_range_succ', pow_zero, mul_one,
        sum_eq_zero fun n hn => by rw [hsucc' n (mem_range.mp hn), zero_mul], zero_add] at hsum
      exact hsum
    rintro (_ | n) hn
    · exact h0
    · exact hsucc' n (by omega)

/-- **The sum `∑ₙ Cᵢ θᵢⁿ` is direct.** If `∑ₙ cₙ θᵢⁿ = 0` with each `cₙ` in the kernel of `Rᵢ`, then
every `cₙ` vanishes, provided the geometric sums `1 + t + ⋯ + tⁿ`, `t = χ i i = qᵢ²`, are nonzero
(for instance when no `qᵢ` is a root of unity). -/
theorem eq_zero_of_sum_mul_halfSerreGenerator_pow_eq_zero {i : I}
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0)
    {c : ℕ →₀ HalfSerre D q} (hc : ∀ n, halfSerreRemoveRight D q hfac i (c n) = 0)
    (hsum : (c.sum fun n x => x * halfSerreGenerator D q i ^ n) = 0) : c = 0 := by
  obtain ⟨N, hN⟩ := c.support.exists_nat_subset_range
  rw [Finsupp.sum_of_support_subset c hN _ (by simp)] at hsum
  ext n
  by_cases hn : n < N
  · exact eq_zero_of_sum_range_eq_zero hfac hgeom N c hc hsum n hn
  · exact Finsupp.notMem_support_iff.mp fun h => hn (mem_range.mp (hN h))

/-! ### The decomposition -/

variable (D q) in
/-- The map `c ↦ ∑ₙ cₙ θᵢⁿ` from finitely supported sequences in the kernel of `Rᵢ`. -/
private def kerMulPowSum (i : I) :
    (ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i)) →ₗ[K] HalfSerre D q :=
  Finsupp.lsum K fun n =>
    LinearMap.mulRight K (halfSerreGenerator D q i ^ n) ∘ₗ Submodule.subtype _

private theorem kerMulPowSum_apply (i : I)
    (c : ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i)) :
    kerMulPowSum D q hfac i c =
      c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n := by
  rw [kerMulPowSum, Finsupp.lsum_apply]
  -- Each summand is right multiplication by `θᵢⁿ` composed with the inclusion of `ker Rᵢ`.
  exact Finsupp.sum_congr fun n _ => rfl

variable (D q) in
/-- **The decomposition `H = ⊕ₙ Cᵢ θᵢⁿ`** of the Serre half algebra along a simple generator, with
`Cᵢ = ker Rᵢ`: the linear equivalence `c ↦ ∑ₙ cₙ θᵢⁿ`. It needs the geometric sums
`1 + t + ⋯ + tⁿ`, `t = χ i i = qᵢ²`, to be nonzero. -/
def halfSerreDecomposition (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0) :
    (ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i)) ≃ₗ[K] HalfSerre D q :=
  LinearEquiv.ofBijective (kerMulPowSum D q hfac i)
    ⟨by
      refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
      have h := eq_zero_of_sum_mul_halfSerreGenerator_pow_eq_zero hfac hgeom
        (c := c.mapRange Subtype.val rfl) (fun n => by simp)
        (by rwa [Finsupp.sum_mapRange_index (by simp), ← kerMulPowSum_apply])
      ext n
      simpa using DFunLike.congr_fun h n,
    fun y => by
      obtain ⟨c, rfl⟩ := exists_eq_sum_mul_halfSerreGenerator_pow hfac i y
      exact ⟨c, kerMulPowSum_apply hfac i c⟩⟩

/-- The decomposition sends `c` to `∑ₙ cₙ θᵢⁿ`. -/
@[simp]
theorem halfSerreDecomposition_apply (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0)
    (c : ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i)) :
    halfSerreDecomposition D q hfac i hgeom c =
      c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n :=
  kerMulPowSum_apply hfac i c

/-- The inverse of the decomposition reads off the single component of `c θᵢⁿ`, `c ∈ ker Rᵢ`. -/
@[simp]
theorem halfSerreDecomposition_symm_mul_halfSerreGenerator_pow (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0) {c : HalfSerre D q}
    (hc : c ∈ LinearMap.ker (halfSerreRemoveRight D q hfac i)) (n : ℕ) :
    (halfSerreDecomposition D q hfac i hgeom).symm (c * halfSerreGenerator D q i ^ n) =
      Finsupp.single n ⟨c, hc⟩ := by
  rw [LinearEquiv.symm_apply_eq, halfSerreDecomposition_apply, Finsupp.sum_single_index (by simp)]

end TauCeti
