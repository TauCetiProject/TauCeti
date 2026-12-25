/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Nilpotent
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Kernel
import TauCeti.Algebra.Ring.GeomSum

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
* `TauCeti.exists_eq_sum_mul_halfSerreGenerator_pow_of_submodule`: for any subspace `C` containing
  `1` and stable under left multiplication by the `θⱼ`, `j ≠ i`, under `ad θᵢ` and under `σᵢ`,
  every element of `H` is a sum `∑ₙ cₙ θᵢⁿ` with `cₙ ∈ C`.
* `TauCeti.exists_eq_sum_mul_halfSerreGenerator_pow`: the case `C = ker Rᵢ`.
* `TauCeti.geom_sum_cartanBraiding_self_ne_zero`: `1 + t + ⋯ + tⁿ ≠ 0` for generic `qᵢ`.
* `TauCeti.eq_zero_of_sum_mul_halfSerreGenerator_pow_eq_zero`: such a sum vanishes only if every
  `cₙ` does.
* `TauCeti.isRightRegular_halfSerreGenerator`: right multiplication by `θᵢ` is injective, provided
  the geometric sums and the quantum factorials of the Serre lengths are nonzero. For generic `qᵢ`
  the geometric sums are nonzero (`TauCeti.geom_sum_cartanBraiding_self_ne_zero`).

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
    halfSerreScale_halfSerreMk, diagScale_diagScale, mul_comm (cartanBraiding D q i) c,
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

/-- **Products of `ad θᵢ`-nilpotent elements are `ad θᵢ`-nilpotent.** If `(ad θᵢ)^a` kills every
`σᵢᵏ x` and `(ad θᵢ)^b` kills every `σᵢᵏ y`, then `(ad θᵢ)^(a + b)` kills `x y`. This follows from
the skew Leibniz rule `ad θᵢ (x y) = σᵢ(x) ad θᵢ (y) + ad θᵢ (x) y` and from
`σᵢ (ad θᵢ x) = χᵢᵢ ad θᵢ (σᵢ x)` (`TauCeti.SigmaDerivation.iterate_mul_eq_zero`); it is the step of
the local nilpotence of `ad θᵢ` that does not use the Serre relations. -/
theorem halfSerreAd_iterate_mul_eq_zero (i : I) {a b : ℕ} {x y : HalfSerre D q}
    (hx : ∀ k, (halfSerreAd D q i)^[a] ((halfSerreScale D q (cartanBraiding D q i))^[k] x) = 0)
    (hy : ∀ k, (halfSerreAd D q i)^[b] ((halfSerreScale D q (cartanBraiding D q i))^[k] y) = 0) :
    (halfSerreAd D q i)^[a + b] (x * y) = 0 :=
  (halfSerreAd D q i).iterate_mul_eq_zero (halfSerreScale_halfSerreAd _ i) hx hy

/-! ### Spanning -/

section Spanning

variable {i : I} (C : Submodule K (HalfSerre D q))

variable (i) in
/-- The map `c ↦ ∑ₙ cₙ θᵢⁿ` from finitely supported sequences in a subspace `C`. -/
private def mulPowSum : (ℕ →₀ C) →ₗ[K] HalfSerre D q :=
  Finsupp.lsum K fun n => LinearMap.mulRight K (halfSerreGenerator D q i ^ n) ∘ₗ C.subtype

private theorem mulPowSum_apply (c : ℕ →₀ C) :
    mulPowSum i C c = c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n := by
  rw [mulPowSum, Finsupp.lsum_apply]
  -- Each summand is right multiplication by `θᵢⁿ` composed with the inclusion of `C`.
  exact Finsupp.sum_congr fun n _ => rfl

private theorem mulPowSum_single (n : ℕ) (c : C) :
    mulPowSum i C (Finsupp.single n c) = (c : HalfSerre D q) * halfSerreGenerator D q i ^ n := by
  rw [mulPowSum_apply, Finsupp.sum_single_index (by simp)]

variable (hθ : ∀ j, j ≠ i → ∀ c ∈ C, halfSerreGenerator D q j * c ∈ C)
  (had : ∀ c ∈ C, halfSerreAd D q i c ∈ C)
  (hσ : ∀ c ∈ C, halfSerreScale D q (cartanBraiding D q i) c ∈ C)
include hθ had hσ

/-- Left multiplication by a generator preserves the span of the `c θᵢⁿ`, `c ∈ C`. -/
private theorem generator_mul_mem_range_mulPowSum (j : I) {y : HalfSerre D q}
    (hy : y ∈ LinearMap.range (mulPowSum i C)) :
    halfSerreGenerator D q j * y ∈ LinearMap.range (mulPowSum i C) := by
  obtain ⟨f, rfl⟩ := hy
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, mul_add]; exact add_mem hf hg
  | single n c =>
    rw [mulPowSum_single]
    by_cases hij : j = i
    · subst hij
      rw [← mul_assoc, halfSerreGenerator_mul_eq_halfSerreAd_add, add_mul, mul_assoc, ← pow_succ']
      exact add_mem ⟨Finsupp.single n ⟨_, had c c.property⟩, mulPowSum_single C n _⟩
        ⟨Finsupp.single (n + 1) ⟨_, hσ c c.property⟩, mulPowSum_single C (n + 1) _⟩
    · rw [← mul_assoc]
      exact ⟨Finsupp.single n ⟨_, hθ j hij c c.property⟩, mulPowSum_single C n _⟩

/-- **The `c θᵢⁿ`, `c ∈ C`, span the Serre half algebra** for any subspace `C` containing `1` and
stable under left multiplication by the `θⱼ`, `j ≠ i`, under `ad θᵢ` and under `σᵢ`: every element
is a finite sum `∑ₙ cₙ θᵢⁿ` with each `cₙ ∈ C`. -/
theorem exists_eq_sum_mul_halfSerreGenerator_pow_of_submodule (h1 : (1 : HalfSerre D q) ∈ C)
    (y : HalfSerre D q) :
    ∃ c : ℕ →₀ C, y = c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n := by
  suffices h : ∀ x : FreeAlgebra K I, ∀ v ∈ LinearMap.range (mulPowSum i C),
      halfSerreMk D q x * v ∈ LinearMap.range (mulPowSum i C) by
    obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q y
    obtain ⟨c, hc⟩ := by
      simpa using h x 1 ⟨Finsupp.single 0 ⟨1, h1⟩, by rw [mulPowSum_single]; simp⟩
    exact ⟨c, by rw [← hc, mulPowSum_apply]⟩
  intro x
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    intro v hv; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ r hv
  | grade1 j => intro v hv; simpa using generator_mul_mem_range_mulPowSum C hθ had hσ j hv
  | mul x y hx hy => intro v hv; rw [map_mul, mul_assoc]; exact hx _ (hy v hv)
  | add x y hx hy => intro v hv; rw [map_add, add_mul]; exact add_mem (hx v hv) (hy v hv)

end Spanning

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

/-- **The `c θᵢⁿ` span the Serre half algebra**: every element is a finite sum `∑ₙ cₙ θᵢⁿ` with
each `cₙ` in the kernel of `Rᵢ`. -/
theorem exists_eq_sum_mul_halfSerreGenerator_pow (i : I) (y : HalfSerre D q) :
    ∃ c : ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i),
      y = c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n :=
  exists_eq_sum_mul_halfSerreGenerator_pow_of_submodule (i := i) _
    (fun _ hj _ hc => halfSerreRemoveRight_mul_eq_zero hfac
      (halfSerreRemoveRight_generator_of_ne hfac (Ne.symm hj)) hc)
    (fun _ hc => halfSerreRemoveRight_halfSerreAd_eq_zero hfac hc)
    (fun _ hc => halfSerreRemoveRight_halfSerreScale_eq_zero hfac _ hc)
    (halfSerreRemoveRight_one hfac i) y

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
(for generic `qᵢ`, by `geom_sum_cartanBraiding_self_ne_zero`). -/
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

omit [DecidableEq I] in
/-- The geometric sums `1 + t + ⋯ + tⁿ`, `t = χ i i = qᵢ²`, are nonzero for generic `qᵢ`. -/
theorem geom_sum_cartanBraiding_self_ne_zero {i : I}
    (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (n : ℕ) :
    ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0 := by
  rw [cartanBraiding_self]
  exact fun h => (hi.pow (by decide : 0 < 2)).pow_ne_one n.succ_pos
    (pow_eq_one_of_geom_sum_eq_zero h)

/-! ### The decomposition -/

variable (D q) in
/-- **The decomposition `H = ⊕ₙ Cᵢ θᵢⁿ`** of the Serre half algebra along a simple generator, with
`Cᵢ = ker Rᵢ`: the linear equivalence `c ↦ ∑ₙ cₙ θᵢⁿ`. It needs the geometric sums
`1 + t + ⋯ + tⁿ`, `t = χ i i = qᵢ²`, to be nonzero. -/
def halfSerreDecomposition (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0) :
    (ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i)) ≃ₗ[K] HalfSerre D q :=
  LinearEquiv.ofBijective (mulPowSum i (LinearMap.ker (halfSerreRemoveRight D q hfac i)))
    ⟨by
      refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
      have h := eq_zero_of_sum_mul_halfSerreGenerator_pow_eq_zero hfac hgeom
        (c := c.mapRange Subtype.val rfl) (fun n => by simp)
        (by rwa [Finsupp.sum_mapRange_index (by simp), ← mulPowSum_apply])
      ext n
      simpa using DFunLike.congr_fun h n,
    fun y => by
      obtain ⟨c, rfl⟩ := exists_eq_sum_mul_halfSerreGenerator_pow hfac i y
      exact ⟨c, (mulPowSum_apply _ c).symm⟩⟩

/-- The decomposition sends `c` to `∑ₙ cₙ θᵢⁿ`. -/
@[simp]
theorem halfSerreDecomposition_apply (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0)
    (c : ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i)) :
    halfSerreDecomposition D q hfac i hgeom c =
      c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n :=
  mulPowSum_apply _ c

/-- The inverse of the decomposition reads off the single component of `c θᵢⁿ`, `c ∈ ker Rᵢ`. -/
@[simp]
theorem halfSerreDecomposition_symm_mul_halfSerreGenerator_pow (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0) {c : HalfSerre D q}
    (hc : c ∈ LinearMap.ker (halfSerreRemoveRight D q hfac i)) (n : ℕ) :
    (halfSerreDecomposition D q hfac i hgeom).symm (c * halfSerreGenerator D q i ^ n) =
      Finsupp.single n ⟨c, hc⟩ := by
  rw [LinearEquiv.symm_apply_eq, halfSerreDecomposition_apply, Finsupp.sum_single_index (by simp)]

omit [DecidableEq I] in
include hfac in
/-- Right multiplication by `θᵢ` is injective on the Serre half algebra, provided the quantum
factorials in `hfac` and the geometric sums `1 + t + ⋯ + tⁿ`, `t = χ i i = qᵢ²`, are nonzero: under
the decomposition `H = ⊕ₙ Cᵢ θᵢⁿ` it is the shift of the exponents by one. -/
theorem isRightRegular_halfSerreGenerator (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0) :
    IsRightRegular (halfSerreGenerator D q i) := by
  classical
  let e := halfSerreDecomposition D q hfac i hgeom
  have h (c) : e c * halfSerreGenerator D q i = e (c.mapDomain (· + 1)) := by
    simp only [e, halfSerreDecomposition_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum_mul]
    simp only [pow_succ, mul_assoc]
  intro x y hxy
  obtain ⟨c, rfl⟩ := e.surjective x
  obtain ⟨c', rfl⟩ := e.surjective y
  simp only [h] at hxy
  rw [Finsupp.mapDomain_injective (add_left_injective 1) (e.injective hxy)]

end TauCeti
