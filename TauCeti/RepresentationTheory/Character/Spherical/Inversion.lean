/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Spherical.Orthogonality
public import TauCeti.RepresentationTheory.HeckeAlgebra.FixedDimension

/-!
# Fourier inversion and Plancherel for spherical functions

Let `K` be a subgroup of a finite group `G` and `k` an algebraically closed field in which `|G|`
is nonzero. If every irreducible representation has a `K`-fixed space of dimension at most one,
which by `Subgroup.isGelfandPair_iff_finrank_invariants_le_one` means that `(G, K)` is a Gelfand
pair, then the
spherical functions `ω_π` of a complete family of irreducible representations expand every
bi-`K`-invariant function:

`f = ∑_π (dim π) c_π(f) ω_π`, where `c_π(f) = |G|⁻¹ ∑_y f(y) ω_π(y⁻¹)`.

Over `ℂ` the coefficient is the Hermitian pairing `⟨f, ω_π⟩_G = |G|⁻¹ ∑_y f(y) conj(ω_π(y))`,
and the expansion gives the Plancherel formula

`|G|⁻¹ ∑_x |f(x)|² = ∑_π (dim π) |⟨f, ω_π⟩_G|²`.

The key step is that a spherical function with fixed space of dimension at most one is an
eigenfunction of convolution by right-`K`-invariant functions, by the spherical product formula
`Representation.sphericalFunction_product_formula`. The expansion then follows from the
decomposition `∑_π (dim π) (χ_π ⋆ f) = f` of
`TauCeti.sum_finrank_smul_normalizedConvolution_character`, since `χ_π ⋆ f = ω_π ⋆ f` for a
left-`K`-invariant `f`.

## Main results

* `Representation.normalizedConvolution_sphericalFunction_eq_smul`: `ω_π ⋆ f = c_π(f) ω_π` for
  right-`K`-invariant `f`, when the `K`-fixed space of `π` has dimension at most one.
* `TauCeti.sum_smul_sphericalFunction`: the spherical Fourier inversion formula, with
  `Subgroup.IsGelfandPair.sum_smul_sphericalFunction` its form for a Gelfand pair.
* `TauCeti.inv_card_mul_sum_norm_sq_eq_sum_finrank_mul_norm_sq`: the Plancherel formula over `ℂ`.

## Reference

I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., VII.1, (1.9)–(1.10).
-/

public section

open Module TauCeti

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (K : Subgroup G) [Fintype K]

/-- **Spherical functions are eigenfunctions of convolution.** If the `K`-fixed space of `ρ` has
dimension at most one and `f` is right `K`-invariant, then convolving the spherical function of
`ρ` on the right by `f` scales it by `|G|⁻¹ ∑_y f(y) ω(y⁻¹)`. -/
theorem normalizedConvolution_sphericalFunction_eq_smul
    (h : finrank k (invariants (ρ.comp K.subtype)) ≤ 1) {f : G → k}
    (hf : ∀ x, ∀ a ∈ K, f (x * a) = f x) :
    normalizedConvolution (ρ.sphericalFunction K) f =
      ((Fintype.card G : k)⁻¹ * ∑ y, f y * ρ.sphericalFunction K y⁻¹) •
        ρ.sphericalFunction K := by
  by_cases hK : (Fintype.card K : k) = 0
  · have : ρ.sphericalFunction K = 0 := funext fun x ↦ by simp [sphericalFunction_apply, hK]
    simp [this]
  funext x
  rw [Pi.smul_apply, smul_eq_mul, normalizedConvolution_apply, countingConvolution_apply,
    mul_assoc]
  congr 1
  have hterm (a : K) : ∑ y, ρ.sphericalFunction K (x * a * y⁻¹) * f y =
      ∑ y, ρ.sphericalFunction K (x * y⁻¹) * f y :=
    Fintype.sum_equiv (Equiv.mulRight (a : G)⁻¹) _ _ fun y ↦ by
      simp [mul_assoc, hf y _ (inv_mem a.property)]
  calc ∑ y, ρ.sphericalFunction K (x * y⁻¹) * f y
      = (Fintype.card K : k)⁻¹ * ∑ a : K, ∑ y, ρ.sphericalFunction K (x * a * y⁻¹) * f y := by
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK]
    _ = ∑ y, ((Fintype.card K : k)⁻¹ * ∑ a : K, ρ.sphericalFunction K (x * a * y⁻¹)) * f y := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_assoc, Finset.sum_mul]
    _ = (∑ y, f y * ρ.sphericalFunction K y⁻¹) * ρ.sphericalFunction K x := by
        simp_rw [ρ.sphericalFunction_product_formula K h, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by ring

end Representation

namespace TauCeti

section Field

variable {k G : Type*} [Field k] [Group G] [Fintype G] [IsAlgClosed k] {K : Subgroup G}
  [Fintype K] {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

/-- **Spherical Fourier inversion.** Let `ρ` be a complete family of pairwise inequivalent
irreducible representations over an algebraically closed field in which `|G|` is nonzero, each
with a `K`-fixed space of dimension at most one. Then every bi-`K`-invariant function is
expanded by the spherical functions:

`f = ∑ᵢ dim(Vᵢ) (|G|⁻¹ ∑_y f(y) ωᵢ(y⁻¹)) ωᵢ`. -/
theorem sum_smul_sphericalFunction (hG : (Fintype.card G : k) ≠ 0)
    (hK : ∀ i, finrank k (Representation.invariants ((ρ i).comp K.subtype)) ≤ 1) {f : G → k}
    (hf : K.BiInvariant f) :
    ∑ i, ((finrank k (V i) : k) * ((Fintype.card G : k)⁻¹ *
        ∑ y, f y * (ρ i).sphericalFunction K y⁻¹)) • (ρ i).sphericalFunction K = f := by
  conv_rhs => rw [← sum_finrank_smul_normalizedConvolution_character ρ hind hcard hG f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul, ← (ρ i).normalizedConvolution_sphericalFunction_eq_smul K (hK i)
      fun x a ha ↦ hf.mul_right x ha,
    (ρ i).sphericalFunction_eq_normalizedConvolution K hG, normalizedConvolution_assoc,
    hf.isHeckeFunction.normalizedConvolution_smul_indicator_one_left hG rfl]

end Field

section Complex

variable {G : Type*} [Group G] [Fintype G] {K : Subgroup G} [Fintype K] {ι : Type*} [Fintype ι]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

/-- **Plancherel formula for spherical functions.** Let `ρ` be a complete family of pairwise
inequivalent irreducible complex representations, each with a `K`-fixed space of dimension at
most one. Then every bi-`K`-invariant complex function `f` satisfies

`|G|⁻¹ ∑_x |f(x)|² = ∑ᵢ dim(Vᵢ) |⟨f, ωᵢ⟩_G|²`, where
`⟨f, ωᵢ⟩_G = |G|⁻¹ ∑_y f(y) conj(ωᵢ(y))`. -/
theorem inv_card_mul_sum_norm_sq_eq_sum_finrank_mul_norm_sq
    (hK : ∀ i, finrank ℂ (Representation.invariants ((ρ i).comp K.subtype)) ≤ 1) {f : G → ℂ}
    (hf : K.BiInvariant f) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 = ∑ i, finrank ℂ (V i) *
      ‖(Fintype.card G : ℂ)⁻¹ * ∑ y, f y * starRingEnd ℂ ((ρ i).sphericalFunction K y)‖ ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ι → ℂ, ∀ i, (Fintype.card G : ℂ)⁻¹ *
      ∑ y, f y * starRingEnd ℂ ((ρ i).sphericalFunction K y) = c i :=
    ⟨_, fun _ ↦ rfl⟩
  have hinv := sum_smul_sphericalFunction ρ hind hcard
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hK hf
  simp_rw [← Representation.conj_sphericalFunction, hc] at hinv
  have hconj (x : G) : starRingEnd ℂ (f x) =
      ∑ i, (finrank ℂ (V i) : ℂ) * starRingEnd ℂ (c i) *
        starRingEnd ℂ ((ρ i).sphericalFunction K x) := by
    conv_lhs => rw [← hinv]
    simp [Finset.sum_apply, map_sum, mul_assoc]
  have key : (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * starRingEnd ℂ (f x) =
      ∑ i, (finrank ℂ (V i) : ℂ) * (c i * starRingEnd ℂ (c i)) := by
    calc _ = ∑ i, (finrank ℂ (V i) : ℂ) * starRingEnd ℂ (c i) * ((Fintype.card G : ℂ)⁻¹ *
          ∑ x, f x * starRingEnd ℂ ((ρ i).sphericalFunction K x)) := by
          simp_rw [hconj, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [hc]; ring
  simp_rw [hc]
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj'] using key

end Complex

end TauCeti

namespace Subgroup

universe u

variable {k : Type u} {G : Type*} [Field k] [Group G] [Fintype G] [IsAlgClosed k]
  {K : Subgroup G} [Fintype K] {ι : Type*} [Fintype ι] {V : ι → Type u}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- **Spherical Fourier inversion for a Gelfand pair.** If `(G, K)` is a Gelfand pair over an
algebraically closed field in which `|G|` is nonzero, the spherical functions of a complete family
of pairwise inequivalent irreducible representations expand every bi-`K`-invariant function:

`f = ∑ᵢ dim(Vᵢ) (|G|⁻¹ ∑_y f(y) ωᵢ(y⁻¹)) ωᵢ`. -/
theorem IsGelfandPair.sum_smul_sphericalFunction (h : K.IsGelfandPair k)
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (hG : (Fintype.card G : k) ≠ 0) {f : G → k}
    (hf : K.BiInvariant f) :
    ∑ i, ((finrank k (V i) : k) * ((Fintype.card G : k)⁻¹ *
        ∑ y, f y * (ρ i).sphericalFunction K y⁻¹)) • (ρ i).sphericalFunction K = f :=
  TauCeti.sum_smul_sphericalFunction ρ hind hcard hG
    (fun i ↦ h.finrank_invariants_le_one hG (ρ i)) hf

end Subgroup
