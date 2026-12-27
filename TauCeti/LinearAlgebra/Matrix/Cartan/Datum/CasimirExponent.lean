/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

import TauCeti.Algebra.Group.Periods
import TauCeti.Data.Finsupp.Periods
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# The exponent of the quantum Casimir

On a vector of weight `λ` the quantum Casimir carries the factor `q^(f(λ))`, where `f : X → ℤ`
satisfies `f(λ) - f(λ - αᵢ) = 2⟨λ, dᵢhᵢ⟩`. We show that such an `f` exists for every Cartan datum
and that it is unique up to a constant on each coset of the root lattice. On the coset of `μ`, one
choice is `f(μ + β) = (β, β) + 2(ρ, β) + 2(μ, β)`, where `(αᵢ, ν) = ⟨ν, dᵢhᵢ⟩` and `(ρ, αᵢ) = dᵢ`.

## Main definitions

* `TauCeti.CartanDatum.IsCasimirExponent`: the condition on `f`.

## Main results

* `TauCeti.CartanDatum.exists_isCasimirExponent`: existence.
* `TauCeti.CartanDatum.IsCasimirExponent.sub_eq_sub`: uniqueness up to a constant on each coset.
* `TauCeti.CartanDatum.IsCasimirExponent.add_linearCombination_root`: the values on a coset.
* `TauCeti.CartanDatum.IsCasimirExponent.sub_zsmul_root`: the values along a root string.
* `TauCeti.CartanDatum.IsCasimirExponent.sub_pairing_add_one_zsmul_root`: invariance under the dot
  action of the simple reflections.
* `TauCeti.CartanDatum.IsCasimirExponent.lt_of_isDominant_add`: `f(μ) < f(λ)` for `λ ≠ μ` with
  `λ - μ` a sum of simple roots and `μ + λ` dominant.
* `TauCeti.CartanDatum.IsCasimirExponent.lt_of_isDominant`: the case of dominant `λ` and `μ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §6.1.
* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*, §4,
  arXiv:1506.00826.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The condition `f(λ) - f(λ - αᵢ) = 2⟨λ, dᵢhᵢ⟩` on the exponent of the quantum Casimir. -/
def IsCasimirExponent (f : X → ℤ) : Prop :=
  ∀ lam i, f lam - f (lam - D.root i) = 2 * D.pairing lam (D.simpleTorus i)

theorem isCasimirExponent_iff {f : X → ℤ} : D.IsCasimirExponent f ↔
    ∀ lam i, f lam - f (lam - D.root i) = 2 * D.pairing lam (D.simpleTorus i) :=
  Iff.rfl

/-- The exponent `(β, β) + 2(ρ, β) + 2(μ, β)` at `μ + β`, `β = ∑ cᵢ αᵢ`. -/
private noncomputable def cosetExponent (mu : X) (c : ι →₀ ℤ) : ℤ :=
  D.pairing (Finsupp.linearCombination ℤ D.root c) (Finsupp.linearCombination ℤ D.simpleTorus c) +
    2 * Finsupp.linearCombination ℤ (fun i => (D.symmetrizer i : ℤ)) c +
    2 * D.pairing mu (Finsupp.linearCombination ℤ D.simpleTorus c)

private theorem cosetExponent_sub (mu : X) (c : ι →₀ ℤ) (i : ι) :
    D.cosetExponent mu c - D.cosetExponent mu (c - Finsupp.single i 1) =
      2 * D.pairing (mu + Finsupp.linearCombination ℤ D.root c) (D.simpleTorus i) := by
  have h := D.pairing_root_linearCombination i c
  simp only [cosetExponent, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    Finsupp.linearCombination_single, one_smul, h, D.pairing_root_simpleTorus_self]
  ring

/-- Every Cartan datum has a Casimir exponent. -/
theorem exists_isCasimirExponent : ∃ f, D.IsCasimirExponent f := by
  let Q := LinearMap.range (Finsupp.linearCombination ℤ D.root)
  let s : X → X := fun lam => (Submodule.Quotient.mk (p := Q) lam).out
  have hs (lam : X) : ∃ c, Finsupp.linearCombination ℤ D.root c = lam - s lam :=
    (Submodule.Quotient.eq Q).mp (Quotient.out_eq _).symm
  choose c hc using hs
  refine ⟨fun lam => D.cosetExponent (s lam) (c lam), fun lam i => ?_⟩
  have hsi : s (lam - D.root i) = s lam := congrArg Quotient.out <|
    (Submodule.Quotient.eq Q).mpr ⟨-Finsupp.single i 1, by simp⟩
  have hci : c (lam - D.root i) = c lam - Finsupp.single i 1 := by
    apply D.linearIndependent_root
    rw [hc, map_sub, hc, hsi, Finsupp.linearCombination_single, one_smul]
    abel
  simp only [hsi, hci, cosetExponent_sub, hc, add_sub_cancel]

namespace IsCasimirExponent

variable {D} {f g : X → ℤ}

theorem add_root (hf : D.IsCasimirExponent f) (lam : X) (i : ι) :
    f (lam + D.root i) = f lam + 2 * D.pairing (lam + D.root i) (D.simpleTorus i) := by
  have h := hf (lam + D.root i) i
  rw [add_sub_cancel_right] at h
  linarith

theorem sub_root (hf : D.IsCasimirExponent f) (lam : X) (i : ι) :
    f (lam - D.root i) = f lam - 2 * D.pairing lam (D.simpleTorus i) := by
  linarith [hf lam i]

/-- Two Casimir exponents differ by a constant on each coset of the root lattice. -/
theorem sub_eq_sub (hf : D.IsCasimirExponent f) (hg : D.IsCasimirExponent g) {lam mu : X}
    (h : lam - mu ∈ AddSubgroup.closure (Set.range D.root)) : f lam - g lam = f mu - g mu := by
  have hle : AddSubgroup.closure (Set.range D.root) ≤ Function.periods (f - g) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine Function.mem_periods.mpr fun nu => ?_
    rw [Pi.sub_apply, Pi.sub_apply, hf.add_root, hg.add_root]
    ring
  simpa using Function.mem_periods.mp (hle h) mu

/-- The increment of a Casimir exponent along `β = ∑ cᵢ αᵢ`:
`f(μ + β) = f(μ) + (2μ + β, β) + 2(ρ, β)`. -/
theorem add_linearCombination_root (hf : D.IsCasimirExponent f) (mu : X) (c : ι →₀ ℤ) :
    f (mu + Finsupp.linearCombination ℤ D.root c) =
      f mu + D.pairing (mu + (mu + Finsupp.linearCombination ℤ D.root c))
          (Finsupp.linearCombination ℤ D.simpleTorus c) +
        2 * Finsupp.linearCombination ℤ (fun i => (D.symmetrizer i : ℤ)) c := by
  have key := Finsupp.eq_apply_zero_of_sub_single
    (fun c => f (mu + Finsupp.linearCombination ℤ D.root c) - D.cosetExponent mu c)
    (fun c i => by
      have h₁ := hf (mu + Finsupp.linearCombination ℤ D.root c) i
      have h₂ := D.cosetExponent_sub mu c i
      simp only [map_sub, Finsupp.linearCombination_single, one_smul, ← add_sub_assoc]
      linarith) c
  simp only [cosetExponent, map_zero, add_zero, mul_zero, sub_zero] at key
  simp only [map_add, LinearMap.add_apply]
  linarith

/-- The values along a root string: `f(λ - nαᵢ) = f(λ) - 2 dᵢ n (⟨λ, hᵢ⟩ - n + 1)` for every
integer `n`. -/
theorem sub_zsmul_root (hf : D.IsCasimirExponent f) (lam : X) (i : ι) (n : ℤ) :
    f (lam - n • D.root i) =
      f lam - 2 * D.symmetrizer i * n * (D.pairing lam (D.coroot i) - n + 1) := by
  have h := hf.add_linearCombination_root lam (Finsupp.single i (-n))
  simp only [Finsupp.linearCombination_single, neg_smul, ← sub_eq_add_neg, map_neg, map_zsmul,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    simpleTorus_def, map_nsmul] at h
  rw [h]
  simp only [smul_eq_mul, nsmul_eq_mul, D.pairing_root_coroot, D.cartan_apply_self]
  ring

/-- A Casimir exponent is invariant under the dot action of every simple reflection,
`sᵢ · λ = λ - (⟨λ, hᵢ⟩ + 1)αᵢ`. If `⟨λ, hᵢ⟩ = n ≥ 0`, then `sᵢ · λ` is the weight of the singular
vector `Fᵢ^(n+1) v_λ` in the Verma module `M(λ)`. -/
theorem sub_pairing_add_one_zsmul_root (hf : D.IsCasimirExponent f) (lam : X) (i : ι) :
    f (lam - (D.pairing lam (D.coroot i) + 1) • D.root i) = f lam := by
  rw [hf.sub_zsmul_root]
  ring

/-- If `μ + λ` is dominant and `λ - μ ≠ 0` is a sum of simple roots, then `f(μ) < f(λ)`. Indeed
`f(λ) - f(μ) = ∑ nᵢ dᵢ (⟨μ + λ, hᵢ⟩ + 2)` for `λ - μ = ∑ nᵢ αᵢ`. The weights `λ` and `μ` need not be
dominant. -/
theorem lt_of_isDominant_add (hf : D.IsCasimirExponent f) {lam mu : X}
    (hdom : D.IsDominant (mu + lam)) (h : lam - mu ∈ AddSubmonoid.closure (Set.range D.root))
    (hne : lam ≠ mu) : f mu < f lam := by
  rw [← SetLike.mem_coe, AddSubmonoid.closure_eq_zero_union] at h
  obtain h | h := h
  · exact absurd (Set.mem_singleton_iff.mp h) (sub_ne_zero.mpr hne)
  obtain ⟨c, hc0, hc⟩ :=
    AddSubsemigroup.exists_nonneg_linearCombination_eq_of_mem_closure_range ℤ (SetLike.mem_coe.mp h)
  obtain rfl : lam = mu + Finsupp.linearCombination ℤ D.root c := by rw [hc]; abel
  have hne' : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    simp at hne
  have hsum : 0 < ∑ i ∈ c.support, c i * (D.symmetrizer i *
      (D.pairing (mu + (mu + Finsupp.linearCombination ℤ D.root c)) (D.coroot i) + 2)) := by
    refine Finset.sum_pos (fun i hi => ?_) hne'
    have h₁ : 0 < c i := (hc0 i).lt_of_ne' (Finsupp.mem_support_iff.mp hi)
    have h₂ : (0 : ℤ) < D.symmetrizer i := mod_cast D.symmetrizer_pos i
    have h₃ := D.isDominant_iff.mp hdom i
    rw [D.coweight_def] at h₃
    exact mul_pos h₁ (mul_pos h₂ (by linarith))
  rw [hf.add_linearCombination_root, add_assoc, lt_add_iff_pos_right]
  convert hsum using 1
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, simpleTorus_def,
    map_nsmul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_eq_mul, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Casimir exponents are strictly increasing on dominant weights**: if `λ ≠ μ` are dominant and
`λ - μ` is a sum of simple roots, then `f(μ) < f(λ)`. -/
theorem lt_of_isDominant (hf : D.IsCasimirExponent f) {lam mu : X} (hlam : D.IsDominant lam)
    (hmu : D.IsDominant mu) (h : lam - mu ∈ AddSubmonoid.closure (Set.range D.root))
    (hne : lam ≠ mu) : f mu < f lam :=
  hf.lt_of_isDominant_add (hmu.add hlam) h hne

end IsCasimirExponent

end TauCeti.CartanDatum
