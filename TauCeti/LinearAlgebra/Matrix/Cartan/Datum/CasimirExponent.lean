/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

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
* `TauCeti.CartanDatum.IsCasimirExponent.sub_nsmul_root`: the values along a root string. In
  particular `f(λ) = f(λ - (n + 1)αᵢ)` if `⟨λ, hᵢ⟩ = n`.
* `TauCeti.CartanDatum.IsCasimirExponent.lt_of_isDominant`: `f(μ) < f(λ)` for dominant `λ ≠ μ`
  with `λ - μ` a sum of simple roots.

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

private theorem pairing_root_linearCombination (i : ι) (c : ι →₀ ℤ) :
    D.pairing (D.root i) (Finsupp.linearCombination ℤ D.simpleTorus c) =
      D.pairing (Finsupp.linearCombination ℤ D.root c) (D.simpleTorus i) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single j n => simp [D.pairing_root_simpleTorus_comm i j]

private theorem pairing_root_degreeTorus (i : ι) (c : ι →₀ ℕ) :
    D.pairing (D.root i) (D.degreeTorus c) =
      D.pairing (Finsupp.linearCombination ℕ D.root c) (D.simpleTorus i) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [D.degreeTorus_add, map_add, LinearMap.add_apply, ha, hb]
  | single j n => simp [D.pairing_root_simpleTorus_comm i j]

private theorem pairing_degreeTorus_nonneg {lam : X} (h : D.IsDominant lam) (c : ι →₀ ℕ) :
    0 ≤ D.pairing lam (D.degreeTorus c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [D.degreeTorus_add, map_add]; exact add_nonneg ha hb
  | single i n =>
    have := D.isDominant_iff.mp h i
    rw [D.coweight_def] at this
    rw [D.degreeTorus_single, simpleTorus_def, map_nsmul, map_nsmul]
    exact nsmul_nonneg (nsmul_nonneg this _) _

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
  obtain ⟨b, rfl⟩ : ∃ b, lam = mu + b := ⟨lam - mu, by abel⟩
  rw [add_sub_cancel_left] at h
  induction h using AddSubgroup.closure_induction generalizing mu with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    rw [hf.add_root, hg.add_root]
    ring
  | zero => simp
  | add a b _ _ ha hb => rw [← add_assoc, hb, ha]
  | neg a _ ha => simpa using (ha (mu := mu + -a)).symm

/-- The values along a root string: `f(λ - nαᵢ) = f(λ) - 2 dᵢ n (⟨λ, hᵢ⟩ - n + 1)`. -/
theorem sub_nsmul_root (hf : D.IsCasimirExponent f) (lam : X) (i : ι) (n : ℕ) :
    f (lam - n • D.root i) =
      f lam - 2 * D.symmetrizer i * n * (D.pairing lam (D.coroot i) - n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← sub_sub, hf.sub_root, ih, simpleTorus_def, map_nsmul,
      D.pairing_sub_nsmul_root_coroot_self]
    push_cast
    ring

/-- If `⟨λ, hᵢ⟩ = n ≥ 0`, then `f` agrees at `λ` and at the weight `λ - (n + 1)αᵢ` of the
singular vector `Fᵢ^(n+1) v_λ`. -/
theorem sub_succ_nsmul_root (hf : D.IsCasimirExponent f) {lam : X} {i : ι} {n : ℕ}
    (hn : D.pairing lam (D.coroot i) = n) : f (lam - (n + 1) • D.root i) = f lam := by
  rw [hf.sub_nsmul_root, hn]
  push_cast
  ring

private theorem add_linearCombination_root_step (hf : D.IsCasimirExponent f) (mu : X)
    (c : ι →₀ ℕ) (i : ι)
    (h : f (mu + Finsupp.linearCombination ℕ D.root c) =
      f mu + D.pairing (mu + (mu + Finsupp.linearCombination ℕ D.root c)) (D.degreeTorus c) +
        2 * (Finsupp.linearCombination ℕ D.symmetrizer c : ℕ)) :
    f (mu + Finsupp.linearCombination ℕ D.root (c + Finsupp.single i 1)) =
      f mu + D.pairing (mu + (mu + Finsupp.linearCombination ℕ D.root (c + Finsupp.single i 1)))
          (D.degreeTorus (c + Finsupp.single i 1)) +
        2 * (Finsupp.linearCombination ℕ D.symmetrizer (c + Finsupp.single i 1) : ℕ) := by
  have h₁ : Finsupp.linearCombination ℕ D.root (c + Finsupp.single i 1) =
      Finsupp.linearCombination ℕ D.root c + D.root i := by simp
  have h₂ : D.degreeTorus (c + Finsupp.single i 1) = D.degreeTorus c + D.simpleTorus i := by simp
  have h₃ : Finsupp.linearCombination ℕ D.symmetrizer (c + Finsupp.single i 1) =
      Finsupp.linearCombination ℕ D.symmetrizer c + D.symmetrizer i := by simp
  have h₄ := D.pairing_root_degreeTorus i c
  have h₅ := D.pairing_root_simpleTorus_self i
  rw [h₁, h₂, h₃, ← add_assoc mu, hf.add_root, h]
  generalize Finsupp.linearCombination ℕ D.root c = b at h₄ ⊢
  generalize D.degreeTorus c = t at h₄ ⊢
  simp only [map_add, LinearMap.add_apply, Nat.cast_add]
  linarith

/-- The increment of a Casimir exponent along `β = ∑ nᵢ αᵢ` with `nᵢ ≥ 0`:
`f(μ + β) = f(μ) + (2μ + β, β) + 2(ρ, β)`. -/
theorem add_linearCombination_root (hf : D.IsCasimirExponent f) (mu : X) (c : ι →₀ ℕ) :
    f (mu + Finsupp.linearCombination ℕ D.root c) =
      f mu + D.pairing (mu + (mu + Finsupp.linearCombination ℕ D.root c)) (D.degreeTorus c) +
        2 * (Finsupp.linearCombination ℕ D.symmetrizer c : ℕ) := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add i n c _ hn ih =>
    clear hn
    rw [add_comm (Finsupp.single i n) c]
    induction n with
    | zero => simpa using ih
    | succ n hn =>
      rw [Finsupp.single_add, ← add_assoc]
      exact hf.add_linearCombination_root_step mu _ i hn

/-- **Casimir exponents are strictly increasing on dominant weights**: if `λ ≠ μ` are dominant and
`λ - μ` is a sum of simple roots, then `f(μ) < f(λ)`. Indeed
`f(λ) - f(μ) = ∑ nᵢ dᵢ (⟨λ, hᵢ⟩ + ⟨μ, hᵢ⟩ + 2)` for `λ - μ = ∑ nᵢ αᵢ`. -/
theorem lt_of_isDominant (hf : D.IsCasimirExponent f) {lam mu : X} (hlam : D.IsDominant lam)
    (hmu : D.IsDominant mu) (h : lam - mu ∈ AddSubmonoid.closure (Set.range D.root))
    (hne : lam ≠ mu) : f mu < f lam := by
  rw [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
    Finsupp.mem_span_range_iff_exists_finsupp] at h
  obtain ⟨c, hc⟩ := h
  rw [← Finsupp.linearCombination_apply] at hc
  obtain rfl : lam = mu + Finsupp.linearCombination ℕ D.root c := by rw [hc]; abel
  have hc0 : c ≠ 0 := by rintro rfl; simp at hne
  have h₁ : 0 ≤ D.pairing (mu + (mu + Finsupp.linearCombination ℕ D.root c)) (D.degreeTorus c) :=
    D.pairing_degreeTorus_nonneg (hmu.add hlam) c
  have h₂ : Finsupp.linearCombination ℕ D.symmetrizer c ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hc0
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact fun h0 => mul_ne_zero hi (D.symmetrizer_pos i).ne'
      (Finset.sum_eq_zero_iff.mp h0 i (Finsupp.mem_support_iff.mpr hi))
  rw [hf.add_linearCombination_root]
  omega

end IsCasimirExponent

end TauCeti.CartanDatum
