/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound
import TauCeti.LinearAlgebra.LinearIndependent.Extend

/-!
# Lower bounds for nearly spanning families in twisted lattices

A nearly spanning independent family can be completed to a basis using short auxiliary
vectors. The bound on the missing dimension limits the cost of their lengths and denominators.
A height bound on the ratio of lift determinants then gives a lower bound for the original
family's logarithmic squared covolume plus twice its index.

The scales and comparison follow `New.Data.integral_forms_long` in
`grh/src/New/Determinant/Twist/LongForms.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

namespace TauCeti.TwistedLattice

open Module PrimePadicIso Set

/-- Suppose an independent family misses at most `4 / b²` of the dimension of the twisted
lattice. Auxiliary vectors that span modulo this family have conjugated squared lengths at
most `exp (2 * x₁² * b²)` and, under the chosen lifts, are integral after scaling by a scalar
whose inverse squared norm has height at most `b`. At scales `2 ≤ x₁`, `x₁ ^ 6 ≤ b ≤ E`,
if the determinant ratio has height at most `d * (b + E - H)`, the original family's
covolume budget plus twice its index budget is at least
`d * (H - 3 * E)`. For the theta-lift application, `H` is the main amount and `E` is
`f * a * (log b)^4`. -/
theorem covolume_add_two_mul_index_ge_of_near_spanning {T C V I : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Fintype I] [DecidableEq I] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) {y : I → V} (hy : LinearIndependent ℂ y)
    {c δ b x₁ E H : ℝ} (hx₁ : 2 ≤ x₁) (hb : x₁ ^ 6 ≤ b) (hE : b ≤ E)
    (hnear : (1 - 4 / b ^ 2) * (finrank ℂ V : ℝ) ≤ Fintype.card I)
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : T → ℂˣ) (href : Function.Injective (L.lift 1))
    (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    {A : Set V} (hspan : Submodule.span ℂ (range y ∪ A) = ⊤)
    (hint : ∀ v ∈ A, ∀ u ι (hu : L.allowed u ι.primeIndex),
      L.lift u ((γ u : ℂ) • v) ∈ L.integral u ι hu)
    (hshort : ∀ v ∈ A, ∀ σ : ℂ ≃+* ℂ, L.normSqAt σ v ≤ Real.exp (2 * x₁ ^ 2 * b ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ (t ι) : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) b)
    (hratio : HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
      (finrank ℂ V * (b + E - H))) :
    finrank ℂ V * (H - 3 * E) ≤ c + 2 * δ := by
  classical
  let g : I ⊕ A → V := Sum.elim y Subtype.val
  have hg : Submodule.span ℂ (range g) = ⊤ := by
    simpa only [g, Sum.elim_range, Subtype.range_coe] using hspan
  obtain ⟨J, hj, htop⟩ := hy.exists_linearIndependent_sumElim hg
  let e := Basis.mk hj htop.ge
  let : Finite (I ⊕ J) := Module.Finite.finite_basis e
  let : Finite J := Finite.of_injective (Sum.inr : J → I ⊕ J) Sum.inr_injective
  let : Fintype J := Fintype.ofFinite J
  have hA (j : J) : e (Sum.inr j) ∈ A := by
    rw [Basis.mk_apply, Sum.elim_inr]
    rcases hjval : (j : I ⊕ A) with i | a
    · -- An original vector cannot occur again in the added block of an independent family.
      have heq : Sum.elim y (fun j : J ↦ g j) (Sum.inl i) =
          Sum.elim y (fun j : J ↦ g j) (Sum.inr j) := by simp [g, hjval]
      exact (Sum.inl_ne_inr (hj.injective heq)).elim
    · simpa only [g, hjval, Sum.elim_inr] using a.property
  have hleft : e ∘ Sum.inl = y := by ext i; simp [e]
  have hprod := CovolumeLE.add_two_mul_index_nonneg (hleft.symm ▸ hc) (hleft.symm ▸ hindex)
    t ht (γ ∘ t) href hinj
    (fun ι j ↦ hint _ (hA j) (t ι) ι.conj (by simpa using ht ι))
    (fun ι j ↦ hint _ (hA j) (t ι) ι (ht ι)) (fun σ j ↦ hshort _ (hA j) σ) hdenom hratio
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hprod
  have hd : (finrank ℂ V : ℝ) = Fintype.card I + Fintype.card J := by
    rw [finrank_eq_card_basis e, Fintype.card_sum, Nat.cast_add]
  have h64 : 64 ≤ b := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hx₁ 6
    norm_num at h
    exact h.trans hb
  have hb₀ : 0 < b := by positivity
  have hmissing : (Fintype.card J : ℝ) ≤ 4 / b ^ 2 * finrank ℂ V := by
    linarith only [hnear, hd]
  have hscale : 16 * x₁ ^ 2 ≤ b := calc
    _ ≤ x₁ ^ 4 * x₁ ^ 2 := by
      have h₄ := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hx₁ 4
      norm_num at h₄
      exact mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
    _ = x₁ ^ 6 := by ring
    _ ≤ b := hb
  have hcost : 4 / b ^ 2 * (2 * x₁ ^ 2 * b ^ 2 + b) ≤ E := by
    calc
      _ = 8 * x₁ ^ 2 + 4 / b := by field_simp; ring
      _ ≤ b := by
        have : 4 / b ≤ b / 2 := (div_le_iff₀ hb₀).2 (by nlinarith)
        linarith
      _ ≤ E := hE
  have hbudget := mul_le_mul_of_nonneg_right hmissing (by positivity : 0 ≤ 2 * x₁ ^ 2 * b ^ 2 + b)
  have hcost' := mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α := ℝ) (finrank ℂ V))
  nlinarith only [hprod, hbudget, hcost',
    mul_nonneg (Nat.cast_nonneg (finrank ℂ V)) (sub_nonneg.mpr hE)]

end TauCeti.TwistedLattice
