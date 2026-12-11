/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Nebentypus

/-!
# Galois conjugation of Satake parameters

Conjugating the coefficients of a newform conjugates the roots of its local Hecke polynomial
with their multiplicities. This includes the zero parameter at a prime dividing the level.
Any two extensions of a coefficient-field embedding therefore give the same multiset for
its conjugate newform.

## Provenance

David Roe formalized newform Satake parameters in
[Tau Ceti #11415](https://github.com/TauCetiProject/TauCeti/pull/11415).
Xiangmiao Yin used the map on roots of the local Hecke polynomial to prove
how coefficient embeddings map Satake parameters with their multiplicities.
-/

public section

open UpperHalfPlane TauCeti Polynomial

namespace HeckeRing.GL2.Newform

variable {N M : ℕ} [NeZero N] [NeZero M] {k : ℤ}

/-- Transport of the local Fourier coefficient and nebentypus value suffices to transport
the multiset of roots, even for newforms of different levels. -/
theorem satakeParameters_eq_map_of_coeff_eq_map_of_dirichletLift_eq_map
    {f : Newform N k} {g : Newform M k} (σ : ℂ →+* ℂ) (p : ℕ)
    (ha : (qExpansion 1 g.toCuspForm).coeff p = σ ((qExpansion 1 f.toCuspForm).coeff p))
    (hχ : g.dirichletLift p = σ (f.dirichletLift p)) :
    g.satakeParameters p = (f.satakeParameters p).map σ := by
  rw [g.satakeParameters_def, f.satakeParameters_def, ← (IsAlgClosed.splits _).roots_map σ]
  simp [ha, hχ]

/-- Coefficientwise conjugate newforms have conjugate multisets of Satake parameters.
At bad primes this includes the zero root with its multiplicity. -/
theorem satakeParameters_eq_map_of_qExpansion_coeff_eq_map {f g : Newform N k} (σ : ℂ →+* ℂ)
    (h : ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n = σ ((qExpansion 1 f.toCuspForm).coeff n))
    (p : ℕ) : g.satakeParameters p = (f.satakeParameters p).map σ := by
  apply satakeParameters_eq_map_of_coeff_eq_map_of_dirichletLift_eq_map σ p
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp only [CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map N),
        map_zero]
    · exact h ⟨p, hp⟩
  let e := σ.comp ((CoefficientField f).val : CoefficientField f →+* ℂ)
  have he (n : ℕ+) : (qExpansion 1 g.toCuspForm).coeff n =
      e ⟨_, coeff_mem_CoefficientField f n⟩ := by
    simpa only [e, RingHom.comp_apply, AlgHom.coe_toRingHom, IntermediateField.val_mk] using h n
  have hχ : g.dirichletLift = f.dirichletLift.ringHomComp σ := by
    refine MulChar.ext fun u ↦ ?_
    simpa only [dirichletLift_def, MulChar.ringHomComp_apply, MulChar.ofUnitHom_coe,
      e, RingHom.comp_apply, AlgHom.coe_toRingHom, IntermediateField.val_mk] using
      χ_apply_eq_map_of_qExpansion_coeff_eq_map (f := f) (g := g) e
        (S := ∅) (fun n _ _ ↦ he n) u
  rw [hχ, MulChar.ringHomComp_apply]

/-- Two extensions of the same coefficient-field embedding give the same multiset of Satake
parameters. They agree on the coefficients of the local polynomial, so their images of its
roots agree with multiplicity. -/
theorem map_satakeParameters_eq_of_eqOn_coefficientField (f : Newform N k) {σ τ : ℂ →+* ℂ}
    (h : Set.EqOn σ τ (CoefficientField f : Set ℂ)) (p : ℕ) :
    (f.satakeParameters p).map σ = (f.satakeParameters p).map τ := by
  have ha : (qExpansion 1 f.toCuspForm).coeff p ∈ CoefficientField f := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map N)]
      exact (CoefficientField f).zero_mem
    · exact coeff_mem_CoefficientField f ⟨p, hp⟩
  rw [f.satakeParameters_def, ← (IsAlgClosed.splits _).roots_map σ,
    ← (IsAlgClosed.splits _).roots_map τ]
  simp [h ha, h (dirichletLift_mem_CoefficientField f p)]

/-! ### Checks -/

/-- For `Δ` at `p = 2` the local Hecke polynomial is `X² + 24X + 2048`: the Satake parameters have
sum `-24` and product `2048`. -/
example : discriminantNewform.satakeParameters 2 = (X ^ 2 + 24 * X + 2048 : ℂ[X]).roots ∧
    (discriminantNewform.satakeParameters 2).sum = -24 ∧
    (discriminantNewform.satakeParameters 2).prod = 2048 := by
  have ha : (qExpansion 1 discriminantNewform.toCuspForm).coeff 2 = -24 := by
    rw [coe_discriminantNewform, ModularForm.discriminant_qExpansion_coeff_two]
  have hc : discriminantNewform.dirichletLift ((2 : ℕ) : ZMod 1) * ((2 : ℕ) : ℂ) ^ ((12 : ℤ) - 1) =
      2048 := by
    rw [dirichletLift_apply_of_coprime _ (Nat.coprime_one_right 2), discriminantNewform_χ]
    norm_num
  refine ⟨?_, by rw [sum_satakeParameters, ha], by rw [prod_satakeParameters, hc]⟩
  rw [satakeParameters_def, ha, hc]
  congr 1
  simp only [map_neg, neg_mul, sub_neg_eq_add, map_ofNat]

/-- In weight one with `χ(p) = 1`, `aₚ = 0` gives the Satake parameters `i, -i` and the Satake
angle `π / 2`. -/
example (f : Newform N 1) {p : ℕ} (hp : p.Prime) (hχ : f.dirichletLift p = 1)
    (h₀ : (qExpansion 1 f.toCuspForm).coeff p = 0) :
    f.satakeParameters p = {Complex.I, -Complex.I} ∧
      f.satakeAngle hp (by simp [h₀]) (by simp [h₀]) = Real.pi / 2 :=
  ⟨(f.satakeParameters_eq_pair_iff p).mpr ⟨by simp [h₀], by simp [hχ]⟩, by simp [h₀]⟩

/-- In weight one with `χ(p) = 1`, `aₚ = 2` gives the repeated Satake parameter `1` and the Satake
angle `0`. -/
example (f : Newform N 1) {p : ℕ} (hp : p.Prime) (hχ : f.dirichletLift p = 1)
    (h₂ : (qExpansion 1 f.toCuspForm).coeff p = 2) :
    f.satakeParameters p = {1, 1} ∧
      f.satakeAngle hp (by simp [h₂, Complex.conj_ofNat]) (by simp [h₂]) = 0 :=
  ⟨(f.satakeParameters_eq_pair_iff p).mpr ⟨by rw [h₂]; norm_num, by simp [hχ]⟩, by simp [h₂]⟩

/-- In weight one a real coefficient `aₚ = 3` violates the Ramanujan bound `|aₚ| ≤ 2`, the
hypothesis of the Satake angle, and no angle `θ` has `3 = 2 cos θ`. -/
example (f : Newform N 1) {p : ℕ} (h₃ : (qExpansion 1 f.toCuspForm).coeff p = 3) :
    ¬ ‖(qExpansion 1 f.toCuspForm).coeff p‖ ≤ 2 * (p : ℝ) ^ ((((1 : ℤ) : ℝ) - 1) / 2) ∧
      ∀ θ : ℝ, (qExpansion 1 f.toCuspForm).coeff p ≠
        ((2 * (p : ℝ) ^ ((((1 : ℤ) : ℝ) - 1) / 2) * Real.cos θ : ℝ) : ℂ) := by
  have hr : (p : ℝ) ^ ((((1 : ℤ) : ℝ) - 1) / 2) = 1 := by simp
  rw [h₃, hr, mul_one]
  refine ⟨by norm_num, fun θ h ↦ ?_⟩
  have h' : (3 : ℝ) = 2 * Real.cos θ := by exact_mod_cast h
  linarith [Real.cos_le_one θ]

end HeckeRing.GL2.Newform
