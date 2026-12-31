/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Raising
import TauCeti.NumberTheory.DirichletCharacter.Dilation
import TauCeti.NumberTheory.FactorPairs
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Positive
import TauCeti.Data.ZMod.MulCastHom
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The weight-one character span and congruence-lattice series

A form on Γ₁(N) is in the span of the raised weight-one character Eisenstein series
exactly when its restriction to Γ(N) is a weighted lattice series.

The Fourier expansion of a lattice series at period N involves a sum over c k = N n
for the coefficient of qⁿ. Group these pairs by g = gcd(c,N). Writing c = g x and
k = (N/g) y gives a divisor sum over x y = n with weights modulo M = N/g and g.
Expand each variable in dilated primitive characters. Their conductor and dilation
products divide M and g respectively, so the resulting index has level dividing N.
Taking the odd part keeps precisely the pairs of opposite parity.

This uses the row transform of `qExpansion_weightedE1MF_coeff` and the normalization
of `CharIndex.qExpansion_weightOneForm_coeff`. See Diamond–Shurman, *A First Course
in Modular Forms*, §4.8 for the weight-one lattice series.
-/

public noncomputable section

open Matrix.SpecialLinearGroup CongruenceSubgroup ZMod Finset
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauCeti.EisensteinSeries

variable {N M L : ℕ} [NeZero N]

private def coeffs (N : ℕ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) 1 →ₗ[ℂ] (ℕ+ → ℂ) :=
  LinearMap.pi fun n ↦ (PowerSeries.coeff (n : ℕ)).comp
    (ModularForm.qExpansionLinearMap one_pos (one_mem_strictPeriods_Gamma1_map N) 1)

omit [NeZero N] in
private lemma coeffs_apply (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) (n : ℕ+) :
    coeffs N f n = (qExpansion 1 f).coeff n := by
  simp [coeffs, ModularForm.qExpansionLinearMap_apply]

private def sequences (N : ℕ) [NeZero N] : Submodule ℂ (ℕ+ → ℂ) :=
  (Submodule.span ℂ (Set.range CharIndex.weightOneForm)).map (coeffs N)

/-- The divisor sums of the odd part of a two-variable weight. -/
private def oddSums (M L : ℕ) : Matrix (ZMod M) (ZMod L) ℂ →ₗ[ℂ] (ℕ+ → ℂ) where
  toFun F n := ∑ p ∈ (n : ℕ).divisorsAntidiagonal,
    (F p.1 p.2 - F (-↑p.1) (-↑p.2))
  map_add' F G := by
    funext n
    simp only [Pi.add_apply, Matrix.add_apply, add_sub_add_comm, sum_add_distrib]
  map_smul' a F := by
    funext n
    simp [mul_sub, mul_sum]

private lemma oddSums_mem (h : M * L ∣ N) (F : Matrix (ZMod M) (ZMod L) ℂ) :
    oddSums M L F ∈ sequences N := by
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_right_dvd h)
  have : NeZero L := NeZero.of_dvd (dvd_of_mul_left_dvd h)
  have hle : Submodule.map₂ (vecMulVecBilin ℂ ℂ) ⊤ ⊤ ≤
      (sequences N).comap (oddSums M L) := by
    rw [← DirichletCharacter.span_dilate_eq_top (N := M) (K := ℂ),
      ← DirichletCharacter.span_dilate_eq_top (N := L) (K := ℂ),
      Submodule.map₂_span_span, Submodule.span_le, Set.image2_subset_iff]
    rintro _ ⟨u, d, hd, ψ, hψ, rfl⟩ _ ⟨v, e, he, φ, hφ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, vecMulVecBilin_apply_apply]
    have hsum : oddSums M L (Matrix.vecMulVec (ψ.dilate M d) (φ.dilate L e)) =
        (1 - ψ (-1) * φ (-1)) • fun n : ℕ+ ↦
          if d * e ∣ (n : ℕ) then DirichletCharacter.twistedDivisorSum 0 ψ φ (n / (d * e))
          else 0 := by
      funext n
      simp only [oddSums, Matrix.vecMulVec_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
        smul_eq_mul, ← ψ.sum_dilate_mul_dilate φ hd he, mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [ψ.dilate_neg hd, φ.dilate_neg he]
      ring
    rw [hsum]
    have hp := (ψ.mul φ).even_or_odd
    rw [DirichletCharacter.Even, DirichletCharacter.Odd, DirichletCharacter.mul_apply_neg_one] at hp
    rcases hp with hp | hp
    · simp [hp]
    · have hlev : d * e * (u * v) ∣ N := by
        rw [mul_comm (d * e), mul_mul_mul_comm]
        exact (Nat.mul_dvd_mul hd he).trans h
      let a : CharIndex N 1 := ⟨u, v, d * e, ψ, φ, hψ, hφ, by simpa using hp, hlev⟩
      refine Submodule.smul_mem _ _ (Submodule.mem_map.mpr
        ⟨a.weightOneForm, Submodule.subset_span ⟨a, rfl⟩, ?_⟩)
      funext n
      rw [coeffs_apply, a.qExpansion_weightOneForm_coeff n.ne_zero]
  apply Submodule.mem_comap.mp
  apply hle
  refine Matrix.induction_on F (fun _ _ ↦ add_mem) fun i j c ↦ ?_
  rw [← mul_one c, ← smul_eq_mul, ← Matrix.smul_single, Matrix.single_eq_single_vecMulVec_single,
    ← vecMulVecBilin_apply_apply ℂ ℂ]
  exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top)

/-- The odd part of a residue weight on the factor pairs of N n gives, as n varies,
a linear combination of the positive coefficient sequences of character series. -/
private lemma oddSums_mul_index_mem (F : ZMod N → ZMod N → ℂ) :
    (fun n : ℕ+ ↦ ∑ p ∈ (N * (n : ℕ)).divisorsAntidiagonal,
      (F p.1 p.2 - F (-↑p.1) (-↑p.2))) ∈ sequences N := by
  classical
  simp_rw [Nat.sum_divisorsAntidiagonal_mul_eq_sum_divisors N _
    (fun x y ↦ F x y - F (-↑x) (-↑y))]
  rw [← Finset.sum_fn _ (fun g (n : ℕ+) ↦ ∑ p ∈ (n : ℕ).divisorsAntidiagonal
    with p.1.Coprime (N / g), (F ↑(g * p.1) ↑(N / g * p.2) - F (-↑(g * p.1)) (-↑(N / g * p.2))))]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  let m := N / g
  have h : m * g = N := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hg)
  have h' : g * m = N := (mul_comm _ _).trans h
  let A : Matrix (ZMod m) (ZMod g) ℂ := Matrix.of fun x y ↦
    if IsUnit x then F (mulCastHom g h x) (mulCastHom m h' y) else 0
  convert oddSums_mem h.dvd A using 1
  funext n
  rw [sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  have hm {a b : ℕ} (hab : a * b = N) (x : ℕ) :
      mulCastHom b hab (x : ZMod a) = (↑(b * x) : ZMod N) := by
    simpa only [Int.cast_natCast, Nat.cast_mul, mul_comm] using mulCastHom_intCast b hab x
  simp [A, map_neg, hm, ZMod.isUnit_iff_coprime, m, ite_sub_ite]

/-- The positive coefficients at the period-one indices of a lattice series are
realized by a linear combination of raised primitive character series. -/
theorem exists_mem_span_weightOneForm_coeff_eq_weightedE1MF (W : (Fin 2 → ZMod N) → ℂ) :
    ∃ f ∈ Submodule.span ℂ (Set.range (CharIndex.weightOneForm (N := N))),
      ∀ n : ℕ+, (qExpansion 1 f).coeff n =
        (qExpansion N (weightedE1MF W)).coeff (N * n) := by
  let F : ZMod N → ZMod N → ℂ := fun x y ↦ 𝓕 (fun j ↦ W ![x, j]) (-y)
  obtain ⟨f, hf, he⟩ := oddSums_mul_index_mem F
  let c := -2 * Real.pi * Complex.I / N
  refine ⟨c • f, Submodule.smul_mem _ _ hf, fun n ↦ ?_⟩
  refine (coeffs_apply (c • f) n).symm.trans ?_
  rw [qExpansion_weightedE1MF_coeff, ite_eq_right (mul_ne_zero (NeZero.ne N) n.ne_zero),
    _root_.map_smul, he, Pi.smul_apply, smul_eq_mul]
  apply congrArg (c * ·)
  refine sum_congr rfl fun p _ ↦ ?_
  have hr := dft_comp_neg (fun j : ZMod N ↦ W ![-(p.1 : ZMod N), j])
  rw [← Pi.sub_def, map_sub, Pi.sub_apply, hr]

/-- The character Eisenstein span in weight one consists exactly of the forms on Γ₁(N)
whose restrictions to Γ(N) are weighted congruence-lattice Eisenstein series. -/
theorem span_range_weightOneForm_eq_comap_range_weightedE1MFₗ :
    Submodule.span ℂ (Set.range (CharIndex.weightOneForm (N := N))) =
      (LinearMap.range weightedE1MFₗ).comap
        (ModularForm.restrictₗ _ ℂ (Subgroup.map_mono (Gamma_le_Gamma1 N))) := by
  refine le_antisymm span_range_weightOneForm_le_comap_range_weightedE1MFₗ ?_
  rintro f ⟨W, hW⟩
  obtain ⟨g, hg, he⟩ := exists_mem_span_weightOneForm_coeff_eq_weightedE1MF W
  rw [weightedE1MFₗ_apply, ModularForm.restrictₗ_apply] at hW
  have hfun := DFunLike.ext'_iff.mp hW
  rw [ModularForm.coe_restrict] at hfun
  suffices g = f by rwa [← this]
  refine ModularForm.eq_of_forall_pos_qExpansion_coeff_eq one_pos
    (one_mem_strictPeriods_Gamma1_map N) one_ne_zero fun n hn ↦ ?_
  refine (he ⟨n, hn⟩).trans ?_
  rw [PNat.mk_coe, hfun, ModularFormClass.qExpansion_natCast_eq_expand f
    (one_mem_strictPeriods_Gamma1_map N), PowerSeries.coeff_expand_mul]

end TauCeti.EisensteinSeries
