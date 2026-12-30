/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Vanishing
import TauCeti.Analysis.PDE.YangMills.Rough.CovariantDeriv
import TauCeti.Analysis.Sobolev.VectorD1p.Cutoff
import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Characteristic numbers under compactly supported variations

Let `E` have dimension `2k`, let `A` be a rough potential on an open set `Ω` with curvature in
`L^k(Ω)`, and let `f` be an `Ad(G)`-invariant `k`-linear form on the Lie algebra. The
characteristic number `χ_f(A) = ∫_Ω f(F ∧ ⋯ ∧ F)` does not change when a test one-form `φ` on `Ω`
is added to `A` (`TauCeti.CompactMatrixStructureGroup.characteristicNumber_add_testFunction`). So
`χ_f` has no first variation, and its Euler–Lagrange equation is empty.

For `k = 0` the space is zero and so are the curvatures. For `k > 0`, the densities of `A + φ` and
`A` differ only on the support of `φ`. There `A` may be replaced by the global potential `χ A`, for
a cutoff `χ` that is `1` near the support, and the characteristic numbers of `χ A` and `χ A + φ` on
the whole space both vanish.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Topology

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {k : ℕ}
  {e : OrthonormalBasis (Fin (2 * k)) ℝ E} {f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ}
  {A : E → E →L[ℝ] S.NormedLieAlgebra} {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Off the support of `φ`, the curvature of `A + φ` is that of `A`. -/
private theorem curvature_add_testFunction_eq (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) {x : E}
    (hx : x ∉ tsupport (φ : E → E →L[ℝ] S.NormedLieAlgebra)) (a : E →L[ℝ] S.NormedLieAlgebra)
    (T : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
    T + (S.covariantDerivOfFDeriv a (φ x) (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x) -
        (S.covariantDerivOfFDeriv a (φ x)
          (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)).flip) +
      (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (φ x) (φ x) = T := by
  rw [covariantDerivOfFDeriv_testFunction_eq_zero _ φ hx, image_eq_zero_of_notMem_tsupport hx]
  ext1 v; ext1 w
  simp

omit [μ.IsAddHaarMeasure] in
/-- The change of the density `f(F ∧ ⋯ ∧ F)` under the variation `φ` is supported in the support of
`φ`, so its integral only depends on the potential and its curvature there. -/
private theorem setIntegral_bilinearWedgePow_add_testFunction_sub {Ω' : Opens E}
    {B : E → E →L[ℝ] S.NormedLieAlgebra} {G : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) (ψ : 𝓓(Ω', E →L[ℝ] S.NormedLieAlgebra))
    (hψ : (ψ : E → E →L[ℝ] S.NormedLieAlgebra) = φ)
    (h : ∀ᵐ x ∂μ.restrict (tsupport (φ : E → E →L[ℝ] S.NormedLieAlgebra)),
      G x = F x ∧ B x = A x) :
    ∫ x in Ω, (f.bilinearWedgePow (F x +
        (S.covariantDerivOfFDeriv (A x) (φ x) (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x) -
          (S.covariantDerivOfFDeriv (A x) (φ x)
            (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)).flip) +
        (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (φ x) (φ x)) e -
          f.bilinearWedgePow (F x) e) ∂μ =
      ∫ x in Ω', (f.bilinearWedgePow (G x +
        (S.covariantDerivOfFDeriv (B x) (ψ x) (fderiv ℝ (ψ : E → E →L[ℝ] S.NormedLieAlgebra) x) -
          (S.covariantDerivOfFDeriv (B x) (ψ x)
            (fderiv ℝ (ψ : E → E →L[ℝ] S.NormedLieAlgebra) x)).flip) +
        (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (ψ x) (ψ x)) e -
          f.bilinearWedgePow (G x) e) ∂μ := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet φ.tsupport_subset
      fun x hx => by rw [curvature_add_testFunction_eq φ hx.2, sub_self],
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω'.isOpen.measurableSet ψ.tsupport_subset
      fun x hx => by rw [curvature_add_testFunction_eq ψ hx.2, sub_self], hψ]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx.1, hx.2]

/-- For a rough potential `A` on `Ω` in dimension `2k`, with curvature `F`, and a compact `K ⊆ Ω`,
there is a potential `B` on the whole space, with `B ∈ L^{2k}` and derivative and curvature in
`L^k`, such that `B` and its curvature agree almost everywhere on `K` with `A` and its
curvature. -/
private theorem exists_memD1p_ae_eq (hE : finrank ℝ E = 2 * k)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) [FiniteDimensional ℝ E] :
    ∃ B G, MemD1p (2 * k) k ⊤ B μ ∧ S.HasCurvatureOn ⊤ B G μ ∧
      MemLp G k (μ.restrict (⊤ : Opens E)) ∧ ∀ᵐ x ∂μ.restrict K, G x = F x ∧ B x = A x := by
  have hexp : (2 * k : ℝ≥0∞)⁻¹ + (2 * k : ℝ≥0∞)⁻¹ = (k : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have : ENNReal.HolderTriple (2 * k) (2 * k) k := ⟨hexp⟩
  have hd2 : ((finrank ℝ E : ℕ) / 2 : ℝ≥0∞) = k := by
    rw [hE, Nat.cast_mul, Nat.cast_ofNat, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  have hA2 := hA.memLpLoc_finrank
  rw [hE, Nat.cast_mul, Nat.cast_ofNat] at hA2
  -- Cut off `A` outside a neighbourhood of `K`.
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hK hKΩ
  have hB := (hd2 ▸ isRoughPotential_iff.1 hA : MemW1pLoc k Ω A μ).memD1p_testFunction_smul hA2 χ
  obtain ⟨D, hD, hDk⟩ := hB.exists_hasWeakFDerivOn
  have hG := hD.hasCurvatureOn (S := S)
  refine ⟨_, _, hB, hG, memLp_curvatureOfFDeriv (S := S) (r := k) hB.memLp hDk, ?_⟩
  obtain ⟨U, hUo, hKU, hU⟩ := (eventually_nhdsSet_iff_exists).1 hχ1
  let U' : Opens E := ⟨U, hUo⟩ ⊓ Ω
  have hBA : (fun x => χ x • A x) =ᵐ[μ.restrict U'] A := by
    filter_upwards [ae_restrict_mem U'.isOpen.measurableSet] with x hx
    rw [hU x hx.1, one_smul]
  have h := ((hG.mono (le_top : U' ≤ ⊤)).congr_ae hBA).ae_eq (hF.mono inf_le_right)
  have hle : μ.restrict K ≤ μ.restrict U' := Measure.restrict_mono (subset_inter hKU hKΩ) le_rfl
  exact (ae_mono hle) (h.and hBA)

/-- **The characteristic number does not change under compactly supported variations**: in
dimension `2k`, `χ_f(A + φ) = χ_f(A)` on `Ω` for a rough potential `A` with curvature in
`L^k(Ω)`, a test one-form `φ` on `Ω` and an `Ad(G)`-invariant form `f`. -/
theorem characteristicNumber_add_testFunction
    (hf : ∀ (g : S.group) (X : Fin k → S.NormedLieAlgebra), f (fun i ↦ S.Ad g (X i)) = f X)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ)
    (hFk : MemLp F k (μ.restrict Ω)) (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) :
    S.characteristicNumber Ω e f (fun x => A x + φ x) μ = S.characteristicNumber Ω e f A μ := by
  have : FiniteDimensional ℝ E := e.toBasis.finiteDimensional_of_finite
  have hE : finrank ℝ E = 2 * k := by simp [finrank_eq_card_basis e.toBasis]
  have hF' := hF.add_testFunction φ
  rcases eq_or_ne k 0 with rfl | hk
  · -- For `k = 0` the space `E` is zero, so the two curvatures agree.
    have : Subsingleton E := finrank_zero_iff.1 (by simpa using hE)
    rw [hF'.characteristicNumber_eq, hF.characteristicNumber_eq]
    exact integral_congr_ae (.of_forall fun x =>
      congrArg (fun ω => f.bilinearWedgePow ω e) (Subsingleton.elim _ _))
  have hk2 : (k : ℝ≥0∞) ≤ 2 * k := le_mul_of_one_le_left' one_le_two
  have hA2 := hA.memLpLoc_finrank
  rw [hE, Nat.cast_mul, Nat.cast_ofNat] at hA2
  obtain ⟨B, G, hB, hG, hGk, hGF⟩ :=
    exists_memD1p_ae_eq hE hA hF φ.hasCompactSupport φ.tsupport_subset
  let ψ : 𝓓((⊤ : Opens E), E →L[ℝ] S.NormedLieAlgebra) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have hBψ : MemD1p (2 * k) k ⊤ (fun x => B x + ψ x) μ :=
    hB.add ((φ.contDiff.of_le (by simp)).memD1p φ.hasCompactSupport)
  have hG' := hG.add_testFunction ψ
  have hF'k := memLp_curvature_add_testFunction (hA2.mono_exponent hk2) hFk φ
  have hG'k := memLp_curvature_add_testFunction (hB.memLp.memLpLoc.mono_exponent hk2) hGk ψ
  rw [hF'.characteristicNumber_eq, hF.characteristicNumber_eq, ← sub_eq_zero,
    ← integral_sub (hF'.integrableOn_bilinearWedgePow hF'k hk e f)
      (hF.integrableOn_bilinearWedgePow hFk hk e f),
    setIntegral_bilinearWedgePow_add_testFunction_sub φ ψ rfl hGF,
    integral_sub (hG'.integrableOn_bilinearWedgePow hG'k hk e f)
      (hG.integrableOn_bilinearWedgePow hGk hk e f),
    ← hG'.characteristicNumber_eq, ← hG.characteristicNumber_eq,
    characteristicNumber_eq_zero_of_memD1p hk hf hB,
    characteristicNumber_eq_zero_of_memD1p hk hf hBψ, sub_zero]

end TauCeti.CompactMatrixStructureGroup
