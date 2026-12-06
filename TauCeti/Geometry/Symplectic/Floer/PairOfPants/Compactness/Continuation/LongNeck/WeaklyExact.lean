/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Bubble

/-!
# The long-neck end of the pair-of-pants continuation family in a closed weakly exact manifold

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and the
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.

In a closed manifold, as every `L_q → ∞`, smooth solutions of bounded topological energy have a
subsequence converging in `C¹` off finite sets of bubbling points: on a window `Ω` of a truncation
of the pair of pants to a Floer solution of the pair-of-pants data of `G`, and, read through the
translations `χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (L_k q - c)` which move
the neck of `q` to a fixed position `c`, on a window `Ω'_q` of each neck to a Floer solution of the
data with every neck at `c`; every bubbling point carries a bubble, a plane holomorphic for the
frozen structure there, whose area lies between a positive quantum and the mass lost there (in the
namespace `TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_pantsContinuation_longNeck`). When the
two-form is weakly exact (`TauCeti.IsWeaklyExact`), as the symplectic form of a closed
symplectically aspherical manifold is, such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so there are
no bubbling points. This file draws the consequence, in the namespace
`TauCeti.SmoothTwoForm.Compatible`.

* **Compactness without bubbling at the long-neck end**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_pantsContinuation_longNeck_of_isWeaklyExact`).
  Along one subsequence the solutions converge in `C¹` on the whole window `Ω` to a Floer solution
  `v` of the pair-of-pants data of `G` and `J₁`, and the translated solutions converge in `C¹` on
  the whole window `Ω'_q` of each neck to a Floer solution `v'_q` of the data with every neck at
  `c`; the limits have integrable energy densities, and their energies together are at most
  `A + ∑ q, (B_q + Δ_q)`.

The Floer cylinders of the inner Hamiltonians that break off between the truncation and the
translated windows are not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F}

section LongNeck

variable
  (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
  (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
  (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
  (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
    (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((J₁ q p.1).toEndomorphism p.2)))
  (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
    (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((J₂ q p.1).toEndomorphism p.2)))
  (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
  (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
  {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
  (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (T c : ℝ) {D₀ : Set (ℝ × ℝ)}
  {D : Puncture → Set (ℝ × ℝ)} (hD₀ : IsCompact D₀)
  (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T) (hD : ∀ q, IsCompact (D q))
  (hDq : ∀ q, ∀ w ∈ D q, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
  (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
  (hJcT : ∀ z (hz : z ∈ D₀), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
    σ.eval₂ x v (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z,
      preimage_truncation_subset_thricePuncturedSphereReal T (hD₀T hz)⟩ x v))
  (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
    (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ L')
  (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
    (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L')
  (hJc : ∀ q, ∀ w (hw : w ∈ D q), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
    σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
      ⟨equivRealProdCLM.symm w,
        q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (two_pos.trans_le (hDq q w hw))⟩
      x v))
  (hLs : ∀ q, ∀ w ∈ D q, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
    pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y 1) x)‖ ≤ L')
  (hLt : ∀ q, ∀ w ∈ D q, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
    pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y Complex.I)
      x)‖ ≤ L')

include h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ T c hD₀ hD₀T hD hDq he he_inj
  hκ hJcT hLsT hLtT hJc hLs hLt

/-- **Compactness without bubbling at the long-neck end of the pair-of-pants continuation family in
a closed weakly exact manifold.** Let `σ` be weakly exact, under the hypotheses of the compactness
theorem with bubbles at this end,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_pantsContinuation_longNeck`: a compact window
`D₀` of the truncation `S_T` of the pair of pants and, for a position `c` of the necks, compact
windows `D_q` of points whose signed longitudinal coordinate on the end `q` is at least `2`. Let
`uₖ` be smooth solutions of the continuation family for neck positions `Lₖ` with `T ≤ Lₖ q`,
`c ≤ Lₖ q` and `T < Lₖ q - c + 2` on every end, whose end loops converge pointwise to loops
`xₖ q`, with integrable area densities and topological energy at most `A`, and let `Ω ⊆ D₀` and
`Ω'_q ⊆ D_q` be open. Then no bubbling occurs: there are a subsequence `φ` and maps `v`, `v'_q`
such that, along `φ`,

* `v` is `C¹` on `Ω`, the solutions converge to `v` on `Ω` locally uniformly after applying `e`,
  pointwise, and in `C¹` in every chart of `M`, and `v` solves the Floer equation of the
  pair-of-pants data of `G` and `J₁` on `Ω`, with integrable energy density;
* for each end `q`, the same holds on `Ω'_q` for the translated maps `u_{φ n} ∘ χ_{q, φ n}`, the
  limit `v'_q` and the data with every neck at `c`;
* the energies of `v` over `Ω` and of the `v'_q` over the `Ω'_q` are together at most
  `A + ∑ q, (B_q + Δ_q)`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_pantsContinuation_longNeck_of_isWeaklyExact
    (hσW : IsWeaklyExact σ.val) {Ω : Set (ℝ × ℝ)} {Ω' : Puncture → Set (ℝ × ℝ)}
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ}
    (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D₀) (hΩ' : ∀ q, IsOpen (Ω' q)) (hΩ'D : ∀ q, Ω' q ⊆ D q)
    (hLT : ∀ k q, T ≤ L k q) (hLc : ∀ k q, c ≤ L k q) (hTc : ∀ k q, T < L k q - c + 2)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M) (v' : Puncture → ℝ × ℝ → M), StrictMono φ ∧
      -- The pair of pants.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop Ω ∧
      (∀ z ∈ Ω, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (Ω ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
            ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
      IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v) Ω ∧
      -- The three necks.
      (∀ q, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v' q) (Ω' q) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))) (e ∘ v' q) atTop
          (Ω' q) ∧
        (∀ z ∈ Ω' q, Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) z)
          atTop (𝓝 (v' q z))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))))
          (fderiv ℝ (extChartAt I α ∘ v' q)) atTop (Ω' q ∩ v' q ⁻¹' (extChartAt I α).source)) ∧
        (∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω' q →
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
              ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v' q y))
            (σ.perturbedMFDeriv
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I) (v' q)) (Ω' q)) ∧
      -- The energy.
      (∫ y in Ω, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∑ q, ∫ y in Ω' q, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I)
          (v' q) y ≤ A + ∑ q, (B q + Δ q) := by
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  obtain ⟨_, -, ν, ν', hν, hν', hcomp⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_pantsContinuation_longNeck h₀ J₁ J₂ hJ₁
      hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ T c hD₀ hD₀T hD hDq he he_inj hκ hJcT
      hLsT hLtT hJc hLs hLt
  obtain ⟨φ, Z, Z', v, v', m, m', hφ, hZ, -, hvC, hv, hvp, hvd, hvfl, hvint, -, -, hneck, hsum,
    hbub, hbub'⟩ := hcomp hΩ hΩD hΩ' hΩ'D hLT hLc hTc hu hfl hx harea htop
  -- A bubbling point `z` would carry a bubble of area at least a positive quantum and at most the
  -- mass lost at `z`, holomorphic for a smooth structure tamed by `σ`, but a bubble of finite area
  -- has area zero in a weakly exact manifold.
  have hZe : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    have hzS := preimage_truncation_subset_thricePuncturedSphereReal T (hD₀T (hΩD (hZ hz)))
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hνw, hwm⟩ := hbub z hzS hz
    rw [h₀.isNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact hσW
      (h₀.isNondegenerate.tames_iff.1 (h₀.tames_pairOfPantsAlmostComplex J₁ hJ₁ _))
      ⟨_, (h₀.pairOfPantsAlmostComplex J₁ hJ₁ _).almostComplexStructureAt_apply⟩
      (hw.of_le (by simp)) hwhol (hwm.trans_lt ENNReal.ofReal_lt_top).ne, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hνw
    exact (hν z).not_ge hνw
  have hZ'e (q : Puncture) : Z' q = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    have hzS : z ∈ thricePuncturedSphereReal :=
      q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos
        (two_pos.trans_le (hDq q z (hΩ'D q ((hneck q).1 hz))))
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hνw, hwm⟩ := hbub' q z hzS hz
    rw [h₀.isNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact hσW
      (h₀.isNondegenerate.tames_iff.1
        (h₀.tames_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ _ _))
      ⟨_, (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ _
        _).almostComplexStructureAt_apply⟩
      (hw.of_le (by simp)) hwhol (hwm.trans_lt ENNReal.ofReal_lt_top).ne, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hνw
    exact (hν' q z).not_ge hνw
  subst hZe
  simp only [Finset.coe_empty, sdiff_empty] at hvC hv hvp hvd hvfl hvint
  simp only [hZ'e, Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hsum
  refine ⟨φ, v, v', hφ, hvC, hv, hvp, hvd, hvfl, hvint, fun q ↦ ?_, hsum⟩
  obtain ⟨-, -, hvC', hv', hvp', hvd', hvfl', hvint', -, -⟩ := hneck q
  simp only [hZ'e q, Finset.coe_empty, sdiff_empty] at hvC' hv' hvp' hvd' hvfl' hvint'
  exact ⟨hvC', hv', hvp', hvd', hvfl', hvint'⟩

end LongNeck

end TauCeti.SmoothTwoForm.Compatible
