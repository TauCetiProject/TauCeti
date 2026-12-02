/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limits at the long-neck end of the pair-of-pants continuation family are Floer solutions

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and the
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data and a continuation
cylinder on each end. In a closed manifold `M`, solutions of bounded topological energy have a
subsequence converging off finitely many bubbling points on a compact window of the truncation
`S_T` of the pair of pants, and, read through the translations
`χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (L_k q - c)` which move the neck of `q`
to a fixed position `c`, on a compact window of each neck
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_longNeck`,
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck`).

This file proves that for smooth solutions these limits are Floer solutions of the limit data and
that the convergence holds in `C¹`: the derivatives of the coordinate expressions in every chart of
`M` converge locally uniformly off the bubbling points.

* **The pair of pants.** On `S_T`, once every neck is at `T` or beyond, the solutions solve the
  Floer equation of the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation G` of the
  inner Hamiltonians, for the pair-of-pants structure of `J₁`. These data do not depend on the neck
  positions, so the limit `v` is a `C¹` Floer pair of pants for them off the bubbling points:
  `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_truncation`.
* **The necks.** Beyond the collar of the end `q`, the translated solutions `uₖ ∘ χ_{q,k}` solve the
  Floer equation of the datum with every neck at `c`, the continuation datum `C_q(σ - c, t) dt` from
  `G_q` to `H_q`, for the structure of the family with every neck at `c`. Again these do not depend
  on `k`, so the limit is a `C¹` solution of these data off the bubbling points:
  `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endShift_off_finset_pantsContinuation`.
* **The long-neck end.** Along a single subsequence, both hold on the pair of pants and on the three
  necks: `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_longNeck`.

These three are in the namespace `TauCeti.SmoothTwoForm.Compatible`. In each case the compactness
theorem supplies uniform bounds on the energy densities on compact sets off the bubbling points,
and the elliptic `C¹` convergence theorem for fixed data applies (in the namespace
`TauCeti.SmoothTwoForm`,
`IsNondegenerate.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn`): the structures
of the family with fixed neck positions are `C²` in every chart of `M` (in the same namespace,
`Compatible.contMDiffAt_of_eq_pairOfPantsContinuationAlmostComplex`), and the components of its
perturbation are `C³` jointly in the domain point and the target point, so their Hamiltonian vector
fields are regular in every chart as well.

The parts of the ends between the truncation and the translated windows, where Floer cylinders of
the inner Hamiltonians break off, and the bubbles at the bubbling points are not treated here. The
energy of the limits and of the bubbling points is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Energy`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points), Section 10.9 (gluing and the limits of glued domains) and
  Appendix B (elliptic regularity).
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

omit [NormedSpace ℝ F] in
/-- **Limits of solutions for fixed neck positions are `C¹` solutions.** On an open `Ω ⊆ S`, let
`wₙ` be smooth solutions of the Floer equation of the continuation datum with fixed neck positions
`L₀`, for the structures of the family at `L₀`, whose energy densities are uniformly bounded on
every compact subset of `Ω`, and which converge to a map `v`, continuous on `Ω`, locally uniformly
through a continuous injective `e` and pointwise in `M`. Then `v` is `C¹` on `Ω`, the derivatives of
the coordinate expressions in every chart of `M` converge locally uniformly, and `v` solves the
same Floer equation on `Ω`. -/
private theorem contMDiffOn_and_isComplexLinearMap_pantsContinuation_of_tendstoLocallyUniformlyOn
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
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (L₀ : Puncture → ℝ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩS : Ω ⊆ thricePuncturedSphereReal) (he : Continuous e)
    (he_inj : Injective e) {w : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hw : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) Ω)
    (hfl : ∀ n z (hz : z ∈ Ω), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀
        ⟨equivRealProdCLM.symm z, hΩS hz⟩).almostComplexStructureAt (w n z))
      (σ.perturbedMFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x
          Complex.I)
        (w n) z).toLinearMap)
    (hbd : ∀ C, IsCompact C → C ⊆ Ω → ∃ A, ∀ n, ∀ z ∈ C, σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x Complex.I)
      (w n) z ≤ A)
    (hv : ContinuousOn v Ω) (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ v) atTop Ω)
    (hpt : ∀ z ∈ Ω, Tendsto (fun n ↦ w n z) atTop (𝓝 (v z))) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Ω ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w n))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (Ω ∩ v ⁻¹' (extChartAt I α).source)) ∧
      ∀ y (hy : y ∈ Ω), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀
          ⟨equivRealProdCLM.symm y, hΩS hy⟩).almostComplexStructureAt (v y))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x
            Complex.I)
          v y).toLinearMap := by
  classical
  have hω := h₀.isNondegenerate
  -- The structures of the family are defined at the points of `S`; extend them by `J₀`.
  let Jf : ℝ × ℝ → SmoothAlmostComplexStructure I M := fun z ↦
    if hz : z ∈ thricePuncturedSphereReal then
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀ ⟨equivRealProdCLM.symm z, hz⟩
    else J₀
  have hJf {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
      Jf z = h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀
        ⟨equivRealProdCLM.symm z, hz⟩ :=
    dite_eq_left hz
  -- The extended structures are `C²` jointly in the domain point of `S` and the target point: they
  -- are the structures of the family for the constant neck positions `L₀`.
  have hJs (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (2 : ℕ∞)
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
          ((Jf p.1).toEndomorphism p.2)) (z, x) :=
    (h₀.contMDiffAt_of_eq_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s
      (P := ℝ) (L := fun _ ↦ L₀) contDiff_const (Jf := fun q ↦ Jf q.2) (fun _ hq ↦ hJf hq)
      (q := (0, z)) hz x).comp (z, x)
      ((((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  -- The components of the perturbation are `C²` jointly in the domain point of `S` and the target
  -- point, so their Hamiltonian vector fields are `C¹` in every chart.
  have hX (c : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1)
    (U := thricePuncturedSphereReal) (fun z hz x ↦
      contMDiffAt_uncurry_pairOfPantsContinuationPerturbation (n := 1 + 1) hG hH
        (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) L₀ hz x c) α
  obtain ⟨hvC1, hdconv, hvfl⟩ := hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn
    (J := fun z ↦ (Jf z).almostComplexStructureAt) (K := univ) hΩ isCompact_univ
    (fun α _ ↦ ((contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := 2) (J := Jf)
      hJs α).mono (prod_mono hΩS subset_rfl)).of_le one_le_two)
    (fun α _ ↦ (hX 1 α).mono (prod_mono hΩS subset_rfl))
    (fun α _ ↦ (hX Complex.I α).mono (prod_mono hΩS subset_rfl))
    he.continuousOn he_inj.injOn
    (fun z hz x ↦ hω.tames_iff.1 (by
      rw [hJf (hΩS hz)]
      exact h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) x)
    hw (fun _ ↦ mapsTo_univ _ _) (fun n z hz ↦ by rw [hJf (hΩS hz)]; exact hfl n z hz)
    hbd hv (mapsTo_univ _ _) hconv hpt
  refine ⟨hvC1, fun α ↦ hdconv α (mem_univ α), fun y hy ↦ ?_⟩
  have h := hvfl y hy
  rwa [hJf (hΩS hy)] at h

/-- **Solutions of the continuation family in a closed manifold converge in `C¹` on the pair of
pants, uniformly along the long necks.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation`,
with a compact window `D` of the truncation `S_T` of the pair of pants, there is a threshold
`δ > 0` with the following property. Let `uₖ` be smooth maps from `S` to `M` solving the Floer
equation of the continuation family for neck positions `Lₖ` with `T ≤ Lₖ q` on every end, for the
structures of the family, whose end loops converge pointwise to loops `xₖ q`, whose Floer energy and
symplectic area densities are integrable over `S`, and whose topological energy
`∫_S uₖ^*σ + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`, and let `Ω ⊆ D` be open. Then there are a
subsequence `φ`, a finite set `Z ⊆ Ω` with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` and a map `v` such that,
along `φ`,

* every disc about a point of `Z` eventually carries Floer energy at least `δ` for the
  pair-of-pants perturbation of `G`;
* these energy densities are uniformly bounded on every compact subset of `Ω \ Z`;
* `v` is `C¹` on `Ω \ Z`, and the solutions converge to `v` on `Ω \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `Ω \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves on `Ω \ Z` the Floer equation of the pair-of-pants perturbation
  `TauCeti.Floer.pairOfPantsPerturbation G` of the inner Hamiltonians, for the pair-of-pants
  structure of `J₁`.

The neck positions need not be bounded. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_truncation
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
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (T : ℝ) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ z (hz : z ∈ D), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z,
        preimage_truncation_subset_thricePuncturedSphereReal T (hDT hz)⟩ x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ L')
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ k q, T ≤ L k q) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          ∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω \ ↑Z →
            IsComplexLinearMap (AlmostComplexStructure.product ℝ)
              ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
                ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v y))
              (σ.perturbedMFDeriv
                (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
                (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
                v y).toLinearMap := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ T hD hDT he he_inj hκ hJc hLs
      hLt
  refine ⟨δ, hδ, fun Ω L u x A hΩ hΩD hL hu hfl hx hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, Z, hZ, hcard, hconc, hbd, v, hv, hconv, hpt⟩ :=
    h0 hΩ hΩD hL (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx hint harea htop
  have hΩS : Ω ⊆ thricePuncturedSphereReal :=
    hΩD.trans (hDT.trans (preimage_truncation_subset_thricePuncturedSphereReal T))
  have hT : ∀ q : Puncture, T ≤ (fun _ ↦ T : Puncture → ℝ) q := fun _ ↦ le_rfl
  -- On `S_T`, the data with every neck at `T` or beyond are the pair-of-pants data of `G`, `J₁`.
  have hK {L₀ : Puncture → ℝ} (hL₀ : ∀ q, T ≤ L₀ q) {z : ℝ × ℝ} (hz : z ∈ Ω) :=
    pairOfPantsContinuationPerturbation_components_eq_of_mem_truncation (G := G) (H := H) hL₀
      (hDT (hΩD hz))
  have hJ {L₀ : Puncture → ℝ} (hL₀ : ∀ q, T ≤ L₀ q) {z : ℝ × ℝ} (hz : z ∈ Ω)
      (hz' : z ∈ thricePuncturedSphereReal) :
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀ ⟨equivRealProdCLM.symm z, hz'⟩ =
        h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz'⟩ :=
    h₀.pairOfPantsContinuationAlmostComplex_eq_pairOfPantsAlmostComplex_of_forall_le J₁ J₂ hJ₁ hJ₂
      fun q ↦ ((mem_truncation.1 (hDT (hΩD hz))).2.2 q).trans (hL₀ q)
  -- The data with every neck at `T` do not depend on `k`, so the limit is a `C¹` solution of them.
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    contMDiffOn_and_isComplexLinearMap_pantsContinuation_of_tendstoLocallyUniformlyOn h₀ J₁ J₂ hJ₁
      hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs (fun _ ↦ T) (hΩ.sdiff Z.finite_toSet.isClosed)
      (sdiff_subset.trans hΩS) (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj
      (w := fun n ↦ u (φ n)) (fun n ↦ (hu (φ n)).mono (sdiff_subset.trans hΩS))
      (fun n z hz ↦ by
        have h := hfl (φ n) z (hΩS hz.1)
        rwa [hJ (hL (φ n)) hz.1, ← hJ hT hz.1, σ.perturbedMFDeriv_congr_perturbation _
          (Ks' := fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ T)
            (equivRealProdCLM.symm z) x 1)
          (Kt' := fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ T)
            (equivRealProdCLM.symm z) x Complex.I)
          ((hK (hL (φ n)) hz.1 1).trans (hK hT hz.1 1).symm)
          ((hK (hL (φ n)) hz.1 Complex.I).trans (hK hT hz.1 Complex.I).symm)] at h)
      (fun C hC hCZ ↦ (hbd C hC hCZ).imp fun A' hA' n y hy ↦
        (σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation hT _
          (hDT (hΩD (hCZ hy).1))).trans_le (hA' n y hy))
      hv hconv hpt
  refine ⟨φ, hφ, Z, hZ, hcard, hconc, hbd, v, hvC1, hconv, hpt, hdconv, fun y _ hy ↦ ?_⟩
  have h := hvfl y hy
  rwa [hJ hT hy.1, σ.perturbedMFDeriv_congr_perturbation _
    (Ks' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
    (hK hT hy.1 1) (hK hT hy.1 Complex.I)] at h

/-- **The translated solutions in a closed manifold converge in `C¹` on the necks of the
continuation family, uniformly along the long necks.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_pantsContinuation`,
for an end `q`, a position `c` for its neck and a compact window `D` of points whose signed
longitudinal coordinate on `q` is at least `2`, there is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth solutions of the continuation family for neck positions `Lₖ` with
`c ≤ Lₖ q`, as in
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_truncation`, with
topological energy at most `A`, and read them through the translations
`χₖ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Lₖ q - c)`, which move the neck of `q` to
the position `c`. Let `Ω ⊆ D` be open. Then there are a subsequence `φ`, a finite set `Z ⊆ Ω` with
`#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` and a map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries Floer energy of `u_{φ n} ∘ χ_{φ n}` at least
  `δ` for the datum with every neck at `c`;
* these energy densities are uniformly bounded on every compact subset of `Ω \ Z`;
* `v` is `C¹` on `Ω \ Z`, and the maps `u_{φ n} ∘ χ_{φ n}` converge to `v` on `Ω \ Z`, locally
  uniformly after applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n} ∘ χ_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally
  uniformly on the open set of points of `Ω \ Z` at which `v` lies in the source of the chart at
  `α`;
* `v` solves on `Ω \ Z` the Floer equation of the datum with every neck at `c`, for the structure
  of the family with every neck at `c`; on `D` this datum is the continuation datum
  `C_q(σ - c, t) dt` from `G_q` to `H_q`.

The neck positions need not be bounded. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endShift_off_finset_pantsContinuation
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
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (q : Puncture) (c : ℝ) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D)
    (hDq : ∀ w ∈ D, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ w (hw : w ∈ D), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
        ⟨equivRealProdCLM.symm w,
          q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (two_pos.trans_le (hDq w hw))⟩ x v))
    (hLs : ∀ w ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y 1) x)‖ ≤ L')
    (hLt : ∀ w ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y Complex.I)
        x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ k, c ≤ L k q) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))) (e ∘ v) atTop
            (Ω \ ↑Z) ∧
          (∀ z ∈ Ω \ ↑Z,
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) z) atTop
              (𝓝 (v z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          ∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω \ ↑Z →
            IsComplexLinearMap (AlmostComplexStructure.product ℝ)
              ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
                ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v y))
              (σ.perturbedMFDeriv
                (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                  (equivRealProdCLM.symm z) x 1)
                (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                  (equivRealProdCLM.symm z) x Complex.I)
                v y).toLinearMap := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_pantsContinuation
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ q c hD hDq he he_inj hκ hJc hLs
      hLt
  refine ⟨δ, hδ, fun Ω L u x A hΩ hΩD hcL hu hfl hx hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, Z, hZ, hcard, hconc, hbd, v, hv, hconv, hpt⟩ :=
    h0 hΩ hΩD hcL (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx hint harea htop
  have hΩS : Ω \ ↑Z ⊆ thricePuncturedSphereReal := fun w hw ↦
    q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (two_pos.trans_le (hDq w (hΩD hw.1)))
  -- The translations `χₖ` carry `D` into `S`.
  have hχS (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D) :
      realChart (q.endShift (L k q - c)) w ∈ thricePuncturedSphereReal := by
    rw [mem_thricePuncturedSphereReal_iff, TauCeti.Complex.equivRealProdCLM_symm_realChart]
    exact q.endShift_ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (sub_nonneg.2 (hcL k))
      (two_pos.trans_le (hDq w hw))
  -- The translated solutions solve the Floer equation of the data with every neck at `c`, which do
  -- not depend on `k`, so the limit is a `C¹` solution of them.
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    contMDiffOn_and_isComplexLinearMap_pantsContinuation_of_tendstoLocallyUniformlyOn h₀ J₁ J₂ hJ₁
      hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs (fun _ ↦ c) (hΩ.sdiff Z.finite_toSet.isClosed) hΩS
      (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj
      (w := fun n ↦ u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))
      (fun n ↦ (hu (φ n)).comp (q.contDiff_realChart_endShift _).contMDiff.contMDiffOn
        fun w hw ↦ hχS _ (hΩD hw.1))
      (fun n w hw ↦ by
        have h := hfl (φ n) _ (hχS (φ n) (hΩD hw.1))
        rw [pairOfPantsContinuationAlmostComplex_realChart_endShift h₀ J₁ J₂ hJ₁ hJ₂ (hcL (φ n))
          (hDq w (hΩD hw.1)) (hΩS hw)] at h
        exact σ.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift_pantsContinuation hG hH
          (fun r ↦ (hGs r).of_le (by norm_num)) (fun r ↦ (hHs r).of_le (by norm_num)) (hcL (φ n))
          (hDq w (hΩD hw.1)) (((hu (φ n)).contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
            (hχS (φ n) (hΩD hw.1)))).mdifferentiableAt (by simp)) h)
      hbd hv hconv hpt
  exact ⟨φ, hφ, Z, hZ, hcard, hconc, hbd, v, hvC1, hconv, hpt, hdconv, fun y _ hy ↦ hvfl y hy⟩

/-- **The limits at the long-neck end of the continuation family in a closed manifold are Floer
solutions.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_longNeck`,
with a compact window `D₀` of the truncation `S_T` of the pair of pants and, for a position `c` of
the necks, compact windows `D_q` of points whose signed longitudinal coordinate on the end `q` is at
least `2`, there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of
the continuation family for neck positions `Lₖ` with `T ≤ Lₖ q` and `c ≤ Lₖ q` on every end, as in
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_truncation`, with
topological energy at most `A`. Let `Ω ⊆ D₀` and `Ω'_q ⊆ D_q` be open. Then along a single
subsequence `φ`:

* the maps `u_{φ n}` converge in `C¹` on `Ω` off a finite set `Z` to a map `v`, which solves there
  the Floer equation of the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation G` of
  the inner Hamiltonians, for the pair-of-pants structure of `J₁`;
* for each end `q`, the translated maps `u_{φ n} ∘ χ_{q, φ n}`, for the translations
  `χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Lₖ q - c)`, converge in `C¹` on
  `Ω'_q` off a finite set `Z'_q` to a map `v'_q`, which solves there the Floer equation of the datum
  with every neck at `c`, for the structure of the family with every neck at `c`.

Here `#Z * δ` and every `#Z'_q * δ` are at most `A + ∑ q, (B_q + Δ_q)`, every disc about a
bubbling point of a piece eventually carries energy at least `δ` for the limit data of that piece,
the limits are `C¹` off the bubbling points, and convergence in `C¹` means: locally uniformly
after applying `e`, pointwise in `M`, and with the derivatives of the coordinate expressions in
the chart at every `α ∈ M` converging locally uniformly where the limit lies in the source of the
chart. As every `Lₖ q → ∞` the surface breaks into the pair of pants with the inner data and a
continuation cylinder on each end, and the limits are Floer solutions on each piece off finitely
many bubbling points; the parts of the ends between the truncation and the translated windows are
not covered. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_longNeck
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
        x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃L : ℕ → Puncture → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ →
      (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) → (∀ k q, T ≤ L k q) → (∀ k q, c ≤ L k q) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (Z' : Puncture → Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (v' : Puncture → ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω \ ↑Z →
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
              ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        ∀ q, ↑(Z' q) ⊆ Ω' q ∧ (Z' q).card * δ ≤ A + ∑ q, (B q + Δ q) ∧
          (∀ z ∈ Z' q, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω' q, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) y) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v' q) (Ω' q \ ↑(Z' q)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))) (e ∘ v' q) atTop
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Ω' q \ ↑(Z' q),
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) z) atTop
              (𝓝 (v' q z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))))
            (fderiv ℝ (extChartAt I α ∘ v' q)) atTop
            ((Ω' q \ ↑(Z' q)) ∩ v' q ⁻¹' (extChartAt I α).source)) ∧
          ∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω' q \ ↑(Z' q) →
            IsComplexLinearMap (AlmostComplexStructure.product ℝ)
              ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
                ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v' q y))
              (σ.perturbedMFDeriv
                (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                  (equivRealProdCLM.symm z) x 1)
                (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                  (equivRealProdCLM.symm z) x Complex.I)
                (v' q) y).toLinearMap := by
  obtain ⟨δc, hδc, hcore⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_truncation
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ T hD₀ hD₀T he he_inj hκ hJcT
      hLsT hLtT
  choose δp hδp hneck using fun q ↦
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endShift_off_finset_pantsContinuation
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ q c (hD q) (hDq q) he he_inj
      hκ (hJc q) (hLs q) (hLt q)
  set δ := min δc (Finset.univ.inf' ⟨.zero, Finset.mem_univ _⟩ δp)
  have hδp' (q : Puncture) : δ ≤ δp q :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ q))
  refine ⟨δ, lt_min hδc ((Finset.lt_inf'_iff _).2 fun q _ ↦ hδp q),
    fun Ω Ω' L u x A hΩ hΩD hΩ' hΩ'D hLT hLc hu hfl hx hint harea htop ↦ ?_⟩
  have hcard {δ' : ℝ} (hδ' : δ ≤ δ') {Z₀ : Finset (ℝ × ℝ)}
      (h : Z₀.card * δ' ≤ A + ∑ q, (B q + Δ q)) : Z₀.card * δ ≤ A + ∑ q, (B q + Δ q) :=
    (mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg _)).trans h
  -- Energy `δ' ≥ δ` concentrating at a point is energy `δ` concentrating there.
  have hconcδ {δ' : ℝ} (hδ' : δ ≤ δ') {ρ : ℕ → ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
      {Z₀ : Finset (ℝ × ℝ)}
      (h : ∀ z ∈ Z₀, ∀ ε > 0, ∀ᶠ n in atTop, δ' ≤ ∫ y in ball z ε ∩ W, ρ n y) :
      ∀ z ∈ Z₀, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ W, ρ n y :=
    fun z hz ε hε ↦ (h z hz ε hε).mono fun _ hn ↦ hδ'.trans hn
  -- `C¹` convergence on the pair of pants, then on the three necks along one further subsequence.
  obtain ⟨φ₀, hφ₀, Z, hZ, hZE, hconc, -, v, hvC, hv, hvp, hvd, hvfl⟩ :=
    hcore hΩ hΩD hLT hu hfl hx hint harea htop
  -- `P q ψ` is the conclusion of the neck theorem at the end `q` along `φ₀ ∘ ψ`. Each end has such
  -- a `ψ` inside any subsequence, and `P q` passes to further subsequences, so a single extraction
  -- serves the three ends.
  obtain ⟨ψ, hψ, hψneck⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun q ψ ↦ ∃ (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M), ↑Z' ⊆ Ω' q ∧
      Z'.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
      (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω' q, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x Complex.I)
        (u (φ₀ (ψ n)) ∘ realChart (q.endShift (L (φ₀ (ψ n)) q - c))) y) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' q \ ↑Z') ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ (u (φ₀ (ψ n)) ∘ realChart (q.endShift (L (φ₀ (ψ n)) q - c)))) (e ∘ v')
        atTop (Ω' q \ ↑Z') ∧
      (∀ z ∈ Ω' q \ ↑Z',
        Tendsto (fun n ↦ (u (φ₀ (ψ n)) ∘ realChart (q.endShift (L (φ₀ (ψ n)) q - c))) z) atTop
          (𝓝 (v' z))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ
          (extChartAt I α ∘ (u (φ₀ (ψ n)) ∘ realChart (q.endShift (L (φ₀ (ψ n)) q - c)))))
        (fderiv ℝ (extChartAt I α ∘ v')) atTop ((Ω' q \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
      ∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω' q \ ↑Z' →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
            ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v' y))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap)
    (fun q _ ψ _ ↦ by
      obtain ⟨φ, hφ, Z', hZ', hZ'E, hconc', -, v', hv'C, hv', hv'p, hv'd, hv'fl⟩ :=
        hneck q (L := fun k ↦ L (φ₀ (ψ k))) (u := fun k ↦ u (φ₀ (ψ k)))
          (x := fun k ↦ x (φ₀ (ψ k))) (hΩ' q) (hΩ'D q) (fun k ↦ hLc _ q) (fun k ↦ hu _)
          (fun k ↦ hfl _) (fun k ↦ hx _) (fun k ↦ hint _) (fun k ↦ harea _) (fun k ↦ htop _)
      exact ⟨φ, hφ, Z', v', hZ', hcard (hδp' q) hZ'E, hconcδ (hδp' q) hconc', hv'C, hv', hv'p,
        hv'd, hv'fl⟩)
    fun q _ ψ ψ' hψ' ⟨Z', v', hZ', hZ'E, hconc', hv'C, hv', hv'p, hv'd, hv'fl⟩ ↦ ⟨Z', v', hZ',
      hZ'E, fun z hz ε hε ↦ hψ'.tendsto_atTop.eventually (hconc' z hz ε hε), hv'C,
      (hv'.comp_tendsto hψ'.tendsto_atTop :), fun z hz ↦ (hv'p z hz).comp hψ'.tendsto_atTop,
      fun α ↦ ((hv'd α).comp_tendsto hψ'.tendsto_atTop :), hv'fl⟩
  choose Z' v' hZ' using fun q ↦ hψneck q (Finset.mem_univ q)
  have hψt := hψ.tendsto_atTop
  exact ⟨φ₀ ∘ ψ, Z, Z', v, v', hφ₀.comp hψ, hZ, hcard (min_le_left _ _) hZE,
    fun z hz ε hε ↦ hψt.eventually (hconcδ (min_le_left _ _) hconc z hz ε hε), hvC,
    (hv.comp_tendsto hψt :), fun z hz ↦ (hvp z hz).comp hψt,
    fun α ↦ ((hvd α).comp_tendsto hψt :), hvfl, hZ'⟩

end TauCeti.SmoothTwoForm.Compatible
