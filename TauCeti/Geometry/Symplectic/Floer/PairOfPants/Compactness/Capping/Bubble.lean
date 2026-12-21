/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration

/-!
# A bubble at every bubbling point of the capping family in a closed manifold

The pair-of-pants product is unital on the right because gluing the negative PSS plane of `H_1`
into the input at `1` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts compare
with continuation maps. The comparison runs along the capping family: the perturbations
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_1) H 1 L`, for neck lengths `L > 4`, on
the capped plane `S₀ = ℂ ∖ {0}`, with structures `J_L`. In a closed manifold `M`, a sequence of
smooth solutions `uₖ` for neck lengths `Lₖ` in a compact window `C ⊆ (4, ∞)`, of bounded change of
capped action, has a subsequence whose neck lengths converge to some `L₀ ∈ C` and which converges in
`C¹` on `S₀` off a finite set `Z` of bubbling points to a solution `v` for `L₀`, and every `z ∈ Z`
carries a mass `m z ≥ δ`, the energy lost there (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero`).

This file proves that each bubbling point carries a bubble, whose area is at most the energy lost
there (`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero`, in the same
namespace): along a further subsequence, the solutions rescaled at points `cₙ → z` by factors
`εₙ → 0` converge to a smooth plane `w : ℝ × ℝ → M`, holomorphic for the structure `J_{L₀}(z, ·)`
frozen at the limit neck length and at `z`, whose area `∫ ω(∂ₛw, ∂ₜw)` lies between a quantum
`κ (L₀, z) > 0`, fixed with the data before the sequence, and the mass `m z`. The point `1`, where
the plane is inserted, is treated like any other point of `S₀`.

The neck lengths `L_{φ n}` vary along the sequence, so the bubbles come from the bubble theorem for
families with converging parameters, in its form bounding the area of the bubble by the mass lost
at the bubbling point
(`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_tendsto_parametric`, in the same
namespace), applied on the open set of neck lengths `L > 4` and points of `S₀` on which the data
are defined. That theorem rescales solutions whose parameters approach `L₀` from either side, so
the structures are assumed tame, with smooth frozen structures, on an open set `W` of neck lengths
and points containing `C × S₀`, and not only on `C × S₀`; this holds for the structures
`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex` of the family, which are tame for every
neck length.

The bubbles are planes. When `ω` is closed, each of them extends, by the removal of its singularity
at infinity, to a smooth map of the Riemann sphere, pseudoholomorphic for the frozen structure,
whose class in `π₂(M)` has symplectic area between the quantum `κ(L₀, z)` and the mass `m z` lost at
its bubbling point (`exists_pos_forall_exists_sphereIntegral_mem_Icc_off_finset_capping_ne_zero`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). A whole bubble tree at every bubbling point,
carrying the mass lost there, is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Bubble.Tree`. The Floer
cylinders breaking off along the two ends and the long-neck end `L → ∞` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Gromov–Floer compactness for the capping family in a closed manifold, with a bubble at every
bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `Hb` be
period-one `C³` Hamiltonians with `|Hb r| ≤ Bb r`, and let `K_L` be the datum obtained by plumbing
the negative plane with Hamiltonian `Hb 1` into the input end at `1` of the pair of pants with
Hamiltonians `Hb`, along a neck of length `L`. Let `J_L(z, x)` be structures on the tangent spaces
of `M` which, read in the chart at every point of `M`, are `C²` jointly in `(L, z, y)` on
`W × (chart target)` for an open set `W` containing `C × S₀`, for a compact window `C ⊆ (4, ∞)` of
neck lengths and the capped plane `S₀ = ℂ ∖ {0}` (in real coordinates). On `W`, let every
`J_L(z, ·)` be a smooth almost complex structure tamed by `ω`, uniformly tame over every compact
subset of `W` with respect to an injective `C¹` map `e : M → F` into a normed space, such as the
Whitney embedding; and beyond `T₀` let the structures be structures `J_q(t, x)` independent of
`L ∈ C` in the end coordinates of each end `q` of `S = ℂ ∖ {0, 1}`. There are a threshold `δ > 0`
and quanta `κ (L, z) > 0` for `L ∈ C` and `z ∈ S₀` with the following property. Let `uₖ` be smooth
maps from `S₀` to `M` solving `(du - X_{K_{Lₖ}})^{0,1} = 0` there for `J_{Lₖ}(z, u)`, with `Lₖ ∈ C`,
whose loops in the coordinates `(s, t)` of the end at `0` converge pointwise to `x₀ₖ` as `s → ∞` and
to `x_infₖ` as `s → -∞`, with area density in these coordinates integrable over the strip
`ℝ × [0, 1]` and change of capped action
`∫ (uₖ ∘ φ_0)^*ω + ∫₀¹ Hb 0 (t, x₀ₖ(t)) dt - ∫₀¹ Hb ∞ (t, x_infₖ(t)) dt` at most `A`. Then there are
a subsequence `φ`, a limit `L₀ ∈ C` of the neck lengths `L_{φ n}`, a finite set `Z ⊆ S₀`, a map `v`
and masses `m` such that, along `φ`, the conclusions of the energy theorem
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero`) hold:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S₀ \ Z`, and the solutions converge to `v` on `S₀ \ Z`, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves `(dv - X_{K_{L₀}})^{0,1} = 0` on `S₀ \ Z` for `J_{L₀}(z, v)`, with integrable energy
  density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and the energy of `v` over `S₀ \ Z` and the masses
  together are at most `A + Bb 1 + ∑ r, Bb r`;

and moreover every point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres
`cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the structure
`J_{L₀}(z, ·)` frozen at the limit neck length and at `z`, such that the rescaled maps
`y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
`∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ (L₀, z)` and the mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ q ∈ W, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ κ > 0, ∀ q ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × (ℝ × ℝ) → ℝ,
      (∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → 0 < κ (L, z)) ∧
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₀ x_inf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, L k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atTop (𝓝 (x₀ k t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atBot (𝓝 (x_inf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ k t)) - (∫ t in 0..1, Hb inf t (x_inf k t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J L₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v)
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤
          A + Bb one + ∑ r, Bb r ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J L₀ z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ (L₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  set S₀ := {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 0}
  have hS₀ : IsOpen S₀ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  -- The open set of neck lengths `L > 4` and points of `S₀` in `W`, on which the data are defined.
  set W' := W ∩ Ioi 4 ×ˢ S₀
  have hW' : IsOpen W' := hW.inter (isOpen_Ioi.prod hS₀)
  have hX := contDiffOn_hamiltonianVectorFieldInChartAt_capping (n := 2) hω hHb hHbs
  -- The energy theorem, whose tameness hypotheses on `C × S₀` are those on `W`.
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero
      hHb hHbs hBb hW hC hC₄ hCW hJ (fun L hL z hz ↦ hJt (L, z) (hCW ⟨hL, hz⟩))
      (fun D hD hDS ↦
        (hJc _ (hC.prod hD) ((prod_mono subset_rfl fun z hz ↦ hDS z hz).trans hCW)).imp
          fun _ ⟨hκ, h⟩ ↦ ⟨hκ, fun L hL z hz ↦ h (L, z) ⟨hL, hz⟩⟩) hJe he he_inj
  -- The quanta, and the bubbles below the masses, about the points of `W'`.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_tendsto_parametric
      (Ks := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x 1)
      (Kt := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x Complex.I) hW' hS₀ (fun q hq ↦ hq.2.2)
      (fun α ↦ ((hJ α).of_le one_le_two).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ ((hX 1 α).of_le one_le_two).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ ((hX Complex.I α).of_le one_le_two).mono (prod_mono inter_subset_right subset_rfl))
      (fun q hq ↦ hJt q hq.1) subset_rfl (fun q hq ↦ hJ₀ q hq.1)
      (fun D hD hDW ↦ hJc D hD (hDW.trans inter_subset_left))
      (fun D hD hDW ↦ exists_forall_norm_mvfderiv_hamiltonianVectorField_capping_le hω hHb hHbs hD
        (hDW.trans inter_subset_right) he) he he_inj
  have hCW' {L : ℝ} (hL : L ∈ C) {z : ℝ × ℝ} (hz : z ∈ S₀) : (L, z) ∈ W' :=
    ⟨hCW ⟨hL, hz⟩, hC₄ hL, hz⟩
  refine ⟨δ, hδ, κ, fun L hL z hz ↦ hκ _ (hCW' hL hz),
    fun L u x₀ x_inf A hLC hu hfl hx₀ hx_inf hAr hA ↦ ?_⟩
  obtain ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := hacc hLC hu hfl hx₀ hx_inf hAr hA
  refine ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun z hz ↦ ?_⟩
  -- Each solution has integrable, nonnegative energy density on `S₀`, so the bubble theorem with
  -- masses applies along the neck lengths `L (φ n) → L₀`.
  exact hbub (hCW' hL₀ (hZ hz)) hLφ hδ (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n))
    (fun n ↦ (integrableOn_and_setIntegral_floerEnergyDensity_capping_le hω hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC (φ n))) hBb ((hu _).of_le (by norm_cast))
      (fun z hz ↦ hJt (L (φ n), z) (hCW ⟨hLC _, hz⟩) _) (hfl _) (hx₀ _) (hx_inf _) (hAr _) (hA _)
      hS₀.measurableSet subset_rfl).1)
    (fun n y hy ↦ floerEnergyDensity_nonneg hω (hJt (L (φ n), y) (hCW ⟨hLC _, hy⟩) _)
      (hfl _ y hy)) (hconc z hz) hint_v (hm z hz)

/-- **Gromov–Floer compactness for the capping family in a closed manifold, with a pseudoholomorphic
sphere at every bubbling point.** Under the hypotheses of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero`, and if moreover
`ω` is closed, the conclusions of that theorem hold, and every bubbling point `z ∈ Z` carries a
smooth map `b` of the Riemann sphere, pseudoholomorphic for a smooth almost complex structure `J₀`
equal to the frozen structure `J_{L₀}(z, ·)`, to which the solutions rescaled at points `c'ₙ → z` by
factors `εₙ → 0` converge locally uniformly through `e` on the plane, read in the real coordinates
`y = (Re ζ, Im ζ)`; the symplectic area `ω(B)` of its class `B = b_*[S²] ∈ π₂(M, b ∞)` lies between
the quantum `κ(L₀, z)` and the mass `m z` lost at `z`. In particular `B` has positive area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_off_finset_capping_ne_zero
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ q ∈ W, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ κ > 0, ∀ q ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × (ℝ × ℝ) → ℝ,
      (∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → 0 < κ (L, z)) ∧
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₀ x_inf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, L k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atTop (𝓝 (x₀ k t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atBot (𝓝 (x_inf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ k t)) - (∫ t in 0..1, Hb inf t (x_inf k t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J L₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v)
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤
          A + Bb one + ∑ r, Bb r ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
          (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          (∀ x v, J L₀ z x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈
            Icc (κ (L₀, z)) (m z) := by
  obtain ⟨δ, hδ, κ, hκ, hacc⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero hω hHb hHbs hBb
      hW hC hC₄ hCW hJ hJt hJ₀ hJc hJe he he_inj
  refine ⟨δ, hδ, κ, hκ, fun L u x₀ x_inf A hLC hu hfl hx₀ hx_inf hAr hA ↦ ?_⟩
  obtain ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, hbub⟩ := hacc hLC hu hfl hx₀ hx_inf hAr hA
  -- Each bubble is holomorphic for a frozen structure, a smooth structure tamed by `ω`.
  exact ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun z hz ↦
      hω.exists_rescale_sphereIntegral_mem_Icc_of_exists_rescale_lintegral_eval₂_le hωc
        (hJt (L₀, z) (hCW ⟨hL₀, hZ hz⟩)) (hJ₀ (L₀, z) (hCW ⟨hL₀, hZ hz⟩)) he he_inj
        (hκ L₀ hL₀ z (hZ hz)) (u := fun n ↦ u (φ n)) (by simp) (hbub z hz)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
