/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A bubble tree at every bubbling point of the capping family

The pair-of-pants product is unital on the right because gluing the negative PSS plane of `H_1`
into the input at `1` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts compare
with continuation maps. The comparison runs along the capping family: the perturbations
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_1) H 1 L`, for neck lengths `L > 4`, on
the capped plane `S₀ = ℂ ∖ {0}`, with structures `J_L`. In a closed manifold `M`, a sequence of
smooth solutions `uₖ` for neck lengths `Lₖ` in a compact window `C ⊆ (4, ∞)`, of bounded change of
capped action, has a subsequence whose neck lengths converge to some `L₀ ∈ C`, converging in `C¹`
on `S₀` off a finite set `Z` of bubbling points to a solution `v` for `L₀`, and every `z ∈ Z`
carries a mass `m z ≥ δ`, the energy lost there (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero`), and
one bubble, a single plane of area at most `m z`
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero`).

This file proves that, when every frozen structure `J_L(z, ·)` is a smooth almost complex
structure, a further subsequence carries at every bubbling point `z ∈ Z` a bubble tree of mass
`m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J_{L₀}(z, ·)` frozen at the limit
neck length and at `z`: a finite tree of `J_{L₀}(z, ·)`-holomorphic spheres of finite area, found
by rescaling the solutions at `z` level by level, with a mass gap
(`exists_pos_forall_exists_isBubbleTree_off_finset_capping_ne_zero`, in the same namespace). The
masses are those of the energy theorem, so the energy lost at a bubbling point is the mass of the
tree attached there, and there are at most `E / δ` bubbling points for the energy bound `E` of the
solutions. The point `1`, where the plane is inserted, is an ordinary point of `S₀`.

The trees come from the bubble trees of a family of data at all the bubbling points at once, read
on an open set containing `{L₀} × S₀`
(`exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), applied to the data on the open set of points of
`W` with `L > 4` and `z ∈ S₀`, where the Hamiltonian vector fields of the family are `C²` in the
charts of `M` (`contDiffOn_hamiltonianVectorFieldInChartAt_capping`) and bounded over compact sets
(`exists_forall_norm_mvfderiv_hamiltonianVectorField_capping_le`). That theorem reads the data at
neck lengths near `L₀`, possibly outside `C`, so, as for the bubbles of the family, the structures
are assumed tamed by `ω` on the open set `W` of data over `S₀`, and uniformly tame over its compact
subsets over `S₀`.

The Floer cylinders breaking off along the two ends, with bubble trees at the bubbling points of
those cylinders, are read along one subsequence with these trees in
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_capping`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.BrokenLimit`. Not treated here
are the energy carried by the necks and the long-neck end `L → ∞`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Gromov–Floer compactness for the capping family in a closed manifold, with a bubble tree at
every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `Hb` be
period-one `C³` Hamiltonians with `|Hb r| ≤ Bb r`, and let `K_L` be the datum obtained by plumbing
the negative plane with Hamiltonian `Hb 1` into the input end at `1` of the pair of pants with
Hamiltonians `Hb`, along a neck of length `L`. Let `J_L(z, x)` be structures on the tangent spaces
of `M` which, read in the chart at every point of `M`, are `C²` jointly in `(L, z, y)` on
`W × (chart target)` for an open set `W` containing `C × S₀`, for a compact window `C ⊆ (4, ∞)` of
neck lengths and the capped plane `S₀ = ℂ ∖ {0}` (in real coordinates), and which beyond `T₀` are
structures `J_q(t, x)` independent of `L ∈ C` in the end coordinates of each end `q` of
`S = ℂ ∖ {0, 1}`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the Whitney
embedding. Let moreover the structures `J_L(z, ·)` be tamed by `ω` for `(L, z) ∈ W` with `z ∈ S₀`,
uniformly tame with respect to `e` over every compact subset of `W` lying over `S₀`, and let every
frozen structure `J_L(z, ·)`, `L ∈ C`, `z ∈ S₀`, be a smooth almost complex structure. There is a
threshold `δ > 0` with the following property.

Let `uₖ` be smooth maps from `S₀` to `M` solving `(du - X_{K_{Lₖ}})^{0,1} = 0` there for
`J_{Lₖ}(z, u)`, with `Lₖ ∈ C`, whose loops in the coordinates `(s, t)` of the end at `0` converge
pointwise to `x₀ₖ` as `s → ∞` and to `x_infₖ` as `s → -∞`, with area density in these coordinates
integrable over the strip `ℝ × [0, 1]` and change of capped action
`∫ (uₖ ∘ φ_0)^*ω + ∫₀¹ Hb 0 (t, x₀ₖ(t)) dt - ∫₀¹ Hb ∞ (t, x_infₖ(t)) dt` at most `A`. Write
`E₀ = A + Bb 1 + ∑ r, Bb r`. Then there are a subsequence `φ`, a limit `L₀ ∈ C` of the neck lengths
`L_{φ n}`, a finite set `Z ⊆ S₀` with `#Z * δ ≤ E₀`, a map `v` and masses `m` such that

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S₀ \ Z`, and the solutions converge to `v` on `S₀ \ Z`, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves `(dv - X_{K_{L₀}})^{0,1} = 0` on `S₀ \ Z` for `J_{L₀}(z, v)`, with integrable energy
  density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{S₀ \ Z} ρ(v) + ∑ m z ≤ E₀`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the energies of the
  data at the neck lengths `L_{φ n}` and the smooth structure `J_{L₀}(z, ·)` frozen at the limit
  neck length and at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the
  trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_off_finset_capping_ne_zero
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, equivRealProdCLM.symm q.2 ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 0) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J L z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₀ x_inf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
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
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧ Z.card * δ ≤ A + Bb one + ∑ r, Bb r ∧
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
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J L₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I)
            J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  set S₀ := {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 0}
  have hS₀ : IsOpen S₀ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hX := contDiffOn_hamiltonianVectorFieldInChartAt_capping (n := 2) hω hHb hHbs
  -- The energy theorem, whose taming and uniform taming are needed only over `C × S₀`.
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero
      hHb hHbs hBb hW hC hC₄ hCW hJ (fun L hL z hz ↦ hJt (L, z) (hCW ⟨hL, hz⟩) hz)
      (fun D hD hDS ↦ (hJc _ (hC.prod hD) ((prod_mono subset_rfl fun z hz ↦ hDS z hz).trans hCW)
        fun q hq ↦ hDS q.2 hq.2).imp fun _ h ↦ ⟨h.1, fun L hL z hz ↦ h.2 (L, z) ⟨hL, hz⟩⟩)
      hJe he he_inj
  refine ⟨δ, hδ, fun L u x₀ x_inf A hLC hu hfl hx₀ hx_inf hAr hA ↦ ?_⟩
  obtain ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := hacc hLC hu hfl hx₀ hx_inf hAr hA
  -- One further subsequence `χ` carries a bubble tree at every bubbling point. The data are read
  -- on the open set of points of `W` with `L > 4` over `S₀`, which contains `{L₀} × S₀`, and each
  -- solution has integrable energy density over `S₀`.
  obtain ⟨χ, hχ, htree⟩ :=
    hω.exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset
      (Ks := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x 1)
      (Kt := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x Complex.I)
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj (hW.inter (isOpen_Ioi.prod hS₀)) hS₀
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hX 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hX Complex.I α).mono (prod_mono inter_subset_right subset_rfl))
      (fun L z hq ↦ hJt (L, z) (inter_subset_left hq))
      (fun C D hC hD hCD hDS ↦ (hJc _ (hC.prod hD) (hCD.trans inter_subset_left)
        fun q hq ↦ hDS hq.2).imp fun _ h ↦ ⟨h.1, fun L hL z hz ↦ h.2 (L, z) ⟨hL, hz⟩⟩)
      (fun C D hC hD hCD _ ↦ (exists_forall_norm_mvfderiv_hamiltonianVectorField_capping_le hω
        hHb hHbs (hC.prod hD) (hCD.trans inter_subset_right) he).imp
          fun _ h L hL z hz ↦ h (L, z) ⟨hL, hz⟩)
      hLφ (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n))
      (fun n ↦ (integrableOn_and_setIntegral_floerEnergyDensity_capping_le hω hHb
        (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC (φ n))) hBb ((hu _).of_le (by norm_cast))
        (fun z hz ↦ hJt (L (φ n), z) (hCW ⟨hLC _, hz⟩) hz _) (hfl _) (hx₀ _) (hx_inf _) (hAr _)
        (hA _) hS₀.measurableSet subset_rfl).1)
      hZ ((prod_mono (singleton_subset_iff.2 hL₀) hZ).trans
        (subset_inter hCW (prod_mono hC₄ subset_rfl)))
      (fun z hz ↦ hJ₀ L₀ hL₀ z (hZ hz)) hint_v hm (fun z hz ↦ hδ.trans_le (hδm z hz))
      (θ := fun _ ↦ 1) fun _ _ ↦ one_pos
  have hχt := hχ.tendsto_atTop
  exact ⟨φ ∘ χ, hφ.comp hχ, L₀, hL₀, hLφ.comp hχt, Z, v, m, hZ,
    card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le hω hS₀.measurableSet
      (fun z hz ↦ hJt (L₀, z) (hCW ⟨hL₀, hz.1⟩) hz.1 _) hvfl hδm hmE,
    fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε), hv, hconv.comp_tendsto hχt,
    fun y hy ↦ (hpt y hy).comp hχt, fun α ↦ (hdconv α).comp_tendsto hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, _, hT⟩ ↦ ⟨hJz, η, hη, hT⟩⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
