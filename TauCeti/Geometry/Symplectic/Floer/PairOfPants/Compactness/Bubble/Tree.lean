/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A bubble tree at every bubbling point of Floer pairs of pants in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K` and `J(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}` (read in real
coordinates), `C²` in the charts of `M` and cylindrical on the three ends: `H_q(t) dt` and
`J_q(t)` beyond a height `T₀` of each end `q`, as for the data defining the pair-of-pants product.
Smooth Floer pairs of pants `uₖ` of Floer energy at most `E` have a subsequence converging in `C¹`
off a finite set `Z` of bubbling points to a Floer pair of pants `v` of finite energy on `S \ Z`,
and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there, with
`∫_{S \ Z} ρ(v) + ∑ m z ≤ E`
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, as the constant family of data).

This file proves that, when every frozen structure `J(z, ·)` is a smooth almost complex structure,
a further subsequence carries at every bubbling point `z ∈ Z` a bubble tree of mass `m z`
(`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J(z, ·)` frozen at `z`: a finite tree of
`J(z, ·)`-holomorphic spheres of finite area, found by rescaling the solutions at `z` level by
level, with a mass gap. In the same namespace this is
`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical`. The masses are those of
the energy theorem, so the energy lost at a bubbling point is the mass of the tree attached there.

The trees at the finitely many bubbling points are built one point at a time on a closed disc about
the point that meets `Z` only there, and found along a single subsequence
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`, in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`).

The same construction applies on an open subset `Ω` of a truncation `S_R`, for the pair-of-pants
perturbation of fixed Hamiltonians and structures tame over `S_R` with uniform constants: given the
masses at a finite set of bubbling points in `Ω`, a subsequence carries a bubble tree of the mass at
each of them (`exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation`). This is
the form used on the pieces of families that break into pairs of pants, such as plumbed
four-punctured spheres.

The data are fixed, as for the moduli spaces of pairs of pants that define the product. Bubble
trees along families of data over a window of parameters, at the bubbling points of the Floer
cylinders breaking off the ends, and the attachment of the trees to the limit are not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Bubble trees of Floer pairs of pants on part of a truncation.** Let `wₙ` be smooth Floer
pairs of pants of period-one `C³` Hamiltonians `H` on an open subset `Ω` of a truncation `S_R`, for
structures `J` tamed by `ω` and uniformly tame with respect to `e` over `S_R`, with every frozen
structure `J(z, ·)` smooth, and with integrable energy densities on `Ω`. If the energies of `wₙ`
over small discs about the points of a finite set `Z ⊆ Ω` converge to positive masses `m z` plus
the integrals of an integrable function `f`, then a subsequence carries a bubble tree of mass `m z`
at every `z ∈ Z`. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r))) {R : ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    {w : ℕ → ℝ × ℝ → M} (hw : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) Ω)
    (hfl : ∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w n y))
      (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (w n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n)) Ω)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ Ω) {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ω \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) J₀ e η
        (w ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hΩS := hΩT.trans (preimage_truncation_subset_thricePuncturedSphereReal R)
  exact exists_strictMono_forall_mem_exists_isBubbleTree hω he he_inj hΩ
    (fun α ↦ (hJ α).mono (prod_mono hΩS subset_rfl))
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs 1
      α).mono (prod_mono hΩS subset_rfl))
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs
      Complex.I α).mono (prod_mono hΩS subset_rfl))
    (fun z hz ↦ hJt z (hΩT hz)) (fun _ _ hD ↦ ⟨c, hc, fun z hz ↦ hJc z (hΩT (hD hz))⟩)
    (fun _ _ hD ↦ ⟨B, fun z hz ↦ hB z (hΩT (hD hz))⟩) hw hfl hint hZ
    (fun z hz ↦ hJ₀ z (hΩT (hZ hz))) hf hm hm₀

/-- **Gromov–Floer compactness for Floer pairs of pants in a closed manifold, with a bubble tree at
every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K`,
`J(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, read in real coordinates, such
that, read in the chart at every point of `M`, the structures and the Hamiltonian vector fields
are `C²` on `S × (chart target)`; the structures `J(z, ·)` are tamed by `ω`, uniformly tame with
respect to `e` and with bounded Hamiltonian vector fields over every compact subset of `S`, and
every frozen structure `J(z, ·)` is a smooth almost complex structure; beyond the height `T₀` of
every end `q` the perturbation is `H_q(t) dt` in the end chart `φ_q` and the structure is
`J_q(t)`, for period-one `C³` Hamiltonians `H_q`; and `e : M → F` is an injective `C¹` map into a
normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the following
property.

Let `uₖ` be smooth solutions of `(du - X_K)^{0,1} = 0` on `S` for `J(z, u)`, with integrable energy
density and Floer energy at most `E` over `S`. Then there are a subsequence `φ`, a finite set
`Z ⊆ S` with `#Z * δ ≤ E`, a map `v` and masses `m` such that

* `v` is `C¹` on `S \ Z`, the solutions converge to it on `S \ Z` locally uniformly after applying
  `e`, and it solves the Floer equation there, with integrable energy density;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{S \ Z} ρ(v) + ∑ m z ≤ E`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth structure
  `J₀ = J(z, ·)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    {T₀ : ℝ} (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ q s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄,
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z,
          ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ K (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- The energy theorem, for the data as a constant family over the parameter `0 ∈ ℝ`.
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical
      hω (K := fun (_ : ℝ) ↦ K) (J := fun (_ : ℝ) ↦ J) (W := univ ×ˢ S) (C := {0})
      (isOpen_univ.prod hS) isCompact_singleton (prod_mono (subset_univ _) subset_rfl)
      (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α)
        fun q hq ↦ ⟨hq.1.2, hq.2⟩)
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α)
        fun q hq ↦ ⟨hq.1.2, hq.2⟩)
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α)
        fun q hq ↦ ⟨hq.1.2, hq.2⟩)
      (fun _ _ ↦ hJt)
      (fun D hD hDS ↦ (hJc D hD hDS).imp fun _ h ↦ ⟨h.1, fun _ _ ↦ h.2⟩)
      (fun D hD hDS ↦ (hB D hD hDS).imp fun _ h _ _ ↦ h) (fun _ _ ↦ hKH) hH hHs
      (fun _ _ ↦ hJe) he he_inj
  refine ⟨δ, hδ, fun u E hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, -, -, -, Z, v, m, hZ, hcard, -, -, hv, hconv, -, -, hvfl, hint_v, hδm, hm, hmE⟩ :=
    hacc (p := fun _ ↦ 0) (fun _ ↦ rfl) hu hfl hint hE
  -- One further subsequence carries a bubble tree at every bubbling point.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree hω
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hS hJ hXs hXt hJt hJc hB
    (u := u ∘ φ) (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n)) (fun n ↦ hint (φ n))
    hZ (fun z hz ↦ hJ₀ z (hZ hz)) hint_v hm fun z hz ↦ hδ.trans_le (hδm z hz)
  exact ⟨φ ∘ χ, hφ.comp hχ, Z, v, m, hZ, hcard, hv, hconv.comp_tendsto hχ.tendsto_atTop, hvfl,
    hint_v, hδm, fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop, hmE, htree⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
