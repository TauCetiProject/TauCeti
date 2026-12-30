/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Closed
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A bubble tree at every bubbling point of the input-exchange family capped at `0`

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants gives a cylinder whose counts compare with continuation
maps. The comparison runs along the input-exchange family capped at `0`: the perturbations
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `c ∈ [0, 1]`, at a fixed neck length
`L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, with structures `J_c`. In a closed manifold `M`, a
sequence of smooth solutions `uₖ` for parameters `cₖ` in a compact window `C ⊆ [0, 1]`, of
bounded topological energy, has a subsequence whose parameters converge to some `c₀ ∈ C`,
converging in `C¹` off a finite set `Z ⊆ S₁` of bubbling points to a solution `v` for the limit
datum, and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`),
and one bubble, a single sphere of area at most `m z`
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one`).

This file proves that, when every frozen structure `J_c(z, ·)` is a smooth almost complex
structure, a further subsequence carries at every bubbling point `z ∈ Z` a bubble tree of mass
`m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J_{c₀}(z, ·)` frozen at the limit
parameter and at `z`: a finite tree of `J_{c₀}(z, ·)`-holomorphic spheres of finite area, found by
rescaling the solutions at `z` level by level, with a mass gap
(`exists_pos_forall_exists_isBubbleTree_off_finset_cappedExchange_ne_one`, in the same namespace).
The masses are those of the energy theorem, so the energy lost at a bubbling point is the mass of
the tree attached there. The bubbling point may be the point `0` where the plane is inserted, which
is an ordinary point of `S₁`.

The trees come from the bubble trees of a family of data at all the bubbling points at once, read
on an open set containing `{c₀} × S₁`
(`exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), applied to the data on `W ∩ (ℝ × S₁)`, where
the Hamiltonian vector fields of the family are `C²` in the charts of `M`
(`contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation`) and bounded over compact
sets (`exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedExchange_le`). That theorem reads
the data at parameters near `c₀`, possibly outside `C`, so, as for the bubbles of the family, the
structures are assumed tamed by `ω` on the open set `W` of data off the puncture `1`, and uniformly
tame over its compact subsets off the puncture.

The chains of Floer cylinders breaking off the two ends, with which these trees form the broken
limit of the family, are attached in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.BrokenLimit`. The bubble
trees at the bubbling points of those cylinders, and the energy carried by the necks, are not
treated here.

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
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L : ℝ} {e : M → F}

/-- **Bubble trees at the bubbling points of a limit of the capped input-exchange family.** Let
the structures `J_c(z, x)` of the input-exchange family capped at `0` be `C²` in the charts of `M`
jointly in `(c, z)` on an open set `W`, tamed by `ω` at the points of `W` off the puncture `1` and
uniformly tame with respect to `e` over the compact subsets of `W` off the puncture, and let `W`
contain `{c₀} × S₁`, where `S₁ = ℂ ∖ {1}`. Let `uₙ` be smooth solutions on `S₁` of the Floer
equation for parameters `cₙ → c₀`, with energy densities integrable over `S₁`, and let a finite set
`Z ⊆ S₁`, at whose points the frozen structures `J_{c₀}(z, ·)` are smooth almost complex
structures, carry masses `m z > 0` for a function `f` integrable on `S₁ \ Z`, as at the bubbling
points of the limit theorem of the family. Then along one subsequence every `z ∈ Z` carries a
bubble tree of mass `m z` for `J_{c₀}(z, ·)`.

The data are read on the open set `W ∩ (ℝ × S₁)`, which contains `{c₀} × S₁`, with the bounds on
the Hamiltonian vector fields of the family over its compact subsets, by
`exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset`. -/
private theorem exists_strictMono_forall_mem_exists_isBubbleTree_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, equivRealProdCLM.symm q.2 ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 1) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {c : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : {c₀} ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W) (hc : Tendsto c atTop (𝓝 c₀))
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ n z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c n) z (u n z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x Complex.I)
          (u n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x Complex.I)
      (u n)) {z | equivRealProdCLM.symm z ≠ 1})
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1})
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c₀ z x v = J₀ x v)
    {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L (c n) (equivRealProdCLM.symm z) x Complex.I)
      (u n) y) atTop (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J c₀ z x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω
        (fun n z x ↦ cappedExchangePerturbation H L (c (χ n)) (equivRealProdCLM.symm z) x 1)
        (fun n z x ↦ cappedExchangePerturbation H L (c (χ n)) (equivRealProdCLM.symm z) x
          Complex.I)
        J₀ e η (u ∘ χ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hS₁ : IsOpen {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} :=
    isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hX (w : ℂ) (α : M) := (contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation
    (n := 2) hω hH hHs hL w α).mono (prod_mono (inter_subset_right (s := W)) subset_rfl)
  -- The data are read on the open set `W ∩ (ℝ × S₁)`, which contains `{c₀} × S₁`.
  obtain ⟨χ, hχ, htree⟩ :=
    hω.exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset
    (Ks := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
    (Kt := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj (hW.inter (isOpen_univ.prod hS₁)) hS₁
    (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl)) (hX 1) (hX Complex.I)
    (fun c z hcz hz ↦ hJt (c, z) hcz.1 hz)
    (fun C D hC hD hCD hDS ↦ (hJc _ (hC.prod hD) (hCD.trans inter_subset_left)
      fun q hq ↦ hDS hq.2).imp fun _ h ↦ ⟨h.1, fun c hc z hz ↦ h.2 (c, z) ⟨hc, hz⟩⟩)
    (fun C D hC hD _ hDS ↦ (exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedExchange_le
      hω hH hHs hL (hC.prod hD) (fun q hq ↦ hDS hq.2) he).imp
      fun _ h c hc z hz ↦ h (c, z) ⟨hc, hz⟩)
    hc hu hfl hint hZ (fun q hq ↦ ⟨hc₀ ⟨hq.1, hZ hq.2⟩, trivial, hZ hq.2⟩) hJ₀ hf hm hm₀
    (θ := fun _ ↦ 1) fun _ _ ↦ one_pos
  exact ⟨χ, hχ, fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, _, hT⟩ ↦ ⟨hJz, η, hη, hT⟩⟩

/-- **Gromov–Floer compactness for the input-exchange family capped at `0` in a closed manifold,
with a bubble tree at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed
manifold `M`, let `H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`, fix a neck length
`L > 4`, and let `K_c` be the perturbations of the input-exchange family capped at `0`. Let
`J_c(z, x)` be structures on the tangent spaces of `M`, which read in the chart at every point of
`M` are `C²` jointly in `(c, z, y)` on `W × (chart target)` for an open `W ⊇ C × S₁`, where
`C ⊆ [0, 1]` is a compact window of parameters and `S₁ = ℂ ∖ {1}` the capped domain (in real
coordinates), and which beyond `T₀` are structures `J_q(t, x)` independent of `c` in the end
coordinates of each input end and of the output end recentred at `c`. Let `e : M → F` be an
injective `C¹` map into a normed space, such as the Whitney embedding. Let moreover the structures
`J_c(z, ·)` be tamed by `ω` for `(c, z) ∈ W` off the puncture `1`, uniformly tame with respect to
`e` over every compact subset of `W` off the puncture, and let every frozen structure
`J_c(z, ·)`, `c ∈ C`, `z ∈ S₁`, be a smooth almost complex structure. There is a threshold
`δ > 0` with the following property.

Let `uₖ` be smooth maps from `S₁` to `M` solving the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0`
there for `J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose loops along the input end at `1` and along the
output end recentred at `cₖ` converge pointwise to loops `x₁ₖ` and `x_∞ₖ`, with integrable area
densities over `S = ℂ ∖ {0, 1}` and topological energy
`∫_S uₖ^*ω + ∫₀¹ H_1(t, x₁ₖ t) dt - ∫₀¹ H_∞(t, x_∞ₖ t) dt` at most `A`. Write
`E₀ = A + (B_0 + (B_0 + B_1 + B_∞))`. Then there are a subsequence `φ`, a limit `c₀ ∈ C` of the
parameters `c_{φ n}`, a finite set `Z ⊆ S₁` with `#Z * δ ≤ E₀`, a map `v` and masses `m` such
that

* `v` is `C¹` on `S₁ \ Z`, the solutions converge to it on `S₁ \ Z` locally uniformly after
  applying `e` and pointwise in `M`, and it solves the Floer equation for `K_{c₀}`, `J_{c₀}` there,
  with integrable energy density;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{S₁ \ Z} ρ(v) + ∑ m z ≤ E₀`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the energies of the
  data at the parameters `c_{φ n}` and the smooth structure `J_{c₀}(z, ·)` frozen at the limit
  parameter and at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the
  trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_off_finset_cappedExchange_ne_one
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, equivRealProdCLM.symm q.2 ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 1) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧ Z.card * δ ≤ A + (B zero + ∑ q, B q) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + (B zero + ∑ q, B q) ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J c₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I)
            J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  set S₁ := {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1}
  have hS₁ : IsOpen S₁ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  -- The energy theorem, whose taming and uniform taming are needed only over `C × S₁`.
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one
      hω hH hHs hB hL hW hC hC₀₁ hCW hJ (fun c hc z hz ↦ hJt (c, z) (hCW ⟨hc, hz⟩) hz)
      (fun D hD hD₁ ↦ (hJc _ (hC.prod hD) ((prod_mono subset_rfl fun z hz ↦ hD₁ z hz).trans hCW)
        fun q hq ↦ hD₁ q.2 hq.2).imp fun _ h ↦ ⟨h.1, fun c hc z hz ↦ h.2 (c, z) ⟨hc, hz⟩⟩)
      hJe hJe' he he_inj
  refine ⟨δ, hδ, fun c u x₁ xinf A hcC hu hfl hx₁ hxinf harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, -, hv, hconv, hpt, -, hvfl, hint_v, hδm, hm, hmE⟩ :=
    hacc hcC hu hfl hx₁ hxinf harea htop
  -- The energy densities are integrable over the capped domain `S₁`, since the end loops converge.
  have hSS₁ : thricePuncturedSphereReal ⊆ S₁ := fun z hz ↦
    (mem_thricePuncturedSphereReal_iff.1 hz).2
  have hint₁ (k : ℕ) :=
    hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation_ne_one hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB hL (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
      (((hu k).mono hSS₁).of_le (by norm_cast)) (hx₁ k) (hxinf k) (harea k)
      (J := fun z ↦ J (c k) z (u k z))
      (fun z hz ↦ hJt (c k, z) (hCW ⟨hcC k, hSS₁ hz⟩) (hSS₁ hz) _)
      (fun z hz ↦ hfl k z (hSS₁ hz))
  -- One further subsequence `χ` carries a bubble tree at every bubbling point.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_cappedExchange hω hH
    hHs hL hW hJ hJt hJc he he_inj
    ((prod_mono (singleton_subset_iff.2 hc₀) subset_rfl).trans hCW) hcφ (fun n ↦ hu (φ n))
    (fun n ↦ hfl (φ n)) (fun n ↦ hint₁ (φ n)) hZ (fun z hz ↦ hJ₀ c₀ hc₀ z (hZ hz)) hint_v hm
    fun z hz ↦ hδ.trans_le (hδm z hz)
  have hχt := hχ.tendsto_atTop
  exact ⟨φ ∘ χ, hφ.comp hχ, c₀, hc₀, hcφ.comp hχt, Z, v, m, hZ,
    card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le hω hS₁.measurableSet
      (fun z hz ↦ hJt (c₀, z) (hCW ⟨hc₀, hz.1⟩) hz.1 _) hvfl hδm hmE, hv,
    hconv.comp_tendsto hχt, fun y hy ↦ (hpt y hy).comp hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE, htree⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
