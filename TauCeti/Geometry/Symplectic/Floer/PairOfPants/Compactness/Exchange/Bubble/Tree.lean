/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.Limit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A bubble tree at every bubbling point of the input-exchange family

Graded commutativity of the pair-of-pants product compares the product with the product of the
exchanged inputs through the input-exchange family of Floer data on `S = ℂ ∖ {0, 1}`: the
perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`, `c ∈ [0, 1]`, whose output end is
the end at `∞` recentred at `c`, with structures `J_c`. In a closed manifold `M`, a sequence of
smooth solutions `uₖ` for parameters `cₖ` in a compact window `C ⊆ [0, 1]`, of bounded topological
energy, has a subsequence whose parameters converge to some `c₀ ∈ C`, converging in `C¹` off a
finite set `Z ⊆ S` of bubbling points to a solution `v` for the limit datum, and every `z ∈ Z`
carries a mass `m z ≥ δ`, the energy lost there (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange`).

This file proves that, when every frozen structure `J_c(z, ·)` is a smooth almost complex
structure, a further subsequence carries at every bubbling point `z ∈ Z` a bubble tree of mass
`m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J_{c₀}(z, ·)` frozen at the limit
parameter and at `z`: a finite tree of `J_{c₀}(z, ·)`-holomorphic spheres of finite area, found by
rescaling the solutions at `z` level by level, with a mass gap
(`exists_pos_forall_exists_isBubbleTree_off_finset_exchange`, in the same namespace). The masses
are those of the energy theorem, so the energy lost at a bubbling point is the mass of the tree
attached there.

The trees come from the bubble trees of a family of data at all the bubbling points at once
(`exists_strictMono_forall_mem_exists_isBubbleTree_parametric`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), which reads the data on a set `C' × U`, for a
neighbourhood `C'` of the limit parameter and an open neighbourhood `U` of `Z`. The set `C'` may
contain parameters outside `C`, so, as for the bubbles of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_exchange`, the structures are
assumed tamed by `ω` on the open set `W` of data over `S`, and uniformly tame over its compact
subsets lying over `S`. The tube lemma gives a compact `C'` with `C' × U ⊆ W`, for `U` a
neighbourhood of `Z` whose closure is a compact subset of `S`.

The chains of Floer cylinders breaking off the three ends, with which these trees form the broken
limit of the family, are attached in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.BrokenLimit`. The bubble trees
at the bubbling points of those cylinders, and the energy carried by the necks, are not treated
here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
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

/-- **Bubble trees at the bubbling points of a limit of the input-exchange family.** Let the
structures `J_c(z, x)` of the input-exchange family be `C²` in the charts of `M` jointly in
`(c, z)` on an open set `W`, tamed by `ω` at the points of `W` over `S = ℂ ∖ {0, 1}` and uniformly
tame with respect to `e` over the compact subsets of `W` lying over `S`, and let `W` contain
`{c₀} × S`. Let `uₙ` be smooth solutions on `S` of the Floer equation for parameters `cₙ → c₀`,
with integrable energy densities, and let a finite set `Z ⊆ S`, at whose points the frozen
structures `J_{c₀}(z, ·)` are smooth almost complex structures, carry masses `m z > 0` for a
function `f` integrable on `S \ Z`, as at the bubbling points of the limit theorem of the family.
Then along one subsequence every `z ∈ Z` carries a bubble tree of mass `m z` for `J_{c₀}(z, ·)`.

The rescalings at `z` read the data at parameters near `c₀`, which is why taming is assumed on `W`
rather than at `c₀` only: the tube lemma gives a compact neighbourhood `C'` of `c₀` with
`C' × U ⊆ W` for an open neighbourhood `U` of `Z` of compact closure in `S`, over which
`exists_strictMono_forall_mem_exists_isBubbleTree_parametric` applies. -/
private theorem exists_strictMono_forall_mem_exists_isBubbleTree_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {c : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : {c₀} ×ˢ thricePuncturedSphereReal ⊆ W) (hc : Tendsto c atTop (𝓝 c₀))
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) thricePuncturedSphereReal)
    (hfl : ∀ n, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c n) z (u n z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x Complex.I)
          (u n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x Complex.I) (u n))
      thricePuncturedSphereReal)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ thricePuncturedSphereReal)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c₀ z x v = J₀ x v)
    {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (thricePuncturedSphereReal \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x Complex.I) (u n) y)
      atTop (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J c₀ z x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω
        (fun n z x ↦ exchangePerturbation H (c (χ n)) (equivRealProdCLM.symm z) x 1)
        (fun n z x ↦ exchangePerturbation H (c (χ n)) (equivRealProdCLM.symm z) x Complex.I)
        J₀ e η (u ∘ χ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- An open neighbourhood `U` of `Z` whose closure `K` is a compact subset of `S`.
  obtain ⟨r, hr, hrS⟩ := Z.finite_toSet.isCompact.exists_cthickening_subset_open hS hZ
  set U := thickening r (Z : Set (ℝ × ℝ))
  have hK : IsCompact (cthickening r (Z : Set (ℝ × ℝ))) :=
    Z.finite_toSet.isCompact.cthickening
  have hUS : U ⊆ S := thickening_subset_cthickening r _ |>.trans hrS
  -- By the tube lemma, a compact neighbourhood `C'` of `c₀` has `C' × K ⊆ W`.
  obtain ⟨A, V, hA, -, hcA, hKV, hAV⟩ := generalized_tube_lemma isCompact_singleton hK hW
    ((prod_mono subset_rfl hrS).trans hc₀)
  obtain ⟨C', hC', hC'A, hC'c⟩ := local_compact_nhds (hA.mem_nhds (hcA rfl))
  have hC'U : C' ×ˢ U ⊆ W ∩ univ ×ˢ S := fun q hq ↦
    ⟨hAV ⟨hC'A hq.1, hKV (thickening_subset_cthickening r _ hq.2)⟩, trivial, hUS hq.2⟩
  have hCD {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDU : D ⊆ U) :
      IsCompact (C' ×ˢ D) ∧ C' ×ˢ D ⊆ W ∧ ∀ q ∈ C' ×ˢ D, q.2 ∈ S :=
    ⟨hC'c.prod hD, fun q hq ↦ (hC'U ⟨hq.1, hDU hq.2⟩).1, fun q hq ↦ hUS (hDU hq.2)⟩
  have hX (w : ℂ) (α : M) := (hω.contDiffOn_hamiltonianVectorFieldInChartAt_exchangePerturbation
    hH hHs w α).mono (prod_mono (inter_subset_right (s := W)) subset_rfl)
  exact hω.exists_strictMono_forall_mem_exists_isBubbleTree_parametric
    (Ks := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
    (Kt := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x Complex.I)
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj (hW.inter (isOpen_univ.prod hS)) hC'
    isOpen_thickening hC'U (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
    (hX 1) (hX Complex.I) (fun p hp z hz ↦ hJt (p, z) (hC'U (mk_mem_prod hp hz)).1 (hUS hz))
    (fun D hD hDU ↦ (hJc _ (hCD hD hDU).1 (hCD hD hDU).2.1 (hCD hD hDU).2.2).imp
      fun _ h ↦ ⟨h.1, fun p hp z hz ↦ h.2 (p, z) (mk_mem_prod hp hz)⟩)
    (fun D hD hDU ↦ (hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_exchange_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) (hCD hD hDU).1 (hCD hD hDU).2.2 he).imp
      fun _ h p hp z hz ↦ h (p, z) (mk_mem_prod hp hz))
    hc (fun n ↦ (hu n).mono hUS) (fun n y hy ↦ hfl n y (hUS hy)) (fun n ↦ (hint n).mono_set hUS)
    (self_subset_thickening hr _) hJ₀ (hf.mono_set (sdiff_subset_sdiff_left hUS)) hm hm₀

/-- **Gromov–Floer compactness for the input-exchange family in a closed manifold, with a bubble
tree at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let
`H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`, and let `K_c` be the perturbations of
the input-exchange family. Let `J_c(z, x)` be structures on the tangent spaces of `M`, which read
in the chart at every point of `M` are `C²` jointly in `(c, z, y)` on `W × (chart target)` for an
open `W ⊇ C × S`, where `C ⊆ [0, 1]` is a compact window of parameters and `S = ℂ ∖ {0, 1}` (in
real coordinates), and which beyond `T₀` are structures `J_q(t, x)` independent of `c` in the end
chart `φ_q` of each input end `q` and in the chart `(s, t) ↦ φ_∞(-s, t) + (c, 0)` of the output
end recentred at `c`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding. Let moreover the structures `J_c(z, ·)` be tamed by `ω` for `(c, z) ∈ W` with
`z ∈ S`, uniformly tame with respect to `e` over every compact subset of `W` lying over `S`, and
let every frozen structure `J_c(z, ·)`, `c ∈ C`, `z ∈ S`, be a smooth almost complex structure.
There is a threshold `δ > 0` with the following property.

Let `uₖ` be smooth maps from `S` to `M` solving the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0`
for the structures `J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose input loops `uₖ(φ_q(R + i t))` and
recentred output loops `uₖ(cₖ + φ_∞(-R + i t))` converge pointwise to loops `xₖ q` as `R → ∞`,
whose symplectic area densities are integrable over `S`, and whose topological energy
`∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`. Then there are a subsequence `φ`, a limit
`c₀ ∈ C` of the parameters `c_{φ n}`, a finite set `Z ⊆ S` with `#Z * δ ≤ A + B₀ + B₁ + B_∞`, a
map `v` and masses `m` such that

* `v` is `C¹` on `S \ Z`, the solutions converge to it on `S \ Z` locally uniformly after applying
  `e` and pointwise in `M`, and it solves the Floer equation for `K_{c₀}`, `J_{c₀}` there, with
  integrable energy density;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{S \ Z} ρ(v) + ∑ m z ≤ A + B₀ + B₁ + B_∞`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the energies of the
  data at the parameters `c_{φ n}` and the smooth structure `J_{c₀}(z, ·)` frozen at the limit
  parameter and at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the
  trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_off_finset_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q ≠ Puncture.inf, ∀ s t x, T₀ ≤ s → J c (endChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s →
      J c (endChart Puncture.inf (-s, t) + (c, 0)) x = Jq Puncture.inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ q ≠ Puncture.inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop
          (𝓝 (x k Puncture.inf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + ∑ q, B q ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + ∑ q, B q ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J c₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hJtC (c : ℝ) (hc : c ∈ C) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    hJt (c, z) (hCW (mk_mem_prod hc hz)) hz
  -- The limit on `S` with its bubbling points and their masses.
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange
      hω hH hHs hB hW hC hC₀₁ hCW hJ hJtC (fun D hD hDS ↦ (hJc _ (hC.prod hD)
        ((prod_mono subset_rfl hDS).trans hCW) fun q hq ↦ hDS hq.2).imp
          fun _ h ↦ ⟨h.1, fun c hc z hz ↦ h.2 (c, z) (mk_mem_prod hc hz)⟩)
      (fun c hc q hq s t x hs ↦ by
        rw [Puncture.endSign_eq_one hq, one_mul]
        exact hJe c hc q hq s t x hs) hJe' he he_inj
  refine ⟨δ, hδ, fun c u x A hcC hu hfl hx hxinf harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, -, hv, hconv, hpt, -, hvfl, hint_v, hδm, hm, hmE⟩ :=
    hacc hcC hu hfl hx hxinf harea htop
  -- The energy densities are integrable over `S`, since the end loops converge.
  have hint (k : ℕ) :=
    hω.integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto_endLoop hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
      ((hu k).of_le (by norm_cast)) (hx k) (hxinf k) (harea k)
      (J := fun z ↦ J (c k) z (u k z)) (fun z hz ↦ hJtC _ (hcC k) z hz _) (hfl k)
  -- One further subsequence `χ` carries a bubble tree at every bubbling point.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_exchange hω hH hHs
    hW hJ hJt hJc he he_inj ((prod_mono (singleton_subset_iff.2 hc₀) subset_rfl).trans hCW) hcφ
    (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n)) (fun n ↦ hint (φ n)) hZ
    (fun z hz ↦ hJ₀ c₀ hc₀ z (hZ hz)) hint_v hm fun z hz ↦ hδ.trans_le (hδm z hz)
  have hχt := hχ.tendsto_atTop
  exact ⟨φ ∘ χ, hφ.comp hχ, c₀, hc₀, hcφ.comp hχt, Z, v, m, hZ,
    card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le hω
      isOpen_thricePuncturedSphereReal.measurableSet (fun z hz ↦ hJtC c₀ hc₀ z hz.1 _) hvfl hδm
      hmE, hv, hconv.comp_tendsto hχt, fun y hy ↦ (hpt y hy).comp hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE, htree⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
