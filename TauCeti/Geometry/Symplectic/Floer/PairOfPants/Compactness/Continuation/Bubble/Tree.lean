/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A bubble tree at every bubbling point of the pair-of-pants continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and
the homotopy that proves it counts the pairs of pants with continuation necks on their ends: the
perturbations `K_{L(p)} = TauCeti.Floer.pairOfPantsContinuationPerturbation G H (L p)` on
`S = ℂ ∖ {0, 1}`, with necks at the positions `L(p)` from the inner Hamiltonians `G_q` to the outer
ones `H_q`, for parameters `p` in a finite-dimensional real normed space `P`, with structures
`J_p`. In a closed manifold `M`, a sequence of smooth solutions `uₖ` for parameters `pₖ` in a
compact window `C ⊆ P`, of bounded topological energy, has a subsequence whose parameters converge
to some `p₀ ∈ C`, converging in `C¹` off a finite set `Z ⊆ S` of bubbling points to a solution `v`
for the limit parameter, and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation`).

This file proves that, when every frozen structure `J_p(z, ·)` is a smooth almost complex
structure, a further subsequence carries at every bubbling point `z ∈ Z` a bubble tree of mass
`m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J_{p₀}(z, ·)` frozen at the limit
parameter and at `z`: a finite tree of `J_{p₀}(z, ·)`-holomorphic spheres of finite area, found by
rescaling the solutions at `z` level by level, with a mass gap
(`exists_pos_forall_exists_isBubbleTree_off_finset_pantsContinuation`, in the same namespace).
The masses are those of the energy theorem, so the energy lost at a bubbling point is the mass of
the tree attached there. This refines the single bubble at each bubbling point of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pantsContinuation`.

The trees come from the bubble trees of a family of data at all the bubbling points at once, read
on an open set containing `{p₀} × S`
(`exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), applied to the data on `W ∩ (P × S)`. The
rescalings at `z` read the data at parameters near `p₀`, possibly outside `C`, so, as for the
single bubbles, the structures are assumed tamed by `ω` on the open set `W` of data over `S`, and
uniformly tame over its compact subsets lying over `S`. The Hamiltonian vector fields of the family
are bounded over every compact set of pairs `(p, z)` with `z ∈ S`
(`exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le`), so no bound on them
is assumed. The energy densities of the solutions are integrable over `S` by the energy identity of
the family (`integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation`), since their end
loops converge.

The chains of Floer cylinders breaking off the three ends, with which these trees form the broken
limit of the family, are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.BrokenLimit`; the bubble
trees at the bubbling points of those cylinders, and the energy carried by the necks, are not
treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Gromov–Floer compactness for the pair-of-pants continuation family in a closed manifold,
with a bubble tree at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed
manifold `M`, let `G_q`, `H_q` be period-one `C³` Hamiltonians with `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`, and let the neck positions `L(p)` depend `C³` on a parameter `p` in a
finite-dimensional real normed space `P`. Let `J_p(z, x)` be structures on the tangent spaces of
`M`, which read in the chart at every point of `M` are `C²` jointly in `(p, z, y)` on
`W × (chart target)` for an open `W ⊇ C × S`, where `C ⊆ P` is a compact window of parameters and
`S = ℂ ∖ {0, 1}` (in real coordinates), and which beyond `T₀` on each end `q` are structures
`J_q(t, x)` independent of `p` in the end coordinates. Let `e : M → F` be an injective `C¹` map
into a normed space, such as the Whitney embedding. Let moreover the structures `J_p(z, ·)` be
tamed by `ω` for `(p, z) ∈ W` with `z ∈ S`, uniformly tame with respect to `e` over every compact
subset of `W` lying over `S`, and let every frozen structure `J_p(z, ·)`, `p ∈ C`, `z ∈ S`, be a
smooth almost complex structure. There is a threshold `δ > 0` with the following property.

Let `uₖ` be smooth maps from `S` to `M` solving the Floer equation `(du - X_{K_{L(pₖ)}})^{0,1} = 0`
for the structures `J_{pₖ}(z, u)`, with `pₖ ∈ C`, whose end loops `uₖ(φ_q(±R + i t))` converge
pointwise to loops `xₖ q` as `R → ∞`, whose symplectic area densities are integrable over `S`, and
whose topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`. Then there are
a subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}`, a finite set `Z ⊆ S` with
`#Z * δ ≤ A + ∑ q, (B_q + Δ_q)`, a map `v` and masses `m` such that, along `φ`, the conclusions of
the energy theorem
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation` hold:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation for `K_{L(p₀)}`, `J_{p₀}` on `S \ Z`, with integrable energy
  density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and the energy of `v` over `S \ Z` and the masses
  together are at most `A + ∑ q, (B_q + Δ_q)`;

and moreover every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the
energies of the data at the parameters `p_{φ n}` and the smooth structure `J_{p₀}(z, ·)` frozen at
the limit parameter and at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`, for
the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_off_finset_pantsContinuation
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : P → Puncture → ℝ} (hL : ContDiff ℝ 3 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ L'', IsCompact L'' → L'' ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L'',
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x Complex.I)
            v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I)
          v y) + ∑ z ∈ Z, m z ≤ A + ∑ q, (B q + Δ q) ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- The Hamiltonian vector fields are bounded over compact sets of pairs `(p, z)` with `z ∈ S`.
  have hXB (D : Set (P × (ℝ × ℝ))) (hD : IsCompact D) (hDS : ∀ q ∈ D, q.2 ∈ S) :=
    exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le hω hG hH
      (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num))
      (hL.of_le (by norm_num)) hD hDS he
  -- The energy theorem, whose taming hypotheses and bounds are needed only over `C × S`.
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation hω hG
      hH hGs hHs hGB hHB hΔ hL hW hC hCW hJ (fun p hp z hz ↦ hJt (p, z) (hCW ⟨hp, hz⟩) hz) hJe he
      he_inj
      (fun D hD hDS ↦ (hJc _ (hC.prod hD) ((prod_mono subset_rfl hDS).trans hCW)
        fun q hq ↦ hDS hq.2).imp fun _ h ↦ ⟨h.1, fun p hp z hz ↦ h.2 (p, z) ⟨hp, hz⟩⟩)
      (fun D hD hDS ↦ (hXB _ (hC.prod hD) fun q hq ↦ hDS hq.2).imp
        fun _ h p hp z hz ↦ h (p, z) ⟨hp, hz⟩)
  refine ⟨δ, hδ, fun p u x A hpC hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE⟩ := hacc hpC hu hfl hx harea htop
  -- The energy densities are integrable over `S`, since the end loops converge.
  have hint (k : ℕ) := hω.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation hG
    hH (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hHB
    ((hu k).of_le (by norm_num)) (hx k) (harea k) (J := fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt (p k, z) (hCW ⟨hpC k, hz⟩) hz _) (hfl k)
  -- One further subsequence `χ` carries a bubble tree at every bubbling point, from the data on
  -- the open set `W ∩ (P × S) ⊇ {p₀} × S`, where the Hamiltonian vector fields are `C²`.
  have hp₀S : {p₀} ×ˢ S ⊆ W := (prod_mono (singleton_subset_iff.2 hp₀) subset_rfl).trans hCW
  have hX (w : ℂ) (α : M) :=
    (contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 2) hω hG hH hGs hHs hL w
      α).mono (prod_mono (inter_subset_right (s := W)) subset_rfl)
  obtain ⟨χ, hχ, htree⟩ :=
    hω.exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset
      (Ks := fun p z x ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) x Complex.I)
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj (hW.inter (isOpen_univ.prod hS)) hS
      (fun q hq ↦ ⟨hp₀S hq, trivial, hq.2⟩)
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl)) (hX 1) (hX Complex.I)
      (fun q hq ↦ hJt q hq.1) (fun D hD hDW ↦ hJc D hD (hDW.trans inter_subset_left))
      (fun D hD _ hDS ↦ hXB D hD hDS) hpφ (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n))
      (fun n ↦ hint (φ n)) hZ (fun z hz ↦ hJ₀ p₀ hp₀ z (hZ hz)) hint_v hm
      fun z hz ↦ hδ.trans_le (hδm z hz)
  have hχt := hχ.tendsto_atTop
  exact ⟨φ ∘ χ, hφ.comp hχ, p₀, hp₀, hpφ.comp hχt, Z, v, m, hZ, hcard,
    fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε),
    fun L'' hL'' hL''S ↦ (hbd L'' hL'' hL''S).imp fun _ h n ↦ h (χ n), hv, hconv.comp_tendsto hχt,
    fun y hy ↦ (hpt y hy).comp hχt, fun α ↦ (hdconv α).comp_tendsto hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE, htree⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
