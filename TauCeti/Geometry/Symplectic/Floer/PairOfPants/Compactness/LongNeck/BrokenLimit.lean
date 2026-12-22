/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Bubble.Tree
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Plane
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Solutions of the comparison family converge to a broken configuration at the long-neck end

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`. Its one-parameter family of Floer data is
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R`, with the almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. For `R ≥ 2`
there are necks of length `R - 1` along the three ends, and as `R → ∞` the sphere breaks into the
pair of pants, three PSS planes and the Floer cylinders that the necks carry between them.

This file assembles that broken configuration in a closed manifold `M`, with a bubble tree at
every bubbling point of the pair of pants
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedComparison_longNeck`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). Let `uₖ` be smooth solutions of the family for
parameters `2 ≤ Rₖ → ∞`, of symplectic area at most `A`, where `|H_q| ≤ B_q`. Along one
subsequence, with the energy bound `E₀ = A + 2 (B₀ + B₁ + B_∞)`:

* **The pair of pants.** The solutions converge on `S`, off a finite set `Z` of bubbling points, to
  a `C¹` solution `v` of the Floer equation of the pair-of-pants data
  (`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_cappedComparison_pairOfPants`).
* **The bubbling points of the pair of pants.** Every `z ∈ Z` carries a mass `m z`, the energy lost
  there, and a bubble tree of that mass for the pair-of-pants structure frozen at `z`; the energy of
  `v` and the masses together are at most `E₀`
  (`exists_strictMono_isBubbleTree_and_setIntegral_add_sum_le_cappedComparison_pants`).
* **The PSS planes.** At each end `q`, the solutions read in the positive end chart `φ'_q`
  translated by `Rₖ + 3` converge, off the translates of a finite set `Z_q` of the strip, to a
  `C¹` solution `w_q` of the negative PSS plane data of the end Hamiltonian
  `H'_q = TauCeti.Floer.positiveEndHamiltonian H q`
  (`exists_pos_forall_tendstoUniformly_atBot_and_isBubbleTree_cappedComparison_plane`).
* **The necks.** Along the neck of each end `q`, the readings `uₖ ∘ φ'_q` converge to a chain of
  Floer cylinders of `H'_q(t) dt` and `J_q(±t)`, sphere bubbles being allowed at their bubbling
  points, with no energy concentrating elsewhere in the neck
  (`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_cappedComparison_neck`,
  whose masses and bubble trees at the bubbling points of the levels are not carried here).
* **The matching.** The loops of `v` along the end `q`, read in `φ'_q`, converge to a
  one-periodic orbit `x_q` of `H'_q`, and those of `w_q` towards the neck to an orbit `x'_q`. The
  chain along the neck runs from `x_q` to `x'_q`, and if it has no level then `x_q = x'_q`.

The chain theorem says that its first and last orbits are the end orbits of every limit of the
solutions on the pair of pants and on the PSS plane piece; `v` and `w_q` are such limits, since the
solutions converge to them pointwise off finite sets, which the end leaves far out
(`exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart`). The chains along the
necks survive every further subsequence, so they are extracted first; the limits on the three PSS
plane pieces persist along further subsequences too, so one extraction serves the three ends
(`TauCeti.extraction_forall_mem_finset`); the limit on the pair of pants comes next, and the masses
and bubble trees at its bubbling points last.

Nondegeneracy enters in two forms, as in the pair-of-pants broken limit
(`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical`): the
orbits of `H_q` for the end orbits of the limit on the pair of pants, and the orbits of `H'_q` for
the planes and the levels. They differ only on the output end, where the orbits of `H'_∞` are
those of `H_∞` run backwards. Along its own subsequence, the limit on each PSS plane piece carries
a bubble tree at every bubbling point
(`exists_pos_forall_tendstoUniformly_atBot_and_isBubbleTree_cappedComparison_plane`), but these
trees are not carried into the broken configuration here; nor are the bubble trees at the bubbling
points of the levels, the pole of the output plane and the energy carried by the necks between the
pieces and the levels.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

/-- The limit of the solutions `u` of the comparison family for the parameters `R` on the PSS plane
piece of the end `q`, read in the positive end chart translated by `R + 3`, with the threshold `δ`
and the energy bound `E₀`, as in the conclusion of
`exists_pos_forall_tendstoUniformly_atBot_and_isBubbleTree_cappedComparison_plane`. -/
private def IsPlaneLimit (ω : SmoothTwoForm I M) (H : Puncture → ℝ → M → ℝ)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (e : M → F) (q : Puncture) (δ E₀ : ℝ) (R : ℕ → ℝ)
    (u : ℕ → ℝ × ℝ → M) : Prop :=
  ∃ (Z : Finset (ℝ × ℝ)) (w : ℝ × ℝ → M),
    (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
    (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
      (fun z ↦ u n (positiveEndChart q (z + (R n + 3, 0)))) y) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ s t, w (s, t + 1) = w (s, t)) ∧
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u n (positiveEndChart q (z + (R n + 3, 0))))
      (e ∘ w) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun n ↦ u n (positiveEndChart q (z + (R n + 3, 0)))) atTop (𝓝 (w z))) ∧
    (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
          (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (w y))
        (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) w
          y).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) w)
      (univ ×ˢ Ico 0 1) ∧
    ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) w y ≤ E₀ ∧
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      TendstoUniformly (fun s t ↦ e (w (s, t))) (e ∘ x) atBot ∧
        ∀ t, Tendsto (fun s ↦ w (s, t)) atBot (𝓝 (x t))

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- The limit on a PSS plane piece persists along every further subsequence `ψ`. -/
private theorem IsPlaneLimit.comp {h₀ : ω.Compatible J₀} {hJ : ∀ q t, ω.Tames (J q t)}
    {q : Puncture} {δ E₀ : ℝ} {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    (h : IsPlaneLimit ω H J h₀ hJ e q δ E₀ R u) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsPlaneLimit ω H J h₀ hJ e q δ E₀ (R ∘ ψ) (u ∘ ψ) := by
  obtain ⟨Z, w, hZ, hcard, hconc, hw, hwper, hloc, hpt, hfl, hint, hE, hx⟩ := h
  exact ⟨Z, w, hZ, hcard, fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε), hw,
    hwper, hloc.comp_tendsto hψ.tendsto_atTop, fun z hz ↦ (hpt z hz).comp hψ.tendsto_atTop, hfl,
    hint, hE, hx⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- If the readings `z ↦ uₙ(φ'_q(z + (Rₙ + 3, 0)))` of maps `uₙ` on the PSS plane piece of the end
`q` converge pointwise to `w` off the translates by `(0, 1)` of a finite set `Z` of the strip, then
far towards the neck, at the points `(s, 0)` for `s → -∞`, they converge to `w` after applying a
continuous `e`. -/
private theorem eventually_tendsto_positiveEndChart_add_atBot (he : Continuous e) {q : Puncture}
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {w : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    (hpt : ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun n ↦ u n (positiveEndChart q (z + (R n + 3, 0)))) atTop (𝓝 (w z))) :
    ∀ᶠ s in atBot, Tendsto (fun n ↦ e (u n (positiveEndChart q ((s, 0) + (R n + 3, 0)))))
      atTop (𝓝 (e (w (s, 0)))) := by
  -- Below the heights of the points of `Z`, the points `(s, 0)` avoid it.
  have hoff : ∀ᶠ s : ℝ in atBot, ((s, 0) : ℝ × ℝ) ∉ Z := atBot_le_cofinite
    ((Z.finite_toSet.preimage (Prod.mk_left_injective 0).injOn).eventually_cofinite_notMem)
  filter_upwards [hoff] with s hs
  exact (he.tendsto _).comp (hpt (s, 0) (by simpa using hs))

/-- **The limits on the three PSS plane pieces.** Under the hypotheses of
`exists_pos_forall_tendstoUniformly_atBot_and_isBubbleTree_cappedComparison_plane` at every end,
there are thresholds `δP q > 0` such that every sequence `uₖ` of smooth solutions of the comparison
family for parameters `2 ≤ Rₖ → ∞`, with integrable symplectic area density and area at most `A`,
has one subsequence along which it converges on the PSS plane pieces of all three ends, with the
energy bound `A + 2 (B₀ + B₁ + B_∞)` (`IsPlaneLimit`). -/
private theorem exists_pos_forall_exists_strictMono_forall_isPlaneLimit [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ δP : Puncture → ℝ, (∀ q, 0 < δP q) ∧ ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ q ∈ Finset.univ,
        IsPlaneLimit ω H J h₀ hJ e q (δP q) (A + 2 * ∑ q, B q) (fun n ↦ R (ψ n))
          (fun n ↦ u (ψ n)) := by
  choose δP hδP hP using fun q ↦
    exists_pos_forall_tendstoUniformly_atBot_and_isBubbleTree_cappedComparison_plane hω h₀ hJ q
      (hJp q) (hJs q) hH (fun r ↦ (hHs r).of_le (by norm_num)) (hHs q) hB he he_inj hde (hnd' q)
  refine ⟨δP, hδP, fun R u A hR hR2 hu hfl hA harea ↦ extraction_forall_mem_finset
    (fun q _ ψ hψ ↦ ?_) fun q _ ψ ψ' hψ' h ↦ IsPlaneLimit.comp h hψ'⟩
  obtain ⟨ψ', Z, w, m, hψ', hZ, hcard, hconc, -, hw, hwper, hloc, hpt, -, hfl', hint, hm, -,
    hE, -, hx⟩ := hP q (R := fun n ↦ R (ψ n)) (u := fun n ↦ u (ψ n)) (hR.comp hψ.tendsto_atTop)
      (fun _ ↦ hR2 _) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hA _) (fun _ ↦ harea _)
  -- The masses of the bubbling points are positive, so the energy of the limit is at most `E₀`.
  have hm0 : 0 ≤ ∑ z ∈ Z, m z := Finset.sum_nonneg fun z hz ↦ (hδP q).le.trans (hm z hz)
  exact ⟨ψ', hψ', Z, w, hZ, hcard, hconc, hw, hwper, hloc, hpt, hfl', hint, by linarith, hx⟩

/-- **Solutions of the comparison family converge to a broken configuration at the long-neck
end, with a bubble tree at every bubbling point of the pair of pants.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `J₀` be `ω`-compatible, let `J_q(t)` be
`ω`-tame end structures of period one, `C³` on `ℝ × M`, and let `H_q` be period-one `C⁴`
Hamiltonians with `|H_q| ≤ B_q`, such that all one-periodic orbits of every `H_q` and of every end
Hamiltonian `H'_q = positiveEndHamiltonian H q` are nondegenerate. Let
`e : M → F` be a `C¹` injective map with injective differential into a finite-dimensional normed
space, and let the pair-of-pants data be tamed and bounded through `e` over compact parts of `S`,
as in `exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_cappedComparison_pairOfPants`.
Then there are thresholds `δ > 0` and `δP q > 0`, and constants `δ' q`, `ℓ q`, `κ q > 0` of the
necks, with the following property.

Let `uₖ` be smooth maps of the plane chart of the three-pole sphere into `M` solving the Floer
equation of the comparison family for parameters `Rₖ ≥ 2` with `Rₖ → ∞`, with integrable symplectic
area density and area `∫ uₖ^* ω ≤ A`, and let `E₀ = A + 2 (B₀ + B₁ + B_∞)`. Then along a
subsequence `φ`:

* the solutions converge on `S`, off a finite set `Z ⊆ S` with `#Z * δ ≤ E₀` at whose points energy
  at least `δ` concentrates, to a `C¹` solution `v` of the pair-of-pants data of integrable energy
  density, locally uniformly after applying `e` and pointwise in `M`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_(φ n)` over
  `B_ε(z)` for the pair-of-pants perturbation converge to `m z` plus the energy of `v` over the
  punctured disc, and the energy of `v` on `S \ Z` and the masses together are at most `E₀`;
* every point `z ∈ Z` carries a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) of mass `m z`
  along `u ∘ φ`, for the pair-of-pants perturbation and the pair-of-pants structure frozen at `z`,
  with a mass gap `η > 0`;
* at each end `q`, the solutions read in `z ↦ φ'_q(z + (R_(φ n) + 3, 0))` converge, off the
  translates by `(0, 1)` of a finite set `Z_q` of the strip with `#Z_q * δP q ≤ E₀`, to a `C¹`
  solution `w_q` of the PSS plane data of `H'_q`, of period one and of energy at most `E₀`;
* the loops `t ↦ v(φ'_q(s, t))` converge to a one-periodic orbit `x_q` of `H'_q` as `s → ∞`, and
  the loops `t ↦ w_q(s, t)` to a one-periodic orbit `x'_q` as `s → -∞`, pointwise in `M` and
  uniformly after applying `e`;
* along the neck of each end `q`, the readings `u_(φ n) ∘ φ'_q` converge to a chain of levels
  running from `x_q` to `x'_q`, with the properties of
  `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedComparison_neck` other than
  the masses and bubble trees at the bubbling points of its levels: its orbits `γ 0, …, γ m`
  satisfy `γ 0 = x_q` and `γ m = x'_q` when `m > 0`, and `x_q = x'_q` when there is no level. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedComparison_longNeck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2))) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hL : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ L, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∃ δP δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δP q ∧ 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J hJ
            ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ hz : z ∈ thricePuncturedSphereReal, ∃ η > 0, IsBubbleTree ω
          (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (h₀.pairOfPantsAlmostComplex J hJ ⟨equivRealProdCLM.symm z, hz⟩) e η (u ∘ φ)
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        ∀ q, ∃ (Zq : Finset (ℝ × ℝ)) (w : ℝ × ℝ → M),
          (Zq : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Zq.card * δP q ≤ A + 2 * ∑ q, B q ∧
          (∀ z ∈ Zq, ∀ ε > 0, ∀ᶠ n in atTop, δP q ≤ ∫ y in ball z ε, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
            (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq} ∧
          (∀ s t, w (s, t + 1) = w (s, t)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) (e ∘ w)
            atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq} ∧
          (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq},
            Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) atTop
              (𝓝 (w z))) ∧
          (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq},
            IsComplexLinearMap (AlmostComplexStructure.product ℝ)
              ((h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
                (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt
                  (w y))
              (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
                (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) w
                y).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) w)
            (univ ×ˢ Ico 0 1) ∧
          ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) w y ≤
              A + 2 * ∑ q, B q ∧
          ∃ x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          ∃ x' ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ x) atTop ∧
          (∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (x t))) ∧
          TendstoUniformly (fun s t ↦ e (w (s, t))) (e ∘ x') atBot ∧
          (∀ t, Tendsto (fun s ↦ w (s, t)) atBot (𝓝 (x' t))) ∧
          ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i, Tendsto (fun n ↦ R (φ n) - σ i n) atTop atTop) ∧
          (∀ i n, 2 < σ i n ∧ σ i n + ℓ q < R (φ n) + 1) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, 2 + D ≤ s → s + D ≤ R (φ n) + 1 → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zl : Fin m → Finset (ℝ × ℝ)) (wl : Fin m → ℝ × ℝ → M),
            (0 < m → ∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
            (∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zl i).card * κ q ≤ A + 2 * ∑ q, B q ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (wl i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
              (∀ s t, wl i (s, t + 1) = wl i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ wl i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                  ((J q (q.endSign * y.2)).almostComplexStructureAt (wl i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                    (wl i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (wl i)) (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (wl i) y ≤ A + 2 * ∑ q, B q ∧
              TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            (0 < m → γ 0 = x ∧ γ (Fin.last m) = x') ∧ (m = 0 → x = x') := by
  -- The thresholds of the pair of pants, the necks and the PSS planes.
  obtain ⟨δ, hδ, hS⟩ :=
    exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_cappedComparison_pairOfPants hω
      h₀ hJ hJp hJs hH hHs hnd hB he he_inj hde hJc hL
  obtain ⟨δ', ℓ, κ, hδ', hℓ, hκ, hlev⟩ :=
    exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_cappedComparison_neck hω h₀
      hJ hJp hJs hH hHs hB he he_inj hde hnd'
  obtain ⟨δP, hδP, hP⟩ := exists_pos_forall_exists_strictMono_forall_isPlaneLimit hω h₀ hJ hJp
    hJs hH hHs hnd' hB he he_inj hde
  refine ⟨δ, hδ, δP, δ', ℓ, κ, fun q ↦ ⟨hδP q, hδ' q, hℓ q, hκ q⟩,
    fun R u A hR hR2 hu hfl hA harea ↦ ?_⟩
  -- First the chains along the necks, which survive every further subsequence.
  obtain ⟨φ₀, hφ₀, hch⟩ := hlev hR hR2 hu hfl hA harea
  -- Then the limits on the three PSS plane pieces, along one further subsequence `ψ₁`.
  obtain ⟨ψ₁, hψ₁, hpl⟩ := hP (R := fun n ↦ R (φ₀ n)) (u := fun n ↦ u (φ₀ n))
    (hR.comp hφ₀.tendsto_atTop) (fun _ ↦ hR2 _) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hA _)
    (fun _ ↦ harea _)
  -- Then the limit on the pair of pants, along a further subsequence `ψ₂`.
  obtain ⟨ψ₂, Z, v, hψ₂, hZ, hcard, hconc, -, hv, hloc, hpt, hdconv, hvfl, hvint, -, hend⟩ :=
    hS (R := fun n ↦ R (φ₀ (ψ₁ n))) (u := fun n ↦ u (φ₀ (ψ₁ n)))
      ((hR.comp hφ₀.tendsto_atTop).comp hψ₁.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ ↦ hA _) (fun _ ↦ harea _)
  -- Last the masses and bubble trees at its bubbling points, along a further subsequence `χ`.
  obtain ⟨χ, hχ, m, hδm, hm, hsum, htree⟩ :=
    exists_strictMono_isBubbleTree_and_setIntegral_add_sum_le_cappedComparison_pants hω h₀ hJ hJp
      (fun q ↦ (hJs q).of_le (by norm_num)) hH (fun q ↦ (hHs q).of_le (by norm_num)) hB
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hJc hL
      (R := fun n ↦ R (φ₀ (ψ₁ (ψ₂ n)))) (u := fun n ↦ u (φ₀ (ψ₁ (ψ₂ n))))
      ((hR.comp hφ₀.tendsto_atTop).comp (hψ₁.comp hψ₂).tendsto_atTop) (fun _ ↦ hR2 _)
      (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hA _) (fun _ ↦ harea _) hδ hZ hconc hv hloc hdconv
  have hχt := hχ.tendsto_atTop
  have hptχ (y : ℝ × ℝ) (hy : y ∈ thricePuncturedSphereReal \ ↑Z) := (hpt y hy).comp hχt
  refine ⟨φ₀ ∘ ψ₁ ∘ ψ₂ ∘ χ, hφ₀.comp (hψ₁.comp (hψ₂.comp hχ)), Z, v, m, hZ, hcard,
    fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε), hv, hloc.comp_tendsto hχt, hptχ, hvfl,
    hvint, hδm, hm, hsum, htree, fun q ↦ ?_⟩
  obtain ⟨Zq, w, hZq, hcardq, hconcq, hw, hwper, hlocq, hptq, hflq, hintq, hEq, x', hx',
    hwu, hwp⟩ := (hpl q (Finset.mem_univ q)).comp (hψ₂.comp hχ)
  obtain ⟨m, σ, hσ, htop, hRσ, hb, hheavy, hlight, γ, Zl, wl, μl, hγ, hlevels, hmatch⟩ :=
    hch (hψ₁.comp (hψ₂.comp hχ)) q
  obtain ⟨y, hy, hyu, hyp⟩ := hend q
  -- The end orbit `x` of the pair of pants and the orbit `x'` of the plane piece are limits of
  -- the solutions along the end, so the chain runs from `x` to `x'`.
  obtain ⟨x, hx, hg, hvu, hvp⟩ :=
    exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart he.continuous q hptχ hy
      hyu hyp
  refine ⟨Zq, w, hZq, hcardq, hconcq, hw, hwper, hlocq, hptq, hflq, hintq, hEq, x, hx, x', hx', hvu,
    hvp, hwu, hwp, m, σ, hσ, htop, hRσ, hb, hheavy, hlight, γ, Zl, wl, hγ, fun i ↦ ?_,
    hmatch strictMono_id hg (eventually_tendsto_positiveEndChart_add_atBot he.continuous hptq) hx
      hx' ((he.continuous.tendsto _).comp (hvp 0)) ((he.continuous.tendsto _).comp (hwp 0))⟩
  -- The masses at the bubbling points of a level are positive, so its energy is at most `E₀`.
  obtain ⟨hZl, hcardl, hwl, hwlper, hlocl, hfll, hintl, hκμ, -, hμE, -, hends⟩ := hlevels i
  exact ⟨hZl, hcardl, hwl, hwlper, hlocl, hfll, hintl, (le_add_of_nonneg_right
    (Finset.sum_nonneg fun z hz ↦ (hκ q).le.trans (hκμ z hz))).trans hμE, hends⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
