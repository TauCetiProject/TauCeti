/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Plane
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Neck
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Levels
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Solutions of the capping families converge to a broken configuration at the long-neck end

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. As `L → ∞` the capped cylinder breaks into the pair of
pants, the inserted plane, read through the plumbing chart `ψ_L` of the end `q`, and the Floer
cylinders of `H_q` that the neck carries between them.

This file assembles that broken configuration in a closed manifold `M`
(`exists_pos_forall_exists_strictMono_levels_and_tendsto_capping_longNeck`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). Let `uₖ` be smooth solutions of the family for neck
lengths `4 < Lₖ → ∞`, with Floer energy at most `E₀`. Along one subsequence:

* **The pair of pants.** The solutions converge on `S`, off a finite set `Z` of bubbling points, to
  a `C¹` solution `v` of the Floer equation of the pair-of-pants data of the `H_r`, whose loops
  along each end `r` converge to a one-periodic orbit `y_r` of `H_r`
  (`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_capping_pairOfPants`).
* **The inserted plane.** The solutions read through `ψ_{Lₖ}` in the end coordinates `(s, t)` of
  the end at `∞` of the plane converge, off the translates of a finite set `Z'` of the strip, to a
  `C¹` solution `w` of the negative PSS plane data of `H_q`, whose loops converge to a one-periodic
  orbit `x'` of `H_q` as `s → -∞`, towards the neck
  (`exists_pos_forall_tendstoUniformly_atBot_off_translates_capping_plane`).
* **The neck.** Along the neck of the end `q`, the readings `uₖ ∘ φ'_q` in the positive end chart
  converge to a chain of Floer cylinders of `H_q(t) dt` and the end structures `J_q(t)`, sphere
  bubbles being allowed at their bubbling points, with no energy concentrating elsewhere in the
  neck. These are the levels along the neck of the plumbed datum with inserted Hamiltonians
  `Pi.single ∞ H_q`
  (`exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`).
* **The matching.** The chain along the neck runs from the end orbit `y_q` of `v` to the end orbit
  `x'` of `w`, and if it has no level then `y_q = x'`.
* **The free ends.** When the solutions moreover converge along the two other ends `r ≠ q` of the
  capped cylinder to orbits `x_r` and their structures are the end structures far out on these
  ends, the same subsequence carries along each of them a chain of Floer cylinders of the end
  Hamiltonian `H'_r` of the positive end chart, from the end orbit of `v` at `r` to `x_r`
  (`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_capping_longNeck`).
  Beyond the height `2` these ends carry the cylindrical datum `Hb r (t) dt` for every neck length
  (`TauCeti.Floer.plumbedPerturbation_eq_smul_endAngularForm_of_ne`), so the chains are the chains
  of levels along both free ends of the receiving pair of pants of the plumbing with inserted
  Hamiltonians `Pi.single ∞ H_q`
  (`exists_pos_forall_exists_strictMono_forall_forall_levels_positiveEndChart_plumbedPerturbation`).

The chain theorem says that its first and last orbits are the end orbits of every limit of the
solutions on the receiving pair of pants and, read through the plumbing maps, on the inserted piece,
along every further subsequence. The limits `v` and `w` are such limits: they are pointwise limits
off finite sets, which the points far out along the end avoid
(`exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart`). The plane limit is read
in the end coordinates of the plane, so it is carried to the coordinates of the inserted piece
through the longitudinal coordinate of the end at `∞` (`re_endCoord_endChart`). The limits on the
two pieces persist along further subsequences, so they are extracted first and the chain along the
neck last.

**Masses and bubble trees on the pair of pants.** When every frozen structure `J(z, ·)` is a smooth
almost complex structure, the subsequence can be chosen so that, besides all of the above, every
bubbling point of the pair of pants carries a mass, the energy of the pair-of-pants datum lost
there, and a bubble tree of that mass
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_capping_longNeck`). The bubbling
points of the pair of pants lie in the interior of a truncation `S_R`, where for long necks the
capping datum is the pair-of-pants datum and the structures are `J`. So energy at least `δ` of the
pair-of-pants datum concentrates at each of them, the energy densities converge off them by the `C¹`
convergence (`IsNondegenerate.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt`, in the
namespace `TauCeti.SmoothTwoForm`), and a subsequence carries their masses
(`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration`)
and a further one their bubble trees
(`exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation`). The chain along the
neck is extracted after them; masses and trees pass to every further subsequence.

The bubble trees at the bubbling points of the inserted plane and of the levels, the pole of the
inserted plane and the energy carried by the neck between the pieces and the levels are not treated
here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- **The limits on the two pieces fix the ends of the chain along the neck.** Let maps `uₙ`
converge pointwise to `v` on `S` off a finite set `Z`, with the loops of `v` along the input end
`q` converging to a one-periodic orbit `y` of `Hb q`, and let their readings
`z ↦ uₙ(ψ_{Lₙ}(φ_∞(z)))` on the inserted plane converge pointwise to `w` off the translates by
`(0, 1)` of a finite set `Z'` of the strip, with the loops of `w` converging to `x'` as `s → -∞`.
Then every conclusion `P` that holds for all maps `g` on the receiving pair of pants and `g'` on the
inserted piece which are limits of the `uₙ` far out along the neck, at the points `φ'_q(s, 0)` and
`ψ_{Lₙ}(φ_∞(s, 0))`, with end orbits `y` and `x'`, holds. This is the form of the matching clause of
`exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`; `w` is read on the inserted
piece through the longitudinal coordinate of its end at `∞`. -/
private theorem of_tendsto_capping_pieces (he : Continuous e) (hq : q ≠ inf) {L : ℕ → ℝ}
    {u : ℕ → ℝ × ℝ → M} {v w : ℝ × ℝ → M} {Z Z' : Finset (ℝ × ℝ)} {y x' : ℝ → M}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1)
    (hyu : TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop)
    (hyp : ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)))
    (hpt' : ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
      Tendsto (fun n ↦ u n (realChart (q.plumbingMap (L n)) (endChart inf z))) atTop (𝓝 (w z)))
    (hwp : ∀ t, Tendsto (fun s ↦ w (s, t)) atBot (𝓝 (x' t))) {P : Prop}
    (hP : ∀ ⦃g g' : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
      (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u n (realChart (q.plumbingMap (L n))
        (endChart inf (s, 0))))) atTop (𝓝 (e (g' (endChart inf (s, 0)))))) →
      Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (y 0))) →
      Tendsto (fun s ↦ e (g' (endChart inf (s, 0)))) atBot (𝓝 (e (x' 0))) → P) : P := by
  -- Far out along the end `q`, the points `φ'_q(s, 0)` lie in `S \ Z`.
  obtain ⟨-, -, hg, -, -⟩ := exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart
    (ω := ω) (H := Hb) he q hpt hy hyu hyp
  -- Below the heights of the points of `Z'`, the points `(s, 0)` avoid it.
  have hoff : ∀ᶠ s : ℝ in atBot, ((s, 0) : ℝ × ℝ) ∉ Z' := atBot_le_cofinite
    ((Z'.finite_toSet.preimage (Prod.mk_left_injective 0).injOn).eventually_cofinite_notMem)
  refine hP (g' := fun p ↦ w ((inf.endCoord (equivRealProdCLM.symm p)).re, 0)) hg
    (hoff.mono fun s hs ↦ ?_) ?_ ?_
  · simpa only [re_endCoord_endChart, comp_def] using
      (he.tendsto _).comp (hpt' (s, 0) (by simpa using hs))
  · simpa only [positiveEndChart_mk, endSign_eq_one hq, one_mul, mul_zero, comp_def] using
      (he.tendsto _).comp (hyp 0)
  · simpa only [re_endCoord_endChart, comp_def] using (he.tendsto _).comp (hwp 0)

/-- **The chain of levels along the neck runs between the two pieces.** For the end data of the
capped input end `q`, there are constants `δ'`, `ℓ`, `κ > 0` with the following property. Let `uₖ`
be smooth maps on the capped cylinder solving the Floer equation of the capping datum `K_{Lₖ}`
there for structures `Jₖ`, which are the end structures `J_q(t)` on the neck, with `4 < Lₖ → ∞` and
Floer energy at most `E₀`. Let them converge pointwise on `S` off a finite set `Z` to a map `v`
whose loops along the end `q` converge to a one-periodic orbit `y` of `Hb q`, and, read on the
inserted plane in the end coordinates of its end at `∞`, off the translates by `(0, 1)` of a finite
set `Z'` to a map `w` whose loops converge to a one-periodic orbit `x'` of `Hb q` as `s → -∞`. Then
along a subsequence the readings `uₙ ∘ φ'_q` converge to a chain of levels with the properties of
`exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`, which runs from `y` to `x'`.
-/
private theorem exists_pos_forall_exists_strictMono_levels_capping_neck [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (hq : q ≠ inf)
    (hHq : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q))) (hHqp : Periodic (Hb q) 1)
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (y 0))
    {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t)) (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ δ' > (0 : ℝ), ∃ ℓ > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄
      ⦃Z Z' : Finset (ℝ × ℝ)⦄ ⦃v w : ℝ × ℝ → M⦄ ⦃y x' : ℝ → M⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 →
        Jk k (positiveEndChart q (s, t)) = (Jq t).almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) →
      y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1 →
      TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop →
      (∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t))) →
      (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
        Tendsto (fun n ↦ u n (realChart (q.plumbingMap (L n)) (endChart inf z))) atTop
          (𝓝 (w z))) →
      x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1 →
      (∀ t, Tendsto (fun s ↦ w (s, t)) atBot (𝓝 (x' t))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ L (φ n) - σ i n) atTop atTop) ∧
        (∀ i n, 3 < σ i n ∧ σ i n + ℓ < L (φ n) - 3) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 3 + D ≤ s → s + D ≤ L (φ n) - 3 → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
              (u (φ n) ∘ positiveEndChart q) z) < ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Zl : Fin m → Finset (ℝ × ℝ)) (wl : Fin m → ℝ × ℝ → M),
          (0 < m → ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) ∧
          (∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zl i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (wl i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ s t, wl i (s, t + 1) = wl i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (σ i n, 0))))) (e ∘ wl i) atTop
              {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                ((Jq y.2).almostComplexStructureAt (wl i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          (0 < m → γ 0 = y ∧ γ (Fin.last m) = x') ∧ (m = 0 → y = x') := by
  -- Along the neck the structures are `J_q(t)`, which are `C³` read in the charts of `M`.
  obtain ⟨δ', hδ', ℓ, hℓ, κ, hκ, hN⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck
      (Ha := Pi.single inf (Hb q)) hq (by simp) hHq hHqp
      (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
        fun _ _ _ ↦ hJqs.contMDiffAt)
      (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJqp t)) he he_inj
      hde (fun t x ↦ hω.tames_iff.1 (hJq t) x) hnd
  refine ⟨δ', hδ', ℓ, hℓ, κ, hκ, fun L u Jk E₀ Z Z' v w y x' hL4 hL hu hfl hJneck hE hpt hy hyu
    hyp hpt' hx' hwp ↦ ?_⟩
  -- The capped cylinder contains the plumbed four-punctured sphere, on which the solutions solve
  -- the plumbed equation.
  obtain ⟨φ, hφ, m, σ, hσ, htop, hbot, hσL, hheavy, hlight, γ, Zl, wl, hγ, hlev, hmatch⟩ :=
    hN (fun k ↦ by linarith [hL4 k]) hL (fun _ ↦ (hu _).mono fun _ hz ↦ Or.inr hz.1)
      (fun _ z hz ↦ hfl _ z (Or.inr hz.1)) hJneck E₀.coe_nonneg
      (fun _ ↦ (hE _).trans_eq ENNReal.ofReal_coe_nnreal.symm)
  refine ⟨φ, hφ, m, σ, hσ, htop, hbot, hσL, hheavy, hlight, γ, Zl, wl, hγ, hlev, ?_⟩
  -- The end orbit `y` of the pair of pants and the orbit `x'` of the inserted plane are limits of
  -- the solutions along the neck, so the chain runs from `y` to `x'`.
  exact of_tendsto_capping_pieces he.continuous hq (fun z hz ↦ (hpt z hz).comp hφ.tendsto_atTop)
    hy hyu hyp (fun z hz ↦ (hpt' z hz).comp hφ.tendsto_atTop) hwp
    fun g g' hg hg' hgx hg'x ↦ hmatch strictMono_id hg hg' hy hx' hgx hg'x

/-- **Solutions of a capping family converge to a broken configuration at the long-neck end.** Let
`ω` be a nondegenerate two-form on a closed manifold `M`, let `J₀` be `ω`-compatible, let `Hb` be
period-one `C⁴` Hamiltonians all of whose one-periodic orbits are nondegenerate, and let `K_L` be
the capping datum obtained by plumbing the negative plane with Hamiltonian `Hb q` into the input end
`q ∈ {0, 1}` of the pair of pants with Hamiltonians `Hb`, along a neck of length `L`. Let `J` be
structures over the pair of pants and `Jq r` end structures as in
`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_capping_pairOfPants`, with `Jq q`
moreover `C³` on `ℝ × M`, and let `e : M → F` be a `C¹` injective map with injective differential
into a finite-dimensional normed space, such as a Whitney embedding. Then there are thresholds
`δ > 0` of the pair of pants and `δP > 0` of the inserted plane, and constants `δ'`, `ℓ`, `κ > 0`
of the neck, with the following property.

Let `uₖ` be smooth maps on the capped cylinder solving the Floer equation of `K_{Lₖ}` there for
structures `Jₖ`, with `4 < Lₖ → ∞` and Floer energy at most `E₀`. Let `Jₖ` be `J` on the truncation
`S_{(Lₖ - 2)/2}`, the end structure `J_q(t)` on the neck `φ'_q(s, t)`, `2 ≤ s ≤ Lₖ - 2`, and the
negative plane structure of `J_q` on the disc of the inserted plane that `ψ_{Lₖ}` carries into the
capped cylinder. Then along a subsequence `φ`:

* the solutions converge on `S`, off a finite set `Z ⊆ S` with `#Z * δ ≤ E₀` at whose points energy
  at least `δ` concentrates, to a `C¹` solution `v` of the pair-of-pants data of energy at most
  `E₀`, locally uniformly after applying `e` and pointwise in `M`, and the loops of `v` along each
  end `r` converge to a one-periodic orbit `y r` of `Hb r`;
* the solutions read through `ψ_{L_(φ n)}` in the end coordinates of the inserted plane converge,
  off the translates by `(0, 1)` of a finite set `Z'` of the strip with `#Z' * δP ≤ E₀`, to a `C¹`
  solution `w` of the negative PSS plane data of `Hb q`, of period one and of energy at most `E₀`,
  whose loops converge to a one-periodic orbit `x'` of `Hb q` as `s → -∞`;
* along the neck of the end `q`, the readings `u_(φ n) ∘ φ'_q` converge to a chain of levels with
  the properties of `exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`, which
  runs from `y q` to `x'`: its orbits `γ 0, …, γ m` satisfy `γ 0 = y q` and `γ m = x'` when
  `m > 0`, and `y q = x'` when there is no level. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_capping_longNeck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    (hnd : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 0 1) (y 0))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJqs₃ : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq q p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ δ > (0 : ℝ), ∃ δP > (0 : ℝ), ∃ δ' > (0 : ℝ), ∃ ℓ > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 →
        Jk k (positiveEndChart q (s, t)) = (Jq q t).almostComplexStructureAt) →
      (∀ k w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L k - 2) / 2)) →
        Jk k (realChart (q.plumbingMap (L k)) w) =
          (h₀.negativePlaneAlmostComplex (Jq q) (hJq q)
            (equivRealProdCLM.symm w)).almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (y : Puncture → ℝ → M),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y ≤
            E₀ ∧
        (∀ r, y r ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (endChart r (r.endSign * s, t)))) (e ∘ y r) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart r (r.endSign * s, t))) atTop (𝓝 (y r t))) ∧
        ∃ (Z' : Finset (ℝ × ℝ)) (w : ℝ × ℝ → M),
        (Z' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z'.card : ℝ) * δP ≤ E₀ ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δP ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I)
          (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ s t, w (s, t + 1) = w (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))))
          (e ∘ w) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
          Tendsto (fun n ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) atTop
            (𝓝 (w z))) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.negativePlaneAlmostComplex (Jq q) (hJq q)
              (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (w y))
            (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (Hb q) 1)
              (PSSPlane.negative.endComponent (Hb q) Complex.I) w y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) w) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) w y ≤ E₀ ∧
        ∃ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
        TendstoUniformly (fun s t ↦ e (w (s, t))) (e ∘ x') atBot ∧
        (∀ t, Tendsto (fun s ↦ w (s, t)) atBot (𝓝 (x' t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ L (φ n) - σ i n) atTop atTop) ∧
        (∀ i n, 3 < σ i n ∧ σ i n + ℓ < L (φ n) - 3) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 3 + D ≤ s → s + D ≤ L (φ n) - 3 → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
              (u (φ n) ∘ positiveEndChart q) z) < ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Zl : Fin m → Finset (ℝ × ℝ)) (wl : Fin m → ℝ × ℝ → M),
          (0 < m → ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) ∧
          (∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zl i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (wl i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ s t, wl i (s, t + 1) = wl i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (σ i n, 0))))) (e ∘ wl i) atTop
              {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                ((Jq q y.2).almostComplexStructureAt (wl i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          (0 < m → γ 0 = y q ∧ γ (Fin.last m) = x') ∧ (m = 0 → y q = x') := by
  -- The thresholds of the pair of pants, the inserted plane and the neck.
  obtain ⟨δ, hδ, hS⟩ :=
    hω.exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_capping_pairOfPants hq hHb
      hHbs hnd hJ hJt hJq hJqp hJqs hJend he he_inj hde hJc hB
  obtain ⟨δP, hδP, hP⟩ := exists_pos_forall_tendstoUniformly_atBot_off_translates_capping_plane
    hω h₀ hq (hJq q) (hJqp q) hJqs₃ hHb (fun r ↦ (hHbs r).of_le (by norm_num)) (hHbs q) he he_inj
    hde (hnd q)
  obtain ⟨δ', hδ', ℓ, hℓ, κ, hκ, hN⟩ := exists_pos_forall_exists_strictMono_levels_capping_neck hω
    hq (hHbs q) (hHb q) (hnd q) (hJq q) (hJqp q) hJqs₃ he he_inj hde
  refine ⟨δ, hδ, δP, hδP, δ', hδ', ℓ, hℓ, κ, hκ,
    fun L u Jk E₀ hL4 hL hu hfl hJΩ hJneck hJpl hE ↦ ?_⟩
  -- First the limit on the inserted plane, along a subsequence `ψ₁`.
  obtain ⟨ψ₁, Z', w, mass, hψ₁, hZ', hcard', hconc', -, hw, hwper, hloc', hpt', -, hwfl, hwint,
    hmass, -, hwE, x', hx', hwu, hwp⟩ := hP hL hL4 hu hfl hJpl hE
  -- Then the limit on the pair of pants, along a further subsequence `ψ₂`.
  obtain ⟨ψ₂, Z, v, hψ₂, hZ, hcard, hconc, -, hv, hloc, hpt, -, hvfl, hvint, hvE, hend⟩ :=
    hS (L := fun n ↦ L (ψ₁ n)) (u := fun n ↦ u (ψ₁ n)) (Jk := fun n ↦ Jk (ψ₁ n))
      (fun _ ↦ hL4 _) (hL.comp hψ₁.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hJΩ _)
      (fun _ ↦ hE _)
  choose y hy hyu hyp using hend
  -- Last the chain of levels along the neck, from `y q` to `x'`, along a further subsequence `φ₀`.
  obtain ⟨φ₀, hφ₀, m, σ, hσ, htop, hbot, hσL, hheavy, hlight, γ, Zl, wl, hγ, hlev, hmatch⟩ :=
    hN (L := fun n ↦ L (ψ₁ (ψ₂ n))) (u := fun n ↦ u (ψ₁ (ψ₂ n))) (Jk := fun n ↦ Jk (ψ₁ (ψ₂ n)))
      (fun _ ↦ hL4 _) ((hL.comp hψ₁.tendsto_atTop).comp hψ₂.tendsto_atTop) (fun _ ↦ hu _)
      (fun _ ↦ hfl _) (fun _ ↦ hJneck _) (fun _ ↦ hE _) hpt (hy q) (hyu q) (hyp q)
      (fun z hz ↦ (hpt' z hz).comp hψ₂.tendsto_atTop) hx' hwp
  have hψ : StrictMono (ψ₂ ∘ φ₀) := hψ₂.comp hφ₀
  -- The masses of the bubbling points on the plane are positive: its limit has energy at most `E₀`.
  have hm0 : 0 ≤ ∑ z ∈ Z', mass z := Finset.sum_nonneg fun z hz ↦ hδP.le.trans (hmass z hz)
  exact ⟨ψ₁ ∘ ψ₂ ∘ φ₀, hψ₁.comp hψ, Z, v, y, hZ, hcard,
    fun z hz ε hε ↦ hφ₀.tendsto_atTop.eventually (hconc z hz ε hε), hv,
    hloc.comp_tendsto hφ₀.tendsto_atTop, fun z hz ↦ (hpt z hz).comp hφ₀.tendsto_atTop, hvfl, hvint,
    hvE, fun r ↦ ⟨hy r, hyu r, hyp r⟩, Z', w, hZ', hcard',
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc' z hz ε hε), hw, hwper,
    hloc'.comp_tendsto hψ.tendsto_atTop, fun z hz ↦ (hpt' z hz).comp hψ.tendsto_atTop, hwfl, hwint,
    by linarith, x', hx', hwu, hwp, m, σ, hσ, htop, hbot, hσL, hheavy, hlight, γ, Zl, wl, hγ, hlev,
    hmatch⟩

/-! ### Masses and bubble trees at the bubbling points of the pair of pants -/

omit [I.Boundaryless] [CompactSpace M] in
/-- **A solution of a capping datum on a window of the pair of pants.** Let `u` be a `C¹` map on the
capped cylinder solving the Floer equation of the capping datum `K_L` there for structures `Jk`,
which are `J` on the truncation `S_{(L - 2)/2}`, with Floer energy at most `E₀`, and let
`L ≥ max (R + 2) (2R + 2)`. On the truncation `S_R` the map `u` solves the Floer equation of the
pair-of-pants datum of `Hb` for `J`, and on the interior of `S_R` its energy density for that datum
is nonnegative and integrable, with integral at most `E₀`. -/
private theorem floer_and_integrableOn_and_setIntegral_le_pairOfPants_capping
    (hω : ω.IsNondegenerate) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {R L : ℝ} (hRL : max (R + 2) (2 * R + 2) ≤ L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    {Jk : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hfl : ∀ z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hJΩ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L - 2) / 2), Jk z = J z) {E₀ : ℝ≥0}
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u z) ≤ E₀) :
    (∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u)
      (equivRealProdCLM.symm ⁻¹' interior (truncation R)) ∧
    ∫ z in equivRealProdCLM.symm ⁻¹' interior (truncation R), ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀ ∧
    ∀ y ∈ equivRealProdCLM.symm ⁻¹' interior (truncation R), 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u y := by
  have hRL' : R + 2 ≤ L := (le_max_left _ _).trans hRL
  have hΩD : equivRealProdCLM.symm ⁻¹' interior (truncation R) ⊆
      equivRealProdCLM.symm ⁻¹' truncation R := preimage_mono interior_subset
  -- On `S_R` the structures are `J`, since `S_R` lies in `S_{(L - 2)/2}`.
  have hpfl := isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_subset_truncation hq
    hRL' hfl subset_rfl fun z hz ↦ hJΩ z
      (truncation_mono (by linarith [(le_max_right _ _).trans hRL]) hz)
  obtain ⟨hint, hle⟩ :=
    hω.integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hq hHb hHbs hRL'
      (isCompact_preimage_truncation R) subset_rfl
      (isOpen_interior.preimage equivRealProdCLM.symm.continuous).measurableSet hΩD hu hE
  exact ⟨hpfl, hint, hle, fun y hy ↦ floerEnergyDensity_nonneg hω
    (hJt y (preimage_truncation_subset_thricePuncturedSphereReal R (hΩD hy)) _) (hpfl y (hΩD hy))⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Concentrated energy of a capping datum on a window of the pair of pants.** On a truncation
`S_R` of the pair of pants, with `L ≥ R + 2`, the capping datum `K_L` is the pair-of-pants datum of
`Hb`. So if a disc `B_ε'(z)`, `ε' ≤ ε`, inside an open subset `Ω` of `S_R` carries energy at least
`δ` of `K_L` along a map `u` whose energy density for the pair-of-pants datum is nonnegative and
integrable on `Ω`, then `B_ε(z) ∩ Ω` carries energy at least `δ` of the pair-of-pants datum. -/
private theorem le_setIntegral_ball_inter_of_le_setLIntegral_capping (hq : q ≠ inf) {R L : ℝ}
    (hRL : R + 2 ≤ L) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R) {u : ℝ × ℝ → M}
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u) Ω)
    (hnn : ∀ y ∈ Ω, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u y)
    {z : ℝ × ℝ} {ε ε' δ : ℝ} (hε' : ε' ≤ ε) (hball : ball z ε' ⊆ Ω)
    (h : ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε', ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u y)) :
    δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u y := by
  have hball' : ball z ε' ⊆ ball z ε ∩ Ω := subset_inter (ball_subset_ball hε') hball
  -- On the disc the two energy densities agree, and the energy density is nonnegative there.
  rw [setLIntegral_congr_fun measurableSet_ball (g := fun y ↦ ENNReal.ofReal
      (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u y))
      fun y hy ↦ by
      dsimp only
      rw [floerEnergyDensity_def, floerEnergyDensity_def,
        ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation hq (by simp) hRL _
          (hΩT (hball hy))],
    ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set hball)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy ↦ hnn y (hball hy))),
    ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_ball fun y hy ↦
      hnn y (hball hy))] at h
  exact h.trans (setIntegral_mono_set (hint.mono_set inter_subset_right)
    ((ae_restrict_iff' (measurableSet_ball.inter hΩ.measurableSet)).2
      (Eventually.of_forall fun y hy ↦ hnn y hy.2)) (Eventually.of_forall hball'))

/-- **Masses and bubble trees at the bubbling points of the pair of pants at the long-neck end.**
Let `uₙ` solve the Floer equation of the capping datum `K_{Lₙ}` for structures `Jₙ`, which are `J`
on the truncation `S_{(Lₙ - 2)/2}`, with `Lₙ → ∞` and Floer energy at most `E₀`. Let energy at least
`δ > 0` of the capping datum concentrate at the points of a finite set `Z ⊆ S`, and let the `uₙ`
converge off `Z` to a `C¹` map `v`, locally uniformly after applying `e` and in `C¹` in the charts
of `M`. If every frozen structure `J(z, ·)` is a smooth almost complex structure, then along a
subsequence `σ` every `z ∈ Z` carries a mass `m z ≥ δ` of the pair-of-pants datum, the limit of the
energies over the discs `B_ε(z)` minus the energy of `v` over the punctured disc, and a bubble tree
of mass `m z` for the pair-of-pants datum and the structure frozen at `z`. -/
private theorem exists_strictMono_mass_and_isBubbleTree_capping_pants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJs : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J' : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J' x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E₀ : ℝ≥0}
    (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
      {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀)
    {δ : ℝ} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} (hδ : 0 < δ) (hZ : ↑Z ⊆ thricePuncturedSphereReal)
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L n)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L n)
          (equivRealProdCLM.symm z) x Complex.I) (u n) y))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hloc : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      (thricePuncturedSphereReal \ ↑Z))
    (hdconv : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop
      ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ m : ℝ × ℝ → ℝ, (∀ z ∈ Z, δ ≤ m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (σ n)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
      ∀ z ∈ Z, ∃ J' : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J' x v) ∧
        ∃ η > 0, IsBubbleTree ω
          (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) J' e η
          (u ∘ σ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  set S := thricePuncturedSphereReal
  -- The bubbling points lie in the interior of a truncation `S_R`, the window `Ω`.
  obtain ⟨R, hR⟩ := exists_subset_interior_truncation (Z.finite_toSet.image _).isCompact
    (by rintro _ ⟨z, hz, rfl⟩; exact hZ hz)
  set Ω := equivRealProdCLM.symm ⁻¹' interior (truncation R)
  have hΩ : IsOpen Ω := isOpen_interior.preimage equivRealProdCLM.symm.continuous
  have hΩS : Ω ⊆ S := (preimage_mono interior_subset).trans
    (preimage_truncation_subset_thricePuncturedSphereReal R)
  have hZΩ : ↑Z ⊆ Ω := fun z hz ↦ hR ⟨z, hz, rfl⟩
  -- From some index `N` on, the necks are long enough that on `S_R` the capping datum is the
  -- pair-of-pants datum and the structures are `J`.
  obtain ⟨N, hN⟩ := (hL.eventually_ge_atTop (max (R + 2) (2 * R + 2))).exists_forall_of_atTop
  have hw (n : ℕ) := floer_and_integrableOn_and_setIntegral_le_pairOfPants_capping hω hq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) hJt (hN _ (Nat.le_add_left N n))
    ((hu (n + N)).of_le (by simp)) (hfl (n + N)) (hJΩ (n + N)) (hE (n + N))
  have hshift : Tendsto (fun n : ℕ ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
  -- Off the bubbling points the energy densities converge, since the maps converge in `C¹`.
  have hΩZ : Ω \ ↑Z ⊆ S \ ↑Z := sdiff_subset_sdiff_left hΩS
  have hlim := hω.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt
    (fun z hz x ↦ (contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs hz x 1).of_le (by simp))
    (fun z hz x ↦
      (contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs hz x Complex.I).of_le (by simp))
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj
    (hΩ.sdiff Z.finite_toSet.isClosed) (sdiff_subset.trans hΩS) (u := fun n ↦ u (n + N))
    (fun n ↦ ((hu (n + N)).mono fun z (hz : z ∈ Ω \ ↑Z) ↦ Or.inr (hΩS hz.1)).mdifferentiableOn
      (by simp)) (hv.mono hΩZ) ((hloc.mono hΩZ).comp_tendsto hshift)
    fun α ↦ ((hdconv α).mono (inter_subset_inter_left _ hΩZ)).comp_tendsto hshift
  -- Near a bubbling point the capping datum is the pair-of-pants datum, so energy at least `δ`
  -- of the pair-of-pants datum concentrates there.
  have hconc' (z : ℝ × ℝ) (hz : z ∈ Z) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
        (u (n + N)) y := by
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ z (hZΩ hz)
    filter_upwards [hshift.eventually (hconc z hz (min ε r) (lt_min hε hr))] with n hn
    exact le_setIntegral_ball_inter_of_le_setLIntegral_capping hq
      ((le_max_left _ _).trans (hN _ (Nat.le_add_left N n))) hΩ (preimage_mono interior_subset)
      (hw n).2.1 (hw n).2.2.2 (min_le_left _ _)
      ((ball_subset_ball (min_le_right _ _)).trans hrΩ) hn
  -- The masses at the bubbling points.
  obtain ⟨ψ, m, hψ, hf, -, hδm, hm, -⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration hΩ hZΩ
      (fun n ↦ (hw n).2.2.2) (fun n ↦ (hw n).2.1) (fun n ↦ (hw n).2.2.1) hlim hconc'
  -- A further subsequence carries a bubble tree at every bubbling point.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation
    hω hHb hHbs hΩ hΩS (fun α ↦ (hJ α).mono (prod_mono hΩS subset_rfl))
    (fun z hz ↦ hJt z (hΩS hz)) he he_inj
    (fun C hC hCΩ ↦ hJc C hC (hCΩ.trans hΩS)) (fun C hC hCΩ ↦ hB C hC (hCΩ.trans hΩS))
    (w := fun n ↦ u (ψ n + N)) (fun n ↦ (hu _).mono fun y hy ↦ Or.inr (hΩS hy))
    (fun n y hy ↦ (hw (ψ n)).1 y (preimage_mono interior_subset hy)) (fun n ↦ (hw (ψ n)).2.1) hZΩ
    (fun z hz ↦ hJs z (hZ hz)) hf hm fun z hz ↦ hδ.trans_le (hδm z hz)
  refine ⟨fun n ↦ ψ (χ n) + N, fun a b hab ↦ Nat.add_lt_add_right (hψ (hχ hab)) N, m, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop, htree⟩

/-- **The pair-of-pants piece at the long-neck end of a capping family, with masses and bubble
trees.** Under the hypotheses of
`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_capping_pairOfPants`, with every
frozen structure `J(z, ·)` moreover a smooth almost complex structure, a subsequence of every
sequence of solutions as there has the conclusions of that theorem, the end orbits `y r` of its
limit `v`, and at every bubbling point `z ∈ Z` a mass `mv z ≥ δ` of the pair-of-pants datum and a
bubble tree of mass `mv z`. -/
private theorem exists_pos_forall_exists_mass_and_isBubbleTree_capping_pairOfPants
    [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    (hnd : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 0 1) (y 0))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hJs : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J' : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J' x v) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (y : Puncture → ℝ → M) (mv : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y ≤
            E₀ ∧
        (∀ r, y r ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (endChart r (r.endSign * s, t)))) (e ∘ y r) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart r (r.endSign * s, t))) atTop (𝓝 (y r t))) ∧
        (∀ z ∈ Z, δ ≤ mv z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (mv z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∀ z ∈ Z, ∃ J' : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J' x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) J' e η
            (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (mv z)) := by
  obtain ⟨δ, hδ, hS⟩ :=
    hω.exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_capping_pairOfPants hq hHb
      hHbs hnd hJ hJt hJq hJqp hJqs hJend he he_inj hde hJc hB
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, -, hv, hloc, hpt, hdconv, hvfl, hvint, hvE, hend⟩ :=
    hS hL4 hL hu hfl hJΩ hE
  choose y hy hyu hyp using hend
  obtain ⟨σ, hσ, mv, hδmv, hmv, htree⟩ := exists_strictMono_mass_and_isBubbleTree_capping_pants
    hω hq hHb (fun r ↦ (hHbs r).of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJs
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hJc hB
    (L := fun n ↦ L (φ n)) (u := fun n ↦ u (φ n)) (Jk := fun n ↦ Jk (φ n))
    (hL.comp hφ.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hJΩ _) (fun _ ↦ hE _) hδ hZ
    hconc hv hloc hdconv
  have hσt := hσ.tendsto_atTop
  exact ⟨φ ∘ σ, hφ.comp hσ, Z, v, y, mv, hZ, hcard,
    fun z hz ε hε ↦ hσt.eventually (hconc z hz ε hε), hv, hloc.comp_tendsto hσt,
    fun z hz ↦ (hpt z hz).comp hσt, hvfl, hvint, hvE, fun r ↦ ⟨hy r, hyu r, hyp r⟩, hδmv, hmv,
    htree⟩

/-- **Solutions of a capping family converge to a broken configuration at the long-neck end, with
masses and bubble trees at the bubbling points of the pair of pants.** Assume the hypotheses of
`exists_pos_forall_exists_strictMono_levels_and_tendsto_capping_longNeck`, and let moreover every
frozen structure `J(z, ·)`, `z ∈ S`, be a smooth almost complex structure. Then there are
thresholds `δ`, `δP` and constants `δ'`, `ℓ`, `κ` such that every sequence of solutions as there
has a subsequence `φ` along which all the conclusions of that theorem hold, and moreover:

* every bubbling point `z ∈ Z` of the pair of pants carries a mass `mv z ≥ δ`: for every small
  `ε > 0` the energies of `u_(φ n)` over the disc `B_ε(z)` for the pair-of-pants datum converge to
  `mv z` plus the energy of `v` over the punctured disc;
* every `z ∈ Z` carries a bubble tree of mass `mv z` along `u ∘ φ`, for the pair-of-pants datum
  and the smooth structure `J(z, ·)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ u_(φ n)(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_capping_longNeck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    (hnd : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 0 1) (y 0))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJqs₃ : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq q p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hJs : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J' : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J' x v) :
    ∃ δ > (0 : ℝ), ∃ δP > (0 : ℝ), ∃ δ' > (0 : ℝ), ∃ ℓ > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 →
        Jk k (positiveEndChart q (s, t)) = (Jq q t).almostComplexStructureAt) →
      (∀ k w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L k - 2) / 2)) →
        Jk k (realChart (q.plumbingMap (L k)) w) =
          (h₀.negativePlaneAlmostComplex (Jq q) (hJq q)
            (equivRealProdCLM.symm w)).almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (y : Puncture → ℝ → M) (mv : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y ≤
            E₀ ∧
        (∀ r, y r ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (endChart r (r.endSign * s, t)))) (e ∘ y r) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart r (r.endSign * s, t))) atTop (𝓝 (y r t))) ∧
        (∀ z ∈ Z, δ ≤ mv z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (mv z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∀ z ∈ Z, ∃ J' : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J' x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) J' e η
            (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (mv z)) ∧
        ∃ (Z' : Finset (ℝ × ℝ)) (w : ℝ × ℝ → M),
        (Z' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z'.card : ℝ) * δP ≤ E₀ ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δP ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I)
          (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ s t, w (s, t + 1) = w (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))))
          (e ∘ w) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
          Tendsto (fun n ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) atTop
            (𝓝 (w z))) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.negativePlaneAlmostComplex (Jq q) (hJq q)
              (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (w y))
            (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (Hb q) 1)
              (PSSPlane.negative.endComponent (Hb q) Complex.I) w y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) w) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) w y ≤ E₀ ∧
        ∃ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
        TendstoUniformly (fun s t ↦ e (w (s, t))) (e ∘ x') atBot ∧
        (∀ t, Tendsto (fun s ↦ w (s, t)) atBot (𝓝 (x' t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ L (φ n) - σ i n) atTop atTop) ∧
        (∀ i n, 3 < σ i n ∧ σ i n + ℓ < L (φ n) - 3) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 3 + D ≤ s → s + D ≤ L (φ n) - 3 → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
              (u (φ n) ∘ positiveEndChart q) z) < ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Zl : Fin m → Finset (ℝ × ℝ)) (wl : Fin m → ℝ × ℝ → M),
          (0 < m → ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) ∧
          (∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zl i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (wl i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ s t, wl i (s, t + 1) = wl i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (σ i n, 0))))) (e ∘ wl i) atTop
              {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                ((Jq q y.2).almostComplexStructureAt (wl i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          (0 < m → γ 0 = y q ∧ γ (Fin.last m) = x') ∧ (m = 0 → y q = x') := by
  -- The thresholds of the pair of pants, the inserted plane and the neck.
  obtain ⟨δ, hδ, hS⟩ := exists_pos_forall_exists_mass_and_isBubbleTree_capping_pairOfPants hω hq
    hHb hHbs hnd hJ hJt hJq hJqp hJqs hJend he he_inj hde hJc hB hJs
  obtain ⟨δP, hδP, hP⟩ := exists_pos_forall_tendstoUniformly_atBot_off_translates_capping_plane
    hω h₀ hq (hJq q) (hJqp q) hJqs₃ hHb (fun r ↦ (hHbs r).of_le (by norm_num)) (hHbs q) he he_inj
    hde (hnd q)
  obtain ⟨δ', hδ', ℓ, hℓ, κ, hκ, hN⟩ := exists_pos_forall_exists_strictMono_levels_capping_neck hω
    hq (hHbs q) (hHb q) (hnd q) (hJq q) (hJqp q) hJqs₃ he he_inj hde
  refine ⟨δ, hδ, δP, hδP, δ', hδ', ℓ, hℓ, κ, hκ,
    fun L u Jk E₀ hL4 hL hu hfl hJΩ hJneck hJpl hE ↦ ?_⟩
  -- The plane, then the pair of pants with its masses and trees, then the neck.
  obtain ⟨ψ₁, Z', w, mass, hψ₁, hZ', hcard', hconc', -, hw, hwper, hloc', hpt', -, hwfl, hwint,
    hmass, -, hwE, x', hx', hwu, hwp⟩ := hP hL hL4 hu hfl hJpl hE
  obtain ⟨ψ₂, hψ₂, Z, v, y, mv, hZ, hcard, hconc, hv, hloc, hpt, hvfl, hvint, hvE, hend, hδmv, hmv,
    htree⟩ := hS (L := fun n ↦ L (ψ₁ n)) (u := fun n ↦ u (ψ₁ n)) (Jk := fun n ↦ Jk (ψ₁ n))
      (fun _ ↦ hL4 _) (hL.comp hψ₁.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hJΩ _)
      (fun _ ↦ hE _)
  obtain ⟨φ₀, hφ₀, m, σ, hσ, htop, hbot, hσL, hheavy, hlight, γ, Zl, wl, hγ, hlev, hmatch⟩ :=
    hN (L := fun n ↦ L (ψ₁ (ψ₂ n))) (u := fun n ↦ u (ψ₁ (ψ₂ n))) (Jk := fun n ↦ Jk (ψ₁ (ψ₂ n)))
      (fun _ ↦ hL4 _) ((hL.comp hψ₁.tendsto_atTop).comp hψ₂.tendsto_atTop) (fun _ ↦ hu _)
      (fun _ ↦ hfl _) (fun _ ↦ hJneck _) (fun _ ↦ hE _) hpt (hend q).1 (hend q).2.1 (hend q).2.2
      (fun z hz ↦ (hpt' z hz).comp hψ₂.tendsto_atTop) hx' hwp
  have hψ : StrictMono (ψ₂ ∘ φ₀) := hψ₂.comp hφ₀
  have hφt := hφ₀.tendsto_atTop
  have hm0 : 0 ≤ ∑ z ∈ Z', mass z := Finset.sum_nonneg fun z hz ↦ hδP.le.trans (hmass z hz)
  exact ⟨ψ₁ ∘ ψ₂ ∘ φ₀, hψ₁.comp hψ, Z, v, y, mv, hZ, hcard,
    fun z hz ε hε ↦ hφt.eventually (hconc z hz ε hε), hv, hloc.comp_tendsto hφt,
    fun z hz ↦ (hpt z hz).comp hφt, hvfl, hvint, hvE, hend, hδmv,
    fun z hz ↦ (hmv z hz).mono fun _ h ↦ h.comp hφt,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hJ', η, hη, ht⟩ ↦ ⟨hJ', η, hη, ht.comp_strictMono hφ₀⟩,
    Z', w, hZ', hcard', fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc' z hz ε hε), hw, hwper,
    hloc'.comp_tendsto hψ.tendsto_atTop, fun z hz ↦ (hpt' z hz).comp hψ.tendsto_atTop, hwfl, hwint,
    by linarith, x', hx', hwu, hwp, m, σ, hσ, htop, hbot, hσL, hheavy, hlight, γ, Zl, wl, hγ, hlev,
    hmatch⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### The chains of levels along the free ends

The two ends `r ≠ q` of the capped cylinder are ends of the receiving pair of pants on which the
capping datum is the cylindrical datum `Hb r (t) dt` beyond the height `2`, for every neck length
(`TauCeti.Floer.plumbedPerturbation_eq_smul_endAngularForm_of_ne`). When the solutions converge
along these ends to fixed orbits and their structures are the end structures far out on them, the
ends break into chains of Floer cylinders: these are the chains of levels along both free ends of
the receiving pair of pants of the plumbing with inserted Hamiltonians `Pi.single ∞ (Hb q)`
(`exists_pos_forall_exists_strictMono_forall_forall_levels_positiveEndChart_plumbedPerturbation`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), read in the positive end charts, and they
need the solutions only on the plumbed spheres `Σ_L`. These chains persist along further
subsequences, so they are extracted first, and the broken configuration at the long-neck end along
a further subsequence; each chain then starts at the end orbit of the limit on the pair of pants
(`tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq`). -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {q : Puncture}
  {Hb : Puncture → ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}

/-- **Solutions of a capping family converge to a broken configuration at the long-neck end, with
chains of levels along every end.** Assume the hypotheses of
`exists_pos_forall_exists_strictMono_levels_and_tendsto_capping_longNeck`, with every end structure
`J_r(t)` moreover `C³` on `ℝ × M` and every one-periodic orbit of the end Hamiltonian `H'_r` of the
positive end chart nondegenerate at the two free ends `r ≠ q`. Then there are, besides the
thresholds of the pair of pants and of the inserted plane and the constants of the neck, constants
`δ_r`, `ℓ_r`, `κ_r > 0` of the free ends with the following property.

Let `uₖ`, `Lₖ` and `Jₖ` satisfy the hypotheses of the broken limit theorem, let the structures `Jₖ`
moreover be the end structures `J_r(±t)` in the positive end chart `φ'_r` beyond a height `T₀` of
each free end `r ≠ q`, and let every `e(uₖ(φ'_r(s, 0)))` converge to `e(x_r(0))` as `s → ∞`, for
one-periodic orbits `x_r` of `H'_r`. Then along one subsequence `φ` the solutions converge to the
broken configuration of `exists_pos_forall_exists_strictMono_levels_and_tendsto_capping_longNeck`:
the limit `v` on the pair of pants with its end orbits `y r`, the limit `w` on the inserted plane
with its orbit `x'`, and the chain of Floer cylinders of `Hb q` along the neck from `y q` to `x'`.
Along the same subsequence, along each free end `r ≠ q`:

* there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the end and drifting
  apart, at which the energy of `u_(φ n) ∘ φ'_r` concentrates, with the window conditions of
  `exists_pos_forall_exists_strictMono_levels_positiveEndChart` for the constants `δ_r` and `ℓ_r`,
  and levels `wr i`, Floer cylinders of `H'_r(t) dt` and `J_r(±t)` of energy at most `E₀` off
  finite sets `Zr i` with `#(Zr i) * κ_r ≤ E₀`, to which the ends translated by the heights
  converge;
* the levels run between orbits `γ 0, …, γ m = x_r` of `H'_r`, and the chain starts at the end
  orbit of `v`: the loops `t ↦ v(φ'_r(s, t))` converge to `γ 0` as `s → ∞`, pointwise in `M` and
  uniformly after applying `e`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_capping_longNeck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    (hnd : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 0 1) (y 0))
    (hnd' : ∀ r, r ≠ q → ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1) (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ δ > (0 : ℝ), ∃ δP > (0 : ℝ), ∃ δ' > (0 : ℝ), ∃ ℓ > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∃ δr ℓr κr : {r : Puncture // r ≠ q} → ℝ, (∀ r, 0 < δr r ∧ 0 < ℓr r ∧ 0 < κr r) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop → (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 →
        Jk k (positiveEndChart q (s, t)) = (Jq q t).almostComplexStructureAt) →
      (∀ k w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L k - 2) / 2)) →
        Jk k (realChart (q.plumbingMap (L k)) w) = (h₀.negativePlaneAlmostComplex (Jq q) (hJq q)
          (equivRealProdCLM.symm w)).almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      (∀ k r, r ≠ q → ∀ s t, T₀ ≤ s →
        Jk k (positiveEndChart r (s, t)) = (Jq r (r.endSign * t)).almostComplexStructureAt) →
      (∀ r, r ≠ q → x r ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1 ∧
        ∀ k, Tendsto (fun s ↦ e (u k (positiveEndChart r (s, 0)))) atTop (𝓝 (e (x r 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (y : Puncture → ℝ → M),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧ IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y ≤ E₀ ∧
        (∀ r, y r ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (endChart r (r.endSign * s, t)))) (e ∘ y r) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart r (r.endSign * s, t))) atTop (𝓝 (y r t))) ∧
        (∀ r (hr : r ≠ q), ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δr ⟨r, hr⟩) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓr ⟨r, hr⟩) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ n) ∘ positiveEndChart r) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓr ⟨r, hr⟩) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ n) ∘ positiveEndChart r) z) <
              ENNReal.ofReal (δr ⟨r, hr⟩)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zr : Fin m → Finset (ℝ × ℝ)) (wr : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x r ∧ (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) ∧
            (∀ i, (Zr i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zr i).card * κr ⟨r, hr⟩ ≤ E₀ ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (wr i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zr i} ∧
              (∀ s t, wr i (s, t + 1) = wr i (s, t)) ∧ TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart r (z + (σ i n, 0)))) (e ∘ wr i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zr i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zr i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                  ((Jq r (r.endSign * y.2)).almostComplexStructureAt (wr i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
                    (wr i) y).toLinearMap) ∧ IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb r w.2) (wr i)) (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb r w.2) (wr i) y ≤ E₀ ∧
              TendstoUniformly (fun s t ↦ e (wr i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ wr i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (wr i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ wr i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart r (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart r (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ (Z' : Finset (ℝ × ℝ)) (w : ℝ × ℝ → M),
        (Z' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z'.card : ℝ) * δP ≤ E₀ ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δP ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I)
          (fun z ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ s t, w (s, t + 1) = w (s, t)) ∧ TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))))
          (e ∘ w) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
          Tendsto (fun n ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) (endChart inf z))) atTop
            (𝓝 (w z))) ∧ (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.negativePlaneAlmostComplex (Jq q) (hJq q)
              (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (w y))
            (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (Hb q) 1)
              (PSSPlane.negative.endComponent (Hb q) Complex.I) w y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) w) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (PSSPlane.negative.endComponent (Hb q) 1)
          (PSSPlane.negative.endComponent (Hb q) Complex.I) w y ≤ E₀ ∧
        ∃ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
        TendstoUniformly (fun s t ↦ e (w (s, t))) (e ∘ x') atBot ∧
        (∀ t, Tendsto (fun s ↦ w (s, t)) atBot (𝓝 (x' t))) ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i, Tendsto (fun n ↦ L (φ n) - σ i n) atTop atTop) ∧
        (∀ i n, 3 < σ i n ∧ σ i n + ℓ < L (φ n) - 3) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 3 + D ≤ s → s + D ≤ L (φ n) - 3 → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
              (u (φ n) ∘ positiveEndChart q) z) < ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Zl : Fin m → Finset (ℝ × ℝ)) (wl : Fin m → ℝ × ℝ → M),
          (0 < m → ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) ∧
          (∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zl i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (wl i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ s t, wl i (s, t + 1) = wl i (s, t)) ∧ TendstoLocallyUniformlyOn
              (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (σ i n, 0))))) (e ∘ wl i) atTop
              {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                ((Jq q y.2).almostComplexStructureAt (wl i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          (0 < m → γ 0 = y q ∧ γ (Fin.last m) = x') ∧ (m = 0 → y q = x') := by
  -- The constants of the broken configuration at the long-neck end and of the free ends.
  obtain ⟨δ, hδ, δP, hδP, δ', hδ', ℓ, hℓ, κ, hκ, hLN⟩ :=
    exists_pos_forall_exists_strictMono_levels_and_tendsto_capping_longNeck hω h₀ hq hHb hHbs hnd
      hJ hJt hJq hJqp (fun r ↦ (hJqs r).of_le (by norm_num)) (hJqs q) hJend he he_inj hde hJc hB
  -- The free ends `r ≠ q` are the free ends of the receiving pair of pants of the plumbing with
  -- `Ha = Pi.single ∞ (Hb q)`, with the end structures `t ↦ J_r(±t)` of the positive end chart.
  obtain ⟨δr, ℓr, κr, hpos, hends⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_forall_levels_positiveEndChart_plumbedPerturbation
      (Ha := Pi.single inf (Hb q)) (Jb := fun r t ↦ (Jq r (endSign r * t)).almostComplexStructureAt)
      hq (hHb ·) (hHbs ·) (fun r α ↦ contDiffOn_almostComplexInChartAt_comp (f := (endSign r * ·))
        (contDiffOn_almostComplexInChartAt_almostComplexStructureAt
          (fun _ _ _ ↦ (hJqs r).contMDiffAt) α)
        (contDiff_const.mul contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun r t ↦ hω.tames_iff.1 (hJq r _)) (fun r ↦ periodic_comp_endSign_mul ((hJqp r).comp _))
      he he_inj hde fun r ↦ hnd' r r.property
  refine ⟨δ, hδ, δP, hδP, δ', hδ', ℓ, hℓ, κ, hκ, δr, ℓr, κr, hpos,
    fun T₀ L u x Jk E₀ hL4 hL hu hfl hJΩ hJneck hJpl hE hJk hx ↦ ?_⟩
  -- First the chains along the free ends, along `φ₁`, then the broken configuration at the
  -- long-neck end along a further subsequence `φ₂`. The chains need the solutions only on `Σ_L`.
  obtain ⟨φ₁, hφ₁, hch⟩ := hends (T₀ := T₀) (x := fun r ↦ x r) (fun k ↦ by linarith [hL4 k])
    (fun r k s t y hs ↦ congrFun (hJk k r r.property s t hs) y)
    (fun k ↦ (hu k).mono fun _ hz ↦ .inr hz.1) (fun k z hz ↦ hfl k z (.inr hz.1)) E₀.coe_nonneg
    (fun k ↦ by simpa using hE k) (fun r ↦ (hx r r.property).1) fun r k ↦ (hx r r.property).2 k
  obtain ⟨φ₂, hφ₂, Z, v, y, hZ, hcard, hconc, hv, hloc, hpt, hvfl, hvint, hvE, hend, hrest⟩ :=
    hLN (fun k ↦ hL4 (φ₁ k)) (hL.comp hφ₁.tendsto_atTop) (fun k ↦ hu (φ₁ k)) (fun k ↦ hfl (φ₁ k))
      (fun k ↦ hJΩ (φ₁ k)) (fun k ↦ hJneck (φ₁ k)) (fun k ↦ hJpl (φ₁ k)) fun k ↦ hE (φ₁ k)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, Z, v, y, hZ, hcard, hconc, hv, hloc, hpt, hvfl, hvint, hvE, hend,
    fun r hr ↦ ?_, hrest⟩
  -- The chain along `r` starts at the end orbit of `v`, a limit of the solutions on `S \ Z`.
  obtain ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zr, wr, hγm, hγ, hlev, hbase⟩ := hch ⟨r, hr⟩ hφ₂
  exact ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zr, wr, hγm, hγ, hlev,
    tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq he.continuous r hpt (hend r).1
      (hend r).2.1 (hend r).2.2 fun g ↦ hbase strictMono_id (g := g ∘ positiveEndChart r)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
