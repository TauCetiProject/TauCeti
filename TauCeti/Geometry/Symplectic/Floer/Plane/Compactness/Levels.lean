/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Tree
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.BrokenLimit

/-!
# Breaking PSS planes in a closed manifold converge to a chain of levels along their end

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic
manifold, and let `K` be the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a PSS plane `p`
with end sign `ε`, given by a period-one Hamiltonian `H`. The Piunikhin–Salamon–Schwarz maps, and
the unit cycle of the pair-of-pants product, count solutions `u : ℂ → M` of `(du - X_K)^{0,1} = 0`
which converge along the end to a one-periodic orbit `x₁` of the end Hamiltonian `ε H(ε t)`. A
sequence `uₖ` of such solutions with bounded energy converges, off finitely many bubbling points,
to a solution `v` on the plane, which converges along the end to an orbit `x₀`
(`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.LimitOrbit`), and read along the end at any
heights tending to infinity it converges to a Floer cylinder of the end data
(`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Breaking`). This file assembles all the
Floer cylinders that break off along the end into one chain of levels from `x₀` to `x₁`.

Read the end in the coordinates `ℓ(s, t) = exp (2π (s + i t))` of the positive plane, in which the
perturbation is `ε H(ε t) dt` far out on the end for both signs `ε`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`). Beyond the height `max T₀ 2`, where the
structures are a family `J_∞(t)`, the readings `uₖ ∘ ℓ` are Floer half-cylinders of these end
data, with energy at most that of `uₖ` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive`). The multi-level breaking
of Floer half-cylinders along their end,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi`,
therefore applies to the readings, with constants that depend only on the end data. Along a
subsequence there are finitely many heights `σ i n`, escaping along the end and drifting apart,
at which the energy concentrates, while every window far from the base and from all the heights
carries less than a fixed energy `δ`. The translates of the readings at the heights converge, off
finitely many bubbling points, to levels `v i` running between orbits `γ 0, …, γ m = x₁`, and the
chain starts at the end orbit of any limit of the solutions on the plane, so `γ 0 = x₀` (in the
same namespace, `exists_pos_forall_exists_strictMono_levels_comp_realChart_positive`).

So, up to the bubbles, a sequence of PSS planes with a fixed asymptotic orbit breaks into the limit
plane followed by the chain of levels: a plane and Floer cylinders, the broken configurations at
the ends of the one-dimensional moduli spaces of PSS planes, whose counts give the chain map
property of the PSS maps and the closedness of the unit cycle.

When every end structure `J_∞(t)` is a smooth almost complex structure, the levels also carry the
sphere bubbles at their bubbling points
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_comp_realChart_positive`, in the same
namespace): every bubbling point `z` of a level `v i` carries a mass `μ i z`, the energy lost at `z`
by the translated readings, with `∫ ρ(v i) + ∑ μ i z` at most the energy bound, and a bubble tree
of that mass (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure frozen at `z`. The readings
are Floer half-cylinders, so this is the chain of levels with trees of Floer half-cylinders,
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi` in the same namespace,
applied to them. The accounting of the energy of the necks between the plane and the levels is not
treated here.

## Main results

* `exists_pos_forall_exists_strictMono_levels_comp_realChart_positive`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the multi-level breaking limit along the end of PSS
  planes in a closed manifold.
* `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_comp_realChart_positive`, in the
  same namespace: the same chain of levels, with a mass and a bubble tree at every bubbling point
  of every level, for smooth end structures.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Chapter 12
  (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- **The readings of PSS planes in the end lift are Floer half-cylinders of the end data.** Let
`ℓ` be the end lift of the positive plane in real coordinates, and let `J(z, x)` be structures with
`J(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, for structures `J_∞(t, x)` tamed by `ω`. Then `J_∞` has
period one. Moreover, let `uₖ` be smooth solutions on the plane of the Floer equation for `J(z, u)`
and the perturbation of `p` given by `H`, with energy at most `E ≥ 0`. Then the readings `uₖ ∘ ℓ`
are smooth on `s > max T₀ 2` and of period one in `t`, and they solve the Floer equation of
`ε H(ε t) dt` and `J_∞(t)` on `s ≥ max T₀ 2 + 1`. Their energy density is integrable over the
half-strip `[max T₀ 2 + 1, ∞) × [0, 1)`, with integral at most `E`. These are the hypotheses of the
chains of levels of Floer half-cylinders. -/
private theorem periodic_and_floer_Ioi_comp_realChart_positive (hω : ω.IsNondegenerate)
    (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x)) :
    Periodic Jend 1 ∧ ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
          ENNReal.ofReal E) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
        (fun z ↦ u k (realChart positive.cylindricalEndLift z)) (Ioi (max T₀ 2) ×ˢ univ)) ∧
      (∀ k s t, u k (realChart positive.cylindricalEndLift (s, t + 1)) =
        u k (realChart positive.cylindricalEndLift (s, t))) ∧
      (∀ k z, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jend z.2 (u k (realChart positive.cylindricalEndLift z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
          (fun z ↦ u k (realChart positive.cylindricalEndLift z)) z).toLinearMap) ∧
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
        (fun z ↦ u k (realChart positive.cylindricalEndLift z))) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1)) ∧
      ∀ k, ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
        (fun z ↦ u k (realChart positive.cylindricalEndLift z)) z ≤ E := by
  -- The end structures have period one, since the end lift does.
  refine ⟨fun t ↦ funext fun x ↦ by
    rw [← hJ T₀ (t + 1) x le_rfl, ← hJ T₀ t x le_rfl, realChart_cylindricalEndLift_add_one],
    fun u E hu hfl hE0 hE ↦ ?_⟩
  rw [perturbation_eq_positive p H] at hfl hE
  -- The readings `uₖ ∘ ℓ` solve the Floer equation of the end datum `ε H(ε t) dt` on the
  -- half-cylinder `s ≥ max T₀ 2 + 1`, with energy at most `E` over the half-strip.
  have hend (k : ℕ) := isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive hω
    (p.periodic_endSign_mul hH)
    ((contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs).of_le (by norm_num)) hJ hJt
    ((hu k).of_le (WithTop.coe_le_coe.2 le_top)) (hfl k) hE0 (hE k)
  exact ⟨fun k ↦ ((hu k).comp
      (contDiff_realChart positive.contDiff_cylindricalEndLift).contMDiff).contMDiffOn,
    fun k s t ↦ by simp only [realChart_cylindricalEndLift_add_one], fun k ↦ (hend k).1,
    fun k ↦ (hend k).2.1, fun k ↦ (hend k).2.2⟩

/-- **Breaking PSS planes in a closed manifold converge to a chain of levels along their end.** Let
`ω` be a nondegenerate two-form on a closed manifold `M`, let `p` be a PSS plane with end sign `ε`,
`H` a period-one Hamiltonian which is `C⁴` on `ℝ × M`, with every one-periodic orbit of the end
Hamiltonian `ε H(ε t)` nondegenerate, and `J(z, x)` structures on the tangent spaces of `M` which
are cylindrical far out on the end, `J(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `ℓ` is the end
lift of the positive plane in real coordinates, for structures `J_∞(t, x)` tamed by `ω` which are
`C³` read in the chart at every point of `M`. Let `e : M → F` be an injective `C¹` map with
injective differential into a finite-dimensional normed space, such as the Whitney embedding. Then
there are `δ > 0`, `L > 0` and `κ > 0` with the following property.

Let `uₖ` be smooth solutions on the plane of the Floer equation for `J(z, u)` and the perturbation
of `p` given by `H`, with energy at most `E ≥ 0`, whose readings `uₖ(ℓ(s, 0))` converge, measured
through `e`, to a one-periodic orbit `x₁` of `ε H(ε t)` as `s → ∞`. Write `b = max T₀ 2 + 1`. Then
along a subsequence `φ` there are heights `σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape along the end, `σ i n → ∞`,
  all of them above `b`;
* at every height the energy concentrates: the window `(σ i n, σ i n + L)` of the reading
  `u_(φ n) ∘ ℓ` carries energy at least `δ` for the end datum `ε H(ε t) dt`;
* away from the heights and from the base no energy concentrates: for some `D`, every window
  `(s, s + L)` of `u_(φ n) ∘ ℓ` with `s ≥ b + D` and `s` more than `D` from every height carries
  energy less than `δ`;

and there are one-periodic orbits `γ 0, γ 1, …, γ m = x₁` of `ε H(ε t)`, finite sets `Z i` of the
strip `ℝ × [0, 1)` with `#(Z i) * κ ≤ E`, and levels `v i` of period one in `t` such that, writing
`G i` for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves there the Floer equation of `ε H(ε t) dt` and `J_∞(t)`;
* the translated readings `z ↦ u_(φ n)(ℓ(z + (σ i n, 0)))` converge to `v i` on `G i`, locally
  uniformly after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of the limit on the plane: along every further subsequence
  `χ`, if the solutions `u_(φ (χ n))` converge at the points `ℓ(s, 0)`, for all large `s`, to a map
  `v` on the plane whose readings `v(ℓ(s, 0))` converge to a one-periodic orbit `x` of
  `ε H(ε t)` as `s → ∞`, measured through `e`, then `γ 0 = x`.

With no heights, `γ 0 = x₁`: no Floer cylinder breaks off, and the limit plane converges to the
orbit `x₁` of the solutions. -/
theorem exists_pos_forall_exists_strictMono_levels_comp_realChart_positive
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ L > 0, ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
          ENNReal.ofReal E) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart positive.cylindricalEndLift (s, 0)))) atTop
        (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + L) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
            (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + L) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
              (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z) <
              ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦
                u (φ n) (realChart positive.cylindricalEndLift (z + (σ i n, 0))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (v i) y ≤ E ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto
              (fun n ↦ e (u (φ (χ n)) (realChart positive.cylindricalEndLift (s, 0)))) atTop
              (𝓝 (e (v (realChart positive.cylindricalEndLift (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1 →
            Tendsto (fun s ↦ e (v (realChart positive.cylindricalEndLift (s, 0)))) atTop
              (𝓝 (e (x 0))) → γ 0 = x := by
  -- The readings in the end lift are Floer half-cylinders of the end data `ε H(ε t) dt`.
  obtain ⟨hJper, hend⟩ := periodic_and_floer_Ioi_comp_realChart_positive hω p hH hHs hJ hJt
  -- The multi-level breaking of Floer half-cylinders of the end data.
  obtain ⟨δ, hδ, L, hL, κ, hκ, hlev⟩ := hω.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi
    (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (p.periodic_endSign_mul hH) hJend
    hJper he he_inj hde hJt hnd
  refine ⟨δ, hδ, L, hL, κ, hκ, fun u E hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  obtain ⟨hus, huper, hufl, huint, huE⟩ := hend hu hfl hE0 hE
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hv, hstart⟩ :=
    hlev (lt_add_one _) hus huper hufl huint huE hx₁ hux₁
  -- The chain starts at the end orbit of a limit on the plane, read in the end lift.
  exact ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hv,
    fun χ hχ w hw x hx hwx ↦ hstart hχ (g := w ∘ realChart positive.cylindricalEndLift) hw hx hwx⟩

/-- **Breaking PSS planes in a closed manifold converge to a chain of levels along their end, with a
bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_comp_realChart_positive`, with moreover every end
structure `J_∞(t)` a smooth almost complex structure, there are `δ > 0`, `L > 0` and `κ > 0` with
the following property.

Let `uₖ` be smooth solutions on the plane of the Floer equation for `J(z, u)` and the perturbation
of `p` given by `H`, with energy at most `E ≥ 0`, whose readings `uₖ(ℓ(s, 0))` converge, measured
through `e`, to a one-periodic orbit `x₁` of `ε H(ε t)` as `s → ∞`. Then along a subsequence `φ`
there are heights `σ i n`, orbits `γ j`, finite sets `Z i` and levels `v i` with all the properties
of that theorem, except that the energy bound of each level is replaced by the stronger bound with
its masses below, and masses `μ i` such that:

* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of the
  translated readings `w ↦ u_(φ n)(ℓ(w + (σ i n, 0)))` over `B_ε(z)` converge to `μ i z` plus the
  energy of `v i` over the punctured disc, and `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along the translated
  readings, for the smooth structure `J_∞(t)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`). -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_comp_realChart_positive
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jend t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ L > 0, ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
          ENNReal.ofReal E) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart positive.cylindricalEndLift (s, 0)))) atTop
        (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + L) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
            (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + L) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
              (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z) <
              ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦
                u (φ n) (realChart positive.cylindricalEndLift (z + (σ i n, 0))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (v i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
                  (fun w ↦ u (φ n) (realChart positive.cylindricalEndLift (w + (σ i n, 0)))) y)
              atTop (𝓝 (μ i z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (v i) y) + ∑ z ∈ Z i, μ i z ≤ E ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, Jend z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                (fun _ w x ↦ p.endSign * H (p.endSign * w.2) x) J₀ e η
                (fun n w ↦ u (φ n) (realChart positive.cylindricalEndLift (w + (σ i n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto
              (fun n ↦ e (u (φ (χ n)) (realChart positive.cylindricalEndLift (s, 0)))) atTop
              (𝓝 (e (v (realChart positive.cylindricalEndLift (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1 →
            Tendsto (fun s ↦ e (v (realChart positive.cylindricalEndLift (s, 0)))) atTop
              (𝓝 (e (x 0))) → γ 0 = x := by
  -- The readings in the end lift are Floer half-cylinders of the end data `ε H(ε t) dt`.
  obtain ⟨hJper, hend⟩ := periodic_and_floer_Ioi_comp_realChart_positive hω p hH hHs hJ hJt
  -- The chain of levels with trees of Floer half-cylinders of the end data.
  obtain ⟨δ, hδ, L, hL, κ, hκ, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi
      (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (p.periodic_endSign_mul hH) hJend
      hJper hJ₀ he he_inj hde hJt hnd
  refine ⟨δ, hδ, L, hL, κ, hκ, fun u E hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  obtain ⟨hus, huper, hufl, huint, huE⟩ := hend hu hfl hE0 hE
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, μ, hγm, hγ, hv, hstart⟩ :=
    hlev (lt_add_one _) hus huper hufl huint huE hx₁ hux₁
  -- The chain starts at the end orbit of a limit on the plane, read in the end lift.
  exact ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, μ, hγm, hγ, hv,
    fun χ hχ w hw x hx hwx ↦ hstart hχ (g := w ∘ realChart positive.cylindricalEndLift) hw hx hwx⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
