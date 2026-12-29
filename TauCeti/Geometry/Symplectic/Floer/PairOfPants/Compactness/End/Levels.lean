/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The chain of levels breaking off along an end of the pair of pants

Let `uₖ` be Floer solutions of bounded energy on the pair of pants `S = ℂ ∖ {0, 1}` in a closed
manifold `M`, whose perturbations and almost complex structures are the cylindrical data
`H_q(t) dt` and `J_q(t)` beyond a common height `T₀` of an end `q`, and which all converge along
that end to the same orbit `x₁`. Read in the positive end chart `φ'_q`
(`TauCeti.Floer.positiveEndChart`), in which `s → ∞` along the end, the ends `uₖ ∘ φ'_q` are Floer
half-cylinders of the end Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`). When the
`uₖ` lose energy along the end, a chain of Floer cylinders breaks off there. This file proves that,
along a subsequence, the ends converge to such a chain, with sphere bubbles allowed
(`exists_pos_forall_exists_strictMono_levels_positiveEndChart`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`):

* there are finitely many heights `σ i n`, all beyond the height where the ends are Floer
  half-cylinders, escaping along the end and drifting apart, at which the energy concentrates,
  while every window far out along the end and away from all heights carries little energy;
* the translated ends `z ↦ u_(φ n)(φ'_q(z + (σ i n, 0)))` converge, off the translates of a finite
  set of bubbling points of the strip, to a level `v i`, a `C³` Floer cylinder of `H'_q(t) dt` and
  `J_q(t)` on the whole plane, of finite energy;
* the levels run between orbits `γ 0, γ 1, …, γ m = x₁` of `H'_q`, the level `v i` from `γ i` to
  `γ (i + 1)`, and the chain starts at the end orbit of the limit on `S`: if, along a further
  subsequence, the `uₖ` converge at `t = 0` far out along the end to a map `v` whose loops along
  the end converge to an orbit `x`, then `γ 0 = x`.

With no heights, `γ 0 = x₁`, so a limit on `S` whose loops along the end converge to an orbit
converges to the same orbit `x₁` as the solutions.
A limit `v` of the solutions pointwise on `S` off finitely many points, whose loops in the end chart
`φ_q` converge to an orbit of `H_q`, is such a limit
(`exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart`), so its loops in `φ'_q`
converge to `γ 0` (`tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq`). Along the
output end read through `(s, t) ↦ φ_∞(-s, t)`, a pointwise limit on any set containing the far part
of the end likewise has its loops, run backwards, converge to `γ 0`
(`tendstoUniformly_and_tendsto_endChart_inf_of_forall_eq`). The end
structures `J_q(t)` are those of the structures along one circle of the end, so they are as regular
as the structures, tamed and of period one (`contDiffOn_and_tames_and_periodic_of_comp`), as the
chain of levels requires of them. For a family `J` on `S` equal far out on every end `q` to `J_q(t)`
in the positive end chart, this holds at all three ends
(`contDiffOn_and_tames_and_periodic_of_positiveEndChart`).

The same holds along ends which move with the solutions, read through affine maps
`Aₖ(w) = cₖ + aₖ w` as the input ends of the associativity family and the recentred output end of
the input-exchange family are
(`exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart`): the
readings `uₖ ∘ Aₖ ∘ φ'_q` are then Floer half-cylinders of the same end data. In that case the
chain starts at the end orbit of any limit `g` of the readings themselves far out along the end,
and the chain found along a subsequence `φ` persists along `φ ∘ ψ` for every further subsequence
`ψ`, at the heights `σ i (ψ n)`, so that chains along several ends can be extracted one after the
other.

Both are the multi-level breaking limit of Floer half-cylinders
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi`)
applied to the readings of the ends, which solve the Floer equation of the end data beyond a fixed
height with energy at most that of the solutions (in the same namespace,
`contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart` and
`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`).
The constants `δ`, `ℓ` and `κ` depend only on the end data, not on the solutions, their
perturbations or the height `T₀`.

When moreover every end structure `J_q(t)` is a smooth almost complex structure, the chain along
an end read through affine maps carries a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) at
every bubbling point of every level, of the mass lost there, for the structure frozen at that
point, and persists with its masses and trees along every further subsequence
(`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul`). This is
the multi-level breaking limit of Floer half-cylinders with bubble trees, in the same namespace
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi`), applied to the same
readings; it serves the ends which move with the solutions, such as the free ends of plumbed
four-punctured spheres. The assembly of the three ends with the limit on `S` is not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

/-- **Floer solutions on the pair of pants converge to a chain of levels along an end.** Let `ω`
be a nondegenerate two-form on a closed manifold `M`, let `H_q` be `C⁴` and of period one for the
end `q` of `S = ℂ ∖ {0, 1}`, with every one-periodic orbit of the end Hamiltonian `H'_q` of the
positive end chart `φ'_q` nondegenerate, and let `J_q(t)` be structures on the tangent spaces of
`M`, of period one, tamed by `ω` and `C³` in the charts of `M`. Let `e : M → F` be an injective
`C¹` map with injective differential into a finite-dimensional normed space. Then there are
`δ > 0`, `ℓ > 0` and `κ > 0` with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of perturbations `Kₖ` for structures
`Jₖ`, which beyond the height `T₀` of the end `q` are `H_q(t) dt` and `J_q(t)` in `φ'_q`, with
energy over `S` at most `E₀ ≥ 0`, and let every `e(uₖ(φ'_q(s, 0)))` converge to `e(x₁(0))` as
`s → ∞`, for a one-periodic orbit `x₁` of `H'_q`. Write `T₁ = max T₀ 2 + 1`. Then along a
subsequence `φ` there are heights `σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape along the end, `σ i n → ∞`,
  all of them above `T₁`;
* every window `(σ i n, σ i n + ℓ)` of `u_(φ n) ∘ φ'_q` carries energy at least `δ` for the datum
  `H'_q(t) dt`, and for some `D` every window `(s, s + ℓ)` with `s ≥ T₁ + D` and `s` more than `D`
  from every height carries energy less than `δ`;

and there are one-periodic orbits `γ 0, γ 1, …, γ m = x₁` of `H'_q`, finite sets `Z i` of the strip
`ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, writing
`G i` for the complement of the translates `Z i + (0, n)`:

* `v i` is `C³` and solves the Floer equation of `H'_q(t) dt` and `J_q(t)` on the whole plane;
* the translated ends `z ↦ u_(φ n)(φ'_q(z + (σ i n, 0)))` converge to `v i` on `G i`, locally
  uniformly after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of the limit on `S`: along every further subsequence `χ`, if
  `e(u_(φ (χ n))(φ'_q(s, 0)))` converges to `e(v(φ'_q(s, 0)))` for all large `s`, and
  `e(v(φ'_q(s, 0)))` converges to `e(x(0))` as `s → ∞` for a one-periodic orbit `x` of `H'_q`,
  then `γ 0 = x`.

With no heights, `γ 0 = x₁`. A level may be stationary, the energy concentrating at its height
having gone into bubbles at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_positiveEndChart (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (v i) ∧ (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
            γ 0 = x := by
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlevels⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi
      (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq hJqp
      he he_inj hde hJqt hnd
  replace hlevels := hlevels hδ le_rfl le_rfl
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ K J u E₀ hKH hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- The readings are Floer half-cylinders of the end data beyond `max T₀ 2 + 1`, smooth for
  -- `s > 0`, with energy at most `E₀` there.
  have hk (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart hω (hKH k) hH
    (hHs.of_le (by norm_num)) hJqt (hJe k) (hu k) (hfl k) hE0 (hE k)
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hlev, hbase⟩ :=
    hlevels (u := fun k ↦ u k ∘ positiveEndChart q) (by positivity) (fun k ↦ (hk k).1)
      (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2.1)
      (fun k ↦ (hk k).2.2.2.2) hx₁ hux₁
  -- The limit `v` on `S`, read in the end chart, is a limit on the half-cylinder.
  exact ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hlev,
    fun χ hχ v' hv' x hx hv'x ↦ hbase hχ (g := v' ∘ positiveEndChart q) hv' hx hv'x⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **The chain along an end starts at the end orbit of the limit on `S`.** Let solutions `uₙ`
converge pointwise to `v` on `S` off a finite set `Z`, and let the loops of `v` in the end chart
`φ_q` converge to a one-periodic orbit `y` of `H_q`, pointwise in `M` and uniformly after applying a
continuous `e`. Let `γ₀` be equal to every one-periodic orbit `x` of `H'_q` that is the end orbit
of a limit `g` of the `uₙ` at the points `φ'_q(s, 0)` far out along the end, measured through `e`,
as the first orbit of the chain of levels along `q` is. Then the loops `t ↦ v(φ'_q(s, t))` converge
to `γ₀`, pointwise in `M` and uniformly after applying `e`. -/
theorem tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq
    (he : Continuous e) (q : Puncture) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    {y : ℝ → M} (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1)
    (hyu : TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop)
    (hyp : ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
      ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
      Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) → γ₀ = x) :
    TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ₀ t)) := by
  -- The loops of `v` in the positive end chart converge to an orbit `x` of `H'_q`, which is `γ₀`.
  obtain ⟨x, hx, hux, hvu, hvp⟩ :=
    exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart he q hpt hy hyu hyp
  obtain rfl := hbase hux hx ((he.tendsto _).comp (hvp 0))
  exact ⟨hvu, hvp⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **The chain along the output end starts at the end orbit of the limit, run backwards.** Let
maps `uₙ` converge to `v` pointwise on a set `D` off a finite set `Z`, and let the points
`φ_∞(-s, t)` far out on the output end lie in `D`. Let the loops `t ↦ v(φ_∞(-s, t))` converge to
some one-periodic orbit `y` of `Hout`, pointwise in `M` and uniformly after applying a continuous
`e`. Let `γ₀` be equal to every one-periodic orbit of `-Hout(-t)` that is the end orbit of a limit
`g` of the `uₙ` at the points `φ_∞(-s, 0)`, measured through `e`, as the first orbit of the chain of
levels along the output end is. Then the loops `t ↦ v(φ_∞(-s, -t))` converge to `γ₀`, which is
`t ↦ y(-t)`. -/
theorem tendstoUniformly_and_tendsto_endChart_inf_of_forall_eq (he : Continuous e)
    {Hout : ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} (hpt : ∀ z ∈ D \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    {b : ℝ} (hD : ∀ s t, b < s → endChart .inf (-s, t) ∈ D)
    (hend : ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart .inf (-s, t))) atTop (𝓝 (y t)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart .inf (-(s, 0))))) atTop
        (𝓝 (e (g (s, 0))))) →
      ∀ ⦃x : ℝ → M⦄,
      x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
      Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ₀ = x) :
    TendstoUniformly (fun s t ↦ e (v (endChart .inf (-(s, t))))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart .inf (-(s, t)))) atTop (𝓝 (γ₀ t)) := by
  obtain ⟨y, hy, hyu, hyp⟩ := hend
  -- Run backwards, `y` is an orbit of `-Hout(-t)`.
  have hyr : (fun t ↦ y (-t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 :=
    (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω fun t y ↦ -Hout (-t) y).2
      (by simpa only [neg_neg] using hy)
  -- Far out along the output end, the points lie in `D` and off `Z`, where the `uₙ` converge to
  -- `v`.
  obtain ⟨a, ha, U, -, hUZ, -, hU⟩ := exists_isOpen_subset_sdiff_forall_lt inf Z b
  obtain rfl : γ₀ = fun t ↦ y (-t) := by
    refine hbase (g := fun ζ ↦ v (endChart .inf (-ζ))) ?_ hyr ?_
    · filter_upwards [eventually_gt_atTop a] with s hs
      have hsZ := (hUZ (hU (s, 0) hs)).2
      rw [positiveEndChart_inf] at hsZ
      rw [Prod.neg_mk]
      exact (he.tendsto _).comp (hpt _ ⟨hD s _ (by linarith), hsZ⟩)
    · simpa only [Prod.neg_mk, neg_zero, Function.comp_def] using (he.tendsto _).comp (hyp 0)
  exact ⟨by simpa only [Prod.neg_mk, Function.comp_def] using hyu.comp fun t : ℝ ↦ -t,
    fun t ↦ by simpa only [Prod.neg_mk] using hyp (-t)⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **Structures read along a loop.** Let `J_p(z, x)` be structures on the tangent spaces of `M`,
over parameters `p ∈ C` and points `z ∈ D`, which are `Cⁿ` in the charts of `M` jointly in `(p, z)`
on a set `W ⊇ C × D` and tamed by `ω` over `D`. If the structures `J_q(t)` are those of `J_{p₁}`,
for a `p₁ ∈ C`, along a `Cⁿ` loop `c` of period one in `D`, then they are `Cⁿ` in the charts of `M`,
tamed by `ω`, and of period one. The end structures of the pair-of-pants and capping families are
those along one circle of their end, as the chains of levels along the ends require. -/
theorem contDiffOn_and_tames_and_periodic_of_comp (hω : ω.IsNondegenerate) {n : WithTop ℕ∞}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hCW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {p₁ : P} (hp₁ : p₁ ∈ C) {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ n c) (hcD : ∀ t, c t ∈ D)
    (hc₁ : Periodic c 1) (hJc : ∀ t x, J p₁ (c t) x = Jq t x) :
    (∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) ∧ Periodic Jq 1 := by
  refine ⟨fun α ↦ ?_, fun t x ↦ hJc t x ▸ hJt p₁ hp₁ _ (hcD t) x,
    fun t ↦ funext fun x ↦ by rw [← hJc, ← hJc, hc₁]⟩
  -- Read along the loop, the structures are a family over the points of `ℝ × ℝ`, constant in the
  -- first coordinate, whose slice at `0` is `J_q`.
  have hJS := contDiffOn_almostComplexInChartAt_of_contDiff_comp (fun α' ↦
    contDiffOn_almostComplexInChartAt_of_uncurry (p := p₁) (hJ α')
      (S := D ×ˢ (extChartAt I α').target) fun w hw ↦ ⟨hCW ⟨hp₁, hw.1⟩, hw.2⟩) hc hcD hJc α
  exact contDiffOn_almostComplexInChartAt_of_uncurry (J := fun (_ : ℝ) ↦ Jq) (p := 0) hJS
    fun w hw ↦ ⟨mem_univ _, hw.2⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **The end structures of the pair of pants.** Let `J` be structures on the tangent spaces of `M`
over the pair of pants `S`, smooth in the charts of `M` and tamed by `ω`, and equal beyond the
height `T₀` on every end `q`, in the positive end chart, to `J_q(t)`. Then the end structures
`J_q(t)` are smooth in the charts of `M`, tamed by `ω` and of period one, since they are the
structures of `J` along a circle far out on the end `q`. -/
theorem contDiffOn_and_tames_and_periodic_of_positiveEndChart (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) :
    (∀ q α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target)) ∧
    (∀ q t x, (hω.symplecticFormAt x).Tames (Jq q t x)) ∧ ∀ q, Periodic (Jq q) 1 := by
  have key (q : Puncture) := hω.contDiffOn_and_tames_and_periodic_of_comp
    (J := fun _ : ℝ ↦ J) (C := {0}) (W := univ ×ˢ thricePuncturedSphereReal) (Jq := Jq q)
    (prod_mono_left (subset_univ _))
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ hw ↦ ⟨hw.1.2, hw.2⟩)
    (fun _ _ ↦ hJt) (mem_singleton 0)
    ((contDiff_positiveEndChart q _).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ positiveEndChart_mem_thricePuncturedSphereReal
      (z := (max T₀ 1, t)) (lt_max_of_lt_right one_pos))
    (positiveEndChart_add_one q _) fun t x ↦ hJe q _ t x (le_max_left _ _)
  exact ⟨fun q ↦ (key q).1, fun q ↦ (key q).2.1, fun q ↦ (key q).2.2⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### Ends read through affine maps

The chain of levels along an end read through an affine map, from the readings of solutions
along such ends
(`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), without and with bubble trees at the bubbling points of
its levels. -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer
open TauCeti.Complex (realChart)

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

/-- **Floer solutions converge to a chain of levels along an end read through affine maps.**
Under the hypotheses of `exists_pos_forall_exists_strictMono_levels_positiveEndChart` on the end
data, there are `δ > 0`, `ℓ > 0` and `κ > 0` with the following property. Let
`Aₖ(w) = cₖ + aₖ w`, `aₖ ≠ 0`, be affine maps of `ℂ`, and `Kₖ` data such that
`w ↦ Kₖ(Aₖ w) ∘ (aₖ ·)` is `H_q(t) dt` beyond the height `T` of the end `q`. Let `Uₖ` be open sets,
`Uₖ` containing the image under `Aₖ` of the part `s > T` of the positive end chart `φ'_q`, and let
`uₖ` be smooth maps on `Uₖ` solving the Floer equation of `Kₖ` there for structures `Jₖ`, which
beyond `T` are the end structures `J_q(t)` in the chart `Aₖ ∘ φ'_q`, with energy over `Uₖ` at most
`E₀ ≥ 0`. Let every `e(uₖ(Aₖ(φ'_q(s, 0))))` converge to `e(x₁(0))` as `s → ∞`, for a one-periodic
orbit `x₁` of `H'_q`. Then there is a subsequence `φ` such that along `φ ∘ ψ`, for every further
subsequence `ψ`, there are heights `σ i n`, `i < m`, all above `T + 1`, escaping along the end and
drifting apart, such that every window `(σ i n, σ i n + ℓ)` of the readings
`u_(φ (ψ n)) ∘ A_(φ (ψ n)) ∘ φ'_q` carries energy at least `δ` for the datum `H'_q(t) dt` and,
for some `D`, every window `(s, s + ℓ)` with `s ≥ T + 1 + D` and `s` more than `D` from every
height carries energy less than `δ`. There are moreover one-periodic orbits
`γ 0, γ 1, …, γ m = x₁` of `H'_q`, finite sets `Z i` of the strip with `#(Z i) * κ ≤ E₀`, and levels
`v i`, `C³` Floer cylinders of `H'_q(t) dt` and `J_q(t)` on the whole plane of energy at most
`E₀`, running from `γ i` to `γ (i + 1)`, to which the translated readings
`z ↦ u_(φ (ψ n))(A_(φ (ψ n))(φ'_q(z + (σ i n, 0))))` converge off the translates of `Z i`, locally
uniformly after applying `e`. The chain starts at the end orbit of the limit of the readings: along
every further subsequence `χ`, if the readings converge at `t = 0`, far out along the end, to a map
`g` whose loops at `t = 0` converge to a one-periodic orbit `x` of `H'_q` as `s → ∞`, measured
through `e`, then `γ 0 = x`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
    (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T : ℝ⦄ ⦃c a : ℕ → ℂ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄
      ⦃U : ℕ → Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, a k ≠ 0) →
      (∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
        (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
          H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T ≤ s →
        J k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t))) x = Jq t x) →
      (∀ k, IsOpen (U k)) →
      (∀ k ζ, T < ζ.1 → realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (U k)) →
      (∀ k, ∀ z ∈ U k,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U k, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart (fun w ↦ c k + a k * w)
        (positiveEndChart q (s, 0))))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, T + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2)
            ((u (φ (ψ n)) ∘ realChart fun w ↦ c (φ (ψ n)) + a (φ (ψ n)) * w) ∘
              positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, T + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2)
              ((u (φ (ψ n)) ∘ realChart fun w ↦ c (φ (ψ n)) + a (φ (ψ n)) * w) ∘
                positiveEndChart q) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (v i) ∧ (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (fun w ↦ c (φ (ψ n)) + a (φ (ψ n)) * w)
                (positiveEndChart q (z + (σ i n, 0))))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n)))
              (realChart (fun w ↦ c (φ (ψ (χ n))) + a (φ (ψ (χ n))) * w)
                (positiveEndChart q (s, 0))))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlevels⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi
      (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq hJqp
      he he_inj hde hJqt hnd
  replace hlevels := hlevels hδ le_rfl le_rfl
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T c a K U u J E₀ ha hKH hJe hU hUq hu hfl hE0 hE x₁ hx₁ hux₁ ↦
    ?_⟩
  -- The readings through `Aₖ ∘ φ'_q` are Floer half-cylinders of the end data beyond `T + 1`,
  -- smooth for `s > T`, with energy at most `E₀` there.
  have hk (k : ℕ) :=
    hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart (ha k) (hKH k)
      hH (hHs.of_le (by norm_num)) (hU k) (hUq k) (n := (⊤ : ℕ∞)) (by simp) (hu k) (hJe k) hJqt
      (hfl k) hE0 (hE k) (lt_add_one T)
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hlev, hbase⟩ :=
    hlevels (u := fun k ↦ (u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q)
      (lt_add_one T) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1)
      (fun k ↦ (hk k).2.2.2.1) (fun k ↦ (hk k).2.2.2.2) hx₁ hux₁
  -- The chain persists along every further subsequence `ψ`, at the heights `σ i (ψ n)`.
  refine ⟨φ, hφ, fun ψ hψ ↦ ⟨m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, fun i ↦ (htop i).comp hψ.tendsto_atTop,
    fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n), hlight.imp fun D hD n s ↦ hD (ψ n) s,
    γ, Z, v, hγm, hγ, fun i ↦ ?_, fun χ hχ g hg x hx hgx ↦ hbase (hψ.comp hχ) hg hx hgx⟩⟩
  obtain ⟨hZ, hcard, hv, hper, hconv, hfloer, hint, hle, hbot, hbot', htop, htop'⟩ := hlev i
  exact ⟨hZ, hcard, hv, hper, hconv.comp_tendsto hψ.tendsto_atTop, hfloer, hint, hle, hbot, hbot',
    htop, htop'⟩

/-- **Floer solutions converge to a chain of levels along an end read through affine maps, with a
bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart`, with
moreover every end structure `J_q(t)` a smooth almost complex structure, there are `δ > 0`, `ℓ > 0`
and `κ > 0` such that the chain of levels of that theorem, found along a subsequence `φ` and
persisting along `φ ∘ ψ` for every further subsequence `ψ`, carries masses `μ i` at the bubbling
points of its levels: writing `Z i` for the bubbling points of the level `v i` and
`wₙ(z) = u_(φ (ψ n))(A_(φ (ψ n))(φ'_q(z + (σ i n, 0))))` for the translated readings,

* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of `wₙ` over
  `B_ε(z)` converge to `μ i z` plus the energy of `v i` over the disc, and
  `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along `wₙ`, for the smooth
  structure `J_q(t)` frozen at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`).
-/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul
    (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (hJq₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T : ℝ⦄ ⦃c a : ℕ → ℂ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄
      ⦃U : ℕ → Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, a k ≠ 0) →
      (∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
        (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
          H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T ≤ s →
        J k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t))) x = Jq t x) →
      (∀ k, IsOpen (U k)) →
      (∀ k ζ, T < ζ.1 → realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (U k)) →
      (∀ k, ∀ z ∈ U k,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U k, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart (fun w ↦ c k + a k * w)
        (positiveEndChart q (s, 0))))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, T + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2)
            ((u (φ (ψ n)) ∘ realChart fun w ↦ c (φ (ψ n)) + a (φ (ψ n)) * w) ∘
              positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, T + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2)
              ((u (φ (ψ n)) ∘ realChart fun w ↦ c (φ (ψ n)) + a (φ (ψ n)) * w) ∘
                positiveEndChart q) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (v i) ∧ (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (fun w ↦ c (φ (ψ n)) + a (φ (ψ n)) * w)
                (positiveEndChart q (z + (σ i n, 0))))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (fun w ↦ u (φ (ψ n)) (realChart (fun w ↦ c (φ (ψ n)) + a (φ (ψ n)) * w)
                    (positiveEndChart q (w + (σ i n, 0))))) y) atTop
              (𝓝 (μ i z + ∫ y in Metric.ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, Jq z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ positiveEndHamiltonian H q w.2)
                J₀ e η (fun n w ↦ u (φ (ψ n)) (realChart
                  (fun w ↦ c (φ (ψ n)) + a (φ (ψ n)) * w) (positiveEndChart q (w + (σ i n, 0)))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n)))
              (realChart (fun w ↦ c (φ (ψ (χ n))) + a (φ (ψ (χ n))) * w)
                (positiveEndChart q (s, 0))))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlevels⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi
      (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq hJqp
      hJq₀ he he_inj hde hJqt hnd
  replace hlevels := hlevels hδ le_rfl le_rfl
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T c a K U u J E₀ ha hKH hJe hU hUq hu hfl hE0 hE x₁ hx₁ hux₁ ↦
    ?_⟩
  -- The readings through `Aₖ ∘ φ'_q` are Floer half-cylinders of the end data beyond `T + 1`,
  -- smooth for `s > T`, with energy at most `E₀` there.
  have hk (k : ℕ) :=
    hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart (ha k) (hKH k)
      hH (hHs.of_le (by norm_num)) (hU k) (hUq k) (n := (⊤ : ℕ∞)) (by simp) (hu k) (hJe k) hJqt
      (hfl k) hE0 (hE k) (lt_add_one T)
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, μ, hγm, hγ, hlev, hbase⟩ :=
    hlevels (u := fun k ↦ (u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q)
      (lt_add_one T) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1)
      (fun k ↦ (hk k).2.2.2.1) (fun k ↦ (hk k).2.2.2.2) hx₁ hux₁
  -- The chain, its masses and its trees persist along every further subsequence `ψ`, at the
  -- heights `σ i (ψ n)`.
  refine ⟨φ, hφ, fun ψ hψ ↦ ⟨m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, fun i ↦ (htop i).comp hψ.tendsto_atTop,
    fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n), hlight.imp fun D hD n s ↦ hD (ψ n) s,
    γ, Z, v, μ, hγm, hγ, fun i ↦ ?_, fun χ hχ g hg x hx hgx ↦ hbase (hψ.comp hχ) hg hx hgx⟩⟩
  obtain ⟨hZ, hcard, hv, hper, hconv, hfloer, hint, hκμ, hμ, hμE, htree, hbot, hbot', htop,
    htop'⟩ := hlev i
  exact ⟨hZ, hcard, hv, hper, hconv.comp_tendsto hψ.tendsto_atTop, hfloer, hint, hκμ,
    fun z hz ↦ (hμ z hz).mono fun _ h ↦ h.comp hψ.tendsto_atTop, hμE,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, hT⟩ ↦ ⟨hJz, η, hη, hT.comp_strictMono hψ⟩,
    hbot, hbot', htop, htop'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
