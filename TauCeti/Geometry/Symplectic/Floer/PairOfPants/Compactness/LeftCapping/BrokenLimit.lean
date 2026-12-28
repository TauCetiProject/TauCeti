/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Bubble.Tree
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.LimitOrbit
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Solutions of the left capping family converge to a broken configuration

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input end at `0` of the pair of pants gives a cylinder whose counts compare with
continuation maps. The comparison runs along the input-exchange family capped at `0`: the data
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `0 ≤ c ≤ 1`, at a fixed neck length
`L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, whose two ends are the input end at `1` and the
output end at `∞` recentred at `c`.

Let `uₖ` be solutions of the family in a closed manifold `M`, for parameters `cₖ` in a compact
window `C ⊆ [0, 1]`, of bounded topological energy, which all converge along the input end to the
same orbit `x₁` of `H_1` and along the recentred output end to the same orbit `x_∞` of `H_∞`. This
file assembles their broken limit
(`exists_pos_forall_exists_strictMono_levels_and_tendsto_cappedExchange`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`): along one subsequence,

* the parameters converge to some `c₀ ∈ C`, and the solutions converge, off a finite set `Z` of
  bubbling points of `S₁`, to a solution `v` of the limit datum `K_{c₀}` on all of `S₁`: the limit
  found off `Z`
  (`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_cappedExchange_ne_one`)
  extends across `Z` by the removal of singularities
  (`exists_contMDiffOn_limit_of_finite_energy_of_finite`);
* along each of the two ends they converge to a chain of Floer cylinders of the end data, ending
  at the orbit of the solutions at that end
  (`exists_pos_forall_exists_strictMono_forall_levels_cappedExchange`);
* each chain starts at the end orbit of `v`: the loops of `v` along the input end, and along the
  output end recentred at the limit parameter `c₀`, converge to the first orbit of the chain.

**The chains start at the end orbits of the limit.** The chain theorem says that the first orbit
of a chain is the end orbit of every limit of the solutions along the end. Far out on the input end
the points `φ_1(s, 0)` avoid the finite set `Z`, so the solutions converge to `v` there. On the
output end the points `φ_∞(-s, 0) + (cₖ, 0)` move with the parameters `cₖ`. They converge to the
point `φ_∞(-s, 0) + (c₀, 0)` of `S₁ \ Z`, and the solutions converge to `v` locally uniformly on
`S₁ \ Z`, after applying `e`, so the solutions at the moving points converge to the value of `v`
at the limit point (`TauCeti.Floer.eventually_tendsto_endChart_inf_add`). The chain along the
output end is read in the positive end chart `ζ ↦ φ_∞(-ζ) + (cₖ, 0)`, whose end Hamiltonian is the
reversed Hamiltonian `-H_∞(-t)`, so its orbits are the orbits of `H_∞` run backwards
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`): the chain ends
at `t ↦ x_∞(-t)` and starts at `t ↦ y_∞(-t)`, for the orbit `y_∞` of `v` at the output end.

**Energy.** The chain theorem asks for a bound on the energy of the solutions over `S₁`. The
topological energy bound `A` gives the energy bound `A + (B_0 + (B_0 + B_1 + B_∞))` over `S₁`
(`IsNondegenerate.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le`, in the namespace
`TauCeti.SmoothTwoForm`), since `S₁` lies in `S = ℂ ∖ {0, 1}` up to the point `0`. The same bound
controls the number of bubbling points
(`IsNondegenerate.card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le`).

**Bubble trees.** When every frozen structure `J_c(z, ·)` is a smooth almost complex structure, a
variant gives, along one subsequence of its own, the same conclusions with the lower bound on the
energy of small discs about the bubbling points of `S₁` replaced by the masses of those points,
together with a bubble tree at each of them, and with a mass and a bubble tree at every bubbling
point of every level along the two ends
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedExchange`, in the same
namespace). The end structures are then smooth almost complex structures too, being frozen
structures of the family far out on the ends, so the chains of levels with their trees
(`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_cappedExchange`) apply. It
extracts its limit on `S₁` from the compactness theorem with bubble trees
`exists_pos_forall_exists_isBubbleTree_off_finset_cappedExchange_ne_one`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Bubble.Tree`, whose
rescalings read the data at parameters near the limit parameter, so there the structures are
assumed tamed on the whole open set `W` off the puncture `1`. The end orbits of that limit come
from its convergence along both whole ends
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_one_and_inf_add_atTop_cappedExchange`,
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.LimitOrbit`). Both
theorems extract the chains of levels first, which then hold along every further subsequence whose
solutions converge on `S₁`.

The energy carried by the necks between `v` and its levels, and inside the bubble trees, and the
long-neck end `L → ∞` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 and the proof of Theorem 5.3.1, on the bubble
  tree.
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
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {L : ℝ} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- A smooth solution on the capped domain `S₁ = ℂ ∖ {1}` of the member `c ∈ [0, 1]` of the left
capping family, with end loops converging along the input end and along the output end recentred
at `c`, integrable area density over `S` and topological energy at most `A`, has energy over `S₁`
at most `E₀ = A + (B_0 + (B_0 + B_1 + B_∞))`, as a lower integral, and `E₀ ≥ 0`. The bound over `S`
is `IsNondegenerate.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le`, read as a lower
integral by `floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le`, and `S₁` lies in `S` up to the
null set `{0}`. -/
private theorem nonneg_and_lintegral_floerEnergyDensity_le_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | equivRealProdCLM.symm z ≠ 1})
    {x₁ xinf : ℝ → M} (hx₁ : ∀ t, Tendsto (fun s ↦ u (endChart one (s, t))) atTop (𝓝 (x₁ t)))
    (hxinf : ∀ t, Tendsto (fun s ↦ u (endChart inf (-s, t) + (c, 0))) atTop (𝓝 (xinf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hfloer : ∀ z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {A : ℝ}
    (htop : (∫ z in thricePuncturedSphereReal,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in (0 : ℝ)..1, H one t (x₁ t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf t)) ≤ A) :
    0 ≤ A + (B zero + ∑ q, B q) ∧
      ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal (A + (B zero + ∑ q, B q)) := by
  have hSS₁ : thricePuncturedSphereReal ⊆ {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} :=
    fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).2
  -- The end loops in the form of the energy theorems.
  have hx₁' (t : ℝ) : Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ t)) := by
    simpa only [endChart_mk] using hx₁ t
  have hxinf' := Floer.tendsto_ofReal_add_cylindricalEndLift_inf hxinf
  have hu' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal :=
    (hu.of_le (by norm_num)).mono hSS₁
  have hint := hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation_of_tendsto_endLoop
    hH hHs hB hL hc₀ hc₁ hu' hx₁' hxinf' hA (J := fun z ↦ J z (u z))
    (fun z hz ↦ hJ z (hSS₁ hz) _) fun z hz ↦ hfloer z (hSS₁ hz)
  have hE := hω.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le hH hHs hB hL hc₀ hc₁
    hu' hx₁' hxinf' hint hA (J := fun z ↦ J z (u z)) (fun z hz ↦ hJ z (hSS₁ hz) _)
    (fun z hz ↦ hfloer z (hSS₁ hz)) htop thricePuncturedSphereReal
  obtain ⟨-, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω
    isOpen_thricePuncturedSphereReal.measurableSet (K := fun _ ↦ cappedExchangePerturbation H L c)
    (J := fun _ ↦ J) (u := fun _ ↦ u) (fun _ z hz ↦ hJ z (hSS₁ hz))
    (fun _ z hz ↦ hfloer z (hSS₁ hz)) (fun _ ↦ hint) fun _ ↦ hE
  -- `S₁` lies in `S` up to the null set `{0}`.
  have hS₁S : {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} ≤ᵐ[volume] thricePuncturedSphereReal := by
    filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz _ using hz
  exact ⟨hE0, (lintegral_mono_set' hS₁S).trans (hEl 0)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If maps `uₙ` converge pointwise to `v` on `S₁ \ Z` for a finite set `Z`, then, far out on the
input end at `1`, the values `e(uₙ(φ_1(s, 0)))` converge to `e(v(φ_1(s, 0)))`: these points lie in
`S₁ \ Z`. -/
private theorem eventually_tendsto_endChart_one {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} (he : Continuous e)
    (hpt : ∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart one (s, 0)))) atTop
      (𝓝 (e (v (endChart one (s, 0))))) := by
  refine (eventually_tendsto_positiveEndChart (fun z hz ↦
    hpt z ⟨(mem_thricePuncturedSphereReal_iff.1 hz.1).2, hz.2⟩) one).mono fun s hs ↦ ?_
  rw [← positiveEndChart_of_endSign_eq_one endSign_one]
  exact (he.tendsto _).comp (hs 0)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If maps `uₙ` converge to `v` on `S₁ \ Z`, for a finite set `Z`, locally uniformly after
applying `e`, with `v` continuous there, and parameters `cₙ` converge to `c₀ ∈ [0, 1]`, then, far
out on the output end, the values `e(uₙ(φ_∞(-s, 0) + (cₙ, 0)))` at points of the output end
recentred at the moving parameters converge to `e(v(φ_∞(-s, 0) + (c₀, 0)))`. -/
private theorem eventually_tendsto_endChart_inf_add_ne_one {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} {c : ℕ → ℝ} {c₀ : ℝ} (hc₀ : c₀ ∈ Icc 0 1)
    (hc : Tendsto c atTop (𝓝 c₀)) (he : Continuous e)
    (hv : ContinuousOn v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z)) :
    ∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart inf (-(s, 0)) + (c n, 0)))) atTop
      (𝓝 (e (v (endChart inf (-(s, 0)) + (c₀, 0))))) := by
  have hU : IsOpen ({z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} \ ↑Z) :=
    (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const).sdiff
      Z.finite_toSet.isClosed
  -- Far out on the output end recentred at `c₀`, the points lie in `S₁ \ Z`.
  obtain ⟨a, ha0, U, -, hUZ, -, hUa⟩ :=
    exists_isOpen_subset_sdiff_forall_lt inf (Z.image fun z ↦ z - (c₀, 0)) 0
  -- The points move with the parameters, and the convergence is locally uniform near their limit.
  refine Floer.eventually_tendsto_endChart_inf_add hU hconv (he.comp_continuousOn hv) hc ?_
  filter_upwards [eventually_gt_atTop a] with s hs
  have hz := hUZ (hUa (s, 0) hs)
  have h := equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀.1 hc₀.2 (ζ := (s, 0))
    (ha0.trans_lt hs)
  rw [positiveEndChart_inf] at hz h
  rw [Prod.neg_mk]
  exact ⟨h, fun hmem ↦ hz.2 (Finset.mem_coe.2 (Finset.mem_image.2
    ⟨_, hmem, add_sub_cancel_right _ _⟩))⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **The chain along the input end starts at the end orbit of the limit.** Let maps `uₙ` converge
pointwise to `v` on `S₁ \ Z`, for a finite set `Z`, and let the loops `t ↦ v(φ_1(s, t))` converge
to a one-periodic orbit `y₁` of `H_1`, pointwise in `M` and uniformly after applying `e`. Let `γ₀`
be equal to every one-periodic orbit of `H_1` that is the end orbit of a limit `g` of the `uₙ` at
the points `φ_1(s, 0)`, measured through `e`, as the first orbit of the chain of levels along the
input end is. Then the loops of `v` along the input end converge to `γ₀`. -/
private theorem tendstoUniformly_and_tendsto_endChart_one_of_forall_eq {u : ℕ → ℝ × ℝ → M}
    {v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} (he : Continuous e)
    (hpt : ∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    {y₁ : ℝ → M} (hy₁ : y₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1)
    (hy₁u : TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ y₁) atTop)
    (hy₁p : ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (y₁ t)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart one (s, 0)))) atTop
        (𝓝 (e (g (s, 0))))) →
      ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
      Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ₀ = y) :
    TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (γ₀ t)) := by
  obtain rfl : γ₀ = y₁ := hbase (g := fun ζ ↦ v (endChart one ζ))
    (eventually_tendsto_endChart_one he hpt) hy₁ ((he.tendsto _).comp (hy₁p 0))
  exact ⟨hy₁u, hy₁p⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **The chain along the output end starts at the end orbit of the limit, run backwards.** Let
parameters `cₙ` converge to `c₀ ∈ [0, 1]`, and let maps `uₙ` converge to `v` on `S₁ \ Z`, for a
finite set `Z`, locally uniformly after applying `e`, with `v` continuous there. Let the loops
`t ↦ v(φ_∞(-s, t) + (c₀, 0))` of the output end recentred at `c₀` converge to a one-periodic orbit
`y_∞` of `H_∞`, pointwise in `M` and uniformly after applying `e`. Let `γ₀` be equal to every
one-periodic orbit of `-H_∞(-t)` that is the end orbit of a limit `g` of the `uₙ` at the points
`φ_∞(-s, 0) + (cₙ, 0)`, measured through `e`, as the first orbit of the chain of levels along the
output end is. Then the loops `t ↦ v(φ_∞(-s, -t) + (c₀, 0))` converge to `γ₀`, which is
`t ↦ y_∞(-t)`. -/
private theorem tendstoUniformly_and_tendsto_endChart_inf_add_of_forall_eq {u : ℕ → ℝ × ℝ → M}
    {v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} {c : ℕ → ℝ} {c₀ : ℝ} (hc₀ : c₀ ∈ Icc 0 1)
    (hc : Tendsto c atTop (𝓝 c₀)) (he : Continuous e)
    (hv : ContinuousOn v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    {yinf : ℝ → M} (hyinf : yinf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1)
    (hyinfu : TendstoUniformly (fun s t ↦ e (v (endChart inf (-s, t) + (c₀, 0)))) (e ∘ yinf) atTop)
    (hyinfp : ∀ t, Tendsto (fun s ↦ v (endChart inf (-s, t) + (c₀, 0))) atTop (𝓝 (yinf t)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart inf (-(s, 0)) + (c n, 0)))) atTop
        (𝓝 (e (g (s, 0))))) →
      ∀ ⦃y : ℝ → M⦄,
      y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
      Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ₀ = y) :
    TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ₀ t)) := by
  -- The limit `v`, read along the recentred output end, is a limit of the `uₙ` there, and its end
  -- orbit `y_∞`, run backwards, is an orbit of `-H_∞(-t)`.
  have hγ0 : γ₀ = fun t ↦ yinf (-t) := hbase (g := fun ζ ↦ v (endChart inf (-ζ) + (c₀, 0)))
    (eventually_tendsto_endChart_inf_add_ne_one hc₀ hc he hv hconv)
    ((comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω (H inf)).1
      (by simpa using hyinf))
    (by simpa only [Prod.neg_mk, neg_zero, Function.comp_def] using (he.tendsto _).comp (hyinfp 0))
  refine ⟨?_, fun t ↦ ?_⟩
  · simpa only [hγ0, Prod.neg_mk, Function.comp_def] using hyinfu.comp fun t ↦ -t
  · simpa only [hγ0, Prod.neg_mk] using hyinfp (-t)

variable {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- The end structures `J_1(t)` and `J_∞(t)` of a family `J_c` of structures over a window
`C ⊆ [0, 1]` of parameters of the left capping family, equal beyond `T₀` to `J_1(t)` in the end
chart of the input end at `1` and to `J_∞(t)` in the chart of the output end recentred at `c`, are
smooth almost complex structures when the frozen structures `J_c(z, ·)`, `c ∈ C`, `z ∈ S₁`, are:
each is the structure of `J_{c₁}`, for any `c₁ ∈ C`, at a point far out on its end. -/
private theorem exists_smoothAlmostComplexStructure_eq_cappedExchange (hC₀₁ : C ⊆ Icc 0 1)
    (hJ₀ : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    {c₁ : ℝ} (hc₁ : c₁ ∈ C) (q : Puncture) (hq : q ≠ zero) (t : ℝ) :
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq q t x v = J₀ x v := by
  cases q
  · exact absurd rfl hq
  · -- A point `φ_1(s₀, t)` of the input end at `1` lies in `S₁`.
    obtain ⟨J₀, hJ₀'⟩ := hJ₀ c₁ hc₁ (endChart one (max T₀ 0, t))
      (mem_thricePuncturedSphereReal_iff.1
        (endChart_mem_thricePuncturedSphereReal_of_nonneg (by decide) (le_max_right T₀ 0) t)).2
    refine ⟨J₀, fun x v ↦ ?_⟩
    have h := hJe c₁ hc₁ one (by decide) _ t x (le_max_left T₀ 0)
    rw [endSign_one, one_mul] at h
    rw [← h]
    exact hJ₀' x v
  · -- A point `φ_∞(-s₀, t) + (c₁, 0)` far out on the recentred output end lies in `S₁`.
    have hz := equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one (hC₀₁ hc₁).1 (hC₀₁ hc₁).2
      (ζ := (max T₀ 1, -t)) (one_pos.trans_le (le_max_right T₀ 1))
    rw [positiveEndChart_inf, neg_neg] at hz
    obtain ⟨J₀, hJ₀'⟩ := hJ₀ c₁ hc₁ _ hz
    exact ⟨J₀, fun x v ↦ by rw [← hJe' c₁ hc₁ _ t x (le_max_left T₀ 1)]; exact hJ₀' x v⟩

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The hypotheses on the solutions of the chains of levels of the left capping family along both
ends, `exists_pos_forall_exists_strictMono_forall_levels_cappedExchange` and its counterpart with
bubble trees, for solutions `uₖ` at parameters `cₖ ∈ C`, with end loops converging to `x₁` along
the input end and to `x_∞` along the output end recentred at `cₖ`, and topological energy at most
`A`: the structures `J_{cₖ}` are `J_1(t)` beyond `T₀` in the end chart of the input end, the energy
over `S₁` is at most `E₀ = A + (B_0 + (B_0 + B_1 + B_∞))` with `E₀ ≥ 0`, the orbit `x_∞` run
backwards is an orbit of `-H_∞(-t)`, and the end loops at `t = 0` converge after applying `e`. -/
private theorem forall_eq_and_lintegral_le_and_tendsto_cappedExchange (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hC₀₁ : C ⊆ Icc 0 1)
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : Continuous e) {c : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {x₁ xinf : ℝ → M} {A : ℝ}
    (hcC : ∀ k, c k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hxinf : xinf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1)
    (hux₁ : ∀ k t, Tendsto (fun s ↦ u k (endChart one (s, t))) atTop (𝓝 (x₁ t)))
    (huxinf : ∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (xinf t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        (∫ t in (0 : ℝ)..1, H one t (x₁ t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf t)) ≤ A) :
    (∀ k s t x, T₀ ≤ s → J (c k) (endChart one (s, t)) x = Jq one t x) ∧
      0 ≤ A + (B zero + ∑ q, B q) ∧
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ ENNReal.ofReal (A + (B zero + ∑ q, B q))) ∧
      (fun t ↦ xinf (-t)) ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 ∧
      (∀ k, Tendsto (fun s ↦ e (u k (endChart one (s, 0)))) atTop (𝓝 (e (x₁ 0)))) ∧
      ∀ k, Tendsto (fun s ↦ e (u k (endChart inf (-(s, 0)) + (c k, 0)))) atTop
        (𝓝 (e (xinf (-0)))) := by
  -- The energy over `S₁` is at most `E₀ = A + (B_0 + (B_0 + B_1 + B_∞))`.
  have hE (k : ℕ) := nonneg_and_lintegral_floerEnergyDensity_le_cappedExchange hω hH hHs hB hL
    (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2 (hu k) (hux₁ k) (huxinf k) (harea k) (hJt _ (hcC k))
    (hfl k) (htop k)
  refine ⟨fun k s t x hs ↦ by
      simpa only [endSign_one, one_mul] using hJe _ (hcC k) one (by decide) s t x hs,
    (hE 0).1, fun k ↦ (hE k).2, ?_, fun k ↦ (he.tendsto _).comp (hux₁ k 0), fun k ↦ ?_⟩
  · -- The orbit of the output end in its positive chart is `x_∞` run backwards.
    exact (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω (H inf)
      (γ := fun t ↦ xinf (-t))).1 (by simpa using hxinf)
  · simpa only [Prod.neg_mk, neg_zero, Function.comp_def] using (he.tendsto _).comp (huxinf k 0)

/-- **The chains of levels along the two ends, for every limit on `S₁`.** Let `ω`, `H_q`, `K_c`,
`J_c`, `C`, `W`, `T₀`, `J_q` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_cappedExchange`, with the structures
`J_c(z, ·)` tamed by `ω` for `c ∈ C` and `z ∈ S₁`. There are constants `δ₁, ℓ₁, κ₁ > 0` for the
input end and `δ_∞, ℓ_∞, κ_∞ > 0` for the output end with the following property. For solutions
`uₖ` as in that theorem there is a subsequence `φ` such that, along every further subsequence
`φ ∘ ψ` whose parameters converge to some `c₀ ∈ C` and whose solutions converge on `S₁ \ Z`, for a
finite set `Z`, to a map `v` continuous there, locally uniformly after applying `e` and pointwise in
`M`, the chains of levels along the two ends of that theorem hold, each starting at the end orbit
of `v`: at the orbit `y₁` of `H_1` to which the loops of `v` along the input end converge, and at
the orbit `y_∞` of `H_∞`, run backwards, to which its loops along the output end recentred at `c₀`
converge. The broken limit of the family extracts the limit on `S₁` along `φ`. -/
private theorem exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hHs₄ : ∀ q, q ≠ zero → ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (y 0))
    (hndinf : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p)) :
    ∃ δ₁ > 0, ∃ ℓ₁ > 0, ∃ κ₁ > 0, ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
      xinf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1 →
      (∀ k t, Tendsto (fun s ↦ u k (endChart one (s, t))) atTop (𝓝 (x₁ t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (xinf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ ⦃c₀ : ℝ⦄, c₀ ∈ C →
        Tendsto (fun n ↦ c (φ (ψ n))) atTop (𝓝 c₀) → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄,
        ContinuousOn v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) →
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ (ψ n))) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) →
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ (ψ n)) z) atTop (𝓝 (v z))) →
        ∀ ⦃y₁ : ℝ → M⦄, y₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
        TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ y₁) atTop →
        (∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (y₁ t))) →
        ∀ ⦃yinf : ℝ → M⦄,
        yinf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1 →
        TendstoUniformly (fun s t ↦ e (v (endChart inf (-s, t) + (c₀, 0)))) (e ∘ yinf) atTop →
        (∀ t, Tendsto (fun s ↦ v (endChart inf (-s, t) + (c₀, 0))) atTop (𝓝 (yinf t))) →
        (∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ₁ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ₁) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
              (u (φ (ψ n)) ∘ endChart one) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ₁) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (u (φ (ψ n)) ∘ endChart one) z) < ENNReal.ofReal δ₁) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x₁ ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ₁ ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart one (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq one y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (w i) y ≤ A + (B zero + ∑ q, B q) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
              ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ xinf (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ' ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦
                  u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i) y ≤
                  A + (B zero + ∑ q, B q) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ 0 t)) := by
  -- Without parameters there are no solutions.
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos,
      fun c _ _ _ _ hcC ↦ absurd (hcC 0) (notMem_empty _)⟩
  -- The chains of levels along the two ends.
  have hJq := contDiffOn_and_tames_and_periodic_cappedExchange hω hC₀₁ hCW hJ hJt hJe hJe' hc₁
  obtain ⟨δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ', hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_cappedExchange (fun q _ ↦ hH q)
      hHs₄ (fun q hq ↦ (hJq q hq).2.1) (fun q hq ↦ (hJq q hq).2.2.1)
      (fun q hq ↦ (hJq q hq).2.2.2) he he_inj hde hnd hndinf
  refine ⟨δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ',
    fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hux₁ huxinf harea htop ↦ ?_⟩
  -- The energy over `S₁` is at most `E₀ = A + (B_0 + (B_0 + B_1 + B_∞))`.
  obtain ⟨hJe₁, hE0, hE, hxinf', hux₁', huxinf'⟩ :=
    forall_eq_and_lintegral_le_and_tendsto_cappedExchange hω hH hHs hB hL hC₀₁ hJt hJe
      he.continuous hcC hu hfl hxinf hux₁ huxinf harea htop
  -- The chains along both ends, along `φ` and all its further subsequences; the orbit of the
  -- output end in its positive chart is `x_∞` run backwards.
  obtain ⟨φ, hφ, hin, hout⟩ := hlev (T₀ := T₀) (L := fun _ ↦ L) (c := c) (u := u)
    (J := fun k ↦ J (c k)) (fun _ ↦ by linarith) (fun k ↦ (hC₀₁ (hcC k)).1)
    (fun k ↦ (hC₀₁ (hcC k)).2) hJe₁ (fun k ↦ hJe' _ (hcC k)) hu hfl hE0 hE hx₁ hxinf' hux₁'
    huxinf'
  refine ⟨φ, hφ, fun ψ hψ c₀ hc₀ hcψ Z v hv hconv hpt y₁ hy₁ hy₁u hy₁p yinf hyinf hyinfu hyinfp ↦
    ⟨?_, ?_⟩⟩
  · -- The chain along the input end starts at the end orbit `y₁` of `v`.
    obtain ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hin hψ
    exact ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_one_of_forall_eq he.continuous hpt hy₁ hy₁u hy₁p
        (hbase strictMono_id)⟩
  · -- The chain along the output end starts at the end orbit `y_∞` of `v`, run backwards.
    obtain ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hout hψ
    exact ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_inf_add_of_forall_eq (hC₀₁ hc₀) hcψ he.continuous hv
        hconv hyinf hyinfu hyinfp (hbase strictMono_id)⟩

/-- **The limit of the left capping family extends over its bubbling points and converges along each
end.** Let `J_c` be structures over a window `C ⊆ [0, 1]` as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_cappedExchange`, let `c₀ ∈ C`, and let the
structures `J_{c₀}` be uniformly tame with respect to `e` over compact parts of `S₁ = ℂ ∖ {1}`. Let
`v` be a `C¹` solution of the Floer equation of `K_{c₀}` and `J_{c₀}` off a finite set `Z ⊆ S₁`, of
integrable energy density, and the limit there of maps `u n`, with masses `m z` at the points of
`Z`, the limits of energies `g z ε` near `z`. Then the `u n` converge off `Z` to a `C³` solution
`v'` on all of `S₁`, of integrable energy density, with the same masses and the same energy bound,
whose loops along the input end, and along the output end recentred at `c₀`, converge to
one-periodic orbits of `H_1` and `H_∞`. -/
private theorem exists_contMDiffOn_limit_and_tendsto_cappedExchange (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ q, q ≠ zero → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hL : 4 < L) (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {c₀ : ℝ} (hc₀ : c₀ ∈ C) {S : Set (ℝ × ℝ)}
    (hS : S = {z | equivRealProdCLM.symm z ≠ 1}) {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKs : Ks = fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
    (hKt : Kt = fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
    (hJc₀ : ∀ D, IsCompact D → D ⊆ S → ∃ κ > 0, ∀ z ∈ D, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J c₀ z x w))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {u : ℕ → ℝ × ℝ → M} {g : ℝ × ℝ → ℝ → ℕ → ℝ}
    {m : ℝ × ℝ → ℝ} {E₀ : ℝ}
    (hZ : ↑Z ⊆ S) (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (S \ ↑Z))
    (hvfl : ∀ y ∈ S \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J c₀ y (v y)) (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (S \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop (S \ ↑Z))
    (hpt : ∀ z ∈ S \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (g z ε) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y)))
    (hmE : (∫ y in S \ ↑Z, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀) :
    ∃ v' : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v' S ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v') atTop (S \ ↑Z) ∧
      (∀ z ∈ S \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v' z))) ∧
      (∀ y ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J c₀ y (v' y)) (ω.perturbedMFDeriv Ks Kt v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt v') S ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (g z ε) atTop
        (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt v' y))) ∧
      (∫ y in S, ω.floerEnergyDensity Ks Kt v' y) + ∑ z ∈ Z, m z ≤ E₀ ∧
      (∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
        TendstoUniformly (fun s t ↦ e (v' (endChart one (s, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v' (endChart one (s, t))) atTop (𝓝 (y t))) ∧
      ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
        TendstoUniformly (fun s t ↦ e (v' (endChart inf (-s, t) + (c₀, 0)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v' (endChart inf (-s, t) + (c₀, 0))) atTop (𝓝 (y t)) := by
  subst hS hKs hKt
  have := T2Space.of_injective_continuous he_inj he.continuous
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry (p := c₀)
    (contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation (n := 3) hω hH hHs hL w
      α) (S := {z | equivRealProdCLM.symm z ≠ 1} ×ˢ (extChartAt I α).target)
    fun q h ↦ ⟨⟨trivial, h.1⟩, h.2⟩
  obtain ⟨v', -, hv', hconv', hpt', hv'fl, hint', hm', hmE'⟩ :=
    hω.exists_contMDiffOn_limit_of_finite_energy_of_finite (ℓ := 3) le_rfl
      (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const) (fun α ↦
        contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun q hq ↦ ⟨hCW ⟨hc₀, hq.1⟩, hq.2⟩)
      (hX 1) (hX Complex.I) (hJt c₀ hc₀) hZ hv hvfl hint hconv hpt hm hmE
  exact ⟨v', hv', hconv', hpt', hv'fl, hint', hm', hmE',
    exists_mem_periodicSolutions_tendstoUniformly_endChart_one_and_inf_add_atTop_cappedExchange
      (Z := Z) hω hH (fun q _ ↦ hHs q) hnd (by linarith) hC₀₁ hCW hJ hJt hJe hJe' he he_inj hde hc₀
      hJc₀ ((hv'.mono sdiff_subset).of_le (by norm_num)) (fun y hy ↦ hv'fl y hy.1)
      (hint'.mono_set sdiff_subset)⟩

/-- **Solutions of the left capping family converge to a broken configuration.** Let `ω` be a
nondegenerate two-form on a closed smooth manifold `M`, and let
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c` be the input-exchange family capped at `0`,
at a fixed neck length `L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, for parameters `c` in a compact
window `C ⊆ [0, 1]`. Let the structures `J_c(z, x)` on the tangent spaces of `M` satisfy the
hypotheses of
`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_cappedExchange_ne_one`: they
are `C³` in the charts of `M` jointly in `(c, z)` on an open `W ⊇ C × S₁`, tamed by `ω` on `S₁`,
uniformly with respect to `e` over compact parts of `S₁`, and beyond the height `T₀` they are
`J_q(t)` in the end charts `φ_q` of the ends `q = 0, 1` of the pair of pants (the end at `0` lies in
the capped part of `S₁`) and `J_∞(t)` in the chart `(s, t) ↦ φ_∞(-s, t) + (c, 0)` of the output end
recentred at `c`. Let the `H_q` be `C⁴`, of period one and bounded by `B_q`, with every one-periodic
orbit of `H_1`, of `H_∞` and of the reversed Hamiltonian `-H_∞(-t)` nondegenerate. Let `e : M → F`
be an injective `C¹` map with injective differential into a finite-dimensional normed space. Then
there are a threshold `δ > 0` and constants `δ₁, ℓ₁, κ₁ > 0` for the input end and
`δ_∞, ℓ_∞, κ_∞ > 0` for the output end with the following property.

Let `uₖ` be smooth solutions on `S₁` of the Floer equation of `K_{cₖ}` for `J_{cₖ}`, with `cₖ ∈ C`,
whose loops `t ↦ uₖ(φ_1(s, t))` along the input end converge pointwise to a one-periodic orbit `x₁`
of `H_1` and whose loops `t ↦ uₖ(φ_∞(-s, t) + (cₖ, 0))` along the recentred output end converge
pointwise to a one-periodic orbit `x_∞` of `H_∞`, with integrable area densities over
`S = ℂ ∖ {0, 1}` and topological energy at most `A`. Write `E₀ = A + (B_0 + (B_0 + B_1 + B_∞))`.
Then along a subsequence `φ`:

* the parameters converge to some `c₀ ∈ C`, and the solutions converge, locally uniformly after
  applying `e` and pointwise in `M`, on `S₁ \ Z` for a finite set `Z ⊆ S₁`, to a `C³` solution `v`
  of the Floer equation of `K_{c₀}` and `J_{c₀}` on all of `S₁`, of integrable energy density, with
  `#Z * δ ≤ E₀`, every disc about a point of `Z` eventually carrying energy at least `δ`;
* along the input end there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the
  end and drifting apart, with the window conditions of
  `exists_pos_forall_exists_strictMono_forall_levels_endChart_one_cappedExchange` for the constants
  `δ₁` and `ℓ₁`, and levels `w i`, `C³` Floer cylinders of `H_1(t) dt` and `J_1(t)` on the whole
  plane of energy at most `E₀`, to which the ends translated by the heights converge off finite sets
  `Z i` with `#(Z i) * κ₁ ≤ E₀`. The levels run between orbits `γ 0, …, γ m = x₁` of `H_1`, and the
  loops `t ↦ v(φ_1(s, t))` converge to `γ 0` as `s → ∞`;
* along the output end, read in the chart `ζ ↦ φ_∞(-ζ) + (c_{φ n}, 0)`, the same holds with the
  constants `δ_∞`, `ℓ_∞`, `κ_∞` for the data `-H_∞(-t) dt` and `J_∞(-t)`: the levels run between
  orbits `γ 0, …, γ m = (t ↦ x_∞(-t))` of `-H_∞(-t)`, and the loops `t ↦ v(φ_∞(-s, -t) + (c₀, 0))`
  converge to `γ 0` as `s → ∞`.

The loops of `v` converge pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ q, q ≠ zero → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hndinf : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hW : IsOpen W)
    (hC : IsCompact C) (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ c ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p)) :
    ∃ δ > 0, ∃ δ₁ > 0, ∃ ℓ₁ > 0, ∃ κ₁ > 0, ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
      xinf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1 →
      (∀ k t, Tendsto (fun s ↦ u k (endChart one (s, t))) atTop (𝓝 (x₁ t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (xinf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        Z.card * δ ≤ A + (B zero + ∑ q, B q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v {z | equivRealProdCLM.symm z ≠ 1} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          {z | equivRealProdCLM.symm z ≠ 1} ∧
        (∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ₁ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ₁) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
              (u (φ n) ∘ endChart one) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ₁) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (u (φ n) ∘ endChart one) z) < ENNReal.ofReal δ₁) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x₁ ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ₁ ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart one (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq one y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (w i) y ≤ A + (B zero + ∑ q, B q) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z) <
              ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ xinf (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ' ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart inf (-(z + (σ i n, 0))) + (c (φ n), 0)))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i) y ≤
                  A + (B zero + ∑ q, B q) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ 0 t)) := by
  -- The limit on `S₁` and its end orbits.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_cappedExchange_ne_one
      hH (fun q ↦ (hHs q).of_le (by norm_num)) (fun q _ ↦ hHs q) hnd hB hL hW hC hC₀₁ hCW hJ hJt
      hJc hJe hJe' he he_inj hde
  -- The chains of levels along the two ends.
  obtain ⟨δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ', hlev⟩ :=
    exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_cappedExchange hω hH
      (fun q ↦ (hHs q).of_le (by norm_num)) (fun q _ ↦ hHs q) (hnd one (by decide)) hndinf hB hL
      hC₀₁ hCW hJ hJt hJe hJe' he he_inj hde
  refine ⟨δ, hδ, δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ',
    fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hux₁ huxinf harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, hends⟩ := hlev hcC hu hfl hx₁ hxinf hux₁ huxinf harea htop
  -- Along `φ`, a further subsequence `ψ` converges on `S₁` off the bubbling points.
  obtain ⟨ψ, hψ, c₀, hc₀, hcψ, Z, v, μ, hZ, hconc, hv, hconv, hpt, -, hvfl, hint_v, hδμ, hμ, hμE,
    -, -⟩ :=
    hlim (c := fun k ↦ c (φ k)) (u := fun k ↦ u (φ k)) (x₁ := fun _ ↦ x₁)
      (xinf := fun _ ↦ xinf) (fun _ ↦ hcC _) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ t ↦ by simpa only [endChart_mk] using hux₁ _ t)
      (fun _ ↦ Floer.tendsto_ofReal_add_cylindricalEndLift_inf (huxinf _)) (fun _ ↦ harea _)
      fun _ ↦ htop _
  -- The limit extends across the bubbling points to a solution `v'` on all of `S₁`, which
  -- converges to an orbit along each whole end.
  obtain ⟨v', hv', hconv', hpt', hv'fl, hint_v', -, -, ⟨y₁, hy₁, hy₁u, hy₁p⟩, yinf, hyinf, hyinfu,
    hyinfp⟩ :=
    exists_contMDiffOn_limit_and_tendsto_cappedExchange hω hH hHs hnd hL hC₀₁ hCW hJ hJt hJe hJe' he
      he_inj hde hc₀ rfl rfl rfl
      (fun D hD hDS ↦ (hJc D hD hDS).imp fun _ h ↦ ⟨h.1, h.2 c₀ hc₀⟩) hZ hv hvfl hint_v hconv hpt hμ
      hμE
  -- The number of bubbling points is bounded by the energy, since the masses are at least `δ`;
  -- each chain starts at the end orbit of `v'`.
  exact ⟨φ ∘ ψ, hφ.comp hψ, c₀, hc₀, hcψ, Z, v', hZ,
    card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le hω
      (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const).measurableSet
      (hJt c₀ hc₀ · ·.1 _) hvfl hδμ hμE, hconc, hv', hconv', hpt', hv'fl, hint_v',
    hends hψ hc₀ hcψ (hv'.mono sdiff_subset).continuousOn hconv' hpt' hy₁ hy₁u hy₁p hyinf hyinfu
      hyinfp⟩

section BubbleTree

variable (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ q, q ≠ zero → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hndinf : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hW : IsOpen W)
    (hC : IsCompact C) (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, equivRealProdCLM.symm q.2 ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 1) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))

include hω hH hHs hnd hndinf hB hL hC₀₁ hCW hJ hJt hJ₀ hJe hJe' he he_inj hde in
/-- **The chains of levels along the two ends with their bubble trees, for every limit on `S₁`.**
Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedExchange`, the conclusion of
`exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_cappedExchange` holds with masses
`μ i` at the bubbling points of every level and a bubble tree at each of them, as in
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_cappedExchange`. The broken
limit of the family with bubble trees extracts the limit on `S₁` along its subsequence. -/
private theorem exists_forall_levels_and_isBubbleTree_of_tendsto_cappedExchange :
    ∃ δ₁ > 0, ∃ ℓ₁ > 0, ∃ κ₁ > 0, ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
      xinf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1 →
      (∀ k t, Tendsto (fun s ↦ u k (endChart one (s, t))) atTop (𝓝 (x₁ t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (xinf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ ⦃c₀ : ℝ⦄, c₀ ∈ C →
        Tendsto (fun n ↦ c (φ (ψ n))) atTop (𝓝 c₀) → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄,
        ContinuousOn v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) →
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ (ψ n))) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) →
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ (ψ n)) z) atTop (𝓝 (v z))) →
        ∀ ⦃y₁ : ℝ → M⦄, y₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
        TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ y₁) atTop →
        (∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (y₁ t))) →
        ∀ ⦃yinf : ℝ → M⦄,
        yinf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1 →
        TendstoUniformly (fun s t ↦ e (v (endChart inf (-s, t) + (c₀, 0)))) (e ∘ yinf) atTop →
        (∀ t, Tendsto (fun s ↦ v (endChart inf (-s, t) + (c₀, 0))) atTop (𝓝 (yinf t))) →
        (∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ₁ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ₁) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
              (u (φ (ψ n)) ∘ endChart one) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ₁) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (u (φ (ψ n)) ∘ endChart one) z) < ENNReal.ofReal δ₁) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = x₁ ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ₁ ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart one (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq one y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i))
                (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Zq i, κ₁ ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                    (fun w ↦ u (φ (ψ n)) (endChart one (w + (σ i n, 0)))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ H one w.2) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (w i) y) + ∑ z ∈ Zq i, μ i z ≤ A + (B zero + ∑ q, B q) ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq one z.2 x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H one w.2) J₀ e η
                  (fun n w ↦ u (φ (ψ n)) (endChart one (w + (σ i n, 0)))) (fun _ ↦ 0)
                  (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
              ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = (fun t ↦ xinf (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ' ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦
                  u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Zq i, κ' ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (fun w ↦ u (φ (ψ n)) (endChart inf (-(w + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                    y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w x ↦ -H inf (-w.2) x) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i) y) +
                  ∑ z ∈ Zq i, μ i z ≤ A + (B zero + ∑ q, B q) ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq inf (-z.2) x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w x ↦ -H inf (-w.2) x) J₀ e η
                  (fun n w ↦ u (φ (ψ n)) (endChart inf (-(w + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                  (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ 0 t)) := by
  have hJtC (c : ℝ) (hc : c ∈ C) (z : ℝ × ℝ) (hz : equivRealProdCLM.symm z ≠ 1) :=
    hJt (c, z) (hCW (mk_mem_prod hc hz)) hz
  -- Without parameters there are no solutions.
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos,
      fun c _ _ _ _ hcC ↦ absurd (hcC 0) (notMem_empty _)⟩
  -- The chains of levels along the two ends, with their masses and trees.
  have hJq := contDiffOn_and_tames_and_periodic_cappedExchange hω hC₀₁ hCW hJ hJtC hJe hJe' hc₁
  obtain ⟨δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ', hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_cappedExchange
      (fun q _ ↦ hH q) (fun q _ ↦ hHs q) (fun q hq ↦ (hJq q hq).2.1) (fun q hq ↦ (hJq q hq).2.2.1)
      (fun q hq ↦ (hJq q hq).2.2.2)
      (exists_smoothAlmostComplexStructure_eq_cappedExchange hC₀₁ hJ₀ hJe hJe' hc₁) he he_inj hde
      (hnd one (by decide)) hndinf
  refine ⟨δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ',
    fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hux₁ huxinf harea htop ↦ ?_⟩
  -- The energy over `S₁` is at most `E₀ = A + (B_0 + (B_0 + B_1 + B_∞))`.
  obtain ⟨hJe₁, hE0, hE, hxinf', hux₁', huxinf'⟩ :=
    forall_eq_and_lintegral_le_and_tendsto_cappedExchange hω hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB hL hC₀₁ hJtC hJe he.continuous hcC hu hfl hxinf
      hux₁ huxinf harea htop
  -- The chains along both ends, along `φ` and all its further subsequences; the orbit of the
  -- output end in its positive chart is `x_∞` run backwards.
  obtain ⟨φ, hφ, hin, hout⟩ := hlev (T₀ := T₀) (L := fun _ ↦ L) (c := c) (u := u)
    (J := fun k ↦ J (c k)) (fun _ ↦ by linarith) (fun k ↦ (hC₀₁ (hcC k)).1)
    (fun k ↦ (hC₀₁ (hcC k)).2) hJe₁ (fun k ↦ hJe' _ (hcC k)) hu hfl hE0 hE hx₁ hxinf' hux₁'
    huxinf'
  refine ⟨φ, hφ, fun ψ hψ c₀ hc₀ hcψ Z v hv hconv hpt y₁ hy₁ hy₁u hy₁p yinf hyinf hyinfu hyinfp ↦
    ⟨?_, ?_⟩⟩
  · -- The chain along the input end starts at the end orbit `y₁` of `v`.
    obtain ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw, hbase⟩ := hin hψ
    exact ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_one_of_forall_eq he.continuous hpt hy₁ hy₁u hy₁p
        (hbase strictMono_id)⟩
  · -- The chain along the output end starts at the end orbit `y_∞` of `v`, run backwards.
    obtain ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw, hbase⟩ := hout hψ
    exact ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_inf_add_of_forall_eq (hC₀₁ hc₀) hcψ he.continuous hv
        hconv hyinf hyinfu hyinfp (hbase strictMono_id)⟩

include hω hH hHs hnd hndinf hB hL hW hC hC₀₁ hCW hJ hJt hJc hJ₀ hJe hJe' he he_inj hde in
/-- **Solutions of the left capping family converge to a broken configuration with bubble trees.**
Let `ω`, `H_q`, `K_c`, `J_c`, `C`, `W`, `T₀`, `J_q` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_cappedExchange`, except that the
structures `J_c(z, ·)` are tamed by `ω` at every point `(c, z)` of `W` off the puncture `1` and
uniformly tame with respect to `e` over the compact subsets of `W` off the puncture, and let
moreover every frozen structure `J_c(z, ·)`, `c ∈ C`, `z ∈ S₁`, be a smooth almost complex
structure. Then the conclusions of that theorem hold along one subsequence `φ`, except that the
energy near each bubbling point of `S₁`, and the energy of each level along an end, are recorded
together with the masses at their bubbling points rather than by a lower bound on small discs and
a bound on the level alone, and moreover every bubbling point, of `S₁` and of every level, carries
a bubble tree:

* every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_(φ n)` over `B_ε(z)`
  converge to `m z` plus the energy of `v` over the disc, and `∫_{S₁} ρ(v) + ∑ m z ≤ E₀`;
* every `z ∈ Z` carries a bubble tree of mass `m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) along
  `u ∘ φ`, for the energies of the data at the parameters `c_(φ n)` and the smooth structure
  `J_{c₀}(z, ·)` frozen at the limit parameter and at `z`, with a mass gap `η > 0`;
* every bubbling point `z = (s, t)` of every level `w i` along an end carries a mass `μ i z`, at
  least the constant `κ₁` of the input end or `κ'` of the output end: the limit of the energies of
  the translated ends over small discs about `z` minus that of `w i`, with
  `∫_{ℝ × [0, 1)} ρ(w i) + ∑ μ i z ≤ E₀`; and a bubble tree of mass `μ i z` along the translated
  ends, for the smooth structure frozen at `z` (`J_1(t)` on the input end, `J_∞(-t)` on the
  recentred output end), with a mass gap `η > 0`.

The rescalings at a bubbling point read the data at parameters near `c₀`, possibly outside `C`,
which is why taming is assumed on `W`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedExchange :
    ∃ δ > 0, ∃ δ₁ > 0, ∃ ℓ₁ > 0, ∃ κ₁ > 0, ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
      xinf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1 →
      (∀ k t, Tendsto (fun s ↦ u k (endChart one (s, t))) atTop (𝓝 (x₁ t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (xinf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧ Z.card * δ ≤ A + (B zero + ∑ q, B q) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v {z | equivRealProdCLM.symm z ≠ 1} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          {z | equivRealProdCLM.symm z ≠ 1} ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + (B zero + ∑ q, B q) ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J c₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I)
            J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        (∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ₁ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ₁) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
              (u (φ n) ∘ endChart one) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ₁) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (u (φ n) ∘ endChart one) z) < ENNReal.ofReal δ₁) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = x₁ ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ₁ ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart one (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq one y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i))
                (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Zq i, κ₁ ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                    (fun w ↦ u (φ n) (endChart one (w + (σ i n, 0)))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ H one w.2) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (w i) y) + ∑ z ∈ Zq i, μ i z ≤ A + (B zero + ∑ q, B q) ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq one z.2 x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H one w.2) J₀ e η
                  (fun n w ↦ u (φ n) (endChart one (w + (σ i n, 0)))) (fun _ ↦ 0)
                  (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z) <
              ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = (fun t ↦ xinf (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ' ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart inf (-(z + (σ i n, 0))) + (c (φ n), 0)))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Zq i, κ' ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (fun w ↦ u (φ n) (endChart inf (-(w + (σ i n, 0))) + (c (φ n), 0)))
                    y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w x ↦ -H inf (-w.2) x) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i) y) +
                  ∑ z ∈ Zq i, μ i z ≤ A + (B zero + ∑ q, B q) ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq inf (-z.2) x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w x ↦ -H inf (-w.2) x) J₀ e η
                  (fun n w ↦ u (φ n) (endChart inf (-(w + (σ i n, 0))) + (c (φ n), 0)))
                  (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ 0 t)) := by
  have hJtC (c : ℝ) (hc : c ∈ C) (z : ℝ × ℝ) (hz : equivRealProdCLM.symm z ≠ 1) :=
    hJt (c, z) (hCW (mk_mem_prod hc hz)) hz
  -- The limit on `S₁` with the masses of its bubbling points and a bubble tree at each of them.
  obtain ⟨δ, hδ, hlim⟩ := hω.exists_pos_forall_exists_isBubbleTree_off_finset_cappedExchange_ne_one
    hH (fun q ↦ (hHs q).of_le (by norm_num)) hB hL hW hC hC₀₁ hCW
    (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJc hJ₀ hJe hJe' he he_inj
  -- The chains of levels along the two ends, with their masses and trees.
  obtain ⟨δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ', hlev⟩ :=
    exists_forall_levels_and_isBubbleTree_of_tendsto_cappedExchange hω hH hHs hnd hndinf hB hL
      hC₀₁ hCW hJ hJt hJ₀ hJe hJe' he he_inj hde
  refine ⟨δ, hδ, δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ',
    fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hux₁ huxinf harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, hends⟩ := hlev hcC hu hfl hx₁ hxinf hux₁ huxinf harea htop
  -- Along `φ`, a further subsequence `ψ` converges on `S₁` off the bubbling points, which carry
  -- bubble trees.
  obtain ⟨ψ, hψ, c₀, hc₀, hcψ, Z, v, m, hZ, hcard, hv, hconv, hpt, hvfl, hint_v, hδm, hm, hmE,
    htree⟩ :=
    hlim (c := fun k ↦ c (φ k)) (u := fun k ↦ u (φ k)) (x₁ := fun _ ↦ x₁)
      (xinf := fun _ ↦ xinf) (fun _ ↦ hcC _) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ t ↦ by simpa only [endChart_mk] using hux₁ _ t)
      (fun _ ↦ Floer.tendsto_ofReal_add_cylindricalEndLift_inf (huxinf _)) (fun _ ↦ harea _)
      fun _ ↦ htop _
  -- The structures `J_{c₀}` are uniformly tame over the compact parts of `S₁`.
  have hJc₀ (D : Set (ℝ × ℝ)) (hD : IsCompact D) (hDS : ∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) :
      ∃ κ > 0, ∀ z ∈ D, ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J c₀ z x w) :=
    (hJc _ (isCompact_singleton.prod hD)
      ((Set.prod_mono (singleton_subset_iff.2 hc₀) fun z hz ↦ hDS z hz).trans hCW)
      fun q hq ↦ hDS _ hq.2).imp fun _ h ↦ ⟨h.1, fun z hz ↦ h.2 (c₀, z) ⟨rfl, hz⟩⟩
  -- The limit extends across the bubbling points to a solution `v'` on all of `S₁`, which
  -- converges to an orbit along each whole end.
  obtain ⟨v', hv', hconv', hpt', hv'fl, hint_v', hm', hmE', ⟨y₁, hy₁, hy₁u, hy₁p⟩, yinf, hyinf,
    hyinfu, hyinfp⟩ :=
    exists_contMDiffOn_limit_and_tendsto_cappedExchange hω hH hHs hnd hL hC₀₁ hCW hJ hJtC hJe hJe'
      he he_inj hde hc₀ rfl rfl rfl hJc₀ hZ hv hvfl hint_v hconv hpt hm hmE
  -- Each chain starts at the end orbit of `v'`.
  exact ⟨φ ∘ ψ, hφ.comp hψ, c₀, hc₀, hcψ, Z, v', m, hZ, hcard, hv', hconv', hpt', hv'fl, hint_v',
    hδm, hm', hmE', htree,
    hends hψ hc₀ hcψ (hv'.mono sdiff_subset).continuousOn hconv' hpt' hy₁ hy₁u hy₁p hyinf hyinfu
      hyinfp⟩

end BubbleTree

end TauCeti.SmoothTwoForm.IsNondegenerate
