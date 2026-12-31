/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Bubble.Tree
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Levels
import TauCeti.Geometry.Manifold.ExtChartAt.ClosedBall
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Topology.UniformSpace.UniformConvergence.Congr

/-!
# Solutions of the capping family converge to a broken configuration

The pair-of-pants product is unital on the right because of the capping family: plumbing the
negative PSS plane with Hamiltonian `H_1` into the input end at `1` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_1) H 1 L` on the capped plane
`S₀ = ℂ ∖ {0}`, a cylinder with the input end at `0` and the output end at `∞`. This file assembles
the broken limit of solutions of this family over a compact window of neck lengths, in a closed
manifold `M`: along one subsequence the solutions converge, off finitely many bubbling points of
`S₀`, to a solution `v` of the limit datum on all of `S₀`, and along each of the two ends to a chain
of Floer cylinders of the end data, which starts at the end orbit of `v` and ends at the common
asymptotic orbit of the solutions at that end.

* `exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_capping`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`: the broken limit. It combines the compactness
  theorem of the family with the convergence of its limit along each whole end
  (`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_capping_ne_zero`) and the
  chains of levels along both ends. These are the free ends of the receiving pair of pants of the
  plumbing with `Ha = Pi.single ∞ H_1`, on which the datum is `H_q(t) dt` beyond the height `2` for
  every neck length, so the chains are the chains of levels along both free ends of plumbed
  four-punctured spheres
  (`exists_pos_forall_exists_strictMono_forall_forall_levels_positiveEndChart_plumbedPerturbation`),
  applied to the restrictions of the solutions to the plumbed spheres. The limit is first found off
  the bubbling points, and extends across them by the removal of singularities
  (`exists_contMDiffOn_limit_of_finite_energy_of_finite`), keeping its end orbits. The chains hold
  along every further subsequence of their own extraction, so they hold along the subsequence on
  which the solutions converge on `S₀`. The first orbit of a chain is the end orbit of every limit
  of the solutions along the end, and `v` is such a limit
  (`tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq`).

The solutions are taken with fixed asymptotic orbits `x_q` of `H_q` at the two ends `q ≠ 1`, read
in the end charts `φ_q`, and with change of capped action at most `A`. This bounds their energy over
`S₀` by `A + B_1 + (B_0 + B_1 + B_∞)` for bounds `|H_r| ≤ B_r`
(`integrableOn_and_setIntegral_floerEnergyDensity_capping_le`), the energy budget of the levels.
In the positive end chart `φ'_q` of `q`, in which `s → ∞` along both ends, the end Hamiltonian is
`H'_q(t) = ±H_q(±t)` (`TauCeti.Floer.positiveEndHamiltonian`) and the asymptotic orbit is
`t ↦ x_q(±t)`, with the sign of the end: the orbit itself at the input end at `0`, and the orbit run
backwards at the output end at `∞`. In the end coordinates of `0`, in which the capped action is
measured, the output end is the translate by `log 4 / (2π)` of the end coordinates of `∞`
(`TauCeti.Floer.endChart_zero_eq_inf_add`).

When every frozen structure `J_L(z, ·)` is a smooth almost complex structure, a variant gives,
along one subsequence of its own, the same conclusions together with a bound on the number of
bubbling points of `S₀` and a bubble tree at each of them
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_capping`, in the same namespace). It
extracts its limit on `S₀` from the compactness theorem with bubble trees
`exists_pos_forall_exists_isBubbleTree_off_finset_capping_ne_zero`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Bubble.Tree`, whose rescalings
read the data at neck lengths near the limit neck length, so there the structures are assumed tamed
on the whole open set `W` over `S₀`. That theorem does not record the end orbits of the limit, so
the variant obtains them from the whole-end convergence of a finite-energy solution of the capping
datum off finitely many points
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_capping_off_finset`). Along
the same subsequence, every bubbling point of every level along the two ends carries a mass, the
energy lost there, and a bubble tree of that mass for the end structure frozen there. These come
with the chains themselves, from the chains of levels with bubble trees along both free ends of
plumbed four-punctured spheres
(`exists_pos_forall_exists_strictMono_forall_forall_levels_and_isBubbleTree_plumbedPerturbation`),
whose end structures are smooth almost complex structures because they are frozen structures of
the family at points far out on the ends. Both theorems extract the chains of levels first, which
then hold along every further subsequence whose solutions converge on `S₀`.

The energy carried by the necks between `v` and its levels and the long-neck end `L → ∞` of the
family are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}

omit [I.Boundaryless] [CompactSpace M] in
/-- The end structures of the capping family in the positive end charts, `t ↦ J_q(±t)`, are those of
`J_{L₁}` along a circle far out on the end `q`, for any `L₁ ∈ C`: they are `C³` in the charts of
`M`, tamed by `ω` and of period one. -/
private theorem contDiffOn_and_tames_and_periodic_capping (hω : ω.IsNondegenerate)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    {L₁ : ℝ} (hL₁ : L₁ ∈ C) (q : Puncture) :
    (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun t ↦ Jq q (q.endSign * t))
      (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jq q (q.endSign * t) x)) ∧
      Periodic (fun t ↦ Jq q (q.endSign * t)) 1 :=
  contDiffOn_and_tames_and_periodic_of_comp (Jq := fun t ↦ Jq q (q.endSign * t))
    (c := fun t ↦ positiveEndChart q (max T₀ 1, t)) hω hCW hJ hJt hL₁
    ((contDiff_positiveEndChart q 3).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ (mem_thricePuncturedSphereReal_iff.1
      (positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right one_pos))).1)
    (positiveEndChart_add_one q _) fun t x ↦ by
      simp only [positiveEndChart_mk]; exact hJe L₁ hL₁ q _ _ x (le_max_left _ _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The end structures `t ↦ J_q(±t)` of the capping family are smooth almost complex structures
when the frozen structures `J_L(z, ·)`, `L ∈ C`, `z ∈ S₀`, are: each is the structure of `J_{L₁}`,
for any `L₁ ∈ C`, at a point far out on its end. -/
private theorem exists_smoothAlmostComplexStructure_eq_capping
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {C : Set ℝ}
    (hJ₀ : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J L z x v = J₀ x v)
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    {L₁ : ℝ} (hL₁ : L₁ ∈ C) (q : Puncture) (t : ℝ) :
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq q (q.endSign * t) x v = J₀ x v := by
  obtain ⟨J₀, hJ₀'⟩ := hJ₀ L₁ hL₁ (positiveEndChart q (max T₀ 1, t))
    (mem_thricePuncturedSphereReal_iff.1
      (positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right one_pos))).1
  refine ⟨J₀, fun x v ↦ ?_⟩
  rw [← hJe L₁ hL₁ q (max T₀ 1) _ x (le_max_left _ _), ← positiveEndChart_mk]
  exact hJ₀' x v

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy of solutions of the capping family over the plane.** For solutions `uₖ` of the
capping family with neck lengths `Lₖ ∈ C ⊆ (4, ∞)`, for structures tamed by `ω`, whose loops
converge along both ends `q ≠ 1` to loops `x_q` and whose change of capped action is at most `A`,
the bound `E = A + Bb 1 + ∑ r, Bb r` is nonnegative and bounds their energy measures over the
whole plane, the complement of `S₀` being null. -/
private theorem nonneg_and_lintegral_floerEnergyDensity_le_capping (hω : ω.IsNondegenerate)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {C : Set ℝ}
    (hC₄ : C ⊆ Ioi 4) (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {x : Puncture → ℝ → M} {A : ℝ} (hLC : ∀ k, L k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hux : ∀ q, q ≠ one → ∀ k t,
      Tendsto (fun s ↦ u k (endChart q (q.endSign * s, t))) atTop (𝓝 (x q t)))
    (hAr : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
      (univ ×ˢ Icc 0 1))
    (hA : ∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
      (∫ t in 0..1, Hb zero t (x zero t)) - (∫ t in 0..1, Hb inf t (x inf t)) ≤ A) :
    0 ≤ A + Bb one + ∑ r, Bb r ∧ ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
        (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
      ENNReal.ofReal (A + Bb one + ∑ r, Bb r) := by
  -- The asymptotic orbits in the end coordinates of `0`, in which the capped action is measured.
  have hx₀ (k : ℕ) := tendsto_endChart_zero_of_forall_tendsto_endChart fun q hq ↦ hux q hq k
  -- The energy over `S₀` is at most `E`, which bounds the energy measures of `S₀`.
  have hS₀ := (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_zero).measurableSet
  have hE (k : ℕ) := integrableOn_and_setIntegral_floerEnergyDensity_capping_le hω hHb hHbs
    (hC₄ (hLC k)) hBb (hu k) (fun z hz ↦ hJt _ (hLC k) z hz _) (hfl k) (fun t ↦ (hx₀ k t).1)
    (fun t ↦ (hx₀ k t).2) (hAr k) (hA k) hS₀ subset_rfl
  obtain ⟨-, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω hS₀
    (fun k ↦ hJt _ (hLC k)) hfl (fun k ↦ (hE k).1) fun k ↦ (hE k).2
  -- The plane differs from `S ⊆ S₀` by a null set.
  refine ⟨hE0, fun k ↦ ?_⟩
  rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
  exact (lintegral_mono_set fun _ h ↦ (mem_thricePuncturedSphereReal_iff.1 h).1).trans (hEl k)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **Solutions of the capping family on the plumbed spheres.** Solutions `uₖ` of the capping family
on `S₀` for neck lengths `Lₖ ∈ C ⊆ (4, ∞)`, whose loops converge along both ends `q ≠ 1` to
one-periodic orbits `x_q` of `Hb q`, restrict to solutions on the plumbed four-punctured spheres,
with nonnegative neck lengths. In the positive end charts `φ'_q` their structures are `J_q(±t)`
beyond the height `T₀`, and their loops converge, after applying `e`, to the orbits `t ↦ x_q(±t)`
of the end Hamiltonians `H'_q`. -/
private theorem nonneg_and_eq_and_contMDiffOn_and_isComplexLinearMap_and_mem_and_tendsto_capping
    (he : Continuous e) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {C : Set ℝ} (hC₄ : C ⊆ Ioi 4)
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {x : Puncture → ℝ → M} (hLC : ∀ k, L k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ q, q ≠ one → x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1)
    (hux : ∀ q, q ≠ one → ∀ k t,
      Tendsto (fun s ↦ u k (endChart q (q.endSign * s, t))) atTop (𝓝 (x q t))) :
    (∀ k, 0 ≤ L k) ∧
      (∀ (q : {q // q ≠ one}) k s t y, T₀ ≤ s →
        J (L k) (positiveEndChart q (s, t)) y = Jq q ((q : Puncture).endSign * t) y) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ one.plumbingMap (L k) 1}) ∧
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ one.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) ∧
      (∀ q : {q // q ≠ one}, (fun t ↦ x q ((q : Puncture).endSign * t)) ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
      ∀ (q : {q // q ≠ one}) k, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (x q ((q : Puncture).endSign * 0)))) :=
  ⟨fun k ↦ (hC₄ (hLC k)).out.le.trans' (by norm_num),
    fun q k s t y hs ↦ by rw [positiveEndChart_mk]; exact hJe _ (hLC k) q s _ y hs,
    fun k ↦ (hu k).mono fun _ hz ↦ hz.1.1, fun k z hz ↦ hfl k z hz.1.1,
    fun q ↦ mem_periodicSolutions_positiveEndHamiltonian_iff.2
      (by simpa only [endSign_mul_endSign_mul] using hx q q.property), fun ⟨q, hq⟩ k ↦ by
      simpa [positiveEndChart_mk, comp_def] using (he.tendsto _).comp (hux q hq k 0)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **A chain along an end of the capping family starts at the end orbit of the limit.** Let maps
`uₙ` converge pointwise on `S₀ \ Z`, for a finite set `Z`, to a map `v` whose loops along the end
`q` converge to a one-periodic orbit of `Hb q`. If `γ₀` is the end orbit, read in the positive end
chart `φ'_q`, of every limit of the `uₙ` along the end along every subsequence, then the loops
`t ↦ v(φ'_q(s, t))` converge to `γ₀` as `s → ∞`, pointwise in `M` and uniformly after applying
`e`. -/
private theorem tendstoUniformly_and_tendsto_positiveEndChart_capping (he : Continuous e)
    {q : Puncture} {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hpt : ∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
      Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hend : ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (χ n) (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (g (s, 0))))) →
      ∀ ⦃y : ℝ → M⦄,
      y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1 →
      Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ₀ = y) :
    TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ₀ t)) := by
  obtain ⟨y, hy, hyu, hyp⟩ := hend
  exact tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq he q
    (fun z hz ↦ hpt z ⟨(mem_thricePuncturedSphereReal_iff.1 hz.1).1, hz.2⟩) hy hyu hyp
    fun g hg x hx hgx ↦ hbase strictMono_id (g := g ∘ positiveEndChart q) hg hx hgx

/-- **The chains of levels along the two ends, for every limit on `S₀`.** Let `ω`, `Hb`, `K_L`,
`J_L`, `C`, `W`, `T₀`, `J_q` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_capping`, with the
structures `J_L(z, ·)` tamed by `ω` for `L ∈ C` and `z ∈ S₀`. There are constants `δ'_q > 0`,
`ℓ_q > 0` and `κ_q > 0` for the two ends `q ≠ 1` with the following property. For solutions `uₖ` as
in that theorem there is a subsequence `φ` such that, along every further subsequence `φ ∘ ψ` whose
solutions converge pointwise on `S₀ \ Z`, for a finite set `Z`, to a map `v` whose loops along each
end `q ≠ 1` converge to a one-periodic orbit of `Hb q`, the chains of levels along the two ends of
that theorem hold, each starting at the end orbit of `v`. The broken limit of the family extracts
its limit on `S₀` along `φ`. -/
private theorem exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_capping
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hC₄ : C ⊆ Ioi 4)
    (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd' : ∀ q, q ≠ one → ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ' ℓ κ : {q : Puncture // q ≠ one} → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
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
      (∀ q, q ≠ one → x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) →
      (∀ q, q ≠ one → ∀ k t,
        Tendsto (fun s ↦ u k (endChart q (q.endSign * s, t))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x zero t)) - (∫ t in 0..1, Hb inf t (x inf t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄,
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ (ψ n)) z) atTop (𝓝 (v z))) →
        (∀ q, q ≠ one → ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t))) →
        ∀ q (hq : q ≠ one), ∃ N : ℕ, ∃ σ : Fin N → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' ⟨q, hq⟩) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ ⟨q, hq⟩) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ ⟨q, hq⟩) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' ⟨q, hq⟩)) ∧
          ∃ (γ : Fin (N + 1) → ℝ → M) (Zq : Fin N → Finset (ℝ × ℝ)) (w : Fin N → ℝ × ℝ → M),
            γ (Fin.last N) = (fun t ↦ x q (q.endSign * t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ ⟨q, hq⟩ ≤ A + Bb one + ∑ r, Bb r ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                  (Jq q (q.endSign * y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i)) (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i) y ≤ A + Bb one + ∑ r, Bb r ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  -- Without neck lengths there are no solutions; else the end structures are along circles of `S₀`.
  rcases C.eq_empty_or_nonempty with rfl | ⟨L₁, hL₁⟩
  · exact ⟨1, 1, 1, fun _ ↦ by simp, fun L _ _ _ hLC ↦ absurd (hLC 0) (notMem_empty _)⟩
  have hJq := contDiffOn_and_tames_and_periodic_capping hω hCW hJ hJt hJe hL₁
  -- The chains of levels along the two ends, the free ends of the receiving pair of pants of the
  -- plumbing with `Ha = Pi.single ∞ (Hb 1)`.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_forall_levels_positiveEndChart_plumbedPerturbation
      (Ha := Pi.single inf (Hb one)) (by decide) (hHb ·) (hHbs ·) (fun q ↦ (hJq q).1)
      (fun q ↦ (hJq q).2.1) (fun q ↦ (hJq q).2.2) he he_inj hde fun q ↦ hnd' q q.property
  refine ⟨δ', ℓ, κ, hpos, fun L u x A hLC hu hfl hx hux hAr hA ↦ ?_⟩
  obtain ⟨hE0, hEl⟩ := nonneg_and_lintegral_floerEnergyDensity_le_capping hω hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) hBb hC₄ hJt hLC
    (fun k ↦ (hu k).of_le (by exact_mod_cast le_top)) hfl hux hAr hA
  -- The solutions restrict from `S₀` to the plumbed spheres. In the positive end charts, the
  -- asymptotic orbits are `t ↦ x_q(±t)`.
  obtain ⟨hL, hJe', hu', hfl', hx', hux'⟩ :=
    nonneg_and_eq_and_contMDiffOn_and_isComplexLinearMap_and_mem_and_tendsto_capping
      he.continuous hC₄ hJe hLC hu hfl hx hux
  obtain ⟨φ, hφ, hch⟩ := hlev hL hJe' hu' hfl' hE0 hEl hx' hux'
  refine ⟨φ, hφ, fun ψ hψ Z v hpt hend q hq ↦ ?_⟩
  obtain ⟨N, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγN, hγ, hw, hbase⟩ := hch ⟨q, hq⟩ hψ
  -- The chain starts at the end orbit of `v`, a limit of the solutions on `S \ Z ⊆ S₀ \ Z`.
  exact ⟨N, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγN, hγ, hw,
    tendstoUniformly_and_tendsto_positiveEndChart_capping he.continuous hpt (hend q hq) hbase⟩

/-- **The chains of levels along the two ends, with bubble trees on the levels, for every limit on
`S₀`.** Let `ω`, `Hb`, `K_L`, `J_L`, `C`, `W`, `T₀`, `J_q` and `e` be as in
`exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_capping`, and let moreover every
frozen structure `J_L(z, ·)`, `L ∈ C`, `z ∈ S₀`, be a smooth almost complex structure. Then the
conclusions of that theorem hold with constants `δ'_q`, `ℓ_q` and `κ_q` of the same kind, and
moreover every bubbling point `z = (s, t)` of every level `w i` along an end `q ≠ 1` carries a mass
`μ i z ≥ κ_q`, the energy lost there by the ends translated by the heights, with
`∫ ρ(w i) + ∑ μ i z ≤ A + Bb 1 + ∑ r, Bb r`, and a bubble tree of that mass along the translated
ends for the smooth structure `J_q(±t)` frozen at `z`, with a mass gap `η > 0`. -/
private theorem
    exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_of_tendsto_capping
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hC₄ : C ⊆ Ioi 4)
    (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJ₀ : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J L z x v = J₀ x v)
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd' : ∀ q, q ≠ one → ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ' ℓ κ : {q : Puncture // q ≠ one} → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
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
      (∀ q, q ≠ one → x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) →
      (∀ q, q ≠ one → ∀ k t,
        Tendsto (fun s ↦ u k (endChart q (q.endSign * s, t))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x zero t)) - (∫ t in 0..1, Hb inf t (x inf t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄,
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ (ψ n)) z) atTop (𝓝 (v z))) →
        (∀ q, q ≠ one → ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t))) →
        ∀ q (hq : q ≠ one), ∃ N : ℕ, ∃ σ : Fin N → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' ⟨q, hq⟩) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ ⟨q, hq⟩) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ ⟨q, hq⟩) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' ⟨q, hq⟩)) ∧
          ∃ (γ : Fin (N + 1) → ℝ → M) (Zq : Fin N → Finset (ℝ × ℝ)) (w : Fin N → ℝ × ℝ → M)
            (μ : Fin N → ℝ × ℝ → ℝ),
            γ (Fin.last N) = (fun t ↦ x q (q.endSign * t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ ⟨q, hq⟩ ≤ A + Bb one + ∑ r, Bb r ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                  (Jq q (q.endSign * y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i)) (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Zq i, κ ⟨q, hq⟩ ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                    (fun w ↦ u (φ (ψ n)) (positiveEndChart q (w + (σ i n, 0)))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i) y) + ∑ z ∈ Zq i, μ i z ≤
                A + Bb one + ∑ r, Bb r ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq q (q.endSign * z.2) x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                  (fun _ w ↦ positiveEndHamiltonian Hb q w.2) J₀ e η
                  (fun n w ↦ u (φ (ψ n)) (positiveEndChart q (w + (σ i n, 0))))
                  (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  -- Without neck lengths there are no solutions; else the end structures are along circles of `S₀`.
  rcases C.eq_empty_or_nonempty with rfl | ⟨L₁, hL₁⟩
  · exact ⟨1, 1, 1, fun _ ↦ by simp, fun L _ _ _ hLC ↦ absurd (hLC 0) (notMem_empty _)⟩
  have hJq := contDiffOn_and_tames_and_periodic_capping hω hCW hJ hJt hJe hL₁
  -- The chains of levels with their bubble trees along the two ends, the free ends of the
  -- receiving pair of pants of the plumbing with `Ha = Pi.single ∞ (Hb 1)`.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_forall_levels_and_isBubbleTree_plumbedPerturbation
      (Ha := Pi.single inf (Hb one)) (by decide) (hHb ·) (hHbs ·) (fun q ↦ (hJq q).1)
      (fun q ↦ (hJq q).2.1) (fun q ↦ (hJq q).2.2)
      (fun q ↦ exists_smoothAlmostComplexStructure_eq_capping hJ₀ hJe hL₁ q) he he_inj hde
      fun q ↦ hnd' q q.property
  refine ⟨δ', ℓ, κ, hpos, fun L u x A hLC hu hfl hx hux hAr hA ↦ ?_⟩
  obtain ⟨hE0, hEl⟩ := nonneg_and_lintegral_floerEnergyDensity_le_capping hω hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) hBb hC₄ hJt hLC
    (fun k ↦ (hu k).of_le (by exact_mod_cast le_top)) hfl hux hAr hA
  -- The solutions restrict from `S₀` to the plumbed spheres. In the positive end charts, the
  -- asymptotic orbits are `t ↦ x_q(±t)`.
  obtain ⟨hL, hJe', hu', hfl', hx', hux'⟩ :=
    nonneg_and_eq_and_contMDiffOn_and_isComplexLinearMap_and_mem_and_tendsto_capping
      he.continuous hC₄ hJe hLC hu hfl hx hux
  obtain ⟨φ, hφ, hch⟩ := hlev hL hJe' hu' hfl' hE0 hEl hx' hux'
  refine ⟨φ, hφ, fun ψ hψ Z v hpt hend q hq ↦ ?_⟩
  obtain ⟨N, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, μ, hγN, hγ, hw, hbase⟩ :=
    hch ⟨q, hq⟩ hψ
  -- The chain starts at the end orbit of `v`, a limit of the solutions on `S \ Z ⊆ S₀ \ Z`.
  exact ⟨N, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, μ, hγN, hγ, hw,
    tendstoUniformly_and_tendsto_positiveEndChart_capping he.continuous hpt (hend q hq) hbase⟩

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The limit of the capping family extends over its bubbling points.** Let `v` be a `C¹` solution
of the Floer equation of the member `K_{L₀}`, `L₀ > 4`, of the capping family and of tamed
structures `J`, `C³` in the charts of `M` over `S₀ = ℂ ∖ {0}`, off a finite set `Z ⊆ S₀`, of
integrable energy density, and the limit there of maps `u n`, with masses `m z` at the points of
`Z`, the limits of energies `g z ε` near `z`. Then the `u n` converge off `Z` to a `C³` solution
`v'` on all of `S₀` with the germs of `v` off `Z`, of integrable energy density, with the same
masses and the same energy bound. -/
private theorem exists_contMDiffOn_limit_capping (hω : ω.IsNondegenerate)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r))) {L₀ : ℝ} (hL₀ : 4 < L₀)
    {S : Set (ℝ × ℝ)} (hS : S = {z | equivRealProdCLM.symm z ≠ 0}) {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKs : Ks = fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
      (equivRealProdCLM.symm z) x 1)
    (hKt : Kt = fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
      (equivRealProdCLM.symm z) x Complex.I)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (S ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ S, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : Continuous e) (he_inj : Injective e)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {u : ℕ → ℝ × ℝ → M} {g : ℝ × ℝ → ℝ → ℕ → ℝ}
    {m : ℝ × ℝ → ℝ} {E₀ : ℝ}
    (hZ : ↑Z ⊆ S) (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (S \ ↑Z))
    (hvfl : ∀ y ∈ S \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J y (v y)) (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (S \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop (S \ ↑Z))
    (hpt : ∀ z ∈ S \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (g z ε) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y)))
    (hmE : (∫ y in S \ ↑Z, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀) :
    ∃ v' : ℝ × ℝ → M, (∀ y ∈ S \ ↑Z, v' =ᶠ[𝓝 y] v) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v' S ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v') atTop (S \ ↑Z) ∧
      (∀ z ∈ S \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v' z))) ∧
      (∀ y ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (v' y)) (ω.perturbedMFDeriv Ks Kt v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt v') S ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (g z ε) atTop
        (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt v' y))) ∧
      (∫ y in S, ω.floerEnergyDensity Ks Kt v' y) + ∑ z ∈ Z, m z ≤ E₀ := by
  subst hS hKs hKt
  have := T2Space.of_injective_continuous he_inj he
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry (p := L₀)
    (contDiffOn_hamiltonianVectorFieldInChartAt_capping (n := 3) hω hHb hHbs w α) (S :=
      {z | equivRealProdCLM.symm z ≠ 0} ×ˢ (extChartAt I α).target) fun q h ↦ ⟨⟨hL₀, h.1⟩, h.2⟩
  exact hω.exists_contMDiffOn_limit_of_finite_energy_of_finite (ℓ := 3) le_rfl
    (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const) hJ (hX 1) (hX Complex.I) hJt
    hZ hv hvfl hint hconv hpt hm hmE

/-- **Solutions of the capping family converge to a broken configuration.** Let `ω` be a
nondegenerate two-form on a closed smooth manifold `M`, and let `K_L` be the datum obtained by
plumbing the negative plane with Hamiltonian `Hb 1` into the input end at `1` of the pair of pants
with Hamiltonians `Hb`, along a neck of length `L`, on the capped plane `S₀ = ℂ ∖ {0}` (in real
coordinates). Suppose the hypotheses of the compactness theorem of the capping family with its end
orbits, `exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_capping_ne_zero`: the
Hamiltonians `Hb r` are `C⁴`, of period one and bounded by `Bb r`, the structures `J_L(z, x)` are
`C³` in the charts of `M` jointly in `(L, z)` on an open `W ⊇ C × S₀` for a compact window
`C ⊆ (4, ∞)` of neck lengths, tamed by `ω` and uniformly tame with respect to `e` over compact parts
of `S₀`, and equal beyond the height `T₀` of every end `q` to end structures `J_q(t)` in the end
chart `φ_q`, and every one-periodic orbit of `Hb 0` and of `Hb ∞` is nondegenerate. Suppose also
that every one-periodic orbit of the end Hamiltonians `H'_q` of the positive end charts of these
two ends is nondegenerate. Let `e : M → F` be an injective `C¹` map with injective differential
into a finite-dimensional normed space. Then there are a threshold `δ > 0` and constants
`δ_q > 0`, `ℓ_q > 0` and `κ_q > 0` for the two ends `q ≠ 1` with the following property.

Let `uₖ` be smooth solutions of the capping family on `S₀` for neck lengths `Lₖ ∈ C`, whose loops
`t ↦ uₖ(φ_q(±s, t))` converge as `s → ∞` to a one-periodic orbit `x_q` of `Hb q`, the same for all
`k`, at each end `q ≠ 1`, with integrable area density in the end coordinates of `0` and change of
capped action at most `A`. Write `E = A + Bb 1 + ∑ r, Bb r`. Then along a subsequence `φ`:

* the neck lengths converge to some `L₀ ∈ C`, and the solutions converge, off a finite set `Z ⊆ S₀`,
  to a `C³` solution `v` of the limit datum `K_{L₀}` on all of `S₀`, with every property of the
  compactness theorem of the family: bubbling masses `m z ≥ δ` at the points of `Z`, `C¹`
  convergence off `Z`, and energy of `v` over `S₀` plus the masses at most `E`;
* along every end `q ≠ 1` there are heights `σ i n`, `i < N`, above `max T₀ 2 + 1`, escaping along
  the end and drifting apart, at which the energy of `u_(φ n) ∘ φ'_q` concentrates, with the window
  conditions of `exists_pos_forall_exists_strictMono_levels_positiveEndChart` for the constants
  `δ_q` and `ℓ_q`, and levels `w i`, `C³` Floer cylinders of `H'_q(t) dt` and `J_q(±t)` on the whole
  plane of energy at most `E`, to which the ends translated by the heights converge off finite sets
  `Z i` with `#(Z i) * κ_q ≤ E`;
* the levels run between orbits `γ 0, …, γ N` of `H'_q`, where `γ N` is the asymptotic orbit
  `t ↦ x_q(±t)` of the solutions read in `φ'_q`, and the chain starts at the end orbit of the
  limit: the loops `t ↦ v(φ'_q(s, t))` converge to `γ 0` as `s → ∞`, pointwise in `M` and
  uniformly after applying `e`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_capping
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) → ∃ κ > 0, ∀ L ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J L z x v))
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, q ≠ one → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (y 0))
    (hnd' : ∀ q, q ≠ one → ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ δ' ℓ κ : {q : Puncture // q ≠ one} → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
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
      (∀ q, q ≠ one → x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) →
      (∀ q, q ≠ one → ∀ k t,
        Tendsto (fun s ↦ u k (endChart q (q.endSign * s, t))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x zero t)) - (∫ t in 0..1, Hb inf t (x inf t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v {z | equivRealProdCLM.symm z ≠ 0} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0},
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
          {z | equivRealProdCLM.symm z ≠ 0} ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤
          A + Bb one + ∑ r, Bb r ∧
        ∀ q (hq : q ≠ one), ∃ N : ℕ, ∃ σ : Fin N → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' ⟨q, hq⟩) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ ⟨q, hq⟩) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ ⟨q, hq⟩) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' ⟨q, hq⟩)) ∧
          ∃ (γ : Fin (N + 1) → ℝ → M) (Zq : Fin N → Finset (ℝ × ℝ)) (w : Fin N → ℝ × ℝ → M),
            γ (Fin.last N) = (fun t ↦ x q (q.endSign * t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ ⟨q, hq⟩ ≤ A + Bb one + ∑ r, Bb r ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                  (Jq q (q.endSign * y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i)) (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i) y ≤ A + Bb one + ∑ r, Bb r ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  -- The limit on `S₀` and its end orbits.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_capping_ne_zero hHb
      hHbs hBb hW hC hC₄ hCW hJ hJt hJc hJe he he_inj hde hnd
  -- The chains of levels along the two ends.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_capping
      hω hHb hHbs hBb hC₄ hCW hJ hJt hJe he he_inj hde hnd'
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun L u x A hLC hu hfl hx hux hAr hA ↦ ?_⟩
  obtain ⟨φ, hφ, hends⟩ := hlev hLC hu hfl hx hux hAr hA
  -- The asymptotic orbits in the end coordinates of `0`, in which the capped action is measured.
  have hx₀ (k : ℕ) := tendsto_endChart_zero_of_forall_tendsto_endChart fun q hq ↦ hux q hq k
  -- Along `φ`, a further subsequence `ψ` converges on `S₀` off the bubbling points.
  obtain ⟨ψ, hψ, L₀, hL₀, hLψ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, hend⟩ := hlim (L := fun k ↦ L (φ k)) (u := fun k ↦ u (φ k)) (fun k ↦ hLC _)
      (fun k ↦ hu _) (fun k ↦ hfl _) (fun k t ↦ (hx₀ _ t).1) (fun k t ↦ (hx₀ _ t).2)
      (fun k ↦ hAr _) fun k ↦ hA _
  -- The limit extends across the bubbling points to a solution `v'` on all of `S₀`.
  obtain ⟨v', hv'v, hv', hconv', hpt', hv'fl, hint_v', hm', hmE'⟩ :=
    exists_contMDiffOn_limit_capping hω hHb hHbs (hC₄ hL₀) rfl rfl rfl (fun α ↦
      contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun q hq ↦ ⟨hCW ⟨hL₀, hq.1⟩, hq.2⟩)
      (hJt L₀ hL₀) he.continuous he_inj hZ hv hvfl hint_v hconv hpt hm hmE
  -- Each chain starts at the end orbit of `v`, which is that of `v'` since the end leaves `Z`.
  refine ⟨φ ∘ ψ, hφ.comp hψ, L₀, hL₀, hLψ, Z, v', m, hZ, hconc, hv', hconv', hpt',
    fun α ↦ tendstoLocallyUniformlyOn_fderiv_extChartAt_comp_congr hv'v (hdconv α), hv'fl,
    hint_v', hδm, hm', hmE', hends hψ hpt' fun q hq ↦ ?_⟩
  obtain ⟨y, hy, hyu, hyp⟩ := hend q hq
  refine ⟨y, hy, hyu.comp_and_tendsto_congr hyp ?_⟩
  filter_upwards [eventually_positiveEndChart_mem_sdiff q Z] with s hs t
  rw [endChart_eq_positiveEndChart]
  exact (hv'v _ ⟨(mem_thricePuncturedSphereReal_iff.1 (hs _).1).1, (hs _).2⟩).eq_of_nhds

/-- **Solutions of the capping family converge to a broken configuration with bubble trees.** Let
`ω`, `Hb`, `K_L`, `J_L`, `C`, `W`, `T₀`, `J_q` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_capping`, except that the
structures `J_L(z, ·)` are tamed by `ω` at every point `(L, z)` of `W` with `z ∈ S₀` and uniformly
tame with respect to `e` over the compact subsets of `W` lying over `S₀`, and let moreover every
frozen structure `J_L(z, ·)`, `L ∈ C`, `z ∈ S₀`, be a smooth almost complex structure. Then the
conclusions of that theorem hold along one subsequence `φ`, together with:

* the number of bubbling points is bounded by the energy: `#Z * δ ≤ A + Bb 1 + ∑ r, Bb r`;
* every `z ∈ Z` carries a bubble tree of mass `m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) along
  `u ∘ φ`, for the energies of the data at the neck lengths `L_(φ n)` and the smooth structure
  `J_{L₀}(z, ·)` frozen at the limit neck length and at `z`, with a mass gap `η > 0`;
* every bubbling point `z = (s, t) ∈ Z i` of every level `w i` along an end `q ≠ 1` carries a mass
  `μ i z ≥ κ_q`: for small `ε > 0` the energies over `B_ε(z)` of the ends `u_(φ n) ∘ φ'_q`
  translated by the height `σ i n` converge to `μ i z` plus the energy of `w i` over the disc, and
  `∫_{ℝ × [0, 1)} ρ(w i) + ∑ μ i z ≤ A + Bb 1 + ∑ r, Bb r`;
* every such `z` carries a bubble tree of mass `μ i z` along these translated ends, for the smooth
  end structure `J_q(±t)` frozen at `z`, with a mass gap `η > 0`.

So the limit on `S₀`, its bubble trees, the chains of Floer cylinders along the two ends and the
bubble trees on their levels are all found along the same subsequence. The rescalings at a
bubbling point of `S₀` read the data at neck lengths near `L₀`, possibly outside `C`, which is why
taming is assumed on `W`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_capping
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, equivRealProdCLM.symm q.2 ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 0) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J L z x v = J₀ x v)
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, q ≠ one → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (y 0))
    (hnd' : ∀ q, q ≠ one → ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ δ' ℓ κ : {q : Puncture // q ≠ one} → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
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
      (∀ q, q ≠ one → x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) →
      (∀ q, q ≠ one → ∀ k t,
        Tendsto (fun s ↦ u k (endChart q (q.endSign * s, t))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x zero t)) - (∫ t in 0..1, Hb inf t (x inf t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧ Z.card * δ ≤ A + Bb one + ∑ r, Bb r ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v {z | equivRealProdCLM.symm z ≠ 0} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0},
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
          {z | equivRealProdCLM.symm z ≠ 0} ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤
          A + Bb one + ∑ r, Bb r ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J L₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I)
            J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        ∀ q (hq : q ≠ one), ∃ N : ℕ, ∃ σ : Fin N → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' ⟨q, hq⟩) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ ⟨q, hq⟩) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ ⟨q, hq⟩) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' ⟨q, hq⟩)) ∧
          ∃ (γ : Fin (N + 1) → ℝ → M) (Zq : Fin N → Finset (ℝ × ℝ)) (w : Fin N → ℝ × ℝ → M)
            (μ : Fin N → ℝ × ℝ → ℝ),
            γ (Fin.last N) = (fun t ↦ x q (q.endSign * t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ ⟨q, hq⟩ ≤ A + Bb one + ∑ r, Bb r ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                  (Jq q (q.endSign * y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i)) (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Zq i, κ ⟨q, hq⟩ ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                    (fun w ↦ u (φ n) (positiveEndChart q (w + (σ i n, 0)))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i) y) + ∑ z ∈ Zq i, μ i z ≤
                A + Bb one + ∑ r, Bb r ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jq q (q.endSign * z.2) x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                  (fun _ w ↦ positiveEndHamiltonian Hb q w.2) J₀ e η
                  (fun n w ↦ u (φ n) (positiveEndChart q (w + (σ i n, 0))))
                  (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  have hJtC (L : ℝ) (hL : L ∈ C) (z : ℝ × ℝ) (hz : equivRealProdCLM.symm z ≠ 0) :=
    hJt (L, z) (hCW ⟨hL, hz⟩) hz
  -- The limit on `S₀` with the masses of its bubbling points and a bubble tree at each of them.
  obtain ⟨δ, hδ, hlim⟩ := hω.exists_pos_forall_exists_isBubbleTree_off_finset_capping_ne_zero hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) hBb hW hC hC₄ hCW (fun α ↦ (hJ α).of_le (by norm_num))
    hJt hJc hJ₀ hJe he he_inj
  -- The chains of levels along the two ends, with bubble trees on the levels.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_of_tendsto_capping
      hω hHb hHbs hBb hC₄ hCW hJ hJtC hJ₀ hJe he he_inj hde hnd'
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun L u x A hLC hu hfl hx hux hAr hA ↦ ?_⟩
  obtain ⟨φ, hφ, hends⟩ := hlev hLC hu hfl hx hux hAr hA
  -- The asymptotic orbits in the end coordinates of `0`, in which the capped action is measured.
  have hx₀ (k : ℕ) := tendsto_endChart_zero_of_forall_tendsto_endChart fun q hq ↦ hux q hq k
  -- Along `φ`, a further subsequence `ψ` converges on `S₀` off the bubbling points, which carry
  -- bubble trees.
  obtain ⟨ψ, hψ, L₀, hL₀, hLψ, Z, v, m, hZ, hcard, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v,
    hδm, hm, hmE, htree⟩ := hlim (L := fun k ↦ L (φ k)) (u := fun k ↦ u (φ k)) (fun k ↦ hLC _)
      (fun k ↦ hu _) (fun k ↦ hfl _) (fun k t ↦ (hx₀ _ t).1) (fun k t ↦ (hx₀ _ t).2)
      (fun k ↦ hAr _) fun k ↦ hA _
  -- The limit extends across the bubbling points to a solution `v'` on all of `S₀`.
  obtain ⟨v', hv'v, hv', hconv', hpt', hv'fl, hint_v', hm', hmE'⟩ :=
    exists_contMDiffOn_limit_capping hω hHb hHbs (hC₄ hL₀) rfl rfl rfl (fun α ↦
      contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun q hq ↦ ⟨hCW ⟨hL₀, hq.1⟩, hq.2⟩)
      (hJtC L₀ hL₀) he.continuous he_inj hZ hv hvfl hint_v hconv hpt hm hmE
  -- The limit `v'` converges along each whole end `q ≠ 1` to an orbit of `Hb q`, as the slice
  -- `L = L₀` of the structures is `C³` in charts and uniformly tame over compact parts of `S`.
  have hJL₀ (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α (J L₀))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun w hw ↦
      ⟨hCW ⟨hL₀, (mem_thricePuncturedSphereReal_iff.1 hw.1).1⟩, hw.2⟩
  have hJcL₀ (D : Set (ℝ × ℝ)) (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) :=
    (hJc _ (isCompact_singleton.prod hD) ((Set.prod_mono (singleton_subset_iff.2 hL₀)
      fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 (hDS hz)).1).trans hCW)
      fun p hp ↦ (mem_thricePuncturedSphereReal_iff.1 (hDS hp.2)).1).imp
        fun _ h ↦ And.intro h.1 fun z hz ↦ h.2 (L₀, z) ⟨rfl, hz⟩
  have hend (q : Puncture) (hq : q ≠ one) :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_capping_off_finset
      (Z := Z) hq hHb hHbs (hC₄ hL₀) he he_inj hde hJL₀ hJcL₀ (hJe L₀ hL₀ q) (hnd q hq)
      ((hv'.mono sdiff_subset).of_le (by norm_num)) (fun y hy ↦ hv'fl y hy.1)
      (hint_v'.mono_set sdiff_subset).lintegral_lt_top.ne
  -- Each chain starts at the end orbit of `v'`.
  exact ⟨φ ∘ ψ, hφ.comp hψ, L₀, hL₀, hLψ, Z, v', m, hZ, hcard, hconc, hv', hconv', hpt',
    fun α ↦ tendstoLocallyUniformlyOn_fderiv_extChartAt_comp_congr hv'v (hdconv α), hv'fl,
    hint_v', hδm, hm', hmE', htree, hends hψ hpt' hend⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
