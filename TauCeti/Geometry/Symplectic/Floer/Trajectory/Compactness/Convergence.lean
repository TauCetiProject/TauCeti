/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.EnergyCount
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
import TauCeti.Geometry.Symplectic.Floer.Breaking.Chain
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.EndAction
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Order.Interval.Finite
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Floer cylinders in a weakly exact manifold converge to broken trajectories

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold, and let `H` be a smooth Hamiltonian of period one in time all of
whose one-periodic orbits are nondegenerate. This file proves **Floer's compactness theorem up to
breaking** for the Floer cylinders between two fixed orbits `x₀` and `x₁`: smooth solutions `u_k` of
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` of period one in `t`, of bounded energy, with a capped loop,
not stationary, whose loops converge to `x₀` as `s → -∞` and to `x₁` as `s → ∞` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`).
Along a subsequence there are `ℓ + 1` levels `g_0, …, g_ℓ`, shifts `τ_j k` and one-periodic orbits
`x₀ = y_0, y_1, …, y_(ℓ+1) = x₁` such that:

* the translates `(s, t) ↦ u_k(s + τ_j k, t)` converge to `g_j`, locally uniformly after an
  injective immersion `e : M → F`, such as a Whitney embedding, pointwise in `M` and in `C¹` in
  every extended chart, and the shifts of consecutive levels drift apart,
  `τ_(j+1) k - τ_j k → ∞`;
* each level `g_j` is a nonstationary `C²` Floer cylinder whose loops converge to `y_j` as
  `s → -∞` and to `y_(j+1)` as `s → ∞`, uniformly after `e`.

The sizes of loops are measured after `e`, as in the rest of the compactness theory on a manifold;
since `e` is injective, the orbits `y_j` themselves are determined.

The proof assembles the levels from the results on single levels. In a weakly exact manifold no
sphere bubbles off. The action `A_H` of contractible loops decreases along each `u_k`, from a
critical value at `s = -∞` to a critical value at `s = ∞`, the actions of one-periodic orbits with
caps (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact`). There are
finitely many critical values, since there are finitely many nondegenerate orbits (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`finite_periodicSolutions_hamiltonianVectorField`), so along a subsequence all `u_k` run between
the same critical values `a₀ > a₁`; they differ because the `u_k` are not stationary. Choose
regular values `c_0 > ⋯ > c_m` strictly between them, with exactly one critical value between
consecutive ones and none other than `a₀` in `[c_0, a₀]` or than `a₁` in `[a₁, c_m]`
(`Set.Finite.exists_strictMono_notMem_inter_Icc_eq_singleton`). Normalizing
each `u_k` at the loops of action `c_i` gives, along a subsequence, a nonstationary limit `g_i`
(`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`), and each `g_i`
converges at its ends to periodic orbits
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates`). Two consecutive
limits are either translates of each other, when their shifts stay a bounded distance apart, or
consecutive levels joined at an orbit, when the shifts drift apart
(`exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_isWeaklyExact`); the first limit
starts at `x₀` and the last ends at `x₁` (`tendstoUniformlyOn_atBot_of_isWeaklyExact`,
`tendstoUniformlyOn_atTop_of_isWeaklyExact`). Keeping one limit out of each run of translates gives
the levels (`TauCeti.Floer.exists_levels`). The vector-space version of the theorem, with the
action of a symplectic vector space, is
`TauCeti.SymplecticForm.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_floer`.

That the energies of the levels add up to the energy of the `u_k` is not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`: a sequence of
  nonstationary Floer cylinders of bounded energy between two fixed orbits in a closed weakly exact
  manifold has a subsequence converging to a broken trajectory between them.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, §3.1, on compactness up to breaking.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

variable (ω H J e) in
/-- A level of the sequence `u` at the shifts `σ`: a nonstationary `C²` Floer cylinder `g` of period
one in `t`, with integrable energy density over the strip, to which the translates
`(s, t) ↦ u_k(s + σ_k, t)` converge locally uniformly after `e`, pointwise in `M` and in `C¹` in
every extended chart. -/
private structure IsLevel (u : ℕ → ℝ × ℝ → M) (σ : ℕ → ℝ) (g : ℝ × ℝ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g
  periodic : ∀ s t, g (s, t + 1) = g (s, t)
  tendstoLocallyUniformly :
    TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop
  tendsto : ∀ z, Tendsto (fun k ↦ u k (z + (σ k, 0))) atTop (𝓝 (g z))
  tendstoLocallyUniformlyOn_fderiv : ∀ α, TendstoLocallyUniformlyOn
    (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
    (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)
  floer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap
  integrableOn : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
    (univ ×ˢ Ico 0 1)
  nonstationary : ∃ s t, g (s, t) ≠ g (0, t)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- A level of a sequence is a level of each of its subsequences. -/
private theorem IsLevel.comp {u : ℕ → ℝ × ℝ → M} {σ : ℕ → ℝ} {g : ℝ × ℝ → M}
    (h : IsLevel ω H J e u σ g) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsLevel ω H J e (u ∘ ψ) (σ ∘ ψ) g := by
  obtain ⟨hg, hgper, hconv, hpt, hd, hgfl, hgint, hns⟩ := h
  exact ⟨hg, hgper, hconv.comp_tendsto hψ.tendsto_atTop, fun z ↦ (hpt z).comp hψ.tendsto_atTop,
    fun α ↦ (hd α).comp_tendsto hψ.tendsto_atTop, hgfl, hgint, hns⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- Two limits of translates of the same sequence, at shifts whose differences converge to `δ`, are
translates of each other by `δ`. -/
private theorem eq_comp_add_of_tendsto_sub (he : Continuous e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} {σ σ' : ℕ → ℝ} {g g' : ℝ × ℝ → M} (hg : Continuous g)
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hpt' : ∀ z, Tendsto (fun k ↦ u k (z + (σ' k, 0))) atTop (𝓝 (g' z))) {δ : ℝ}
    (hδ : Tendsto (fun k ↦ σ' k - σ k) atTop (𝓝 δ)) (z : ℝ × ℝ) :
    g' z = g (z + (δ, 0)) := by
  refine he_inj (tendsto_nhds_unique (((he.tendsto _).comp (hpt' z)).congr fun k ↦ ?_)
    (hconv.tendsto_comp (he.comp hg).continuousAt
      (tendsto_const_nhds.add (hδ.prodMk_nhds tendsto_const_nhds))))
  simp only [Function.comp_apply]
  congr 2
  ext <;> simp [add_assoc]

/-- **The end actions of a sequence of Floer cylinders.** Along a subsequence, the actions of the
loops of nonstationary Floer cylinders `u_k` of finite energy all tend to the same critical value
`a₀` at `s → -∞` and to the same critical value `a₁ < a₀` at `s → ∞`, when the critical values form
a finite set. -/
private theorem exists_subseq_tendsto_contractibleLoopAction [T2Space M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (hfin : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}).Finite)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    (hns : ∀ k, ∃ s t, u k (s, t) ≠ u k (0, t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a₀ ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      ∃ a₁ ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      a₁ < a₀ ∧ ∀ n,
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (φ n) (s, t)) atBot (𝓝 a₀) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (φ n) (s, t)) atTop (𝓝 a₁) := by
  set C := contractibleLoopAction ω.val H ''
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}
  have hH₃ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H) := hH.of_le (by norm_num)
  have hJ₂ (α : M) := (hJ α).of_le (m := 2) (by norm_num)
  -- Each cylinder runs from a critical value at `s = -∞` to a critical value at `s = ∞`.
  choose x₀ hx₀ hx₀c h₀ using fun k ↦
    exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact hω hωe hH₃
      hHper hJ₂ hJper hJt hJ₀ (hu k) (hper k) (hfl k) (hint k) (hcap k)
  choose x₁ hx₁ hx₁c h₁ using fun k ↦
    exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact hω hωe hH₃
      hHper hJ₂ hJper hJt hJ₀ (hu k) (hper k) (hfl k) (hint k) (hcap k)
  -- The pairs of end actions range over a finite set, so one pair occurs infinitely often.
  have := (hfin.prod hfin).to_subtype
  obtain ⟨⟨⟨a₀, a₁⟩, ha₀, ha₁⟩, hp⟩ := Finite.exists_infinite_fiber fun k ↦
    (⟨(contractibleLoopAction ω.val H (x₀ k), contractibleLoopAction ω.val H (x₁ k)),
      ⟨x₀ k, ⟨hx₀ k, hx₀c k⟩, rfl⟩, ⟨x₁ k, ⟨hx₁ k, hx₁c k⟩, rfl⟩⟩ : ↥(C ×ˢ C))
  obtain ⟨φ, hφ, hφp⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hp))
  have hends (n : ℕ) : contractibleLoopAction ω.val H (x₀ (φ n)) = a₀ ∧
      contractibleLoopAction ω.val H (x₁ (φ n)) = a₁ :=
    Prod.ext_iff.1 (congrArg Subtype.val (Set.mem_singleton_iff.1 (hφp n)))
  have hlim (n : ℕ) :
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (φ n) (s, t)) atBot (𝓝 a₀) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (φ n) (s, t)) atTop (𝓝 a₁) := by
    rw [← (hends n).1, ← (hends n).2]
    exact ⟨h₀ (φ n), h₁ (φ n)⟩
  refine ⟨φ, hφ, a₀, ha₀, a₁, ha₁, ?_, hlim⟩
  -- The actions along `u_k` lie between `a₁` and `a₀`; if these agreed, `u_k` would be stationary.
  have hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hH.of_le (by norm_num)
  have hu₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u (φ 0)) := (hu _).of_le (by simp)
  have hanti := hω.antitone_contractibleLoopAction hωe hH₁ hJt hu₂ (hper _) (hfl _) (hcap _)
  have hlo (r : ℝ) := hanti.le_of_tendsto (hlim 0).2 r
  have hhi (r : ℝ) := hanti.ge_of_tendsto (hlim 0).1 r
  by_contra! hle
  obtain ⟨s, t, hst⟩ := hns (φ 0)
  exact hst (hω.forall_apply_eq_of_forall_contractibleLoopAction_eq hωe hH₁ hu₂ (hper _)
    (fun z ↦ J z.2 (u (φ 0) z)) (fun _ _ ↦ hJt _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl _ z)) (hcap _)
    (fun r ↦ le_antisymm ((hhi r).trans (hle.trans (hlo 0))) ((hhi 0).trans (hle.trans (hlo r))))
    s t)

/-- A Fin-indexed family of sequences of shifts, increasing in the index, has a common subsequence
along which the difference of each two consecutive shifts converges or tends to infinity. -/
private theorem exists_subseq_forall_tendsto_or {m : ℕ} {σ : Fin (m + 1) → ℕ → ℝ}
    (hσ : ∀ (i : Fin m) n, σ i.castSucc n ≤ σ i.succ n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i : Fin m,
      (∃ δ, Tendsto (fun n ↦ σ i.succ (ψ n) - σ i.castSucc (ψ n)) atTop (𝓝 δ)) ∨
        Tendsto (fun n ↦ σ i.succ (ψ n) - σ i.castSucc (ψ n)) atTop atTop := by
  obtain ⟨ψ, hψ, h⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun (i : Fin m) ψ ↦
      (∃ δ, Tendsto (fun n ↦ σ i.succ (ψ n) - σ i.castSucc (ψ n)) atTop (𝓝 δ)) ∨
        Tendsto (fun n ↦ σ i.succ (ψ n) - σ i.castSucc (ψ n)) atTop atTop)
    (fun i _ ψ _ ↦ by
      by_cases hgap : Tendsto (fun n ↦ σ i.succ (ψ n) - σ i.castSucc (ψ n)) atTop atTop
      · exact ⟨id, strictMono_id, Or.inr hgap⟩
      -- Otherwise the nonnegative differences are frequently bounded, so a subsequence converges.
      simp only [tendsto_atTop, not_forall, not_eventually, not_le] at hgap
      obtain ⟨N, hN⟩ := hgap
      obtain ⟨δ, -, φ, hφ, hδ⟩ := (isCompact_Icc (a := 0) (b := N)).tendsto_subseq'
        (x := fun n ↦ σ i.succ (ψ n) - σ i.castSucc (ψ n))
        (hN.mono fun n hn ↦ ⟨sub_nonneg.2 (hσ i _), hn.le⟩)
      exact ⟨φ, hφ, Or.inl ⟨δ, hδ⟩⟩)
    fun i _ ψ ψ' hψ' h ↦ h.imp (fun ⟨δ, hδ⟩ ↦ ⟨δ, hδ.comp hψ'.tendsto_atTop⟩)
      fun h ↦ h.comp hψ'.tendsto_atTop
  exact ⟨ψ, hψ, fun i ↦ h i (Finset.mem_univ i)⟩

variable [NormedSpace ℝ F]

/-- **The levels at regular action values.** Let `u_k` be Floer cylinders of bounded energy as in
`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`, one loop of each having
a cap, whose actions all tend to the critical value `a₀` at `s → -∞` and to the critical value
`a₁ < a₀` at `s → ∞`, the critical values forming a finite set `C`. Then there are values
`c_0, …, c_m`, chosen regular and decreasing, such that no point of `C` other than `a₀` lies in
`[c_0, a₀]`, none other than `a₁` in `[a₁, c_m]`, and at most one in each `[c_(i+1), c_i]`; shifts
`σ_i k` at which
the loop of `u_k` has action `c_i`; and a subsequence along which the translates at each `σ_i`
converge to a level `g_i`, and the differences of consecutive shifts converge or tend to
infinity. -/
private theorem exists_subseq_levels
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hfin : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}).Finite)
    {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₀ a₁ : ℝ}
    (ha₀ : a₀ ∈ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (ha₁ : a₁ ∈ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hlt : a₁ < a₀)
    (hends : ∀ k,
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atBot (𝓝 a₀) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁)) :
    ∃ m : ℕ, ∃ c : Fin (m + 1) → ℝ,
      contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
          Icc (c 0) a₀ ⊆ {a₀} ∧
      contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
          Icc a₁ (c (Fin.last m)) ⊆ {a₁} ∧
      (∀ i : Fin m, (contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
          Icc (c i.succ) (c i.castSucc)).Subsingleton) ∧
      ∃ σ : Fin (m + 1) → ℕ → ℝ,
        (∀ i k, contractibleLoopAction ω.val H (fun t ↦ u k (σ i k, t)) = c i) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : Fin (m + 1) → ℝ × ℝ → M,
        (∀ i, IsLevel ω H J e (u ∘ ψ) (σ i ∘ ψ) (g i)) ∧
        ∀ i : Fin m, (∃ δ, Tendsto (fun n ↦ σ i.succ (ψ n) - σ i.castSucc (ψ n)) atTop (𝓝 δ)) ∨
          Tendsto (fun n ↦ σ i.succ (ψ n) - σ i.castSucc (ψ n)) atTop atTop := by
  have hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hH.of_le (by norm_num)
  have hu₂ (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k) := (hu k).of_le (by simp)
  have hper₂ (k : ℕ) (z : ℝ × ℝ) : u k (z.1, z.2 + 1) = u k z := hper k z.1 z.2
  -- Regular values `b 0 < ⋯ < b m` separating the critical values in `[a₁, a₀]`, taken in
  -- decreasing order, since the action decreases along the cylinders.
  obtain ⟨m, b, hb, hbC, hb0, hbm, h0, h1, hgaps⟩ :=
    hfin.exists_strictMono_notMem_inter_Icc_eq_singleton ha₁ ha₀ hlt
  set c : Fin (m + 1) → ℝ := fun i ↦ b i.rev with hc_def
  have hc : StrictAnti c := hb.comp_strictAnti Fin.rev_strictAnti
  -- Each `u_k` has a loop of action `c i`, by the intermediate value theorem.
  have hσ (i : Fin (m + 1)) (k : ℕ) :
      ∃ σ, contractibleLoopAction ω.val H (fun t ↦ u k (σ, t)) = c i := by
    have hlo : a₁ < c i := hb0.trans_le (hb.monotone (Fin.zero_le _))
    have hhi : c i < a₀ := (hb.monotone (Fin.le_last _)).trans_lt hbm
    obtain ⟨s, hs⟩ := ((hends k).1.eventually (lt_mem_nhds hhi)).exists
    obtain ⟨s', hs'⟩ := ((hends k).2.eventually (gt_mem_nhds hlo)).exists
    obtain ⟨σ, -, hσ⟩ := hω.exists_mem_uIcc_contractibleLoopAction_eq hωe hH₁ (hu₂ k) (hper₂ k)
      (hcap k) hs.le hs'.le
    exact ⟨σ, hσ⟩
  choose σ hσ using hσ
  -- Along each cylinder the action decreases, so the shifts increase with `i`.
  have hσmono (i : Fin m) (k : ℕ) : σ i.castSucc k ≤ σ i.succ k := by
    by_contra! h
    have hA := hω.antitone_contractibleLoopAction hωe hH₁ hJt (hu₂ k) (hper k) (hfl k) (hcap k) h.le
    simp only [hσ] at hA
    exact (hc Fin.castSucc_lt_succ).not_ge hA
  -- Along one subsequence the translates at every `σ i` converge to a level.
  obtain ⟨φ, hφ, hlev⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun i ψ ↦ ∃ g, IsLevel ω H J e (u ∘ ψ) (σ i ∘ ψ) g)
    (fun i _ ψ _ ↦ by
      obtain ⟨φ, g, hφ, hg, hgper, hconv, hpt, hd, hgfl, hgint, -, -, -, hns⟩ :=
        hω.exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction hωe
          (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJper hJt hJ₀ he
          he_inj (u := u ∘ ψ) (σ := σ i ∘ ψ) (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _)
          (fun _ ↦ hint _) (fun _ ↦ hE _)
          (fun _ ↦ exists_isCap_of_exists_isCap (hu₂ _) (hper₂ _) (hcap _) _) (hbC i.rev)
          (by simp only [Function.comp_apply, hσ]; exact tendsto_const_nhds)
      exact ⟨φ, hφ, g, hg, hgper, hconv, hpt, hd, hgfl, hgint, hns⟩)
    fun i _ ψ ψ' hψ' ⟨g, hg⟩ ↦ ⟨g, hg.comp hψ'⟩
  choose g hg using fun i ↦ hlev i (Finset.mem_univ i)
  -- Along a further subsequence the differences of consecutive shifts converge or diverge.
  obtain ⟨ψ, hψ, hgap⟩ := exists_subseq_forall_tendsto_or (σ := fun i n ↦ σ i (φ n))
    fun i n ↦ hσmono i _
  refine ⟨m, c, ?_, ?_, fun i ↦ ?_, σ, hσ, φ ∘ ψ, hφ.comp hψ, g, fun i ↦ (hg i).comp hψ, hgap⟩
  · simpa [hc_def] using h1.subset
  · simpa [hc_def] using h0.subset
  · obtain ⟨c', hc'⟩ := hgaps i.rev
    simp only [hc_def, Fin.rev_succ, Fin.rev_castSucc, hc']
    exact subsingleton_singleton

variable [FiniteDimensional ℝ F]

/-- **Consecutive limits are translates or meet at an orbit.** Let `g` and `g'` be levels of `u` at
shifts `σ_k` and `σ'_k` at which the loops of `u_k` have actions `b` and `b'`, with at most one
critical value in `[b', b]`, and let the loops of `g` converge to the loop `x` as `s → ∞`,
uniformly on one period after `e`. If the differences `σ'_k - σ_k` converge, then `g'` starts
wherever `g` does; if they tend to infinity, then `g'` starts at `x`. -/
private theorem translate_or_meet [T2Space M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {σ σ' : ℕ → ℝ} {b b' : ℝ}
    (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hb' : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ' k, t)) = b')
    (hspec : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b' b).Subsingleton)
    {g g' : ℝ × ℝ → M} (hg : IsLevel ω H J e u σ g) (hg' : IsLevel ω H J e u σ' g')
    {x : ℝ → M} (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (e ∘ x) atTop (Icc 0 1))
    (h : (∃ δ, Tendsto (fun k ↦ σ' k - σ k) atTop (𝓝 δ)) ∨
      Tendsto (fun k ↦ σ' k - σ k) atTop atTop) :
    ((∃ δ, Tendsto (fun k ↦ σ' k - σ k) atTop (𝓝 δ)) ∧
        ∀ y : ℝ → M, TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (e ∘ y) atBot (Icc 0 1) →
          TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (e ∘ y) atBot (Icc 0 1)) ∨
      (Tendsto (fun k ↦ σ' k - σ k) atTop atTop ∧
        TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (e ∘ x) atBot (Icc 0 1)) := by
  obtain ⟨hg₂, hgper, hconv, -, hd, hgfl, hgint, -⟩ := hg
  obtain ⟨hg'₂, hg'per, hconv', hpt', hd', hg'fl, hg'int, -⟩ := hg'
  rcases h with ⟨δ, hδ⟩ | hσ
  · -- Converging shifts: `g'` is a translate of `g`, so it starts wherever `g` does.
    have heq := eq_comp_add_of_tendsto_sub he.continuous he_inj hg₂.continuous hconv hpt' hδ
    refine Or.inl ⟨⟨δ, hδ⟩, fun y hy U hU ↦ ?_⟩
    filter_upwards [(tendsto_atBot_add_const_right atBot δ tendsto_id).eventually (hy U hU)]
      with s hs t ht
    simpa [heq] using hs t ht
  · -- Diverging shifts: the end loop of `g` is the start loop of `g'`, a single loop `z` of `F`.
    obtain ⟨z, hz, hz'⟩ :=
      exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_isWeaklyExact hω hωe hH
        hHper hJ hJper hJt hJ₀ he he_inj hde hc hJc hiso (fun k ↦ (hu k).of_le (by simp)) hper hfl
        hcap hσ hb hb' hspec hg₂ hgper hconv hd hgfl hgint hg'₂ hg'per hconv' hd' hg'fl hg'int
    exact Or.inr ⟨hσ, hz'.congr_right fun t ht ↦
      tendsto_nhds_unique (hz.tendsto_at ht) (hgx.tendsto_at ht)⟩

/-- A finite-energy Floer cylinder `v` in a closed manifold converges at each end to a one-periodic
orbit, uniformly after `e`, when all one-periodic orbits are nondegenerate. -/
private theorem exists_mem_periodicSolutions_tendstoUniformly_atBot_and_atTop
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v)
      (univ ×ˢ Ico 0 1)) :
    (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot) ∧
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop := by
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  obtain ⟨x₀, hx₀, h₀, -⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hcyl α).1) he he_inj hde hc hJc hnd (Z := ∅)
      hv.contMDiffOn hvper (fun y _ ↦ hvfl y) hvint
  obtain ⟨x₁, hx₁, h₁, -⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hcyl α).1) he he_inj hde hc hJc hnd (Z := ∅)
      hv.contMDiffOn hvper (fun y _ ↦ hvfl y) hvint
  exact ⟨⟨x₀, hx₀, h₀⟩, x₁, hx₁, h₁⟩

/-- The loops to which a finite-energy Floer cylinder `v` converges at its two ends, uniformly after
the injective `e`, are one-periodic orbits, when all one-periodic orbits are nondegenerate. -/
private theorem mem_periodicSolutions_of_tendstoUniformly
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v)
      (univ ×ˢ Ico 0 1)) {x₀ x₁ : ℝ → M}
    (hx₀ : TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x₀) atBot)
    (hx₁ : TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x₁) atTop) :
    x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  obtain ⟨⟨y₀, hy₀, hy₀v⟩, y₁, hy₁, hy₁v⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_atBot_and_atTop hω hH hHper hJ he he_inj hde hc
      hJc hnd hv hvper hvfl hvint
  -- Uniform limits are pointwise limits, which are unique, and `e` is injective.
  rw [show x₀ = y₀ from funext fun t ↦
      he_inj (tendsto_nhds_unique (hx₀.tendsto_at t) (hy₀v.tendsto_at t)),
    show x₁ = y₁ from funext fun t ↦
      he_inj (tendsto_nhds_unique (hx₁.tendsto_at t) (hy₁v.tendsto_at t))]
  exact ⟨hy₀, hy₁⟩

/-- **Floer–Gromov compactness up to breaking in a weakly exact manifold.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, as for the symplectic form of
a closed symplectically aspherical manifold, `H` a smooth Hamiltonian of period one in time all of
whose one-periodic orbits are nondegenerate, and `J_t` smooth almost complex structures, of period
one in `t`, tamed by `ω` and smooth in `t` in the charts of `M`. Let
`e : M → F` be an injective `C¹` immersion into a finite-dimensional normed space, such as a Whitney
embedding, with `c ‖d e v‖² ≤ ω(v, J_t v)` for some `c > 0`. Let `u_k` be smooth Floer cylinders,
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with integrable energy density over the
strip and energy at most `E₀`, one loop of each having a cap, not stationary, whose loops converge
uniformly after `e` to the loop `x₀` as `s → -∞` and to the loop `x₁` as `s → ∞`.

Then there are a subsequence `u (φ n)`, a number `ℓ + 1` of levels `g j`, shifts `τ j n` and
one-periodic orbits `x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` of `H`, such that:

* the translates `(s, t) ↦ u (φ n) (s + τ j n, t)` converge to `g j`, locally uniformly after `e`,
  pointwise in `M` and in `C¹` in every extended chart, and `τ (j + 1) n - τ j n → ∞`;
* each `g j` is a nonstationary `C²` Floer cylinder;
* the loops of `g j` converge uniformly after `e` to `y j` as `s → -∞` and to `y (j + 1)` as
  `s → ∞`. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    (hns : ∀ k, ∃ s t, u k (s, t) ≠ u k (0, t)) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ k, TendstoUniformly (fun s t ↦ e (u k (s, t))) (e ∘ x₀) atBot)
    (hx₁ : ∀ k, TendstoUniformly (fun s t ↦ e (u k (s, t))) (e ∘ x₁) atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z))) ∧
        ∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (τ j n, 0))))
          (fderiv ℝ (extChartAt I α ∘ g j)) atTop (g j ⁻¹' (extChartAt I α).source)) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (g j) ∧
        (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z).toLinearMap) ∧
        ∃ s t, g j (s, t) ≠ g j (0, t)) ∧
      ∀ j, TendstoUniformly (fun s t ↦ e (g j (s, t))) (e ∘ y j.castSucc) atBot ∧
        TendstoUniformly (fun s t ↦ e (g j (s, t))) (e ∘ y j.succ) atTop := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hH₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H) := hH.of_le (by norm_num)
  -- Nondegenerate orbits are finitely many and isolated.
  have hfin : (contractibleLoopAction ω.val H '' {x ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}).Finite :=
    ((hω.finite_periodicSolutions_hamiltonianVectorField hH₂ hnd).subset (sep_subset _ _)).image _
  have hiso (x) (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :=
    hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq hH₂ hx (hnd x hx)
  -- The end loops `x₀` and `x₁` of the cylinders are one-periodic orbits.
  obtain ⟨hx₀P, hx₁P⟩ := mem_periodicSolutions_of_tendstoUniformly hω hH hHper hJ he he_inj hde hc
    hJc hnd ((hu 0).of_le (by simp)) (hper 0) (hfl 0) (hint 0) (hx₀ 0) (hx₁ 0)
  -- Along a subsequence the cylinders run between the same critical values `a₀ > a₁`, and they
  -- have levels at regular values `c_0 > ⋯ > c_m` between them.
  obtain ⟨φ₀, hφ₀, a₀, ha₀, a₁, ha₁, hlt, hact⟩ := exists_subseq_tendsto_contractibleLoopAction hω
    hωe hH hHper hJ hJper hJt hJ₀ hfin hu hper hfl hint hcap hns
  obtain ⟨m, c', hc0, hcm, hcgap, σ, hσ, ψ, hψ, g, hg, hgap⟩ := exists_subseq_levels hω hωe hH
    hHper hJ hJper hJt hJ₀ he he_inj hfin (u := u ∘ φ₀) (fun _ ↦ hu _) (fun _ ↦ hper _)
    (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hE _) (fun _ ↦ hcap _) ha₀ ha₁ hlt hact
  -- The end orbits of the levels as `s → ∞`.
  choose xt hxt hgt using fun i ↦ (exists_mem_periodicSolutions_tendstoUniformly_atBot_and_atTop
    hω hH hHper hJ he he_inj hde hc hJc hnd ((hg i).contMDiff.of_le one_le_two) (hg i).periodic
    (hg i).floer (hg i).integrableOn).2
  -- The first level starts at `x₀` and the last one ends at `x₁`, on one period.
  have hstart := tendstoUniformlyOn_atBot_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt hJ₀ he
    he_inj hde hc hJc hiso (u := u ∘ φ₀ ∘ ψ) (fun _ ↦ (hu _).of_le (by simp)) (fun _ ↦ hper _)
    (fun _ ↦ hfl _) (fun _ ↦ hcap _) (fun n ↦ (hact (ψ n)).1) (fun _ ↦ (hx₀ _).tendstoUniformlyOn)
    (σ := σ 0 ∘ ψ) (fun n ↦ hσ 0 (ψ n)) hc0 (hg 0).contMDiff (hg 0).periodic
    (hg 0).tendstoLocallyUniformly (hg 0).tendstoLocallyUniformlyOn_fderiv (hg 0).floer
    (hg 0).integrableOn
  have hend := tendstoUniformlyOn_atTop_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt hJ₀ he
    he_inj hde hc hJc hiso (u := u ∘ φ₀ ∘ ψ) (fun _ ↦ (hu _).of_le (by simp)) (fun _ ↦ hper _)
    (fun _ ↦ hfl _) (fun _ ↦ hcap _) (fun n ↦ (hact (ψ n)).2) (fun _ ↦ (hx₁ _).tendstoUniformlyOn)
    (σ := σ (Fin.last m) ∘ ψ) (fun n ↦ hσ (Fin.last m) (ψ n)) hcm (hg _).contMDiff (hg _).periodic
    (hg _).tendstoLocallyUniformly (hg _).tendstoLocallyUniformlyOn_fderiv (hg _).floer
    (hg _).integrableOn
  -- Consecutive limits are translates or meet at an orbit; keep one out of each run of translates.
  obtain ⟨ℓ, r, y, hy0, hyl, hyP, hlev, hdiv, -⟩ := Floer.exists_levels
    (fun g x ↦ TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (e ∘ x) atBot (Icc 0 1))
    (fun g x ↦ TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (e ∘ x) atTop (Icc 0 1))
    (· ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) m (fun i n ↦ σ i (ψ n)) g
    x₀ x₁ hx₀P hx₁P hstart hend fun i ↦
      (translate_or_meet hω hωe hH hHper hJ hJper hJt hJ₀ he he_inj hde hc hJc hiso
        (u := u ∘ φ₀ ∘ ψ) (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _) (fun _ ↦ hcap _)
        (fun n ↦ hσ i.castSucc (ψ n)) (fun n ↦ hσ i.succ (ψ n)) (hcgap i) (hg _) (hg _)
        (hgt _).tendstoUniformlyOn (hgap i)).imp_right
        fun ⟨hdiv, hx⟩ ↦ ⟨hdiv, xt _, hxt _, (hgt _).tendstoUniformlyOn, hx⟩
  -- By periodicity in `t`, the convergence on one period is uniform in `t`.
  have hunif (j : Fin (ℓ + 1)) (i : Fin (ℓ + 2)) {l : Filter ℝ}
      (h : TendstoUniformlyOn (fun s t ↦ e (g (r j) (s, t))) (e ∘ y i) l (Icc 0 1)) :=
    Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc (fun s t ↦ by simp [(hg (r j)).periodic])
      (Periodic.comp (mem_periodicSolutions.1 (hyP i)).2 e) one_pos h
  exact ⟨φ₀ ∘ ψ, hφ₀.comp hψ, ℓ, fun j n ↦ σ (r j) (ψ n), fun j ↦ g (r j), y, hy0, hyl, hyP,
    fun j ↦ ⟨(hg (r j)).tendstoLocallyUniformly, (hg (r j)).tendsto,
      (hg (r j)).tendstoLocallyUniformlyOn_fderiv⟩, hdiv,
    fun j ↦ ⟨(hg (r j)).contMDiff, (hg (r j)).floer, (hg (r j)).nonstationary⟩,
    fun j ↦ ⟨hunif j _ (hlev j).1, hunif j _ (hlev j).2⟩⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
