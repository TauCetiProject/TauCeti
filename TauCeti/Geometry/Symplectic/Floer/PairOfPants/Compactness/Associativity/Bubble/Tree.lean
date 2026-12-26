/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A bubble tree at every bubbling point of the associativity family in a closed manifold

The associativity of the pair-of-pants product on homology compares the two compositions
`(x₁ x₂) x₃` and `x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` on spheres with three input ends at
the moving punctures `c τ i = associativityCenter f τ i`, `f = e^{-2πL} / 4`, and an output end at
`∞`. In a closed manifold `M`, a sequence of solutions `uₖ` for parameters `τₖ` in a compact window
`C`, of bounded topological energy, has a subsequence whose parameters converge to some `τ₀ ∈ C`
and which converges in `C¹`, off a finite set `Z` of bubbling points and the punctures of `τ₀`, to
a solution `v` of the limit datum; every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there
(`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).

This file proves that, when the structures `J_τ(z, ·)` are tamed by `ω` and uniformly tame near
the parameter window, and every frozen structure `J_τ(z, ·)` with `τ ∈ C` and `z` off the
punctures of `τ` is a smooth almost complex structure, a further subsequence carries at every
bubbling point `z ∈ Z` a bubble tree of mass `m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`): a finite
tree of spheres holomorphic for the structure `J_{τ₀}(z, ·)` frozen at the limit parameter and the
bubbling point, found by rescaling the solutions at `z` level by level, with a mass gap. The masses
are those of the energy theorem, so the energy lost at a bubbling point is the mass of the tree
attached there.

* `exists_strictMono_forall_mem_exists_isBubbleTree_associativityPerturbation`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: for solutions of the family at parameters `τₙ → τ₀`
  whose energies concentrate masses `m z > 0` at the points of a finite set `Z` off the punctures
  of `τ₀`, one subsequence carries a bubble tree of mass `m z` at every `z ∈ Z`.
* `exists_pos_forall_exists_isBubbleTree_subseq_off_finset_associativityPerturbation`, in the same
  namespace: Gromov–Floer compactness along the associativity family in a closed manifold, with a
  bubble tree at every bubbling point.

The domain of the solution `uₙ` is the plane minus the punctures of `τₙ`, which moves with `n`.
The pairs `(τ, z)` with `z` off the punctures of `τ` form an open set on which the family is
smooth, and it contains `{τ₀} × Z`. By the tube lemma (`generalized_tube_lemma`) it contains
`C' × U` for a closed ball `C'` about `τ₀` and an open neighbourhood `U` of `Z`, so `U` lies in the
domains of all solutions whose parameters lie in `C'`, as do the parameters of a tail of the
sequence. On `U`, the bubble trees for a family of data with converging parameters apply
(`exists_strictMono_forall_mem_exists_isBubbleTree_parametric`, in the same namespace).

The Floer cylinders breaking off along the ends and their bubble trees are not treated here. The
long-neck end `L → ∞`, where the family breaks into two pairs of pants, has its bubble trees in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Tree`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}
  {L : ℝ} {e : M → F}

/-- If the integrals of `Fₙ` over the parts in `Sₙ` of the small discs about a point `z` converge,
and an open neighbourhood `U` of `z` lies in `Sₙ` for `n ≥ N`, then so do, for the shifted sequence
`F_{n + N}`, the integrals over the small discs themselves. -/
private theorem eventually_tendsto_setIntegral_ball_add {S : ℕ → Set (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
    {F : ℕ → ℝ × ℝ → ℝ} {a : ℝ → ℝ} {z : ℝ × ℝ} {N : ℕ} (hU : IsOpen U) (hz : z ∈ U)
    (hUS : ∀ n, U ⊆ S (n + N))
    (h : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r ∩ S n, F n y) atTop (𝓝 (a r))) :
    ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, F (n + N) y) atTop (𝓝 (a r)) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU z hz
  filter_upwards [h, Ioo_mem_nhdsGT hρ] with r hr hrρ
  refine (hr.comp (tendsto_add_atTop_nat N)).congr fun n ↦ ?_
  rw [comp_apply, inter_eq_left.2 ((ball_subset_ball hrρ.2.le).trans (hρU.trans (hUS n)))]

/-- **Bubble trees at the bubbling points of the associativity family.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `H i`, `Hout`, `G` and `G'` be period-one
`C³` Hamiltonians, and let `L > 4`. Let `J_τ(z, x)` be structures on the tangent spaces of `M` for
pairs `(τ, z)` in an open set `W`, `C²` in the charts of `M`, tamed by `ω` at the pairs of `W`
with `z` off the input punctures `c τ i` of the configuration at `τ`, and uniformly tame with
respect to `e` over compact sets of such pairs. Let `uₙ` be smooth solutions of the Floer
equation of `K_{τₙ}` for `J_{τₙ}` on the plane minus the punctures of `τₙ`, with integrable
energy densities there, for parameters `τₙ → τ₀`. Let a finite set `Z` of points off the
punctures of `τ₀`, with `(τ₀, z) ∈ W` and the frozen structure `J_{τ₀}(z, ·)` a smooth almost
complex structure at every `z ∈ Z`, carry masses `m z > 0`: for small `r > 0`, the energies of
`uₙ` over `B_r(z)` converge to `m z + ∫_{B_r(z) \ {z}} f` for a function `f` integrable on the
plane minus `Z` and the punctures of `τ₀`, as at the bubbling points of Gromov–Floer compactness
along the family, where `f` is the energy density of the limit. Then along one subsequence `φ`
every `z ∈ Z` carries a bubble tree of mass `m z` for the structure `J₀ = J_{τ₀}(z, ·)`, with a
mass gap `η > 0`, for the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)` and the data at the
parameters `τ_{φ n}`. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G')) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, (∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q → Q ⊆ W →
      (∀ q ∈ Q, ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v,
        κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {τ : ℕ → ℝ} {τ₀ : ℝ}
    (hτ : Tendsto τ atTop (𝓝 τ₀)) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) {z : ℝ × ℝ | ∀ i,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n) i})
    (hfl : ∀ n, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n) i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ n) z (u n z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x
            Complex.I) (u n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x
          Complex.I) (u n))
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n) i})
    {Z : Finset (ℝ × ℝ)} (hZW : ∀ z ∈ Z, (τ₀, z) ∈ W)
    (hZ : ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i})
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J τ₀ z x v = J₀ x v)
    {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r ∩
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n) i},
        ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x
            Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J τ₀ z x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω
        (fun n z x ↦ associativityPerturbation H Hout G G' L (τ (φ n)) (equivRealProdCLM.symm z) x
          1)
        (fun n z x ↦ associativityPerturbation H Hout G G' L (τ (φ n)) (equivRealProdCLM.symm z) x
          Complex.I) J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  set c := Real.exp (-(2 * π * L)) / 4
  -- The pairs `(τ, z)` with `z` off the punctures of `τ`: the family is smooth on this open set.
  set S := {q : ℝ × (ℝ × ℝ) | ∀ i, equivRealProdCLM.symm q.2 ≠ associativityCenter c q.1 i}
  have hSo : IsOpen S := isOpen_setOf_forall_ne_associativityCenter _
  have hK (v : ℂ) (q : ℝ × (ℝ × ℝ)) (hq : q ∈ S) (x : M) :=
    contMDiffAt_uncurry_associativityPerturbation_apply hH hHs hHout hHouts hG hGs hG' hG's hL v
      hq x
  -- A closed ball `C` about `τ₀` and an open neighbourhood `U` of `Z` with `C × U ⊆ W ∩ S`.
  obtain ⟨V, U, hVo, hUo, hτ₀V, hZU, hVU⟩ := generalized_tube_lemma (isCompact_singleton (x := τ₀))
    Z.finite_toSet.isCompact (hW.inter hSo) fun ⟨p, z⟩ ⟨hp, hz⟩ ↦ by
      obtain rfl := mem_singleton_iff.1 hp
      exact ⟨hZW z hz, hZ hz⟩
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds (hτ₀V rfl))
  have hCU : closedBall τ₀ r ×ˢ U ⊆ W ∩ S := (prod_mono hrV subset_rfl).trans hVU
  -- From the index `N` on, the parameters lie in `C`, so the domains of the solutions contain `U`.
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hτ r hr
  have hUS (n : ℕ) : U ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter c (τ (n + N)) i} := fun y hy ↦
    (hCU (mk_mem_prod (mem_closedBall.2 (hN _ (Nat.le_add_left N n)).le) hy)).2
  have hCD {D : Set (ℝ × ℝ)} (hDU : D ⊆ U) : closedBall τ₀ r ×ˢ D ⊆ W ∩ S :=
    (prod_mono subset_rfl hDU).trans hCU
  exact (hω.exists_strictMono_forall_mem_exists_isBubbleTree_parametric
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj (J := J)
    (Ks := fun τ z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
    (Kt := fun τ z x ↦
      associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x Complex.I)
    (hW.inter hSo) (closedBall_mem_nhds τ₀ hr) hUo hCU
    (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK 1) α).mono
      (prod_mono inter_subset_right subset_rfl))
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK Complex.I) α).mono
      (prod_mono inter_subset_right subset_rfl))
    (fun p hp z hz ↦ hJt (p, z) (hCU ⟨hp, hz⟩).1 (hCU ⟨hp, hz⟩).2)
    (fun D hD hDU ↦ (hJc _ ((isCompact_closedBall τ₀ r).prod hD)
      ((hCD hDU).trans inter_subset_left) fun q hq ↦ (hCD hDU hq).2).imp
        fun _ h ↦ ⟨h.1, fun p hp z hz ↦ h.2 (p, z) ⟨hp, hz⟩⟩)
    (fun D hD hDU ↦
      (exists_forall_norm_mvfderiv_hamiltonianVectorField_associativityPerturbation_le_of_isCompact
        hω hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
        (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL
        ((isCompact_closedBall τ₀ r).prod hD) (fun q hq ↦ (hCD hDU hq).2) he).imp
          fun _ h p hp z hz ↦ h (p, z) ⟨hp, hz⟩)
    (p := fun n ↦ τ (n + N)) (hτ.comp (tendsto_add_atTop_nat N)) (u := fun n ↦ u (n + N))
    (fun n ↦ (hu _).mono (hUS n)) (fun n y hy ↦ hfl _ y (hUS n hy))
    (fun n ↦ (hint _).mono_set (hUS n)) hZU hJ₀ (hf.mono_set (sdiff_subset_sdiff_left
      fun y hy ↦ (hCU (mk_mem_prod (mem_closedBall_self hr.le) hy)).2))
        (fun z hz ↦ eventually_tendsto_setIntegral_ball_add hUo (hZU hz) hUS (hm z hz)) hm₀
        (θ := fun _ ↦ 1) fun _ _ ↦ one_pos).elim fun φ hφ ↦
          ⟨fun n ↦ φ n + N, fun a b hab ↦ Nat.add_lt_add_right (hφ.1 hab) N, fun z hz ↦
            let ⟨J₀, hJ₀z, η, hη, _, hT⟩ := hφ.2 z hz
            ⟨J₀, hJ₀z, η, hη, hT⟩⟩

section

variable (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hG : Periodic G 1)
  (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hG' : Periodic G' 1)
  (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G')) {B : Fin 3 → ℝ}
  {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
  (hBG : ∀ t x, |G t x| ≤ BG) (hBG' : ∀ t x, |G' t x| ≤ BG') (hL : 4 < L) {C : Set ℝ}
  (hC : IsCompact C) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
  (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
  (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
    (W ×ˢ (extChartAt I α).target))
  (hJt : ∀ q ∈ W, (∀ i, equivRealProdCLM.symm q.2 ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
    ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
  (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q → Q ⊆ W →
    (∀ q ∈ Q, ∀ i, equivRealProdCLM.symm q.2 ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
    ∃ κ > 0, ∀ q ∈ Q, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
  (hJ₀ : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J τ z x v = J₀ x v)
  {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
    J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
        x = Jin i t x)
  (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
  (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)

include hω hH hHs hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ hJt hJc
  hJ₀ hJe hJe' he he_inj

/-- **Gromov–Floer compactness along the associativity family in a closed manifold, with a bubble
tree at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let
`H i`, `Hout`, `G` and `G'` be period-one `C³` Hamiltonians with `|H i| ≤ B i`, `|Hout| ≤ Bout`,
`|G| ≤ BG` and `|G'| ≤ BG'`, and let `L > 4`. Let `J_τ(z, x)` be structures on the tangent spaces
of `M` for pairs `(τ, z)` in an open set `W` containing every pair with `τ` in a compact window `C`
and `z` off the input punctures `c τ i` of the configuration at `τ`, `C²` in the charts of `M`,
tamed by `ω` and uniformly tame with respect to `e` over compact sets at the pairs of `W` off the
punctures, equal beyond `T₀` to `J_i(t)` on the end lift of every input end `i` and to `J_∞(t)` on
the output end, and such that every frozen structure `J_τ(z, ·)`, `τ ∈ C`, `z` off the punctures
of `τ`, is a smooth almost complex structure. There is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth maps from the plane minus the punctures of the configuration at
`τₖ ∈ C` into `M`, solving the Floer equation for `K_{τₖ}` and `J_{τₖ}` there, with integrable
area density, whose loops along the ends converge pointwise and whose topological energy is at
most `A`. Writing `Sₖ` for the plane minus the punctures of `τₖ`, there are a subsequence `φ`, a
limit `τ₀ ∈ C` of the parameters `τ_{φ n}`, a finite set `Z ⊆ S₀` off the punctures of `τ₀`, a
map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S₀ \ Z`, and the solutions converge to `v` on `S₀ \ Z`, locally uniformly after
  applying `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{τ₀}})^{0,1} = 0` on `S₀ \ Z` for `J_{τ₀}(z, v)`, with
  integrable energy density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and the energy of `v` over `S₀ \ Z` and the
  masses together are at most `A + ∑ i, B i + Bout + 2 (BG + BG')`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth structure
  `J₀ = J_{τ₀}(z, ·)` frozen at the limit parameter and `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)` and
  the data at the parameters `τ_{φ n}`). -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_associativityPerturbation :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Fin 3 → ℝ → M⦄
      ⦃xout : ℕ → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ i,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x k i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
          ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∩
            v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
                Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v)
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
            ω.floerEnergyDensity
              (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
              Complex.I) v y))) ∧
        (∫ y in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v y) + ∑ z ∈ Z, m z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J τ₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun n z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z
            (m z) := by
  -- The energy theorem, whose taming hypotheses are needed only for parameters in `C`.
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation
      hH hHs hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ
      (fun τ hτ z hz ↦ hJt (τ, z) (hCW τ hτ z hz) hz)
      (fun Q hQ hQS ↦ hJc Q hQ (fun q hq ↦ hCW _ (hQS q hq).1 _ (hQS q hq).2)
        fun q hq ↦ (hQS q hq).2)
      hJe hJe' he he_inj
  refine ⟨δ, hδ, fun τ u x xout A hτC hu hfl hx hxout hA hAtop ↦ ?_⟩
  -- The energy density of each solution is nonnegative, so it is integrable.
  have hE (k : ℕ) :=
    hω.integrableOn_floerEnergyDensity_associativityPerturbation_of_isComplexLinearMap hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL (τ k) hB hBout hBG hBG'
      ((hu k).of_le (by norm_num)) (hA k) (fun y hy ↦ hJt (τ k, y) (hCW _ (hτC k) y hy) hy _)
      (hfl k)
  obtain ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := hacc hτC hu hfl hx hxout hA hAtop
  -- One further subsequence carries a bubble tree at every bubbling point.
  obtain ⟨χ, hχ, htree⟩ :=
    hω.exists_strictMono_forall_mem_exists_isBubbleTree_associativityPerturbation hH hHs hHout
      hHouts hG hGs hG' hG's hL hW hJ hJt hJc he he_inj hτφ (fun n ↦ hu (φ n))
      (fun n ↦ hfl (φ n)) (fun n ↦ hE (φ n)) (fun z hz ↦ hCW τ₀ hτ₀ z (hZ hz)) hZ
      (fun z hz ↦ hJ₀ τ₀ hτ₀ z (hZ hz)) hint_v hm fun z hz ↦ hδ.trans_le (hδm z hz)
  have hχt := hχ.tendsto_atTop
  exact ⟨φ ∘ χ, hφ.comp hχ, τ₀, hτ₀, hτφ.comp hχt, Z, v, m, hZ,
    fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε), hv, hconv.comp_tendsto hχt,
    fun z hz ↦ (hpt z hz).comp hχt, fun α ↦ (hdconv α).comp_tendsto hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE, htree⟩

end

end TauCeti.SmoothTwoForm.IsNondegenerate
