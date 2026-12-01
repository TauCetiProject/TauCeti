/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation

/-!
# The limit of the input-exchange family capped at `0` breaks off a periodic orbit at each end

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants gives a cylinder whose counts compare with continuation
maps. The comparison runs along the input-exchange family capped at `0`: the perturbations
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `c ∈ [0, 1]`, on the capped domain
`S₁ = ℂ ∖ {1}`. These domains have two ends: the input end at `1`, beyond whose height `L` the
datum is `H_1(t) dt` (`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm`), and the
output end recentred at `c`, beyond whose height `2` the datum translated by `c` is `H_∞(t) dt`
(`TauCeti.Floer.cappedExchangePerturbation_add_eq_smul_endAngularForm`).

In a closed manifold, a sequence of solutions of the family over a compact window of parameters,
of bounded topological energy, has a subsequence along which the parameters converge to some `c₀`
and the solutions converge in `C¹` off a finite set `Z` of bubbling points to a solution `v` of the
limit datum `K_{c₀}`, of finite energy on `S₁ \ Z`
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate` like the theorems of this file). This file
shows that such a limit breaks off a one-periodic orbit at each of its two ends.

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_one_of_floer_cappedExchange`:
  a `C¹` solution `v` of the Floer equation for `K_c`, `0 ≤ c ≤ 1`, `L > 2`, on `S₁ \ Z` with `Z`
  finite and finite energy there, for structures uniformly tame on compact subsets of `S₁` and
  equal to end structures `J_1(t, x)` beyond a height `T₀` of the input end at `1`, has a
  one-periodic orbit `y` of `H_1` and heights `σ_n → ∞` such that the end loops
  `t ↦ v(φ_1(σ_n, t))` converge to `y`, pointwise in `M` and uniformly after an injective
  immersion `e : M → F`.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_of_floer_cappedExchange`:
  the same at the output end recentred at `c`, for end structures `J_∞(t, x)` there: there are a
  one-periodic orbit `y` of `H_∞` and heights `σ_n → ∞` such that the loops
  `t ↦ v(c + φ_∞(-σ_n, t))` converge to `y`.
* Along the subsequence of the energy theorem, its limit `v` has, in addition to all the
  conclusions of that theorem, such an orbit at the input end at `1` and at the output end
  recentred at the limit parameter `c₀`, in
  `exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_off_finset_cappedExchange_ne_one`

**Proof.** The finite set `Z` lies below some height of each end, so the part of an end beyond
that height lies in an open subset of `S₁ \ Z`. There the structures are the end structures, which
are the structures on one circle of the end; that circle is a compact subset of `S₁`, since the
end chart has period one in the angular coordinate, so the end structures are uniformly tame. On
the output end the map and the datum are first translated by `-c`, which preserves the Floer
equation (`TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_add_right`) and the energy
(`TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_comp_add_right`). The theorem for maps defined
on an open set containing the part `±s > a` of one end of the pair of pants then applies
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen`).

The orbits are reached along sequences of heights: the convergence of the end loops along the
whole end, the Floer cylinders breaking off between the solutions and their limit along the ends,
and the bubbles at the points of `Z` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L : ℝ} {e : M → F}

/-! ### Ends off finitely many points -/

/-- **The translated end region off finitely many points.** Let `V` be open and contain the end
`q` translated by `o` beyond a height `a₀`. For a finite set `Z` and a height `T`, there are a
height `a` and an open set `U` of points `z` beyond the height `T` of the end `q` with `z + o` in
`V \ Z`, containing the image `φ'_q(ζ)` of every `ζ` with `ζ.1 > a`. -/
private theorem exists_isOpen_forall_add_mem_sdiff (q : Puncture) (o : ℝ × ℝ)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {a₀ : ℝ}
    (hVa : ∀ ζ : ℝ × ℝ, a₀ < ζ.1 → positiveEndChart q ζ + o ∈ V) (Z : Finset (ℝ × ℝ)) (T : ℝ) :
    ∃ a, ∃ U, IsOpen U ∧ (∀ z ∈ U, z + o ∈ V \ ↑Z) ∧ (∀ z ∈ U, T < (positiveEndCoord q z).1) ∧
      ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U := by
  -- Beyond the heights of `T`, `0`, `a₀` and of the translated points of `Z`, the translated
  -- end lies in `V \ Z`.
  obtain ⟨b, hb⟩ := (Z.finite_toSet.image fun z ↦ (positiveEndCoord q (z - o)).1).bddAbove
  set a := max (max (max T 0) a₀) b
  have hT : T ≤ a := (le_max_left T 0).trans ((le_max_left _ a₀).trans (le_max_left _ b))
  have h0 : 0 ≤ a := (le_max_right T 0).trans ((le_max_left _ a₀).trans (le_max_left _ b))
  have ha₀ : a₀ ≤ a := (le_max_right _ a₀).trans (le_max_left _ b)
  refine ⟨a, ((· + o) ⁻¹' (V \ ↑Z) ∩ thricePuncturedSphereReal) ∩
    (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Ioi a,
    ContinuousOn.isOpen_inter_preimage (fun z hz ↦ (continuousAt_fst_positiveEndCoord q
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz.2) q)).continuousWithinAt)
      (((hV.sdiff Z.finite_toSet.isClosed).preimage (continuous_id.add continuous_const)).inter
        isOpen_thricePuncturedSphereReal) isOpen_Ioi,
    fun z hz ↦ hz.1.1, fun z hz ↦ hT.trans_lt hz.2, fun ζ hζ ↦ ?_⟩
  have hζ' := fst_positiveEndCoord_positiveEndChart q ζ
  refine ⟨⟨⟨hVa ζ (ha₀.trans_lt hζ), fun hZ ↦ ?_⟩,
    positiveEndChart_mem_thricePuncturedSphereReal (h0.trans_lt hζ)⟩, ?_⟩
  · have := hb ⟨_, hZ, rfl⟩
    simp only [add_sub_cancel_right, hζ'] at this
    linarith [le_max_right (max (max T 0) a₀) b]
  · simpa only [mem_preimage, mem_Ioi, hζ'] using hζ

omit [FiniteDimensional ℝ E] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- **Structures cylindrical on a translated end are uniformly tame there.** Let `J(z, x)` be
uniformly tame with respect to `e` on every compact subset of a set `D₀`, and equal to end
structures `J_q(t, x)` on the end `q` translated by `o` beyond the height `T₀`. If the circle of
that end at a height `s₀ ≥ T₀` lies in `D₀`, the end structures are uniformly tame. -/
private theorem exists_pos_forall_le_of_endChart_add (hω : ω.IsNondegenerate)
    {D₀ : Set (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → D ⊆ D₀ → ∃ κ > 0, ∀ z ∈ D, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (q : Puncture) (o : ℝ × ℝ) {T₀ s₀ : ℝ} (hs₀ : T₀ ≤ s₀)
    (hD₀ : ∀ t, endChart q (q.endSign * s₀, t) + o ∈ D₀)
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t) + o) x = Jq t x) :
    ∃ κ > 0, ∀ t x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (Jq t x w) := by
  -- The end structures are the structures on the circle at the height `s₀`, which is compact
  -- since the end chart has period one in `t`.
  set f : ℝ → ℝ × ℝ := fun t ↦ endChart q (q.endSign * s₀, t) + o
  have hf : Periodic f 1 := fun t ↦ congrArg (· + o) (endChart_add_one q _ t)
  have hD : IsCompact (range f) := hf.compact_of_continuous one_ne_zero
    (((contDiff_endChart q 0).continuous.comp (continuous_const.prodMk continuous_id)).add
      continuous_const)
  obtain ⟨κ, hκ, h⟩ := hJc _ hD (range_subset_iff.2 hD₀)
  refine ⟨κ, hκ, fun t x w ↦ ?_⟩
  rw [← hJe s₀ t x hs₀]
  exact h _ ⟨t, rfl⟩ x w

/-- **A finite-energy Floer solution off finitely many points breaks off an orbit along a
translated end.** Let `V` be open and contain the end `q` of the pair of pants translated by `o`
beyond some height, let `Z` be finite, and let `v` be a `C¹` solution of the Floer equation on
`V \ Z`, of finite energy there, for a perturbation `K` which, translated by `o`, is `H_q(t) dt`
beyond `T₀` on the end `q`, and for structures `J(z, v)` equal there to uniformly tame end
structures `J_q(t, x)`. Then `v` breaks off a one-periodic orbit of `H_q` along the translated
end. -/
private theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_add_of_floer
    (hω : ω.IsNondegenerate) (q : Puncture) (o : ℝ × ℝ) {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K (w + equivRealProdCLM.symm o) x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {a₀ : ℝ}
    (hVa : ∀ ζ : ℝ × ℝ, a₀ < ζ.1 → positiveEndChart q ζ + o ∈ V)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (V \ ↑Z))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t) + o) x = Jq t x) {κ : ℝ}
    (hκ : 0 < κ) (hJq : ∀ t x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (Jq t x w))
    (hfloer : ∀ z ∈ V \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in V \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * σ n, t) + o))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * σ n, t) + o)) atTop (𝓝 (y t)) := by
  obtain ⟨a, U, hU, hUV, hUT, haU⟩ := exists_isOpen_forall_add_mem_sdiff q o hV hVa Z (max T₀ 0)
  -- On `U` the structures are the end structures, so they are uniformly tame.
  have hJU : ∀ z ∈ U, ∀ w, κ * ‖mvfderiv I e (v (z + o)) w‖ ^ 2 ≤
      hω.symplecticFormAt (v (z + o)) w (J (z + o) (v (z + o)) w) := fun z hz w ↦ by
    have hT := hUT z hz
    have h := hJe _ (q.endSign * (positiveEndCoord q z).2) (v (z + o))
      ((le_max_left T₀ 0).trans hT.le)
    rw [← positiveEndChart_mk, Prod.mk.eta,
      positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
        ((le_max_right T₀ 0).trans_lt hT)] at h
    rw [h]
    exact hJq _ _ w
  -- Translating by `o` preserves the Floer equation and the energy.
  have hfloer' : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (z + o) (v (z + o)))
      (ω.perturbedMFDeriv
        (fun z x ↦ K (equivRealProdCLM.symm z + equivRealProdCLM.symm o) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z + equivRealProdCLM.symm o) x Complex.I)
        (fun w ↦ v (w + o)) z).toLinearMap := fun z hz ↦ by
    have heq := ω.perturbedMFDeriv_comp_add_right (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v o z
    simp only [map_add] at heq
    rw [heq]
    exact hfloer _ (hUV z hz)
  have hE' := ω.lintegral_floerEnergyDensity_comp_add_right
    (fun z x ↦ K (equivRealProdCLM.symm z) x 1) (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
    v o (V \ ↑Z)
  simp only [map_add] at hE'
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen
      (K := fun w x ↦ K (w + equivRealProdCLM.symm o) x) q hKH hH hHs he isCompact_univ
      he_inj.injOn (fun p _ ↦ hde p) hU
      (hv.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn hUV)
      (fun _ _ ↦ mem_univ _) (fun z ↦ J (z + o) (v (z + o))) hκ hJU hfloer'
      (ne_top_of_le_ne_top hE ((lintegral_mono_set fun z hz ↦ hUV z hz).trans hE'.le)) haU
  exact ⟨y, hy, h⟩

/-! ### The two ends of the capped family -/

/-- **A finite-energy solution of the capped input-exchange datum off finitely many points breaks
off an orbit at the input end at `1`.** Let `ω` be a nondegenerate two-form on a closed manifold
`M`, and let `K_c` be the member `c ∈ [0, 1]` of the input-exchange family capped at `0`, with
neck length `L > 2`, on the capped domain `S₁ = ℂ ∖ {1}` (in real coordinates). Let `Z` be a finite
set, and let `v` be `C¹` on `S₁ \ Z`, solving the Floer equation `(dv - X_{K_c})^{0,1} = 0` there
for structures `J(z, v)`, with finite energy over `S₁ \ Z`. Suppose that the structures `J(z, x)`
are uniformly tame with respect to an injective `C¹` immersion `e : M → F` over every compact
subset of `S₁`, and that on the input end at `1` they are end structures `J_1(t, x)` beyond a
height `T₀`. If `H_1` is `1`-periodic and `C¹`, then there are a `1`-periodic orbit `y` of the
Hamiltonian vector field of `H_1` and `σ_n → ∞` such that the loops `t ↦ v(φ_1(σ_n, t))` converge
to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_one_of_floer_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H one))) (hL : 2 < L) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart one (s, t)) x = Jq t x)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hfloer : ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) v z) ≠
        ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart one (σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart one (σ n, t))) atTop (𝓝 (y t)) := by
  -- The circles of the end at `1` beyond the height `0` lie in `S ⊆ S₁`.
  have hS₁ (s t : ℝ) (hs : 0 ≤ s) : equivRealProdCLM.symm (endChart one (s, t)) ≠ 1 :=
    (mem_thricePuncturedSphereReal_iff.1
      (endChart_mem_thricePuncturedSphereReal (by simpa using hs))).2
  have hJe' : ∀ s t x, max T₀ L ≤ s → J (endChart one (one.endSign * s, t) + 0) x = Jq t x :=
    fun s t x hs ↦ by
      rw [endSign_one, one_mul, add_zero]
      exact hJe s t x ((le_max_left T₀ L).trans hs)
  obtain ⟨κ, hκ, hJq⟩ := exists_pos_forall_le_of_endChart_add hω
    (D₀ := {z | equivRealProdCLM.symm z ≠ 1}) hJc
    one 0 le_rfl (fun t ↦ by
      rw [endSign_one, one_mul, add_zero]
      exact hS₁ _ t (by linarith [le_max_right T₀ L])) hJe'
  -- Beyond the height `L` of the end at `1`, the datum is `H_1(t) dt`.
  have hKH : ∀ w x, max T₀ L ≤ one.endSign * (one.endCoord w).re →
      cappedExchangePerturbation H L c (w + equivRealProdCLM.symm 0) x =
        H one (one.endCoord w).im x • one.endAngularForm w := fun w x hw ↦ by
    rw [map_zero, add_zero, cappedExchangePerturbation_eq_smul_endAngularForm hL hc₀ hc₁
      (by decide) ((le_max_right T₀ L).trans hw) x, update_of_ne (by decide)]
  simpa only [endSign_one, one_mul, add_zero] using
    exists_mem_periodicSolutions_tendstoUniformly_endChart_add_of_floer hω one 0 hKH hH hHs he
      he_inj hde (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const) (a₀ := 0)
      (fun ζ hζ ↦ by
        rw [add_zero]
        exact (mem_thricePuncturedSphereReal_iff.1
          (positiveEndChart_mem_thricePuncturedSphereReal hζ)).2)
      hv hJe' hκ hJq hfloer hE

/-- **A finite-energy solution of the capped input-exchange datum off finitely many points breaks
off an orbit at the output end.** Let `ω` be a nondegenerate two-form on a closed manifold `M`,
and let `K_c` be the member `c ∈ [0, 1]` of the input-exchange family capped at `0`, with neck
length `L ≥ 2`, on the capped domain `S₁ = ℂ ∖ {1}` (in real coordinates). Let `Z` be a finite set,
and let `v` be `C¹` on `S₁ \ Z`, solving the Floer equation `(dv - X_{K_c})^{0,1} = 0` there for
structures `J(z, v)`, with finite energy over `S₁ \ Z`. Suppose that the structures `J(z, x)` are
uniformly tame with respect to an injective `C¹` immersion `e : M → F` over every compact subset
of `S₁`, and that on the output end recentred at `c` they are end structures `J_∞(t, x)` beyond a
height `T₀`. If `H_∞` is `1`-periodic and `C¹`, then there are a `1`-periodic orbit `y` of the
Hamiltonian vector field of `H_∞` and `σ_n → ∞` such that the loops `t ↦ v(c + φ_∞(-σ_n, t))`
converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_of_floer_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H inf))) (hL : 2 ≤ L) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c, 0)) x = Jq t x)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hfloer : ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) v z) ≠
        ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart inf (-σ n, t) + (c, 0)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart inf (-σ n, t) + (c, 0))) atTop (𝓝 (y t)) := by
  have hJe' : ∀ s t x, max T₀ 2 ≤ s →
      J (endChart inf (inf.endSign * s, t) + (c, 0)) x = Jq t x := fun s t x hs ↦ by
    rw [endSign_inf, neg_one_mul]
    exact hJe s t x ((le_max_left T₀ 2).trans hs)
  -- The circles of the recentred output end beyond the height `0` lie in `S₁`.
  obtain ⟨κ, hκ, hJq⟩ := exists_pos_forall_le_of_endChart_add hω
    (D₀ := {z | equivRealProdCLM.symm z ≠ 1}) hJc
    inf (c, 0) le_rfl (fun t ↦ by
      rw [endChart_eq_positiveEndChart]
      exact equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁
        (two_pos.trans_le (le_max_right T₀ 2))) hJe'
  -- Beyond the height `2` of the output end, the datum translated by `c` is `H_∞(t) dt`.
  have hKH : ∀ w x, max T₀ 2 ≤ inf.endSign * (inf.endCoord w).re →
      cappedExchangePerturbation H L c (w + equivRealProdCLM.symm (c, 0)) x =
        H inf (inf.endCoord w).im x • inf.endAngularForm w := fun w x hw ↦ by
    have hc : equivRealProdCLM.symm (c, 0) = (c : ℂ) := by simp [Complex.ext_iff]
    rw [endSign_inf, neg_one_mul] at hw
    rw [hc, cappedExchangePerturbation_add_eq_smul_endAngularForm hL hc₀ hc₁
      ((le_max_right T₀ 2).trans hw) x]
  simpa only [endSign_inf, neg_one_mul] using
    exists_mem_periodicSolutions_tendstoUniformly_endChart_add_of_floer hω inf (c, 0) hKH hH hHs
      he he_inj hde (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const) (a₀ := 0)
      (fun ζ hζ ↦ equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁ hζ)
      hv hJe' hκ hJq hfloer hE

/-! ### Orbits at the ends of the limit -/

variable [I.Boundaryless]

/-- **The limit of the input-exchange family capped at `0` breaks off an orbit at each end.**
Under the hypotheses of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`,
and for an immersion `e`, there is a threshold `δ > 0` with the following property. Let `uₖ` be
smooth maps from the capped domain `S₁ = ℂ ∖ {1}` to `M` solving the Floer equation
`(du - X_{K_{cₖ}})^{0,1} = 0` there for `J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose loops along the input
end at `1` and along the output end recentred at `cₖ` converge pointwise to loops `x₁ₖ` and
`x_∞ₖ`, with integrable energy and area densities over `S = ℂ ∖ {0, 1}` and topological energy at
most `A`. Then there are a subsequence `φ`, a limit `c₀ ∈ C` of the parameters `c_{φ n}`, a finite
set `Z ⊆ S₁`, a map `v` and masses `m` with all the properties stated by that energy theorem, and
moreover:

* there are a `1`-periodic orbit `y₁` of `H_1` and heights `σ_n → ∞` such that the loops
  `t ↦ v(φ_1(σ_n, t))` converge to `y₁`, pointwise in `M` and uniformly after applying `e`;
* there are a `1`-periodic orbit `y_∞` of `H_∞` and heights `σ_n → ∞` such that the loops
  `t ↦ v(c₀ + φ_∞(-σ_n, t))` of the output end recentred at `c₀` converge to `y_∞`, pointwise in
  `M` and uniformly after applying `e`. -/
theorem
    exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_off_finset_cappedExchange_ne_one
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ c ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + (B zero + ∑ q, B q) ∧
        (∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart one (σ n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart one (σ n, t))) atTop (𝓝 (y t))) ∧
        ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart inf (-σ n, t) + (c₀, 0)))) (e ∘ y)
              atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart inf (-σ n, t) + (c₀, 0))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one
      hω hH hHs hB hL hW hC hC₀₁ hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := h0 hcC hu hfl hx₁ hxinf hint harea htop
  -- The limit is a `C¹` solution for `K_{c₀}` of finite energy on `S₁ \ Z`, and the structures
  -- `J_{c₀}` are uniformly tame on compact subsets of `S₁` and cylindrical on both ends.
  have hE := hint_v.setLIntegral_lt_top.ne
  have hJc₀ : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J c₀ z x w) :=
    fun D hD hDS ↦ (hJc D hD hDS).imp fun κ hκ ↦ ⟨hκ.1, hκ.2 c₀ hc₀⟩
  refine ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, ?_, ?_⟩
  · exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_one_of_floer_cappedExchange
      (hH one) ((hHs one).of_le (by norm_num)) (by linarith) (hC₀₁ hc₀).1 (hC₀₁ hc₀).2 he he_inj
      hde hJc₀ (fun s t x hs ↦ by simpa using hJe c₀ hc₀ one (by decide) s t x hs) hv hvfl hE
  · exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_of_floer_cappedExchange
      (hH inf) ((hHs inf).of_le (by norm_num)) (by linarith) (hC₀₁ hc₀).1 (hC₀₁ hc₀).2 he he_inj
      hde hJc₀ (hJe' c₀ hc₀) hv hvfl hE

end TauCeti.SmoothTwoForm.IsNondegenerate
