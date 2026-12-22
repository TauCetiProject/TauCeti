/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation

/-!
# Orbits at translated ends of the pair of pants, off finitely many points

Domains built from the pair of pants `S = ℂ ∖ {0, 1}`, such as the capped domains of the
cap-gluing families of the unit, carry ends of `S` translated by some `o`, and the limits of
Floer solutions on them are defined only off a finite set `Z` of bubbling points. This file
extends `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen`, the breaking
of an orbit along an end of `S` for a map on an open set, to such translated ends:

* `TauCeti.Floer.exists_isOpen_forall_add_mem_sdiff`: if an open set `V` contains the end `q`
  translated by `o` beyond some height, then for a finite set `Z` an open set of points beyond any
  given height of the end `q`, whose translates by `o` lie in `V \ Z`, contains the part `s > a`
  of the end for some height `a`;
* `exists_pos_forall_le_of_endChart_add`: structures `J(z, x)` that are uniformly tame on the
  compact subsets of a set `D₀`, and equal to end structures `J_q(t, x)` on the end `q` translated
  by `o` beyond a height `T₀`, have uniformly tame end structures as soon as one circle of the
  translated end beyond `T₀` lies in `D₀`;
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_add_of_floer`: a finite-energy `C¹`
  Floer solution `v` on `V \ Z`, for a datum that, translated by `o`, is `H_q(t) dt` on the end
  `q`, breaks off a one-periodic orbit of `H_q` along the translated end: the loops
  `t ↦ v(φ_q(±σ_n, t) + o)` converge to it for some heights `σ_n → ∞`.

The case `o = 0` covers maps defined off finitely many points of an untranslated end.

**Proof.** The finite set `Z` lies below some height of the translated end, which gives the open
region. The end structures are the structures on one circle of the end, a compact set since the
end chart has period one in the angular coordinate. Translating the map and the datum by `-o`
preserves the Floer equation (`TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_add_right`) and the
energy (`TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_comp_add_right`), so the theorem for
maps on an open set applies.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti

namespace Floer

/-! ### Translated ends off finitely many points -/

/-- **The translated end region off finitely many points.** Let `V` be open and contain the end
`q` translated by `o` beyond a height `a₀`. For a finite set `Z` and a height `T`, there are a
height `a` and an open set `U` of points `z` beyond the height `T` of the end `q` with `z + o` in
`V \ Z`, containing the image `φ'_q(ζ)` of every `ζ` with `ζ.1 > a`. -/
theorem exists_isOpen_forall_add_mem_sdiff (q : Puncture) (o : ℝ × ℝ)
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

end Floer

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-! ### Orbits at translated ends -/

/-- **Structures cylindrical on a translated end are uniformly tame there.** Let `J(z, x)` be
uniformly tame with respect to `e` on every compact subset of a set `D₀`, and equal to end
structures `J_q(t, x)` on the end `q` translated by `o` beyond the height `T₀`. If the circle of
that end at a height `s₀ ≥ T₀` lies in `D₀`, the end structures are uniformly tame. -/
theorem exists_pos_forall_le_of_endChart_add (hω : ω.IsNondegenerate)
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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **A finite-energy Floer solution off finitely many points breaks off an orbit along a
translated end.** Let `V` be open and contain the end `q` of the pair of pants translated by `o`
beyond some height, let `Z` be finite, and let `v` be a `C¹` solution of the Floer equation on
`V \ Z` with image in a compact set `B`, of finite energy there, for a perturbation `K` which,
translated by `o`, is `H_q(t) dt` beyond `T₀` on the end `q`, and for structures `J(z, v)` equal
there to end structures `J_q(t, x)` uniformly tame with respect to a `C¹` map `e`, injective on `B`
with injective differential at the points of `B`. Then `v` breaks off a one-periodic orbit of
`H_q` in `B` along the translated end. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_add_of_floer
    (hω : ω.IsNondegenerate) (q : Puncture) (o : ℝ × ℝ) {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K (w + equivRealProdCLM.symm o) x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B) (he_inj : InjOn e B)
    (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {V : Set (ℝ × ℝ)} (hV : IsOpen V) {a₀ : ℝ}
    (hVa : ∀ ζ : ℝ × ℝ, a₀ < ζ.1 → positiveEndChart q ζ + o ∈ V)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (V \ ↑Z))
    (hvB : ∀ z ∈ V \ ↑Z, v z ∈ B)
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
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1, (∀ t, y t ∈ B) ∧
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
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen
    (K := fun w x ↦ K (w + equivRealProdCLM.symm o) x) q hKH hH hHs he hB he_inj hde hU
    (hv.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn hUV)
    (fun z hz ↦ hvB _ (hUV z hz)) (fun z ↦ J (z + o) (v (z + o))) hκ hJU hfloer'
    (ne_top_of_le_ne_top hE ((lintegral_mono_set fun z hz ↦ hUV z hz).trans hE'.le)) haU

end SmoothTwoForm.IsNondegenerate

end TauCeti
