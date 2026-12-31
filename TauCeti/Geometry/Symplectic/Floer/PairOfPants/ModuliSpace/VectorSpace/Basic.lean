/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
import TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.EnergyBound

/-!
# The moduli space of Floer pairs of pants in a symplectic vector space

Let `(V, ω)` be a symplectic vector space, and let `K` be a perturbation and `J(z, x)` a family of
almost complex structures on the pair of pants `S = ℂ ∖ {0, 1}`. The pair-of-pants product counts
the finite-energy solutions of the Floer equation `(du - X_K)^{0,1} = 0` on `S` whose loops converge
to prescribed periodic orbits `y_0`, `y_1`, `y_∞` at the three ends. This file defines the space of
these maps, `TauCeti.SymplecticForm.floerPairOfPantsSpace`, with the topology of locally uniform
convergence on `S`. No quotient is taken, since `S` has no nontrivial automorphism preserving its
ends. As `V` is not compact, the maps are confined to a set `B`, as for the space of connecting
trajectories `TauCeti.SymplecticForm.connectingTrajectorySpace`. The corresponding space for closed
manifolds is `TauCeti.SmoothTwoForm.floerPairOfPantsSpace`.

The solutions with a given energy bound and given limits of the actions form
`TauCeti.SymplecticForm.floerPairsOfPants`. These are maps `ℝ × ℝ → V`, whose values at the two
punctures do not matter, and an element of the moduli space is the restriction to `S` of such a map
(`TauCeti.SymplecticForm.mem_floerPairOfPantsSpace_iff_of_forall_apply_eq`). For periodic end
Hamiltonians, tame structures and compact `B`, one energy bound serves for the whole moduli space
(`TauCeti.SymplecticForm.exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsSpace`).
The moduli space only depends on the data near the closed set `B`
(`TauCeti.SymplecticForm.floerPairOfPantsSpace_congr_of_eventually_nhdsSet`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the pair-of-pants product.
-/

public section

open Filter Set Function MeasureTheory Topology TauCeti.ThricePuncturedSphere TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **moduli space of Floer pairs of pants** in `B` with asymptotic loops `y_r`, for a
perturbation `K` and almost complex structures `J(z, x)` on the pair of pants `S = ℂ ∖ {0, 1}`, in
the real coordinates `ℝ × ℝ ≃ ℂ`: the restrictions to `S` of the maps of finite energy, with values
in `B`, that solve the Floer equation on `S`, whose loops along every end `r`, read in the positive
end chart `φ'_r`, converge uniformly to `y_r`, with actions, for the end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`), tending to that of `y_r`. It is a subset of the space
`C(S, V)` of continuous maps with the compact-open topology. -/
def floerPairOfPantsSpace (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ) (B : Set V)
    (y : Puncture → ℝ → V) : Set C(thricePuncturedSphereReal, V) :=
  {f | ∃ u : ℝ × ℝ → V, (∀ z, f z = u z) ∧
    (∃ E, u ∈ ω.floerPairsOfPants K J H B E fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)) ∧
    ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop}

variable {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : Puncture → ℝ → V → ℝ} {B : Set V}
  {y : Puncture → ℝ → V} {f : C(thricePuncturedSphereReal, V)} {u : ℝ × ℝ → V}

/-- The elements of the moduli space are the restrictions to `S` of the finite-energy Floer pairs of
pants with the given ends. -/
@[simp]
theorem mem_floerPairOfPantsSpace : f ∈ ω.floerPairOfPantsSpace K J H B y ↔
    ∃ u : ℝ × ℝ → V, (∀ z, f z = u z) ∧
      (∃ E, u ∈ ω.floerPairsOfPants K J H B E fun r ↦
        ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)) ∧
      ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop :=
  Iff.rfl

/-- **Membership in the moduli space, in terms of any extension.** The restriction `f` of `u` to `S`
lies in the moduli space exactly when `u` is a Floer pair of pants of some finite energy whose loops
converge uniformly to the `y_r`. -/
theorem mem_floerPairOfPantsSpace_iff_of_forall_apply_eq (hfu : ∀ z, f z = u z) :
    f ∈ ω.floerPairOfPantsSpace K J H B y ↔
      (∃ E, u ∈ ω.floerPairsOfPants K J H B E fun r ↦
        ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)) ∧
      ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop := by
  refine ⟨fun ⟨v, hfv, ⟨E, hv⟩, hvy⟩ ↦ ?_, fun h ↦ ⟨u, hfu, h⟩⟩
  have h : EqOn v u thricePuncturedSphereReal := fun z hz ↦ (hfv ⟨z, hz⟩).symm.trans (hfu ⟨z, hz⟩)
  refine ⟨⟨E, (mem_floerPairsOfPants_congr h).1 hv⟩, fun r ↦ ?_⟩
  refine tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 (hvy r)).congr ?_)
  exact (eventually_gt_atTop 0).mono fun s hs t _ ↦
    h (positiveEndChart_mem_thricePuncturedSphereReal (z := (s, t)) hs)

/-- The elements of the moduli space take values in `B`. -/
theorem apply_mem_of_mem_floerPairOfPantsSpace (hf : f ∈ ω.floerPairOfPantsSpace K J H B y)
    (z : thricePuncturedSphereReal) : f z ∈ B := by
  obtain ⟨u, hfu, ⟨E, hu⟩, -⟩ := hf
  exact hfu z ▸ mapsTo_of_mem_floerPairsOfPants hu z.property

/-- The ends of an element of the moduli space are unique. -/
theorem ends_unique_of_mem_floerPairOfPantsSpace {y' : Puncture → ℝ → V}
    (hf : f ∈ ω.floerPairOfPantsSpace K J H B y) (hf' : f ∈ ω.floerPairOfPantsSpace K J H B y') :
    y = y' := by
  obtain ⟨u, hfu, -, hu⟩ := hf
  have hu' := ((mem_floerPairOfPantsSpace_iff_of_forall_apply_eq hfu).1 hf').2
  exact funext₂ fun r t ↦ tendsto_nhds_unique ((hu r).tendsto_at t) ((hu' r).tendsto_at t)

/-- The ends of an element of the moduli space of Floer pairs of pants in a closed set `B` lie in
`B`. -/
theorem end_mem_of_mem_floerPairOfPantsSpace (hB : IsClosed B)
    (hf : f ∈ ω.floerPairOfPantsSpace K J H B y) (r : Puncture) (t : ℝ) : y r t ∈ B := by
  obtain ⟨u, -, ⟨E, hu⟩, huy⟩ := hf
  exact hB.mem_of_tendsto ((huy r).tendsto_at t) ((eventually_gt_atTop 0).mono fun s hs ↦
    mapsTo_of_mem_floerPairsOfPants hu
      (positiveEndChart_mem_thricePuncturedSphereReal (z := (s, t)) hs))

/-- **Data that agree near `B` have the same moduli space of Floer pairs of pants in `B`.** Here `B`
is closed, and the perturbations and the almost complex structures are only compared over the pair
of pants `S = ℂ ∖ {0, 1}`. -/
theorem floerPairOfPantsSpace_congr_of_eventually_nhdsSet {K' : ℂ → V → ℂ →L[ℝ] ℝ}
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {H' : Puncture → ℝ → V → ℝ} (hB : IsClosed B)
    (h : ∀ᶠ y in 𝓝ˢ B, (∀ z ∈ thricePuncturedSphereReal, J' z y = J z y ∧
      K' (Complex.equivRealProdCLM.symm z) y = K (Complex.equivRealProdCLM.symm z) y) ∧
        ∀ r t, H' r t y = H r t y) :
    ω.floerPairOfPantsSpace K' J' H' B y = ω.floerPairOfPantsSpace K J H B y := by
  have aux {K K' : ℂ → V → ℂ →L[ℝ] ℝ} {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
      {H H' : Puncture → ℝ → V → ℝ}
      (h : ∀ᶠ y in 𝓝ˢ B, (∀ z ∈ thricePuncturedSphereReal, J' z y = J z y ∧
        K' (Complex.equivRealProdCLM.symm z) y = K (Complex.equivRealProdCLM.symm z) y) ∧
          ∀ r t, H' r t y = H r t y) :
      ω.floerPairOfPantsSpace K J H B y ⊆ ω.floerPairOfPantsSpace K' J' H' B y := by
    intro f hf
    have hyB := end_mem_of_mem_floerPairOfPantsSpace hB hf
    obtain ⟨u, hfu, ⟨E, hu⟩, huy⟩ := hf
    obtain ⟨hu₁, huB, huJ, huE, hua⟩ := mem_floerPairsOfPants.1 hu
    have hact (r : Puncture) {x : ℝ → V} (hx : ∀ t, x t ∈ B) :
        ω.hamiltonianAction (positiveEndHamiltonian H' r) x =
          ω.hamiltonianAction (positiveEndHamiltonian H r) x := by
      simp only [hamiltonianAction_def, positiveEndHamiltonian_apply,
        (h.self_of_nhdsSet _ (hx _)).2]
    have hd (z) (hz : z ∈ thricePuncturedSphereReal) :=
      have hz' := eventually_nhdsSet_iff_forall.1 h (u z) (huB hz)
      ω.perturbedFDeriv_congr_data_of_eventuallyEq u (z := z)
        (Ks := fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
        (Kt := fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
        (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
        (hz'.mono fun _ hy ↦ by simp only [(hy.1 z hz).2])
        (hz'.mono fun _ hy ↦ by simp only [(hy.1 z hz).2])
    refine ⟨u, hfu, ⟨E, mem_floerPairsOfPants.2 ⟨hu₁, huB, fun z hz ↦ ?_, huE.trans_eq' ?_,
      fun r ↦ ?_⟩⟩, huy⟩
    · rw [hd z hz, ((h.self_of_nhdsSet _ (huB hz)).1 z hz).1]
      exact huJ z hz
    · refine setLIntegral_congr_fun isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦ ?_
      simp only [floerEnergyDensity_def, hd z hz]
    · rw [hact r (hyB r)]
      exact (hua r).congr' ((eventually_gt_atTop 0).mono fun s hs ↦ (hact r fun t ↦
        huB (positiveEndChart_mem_thricePuncturedSphereReal (z := (s, t)) hs)).symm)
  exact (aux (h.mono fun y hy ↦ ⟨fun z hz ↦ ⟨(hy.1 z hz).1.symm, (hy.1 z hz).2.symm⟩,
    fun r t ↦ (hy.2 r t).symm⟩)).antisymm (aux h)

/-- **One energy bound for the moduli space.** Let `K` be equal to `H_q(t) dt` beyond `T₀` on every
end `q`, for `1`-periodic Hamiltonians `H_q`, let `B` be compact, and let the structures `J(z, x)`
be tamed by `ω` for `z ∈ S` and `x ∈ B`. Suppose that the components `K(z, x) 1` and `K(z, x) i` of
the perturbation are `C³` and the structures `J(z, x)` are `C²` on `S × V`. Then the elements of the
moduli space of Floer pairs of pants in `B` with ends `y_r` have uniformly bounded energy: for some
`E`, every extension to the plane of every element belongs to
`TauCeti.SymplecticForm.floerPairsOfPants` for `E`. -/
theorem exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsSpace {T₀ : ℝ}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hKs : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ)) (y : Puncture → ℝ → V) :
    ∃ E, 0 ≤ E ∧ ∀ f ∈ ω.floerPairOfPantsSpace K J H B y, ∀ u : ℝ × ℝ → V, (∀ z, f z = u z) →
      u ∈ ω.floerPairsOfPants K J H B E
        fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r) := by
  obtain ⟨E, hE, h⟩ := exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction hKH hH hB
    hJt (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num))
    fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)
  refine ⟨E, hE, fun f hf u hfu ↦ ?_⟩
  obtain ⟨⟨E', hu⟩, -⟩ := (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq hfu).1 hf
  exact h u (contDiffOn_of_mem_floerPairsOfPants (ℓ := 2) (hKs.of_le (by norm_num))
    (hKt.of_le (by norm_num)) hJ hu) (mapsTo_of_mem_floerPairsOfPants hu)
    (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu)
    (tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu)

/-- The moduli space of Floer pairs of pants is second countable. -/
instance secondCountableTopology_floerPairOfPantsSpace :
    SecondCountableTopology (ω.floerPairOfPantsSpace K J H B y) :=
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  inferInstance

end TauCeti.SymplecticForm
