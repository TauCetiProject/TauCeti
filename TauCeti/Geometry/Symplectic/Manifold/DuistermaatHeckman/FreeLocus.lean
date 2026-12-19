/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Section
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section.Family
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The Duistermaat–Heckman measure of the free locus over an open set of values

Let a commutative Lie group `G`, such as a torus, with `n = dim G`, act smoothly and properly on a
second countable manifold `M` of dimension `2 (r + n)`, preserving a nondegenerate two-form `σ`,
with moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and let `C ⊆ 𝔤*` be
open. This file computes the Duistermaat–Heckman measure of the *free locus over `C`*, the set
`F_C` of points with trivial stabilizer and moment value in `C`, by cutting it into pieces on which
the measure is computed in angle coordinates.

The free locus is swept out by the saturations of countably many families of sections
`s_z : 𝔤* × ℝ^{2r} → M` of the moment map over open sets `U_z ⊆ C × ℝ^{2r}`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_countable_contMDiffOn_section_prod_iUnion_eq`).
Enumerating them and removing from each saturation those of its predecessors leaves disjoint
invariant Borel pieces `A_z`, and `A_z` is the saturation of the Borel part
`W_z = {p ∈ U_z | s_z p ∈ A_z}` of the parameters. So every free orbit over `C` meets exactly one
of the families `s_z`, and that one on `W_z`, in exactly one point. Over each piece the measure is
computed by `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq`,
which gives

`μ_* (|σ^(r+n)| / (r+n)!)|_{F_C} = ∑_z (2π)ⁿ L_* (|J_z(∑ⱼ aⱼ Bⱼ, b)| da db)|_{W_z}`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_map_liouvilleMeasure_restrict_eq_sum`), for a
basis `B` of `𝔤*` dual to a basis of the period lattice, where `L (a, b) = ∑ⱼ aⱼ Bⱼ`, the
restriction to `W_z` means to the parameters `(a, b)` with `(∑ⱼ aⱼ Bⱼ, b) ∈ W_z`, and `J_z` is the
fibre volume density of `s_z` (`TauCeti.SmoothTwoForm.fiberVolumeDensity`). At a value `c`, the
slices `b ↦ s_z (c, b)` over the sets `{b | (c, b) ∈ W_z}` together meet every orbit of the level
`μ⁻¹(c)` exactly once, and the integral of `|J_z(c, ·)|` over such a slice is the reduced volume
of its image in `μ⁻¹(c) / G`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_quotientMk`,
for open parameter sets). This is the decomposition in which the Duistermaat–Heckman density over
a chamber of free regular values is `(2π)ⁿ` times the reduced volume.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_map_liouvilleMeasure_restrict_eq_sum`: the
  Duistermaat–Heckman measure of the free locus over an open set of values is a countable sum of
  Duistermaat–Heckman measures of sections over Borel parameter sets, whose saturations meet every
  free orbit over these values exactly once.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268, Section 3.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.
-/

public section

noncomputable section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {n r : ℕ} {R : Fin n → E}

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [T2Space G] in
/-- **Disjoint pieces of the saturations of countably many sections.** Given countably many
families of sections `s z`, `z ∈ T`, with open saturations `S z = {g • s z p | p ∈ U z}`, order
them by an injection into `ℕ` and keep from each saturation the points outside the saturations of
its predecessors. The resulting pieces are measurable, invariant and pairwise disjoint, and have
the same union as the saturations. -/
private theorem exists_pairwise_disjoint_pieces [MeasurableSpace M] [OpensMeasurableSpace M]
    {T : Set M} (hT : T.Countable) {U : M → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : M → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M}
    (hsat : ∀ z ∈ T, IsOpen {x | ∃ g : G, ∃ p ∈ U z, g • s z p = x}) :
    ∃ A : M → Set M, (∀ z, A z ⊆ {x | ∃ g : G, ∃ p ∈ U z, g • s z p = x}) ∧
      (∀ z, MeasurableSet (A z)) ∧ (∀ z (g : G) (x : M), g • x ∈ A z ↔ x ∈ A z) ∧
      T.Pairwise (Disjoint on A) ∧
      ⋃ z ∈ T, A z = ⋃ z ∈ T, {x | ∃ g : G, ∃ p ∈ U z, g • s z p = x} := by
  set S : M → Set M := fun z ↦ {x | ∃ g : G, ∃ p ∈ U z, g • s z p = x}
  -- The saturations are invariant.
  have hSG (z : M) (g : G) (x : M) : g • x ∈ S z ↔ x ∈ S z := by
    have key (g : G) (x : M) (hx : x ∈ S z) : g • x ∈ S z := by
      obtain ⟨g', p, hp, rfl⟩ := hx
      exact ⟨g * g', p, hp, mul_smul _ _ _⟩
    exact ⟨fun hx ↦ by simpa using key g⁻¹ _ hx, key g x⟩
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.1 hT
  refine ⟨fun z ↦ {x | z ∈ T ∧ x ∈ S z ∧ ∀ z' ∈ T, e z' < e z → x ∉ S z'},
    fun _ _ hx ↦ hx.2.1, fun z ↦ ?_, fun z g x ↦ by simp only [mem_ofPred_eq, hSG], ?_, ?_⟩
  · beta_reduce
    by_cases hz : z ∈ T
    · have hA : {x | z ∈ T ∧ x ∈ S z ∧ ∀ z' ∈ T, e z' < e z → x ∉ S z'} =
          S z ∩ ⋂ z' ∈ T ∩ {z' | e z' < e z}, (S z')ᶜ := by
        ext x
        simp [hz]
      rw [hA]
      exact (hsat z hz).measurableSet.inter (MeasurableSet.biInter
        (hT.mono inter_subset_left) fun z' hz' ↦ (hsat z' hz'.1).measurableSet.compl)
    · have hA : {x | z ∈ T ∧ x ∈ S z ∧ ∀ z' ∈ T, e z' < e z → x ∉ S z'} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ hz hx.1
      rw [hA]
      exact MeasurableSet.empty
  · intro z hz z' hz' hne
    rcases lt_or_gt_of_ne (he.ne hz hz' hne) with hlt | hlt
    · exact Set.disjoint_left.2 fun x hx hx' ↦ hx'.2.2 z hz hlt hx.2.1
    · exact Set.disjoint_left.2 fun x hx hx' ↦ hx.2.2 z' hz' hlt hx'.2.1
  -- A point lies in the piece of the first saturation containing it.
  · refine subset_antisymm (biUnion_mono subset_rfl fun _ _ _ hx ↦ hx.2.1) fun x hx ↦ ?_
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx
    classical
    have hex : ∃ m, ∃ z ∈ T, e z = m ∧ x ∈ S z := ⟨_, z, hz, rfl, hxz⟩
    obtain ⟨z₀, hz₀, he₀, hx₀⟩ := Nat.find_spec hex
    refine mem_iUnion₂.2 ⟨z₀, hz₀, hz₀, hx₀, fun z' hz' hlt hxz' ↦ ?_⟩
    exact Nat.find_min hex (by rw [← he₀]; exact hlt) ⟨z', hz', rfl, hxz'⟩

/-- **The Duistermaat–Heckman measure of the free locus over an open set of values.** Let a
commutative Lie group `G` act properly on a Hausdorff second countable manifold `M` of dimension
`2 N`, `N = r + n`, with Hamiltonian torus data `(σ, μ)` and `σ` nondegenerate, and suppose that
every element of `G` is an exponential. Let the `Rᵢ` be a basis of the period lattice
`{ξ | exp (2π ξ) = 1}` and `B` the dual basis of `𝔤*`, and let `C ⊆ 𝔤*` be open. Then there are a
countable set `T ⊆ M` and, for `z ∈ T`, smooth families `s z` of sections of the moment map over
open sets `U z ⊆ C × ℝ^{2r}`, landing in free orbits and meeting every orbit at most once, and Borel
sets `W z ⊆ U z`, such that every point with trivial stabilizer and moment value in `C` is
`g • s z p` with `p ∈ W z` for exactly one `z ∈ T`, and the pushforward along `μ` of the Liouville
measure of these points is the sum over `z ∈ T` of `(2π)ⁿ` times the image under
`(a, b) ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure on `{(a, b) | (∑ⱼ aⱼ Bⱼ, b) ∈ W z}` weighted by the
absolute value of the fibre volume density of `s z`. -/
theorem SmoothTwoForm.HamiltonianTorusData.exists_map_liouvilleMeasure_restrict_eq_sum
    [ProperSMul G M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsNondegenerate) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {C : Set (StrongDual ℝ E)} (hC : IsOpen C) :
    ∃ T : Set M, T.Countable ∧ ∃ (U W : M → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ)))
      (s : M → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M),
      (∀ z ∈ T, IsOpen (U z) ∧ U z ⊆ C ×ˢ univ ∧
        ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s z) (U z) ∧
        (∀ p ∈ U z, (LinearMap.toContinuousLinearMap (μ (s z p)) : StrongDual ℝ E) = p.1) ∧
        (∀ p ∈ U z, MulAction.stabilizer G (s z p) = ⊥) ∧
        (∀ p ∈ U z, ∀ p' ∈ U z, ∀ g : G, g • s z p = s z p' → p = p') ∧
        MeasurableSet (W z) ∧ W z ⊆ U z) ∧
      (∀ x : M, MulAction.stabilizer G x = ⊥ →
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
        ∃! z, z ∈ T ∧ ∃ g : G, ∃ p ∈ W z, g • s z p = x) ∧
      ((σ.liouvilleMeasure N).restrict {x | MulAction.stabilizer G x = ⊥ ∧
          (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C}).map
          (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
        Measure.sum fun z : T ↦ ENNReal.ofReal (2 * Real.pi) ^ n •
          ((volume.restrict {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
              (∑ j, q.1 j • B j, q.2) ∈ W z}).withDensity
            fun q ↦ ENNReal.ofReal |σ.fiberVolumeDensity r (s z) (∑ j, q.1 j • B j, q.2)|).map
            fun q ↦ ∑ j, q.1 j • B j := by
  -- The dimension count of the families of sections.
  have hdim : finrank ℝ E' = 2 * (r + finrank ℝ E) := by
    have h₁ : finrank ℝ E' = 2 * N := Fact.out
    have h₂ : finrank ℝ (StrongDual ℝ E) = n := (finrank_eq_card_basis B).trans (Fintype.card_fin n)
    have h₃ : finrank ℝ (StrongDual ℝ E) = finrank ℝ E :=
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq.symm.trans
        Subspace.dual_finrank_eq
    omega
  obtain ⟨T, hT, U, s, hprop, hunion⟩ :=
    h.exists_countable_contMDiffOn_section_prod_iUnion_eq (I' := 𝓘(ℝ, E')) hσ hdim hC
  obtain ⟨A, hAS, hAm, hAG, hdisj, hcover⟩ :=
    exists_pairwise_disjoint_pieces hT fun z hz ↦ (hprop z hz).2.2.2.2.2.2
  rw [hunion] at hcover
  refine ⟨T, hT, U, fun z ↦ {p | p ∈ U z ∧ s z p ∈ A z}, s, fun z hz ↦ ?_,
    fun x hx₁ hx₂ ↦ ?_, ?_⟩
  · obtain ⟨hUo, hUC, hs, hμ, hfree, hinj, -⟩ := hprop z hz
    refine ⟨hUo, hUC, hs, hμ, hfree, hinj, ?_, fun p hp ↦ hp.1⟩
    have hW : {p | p ∈ U z ∧ s z p ∈ A z} = s z ⁻¹' A z ∩ U z := Set.ext fun _ ↦ and_comm
    beta_reduce
    rw [hW]
    exact hs.continuousOn.measurableSet_preimage_inter hUo.measurableSet (hAm z)
  · -- A free point over `C` lies in exactly one piece, and the section point on its orbit lies in
    -- the same piece.
    obtain ⟨z, hz, hxA⟩ := mem_iUnion₂.1 (hcover ▸ ⟨hx₁, hx₂⟩ : x ∈ ⋃ z ∈ T, A z)
    obtain ⟨g, p, hp, rfl⟩ := hAS z hxA
    refine ⟨z, ⟨hz, g, p, ⟨hp, (hAG z g _).1 hxA⟩, rfl⟩, ?_⟩
    rintro z' ⟨hz', g', p', ⟨-, hA'⟩, hx'⟩
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hz' hz hne) (hx' ▸ (hAG z' g' _).2 hA') hxA
  · -- The measure is the sum of the measures of the pieces.
    rw [← hcover, Measure.restrict_biUnion hT.to_subtype hdisj hAm, Measure.map_sum
      h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable.aemeasurable]
    congr 1
    funext z
    obtain ⟨hUo, -, hs, hμ, hfree, hinj, -⟩ := hprop z z.property
    rw [← inter_eq_right.2 (hAS z)]
    exact h.map_liouvilleMeasure_restrict_inter_eq B hUo hs hμ hfree hinj hexp hRB hper hlat hN
      (hAm z) fun g x hx ↦ (hAG z g x).2 hx

end TauCeti
