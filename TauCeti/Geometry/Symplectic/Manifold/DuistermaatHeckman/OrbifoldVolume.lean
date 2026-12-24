/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice
public import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Basic
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.InvariantLevel
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.GroupAction.Slice.FreeLocus
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Level.Presentation
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation.Volume

/-!
# The Duistermaat–Heckman density over locally free values

Let a torus `G` of dimension `n` act effectively on a connected symplectic manifold `(M, σ)` of
dimension `2N = 2 (r + n)`, with moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`). Let `C ⊆ 𝔤*` be an open set of values over which
the levels `μ⁻¹(c)` are compact and `G` acts locally freely: the stabilizers over `C` are finite,
but may be nontrivial. Then the reduced space `μ⁻¹(c) / G` is an orbifold. It is presented by a
proper étale groupoid: for a family of slices `s : Y → μ⁻¹(c)`, a map whose slice map
`(g, y) ↦ g • s y` is a local diffeomorphism `G × Y → μ⁻¹(c)` and which meets every orbit, the
objects are the points of `Y`, and the arrows from `y` to `y'` are all the elements `g` of `G` with
`g • s y = s y'`. The reduced symplectic form is the form `α = s^* σ` on `Y`. The *orbifold volume*
of `μ⁻¹(c) / G` is the integral of `α ^ r / r!` over this groupoid, for the orientation in which
`α ^ r` is positive. It is the weighted integral `TauCeti.Quiver.weightedIntegral`, in which each
isomorphism class counts with the inverse of the order of its isotropy group.

This file proves that the Duistermaat–Heckman measure `μ_* |σ ^ N / N!|` is absolutely continuous
over `C`, with density `(2π)ⁿ` times the orbifold volume of `μ⁻¹(c) / G`, for the Lebesgue measure
on `𝔤*` in which the weight lattice has covolume one.

For an effective action the density at `c` is also the volume of the free part of the reduced
space, the quotient of the points of `μ⁻¹(c)` with trivial stabilizer
(`duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure_of_faithfulSMul`, in the
namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`). So the task is to compare the two volumes.
On a locally free level the tangent spaces of the level are the kernels of `dμ`, and the points
with nontrivial stabilizer are null in the level
(`TauCeti.Lie.isNullSet_setOf_stabilizer_ne_bot_of_ker_mfderiv_le_range`), although the level
itself is null in `M`. Hence they are null in the slices, and the orbifold volume is the volume of
the free part, by
`TauCeti.SmoothTwoForm.IsNondegenerate.liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq`.

## Main results

* `duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_weightedIntegral`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: over locally free values, the Duistermaat–Heckman
  measure has density `(2π)ⁿ` times the orbifold volume of the reduced space.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268, Section 3.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2 (symplectic reduction at
  values where the action is locally free).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
-/

public section

noncomputable section

open CategoryTheory Function MeasureTheory Module MulAction Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section FreePart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] (IZ : ModelWithCorners ℝ EZ HZ) [IZ.Boundaryless]
  (Z : Type*) [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]
  [MulAction G Z] [ContMDiffSMul I IZ ∞ G Z] [ProperSMul G Z]

/-- The points of `Z` with trivial stabilizer, as an open submanifold on which `G` acts. It is
written as an invariant core to inherit the smooth action. -/
private abbrev freePart : Opens Z :=
  (⟨freeLocus G Z, ProperSMul.isOpen_freeLocus I IZ⟩ : Opens Z).invariantCore G

/-- The free part consists of the points with trivial stabilizer. -/
private theorem mem_freePart {z : Z} : z ∈ freePart I G IZ Z ↔ stabilizer G z = ⊥ := by
  rw [← mem_freeLocus G Z]
  exact Opens.mem_invariantCore.trans
    ⟨fun h ↦ by simpa using h 1, fun h g ↦ (freeLocus G Z).smul_mem g h⟩

/-- The action on the free part is free. -/
private theorem isCancelSMul_freePart : IsCancelSMul G (freePart I G IZ Z) := by
  refine isCancelSMul_iff_stabilizer_eq_bot.2 fun z ↦ ?_
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  have := (mem_freePart I G IZ Z).1 z.property
  rw [← Subgroup.mem_bot, ← this, mem_stabilizer_iff, ← Opens.coe_smul_invariantCore, hg]

/-- An injective equivariant map carries the free part onto the points of its image with trivial
stabilizer. -/
private theorem range_comp_val_freePart {M : Type*} [MulAction G M] {i : Z → M}
    (hi : Injective i) (hiG : ∀ (g : G) z, i (g • z) = g • i z) :
    range (fun p : freePart I G IZ Z ↦ i p) = range i ∩ {x | stabilizer G x = ⊥} := by
  have hstab (z : Z) : stabilizer G (i z) = stabilizer G z := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hiG, hi.eq_iff]
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact ⟨mem_range_self _, (hstab _).trans ((mem_freePart I G IZ Z).1 p.property)⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨⟨z, (mem_freePart I G IZ Z).2 ((hstab z).symm.trans hz)⟩, rfl⟩

end FreePart

namespace SmoothTwoForm.HamiltonianTorusData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {EZ HZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless]
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {r : ℕ}

section Level

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [T2Space Z]
  [CompactSpace Z] [MulAction G Z] [ContMDiffSMul I IZ ∞ G Z] {i : Z → M}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y] {s : Y → Z}

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [IZ.Boundaryless] [T2Space Z]
  [CompactSpace Z] in
/-- A level swept out by slices is locally free. -/
private theorem isotropy_eq_bot_of_isLocalDiffeomorph_smul
    (hs : IsLocalDiffeomorph (I.prod J) IZ ∞ fun p : G × Y ↦ p.1 • s p.2)
    (hsurj : ∀ z, ∃ g : G, ∃ y, g • s y = z) (z : Z) :
    (InfinitesimalAction.fundamental I G IZ Z).isotropy z = ⊥ := by
  have : CompleteSpace EZ := FiniteDimensional.completeSpace ℝ EZ
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨g, y, rfl⟩ := hsurj z
  have h1 := ((isLocalDiffeomorphAt_smul_slice_iff (I := I)
    (contMDiff_of_contMDiff_smul_slice hs.contMDiff).contMDiffOn isOpen_univ (mem_univ y)).1
      (hs (1, y))).1
  rw [isotropy_fundamental_smul, h1]
  exact LieSubalgebra.toSubmodule_injective (Submodule.map_bot _)

omit [I.Boundaryless] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [IZ.Boundaryless]
  [T2Space Z] [CompactSpace Z] in
/-- The tangent spaces of a locally free level are the kernels of the differential of the moment
map, read in the continuous dual `𝔤*`. -/
private theorem range_mfderiv_eq_ker_mfderiv (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsNondegenerate) (hdim : finrank ℝ EZ + finrank ℝ E = finrank ℝ E')
    (hi : Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ i) (hiG : ∀ (g : G) z, i (g • z) = g • i z)
    {c : StrongDual ℝ E}
    (hμi : ∀ z, (LinearMap.toContinuousLinearMap (μ (i z)) : StrongDual ℝ E) = c) {z : Z}
    (hz : (InfinitesimalAction.fundamental I G IZ Z).isotropy z = ⊥) :
    (mfderiv IZ 𝓘(ℝ, E') i z).range = (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E)
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) (i z)).ker := by
  have : CompleteSpace EZ := FiniteDimensional.completeSpace ℝ EZ
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have hinj := hi.isImmersion.mfderiv_injective (by simp) z
  have hiso := (isotropy_fundamental_eq_of_map_smul (I := I)
    (hi.contMDiff.mdifferentiable (by simp) z) (hiG · z) hinj).symm.trans hz
  have hreg := (h.toIsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff
    (hσ.nondegenerate_bilinFormAt (i z))).2 hiso
  exact IsRegularPoint.range_mfderiv_eq_ker_mfderiv (y := c) (.of_forall hμi)
    (isRegularPoint_iff.2 hreg) hinj
    (by rw [← hdim, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
      Subspace.dual_finrank_eq])

/-- **The reduced form of the free part of a locally free level and its volume.** Let `i : Z → M` be
an equivariant smooth embedding of a compact manifold into the level of `μ` over `c`, of the
dimension of a regular level, and let `s : Y → Z` be a family of slices meeting every orbit. The
quotient of the free part of `Z` carries a form `τ` pulling back to the restriction of `σ`, and its
Liouville volume is the orbifold volume of the slice presentation. -/
private theorem exists_mpullback_eq_and_liouvilleMeasure_univ_eq [FaithfulSMul G M]
    [PreconnectedSpace M] [T2Space M] [LindelofSpace M] [Fact (finrank ℝ F = 2 * r)]
    [Fact (finrank ℝ (ProperSMul.QuotientModelSpace E EZ) = 2 * r)]
    [T2Space Y] [SecondCountableTopology Y] (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ EZ + finrank ℝ E = finrank ℝ E')
    (hi : Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ i) (hiG : ∀ (g : G) z, i (g • z) = g • i z)
    {c : StrongDual ℝ E}
    (hμi : ∀ z, (LinearMap.toContinuousLinearMap (μ (i z)) : StrongDual ℝ E) = c)
    (hs : IsLocalDiffeomorph (I.prod J) IZ ∞ fun p : G × Y ↦ p.1 • s p.2)
    (hsurj : ∀ z, ∃ g : G, ∃ y, g • s y = z) {α : SmoothTwoForm J Y} (hα : α.IsNondegenerate)
    (hασ : α.val = TauCeti.mpullback J 𝓘(ℝ, E') (i ∘ s) σ.val) [ProperSMul G Z]
    [ProperSMul G (freePart I G IZ Z)] [IsCancelSMul G (freePart I G IZ Z)]
    [MeasurableSpace (orbitRel.Quotient G (freePart I G IZ Z))]
    [BorelSpace (orbitRel.Quotient G (freePart I G IZ Z))]
    [LindelofSpace (orbitRel.Quotient G (freePart I G IZ Z))] :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G IZ (freePart I G IZ Z)
    ∃ τ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
        (orbitRel.Quotient G (freePart I G IZ Z)),
      TauCeti.mpullback IZ 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
          (Quotient.mk (orbitRel G (freePart I G IZ Z))) τ.val =
        TauCeti.mpullback IZ 𝓘(ℝ, E') (fun p : freePart I G IZ Z ↦ i p) σ.val ∧
      τ.liouvilleMeasure r univ = ENNReal.ofReal (Quiver.weightedIntegral
        (C := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y))
        (hα.volumeOrientation Fact.out) (α.volumeForm r).val) := by
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G IZ (freePart I G IZ Z)
  have hiso := isotropy_eq_bot_of_isLocalDiffeomorph_smul hs hsurj
  have hker z := h.range_mfderiv_eq_ker_mfderiv hσ.isNondegenerate hdim hi hiG hμi (hiso z)
  let T : Module.Dual ℝ (GroupLieAlgebra I G) ≃ₗ[ℝ] StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)
  -- The reduced form of the free part of the level.
  have hval : ContMDiff IZ IZ ∞ (Subtype.val : freePart I G IZ Z → Z) := contMDiff_subtypeVal
  have hiP : Manifold.IsImmersion IZ 𝓘(ℝ, E') ∞ (i ∘ (Subtype.val : freePart I G IZ Z → Z)) :=
    hi.isImmersion.comp (Manifold.IsImmersion.of_opens _) (by simp)
  obtain ⟨τ, ⟨-, hτ⟩, -⟩ :=
    h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback_of_isImmersion hσ hiP
      (c := T.symm c) (fun g p ↦ hiG g p)
      (fun p ↦ T.injective ((hμi p).trans (T.apply_symm_apply c).symm)) fun p ↦ by
        rw [Manifold.range_mfderiv_comp_subtype_val, hker]
        ext v
        exact (congrArg (· = 0)
          (h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply _ v)).to_iff.trans
            (map_eq_zero_iff T T.injective)
  have hτ' := congrArg Subtype.val hτ
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback] at hτ'
  refine ⟨τ, hτ', ?_⟩
  have hs' : ContMDiff J IZ ∞ s := contMDiff_of_contMDiff_smul_slice hs.contMDiff
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hid := hi.contMDiff.mdifferentiable h0
  let : MeasurableSpace EZ := borel EZ
  have : BorelSpace EZ := ⟨rfl⟩
  have := ChartedSpace.secondCountable_of_lindelof E' M
  have := ChartedSpace.locallyCompactSpace E' M
  have := hi.isEmbedding.secondCountableTopology
  have hnull : IsNullSet IZ {z : Z | stabilizer G z ≠ ⊥} :=
    Lie.isNullSet_setOf_stabilizer_ne_bot_of_ker_mfderiv_le_range I (i := i)
      (f := fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
      (fun g x ↦ by rw [h.apply_smul_eq]) hiG hi.isEmbedding.injective
      (fun z ↦ h.toIsMomentMap.contMDiff_toContinuousLinearMap.mdifferentiable h0 _) hid
      fun z ↦ (hker z).ge
  obtain ⟨hfin, hvol⟩ := hα.liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq
    (r := r) hs hsurj hnull (hασ.trans (mpullback_comp (hs'.mdifferentiable h0) hid _))
    (fun z ↦ mem_freePart I G IZ Z) (ProperSMul.contMDiff_quotientMk (I := I) (I' := IZ))
    Quotient.mk_surjective (fun p p' ↦ by
      rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
      exact exists_congr fun g ↦ Subtype.ext_iff)
    (hτ'.trans (mpullback_comp (hval.mdifferentiable h0) hid _))
  rw [hvol, ofReal_measureReal hfin.ne]

end Level

/-- **The Duistermaat–Heckman density over locally free values is the orbifold volume.** Let a torus
`G` of dimension `n` act effectively on a connected Lindelöf symplectic manifold `(M, σ)` of
dimension `2N = 2 (r + n)`, with moment map `μ`, and let `C ⊆ 𝔤*` be open. For `c ∈ C` let the level
`μ⁻¹(c)` be presented by an equivariant smooth embedding `i c` of a compact manifold `Z c`, and let
`s c : Y c → Z c` be a family of slices meeting every orbit: its slice map `(g, y) ↦ g • s c y` is a
local diffeomorphism. Such slices exist exactly when `G` acts locally freely on the level
(`TauCeti.exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot`); the stabilizers may be
nontrivial. Let `α c = (i c ∘ s c)^* σ` be the reduced form on the slices.

Then the Duistermaat–Heckman measure restricted to `C` is `(2π)ⁿ` times the Lebesgue measure for
which the weight lattice has covolume one, with density at `c` the orbifold volume of the reduced
space `μ⁻¹(c) / G`: the weighted integral of `(α c) ^ r / r!`, in its symplectic orientation, over
the slice presentation, whose arrows from `y` to `y'` are the `g` with `g • s c y = s c y'`. The
data over values outside `C` play no role; there `Y c` may be taken empty. -/
theorem duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_weightedIntegral [ConnectedSpace G]
    [FaithfulSMul G M] [PreconnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] {n N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ F = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hn : finrank ℝ E = n)
    (hN : r + n = N) (hEZ : finrank ℝ EZ = 2 * r + n) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    {Z : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (Z c)] [∀ c, ChartedSpace HZ (Z c)]
    [∀ c, IsManifold IZ ∞ (Z c)] [∀ c, T2Space (Z c)] [∀ c, CompactSpace (Z c)]
    [∀ c, MulAction G (Z c)] [∀ c, ContMDiffSMul I IZ ∞ G (Z c)] {i : ∀ c, Z c → M}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ (i c))
    (hiG : ∀ c ∈ C, ∀ (g : G) z, i c (g • z) = g • i c z)
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c})
    {Y : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (Y c)] [∀ c, ChartedSpace K (Y c)]
    [∀ c, IsManifold J ∞ (Y c)] [∀ c, T2Space (Y c)] [∀ c, SecondCountableTopology (Y c)]
    {s : ∀ c, Y c → Z c}
    (hs : ∀ c ∈ C, IsLocalDiffeomorph (I.prod J) IZ ∞ fun p : G × Y c ↦ p.1 • s c p.2)
    (hsurj : ∀ c ∈ C, ∀ z, ∃ g : G, ∃ y, g • s c y = z) {α : ∀ c, SmoothTwoForm J (Y c)}
    (hα : ∀ c, (α c).IsNondegenerate)
    (hασ : ∀ c ∈ C, (α c).val = TauCeti.mpullback J 𝓘(ℝ, E') (i c ∘ s c) σ.val) :
    (σ.duistermaatHeckmanMeasure N
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (isIntegralLattice_periodLatticeMap I G).dualMeasure.withDensity
          (C.indicator fun c ↦ ENNReal.ofReal (Quiver.weightedIntegral
            (C := InducedCategory (ActionCategory G (Z c)) fun y : Y c ↦
              ActionCategory.objEquiv G (Z c) (s c y))
            ((hα c).volumeOrientation Fact.out) ((α c).volumeForm r).val)) := by
  have (c : StrongDual ℝ E) : ContinuousSMul G (Z c) :=
    ContMDiffSMul.continuousSMul (I := I) (I' := IZ) ∞
  have (c : StrongDual ℝ E) : ProperSMul G (Z c) := properSMul_of_compactSpace G (Z c)
  have := IZ.secondCountableTopology
  have (c : StrongDual ℝ E) : SecondCountableTopology (Z c) :=
    ChartedSpace.secondCountable_of_sigmaCompact HZ (Z c)
  -- The free parts of the levels, and their quotient manifolds.
  let P (c : StrongDual ℝ E) := freePart I G IZ (Z c)
  have (c : StrongDual ℝ E) : ProperSMul G (P c) := properSMul_of_compactSpace G (P c)
  have (c : StrongDual ℝ E) : IsCancelSMul G (P c) := isCancelSMul_freePart I G IZ (Z c)
  let _ (c : StrongDual ℝ E) := ProperSMul.orbitRelQuotientChartedSpace I G IZ (P c)
  let _ (c : StrongDual ℝ E) : MeasurableSpace (orbitRel.Quotient G (P c)) := borel _
  have (c : StrongDual ℝ E) : BorelSpace (orbitRel.Quotient G (P c)) := ⟨rfl⟩
  have : Fact (finrank ℝ (ProperSMul.QuotientModelSpace E EZ) = 2 * r) :=
    ⟨by rw [ProperSMul.finrank_quotientModelSpace, hEZ, hn, Nat.add_sub_cancel]⟩
  have hdim : finrank ℝ EZ + finrank ℝ E = finrank ℝ E' := by
    rw [hEZ, hn, Fact.out (p := finrank ℝ E' = 2 * N), ← hN]
    ring
  have hμi {c : StrongDual ℝ E} (hc : c ∈ C) (z : Z c) :
      (LinearMap.toContinuousLinearMap (μ (i c z)) : StrongDual ℝ E) = c :=
    (hrange c hc).subset (mem_range_self z)
  choose! τ hτ hvol using fun c (hc : c ∈ C) ↦
    h.exists_mpullback_eq_and_liouvilleMeasure_univ_eq (r := r) hσ hdim (hi c hc) (hiG c hc)
      (hμi hc) (hs c hc) (hsurj c hc) (hα c) (hασ c hc)
  rw [h.duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure_of_faithfulSMul
    hσ.isNondegenerate hn hN hC (P := fun c ↦ P c) (X := fun c ↦ orbitRel.Quotient G (P c))
    (i := fun c p ↦ i c p) (π := fun c ↦ Quotient.mk (orbitRel G (P c))) (τ := τ)
    (fun c hc ↦ (hi c hc).comp (Manifold.IsSmoothEmbedding.of_opens _) (by simp))
    (fun c hc ↦ by
      rw [← hrange c hc, range_comp_val_freePart I G IZ _ (hi c hc).isEmbedding.injective
        (hiG c hc)])
    (fun c _ ↦ (ProperSMul.contMDiff_quotientMk (I := I) (I' := IZ)).mdifferentiable (by simp))
    (fun c _ ↦ Quotient.mk_surjective) (fun c hc p p' ↦ ?_) hτ]
  · congr 2
    exact indicator_congr fun c hc ↦ hvol c hc
  · rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
    refine exists_congr fun g ↦ ?_
    rw [← hiG c hc, (hi c hc).isEmbedding.injective.eq_iff, Subtype.ext_iff,
      Opens.coe_smul_invariantCore]

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
