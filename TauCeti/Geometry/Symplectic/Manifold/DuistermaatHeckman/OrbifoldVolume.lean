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
import TauCeti.Geometry.Manifold.GroupAction.Slice.Cover
import TauCeti.Geometry.Manifold.GroupAction.Slice.FreeLocus
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.EffectiveQuotient
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Level.Presentation
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation.Volume
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Isogeny
import TauCeti.Topology.Algebra.GroupAction.Effective

/-!
# The Duistermaat–Heckman density over locally free values

Let a torus `G` of dimension `n` act on a connected symplectic manifold `(M, σ)` of dimension
`2N = 2 (r + n)`, with moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`). The
action need not be effective. Let `C ⊆ 𝔤*` be an open set of values over which the levels `μ⁻¹(c)`
are compact and `G` acts locally freely: the stabilizers over `C` are finite, but may be nontrivial.
Then the reduced space `μ⁻¹(c) / G` is an orbifold. It is presented by a proper étale groupoid: for
a family of slices `s : Y → μ⁻¹(c)`, a map whose slice map `(g, y) ↦ g • s y` is a local
diffeomorphism `G × Y → μ⁻¹(c)` and which meets every orbit, the objects are the points of `Y`, and
the arrows from `y` to `y'` are all the elements `g` of `G` with `g • s y = s y'`. The reduced
symplectic form is the form `α = s^* σ` on `Y`. The *orbifold volume* of `μ⁻¹(c) / G` is the
integral of `α ^ r / r!` over this groupoid, for the orientation in which `α ^ r` is positive. It is
the weighted integral `TauCeti.Quiver.weightedIntegral`, in which each isomorphism class counts with
the inverse of the order of its isotropy group. This is the order of the full stabilizer in `G`,
including the elements that act trivially on all of `M`.

This file proves that the Duistermaat–Heckman measure `μ_* |σ ^ N / N!|` is absolutely continuous
over `C`, with density `(2π)ⁿ` times the orbifold volume of `μ⁻¹(c) / G`, for the Lebesgue measure
on `𝔤*` in which the weight lattice has covolume one.

For an effective action the density at `c` is also the volume of the free part of the reduced
space, the quotient of the points of `μ⁻¹(c)` with trivial stabilizer
(`duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure_of_faithfulSMul`, in the
namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`). On a locally free level the tangent spaces
of the level are the kernels of `dμ`, and the points with nontrivial stabilizer are null in the
level (`TauCeti.Lie.isNullSet_setOf_stabilizer_ne_bot_of_ker_mfderiv_le_range`), although the level
itself is null in `M`. Hence they are null in the slices, and the orbifold volume is the volume of
the free part, by
`TauCeti.SmoothTwoForm.IsNondegenerate.liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq`.

In general let `K` be the kernel of the action. If `C` contains a value of `μ`, then `K` is finite,
the projection `φ : G → G ⧸ K` is an isogeny of tori, and `G ⧸ K` acts effectively with a moment map
`ν` such that `μ x = ν x ∘ dφ`. Two factors `|K|` then cancel:

* the orbifold volume counted with stabilizers in `G` is `1 / |K|` times the volume of the free part
  for `G ⧸ K`, because the generic stabilizer in `G` is `K`;
* the weight lattice of `G ⧸ K` has index `|K|` in that of `G`, so passing from `ν` to `μ` divides
  the density by `|K|`
  (`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_restrict_image_eq_smul_withDensity_of_comp`).

For example let the circle act on a symplectic manifold through its `m`-th power map. The moment map
is then multiplied by `m`, so the density with respect to a fixed Lebesgue measure is divided by
`m`, and so is the orbifold volume of each reduced space.

## Main results

* `duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_weightedIntegral`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: over locally free values, the Duistermaat–Heckman
  measure has density `(2π)ⁿ` times the orbifold volume of the reduced space. The action may have a
  finite kernel.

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
open ProperSMul (freeLocusOpens)
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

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

omit [J.Boundaryless] in
/-- **No level over `C`.** If the levels `Z c` over `C` are empty, then so is the preimage of `C`,
and both the Duistermaat–Heckman measure over `C` and the orbifold volumes vanish. -/
private theorem duistermaatHeckmanMeasure_restrict_eq_of_isEmpty [LindelofSpace M]
    [MeasurableSpace M] [BorelSpace M] {n N : ℕ} [Fact (finrank ℝ E' = 2 * N)]
    [Fact (finrank ℝ F = 2 * r)] [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    {Z : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (Z c)] [∀ c, MulAction G (Z c)]
    {i : ∀ c, Z c → M} (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c})
    {Y : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (Y c)] [∀ c, ChartedSpace K (Y c)]
    [∀ c, IsManifold J ∞ (Y c)]
    (s : ∀ c, Y c → Z c) {α : ∀ c, SmoothTwoForm J (Y c)} (hα : ∀ c, (α c).IsNondegenerate)
    (hZ : ∀ c ∈ C, IsEmpty (Z c)) :
    (σ.duistermaatHeckmanMeasure N
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (isIntegralLattice_periodLatticeMap I G).dualMeasure.withDensity
          (C.indicator fun c ↦ ENNReal.ofReal (Quiver.weightedIntegral
            (C := InducedCategory (ActionCategory G (Z c)) fun y : Y c ↦
              ActionCategory.objEquiv G (Z c) (s c y))
            ((hα c).volumeOrientation Fact.out) ((α c).volumeForm r).val)) := by
  have hempty : (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' C = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦
      have := hZ _ hx
      ((hrange _ hx).superset (mem_singleton _)).elim fun z _ ↦ isEmptyElim z
  rw [duistermaatHeckmanMeasure_def, Measure.restrict_map
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable hC.measurableSet,
    hempty, Measure.restrict_empty, Measure.map_zero, indicator_eq_zero.2 ?_]
  · exact (smul_eq_zero_of_right _ withDensity_zero).symm
  refine disjoint_left.2 fun c hc hcC ↦ hc ?_
  have := hZ c hcC
  have : IsEmpty (Y c) := (s c).isEmpty
  have hzero : ((α c).volumeForm r).val = 0 := funext fun y ↦ isEmptyElim y
  simp [hzero]

section Level

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [T2Space Z]
  [CompactSpace Z] [MulAction G Z] [ContMDiffSMul I IZ ∞ G Z] {i : Z → M}

omit [I.Boundaryless] [IsTopologicalGroup G] [T2Space G] in
/-- **Locally free levels of effective actions.** Let `G` act effectively, and let `i : Z → M` be an
equivariant smooth embedding of a compact manifold into a level of `μ`, of the dimension of a
regular level, on which `G` acts locally freely. Then the tangent spaces of `Z` are the kernels of
`dμ`, and the points of `Z` with nontrivial stabilizer form a null set. -/
private theorem range_mfderiv_eq_ker_and_isNullSet [MeasurableSpace EZ] [BorelSpace EZ]
    [FaithfulSMul G M] [PreconnectedSpace M] [T2Space M] [LindelofSpace M]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (hdim : finrank ℝ EZ + finrank ℝ E = finrank ℝ E')
    (hi : Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ i) (hiG : ∀ (g : G) z, i (g • z) = g • i z)
    (hiso : ∀ z, (InfinitesimalAction.fundamental I G IZ Z).isotropy z = ⊥)
    {c : StrongDual ℝ E}
    (hμi : ∀ z, (LinearMap.toContinuousLinearMap (μ (i z)) : StrongDual ℝ E) = c) :
    (∀ z, (mfderiv IZ 𝓘(ℝ, E') i z).range = (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E)
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) (i z)).ker) ∧
    IsNullSet IZ {z : Z | stabilizer G z ≠ ⊥} := by
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hid := hi.contMDiff.mdifferentiable h0
  have hker z :=
    have hinj := hi.isImmersion.mfderiv_injective h0 z
    h.toIsMomentMap.range_mfderiv_eq_ker_mfderiv_toContinuousLinearMap
      (hσ.nondegenerate_bilinFormAt (i z))
      ((isotropy_fundamental_eq_of_map_smul (I := I) (hid z) (hiG · z) hinj).symm.trans (hiso z))
      (.of_forall hμi) hinj hdim
  have := ChartedSpace.secondCountable_of_lindelof E' M
  have := ChartedSpace.locallyCompactSpace E' M
  have := hi.isEmbedding.secondCountableTopology
  exact ⟨hker, Lie.isNullSet_setOf_stabilizer_ne_bot_of_ker_mfderiv_le_range I (i := i)
    (f := fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (fun g x ↦ by rw [h.apply_smul_eq]) hiG
    (fun z ↦ h.toIsMomentMap.contMDiff_toContinuousLinearMap.mdifferentiable h0 _) hid
    fun z ↦ (hker z).ge⟩

end Level

section Cover

/-! ### The density of an effective torus from slices for a finite cover

The slices of a noneffective action are slices for the group `L` acting, not for its effective
quotient `G`. So in this section `L` acts on the levels through a homomorphism `φ : L → G` with
bijective differential and finite kernel, and the moment map belongs to the effective torus `G`. -/

variable {EL HL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL} [IL.Boundaryless]
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [CommGroup L] [LieGroup IL ∞ L]
  [IsTopologicalGroup L] [T2Space L] [CompactSpace L]

section Descent

variable {φ : L →ₜ* G} [MulAction L M] [ContMDiffSMul IL 𝓘(ℝ, E') ∞ L M]

omit [I.Boundaryless] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [IL.Boundaryless]
  [IsTopologicalGroup L] [T2Space L] in
/-- If `L` acts through a homomorphism `φ : L → G` and locally freely at one point, then `φ` has
injective differential and finite kernel. -/
private theorem injective_groupLieAlgebraMap_and_finite_ker [T2Space M]
    (hsmul : ∀ (l : L) (x : M), l • x = φ l • x)
    {x : M} (hx : (InfinitesimalAction.fundamental IL L 𝓘(ℝ, E') M).isotropy x = ⊥) :
    Injective ((φ : L →* G).groupLieAlgebraMap IL I) ∧ Finite φ.ker := by
  have : ContinuousSMul L M := ContMDiffSMul.continuousSMul (I := IL) (I' := 𝓘(ℝ, E')) ∞
  have : ProperSMul L M := properSMul_of_compactSpace L M
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_,
    ((ProperSMul.finite_stabilizer_of_isotropy_eq_bot IL hx).subset fun l hl ↦ ?_).to_subtype⟩
  · have hmem := ((φ : L →* G).groupLieAlgebraMap_mem_isotropy_fundamental_iff
      ((Lie.contMDiff_of_continuous_monoidHom φ φ.continuous).mdifferentiableAt (by simp)) hsmul
      (I' := 𝓘(ℝ, E')) (x := x) (η := ξ)).1 (hξ ▸ zero_mem _)
    rwa [hx, LieSubalgebra.mem_bot] at hmem
  · rw [SetLike.mem_coe, mem_stabilizer_iff, hsmul, show φ l = 1 from hl, one_smul]

omit [I.Boundaryless] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [IL.Boundaryless]
  [IsTopologicalGroup L] [T2Space L] [CompactSpace L] in
/-- If `L` acts through a surjective homomorphism `φ : L → G` with bijective differential, then its
moment maps are the maps `x ↦ ν x ∘ dφ` for the moment maps `ν` of `G`. -/
private theorem exists_eq_comp_groupLieAlgebraMap {μ : M → Module.Dual ℝ (GroupLieAlgebra IL L)}
    (h : σ.HamiltonianTorusData μ) (hsmul : ∀ (l : L) (x : M), l • x = φ l • x)
    (hφ : Bijective ((φ : L →* G).groupLieAlgebraMap IL I)) (hφs : Surjective φ) :
    ∃ ν : M → Module.Dual ℝ (GroupLieAlgebra I G), σ.HamiltonianTorusData ν ∧
      ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ EL) =
        (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E).comp
          ((φ : L →* G).groupLieAlgebraMap IL I) := by
  have hν (x : M) := (φ.dualGroupLieAlgebraEquiv_symm_apply_comp_groupLieAlgebraMap hφ
    (LinearMap.toContinuousLinearMap (μ x))).symm
  refine ⟨_, of_comp_monoidHom (φ : L →* G) ((Lie.contMDiff_of_continuous_monoidHom φ
    φ.continuous).mdifferentiableAt (by simp)) hsmul hφs hφ.2 ?_, hν⟩
  convert h using 2 with x
  exact congrArg ContinuousLinearMap.toLinearMap (hν x).symm

end Descent

section Slices

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [T2Space Z]
  [CompactSpace Z] [MulAction G Z] [ContMDiffSMul I IZ ∞ G Z] [MulAction L Z]
  [ContMDiffSMul IL IZ ∞ L Z] {i : Z → M}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y] {s : Y → Z}

omit [I.Boundaryless] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [IZ.Boundaryless]
  [IsTopologicalGroup L] [T2Space L] [CompactSpace L] [T2Space Z] [CompactSpace Z] in
/-- If `L` acts through a homomorphism `φ : L → G` with bijective differential, and has slices
meeting every orbit, then `G` acts locally freely. -/
private theorem isotropy_eq_bot_of_slices (φ : L →ₜ* G)
    (hφ : Bijective ((φ : L →* G).groupLieAlgebraMap IL I))
    (hsmul : ∀ (l : L) (z : Z), l • z = φ l • z)
    (hs : IsLocalDiffeomorph (IL.prod J) IZ ∞ fun p : L × Y ↦ p.1 • s p.2)
    (hsurj : ∀ z, ∃ l : L, ∃ y, l • s y = z) (z : Z) :
    (InfinitesimalAction.fundamental I G IZ Z).isotropy z = ⊥ := by
  refine (LieSubalgebra.eq_bot_iff _).2 fun η hη ↦ ?_
  obtain ⟨ξ, rfl⟩ := hφ.2 η
  have hξ := ((φ : L →* G).groupLieAlgebraMap_mem_isotropy_fundamental_iff
    ((Lie.contMDiff_of_continuous_monoidHom φ φ.continuous).mdifferentiableAt (by simp)) hsmul).1 hη
  rw [isotropy_eq_bot_of_isLocalDiffeomorph_smul hs (hsurj z), LieSubalgebra.mem_bot] at hξ
  rw [hξ, map_zero]

omit [IsTopologicalGroup G] [T2Space G] in
/-- **The volume of the free part of a locally free level.** Let `L` act on `Z` through a
homomorphism `φ` onto `G` with finite kernel, and let `s : Y → Z` be a family of slices for `L`
meeting every orbit. If the points of `Z` with nontrivial stabilizer in `G` are null, and `τ` is a
form on the quotient of the free part of `Z` by `G` pulling back to the restriction of `η`, then the
Liouville volume of `τ` is `|ker φ|` times the orbifold volume of the slice presentation. -/
private theorem liouvilleMeasure_univ_eq_card_ker_mul_weightedIntegral [MeasurableSpace EZ]
    [BorelSpace EZ] [Fact (finrank ℝ F = 2 * r)]
    [Fact (finrank ℝ (ProperSMul.QuotientModelSpace E EZ) = 2 * r)] [SecondCountableTopology Z]
    [T2Space Y] [SecondCountableTopology Y] {φ : L →ₜ* G} (hφs : Surjective φ) [Finite φ.ker]
    (hsmul : ∀ (l : L) (z : Z), l • z = φ l • z)
    (hnull : IsNullSet IZ {z : Z | stabilizer G z ≠ ⊥})
    (hs : IsLocalDiffeomorph (IL.prod J) IZ ∞ fun p : L × Y ↦ p.1 • s p.2)
    (hsurj : ∀ z, ∃ l : L, ∃ y, l • s y = z) {α : SmoothTwoForm J Y} (hα : α.IsNondegenerate)
    {η : RoughForm IZ Z ℝ 2} (hαη : α.val = TauCeti.mpullback J IZ s η) [ProperSMul G Z]
    [ProperSMul G (freeLocusOpens I G IZ Z)] [IsCancelSMul G (freeLocusOpens I G IZ Z)]
    [MeasurableSpace (orbitRel.Quotient G (freeLocusOpens I G IZ Z))]
    [BorelSpace (orbitRel.Quotient G (freeLocusOpens I G IZ Z))]
    [LindelofSpace (orbitRel.Quotient G (freeLocusOpens I G IZ Z))] :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G IZ (freeLocusOpens I G IZ Z)
    ∀ (τ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
        (orbitRel.Quotient G (freeLocusOpens I G IZ Z))),
      TauCeti.mpullback IZ 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
          (Quotient.mk (orbitRel G (freeLocusOpens I G IZ Z))) τ.val =
        TauCeti.mpullback IZ IZ (Subtype.val : freeLocusOpens I G IZ Z → Z) η →
      τ.liouvilleMeasure r univ = Nat.card φ.ker * ENNReal.ofReal (Quiver.weightedIntegral
        (C := InducedCategory (ActionCategory L Z) fun y : Y ↦ ActionCategory.objEquiv L Z (s y))
        (hα.volumeOrientation Fact.out) (α.volumeForm r).val) := by
  intro τ hτ
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G IZ (freeLocusOpens I G IZ Z)
  have : ContinuousSMul L Z := ContMDiffSMul.continuousSMul (I := IL) (I' := IZ) ∞
  have hker0 : Nat.card φ.ker ≠ 0 := Nat.card_pos.ne'
  obtain ⟨hfin, hvol⟩ := hα.liouvilleMeasure_lt_top_and_weightedIntegral_volumeForm_eq
    (r := r) hs hsurj hαη (P := freeLocusOpens I G IZ Z)
    (hnull.mono fun z hz hz' ↦ hz ((ProperSMul.mem_freeLocusOpens I IZ).2 hz'))
    (fun l z hz ↦ by
      rw [ProperSMul.mem_freeLocusOpens, ← mem_freeLocus] at hz ⊢
      rw [hsmul]
      exact (freeLocus G Z).smul_mem _ hz)
    hker0 (fun z hz ↦ by
      -- The stabilizer in `L` of a point at which `G` acts freely is `ker φ`.
      refine congrArg (fun S : Subgroup L ↦ Nat.card S) (Subgroup.ext fun l ↦ ?_)
      rw [mem_stabilizer_iff, hsmul, ← mem_stabilizer_iff,
        (ProperSMul.mem_freeLocusOpens I IZ).1 hz, Subgroup.mem_bot]
      exact MonoidHom.mem_ker.symm)
    (ProperSMul.contMDiff_quotientMk (I := I) (I' := IZ)) Quotient.mk_surjective (fun p p' ↦ by
      rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq, hφs.exists]
      refine exists_congr fun l ↦ ?_
      rw [Subtype.ext_iff, Opens.coe_smul_invariantCore, hsmul]) hτ
  rw [hvol, ENNReal.ofReal_mul (by positivity), ofReal_measureReal hfin.ne,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hker0) (ENNReal.natCast_ne_top _), one_mul]

omit [IsTopologicalGroup G] [T2Space G] in
/-- **The reduced form of the free part of a locally free level and its volume.** Let `G` act
effectively, and let `i : Z → M` be an equivariant smooth embedding of a compact manifold into the
level of `μ` over `c`, of the dimension of a regular level. Let `L` act on `Z` through a
homomorphism `φ` onto `G` with bijective differential and finite kernel, and let `s : Y → Z` be a
family of slices for `L` meeting every orbit. The quotient of the free part of `Z` by `G` carries a
form `τ` pulling back to the restriction of `σ`, and its Liouville volume is `|ker φ|` times the
orbifold volume of the slice presentation. -/
private theorem exists_mpullback_eq_and_liouvilleMeasure_univ_eq [FaithfulSMul G M]
    [PreconnectedSpace M] [T2Space M] [LindelofSpace M] [Fact (finrank ℝ F = 2 * r)]
    [Fact (finrank ℝ (ProperSMul.QuotientModelSpace E EZ) = 2 * r)]
    [T2Space Y] [SecondCountableTopology Y] (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ EZ + finrank ℝ E = finrank ℝ E')
    {φ : L →ₜ* G} (hφ : Bijective ((φ : L →* G).groupLieAlgebraMap IL I)) (hφs : Surjective φ)
    [Finite φ.ker] (hsmul : ∀ (l : L) (z : Z), l • z = φ l • z)
    (hi : Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ i) (hiG : ∀ (g : G) z, i (g • z) = g • i z)
    {c : StrongDual ℝ E}
    (hμi : ∀ z, (LinearMap.toContinuousLinearMap (μ (i z)) : StrongDual ℝ E) = c)
    (hs : IsLocalDiffeomorph (IL.prod J) IZ ∞ fun p : L × Y ↦ p.1 • s p.2)
    (hsurj : ∀ z, ∃ l : L, ∃ y, l • s y = z) {α : SmoothTwoForm J Y} (hα : α.IsNondegenerate)
    (hασ : α.val = TauCeti.mpullback J 𝓘(ℝ, E') (i ∘ s) σ.val) [ProperSMul G Z]
    [ProperSMul G (freeLocusOpens I G IZ Z)]
    [IsCancelSMul G (freeLocusOpens I G IZ Z)]
    [MeasurableSpace (orbitRel.Quotient G (freeLocusOpens I G IZ Z))]
    [BorelSpace (orbitRel.Quotient G (freeLocusOpens I G IZ Z))]
    [LindelofSpace (orbitRel.Quotient G (freeLocusOpens I G IZ Z))] :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G IZ (freeLocusOpens I G IZ Z)
    ∃ τ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
        (orbitRel.Quotient G (freeLocusOpens I G IZ Z)),
      TauCeti.mpullback IZ 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
          (Quotient.mk (orbitRel G (freeLocusOpens I G IZ Z))) τ.val =
        TauCeti.mpullback IZ 𝓘(ℝ, E') (fun p : freeLocusOpens I G IZ Z ↦ i p) σ.val ∧
      τ.liouvilleMeasure r univ = Nat.card φ.ker * ENNReal.ofReal (Quiver.weightedIntegral
        (C := InducedCategory (ActionCategory L Z) fun y : Y ↦ ActionCategory.objEquiv L Z (s y))
        (hα.volumeOrientation Fact.out) (α.volumeForm r).val) := by
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G IZ (freeLocusOpens I G IZ Z)
  let : MeasurableSpace EZ := borel EZ
  have : BorelSpace EZ := ⟨rfl⟩
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hid := hi.contMDiff.mdifferentiable h0
  obtain ⟨hker, hnull⟩ := h.range_mfderiv_eq_ker_and_isNullSet hσ.isNondegenerate hdim hi hiG
    (isotropy_eq_bot_of_slices φ hφ hsmul hs hsurj) hμi
  let T : Module.Dual ℝ (GroupLieAlgebra I G) ≃ₗ[ℝ] StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)
  -- The reduced form of the free part of the level.
  have hval : ContMDiff IZ IZ ∞ (Subtype.val : freeLocusOpens I G IZ Z → Z) :=
    contMDiff_subtypeVal
  have hiP : Manifold.IsImmersion IZ 𝓘(ℝ, E') ∞
      (i ∘ (Subtype.val : freeLocusOpens I G IZ Z → Z)) :=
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
  have hs' : ContMDiff J IZ ∞ s := contMDiff_of_contMDiff_smul_slice hs.contMDiff
  have := ChartedSpace.secondCountable_of_lindelof E' M
  have := hi.isEmbedding.secondCountableTopology
  exact ⟨τ, hτ', liouvilleMeasure_univ_eq_card_ker_mul_weightedIntegral hφs hsmul hnull hs hsurj hα
    (hασ.trans (mpullback_comp (hs'.mdifferentiable h0) hid _)) τ
    (hτ'.trans (mpullback_comp (hval.mdifferentiable h0) hid _))⟩

end Slices

variable [ConnectedSpace G] [FaithfulSMul G M] [PreconnectedSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {n N : ℕ} [Fact (finrank ℝ E' = 2 * N)]
  [Fact (finrank ℝ F = 2 * r)] {φ : L →ₜ* G} [Finite φ.ker]

/-- **The density of an effective torus from slices for a finite cover.** Let `G` act effectively
with moment map `μ`, and let the levels over the open set `C ⊆ 𝔤*` be presented by compact manifolds
`Z c`. Let `L` act on them through a homomorphism `φ` onto `G` with bijective differential and
finite kernel, with families of slices `s c : Y c → Z c` meeting every orbit. Then the
Duistermaat–Heckman measure of `μ` has over `C` the density `(2π)ⁿ |ker φ|` times the orbifold
volume of the slice presentations. -/
private theorem duistermaatHeckmanMeasure_restrict_eq_of_cover
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hn : finrank ℝ E = n)
    (hN : r + n = N) (hEZ : finrank ℝ EZ = 2 * r + n)
    (hφ : Bijective ((φ : L →* G).groupLieAlgebraMap IL I)) (hφs : Surjective φ)
    {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    {Z : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (Z c)] [∀ c, ChartedSpace HZ (Z c)]
    [∀ c, IsManifold IZ ∞ (Z c)] [∀ c, T2Space (Z c)] [∀ c, CompactSpace (Z c)]
    [∀ c, MulAction G (Z c)] [∀ c, ContMDiffSMul I IZ ∞ G (Z c)]
    [∀ c, MulAction L (Z c)] [∀ c, ContMDiffSMul IL IZ ∞ L (Z c)]
    (hsmul : ∀ c ∈ C, ∀ (l : L) (z : Z c), l • z = φ l • z) {i : ∀ c, Z c → M}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ (i c))
    (hiG : ∀ c ∈ C, ∀ (g : G) z, i c (g • z) = g • i c z)
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c})
    {Y : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (Y c)] [∀ c, ChartedSpace K (Y c)]
    [∀ c, IsManifold J ∞ (Y c)] [∀ c, T2Space (Y c)] [∀ c, SecondCountableTopology (Y c)]
    {s : ∀ c, Y c → Z c}
    (hs : ∀ c ∈ C, IsLocalDiffeomorph (IL.prod J) IZ ∞ fun p : L × Y c ↦ p.1 • s c p.2)
    (hsurj : ∀ c ∈ C, ∀ z, ∃ l : L, ∃ y, l • s c y = z) {α : ∀ c, SmoothTwoForm J (Y c)}
    (hα : ∀ c, (α c).IsNondegenerate)
    (hασ : ∀ c ∈ C, (α c).val = TauCeti.mpullback J 𝓘(ℝ, E') (i c ∘ s c) σ.val) :
    (σ.duistermaatHeckmanMeasure N
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (isIntegralLattice_periodLatticeMap I G).dualMeasure.withDensity
          (C.indicator fun c ↦ Nat.card φ.ker * ENNReal.ofReal (Quiver.weightedIntegral
            (C := InducedCategory (ActionCategory L (Z c)) fun y : Y c ↦
              ActionCategory.objEquiv L (Z c) (s c y))
            ((hα c).volumeOrientation Fact.out) ((α c).volumeForm r).val)) := by
  have (c : StrongDual ℝ E) : ContinuousSMul G (Z c) :=
    ContMDiffSMul.continuousSMul (I := I) (I' := IZ) ∞
  have (c : StrongDual ℝ E) : ProperSMul G (Z c) := properSMul_of_compactSpace G (Z c)
  have := IZ.secondCountableTopology
  have (c : StrongDual ℝ E) : SecondCountableTopology (Z c) :=
    ChartedSpace.secondCountable_of_sigmaCompact HZ (Z c)
  -- The free parts of the levels, and their quotient manifolds.
  let P (c : StrongDual ℝ E) := freeLocusOpens I G IZ (Z c)
  have (c : StrongDual ℝ E) : ProperSMul G (P c) := properSMul_of_compactSpace G (P c)
  have (c : StrongDual ℝ E) : IsCancelSMul G (P c) := ProperSMul.isCancelSMul_freeLocusOpens I IZ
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
    h.exists_mpullback_eq_and_liouvilleMeasure_univ_eq (r := r) hσ hdim hφ hφs (hsmul c hc)
      (hi c hc) (hiG c hc) (hμi hc) (hs c hc) (hsurj c hc) (hα c) (hασ c hc)
  rw [h.duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure_of_faithfulSMul
    hσ.isNondegenerate hn hN hC (P := fun c ↦ P c) (X := fun c ↦ orbitRel.Quotient G (P c))
    (i := fun c p ↦ i c p) (π := fun c ↦ Quotient.mk (orbitRel G (P c))) (τ := τ)
    (fun c hc ↦ (hi c hc).comp (Manifold.IsSmoothEmbedding.of_opens _) (by simp))
    (fun c hc ↦ by
      refine (image_eq_range (i c) (freeLocusOpens I G IZ (Z c))).symm.trans ?_
      rw [ProperSMul.coe_freeLocusOpens,
        image_freeLocus_of_injective G _ (hi c hc).isEmbedding.injective (hiG c hc), hrange c hc]
      exact congrArg _ (Set.ext fun _ ↦ mem_freeLocus G M))
    (fun c _ ↦ (ProperSMul.contMDiff_quotientMk (I := I) (I' := IZ)).mdifferentiable (by simp))
    (fun c _ ↦ Quotient.mk_surjective) (fun c hc p p' ↦ ?_) hτ]
  · congr 2
    exact indicator_congr fun c hc ↦ hvol c hc
  · rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
    refine exists_congr fun g ↦ ?_
    rw [← hiG c hc, (hi c hc).isEmbedding.injective.eq_iff, Subtype.ext_iff,
      Opens.coe_smul_invariantCore]

/-- **The orbifold volume as a density, for an action through an isogeny.** Let `L` act through a
homomorphism `φ : L → G` with bijective differential and finite kernel onto a torus `G` acting
effectively with moment map `μ`, so that `x ↦ μ x ∘ dφ` is a moment map for `L`. Then its
Duistermaat–Heckman measure has over `C ⊆ 𝔩*` the density `(2π)ⁿ` times the orbifold volume of the
slice presentations: the factor `|ker φ|` of
`duistermaatHeckmanMeasure_restrict_eq_of_cover` is the index of the weight lattice of `G` in that
of `L`. -/
private theorem duistermaatHeckmanMeasure_restrict_eq_of_isogeny [ConnectedSpace L]
    [MeasurableSpace (StrongDual ℝ EL)] [BorelSpace (StrongDual ℝ EL)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hn : finrank ℝ EL = n)
    (hN : r + n = N) (hEZ : finrank ℝ EZ = 2 * r + n)
    (hφ : Bijective ((φ : L →* G).groupLieAlgebraMap IL I)) (hφs : Surjective φ)
    {m : M → StrongDual ℝ EL} (hm : ∀ x, m x = (LinearMap.toContinuousLinearMap (μ x) :
      StrongDual ℝ E).comp ((φ : L →* G).groupLieAlgebraMap IL I))
    {C : Set (StrongDual ℝ EL)} (hC : IsOpen C)
    {Z : StrongDual ℝ EL → Type*} [∀ c, TopologicalSpace (Z c)] [∀ c, ChartedSpace HZ (Z c)]
    [∀ c, IsManifold IZ ∞ (Z c)] [∀ c, T2Space (Z c)] [∀ c, CompactSpace (Z c)]
    [∀ c, MulAction G (Z c)] [∀ c, ContMDiffSMul I IZ ∞ G (Z c)]
    [∀ c, MulAction L (Z c)] [∀ c, ContMDiffSMul IL IZ ∞ L (Z c)]
    (hsmul : ∀ c ∈ C, ∀ (l : L) (z : Z c), l • z = φ l • z) {i : ∀ c, Z c → M}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ (i c))
    (hiG : ∀ c ∈ C, ∀ (g : G) z, i c (g • z) = g • i c z)
    (hrange : ∀ c ∈ C, range (i c) = m ⁻¹' {c})
    {Y : StrongDual ℝ EL → Type*} [∀ c, TopologicalSpace (Y c)] [∀ c, ChartedSpace K (Y c)]
    [∀ c, IsManifold J ∞ (Y c)] [∀ c, T2Space (Y c)] [∀ c, SecondCountableTopology (Y c)]
    {s : ∀ c, Y c → Z c}
    (hs : ∀ c ∈ C, IsLocalDiffeomorph (IL.prod J) IZ ∞ fun p : L × Y c ↦ p.1 • s c p.2)
    (hsurj : ∀ c ∈ C, ∀ z, ∃ l : L, ∃ y, l • s c y = z) {α : ∀ c, SmoothTwoForm J (Y c)}
    (hα : ∀ c, (α c).IsNondegenerate)
    (hασ : ∀ c ∈ C, (α c).val = TauCeti.mpullback J 𝓘(ℝ, E') (i c ∘ s c) σ.val) :
    (σ.duistermaatHeckmanMeasure N m).restrict C =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (isIntegralLattice_periodLatticeMap IL L).dualMeasure.withDensity
          (C.indicator fun c ↦ ENNReal.ofReal (Quiver.weightedIntegral
            (C := InducedCategory (ActionCategory L (Z c)) fun y : Y c ↦
              ActionCategory.objEquiv L (Z c) (s c y))
            ((hα c).volumeOrientation Fact.out) ((α c).volumeForm r).val)) := by
  let T := φ.dualGroupLieAlgebraEquiv hφ
  have hT (x : M) : T (LinearMap.toContinuousLinearMap (μ x)) = m x :=
    (φ.dualGroupLieAlgebraEquiv_apply hφ _).trans (hm x).symm
  let : MeasurableSpace (StrongDual ℝ E) := borel _
  have : BorelSpace (StrongDual ℝ E) := ⟨rfl⟩
  have hn' : finrank ℝ E = n := (LinearEquiv.ofBijective
    ((φ : L →* G).groupLieAlgebraMap IL I).toLinearMap hφ).finrank_eq.symm.trans hn
  -- The levels of `μ` over `T⁻¹ C` are those of `m` over `C`.
  have hDH := duistermaatHeckmanMeasure_restrict_eq_of_cover (r := r) h hσ hn' hN hEZ hφ hφs
    (hC.preimage T.continuous) (Z := fun c ↦ Z (T c)) (fun c ↦ hsmul (T c)) (fun c ↦ hi (T c))
    (fun c ↦ hiG (T c)) (fun c hc ↦ (hrange (T c) hc).trans (Set.ext fun x ↦ by
      rw [mem_preimage, mem_singleton_iff, ← hT, T.injective.eq_iff]
      rfl)) (fun c ↦ hs (T c)) (fun c ↦ hsurj (T c)) (fun c ↦ hα (T c)) fun c ↦ hασ (T c)
  have key := σ.duistermaatHeckmanMeasure_restrict_image_eq_smul_withDensity_of_comp φ hφ
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable hm _ _ hDH
  rw [image_preimage_eq _ T.surjective] at key
  refine key.trans ?_
  have hker : (Nat.card φ.ker : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hker0 : (Nat.card φ.ker : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [mul_smul, ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hker0)]
  congr 2
  funext y
  obtain ⟨c, rfl⟩ := T.surjective y
  have hc : (φ.dualGroupLieAlgebraEquiv hφ).symm (T c) = c := T.symm_apply_apply c
  rw [Pi.smul_apply, smul_eq_mul, hc]
  by_cases hcC : T c ∈ C
  · rw [indicator_of_mem hcC, indicator_of_mem (mem_preimage.2 hcC), ← mul_assoc,
      ENNReal.inv_mul_cancel hker0 hker, one_mul]
  · rw [indicator_of_notMem hcC, indicator_of_notMem (mem_preimage.not.2 hcC), mul_zero]

end Cover

/-- **The Duistermaat–Heckman density over locally free values is the orbifold volume.** Let a torus
`G` of dimension `n` act on a connected Lindelöf symplectic manifold `(M, σ)` of dimension
`2N = 2 (r + n)`, with moment map `μ`. The action need not be effective. Let `C ⊆ 𝔤*` be open. For
`c ∈ C` let the level `μ⁻¹(c)` be presented by an equivariant smooth embedding `i c` of a compact
manifold `Z c`, and let `s c : Y c → Z c` be a family of slices meeting every orbit: its slice map
`(g, y) ↦ g • s c y` is a local diffeomorphism. Such slices exist exactly when `G` acts locally
freely on the level (`TauCeti.exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot` and its
converse `TauCeti.isotropy_eq_bot_of_isLocalDiffeomorph_smul`); the stabilizers may be nontrivial.
Let `α c = (i c ∘ s c)^* σ` be the reduced form on the slices.

Then the Duistermaat–Heckman measure restricted to `C` is `(2π)ⁿ` times the Lebesgue measure for
which the weight lattice has covolume one, with density at `c` the orbifold volume of the reduced
space `μ⁻¹(c) / G`: the weighted integral of `(α c) ^ r / r!`, in its symplectic orientation, over
the slice presentation, whose arrows from `y` to `y'` are the `g` with `g • s c y = s c y'`. In
particular a finite kernel `K` of the action is contained in every isotropy group, and contributes
the factor `1 / |K|` to the volume. The data over values outside `C` play no role; there `Y c` may
be taken empty. -/
theorem duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_weightedIntegral [ConnectedSpace G]
    [PreconnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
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
  by_cases hZ : ∀ c ∈ C, IsEmpty (Z c)
  · exact h.duistermaatHeckmanMeasure_restrict_eq_of_isEmpty hC hrange s hα hZ
  push Not at hZ
  obtain ⟨c, hc, ⟨z⟩⟩ := hZ
  have hx : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy (i c z) = ⊥ :=
    (isotropy_fundamental_eq_of_map_smul (I := I) ((hi c hc).contMDiff.mdifferentiable (by simp) z)
      (hiG c hc · z) ((hi c hc).isImmersion.mfderiv_injective (by simp) z)).symm.trans
        (isotropy_eq_bot_of_isLocalDiffeomorph_smul (hs c hc) (hsurj c hc z))
  -- The effective quotient `G ⧸ ker`, a torus.
  have hK : IsClosed ((toPermHom G M).ker : Set G) := isClosed_ker_toPermHom G M fun x ↦
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := 𝓘(ℝ, E')) (n := ∞) x).continuous
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  have := contMDiffSMul_quotientKerToPermHom (I := I) (I' := 𝓘(ℝ, E')) (M := M) hK
  let φ : G →ₜ* G ⧸ (toPermHom G M).ker := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
  have hsmul (g : G) (x : M) : g • x = φ g • x := (quotientKerToPermHom_mk_smul G M g x).symm
  obtain ⟨hφi, _⟩ := injective_groupLieAlgebraMap_and_finite_ker (φ := φ)
    (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)) hsmul hx
  have hφ : Bijective ((φ : G →* G ⧸ (toPermHom G M).ker).groupLieAlgebraMap I
      𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)) :=
    ⟨hφi, Subgroup.surjective_groupLieAlgebraMap_mk' hK⟩
  have hφs : Surjective φ := QuotientGroup.mk'_surjective _
  obtain ⟨ν, h', hν⟩ := h.exists_eq_comp_groupLieAlgebraMap
    (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)) hsmul hφ hφs
  -- The action of `G ⧸ ker` on the levels.
  have hact (c : StrongDual ℝ E) : ∃ _ : MulAction (G ⧸ (toPermHom G M).ker) (Z c),
      ContMDiffSMul 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker) IZ ∞
        (G ⧸ (toPermHom G M).ker) (Z c) ∧ (c ∈ C → ∀ (q : G ⧸ (toPermHom G M).ker) (z : Z c),
          i c (q • z) = q • i c z) := by
    by_cases hc : c ∈ C
    · obtain ⟨a, ha, hia⟩ := (hi c hc).exists_mulAction_of_surjective
        (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)) hφs fun g z ↦
          (hiG c hc g z).trans (hsmul g _)
      exact ⟨a, ha, fun _ ↦ hia⟩
    · -- Outside `C` any smooth action will do, such as the trivial one.
      let a : MulAction (G ⧸ (toPermHom G M).ker) (Z c) :=
        { smul := fun _ z ↦ z, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
      exact ⟨a, ⟨contMDiff_snd⟩, fun hc' ↦ (hc hc').elim⟩
  choose a ha hia using hact
  let _ := a
  exact duistermaatHeckmanMeasure_restrict_eq_of_isogeny h' hσ hn hN hEZ hφ hφs hν hC
    (fun c hc g z ↦ (hi c hc).isEmbedding.injective (by rw [hiG c hc, hia c hc, hsmul])) hi hia
    hrange hs hsurj hα hασ

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
