/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedVolume
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Level.Presentation

/-!
# The Duistermaat–Heckman density is polynomial over a star-shaped set of free values

Let a torus `G` of dimension `n` act on a symplectic manifold `(M, σ)` of dimension `2N`, with
momentum map `μ : M → 𝔤*` proper (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), let `B` be a
basis of `𝔤*` dual to generators `R` of the period lattice of the exponential map, and let
`C ⊆ 𝔤*` be an open set of values over which the action is free, star-shaped about a value `c₀`
whose level `μ⁻¹(c₀)` is connected, such as a convex open subset containing `c₀` of a chamber of
regular values over which `G` acts freely. The theorem of Duistermaat and Heckman says that over
`C` the Duistermaat–Heckman measure `μ_* |σᴺ / N!|` is absolutely continuous with respect to the
lattice-normalised Lebesgue measure, with a density that is a polynomial of degree at most
`r = N - n` in the lattice coordinates:

`μ_* |σᴺ / N!| = (2π)ⁿ Q(a) da` on `C`, where `c = ∑ⱼ aⱼ Bⱼ`

(`exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`).

The statement combines two results. Over the free values, the density at `c` is `(2π)ⁿ` times the
symplectic volume of the reduced space `μ⁻¹(c) / G`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity`).
Over a star-shaped set of regular values, the Duistermaat–Heckman variation
`[ω_c] = [ω_c₀] + ⟨c - c₀, [F]⟩` of the reduced classes makes these volumes one polynomial of
degree at most `r` in the coordinates `c (R i)` of `c`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_totalDegree_le_liouvilleMeasure_real_univ_eq_eval`), and
for `c = ∑ⱼ aⱼ Bⱼ` these coordinates are the `aᵢ`. Freeness supplies regularity: where `σ` is
nondegenerate, a point with trivial stabilizer is a regular point of `μ`.

Both results read the reduced spaces through presentations of the levels, and the variation
through the curvature of a connection; this file constructs them. The level `L₀ = μ⁻¹(c₀)`
presents itself
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_equivariant_isSmoothEmbedding_range_eq`), and
the equivariant transport of levels along the segment `[c₀, c]` gives a `G`-equivariant smooth
embedding of `L₀` onto each level `μ⁻¹(c)` over `C`, whose reduced form is a symplectic form `τ_c`
on the one orbit space `L₀ ⧸ G`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_equivariant_isSmoothEmbedding_range_eq_and_isSymplectic`).
The principal bundle `L₀ → L₀ ⧸ G` has a connection form `A`
(`TauCeti.PrincipalBundle.exists_isConnectionForm`), and the components `⟨Bⱼ, F_A⟩` of its
curvature descend to closed two-forms on `L₀ ⧸ G`
(`TauCeti.ProperSMul.existsUnique_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature`).

The connectedness of the level over `c₀` is a hypothesis; that the critical values of `μ` form a
null set is not part of this file.

## Main results

* `exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: over a star-shaped open set of free values, the
  Duistermaat–Heckman measure is lattice-normalised Lebesgue measure with a polynomial density of
  degree at most `N - n = dim M / 2 - n`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (Theorem 30.3 and Section 30.3).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {n : ℕ} {R : Fin n → E}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

variable {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [MulAction G M] in
/-- A moment map proper when read in `𝔤*` is proper when read in the coordinates `c ↦ (c (Rᵢ))ᵢ`
of the basis `Rᵢ` of `𝔤` dual to a basis `B` of `𝔤*`. -/
private theorem isProperMap_apply_dualBases_basis (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) :
    IsProperMap fun x i ↦ μ x ((B.dualBases_of_dual hRB).basis i) := by
  convert B.equivFunL.toHomeomorph.isProperMap.comp hμp using 1
  ext x i
  rw [Module.DualBases.coe_basis]
  exact (B.repr_apply_of_dual hRB (LinearMap.toContinuousLinearMap (μ x)) i).symm

/-- **The Duistermaat–Heckman density is polynomial, given presentations of the levels.** This is
`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity`
with the presentations of the levels, their reduced forms and the connection given. For `c ∈ C` let
`i c : P c → M` be a `G`-equivariant smooth embedding onto the level `μ⁻¹(c)`, on which `G` acts
freely and properly, and let `τ c` be a symplectic reduced form on `P c ⧸ G`, of dimension
`2r = 2N - 2n`. Let `A` be a connection form of `P c₀ → P c₀ ⧸ G`, and `F j` closed two-forms on
`P c₀ ⧸ G` whose pullbacks are the components `⟨Bⱼ, F_A⟩` of its curvature. -/
private theorem exists_totalDegree_le_restrict_eq_withDensity_of_presentation
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N r : ℕ} [Fact (finrank ℝ E' = 2 * N)]
    [Fact (finrank ℝ (QuotientModelSpace E EP) = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    {C : Set (StrongDual ℝ E)} {c₀ : StrongDual ℝ E} (hC : IsOpen C) (hCc₀ : StarConvex ℝ c₀ C)
    (hc₀ : c₀ ∈ C)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      MulAction.stabilizer G x = ⊥)
    (hlevel : IsPreconnected
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c₀}))
    {P : StrongDual ℝ E → Type u} [∀ c, TopologicalSpace (P c)] [∀ c, ChartedSpace HP (P c)]
    [∀ c, IsManifold IP ∞ (P c)] [∀ c, MulAction G (P c)] [∀ c, ContMDiffSMul I IP ∞ G (P c)]
    [∀ c, ProperSMul G (P c)] [∀ c, IsCancelSMul G (P c)]
    [∀ c, MeasurableSpace (MulAction.orbitRel.Quotient G (P c))]
    [∀ c, BorelSpace (MulAction.orbitRel.Quotient G (P c))]
    [∀ c, LindelofSpace (MulAction.orbitRel.Quotient G (P c))] {i : ∀ c, P c → M}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ (i c))
    (hiG : ∀ c ∈ C, ∀ (g : G) p, i c (g • p) = g • i c p)
    (hiμ : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c})
    {A : letI := orbitRelQuotientChartedSpace I G IP (P c₀)
      letI := orbitRelFiberBundle I G IP (P c₀)
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := IP) (M := P c₀)
      SmoothForm (𝓘(ℝ, QuotientModelSpace E EP).prod I)
        (ManifoldTotalSpace G (orbitRelFiber G (P c₀))) E 1}
    (hA : letI := orbitRelQuotientChartedSpace I G IP (P c₀)
      letI := orbitRelFiberBundle I G IP (P c₀)
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := IP) (M := P c₀)
      PrincipalBundle.IsConnectionForm A)
    {β : E →L[ℝ] E →L[ℝ] E} (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) :
    letI (c : StrongDual ℝ E) := orbitRelQuotientChartedSpace I G IP (P c)
    ∀ {F : Fin n →
        SmoothForm 𝓘(ℝ, QuotientModelSpace E EP) (MulAction.orbitRel.Quotient G (P c₀)) ℝ 2}
      {τ : ∀ c, SmoothTwoForm 𝓘(ℝ, QuotientModelSpace E EP) (MulAction.orbitRel.Quotient G (P c))},
      (∀ j, F j ∈ closedForms 𝓘(ℝ, QuotientModelSpace E EP) _ 2) →
      (∀ j, SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G (P c₀)))
          (contMDiff_quotientMk (I := I) (G := G) (I' := IP) (M := P c₀)) (F j) =
        SmoothForm.mapCoeff (F := E) (B j) (gaugeCurvature β (orbitConnectionForm A))) →
      (∀ c ∈ C, (τ c).IsSymplectic) →
      (∀ c (hc : c ∈ C), SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G (P c)))
          (contMDiff_quotientMk (I := I) (G := G) (I' := IP) (M := P c)) (τ c) =
        SmoothForm.mpullback (i c) (hi c hc).contMDiff σ) →
      ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ r ∧
        (σ.duistermaatHeckmanMeasure N
            fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
          ENNReal.ofReal (2 * Real.pi) ^ n •
            (volume.withDensity fun a : Fin n → ℝ ↦
              {a : Fin n → ℝ | ∑ j, a j • B j ∈ C}.indicator
                (fun a ↦ ENNReal.ofReal (MvPolynomial.eval a Q)) a).map
              fun a ↦ ∑ j, a j • B j := by
  let _ (c : StrongDual ℝ E) := orbitRelQuotientChartedSpace I G IP (P c)
  intro F τ hF hFA hτ hτσ
  -- Read `μ` in `𝔤*` through `T : 𝔤^* ≃ 𝔤*`, and in the coordinates of the basis `R` of `𝔤`.
  let T : Module.Dual ℝ (GroupLieAlgebra I G) ≃ₗ[ℝ] StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)
  have hlev (d : Module.Dual ℝ (GroupLieAlgebra I G)) :
      μ ⁻¹' {d} = (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {T d} :=
    ext fun x ↦ T.injective.eq_iff.symm
  let b := (B.dualBases_of_dual hRB).basis
  have hcoord (j : Fin n) : LinearMap.toContinuousLinearMap (b.coord j) = B j :=
    ContinuousLinearMap.ext fun ξ ↦ by simp [b]
  have := compactSpace_of_dual_of_mulInvariantExp_two_pi_smul_eq_one B hexp hRB hper
  have hμb := isProperMap_apply_dualBases_basis B hRB hμp
  -- Reduced volumes are polynomial in the `c (Rᵢ)`; the density is `(2π)ⁿ` times them.
  have := ChartedSpace.secondCountable_of_lindelof E' M
  have := ChartedSpace.locallyCompactSpace E' M
  obtain ⟨Q, hQ, hQc⟩ := h.toIsMomentMap.exists_totalDegree_le_liouvilleMeasure_real_univ_eq_eval
    hσ.isClosed h.mpullback_smul h.apply_smul_eq b hμb (U := T ⁻¹' C) (c₀ := T.symm c₀)
    ((by simpa using hCc₀ : StarConvex ℝ (T (T.symm c₀)) C).linear_preimage T.toLinearMap)
    (fun x hx ↦ (h.differential_surjective_iff (hσ.isNondegenerate.nondegenerate_bilinFormAt x)).2
      (Lie.isotropy_eq_bot_of_stabilizer_eq_bot (hfree x hx)))
    (fun c _ g ↦ by rw [Lie.coadjointRepresentation_eq_one, one_apply_eq_self])
    (hi c₀ hc₀) (hiG c₀ hc₀)
    (by rw [hiμ c₀ hc₀, hlev, T.apply_symm_apply]) (by rwa [hlev, T.apply_symm_apply]) hA hβ
    (P := fun d ↦ P (T d)) (i := fun d ↦ i (T d)) (fun d hd ↦ hi (T d) hd)
    (fun d hd ↦ hiG (T d) hd) (fun d hd ↦ by rw [hiμ (T d) hd, hlev])
    (n := r) (τ := fun d ↦ τ (T d))
    (SmoothForm.mem_closedForms_iff_isClosed.2 (hτ c₀ hc₀).isClosed) (hτ c₀ hc₀).isNondegenerate
    -- `b` is a basis of `E`, while the callee reads `b.coord j` on `𝔤 = TangentSpace I 1`, which
    -- is `E` by definition; the closing `rfl` crosses that unfolding of `TangentSpace`.
    hF (hτσ c₀ hc₀) (fun j ↦ by rw [hFA j, ← hcoord j]; rfl)
    (fun d hd ↦ SmoothForm.mem_closedForms_iff_isClosed.2 (hτ (T d) hd).isClosed)
    (fun d hd ↦ (hτ (T d) hd).isNondegenerate) fun d hd ↦ hτσ (T d) hd
  refine ⟨Q, hQ, ?_⟩
  rw [duistermaatHeckmanMeasure_restrict_eq_withDensity h hσ.isNondegenerate B hexp hRB hper hlat
    hN hC hfree (π := fun c ↦ Quotient.mk (MulAction.orbitRel G (P c))) (τ := τ) hi hiμ
    (fun c _ ↦ (contMDiff_quotientMk (I := I) (I' := IP)).mdifferentiable (by simp))
    (fun c _ ↦ Quotient.mk_surjective)
    (fun c hc p p' ↦ by
      simp_rw [MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq, ← hiG c hc,
        (hi c hc).isEmbedding.injective.eq_iff])
    (fun c hc ↦ by simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val (hτσ c hc))]
  refine congrArg _ (congrArg _ (congrArg _ (funext fun a ↦ ?_)))
  by_cases ha : ∑ j, a j • B j ∈ C
  · -- The level `μ⁻¹(c)` of the proper map `μ` is compact, so the reduced space has finite volume.
    have := hμp.compactSpace_of_isInducing_of_range_eq (hi _ ha).isEmbedding.isInducing (hiμ _ ha)
    rw [indicator_of_mem ha, indicator_of_mem (show a ∈ {a | ∑ j, a j • B j ∈ C} from ha),
      ← ofReal_measureReal isCompact_univ.measure_lt_top.ne]
    -- Write the value as `T d`; the coordinates of `d` in the basis `R` are the `aᵢ`.
    obtain ⟨d, hd⟩ : ∃ d, T d = ∑ j, a j • B j := ⟨_, T.apply_symm_apply _⟩
    have hda : (fun i ↦ d (b i)) = a := funext fun i ↦
      (congrArg (· (b i)) hd).trans (by simp [b, hRB])
    rw [← hd, hQc d (by rwa [mem_preimage, hd])]
    exact congrArg (fun v ↦ ENNReal.ofReal (MvPolynomial.eval v Q)) hda
  · rw [indicator_of_notMem ha, indicator_of_notMem (show a ∉ {a | ∑ j, a j • B j ∈ C} from ha)]

omit [I.Boundaryless] [T2Space G] in
/-- **A connection on a compact orbit bundle, and its curvature components.** Let `G` act smoothly,
freely and properly on a compact manifold `Z`. The principal bundle `Z → Z ⧸ G` has a connection
form `A`, and for every `ν ∈ 𝔤*` the component `⟨ν, F_A⟩` of its curvature is the pullback of a
closed two-form on `Z ⧸ G`. -/
private theorem exists_isConnectionForm_and_mpullback_quotientMk_eq_mapCoeff
    {β : E →L[ℝ] E →L[ℝ] E} (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
    [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z]
    [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [MulAction G Z] [ContMDiffSMul I IZ ∞ G Z]
    [ProperSMul G Z] [IsCancelSMul G Z] [CompactSpace Z] :
    letI := orbitRelQuotientChartedSpace I G IZ Z
    letI := orbitRelFiberBundle I G IZ Z
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := IZ) (M := Z)
    ∃ A : SmoothForm (𝓘(ℝ, QuotientModelSpace E EZ).prod I)
        (ManifoldTotalSpace G (orbitRelFiber G Z)) E 1,
      PrincipalBundle.IsConnectionForm A ∧ ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G),
        ∃ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E EZ) (MulAction.orbitRel.Quotient G Z) ℝ 2,
          F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E EZ) _ 2 ∧
            SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G Z))
                (contMDiff_quotientMk (I := I) (G := G) (I' := IZ) (M := Z)) F =
              SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
                (gaugeCurvature β (orbitConnectionForm A)) := by
  let _ := orbitRelQuotientChartedSpace I G IZ Z
  let _ := orbitRelFiberBundle I G IZ Z
  have := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := IZ) (M := Z)
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := IZ) (M := Z)
  obtain ⟨A, hA⟩ := PrincipalBundle.exists_isConnectionForm (G := G) (IG := I)
    (IB := 𝓘(ℝ, QuotientModelSpace E EZ)) (P := orbitRelFiber G Z)
  -- `G` is commutative, so its coadjoint action is trivial.
  have hν (ν : Module.Dual ℝ (GroupLieAlgebra I G)) (g : G) :
      Lie.coadjointRepresentation ℝ I G g ν = ν := by
    rw [Lie.coadjointRepresentation_eq_one, one_apply_eq_self]
  refine ⟨A, hA, fun ν ↦ ?_⟩
  obtain ⟨F, hF, -⟩ := existsUnique_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature hA hβ (hν ν)
  exact ⟨F, SmoothForm.mem_closedForms_iff_isClosed.2
    (isClosed_of_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature hβ (hν ν) hF), hF⟩

/-- **The Duistermaat–Heckman density is polynomial over a star-shaped set of free values.** Let
`μ` be the momentum map of Hamiltonian torus data for a symplectic form `σ` on a Lindelöf manifold
`M` of dimension `2N`, proper when read in the continuous dual `𝔤*`, `B` a basis of `𝔤*` dual to
generators `R` of the period lattice, and `C` an open set of values over which the action is free,
star-shaped about `c₀` with connected level `μ⁻¹(c₀)`, such as a convex open subset containing `c₀`
of a chamber of regular values over which `G` acts freely. Then there is a polynomial `Q` of total
degree at most `r = N - n` such that the Duistermaat–Heckman measure restricted to `C` is the image
under `a ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure with density `(2π)ⁿ Q(a)` on `{a | ∑ⱼ aⱼ Bⱼ ∈ C}`: the
density `(2π)ⁿ vol(μ⁻¹(c) / G)` is a polynomial in the coordinates `c (Rᵢ)` of `c ∈ C`. -/
theorem exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N r : ℕ} [Fact (finrank ℝ E' = 2 * N)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    {C : Set (StrongDual ℝ E)} {c₀ : StrongDual ℝ E} (hC : IsOpen C) (hCc₀ : StarConvex ℝ c₀ C)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      MulAction.stabilizer G x = ⊥)
    (hlevel : IsPreconnected
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c₀})) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ r ∧
      (σ.duistermaatHeckmanMeasure N
          fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
        ENNReal.ofReal (2 * Real.pi) ^ n •
          (volume.withDensity fun a : Fin n → ℝ ↦
            {a : Fin n → ℝ | ∑ j, a j • B j ∈ C}.indicator
              (fun a ↦ ENNReal.ofReal (MvPolynomial.eval a Q)) a).map
            fun a ↦ ∑ j, a j • B j := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp⟩
  have hc₀ := hCc₀.mem hne
  let b := (B.dualBases_of_dual hRB).basis
  have hE : finrank ℝ E = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have := compactSpace_of_dual_of_mulInvariantExp_two_pi_smul_eq_one B hexp hRB hper
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E')) ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have hm : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = 2 * r + n := by
    rw [Fact.out (p := finrank ℝ E' = 2 * N), ← hN, finrank_tangentSpace (I := I) (1 : G), hE]
    omega
  -- Read the values in `𝔤^*` through `T : 𝔤^* ≃ 𝔤*`: `T⁻¹ C` is star-shaped about `T⁻¹ c₀`.
  let T : Module.Dual ℝ (GroupLieAlgebra I G) ≃ₗ[ℝ] StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)
  have hlev (c : StrongDual ℝ E) : μ ⁻¹' {T.symm c} =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} :=
    ext fun x ↦ T.eq_symm_apply
  have hCT := (by simpa using hCc₀ : StarConvex ℝ (T (T.symm c₀)) C).linear_preimage T.toLinearMap
  have hmem (c : StrongDual ℝ E) (hc : c ∈ C) : T.symm c ∈ T ⁻¹' C := by
    rwa [mem_preimage, T.apply_symm_apply]
  have hreg (x : M) (hx : μ x ∈ T ⁻¹' C) : Surjective (h.differential x) :=
    h.differential_surjective_of_stabilizer_eq_bot (hσ.isNondegenerate.nondegenerate_bilinFormAt x)
      (hfree x hx)
  -- The level `L₀ = μ⁻¹(c₀)` presents every level over `C`, with reduced forms on `L₀ ⧸ G`.
  obtain ⟨L₀, _, _, _, _, _, _, _, i₀, hi₀, hi₀G, hi₀μ⟩ :=
    h.exists_equivariant_isSmoothEmbedding_range_eq hσ.isNondegenerate (c := T.symm c₀)
      (fun x hx ↦ hfree x (hx ▸ hmem c₀ hc₀)) hm
  have : CompactSpace L₀ :=
    hμp.compactSpace_of_isInducing_of_range_eq hi₀.isEmbedding.isInducing (hi₀μ.trans (hlev c₀))
  let _ := orbitRelQuotientChartedSpace I G 𝓘(ℝ, Fin (2 * r + n) → ℝ) L₀
  have : Nonempty (L₀ → M) := ⟨i₀⟩
  choose! i hi hiG hiμ τ hτ hτσ using fun c (hc : c ∈ C) ↦
    h.exists_equivariant_isSmoothEmbedding_range_eq_and_isSymplectic hσ b
      (isProperMap_apply_dualBases_basis B hRB hμp) (c := T.symm c)
      (fun x hx ↦ hreg x (hCT.segment_subset (hmem c hc) hx)) hm hi₀ hi₀G hi₀μ
  -- A connection form on `L₀ → L₀ ⧸ G`, and the components `⟨Bⱼ, F_A⟩` of its curvature.
  have hβ (a b : GroupLieAlgebra I G) :
      (0 : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G) a b =
        ⁅a, b⁆ := by
    simp only [trivial_lie_zero, zero_apply]
  obtain ⟨A, hA, hF⟩ := exists_isConnectionForm_and_mpullback_quotientMk_eq_mapCoeff hβ (Z := L₀)
    (IZ := 𝓘(ℝ, Fin (2 * r + n) → ℝ))
  choose F hFc hFA using fun j ↦ hF (T.symm (B j))
  let _ : MeasurableSpace (MulAction.orbitRel.Quotient G L₀) := borel _
  have : BorelSpace (MulAction.orbitRel.Quotient G L₀) := ⟨rfl⟩
  have : Fact (finrank ℝ (QuotientModelSpace E (Fin (2 * r + n) → ℝ)) = 2 * r) :=
    ⟨by rw [finrank_quotientModelSpace, finrank_fin_fun, hE]; omega⟩
  exact exists_totalDegree_le_restrict_eq_withDensity_of_presentation h hσ B hexp hRB hper hlat hN
    hμp hC hCc₀ hc₀ hfree hlevel (P := fun _ ↦ L₀) hi hiG (fun c hc ↦ (hiμ c hc).trans (hlev c))
    hA hβ hFc
    -- `T` reads functionals on `𝔤` as functionals on its model space `E`, the same type.
    (fun j ↦ (hFA j).trans (congrArg (SmoothForm.mapCoeff (F := E) · _) (T.apply_symm_apply (B j))))
    hτ hτσ

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
