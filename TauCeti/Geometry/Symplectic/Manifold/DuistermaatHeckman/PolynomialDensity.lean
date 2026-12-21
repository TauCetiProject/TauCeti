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
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# The Duistermaat–Heckman density is polynomial over a star-shaped set of free values

Let a torus `G` of dimension `n` act on a symplectic manifold `(M, σ)` of dimension `2N`, with
moment map `μ : M → 𝔤*` proper (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), let `B` be a basis
of `𝔤*` dual to generators `R` of the period lattice of the exponential map, and let `C ⊆ 𝔤*` be
an open set of values over which the action is free, star-shaped about a value `c₀ ∈ C` whose level
`μ⁻¹(c₀)` is connected. The theorem of Duistermaat and Heckman says that over `C` the
Duistermaat–Heckman measure `μ_* |σᴺ / N!|` is absolutely continuous with respect to the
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

The levels are presented by equivariant smooth embeddings `i c : P c → M` with image `μ⁻¹(c)`, on
which `G` acts freely and properly; the reduced spaces are the orbit manifolds `P c ⧸ G` with
their reduced forms `τ c`, and the variation is computed with a connection form `A` of
`P c₀ → P c₀ ⧸ G` and closed two-forms `F j` on `P c₀ ⧸ G` whose pullbacks are the components
`⟨Bⱼ, F_A⟩` of its curvature.

## Main results

* `exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: over a star-shaped open set of free values, the
  Duistermaat–Heckman measure is lattice-normalised Lebesgue measure with a polynomial density of
  degree at most `N - n`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (Theorem 30.3 and Section 30.3).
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

/-- A torus whose exponential map is onto and kills the vectors `2π Rᵢ` dual to a basis of `𝔤*` is
compact. -/
private theorem compactSpace_of_dual (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1) :
    CompactSpace G :=
  compactSpace_of_span_eq_top_of_mulInvariantExp_eq_one hexp (v := fun i ↦ (2 * Real.pi) • R i)
    (by rw [← smul_set_range, Submodule.span_smul_eq_of_isUnit _ _ Real.two_pi_pos.ne'.isUnit,
      ← (B.dualBases_of_dual hRB).basis.span_eq, Module.DualBases.coe_basis]) hper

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

omit [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- A space embedded onto a level of a moment map that is proper when read in `𝔤*` has a reduced
space of finite volume. -/
private theorem liouvilleMeasure_univ_ne_top {r : ℕ}
    [Fact (finrank ℝ (QuotientModelSpace E EP) = 2 * r)]
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    {c : StrongDual ℝ E} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    [IsManifold IP ∞ P] [MulAction G P] [ContMDiffSMul I IP ∞ G P] [ProperSMul G P]
    [IsCancelSMul G P] [MeasurableSpace (MulAction.orbitRel.Quotient G P)]
    [BorelSpace (MulAction.orbitRel.Quotient G P)] [LindelofSpace (MulAction.orbitRel.Quotient G P)]
    {i : P → M}
    (hi : Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ i)
    (hiμ : range i = (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c})
    (τ : letI := orbitRelQuotientChartedSpace I G IP P
      SmoothTwoForm 𝓘(ℝ, QuotientModelSpace E EP) (MulAction.orbitRel.Quotient G P)) :
    letI := orbitRelQuotientChartedSpace I G IP P
    τ.liouvilleMeasure r univ ≠ ⊤ := by
  let _ := orbitRelQuotientChartedSpace I G IP P
  have : CompactSpace P := by
    rw [← isCompact_univ_iff, hi.isEmbedding.isInducing.isCompact_iff, image_univ, hiμ]
    exact hμp.isCompact_preimage isCompact_singleton
  exact isCompact_univ.measure_lt_top.ne

/-- **The Duistermaat–Heckman density is polynomial over a star-shaped set of free values.** Let
`μ` be the moment map of Hamiltonian torus data for a symplectic form `σ` on a Lindelöf manifold
`M` of dimension `2N`, proper when read in the continuous dual `𝔤*`, `B` a basis of `𝔤*` dual to
generators `R` of the period lattice, and `C` an open set of values over which the action is free,
star-shaped about `c₀ ∈ C` with connected level `μ⁻¹(c₀)`. For `c ∈ C` let `i c : P c → M` be a
`G`-equivariant smooth embedding onto the level `μ⁻¹(c)`, on which `G` acts freely and properly, and
let `τ c` be a symplectic reduced form on `P c ⧸ G`, of dimension `2r = 2N - 2n`. Let `A` be a
connection form of `P c₀ → P c₀ ⧸ G`, and `F j` closed two-forms on `P c₀ ⧸ G` whose pullbacks are
the components `⟨Bⱼ, F_A⟩` of its curvature.

Then there is a polynomial `Q` of total degree at most `r` such that the Duistermaat–Heckman
measure restricted to `C` is the image under `a ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure with density
`(2π)ⁿ Q(a)` on `{a | ∑ⱼ aⱼ Bⱼ ∈ C}`. -/
theorem exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity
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
  have := compactSpace_of_dual B hexp hRB hper
  -- Reduced volumes are polynomial in the `c (Rᵢ)`; the density is `(2π)ⁿ` times them.
  have := ChartedSpace.secondCountable_of_lindelof E' M
  have := ChartedSpace.locallyCompactSpace E' M
  obtain ⟨Q, hQ, hQc⟩ := h.toIsMomentMap.exists_totalDegree_le_liouvilleMeasure_real_univ_eq_eval
    hσ.isClosed h.mpullback_smul h.apply_smul_eq b
    (isProperMap_apply_dualBases_basis B hRB hμp) (U := T ⁻¹' C) (c₀ := T.symm c₀)
    ((by simpa using hCc₀ : StarConvex ℝ (T (T.symm c₀)) C).linear_preimage T.toLinearMap)
    (fun x hx ↦ (h.differential_surjective_iff (hσ.isNondegenerate.nondegenerate_bilinFormAt x)).2
      (Lie.isotropy_eq_bot_of_stabilizer_eq_bot (hfree x hx)))
    (fun c _ g ↦ by rw [Lie.coadjointRepresentation_eq_one]; rfl) (hi c₀ hc₀) (hiG c₀ hc₀)
    (by rw [hiμ c₀ hc₀, hlev, T.apply_symm_apply]) (by rwa [hlev, T.apply_symm_apply]) hA hβ
    (P := fun d ↦ P (T d)) (i := fun d ↦ i (T d)) (fun d hd ↦ hi (T d) hd)
    (fun d hd ↦ hiG (T d) hd) (fun d hd ↦ by rw [hiμ (T d) hd, hlev])
    (n := r) (τ := fun d ↦ τ (T d))
    (SmoothForm.mem_closedForms_iff_isClosed.2 (hτ c₀ hc₀).isClosed) (hτ c₀ hc₀).isNondegenerate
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
  · rw [indicator_of_mem ha, indicator_of_mem (show a ∈ {a | ∑ j, a j • B j ∈ C} from ha),
      ← ofReal_measureReal (liouvilleMeasure_univ_ne_top hμp (hi _ ha) (hiμ _ ha) _)]
    -- Write the value as `T d`; the coordinates of `d` in the basis `R` are the `aᵢ`.
    obtain ⟨d, hd⟩ : ∃ d, T d = ∑ j, a j • B j := ⟨_, T.apply_symm_apply _⟩
    have hda : (fun i ↦ d (b i)) = a := funext fun i ↦
      (congrArg (· (b i)) hd).trans (by simp [b, hRB])
    rw [← hd, hQc d (by rwa [mem_preimage, hd])]
    exact congrArg (fun v ↦ ENNReal.ofReal (MvPolynomial.eval v Q)) hda
  · rw [indicator_of_notMem ha, indicator_of_notMem (show a ∉ {a | ∑ j, a j • B j ∈ C} from ha)]

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
