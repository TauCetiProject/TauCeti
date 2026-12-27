/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Grading.PositiveEnd
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace

/-!
# The virtual dimension of a Floer pair of pants

Let `(M, σ)` be a closed symplectic manifold of dimension `2n`, `ω` the area and `c` the first Chern
number on its spherical classes, and let `u : ℂ ∖ {0, 1} → M` be a Floer pair of pants
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) from contractible orbits `x₀`, `x₁` of `H₀`, `H₁` to a
contractible orbit `x_∞` of `H_∞`. Cap classes `κ₀`, `κ₁` of the inputs glue along `u` to a cap
class `κ₀ # u # κ₁` of the output. So together with a cap class `κ_∞` of `x_∞` the map `u` has a
class `B = κ_∞ - κ₀ # u # κ₁` in the spherical period group.

The *virtual dimension* of `u` is

`vd(u) = 2 c(B) + μ(x₀, κ₀) + μ(x₁, κ₁) - μ(x_∞, κ_∞) - n`,

which does not depend on the cap classes. It is the Fredholm index of the linearized operator along
`u` for nondegenerate orbits
(`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`), and so the expected dimension of the moduli space
near `u`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm.IsFloerPairOfPants`:

* `glue`: the cap class of the output glued from cap classes of the inputs.
* `virtualDimension`: the virtual dimension `vd(u)`.

## Main results

* `virtualDimension_eq`: the formula for `vd(u)` at arbitrary cap classes.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Chapter 12, on the
  pair-of-pants product.
* M. Schwarz, *Cohomology operations from `S¹`-cobordisms in Floer homology*, ETH Zürich, 1995, on
  the index of the linearized operator over punctured surfaces.
-/

public section

noncomputable section

open Function Set Filter MeasureTheory CategoryTheory AlgebraicTopology HomotopyGroup
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture Complex
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

namespace IsFloerPairOfPants

/-! ### The loops at the ends -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Along an input end the loops of a Floer pair of pants converge to its asymptotic orbit. -/
theorem tendsto_comp_endChart_atTop
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) {q : Puncture}
    (hq : q ≠ .inf) (t : unitInterval) :
    Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)) := by
  have hq₁ : q.endSign = 1 := by cases q <;> simp_all
  simpa only [positiveEndChart_of_endSign_eq_one hq₁, hq₁, one_mul, orbitLoop_apply] using
    hu.tendsto q t

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Along the output end the loops of a Floer pair of pants converge to its asymptotic orbit. -/
theorem tendsto_comp_endChart_atBot
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (t : unitInterval) :
    Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)) := by
  have h := (hu.tendsto .inf (-t)).comp
    (tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto (t : ℝ)))
  simp only [endSign_inf, neg_one_mul, neg_neg] at h
  rw [orbitLoop_apply]
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, positiveEndChart_apply, endSign_inf, neg_one_smul]
  congr 2
  ext <;> simp

/-! ### The virtual dimension -/

/-- The cap class of the output orbit of a Floer pair of pants glued from cap classes of its input
orbits. -/
def glue (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ₀ : OrbitCapClass ω c (x .zero)) (κ₁ : OrbitCapClass ω c (x .one)) :
    OrbitCapClass ω c (x .inf) :=
  OrbitCapClass.toSphericalCapClass.symm <|
    SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
      (hu.tendsto_comp_endChart_atTop (by decide)) (hu.tendsto_comp_endChart_atTop (by decide))
      hu.tendsto_comp_endChart_atBot (OrbitCapClass.toSphericalCapClass κ₀)
      (OrbitCapClass.toSphericalCapClass κ₁)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The glued cap class is `TauCeti.Floer.SphericalCapClass.pairOfPantsGlue` of the cap classes of
the input loops. -/
theorem toSphericalCapClass_glue
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ₀ : OrbitCapClass ω c (x .zero)) (κ₁ : OrbitCapClass ω c (x .one)) :
    OrbitCapClass.toSphericalCapClass (hu.glue κ₀ κ₁) =
      SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
        (hu.tendsto_comp_endChart_atTop (by decide)) (hu.tendsto_comp_endChart_atTop (by decide))
        hu.tendsto_comp_endChart_atBot (OrbitCapClass.toSphericalCapClass κ₀)
        (OrbitCapClass.toSphericalCapClass κ₁) :=
  Equiv.apply_symm_apply _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Changing the cap classes of the inputs changes the glued cap class by the sum of the two
changes. -/
theorem glue_vsub_glue
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ₀' κ₀ : OrbitCapClass ω c (x .zero)) (κ₁' κ₁ : OrbitCapClass ω c (x .one)) :
    hu.glue κ₀' κ₁' -ᵥ hu.glue κ₀ κ₁ = (κ₀' -ᵥ κ₀) + (κ₁' -ᵥ κ₁) := by
  rw [← OrbitCapClass.vsub_add_vsub_cancel _ (hu.glue κ₀ κ₁')]
  simp only [OrbitCapClass.vsub_def, toSphericalCapClass_glue,
    SphericalCapClass.pairOfPantsGlue_vsub_pairOfPantsGlue_left,
    SphericalCapClass.pairOfPantsGlue_vsub_pairOfPantsGlue_right]

variable (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
  (hσ : σ.IsSymplectic)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

/-- The right-hand side of the formula for the virtual dimension, for given cap classes of the
orbits. -/
private def dimAt (κ : ∀ q, OrbitCapClass ω c (x q)) : ℤ :=
  2 * PeriodGroup.chern _ _ (κ .inf -ᵥ hu.glue (κ .zero) (κ .one)) +
    hσ.orbitGrading (hHs .zero) hc ⟨x .zero, κ .zero⟩ +
    hσ.orbitGrading (hHs .one) hc ⟨x .one, κ .one⟩ -
    hσ.orbitGrading (hHs .inf) hc ⟨x .inf, κ .inf⟩ - (Module.finrank ℝ E / 2 : ℕ)

/-- The formula for the virtual dimension does not depend on the cap classes. -/
private theorem dimAt_eq (κ' κ : ∀ q, OrbitCapClass ω c (x q)) :
    hu.dimAt hσ hHs hc κ' = hu.dimAt hσ hHs hc κ := by
  have hm (q : Puncture) := hσ.orbitGrading_sub_orbitGrading (hHs q) hc (κ' q) (κ q)
  have hg : κ' .inf -ᵥ hu.glue (κ' .zero) (κ' .one) = (κ' .inf -ᵥ κ .inf) +
      (κ .inf -ᵥ hu.glue (κ .zero) (κ .one)) - (κ' .zero -ᵥ κ .zero) - (κ' .one -ᵥ κ .one) := by
    rw [← OrbitCapClass.vsub_add_vsub_cancel _ (κ .inf),
      ← OrbitCapClass.vsub_add_vsub_cancel (κ .inf) (hu.glue (κ .zero) (κ .one)),
      ← OrbitCapClass.neg_vsub_eq_vsub_rev (hu.glue (κ' .zero) (κ' .one)), hu.glue_vsub_glue]
    abel
  have h := congrArg (PeriodGroup.chern _ _) hg
  simp only [map_sub, map_add] at h
  unfold dimAt
  linear_combination 2 * h + hm .zero + hm .one - hm .inf

variable (ω) in
/-- The **virtual dimension** `2 c(κ_∞ - κ₀ # u # κ₁) + μ(x₀, κ₀) + μ(x₁, κ₁) - μ(x_∞, κ_∞) - n` of
a Floer pair of pants `u` in a closed symplectic manifold of dimension `2n`, for any cap classes
`κ_q` of its asymptotic orbits
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.virtualDimension_eq`). -/
def virtualDimension : ℤ :=
  hu.dimAt hσ hHs hc fun q ↦ (Classical.arbitrary (OrbitCapClass ω c (x q)))

/-- **The virtual dimension can be computed with every choice of cap classes** of the asymptotic
orbits. -/
theorem virtualDimension_eq (κ : ∀ q, OrbitCapClass ω c (x q)) :
    hu.virtualDimension ω hσ hHs hc =
      2 * PeriodGroup.chern _ _ (κ .inf -ᵥ hu.glue (κ .zero) (κ .one)) +
        hσ.orbitGrading (hHs .zero) hc ⟨x .zero, κ .zero⟩ +
        hσ.orbitGrading (hHs .one) hc ⟨x .one, κ .one⟩ -
        hσ.orbitGrading (hHs .inf) hc ⟨x .inf, κ .inf⟩ - (Module.finrank ℝ E / 2 : ℕ) :=
  hu.dimAt_eq hσ hHs hc _ κ

end IsFloerPairOfPants

end TauCeti.SmoothTwoForm
