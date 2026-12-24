/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Analysis.Distribution.Constancy.Polynomial
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Coadjoint
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Contraction
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Integral
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.VerticalDegree

/-!
# The Duistermaat–Heckman density is polynomial on each chamber of regular values

Let a torus `G` of dimension `n` act on a symplectic manifold `(M, σ)` of dimension `2N`, with
proper moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`). The theorem of
Duistermaat and Heckman says that on every connected open set `C ⊆ 𝔤*` of regular values of `μ` the
Duistermaat–Heckman measure `μ_* |σᴺ / N!|` has a density with respect to Lebesgue measure which is
a polynomial of degree at most `N - n`
(`exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`). In particular this holds on each chamber, that is,
each connected component of the set of regular values. The action over `C` is only locally free: the
reduced spaces `μ⁻¹(c) / G` may be orbifolds, and the levels need not be connected.

The proof works on `M` and does not use the reduced spaces. A measure on a connected open set is a
polynomial of degree at most `r` times Lebesgue measure as soon as its integrals against all
derivatives of order `r + 1` of test functions vanish
(`MeasureTheory.Measure.exists_totalDegree_le_restrict_eq_map_withDensity`), so it suffices that
`∫ (∂_{v₀} ⋯ ∂_{v_{j-1}} φ)(μ) σᴺ = 0` for `φ` supported in `C` and `j > N - n`
(`integral_iteratedFDeriv_duistermaatHeckmanMeasure_eq_zero`). Over `C` the isotropy algebras are
trivial, so there is an invariant connection form `A`, a `𝔤`-valued one-form with `A(ξ_M) = -ξ`.
For `ν ∈ 𝔤*` its component `α = ⟨ν, A⟩` has horizontal differential, and Stokes' theorem
gives, for a closed horizontal form `κ`,

`∫ (∂_ν ψ)(μ) σᵐ⁺¹ ∧ κ = -(m + 1) ∫ ψ(μ) σᵐ ∧ dα ∧ κ`.

Each derivative is thus traded for one factor `σ`. After `j` steps the integrand contains
`σᴺ⁻ʲ` times a horizontal form of degree `2j`. The orbits are isotropic of dimension `n`, and a
form of top degree is determined by its values on frames containing a basis of the orbit directions;
each factor `σ` absorbs at most one of these. So the integrand vanishes when `N - j < n`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`:

* `integral_iteratedFDeriv_duistermaatHeckmanMeasure_eq_zero`: over an open set of regular values
  the derivatives of order `j > N - n` of the Duistermaat–Heckman measure vanish.
* `exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity`: over a connected open
  set of regular values the Duistermaat–Heckman measure has a polynomial density of degree at most
  `N - n = dim M / 2 - n`.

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

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

variable {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [I.Boundaryless] [T2Space G] [CompactSpace G] in
/-- **The components of a moment map are Hamiltonians of orbit directions.** For a differentiable
function `ψ` on `𝔤*`, the derivative of `ψ` at `μ(x)` is an element `ξ ∈ 𝔤`, and
`σ(ξ_M(x), ·) = d(ψ ∘ μ)_x`. -/
private theorem exists_forall_fderiv_eq_and_val_fundamentalVectorField_eq
    (h : σ.HamiltonianTorusData μ) {ψ : StrongDual ℝ E → ℝ} (hψ : Differentiable ℝ ψ) (x : M) :
    ∃ ξ : GroupLieAlgebra I G,
      (∀ ν : StrongDual ℝ E,
        fderiv ℝ ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ν = ν ξ) ∧
      ∀ v : TangentSpace 𝓘(ℝ, E') x, σ.val x ![fundamentalVectorField 𝓘(ℝ, E') ξ x, v] =
        mfderiv 𝓘(ℝ, E') 𝓘(ℝ)
          (fun y ↦ ψ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x v := by
  let T : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  obtain ⟨ξ, hξ⟩ := (Module.evalEquiv ℝ E).surjective
    ((fderiv ℝ ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).toLinearMap ∘ₗ
      T.toLinearMap)
  have hν (ν : StrongDual ℝ E) :
      fderiv ℝ ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ν = ν ξ := by
    have := LinearMap.congr_fun hξ (T.symm ν)
    simpa [T] using this.symm
  refine ⟨ξ, hν, fun v ↦ ?_⟩
  have hm := h.toIsMomentMap
  have hμ := (hm.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp) :
    MDifferentiableAt _ _ (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x)
  have hc := mfderiv_comp_apply x hψ.differentiableAt.mdifferentiableAt hμ v
  rw [mfderiv_eq_fderiv, hm.mfderiv_toContinuousLinearMap_apply x v] at hc
  -- `d(ψ ∘ μ)(v) = ⟨dμ_x(v), ξ⟩ = σ(ξ_M(x), v)`.
  refine Eq.trans ?_ ((hν _).symm.trans hc.symm)
  refine Eq.trans ?_ (congrFun (LinearMap.coe_toContinuousLinearMap' (hm.differential x v)) ξ).symm
  have hd := hm.differential_apply_eq_eval₂ x v (show GroupLieAlgebra I G from ξ)
  rw [SmoothBundleForm.eval₂_apply, InfinitesimalAction.fundamental_apply] at hd
  exact hd.symm

omit [I.Boundaryless] [T2Space G] [CompactSpace G] in
/-- **Vanishing below the rank.** If the action is locally free at `x`, `κ` is horizontal there and
`m < dim G`, then `σᵐ ∧ κ` vanishes at `x` in top degree: the orbits are isotropic, so its vertical
degree along them is at most `m`. -/
private theorem wedgePow_wedge_val_eq_zero_of_lt_finrank (h : σ.HamiltonianTorusData μ) {x : M}
    (hfree : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x = ⊥) {m q : ℕ}
    {κ : SmoothForm 𝓘(ℝ, E') M ℝ q} (hκ : (κ.val x).VerticalDegreeLT
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) 1)
    (hdim : finrank ℝ E' ≤ 2 * m + q) (hm : m < finrank ℝ E) :
    (SmoothForm.wedge (SmoothForm.wedgePow σ m) κ).val x = 0 := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E') x) := inferInstanceAs (FiniteDimensional ℝ E')
  have hσV : (σ.val x).VerticalDegreeLT
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) (1 + 1) := by
    refine ContinuousAlternatingMap.verticalDegreeLT_two_iff_two.2 ?_
    simp only [InfinitesimalAction.mem_orbitTangent_iff, forall_exists_index,
      forall_apply_eq_imp_iff, InfinitesimalAction.fundamental_apply]
    intro ξ η
    rw [← SmoothBundleForm.eval₂_apply]
    exact h.eval₂_fundamentalVectorField_fundamentalVectorField ξ η x
  have hV := (hσV.wedgePow m).pairedWedge (b := 0) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ hκ
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    SmoothForm.wedgePow_apply]
  refine hV.eq_zero (by simpa using hdim) ?_
  rw [InfinitesimalAction.finrank_orbitTangent_of_isotropy_eq_bot _ _ hfree]
  -- `GroupLieAlgebra I G` is the model space `E`.
  exact (by omega : m * 1 + 0 + 1 ≤ finrank ℝ E)

/-- **Components of a connection form.** If the action is locally free, every `ν ∈ 𝔤*` has a
one-form `α` with `α(η_M) = -ν(η)` and horizontal differential: the component along `ν` of a
connection form, which is invariant because `G` is commutative. -/
private theorem exists_apply_fundamentalVectorField_eq_neg_and_verticalDegreeLT
    [T2Space M] [SigmaCompactSpace M]
    (hfree : ∀ x, (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x = ⊥)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    ∃ α : SmoothForm 𝓘(ℝ, E') M ℝ 1,
      (∀ (x : M) (η : GroupLieAlgebra I G),
        α.val x ![fundamentalVectorField 𝓘(ℝ, E') η x] = -ν η) ∧
      ∀ x, ((mextDerivₗ 𝓘(ℝ, E') 1 α).val x).VerticalDegreeLT
        ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) 1 := by
  obtain ⟨A, hAinv, hA⟩ :=
    exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg hfree
  have hα (x : M) (η : GroupLieAlgebra I G) :=
    Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg (hA x η) ν
  refine ⟨_, hα, fun x ↦ ContinuousAlternatingMap.verticalDegreeLT_one_iff_two.2 ?_⟩
  simp only [InfinitesimalAction.mem_orbitTangent_iff, forall_exists_index,
    forall_apply_eq_imp_iff, InfinitesimalAction.fundamental_apply]
  exact fun η v ↦ mextDerivₗ_apply_fundamentalVectorField_eq_zero (c := -ν)
    (fun g ↦ Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq (hAinv g)
      (by rw [Lie.coadjointRepresentation_eq_one, one_apply_eq_self])) hα η x v

/-- **Trading a derivative for a curvature.** If the action is locally free, then for a smooth
function `ψ` on `𝔤*` with `ψ ∘ μ` compactly supported, a direction `ν ∈ 𝔤*` and a closed horizontal
form `κ`, there is a closed horizontal form `κ'`, namely `d⟨ν, A⟩ ∧ κ` for a connection form `A`,
with `∫ (∂_ν ψ)(μ) σᵐ⁺¹ ∧ κ = -(m + 1) ∫ ψ(μ) σᵐ ∧ κ'`. The orientation on the right is the given
one, read in the degree `2 m + (2 + q)`. -/
private theorem exists_integralTopForm_fderiv_smul_wedgePow_succ_wedge_eq
    [T2Space M] [SigmaCompactSpace M] (h : σ.HamiltonianTorusData μ)
    (hσ : σ ∈ closedForms 𝓘(ℝ, E') M 2)
    (hfree : ∀ x, (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x = ⊥)
    {ψ : StrongDual ℝ E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport fun x ↦ ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (ν : StrongDual ℝ E) {m q : ℕ} {κ : SmoothForm 𝓘(ℝ, E') M ℝ q}
    (hκ : κ ∈ closedForms 𝓘(ℝ, E') M q)
    (hκV : ∀ x, (κ.val x).VerticalDegreeLT
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) 1)
    (o : Manifold.Orientation 𝓘(ℝ, E') M (Fin (2 * (m + 1) + q))) :
    ∃ κ' ∈ closedForms 𝓘(ℝ, E') M (2 + q), (∀ x, (κ'.val x).VerticalDegreeLT
        ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) 1) ∧
      integralTopForm o (fun x ↦
        fderiv ℝ ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ν •
          (SmoothForm.wedge (SmoothForm.wedgePow σ (m + 1)) κ).val x) =
        -((m + 1) * integralTopForm
          (o.reindex (finCongr (show 2 * (m + 1) + q = 2 * m + (2 + q) by omega))) (fun x ↦
            ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) •
              (SmoothForm.wedge (SmoothForm.wedgePow σ m) κ').val x)) := by
  choose ξ hξ hξσ using
    h.exists_forall_fderiv_eq_and_val_fundamentalVectorField_eq (hψ.differentiable (by simp))
  let f : C^∞⟮𝓘(ℝ, E'), M; ℝ⟯ :=
    ⟨fun x ↦ ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E),
      hψ.contMDiff.comp h.toIsMomentMap.contMDiff_toContinuousLinearMap⟩
  obtain ⟨α, hα, hdα⟩ :=
    exists_apply_fundamentalVectorField_eq_neg_and_verticalDegreeLT hfree ν.toLinearMap
  have hI := integralTopForm_apply_smul_wedgePow_succ_wedge_eq o α hσ hκ f hψc
    (X := fun x ↦ fundamentalVectorField 𝓘(ℝ, E') (ξ x) x) hξσ fun x w i hi ↦
      ContinuousAlternatingMap.verticalDegreeLT_one_iff.1 (hκV x) w i (by
        rw [hi, ← InfinitesimalAction.fundamental_apply]
        exact InfinitesimalAction.mem_orbitTangent ..)
  refine ⟨SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E') 1 α) κ,
    SmoothForm.wedge_mem_closedForms (mextDerivₗ_mem_closedForms _ 1 α) hκ, fun x ↦ ?_, ?_⟩
  · rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']
    exact (hdα x).pairedWedge (a := 0) (b := 0) _ _ (hκV x)
  · refine Eq.trans ?_ (congrArg Neg.neg hI)
    rw [← neg_one_mul, ← integralTopForm_smul]
    refine congrArg _ (funext fun x ↦ ?_)
    rw [Pi.smul_apply, hα, hξ, smul_smul, neg_one_mul, neg_neg]
    rfl

/-- **Integrals of high derivatives vanish.** Suppose that the action is locally free. If `φ` is a
smooth function on `𝔤*` whose support has compact preimage under `μ`, and `κ` is a closed horizontal
form, then `∫ (∂_{v₀} ⋯ ∂_{v_{j-1}} φ)(μ) σᵐ ∧ κ = 0` as soon as `m < dim G + j`. -/
private theorem integralTopForm_iteratedFDeriv_smul_wedgePow_wedge_eq_zero
    [T2Space M] [SigmaCompactSpace M] (h : σ.HamiltonianTorusData μ)
    (hσ : σ ∈ closedForms 𝓘(ℝ, E') M 2)
    (hfree : ∀ x, (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x = ⊥)
    {φ : StrongDual ℝ E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : IsCompact ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹'
      tsupport φ)) {j : ℕ} (v : Fin j → StrongDual ℝ E) {m q : ℕ}
    {κ : SmoothForm 𝓘(ℝ, E') M ℝ q} (hκ : κ ∈ closedForms 𝓘(ℝ, E') M q)
    (hκV : ∀ x, (κ.val x).VerticalDegreeLT
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) 1)
    (o : Manifold.Orientation 𝓘(ℝ, E') M (Fin (2 * m + q))) (hm : m < finrank ℝ E + j) :
    integralTopForm o (fun x ↦
      iteratedFDeriv ℝ j φ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) v •
        (SmoothForm.wedge (SmoothForm.wedgePow σ m) κ).val x) = 0 := by
  have hzero {m q : ℕ} {κ : SmoothForm 𝓘(ℝ, E') M ℝ q}
      (hκV : ∀ x, (κ.val x).VerticalDegreeLT
        ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) 1)
      (o : Manifold.Orientation 𝓘(ℝ, E') M (Fin (2 * m + q))) (hm : m < finrank ℝ E) (f : M → ℝ) :
      integralTopForm o (fun x ↦
        f x • (SmoothForm.wedge (SmoothForm.wedgePow σ m) κ).val x) = 0 := by
    have h0 (x : M) := h.wedgePow_wedge_val_eq_zero_of_lt_finrank (hfree x) (hκV x)
      (by simpa using o.card_eq.symm.le) hm
    simp only [h0, smul_zero]
    exact integralTopForm_zero o
  induction j generalizing m q κ with
  | zero => exact hzero hκV o hm _
  | succ j ih =>
    rcases lt_or_ge m (finrank ℝ E) with hmn | hmn
    · exact hzero hκV o hmn _
    obtain _ | m := m
    · -- The Lie algebra is trivial, and so are the directions.
      have : Subsingleton (StrongDual ℝ E) := by
        have := finrank_zero_iff.1 (Nat.le_zero.1 hmn)
        exact ⟨fun a b ↦ ContinuousLinearMap.ext fun x ↦ by simp [Subsingleton.elim x 0]⟩
      have h0 (y) : iteratedFDeriv ℝ (j + 1) φ y v = 0 :=
        (iteratedFDeriv ℝ (j + 1) φ y).map_coord_zero 0 (Subsingleton.elim _ _)
      simp only [h0, zero_smul]
      exact integralTopForm_zero o
    -- Write the last derivative as `D ψ (v 0)`, with `ψ` a derivative of `φ` of order `j`.
    let ψ : StrongDual ℝ E → ℝ := fun y ↦ iteratedFDeriv ℝ j φ y (Fin.tail v)
    have hd : ContDiff ℝ ∞ (iteratedFDeriv ℝ j φ) := hφ.iteratedFDeriv_right (by simp)
    have hψ : ContDiff ℝ ∞ ψ :=
      ContDiff.comp (g := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ StrongDual ℝ E) ℝ
        (Fin.tail v)) (ContinuousLinearMap.contDiff _) hd
    have hψφ (y) : iteratedFDeriv ℝ (j + 1) φ y v = fderiv ℝ ψ y (v 0) := by
      rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply
        (hd.differentiable (by simp) y)]
    have hψc : HasCompactSupport fun x ↦
        ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) := by
      refine HasCompactSupport.intro hφc fun x hx ↦ ?_
      have : iteratedFDeriv ℝ j φ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (tsupport_iteratedFDeriv_subset j hx')
      simp [ψ, this]
    obtain ⟨κ', hκ', hκ'V, hI⟩ :=
      h.exists_integralTopForm_fderiv_smul_wedgePow_succ_wedge_eq hσ hfree hψ hψc (v 0) hκ hκV o
    simp only [hψφ, hI]
    rw [ih (Fin.tail v) hκ' hκ'V _ (by omega), mul_zero, neg_zero]

/-- **Integrals of high derivatives against the Liouville measure vanish.** -/
private theorem integral_iteratedFDeriv_liouvilleMeasure_eq_zero
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {N : ℕ}
    [Fact (finrank ℝ E' = 2 * N)] (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hfree : ∀ x, (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x = ⊥)
    {φ : StrongDual ℝ E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : IsCompact ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹'
      tsupport φ)) {j : ℕ} (v : Fin j → StrongDual ℝ E) (hN : N < finrank ℝ E + j) :
    ∫ x, iteratedFDeriv ℝ j φ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) v
      ∂σ.liouvilleMeasure N = 0 := by
  have := ChartedSpace.secondCountable_of_lindelof E' M
  have := ChartedSpace.locallyCompactSpace E' M
  have hdim : finrank ℝ E' = 2 * N := Fact.out
  have hσc : σ ∈ closedForms 𝓘(ℝ, E') M 2 := SmoothForm.mem_closedForms_iff_isClosed.2 hσ.isClosed
  have hcont : Continuous fun x ↦
      iteratedFDeriv ℝ j φ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) v :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ StrongDual ℝ E) ℝ v).continuous.comp
      (hφ.continuous_iteratedFDeriv (by simp))).comp
      h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous
  have hc : HasCompactSupport fun x ↦
      iteratedFDeriv ℝ j φ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) v := by
    refine HasCompactSupport.intro hφc fun x hx ↦ ?_
    have : iteratedFDeriv ℝ j φ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (tsupport_iteratedFDeriv_subset j hx')
    simp [this]
  rw [liouvilleMeasure_def, ← RoughForm.integralTopForm_ofTopForm_fun_smul_eq_integral_measure
    ((σ.volumeForm N).isSmoothForm.of_le bot_le) (hσ.isNondegenerate.volumeForm_apply_ne_zero hdim)
    hcont hc]
  -- The volume form is `(N!)⁻¹ σᴺ ∧ 1`, and the constant form `1` is closed and horizontal.
  have hκ : ∀ x, ((SmoothForm.wedgePow σ 0).val x).VerticalDegreeLT
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) 1 := fun x ↦
    ContinuousAlternatingMap.verticalDegreeLT_one_iff.2 fun v i ↦ i.elim0
  have h0 := h.integralTopForm_iteratedFDeriv_smul_wedgePow_wedge_eq_zero hσc hfree hφ hφc v
    (SmoothForm.wedgePow_mem_closedForms hσc 0) hκ (m := N) (q := 0)
    (Manifold.Orientation.ofTopForm (Fact.out (p := finrank ℝ E' = 2 * N)) _
      ((σ.volumeForm N).isSmoothForm.of_le bot_le)
      (hσ.isNondegenerate.volumeForm_apply_ne_zero hdim)) hN
  refine Eq.trans ?_ ((congrArg ((N.factorial : ℝ)⁻¹ * ·) h0).trans (mul_zero _))
  rw [← integralTopForm_smul]
  refine congrArg _ (funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  have hw := SmoothForm.wedge_apply_zero_right (SmoothForm.wedgePow σ N) (SmoothForm.wedgePow σ 0)
    x w
  simp only [Pi.smul_apply, volumeForm_apply, _root_.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ (congrArg (fun t ↦ (N.factorial : ℝ)⁻¹ * (_ * t)) hw.symm)
  rw [SmoothForm.wedgePow_zero, SmoothForm.wedgePow_apply]
  simp only [RoughForm.ofFunction_apply]
  ring

/-- **High derivatives of the Duistermaat–Heckman measure vanish.** Let `μ` be the proper moment
map of Hamiltonian torus data for a symplectic form on a manifold of dimension `2N`, and `C` an open
set of regular values. Then the derivatives of order `j > N - dim G` of the Duistermaat–Heckman
measure vanish on `C` in the sense of distributions: its integrals against the derivatives of order
`j` of the test functions supported in `C` are zero. -/
theorem integral_iteratedFDeriv_duistermaatHeckmanMeasure_eq_zero
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {N : ℕ}
    [Fact (finrank ℝ E' = 2 * N)] [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      IsRegularPoint 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E)
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x)
    {φ : StrongDual ℝ E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφC : tsupport φ ⊆ C) {j : ℕ} (v : Fin j → StrongDual ℝ E) (hN : N < finrank ℝ E + j) :
    ∫ c, iteratedFDeriv ℝ j φ c v ∂(σ.duistermaatHeckmanMeasure N
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) = 0 := by
  have := ChartedSpace.secondCountable_of_lindelof E' M
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E')) ∞
  set f : M → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ x)
  have hfm : Measurable f := hμp.continuous.measurable
  -- The points over `C` form an invariant open subset `U`, on which the action is locally free.
  let U := TopologicalSpace.Opens.invariantCore G
    (⟨f ⁻¹' C, hC.preimage hμp.continuous⟩ : TopologicalSpace.Opens M)
  have hfG (g : G) (x : M) : f (g • x) = f x :=
    congrArg (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _) (h.apply_smul_eq g x)
  have hU (x : M) : x ∈ U ↔ f x ∈ C := by
    rw [TopologicalSpace.Opens.mem_invariantCore]
    exact ⟨fun hx ↦ by simpa using hx 1, fun hx g ↦ mem_preimage.2 (by rwa [hfG])⟩
  have hUG (g : G) (x : U) : ((g • x : U) : M) = g • (x : M) :=
    TopologicalSpace.Opens.coe_smul_invariantCore _ g x
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ (Subtype.val : U → M) :=
    isLocalDiffeomorph_subtype_val
  have hfree (x : U) : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') U).isotropy x = ⊥ := by
    rw [isotropy_fundamental_eq_of_map_smul (hloc.contMDiff.mdifferentiableAt (by simp))
      (fun g ↦ hUG g x) (hloc.isInvertible_mfderiv (by simp) x).injective]
    exact (h.toIsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff
      (hσ.isNondegenerate.nondegenerate_bilinFormAt _)).1 (isRegularPoint_iff.1
        (hreg x ((hU x).1 x.property)))
  have hc : IsCompact ((f ∘ Subtype.val : U → StrongDual ℝ E) ⁻¹' tsupport φ) := by
    refine U.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage_iff ?_ |>.2
      (hμp.isCompact_preimage hφc)
    exact fun x hx ↦ ⟨⟨x, (hU x).2 (hφC hx)⟩, rfl⟩
  have hUμ := h.mpullback contMDiff_subtypeVal hUG
  have hint := hUμ.integral_iteratedFDeriv_liouvilleMeasure_eq_zero (N := N)
    ⟨hσ.isClosed.mpullback _ contMDiff_subtypeVal,
      hσ.isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph hloc⟩ hfree hφ hc v hN
  -- Outside `U` the integrand vanishes, so nothing is lost by restricting to `U`.
  have hcont : Continuous fun c ↦ iteratedFDeriv ℝ j φ c v :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ StrongDual ℝ E) ℝ v).continuous.comp
      (hφ.continuous_iteratedFDeriv (by simp))
  rw [duistermaatHeckmanMeasure_def, integral_map hfm.aemeasurable hcont.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set M))]
  · refine Eq.trans ?_ hint
    rw [← map_liouvilleMeasure_mpullback_subtypeVal]
    exact (MeasurableEmbedding.subtypeVal U.isOpen.measurableSet).integral_map _
  · intro x hx
    have : iteratedFDeriv ℝ j φ (f x) = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦
      hx ((hU x).2 (hφC (tsupport_iteratedFDeriv_subset j hx')))
    rw [this, zero_apply]

/-- **The Duistermaat–Heckman density is polynomial on each chamber.** Let `μ` be the moment map of
Hamiltonian torus data for a symplectic form `σ` on a Lindelöf manifold `M` of dimension `2N`,
proper when read in the continuous dual `𝔤*`, let `B` be a basis of `𝔤*`, with `n = dim G` elements,
and let `C` be a connected open set of regular values of `μ`, such as a connected component of the
set of regular values. Then there is a polynomial `Q` of total degree at most `r = N - n`,
nonnegative on `C`, such that the Duistermaat–Heckman measure restricted to `C` is the image under
`a ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure with density `Q(a)` on `{a | ∑ⱼ aⱼ Bⱼ ∈ C}`. -/
theorem exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {N r n : ℕ}
    [Fact (finrank ℝ E' = 2 * N)] [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E)) (hN : r + n = N)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    {C : Set (StrongDual ℝ E)} (hC : IsOpen C) (hCc : IsPreconnected C)
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      IsRegularPoint 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E)
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ r ∧
      (∀ a : Fin n → ℝ, ∑ j, a j • B j ∈ C → 0 ≤ MvPolynomial.eval a Q) ∧
      (σ.duistermaatHeckmanMeasure N
          fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
        (volume.withDensity fun a : Fin n → ℝ ↦
          {a : Fin n → ℝ | ∑ j, a j • B j ∈ C}.indicator
            (fun a ↦ ENNReal.ofReal (MvPolynomial.eval a Q)) a).map
          fun a ↦ ∑ j, a j • B j := by
  have hE : finrank ℝ E = n := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq.symm.trans
      Subspace.dual_finrank_eq, finrank_eq_card_basis B, Fintype.card_fin]
  have := isLocallyFiniteMeasure_duistermaatHeckmanMeasure (σ := σ) (n := N) hμp
  exact Measure.exists_totalDegree_le_restrict_eq_map_withDensity B hC hCc fun φ hφ hφc hφC v ↦
    h.integral_iteratedFDeriv_duistermaatHeckmanMeasure_eq_zero hσ hμp hC hreg hφ hφc hφC v
      (by omega)

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
