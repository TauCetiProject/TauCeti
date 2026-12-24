/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The pullback of a real Cauchy–Riemann operator in a bundle chart

Let `D` be a real Cauchy–Riemann operator on a complex vector bundle `V` over a complex manifold
`M`, let `A` be a finite bundle atlas of `V`, and let `φ : X → M` be a smooth pseudoholomorphic map
from an almost complex manifold. In chart `i` of `A` the operator reads as `∂bar + Zᵢ`, with
zeroth-order term `Zᵢ = A.chartZeroOrder D i`
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`).
This file computes the pullback operator `φ*D` (`TauCeti.cauchyRiemannOperatorPullback`) in the
same terms. If a section `σ` of `φ*V` has fibre coordinate `w` in the trivialization of chart `i`,
and `p` is the coordinate of `φ` in chart `i`, then

`(φ*D σ) v = ½ (dw v + i dw (j v)) + Z(p) w (dp v)`

(`TauCeti.FiniteBundleAtlas.triv_cauchyRiemannOperatorPullback_apply`): the first term is `∂bar w`,
and the zeroth-order term of `D` is pulled back by `φ`. The map `φ` need not be a local
diffeomorphism, so this covers the branched covers of Riemann surfaces, where the zeroth-order term
of `φ*D` vanishes at the critical points of `φ`.

The proof expands `σ` in the pullbacks of the constant sections of the trivialization, with the real
coefficients of `w`, and applies the formula for `φ*D` on such sums
(`TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_eq_sum`). On a constant section
the value of `D` is the zeroth-order term
(`TauCeti.FiniteBundleAtlas.triv_apply_symm_eq_chartZeroOrder`).

## Main results

* `TauCeti.FiniteBundleAtlas.triv_apply_symm_eq_chartZeroOrder`: the value of `D` on a section with
  constant fibre coordinate is given by the zeroth-order term.
* `TauCeti.FiniteBundleAtlas.triv_formPullback_symm_eq_chartZeroOrder`: the pullback of this value
  along a map `φ`.
* `TauCeti.FiniteBundleAtlas.triv_cauchyRiemannOperatorPullback_apply`: the pullback operator in a
  bundle chart.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix C.1 (real Cauchy–Riemann operators in local
  coordinates and frames).
* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3.2 (pullbacks of Cauchy–Riemann operators under branched covers).
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti.FiniteBundleAtlas

open SmoothAlmostComplexStructure

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  (A : FiniteBundleAtlas E M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}

/-- **A real Cauchy–Riemann operator on a constant section.** On the section with constant fibre
coordinate `c` in the trivialization of chart `i`, the fibre coordinate of `D` in the direction `η`
is `Zᵢ c (dz η)`, for the zeroth-order term `Zᵢ` and the coordinate `z` of chart `i`. -/
theorem triv_apply_symm_eq_chartZeroOrder [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D) {i : Fin A.n} {y : M}
    (hy : y ∈ A.dom i) (c : F) (η : TangentSpace 𝓘(ℝ, E) y) :
    (A.triv i ⟨y, D (fun y ↦ (A.triv i).symm y c) y η⟩).2 =
      A.chartZeroOrder D i (A.chart i y) c (mvfderiv 𝓘(ℝ, E) (A.chart i) y η) := by
  have hz : A.chart i y ∈ A.image i := A.mem_image.2 ⟨y, hy, rfl⟩
  have hs := A.dom_subset_chart_source i hy
  classical
  let v : ∀ x, TangentSpace 𝓘(ℝ, E) x := Function.update 0 y η
  have hv : v y = η := Function.update_self ..
  have h := A.coord_tangentHom_apply i (D fun y ↦ (A.triv i).symm y c) v hz
  rw [← A.chartZeroOrder_apply_eq_coord_tangentHom hD hz, A.coord_chart _ hy, hv] at h
  rw [← h]
  congr 1
  -- The chart reading of the vector `η` is its image under the differential of the chart.
  have h1 := A.tangent.coord_chart v (x := y) hy
  rw [hv] at h1
  have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] E ↦ L η)
    (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) hs)
  have hb : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  exact h1.trans ((congrFun (Trivialization.coe_linearMapAt_of_mem _ hb) η).symm.trans h2)

variable {E' H X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} [TopologicalSpace X] [ChartedSpace H X]

/-- **The pullback of `D s` for a constant section `s`.** Let `φ : X → M` be differentiable at `x`,
with `φ x` in the domain of chart `i`, and let `s` be the section with constant fibre coordinate `c`
in the trivialization of chart `i`. The fibre coordinate of the pulled-back form `φ^*(D s)` in the
direction `v` is `Zᵢ c (dp v)`, for the zeroth-order term `Zᵢ` and the coordinate `p` of `φ` in
chart `i`. -/
theorem triv_formPullback_symm_eq_chartZeroOrder [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D) {φ : X → M} {x : X}
    (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ x) {i : Fin A.n} (hx : φ x ∈ A.dom i) (c : F)
    (v : TangentSpace I x) :
    (A.triv i ⟨φ x, formPullback I 𝓘(ℝ, E) φ (D fun y ↦ (A.triv i).symm y c) x v⟩).2 =
      A.chartZeroOrder D i (A.chart i (φ x)) c (mvfderiv I (A.chart i ∘ φ) x v) := by
  have hdφ : mvfderiv I (A.chart i ∘ φ) x v =
      mvfderiv 𝓘(ℝ, E) (A.chart i) (φ x) (mfderiv I 𝓘(ℝ, E) φ x v) :=
    mvfderiv_comp_apply x (mdifferentiableAt_atlas (chart_mem_atlas E (A.center i))
      (A.dom_subset_chart_source i hx)) hφ v
  rw [hdφ, ← A.triv_apply_symm_eq_chartZeroOrder hD hx]
  exact congrArg (fun u : V (φ x) ↦ (A.triv i ⟨φ x, u⟩).2) (formPullback_apply _ x v)

variable {φ : C^∞⟮I, X; 𝓘(ℝ, E), M⟯} [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] [IsManifold I ∞ X]
  {j : SmoothAlmostComplexStructure I X}

/-- **The pullback operator in a bundle chart.** Let `φ : X → M` be a smooth pseudoholomorphic map,
possibly with critical points, and `σ` a section of `φ*V` differentiable at `x`, where `φ x` lies in
the domain of chart `i`. With the fibre coordinate `w` of `σ` in the trivialization of chart `i` and
the coordinate `p` of `φ` in chart `i`, the fibre coordinate of `(φ*D) σ` in the direction `v` is
`½ (dw v + i dw (j v)) + Zᵢ(p x) (w x) (dp v)`, where `Zᵢ` is the zeroth-order term of `D`.

The differentiability of `σ` is stated for the map `z ↦ (φ z, σ z)` into the total space of `V`. -/
theorem triv_cauchyRiemannOperatorPullback_apply
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D)
    (hφ : IsPseudoholomorphic j (ofComplexManifold E M) φ) {σ : Π x, ((φ : X → M) *ᵖ V) x} {x : X}
    (hσ : MDifferentiableAt I (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F (φ z) (σ z)) x)
    {i : Fin A.n} (hx : φ x ∈ A.dom i) (v : TangentSpace I x) :
    (A.triv i ⟨φ x, cauchyRiemannOperatorPullback F j φ D σ x v⟩).2 =
      (2⁻¹ : ℝ) • (mvfderiv I (fun z ↦ (A.triv i ⟨φ z, σ z⟩).2) x v +
          Complex.I • mvfderiv I (fun z ↦ (A.triv i ⟨φ z, σ z⟩).2) x (j x v)) +
        A.chartZeroOrder D i (A.chart i (φ x)) (A.triv i ⟨φ x, σ x⟩).2
          (mvfderiv I (A.chart i ∘ φ) x v) := by
  have : ContMDiffVectorBundle 1 F V 𝓘(ℝ, E) := .of_le (n := ∞) (by simp)
  have hb := A.dom_subset_baseSet i hx
  set e := A.triv i
  set w : X → F := fun z ↦ (e ⟨φ z, σ z⟩).2
  have hw : MDifferentiableAt I 𝓘(ℝ, F) w x :=
    ((e.mdifferentiableAt_totalSpace_iff (IB := 𝓘(ℝ, E)) _ (e.mem_source.2 hb)).1 hσ).2
  let b := finBasis ℝ F
  let L (k) : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord k)
  have hL (u : F) : ∑ k, L k u • b k = u := b.sum_repr u
  have hg (k) : MDifferentiableAt I 𝓘(ℝ, ℝ) (L k ∘ w) x :=
    (L k).differentiableAt.comp_mdifferentiableAt hw
  have hdg (k) (u : TangentSpace I x) : mvfderiv I (L k ∘ w) x u = L k (mvfderiv I w x u) :=
    (L k).mvfderiv_comp_apply hw u
  -- Expand `σ` in the pullbacks of the constant sections of `e`, and `(φ*D) σ` accordingly.
  have hsum := hD.cauchyRiemannOperatorPullback_eq_sum hφ Finset.univ (fun k _ ↦ hg k)
    (fun k _ ↦ Manifold.mdifferentiableAt_symm_of_mem_baseSet (b k) hb)
    (Manifold.eventually_eq_sum_repr_smul_sectionPullback b e σ
      φ.contMDiff.continuous.continuousAt hb)
  -- Read the terms through the trivialization at `φ x`, a real and complex linear map `T`.
  let T : ((φ : X → M) *ᵖ V) x →L[ℝ] F := e.continuousLinearMapAt ℝ (φ x)
  have hT (u : V (φ x)) : T u = (e ⟨φ x, u⟩).2 := congrFun (e.coe_linearMapAt_of_mem hb) u
  have hTI (u : ((φ : X → M) *ᵖ V) x) : T (Complex.I • u) = Complex.I • T u := by
    have hTC (u : V (φ x)) : T u = e.continuousLinearMapAt ℂ (φ x) u :=
      (hT u).trans (congrFun (e.coe_linearMapAt_of_mem hb) u).symm
    calc T (Complex.I • u) = e.continuousLinearMapAt ℂ (φ x) (Complex.I • u) := hTC _
      _ = Complex.I • e.continuousLinearMapAt ℂ (φ x) u := map_smul _ _ _
      _ = Complex.I • T u := congrArg _ (hTC u).symm
  have hTs (k) : T (sectionPullback φ (fun y ↦ e.symm y (b k)) x) = b k :=
    (congrArg T (sectionPullback_apply φ _ x)).trans
      ((hT _).trans (congrArg Prod.snd (e.apply_mk_symm hb (b k))))
  have h1 (k) : T (formPullback I 𝓘(ℝ, E) φ (D fun y ↦ e.symm y (b k)) x v) =
      A.chartZeroOrder D i (A.chart i (φ x)) (b k) (mvfderiv I (A.chart i ∘ φ) x v) :=
    (hT _).trans (A.triv_formPullback_symm_eq_chartZeroOrder hD
      (φ.contMDiff.mdifferentiable (by simp) x) hx (b k) v)
  have h2 (k) : T (j.dbarSMulRight (L k ∘ w) (sectionPullback φ fun y ↦ e.symm y (b k)) x v) =
      (2⁻¹ : ℝ) • (L k (mvfderiv I w x v) • b k +
        Complex.I • L k (mvfderiv I w x (j x v)) • b k) := by
    rw [dbarSMulRight_apply, map_smul, map_add, map_smul, map_smul, hTI, hTs, hdg, hdg,
      smul_comm Complex.I]
  -- The zeroth-order term, by linearity in the fibre coordinate `w x`.
  have h3 : ∑ k, L k (w x) • A.chartZeroOrder D i (A.chart i (φ x)) (b k)
      (mvfderiv I (A.chart i ∘ φ) x v) =
      A.chartZeroOrder D i (A.chart i (φ x)) (w x) (mvfderiv I (A.chart i ∘ φ) x v) := by
    conv_rhs => rw [← hL (w x)]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
  -- Sum the two kinds of terms separately.
  refine (hT _).symm.trans ?_
  rw [hsum, sum_apply, map_sum]
  simp only [add_apply, smul_apply, map_add, map_smul, h1, h2, Function.comp_apply,
    Finset.sum_add_distrib, ← Finset.smul_sum, hL, h3]
  exact add_comm _ _

end TauCeti.FiniteBundleAtlas
