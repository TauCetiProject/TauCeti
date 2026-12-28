/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.ScalarOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.CliffordTwoForm
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.AntiSelfDual
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Codifferential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.ScalarOneForm

/-!
# The divergence of the curvature at a solution of the large-parameter equations

On a symplectic four-manifold Taubes writes the Seiberg–Witten equations perturbed by `r ω` for
the normalized spinor `χ` and a connection `A₀ + 2 i θ` on the determinant line, whose spin
connection is the twisted connection `∇' = ∇ + θ ⊗ J` (`CovariantDerivative.smulRightOneForm`),
with `∇` the spin connection of the reference connection `A₀` and `J` the multiplication by `i`.
The equations are the Dirac equation `D' χ = 0` and the curvature equation, which prescribes the
self-dual part of `dθ`:

`dθ + ⋆dθ = (r / 4) σ_χ + ζ`.

Here `σ_χ(u, w) = ⟪χ, c(u) c(w) J χ⟫` is the Clifford two-form of `χ` (`TauCeti.cliffordTwoForm`),
which is `4 q(χ)` read on two-forms, and the two-form `ζ` collects the terms that do not involve
`χ`: in Taubes's equation `F_A⁺ = q(Ψ) + F_{A₀}⁺ - i r ω / 4 + η` with `Ψ = √r χ`, read on real
forms as in `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.VectorEquation`, it is
`η - (r / 4) ω`.

Bounds on divergences `∑ᵢ (∇_{eᵢ} R)(·, eᵢ)` of curvatures, there of the projected connections,
are hypotheses of the differentiated Weitzenböck inequalities behind Taubes's gradient bound
(`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`).
This file computes that divergence for the twisted connection `∇'`. The covariant derivative of
the curvature is not controlled by the equations, but its divergence is. The divergence of the
twisted curvature is that of `∇` plus `d*dθ` times `J` (`CovariantDerivative.`
`sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_codifferential_smul`). Since `dθ` is
closed, `d*dθ = d*(dθ + ⋆dθ)`, and at a solution of the Dirac equation `d*σ_χ` is the current
`-2 ⟪J χ, ∇'χ⟫`, which involves only the first derivative of `χ`
(`TauCeti.SeibergWitten.codifferential_apply_eq_of_add_hodgeStar_eq`). So, at a point `x` with an
orthonormal basis `(eᵢ)`, `∑ᵢ (∇'_{eᵢ} R')(a, eᵢ) s` is

`∑ᵢ (∇_{eᵢ} R)(a, eᵢ) s + ((d*ζ)(a) - (r / 2) ⟪J χ, ∇'_a χ⟫) J s`

(`TauCeti.SeibergWitten.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`), and
the divergence of the twisted curvature is bounded by that of `∇`, by `d*ζ` and by
`(r / 2) |J χ| |∇'_a χ|`
(`TauCeti.SeibergWitten.norm_sum_derivCurvatureTensor_addOneForm_smulRightOneForm_le`). Where
`|χ|` is bounded, as under Taubes's normalization `|χ|² ≤ 1 + O(1 / r)`, and the divergence of `R`
and `d*ζ` are `O(r)`, this is a bound of the shape `O(r (|∇' χ| + 1))` on the divergence of the
curvature of `∇'`.

## Main results

* `TauCeti.SeibergWitten.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`: the
  divergence of the curvature of the twisted spin connection at a solution.
* `TauCeti.SeibergWitten.norm_sum_derivCurvatureTensor_addOneForm_smulRightOneForm_le`: its bound
  by the first derivative of the spinor.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
-/

public section

noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J : Π y : M, V y →L[ℝ] V y}
  {χ : Π y : M, V y}
  (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) (hχ : CMDiff ∞ (T% χ)) (θ : SmoothForm I M ℝ 1)
  (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
  (o : Manifold.Orientation I M (Fin (2 + 2))) {ζ : SmoothForm I M ℝ 2} {r : ℝ} (hr : 0 < r)
  (hF : ∀ x (u w : TangentSpace I x),
    (mextDerivₗ I 1 θ + SmoothForm.hodgeStar o rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
      r / 4 * cliffordTwoForm c J χ x u w + ζ.val x ![u, w])
  (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
include hcov hcomp hcd hskew hcl hJskew hJc hJp hχ hD hr hF

/-- **The divergence of the curvature at a solution of the large-parameter equations.** Let `∇` be
a smooth metric connection on a bundle of Clifford modules over an oriented Riemannian
four-manifold, compatible with the Clifford multiplication `c` and the Levi-Civita connection, and
let `J` be a smooth parallel field of skew-adjoint endomorphisms commuting with `c`. Let `χ` solve
the Dirac equation of `∇' = ∇ + θ ⊗ J`, and suppose that the curvature equation
`dθ + ⋆dθ = (r / 4) σ_χ + ζ` holds, with `σ_χ` the Clifford two-form of `χ`. Then, for every
orthonormal basis `(bᵢ)` of `T_x M`, `∑ᵢ (∇'_{bᵢ} R')(a, bᵢ) s` is

`∑ᵢ (∇_{bᵢ} R)(a, bᵢ) s + ((d*ζ)(a) - (r / 2) ⟪J χ, ∇'_a χ⟫) J s`. -/
theorem sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul
    (a : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ∑ i, (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor
        (leviCivitaConnection I M) x (b i) a (b i) s =
      ∑ i, cov.derivCurvatureTensor (leviCivitaConnection I M) x (b i) a (b i) s +
        ((SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) ζ).val x ![a] -
          r / 2 * ⟪J x (χ x), cov.addOneForm (smulRightOneForm θ J) χ x a⟫) • J x s := by
  rw [cov.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_codifferential_smul θ hJs hJp
      o rfl x b a s,
    codifferential_apply_eq_of_add_hodgeStar_eq (hcov.addOneForm_smulRightOneForm θ hJskew)
      (fun y ↦ (isCliffordCompatibleAt_iff _ _ _).2 fun Y t hY ht v ↦
        addOneForm_smulRightOneForm_clifford_apply θ (hJc y)
          ((isCliffordCompatibleAt_iff _ _ _).1 (hcomp y) hY ht v)) hcd hskew hcl hJskew hJc hJs
      (fun y ↦ by
        rw [hom_addOneForm_smulRightOneForm cov θ J ((hJs y).mdifferentiableAt (by simp)) rfl,
          hJp y])
      hχ hD o (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) θ) hr hF x a]

/-- **The bound on the divergence of the curvature at a solution of the large-parameter
equations.** Under the hypotheses of
`TauCeti.SeibergWitten.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`, the
divergence of the curvature of the twisted spin connection `∇'` is bounded by that of `∇`, by `d*ζ`
and by the first derivative of `χ`: `‖∑ᵢ (∇'_{bᵢ} R')(a, bᵢ) s‖` is at most

`‖∑ᵢ (∇_{bᵢ} R)(a, bᵢ) s‖ + (|(d*ζ)(a)| + (r / 2) ‖J χ‖ ‖∇'_a χ‖) ‖J s‖`. -/
theorem norm_sum_derivCurvatureTensor_addOneForm_smulRightOneForm_le
    (a : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ‖∑ i, (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor
        (leviCivitaConnection I M) x (b i) a (b i) s‖ ≤
      ‖∑ i, cov.derivCurvatureTensor (leviCivitaConnection I M) x (b i) a (b i) s‖ +
        (|(SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) ζ).val x ![a]| +
          r / 2 * ‖J x (χ x)‖ * ‖cov.addOneForm (smulRightOneForm θ J) χ x a‖) * ‖J x s‖ := by
  rw [sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul hcov hcomp hcd hskew hcl
    hJskew hJc hJs hJp hχ θ hD o hr hF x b a s]
  refine (norm_add_le _ _).trans ?_
  gcongr
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  refine (abs_sub _ _).trans ?_
  gcongr
  rw [abs_mul, abs_of_pos (half_pos hr), mul_assoc]
  gcongr
  exact abs_real_inner_le_norm _ _

end TauCeti.SeibergWitten
