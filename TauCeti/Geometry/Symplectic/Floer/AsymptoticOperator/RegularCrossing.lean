/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.RegularCrossings
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.ConleyZehnder.Crossing
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Crossing
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Sobolev.Circle.LinearODE.Family
import TauCeti.Analysis.Sobolev.Circle.LinearODE.SelfAdjoint
import TauCeti.Geometry.Symplectic.ConleyZehnder.Homotopy
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# The regular-crossing formula for the asymptotic operators of periodic orbits

Let `F` be a finite-dimensional complex inner product space, such as `ℂⁿ`, with its symplectic
form `ω₀ = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and complex structure `J₀ = i`, and let
`S μ` be a `C¹` family of loops of period one of infinitesimally symplectic real-linear maps of
`F`, depending on a real parameter `μ`. The asymptotic operators

`A_μ = J₀ (d/dt - S μ t) : H¹(S¹, F) → H⁰(S¹, F)`,

the operators `I • CircleSobolev.loopOperator 1 (S μ)`, are symmetric through the compact
inclusion `ι : H¹ → H⁰` (`TauCeti.CircleSobolev.real_inner_I_smul_loopOperator_comm`). They are
the asymptotic operators of the linearized Floer equation at the ends of a cylinder, read in a
unitary trivialization, and their spectral flow `TauCeti.domainSpectralFlow ι A a b` is what the
index of a Floer cylinder between nondegenerate orbits is computed from. Let
`Ψ_μ = TauCeti.dysonSeriesLeft (S μ)` be the propagator of `ζ' = S μ t ζ`, a path of linear
symplectic maps from the identity, with return map `Ψ_μ(1)`.

This file proves Robbin and Salamon's identification of the spectral flow of these operators with
the Conley–Zehnder index of their propagators.

* **Crossings are fixed vectors of the return maps.** The kernel of `A_μ` is the space of periodic
  solutions of `ζ' = S μ t ζ`, identified with the fixed vectors of `Ψ_μ(1)` by evaluation at `0`
  (`TauCeti.CircleSobolev.kerLoopOperatorEquiv`), and every `A_μ` has an invertible real shift
  `c ι - A_μ` (`TauCeti.CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator`).
* **The two crossing forms agree up to sign.** The parameter derivative of `A_μ` is
  `-J₀ ∂_μ S μ` (`TauCeti.CircleSobolev.hasDerivAt_loopOperator`), so the spectral crossing form
  `x ↦ ⟪∂_μ A_μ x, ι x⟫` at a kernel loop `ζ = Ψ_μ(·) v` is
  `∫₀¹ ω₀(ζ, ∂_μ S μ t ζ) dt = ω₀(v, ∂_μ Ψ_μ(1) v)`
  (`TauCeti.Floer.apply_deriv_dysonSeriesLeft_apply_eq_integral_symplecticForm`). This is minus the
  Conley–Zehnder crossing form `v ↦ ω₀(∂_μ Ψ_μ(1) v, v)` of the return maps
  (`TauCeti.SymplecticForm.crossingForm`), so the two forms are equivalent after a sign
  (`TauCeti.Floer.equivalent_domainCrossingForm_I_smul_loopOperator_neg_crossingForm`).
* **The regular-crossing formula.** If `Ψ_a(1)` and `Ψ_b(1)` have no fixed vector and every
  crossing in `(a, b)` is regular, the spectral flow of `A` from `a` to `b` is the sum over the
  crossings of `sigNeg Γ_μ - sigPos Γ_μ`, for the Conley–Zehnder crossing forms `Γ_μ` of the return
  maps (`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_finsum`). This is the
  regular-crossing formula on a common domain
  (`TauCeti.domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm`) together with the
  comparison of crossing forms.
* **Spectral flow is a Conley–Zehnder difference.** By the crossing form formula for the
  Conley–Zehnder index (`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_add_finsum`)
  the same sum is the Conley–Zehnder index of the path of return maps `s ↦ Ψ_{a + s (b - a)}(1)`
  (`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex`), and the square of
  propagators `(s, t) ↦ Ψ_{a + s (b - a)}(t)` makes that the difference `CZ(Ψ_b) - CZ(Ψ_a)`
  (`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub`).

For the weight shifts `S μ = S - μ J₀`, whose asymptotic operators are `A - μ ι`, the crossing
forms of the return maps are positive definite
(`TauCeti.Floer.posDef_crossingForm_dysonSeriesLeft_sub_smul`), so every crossing is regular and
both sides count the eigenvalues of `A` crossed. The formula here is the general statement for a
`C¹` path of loops with regular crossings.

## Main results

* `TauCeti.Floer.equivalent_domainCrossingForm_I_smul_loopOperator_neg_crossingForm`: the spectral
  crossing form of the asymptotic operators is minus the Conley–Zehnder crossing form of the return
  maps.
* `TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_finsum`: the regular-crossing formula.
* `TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex`: the spectral flow is
  the Conley–Zehnder index of the path of return maps.
* `TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub`: the spectral
  flow is the difference of the Conley–Zehnder indices of the propagators at the ends.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, Section 4 (the regular-crossing formula, and the spectral flow of the
  operators `J₀ ∂_t + S` as the Maslov index of their fundamental solutions).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, Lecture 2 (the index of the linearized operator as a
  Conley–Zehnder difference).
-/

public section

noncomputable section

open Complex Function Module Set
open scoped InnerProductSpace

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

omit [FiniteDimensional ℂ F] in
/-- Multiplying an operator into `H⁰(F)` by `I` does not change its kernel. -/
private theorem ker_I_smul (L : CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) :
    (I • L).ker = L.ker := by
  ext x
  simp

omit [FiniteDimensional ℂ F] in
/-- The kernel of `1 - f` is the space of fixed vectors of `f`. -/
private theorem ker_one_sub_eq_eigenspace (f : F →ₗ[ℝ] F) :
    LinearMap.ker (1 - f) = End.eigenspace f 1 := by
  ext v
  simp [sub_eq_zero, eq_comm (a := v)]

section Family

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [FiniteDimensional ℂ F] in
/-- A differentiable family of loops is continuous. -/
private theorem continuous_of_hasDerivAt {S S' : ℝ → C(AddCircle (1 : ℝ), X)}
    (hd : ∀ μ, HasDerivAt S (S' μ) μ) : Continuous S :=
  -- `hd` is stated with the compact-open instances of `C(AddCircle 1, X)`; `exact` matches them
  -- with the normed instances `HasDerivAt.continuousAt` asks for.
  continuous_iff_continuousAt.2 fun ν ↦ by
    exact HasDerivAt.continuousAt (F := C(AddCircle (1 : ℝ), X)) (hd ν)

omit [FiniteDimensional ℂ F] [NormedSpace ℝ X] in
/-- A continuous family of loops, read on the real line, is jointly continuous. -/
private theorem continuous_uncurry_apply_coe {S : ℝ → C(AddCircle (1 : ℝ), X)}
    (h : Continuous S) : Continuous (uncurry fun (ν r : ℝ) ↦ S ν r) :=
  continuous_eval.comp ((h.comp continuous_fst).prodMk ((AddCircle.continuous_mk' 1).comp
    continuous_snd))

omit [FiniteDimensional ℂ F] in
/-- A family of loops differentiable in the uniform norm is differentiable at every point. -/
private theorem hasDerivAt_apply_coe {S S' : ℝ → C(AddCircle (1 : ℝ), X)}
    (hd : ∀ μ, HasDerivAt S (S' μ) μ) (ν r : ℝ) :
    HasDerivAt (fun ν ↦ S ν r) (S' ν r) ν := by
  -- As in `continuous_of_hasDerivAt`, `by exact` matches the instances of `hd` with the normed
  -- ones of `HasFDerivAt.comp_hasDerivAt`.
  have h := ((ContinuousMap.evalCLM (R := ℝ) (M := X) (r : AddCircle (1 : ℝ))).hasFDerivAt
    (x := S ν)).comp_hasDerivAt (f := S) ν (by exact hd ν)
  exact h

end Family

/-- The asymptotic operator of a loop is injective exactly when the return map of its propagator
has no fixed vector. -/
private theorem ker_I_smul_loopOperator_eq_bot_iff (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) :
    (I • CircleSobolev.loopOperator 1 S).ker = ⊥ ↔
      ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  rw [ker_I_smul, End.hasEigenvalue_iff, not_not, ← ker_one_sub_eq_eigenspace,
    ← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (CircleSobolev.kerLoopOperatorEquiv 1 S).subsingleton_congr

/-- **The crossing form of the asymptotic operators as an integral.** For a loop `S'` and
`a ∈ H¹`, with continuous representative `ζ`, the real `H⁰` inner product of `-J₀ S' a` with `a` is
`∫₀¹ ω₀(ζ, S' t ζ) dt`, for `ω₀ = Im ⟪·, ·⟫`. -/
private theorem real_inner_neg_I_smul_mulLoop_inclusion
    (S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)) (μ : ℝ) (a : CircleSobolev 1 F) :
    ⟪(-(I • CircleSobolev.mulLoop 1 (by norm_num) (S' μ))) a,
      ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) a⟫_ℝ =
        ∫ r in (0 : ℝ)..1, imInnerSymplecticForm F
          (CircleSobolev.toContinuousMap 1 (s := 1) (by norm_num) a r)
          (S' μ r (CircleSobolev.toContinuousMap 1 (s := 1) (by norm_num) a r)) := by
  rw [neg_apply, smul_apply,
    CircleSobolev.mulLoop_apply, ContinuousLinearMap.coe_restrictScalars',
    ← CircleSobolev.ofContinuousMap_toContinuousMap 1 (by norm_num) a, ← map_smul, ← map_neg,
    CircleSobolev.real_inner_ofContinuousMap,
    show (AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
      MeasureTheory.volume by
        rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul],
    ← AddCircle.intervalIntegral_preimage 1 0, zero_add]
  -- Pointwise, `Re ⟪-i w, z⟫ = Im ⟪z, w⟫`.
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [ContinuousMap.neg_apply, ContinuousMap.smul_apply,
    ContinuousMap.applyContinuousLinearMap_apply, inner_neg_left, inner_smul_left, conj_I,
    imInnerSymplecticForm_apply, neg_mul, neg_neg, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
  rw [← inner_conj_symm, conj_im, neg_neg]

/-- **The crossing forms of the asymptotic operators and of their return maps.** Let `S` be a
family of loops of period one with continuous derivative `S'` in the uniform norm, with `S μ`
infinitesimally symplectic for `ω₀ = Im ⟪·, ·⟫`, and let `Ψ_ν(1)` be the return map of the
propagator of `ζ' = S ν t ζ`. Then the crossing form `x ↦ ⟪∂_μ A_μ x, ι x⟫` of the asymptotic
operators `A_ν = J₀ (d/dt - S ν)` on the kernel of `A_μ` is equivalent to minus the
Conley–Zehnder crossing form `v ↦ ω₀(∂_μ Ψ_μ(1) v, v)` of the return maps on the fixed vectors of
`Ψ_μ(1)`, through evaluation of kernel loops at `0`: at a kernel loop `ζ = Ψ_μ(·) v` both are
`∫₀¹ ω₀(ζ, S' μ t ζ) dt = ω₀(v, ∂_μ Ψ_μ(1) v)`. -/
theorem equivalent_domainCrossingForm_I_smul_loopOperator_neg_crossingForm
    {S S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hd : ∀ μ, HasDerivAt S (S' μ) μ)
    (hS' : Continuous S') {μ : ℝ}
    (hS : ∀ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0) :
    (((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).domainCrossingForm
        (I • CircleSobolev.loopOperator 1 (S μ))
        (-(I • CircleSobolev.mulLoop 1 (by norm_num) (S' μ)))).Equivalent
      (-(imInnerSymplecticForm F).crossingForm
        ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
        ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
          F →ₗ[ℝ] F)) := by
  set ω := imInnerSymplecticForm F
  set Ψ : F →L[ℝ] F := dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1
  set Ψ' : F →L[ℝ] F := deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ
  set L := CircleSobolev.loopOperator 1 (S μ)
  -- The kernel of `A_μ` is the space of fixed vectors of the return map.
  let e : (I • L).ker ≃ₗ[ℝ] End.eigenspace (Ψ : F →ₗ[ℝ] F) 1 :=
    ((LinearEquiv.ofEq _ _ (ker_I_smul L)).trans
      (CircleSobolev.kerLoopOperatorEquiv 1 (S μ))).trans
      (LinearEquiv.ofEq _ _ (ker_one_sub_eq_eigenspace _))
  refine ⟨⟨e, fun x ↦ ?_⟩⟩
  obtain ⟨a, ha⟩ := x
  have hLa : a ∈ L.ker := by rwa [← ker_I_smul L]
  set ζ := CircleSobolev.toContinuousMap 1 (s := 1) (by norm_num) a
  have he : (e ⟨a, ha⟩ : F) = ζ 0 := CircleSobolev.coe_kerLoopOperatorEquiv_apply 1 (S μ) _
  set v := ζ 0
  -- The kernel loop is `ζ r = Ψ_μ(r) v`, and `v` is fixed by the return map.
  have hζ (r : ℝ) : ζ r = dysonSeriesLeft (fun r : ℝ ↦ S μ r) r v := by
    have h := CircleSobolev.toContinuousMap_kerLoopOperatorEquiv_symm_apply 1 (S μ)
      (CircleSobolev.kerLoopOperatorEquiv 1 (S μ) ⟨a, hLa⟩) r
    rwa [LinearEquiv.symm_apply_apply, CircleSobolev.coe_kerLoopOperatorEquiv_apply] at h
  have hv : dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 v = v := by
    rw [← hζ 1, AddCircle.coe_period]
  -- The crossing form of the return maps at `v`, as an integral along the kernel loop.
  have hskew (r : ℝ) (u w : F) : ω (S μ r u) w + ω u (S μ r w) = 0 := by
    simpa [ω, imInnerSymplecticForm_apply] using hS r u w
  have key := apply_deriv_dysonSeriesLeft_apply_eq_integral_symplecticForm (ω := ω)
    (S := fun ν r ↦ S ν r) (S' := fun ν r ↦ S' ν r)
    (continuous_uncurry_apply_coe (continuous_of_hasDerivAt hd))
    (continuous_uncurry_apply_coe hS') (hasDerivAt_apply_coe hd) hskew hv
  -- The crossing form of the operators at `a`, by Parseval's identity.
  have hinner := real_inner_neg_I_smul_mulLoop_inclusion S' μ a
  have he' : ((e : _ ≃ₗ[ℝ] _).toFun ⟨a, ha⟩ : F) = v := he
  rw [ContinuousLinearMap.domainCrossingForm_apply, hinner]
  calc _ = ω v (Ψ' v) := by
        simp only [neg_apply, SymplecticForm.crossingForm_apply, he']
        exact ω.isAlt.neg_eq _ _
    _ = _ := by
        refine key.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
        rw [hζ]

/-- **The regular-crossing formula for the asymptotic operators of periodic orbits**
(Robbin–Salamon). Let `S` be a family of loops of period one of infinitesimally symplectic maps for
`ω₀ = Im ⟪·, ·⟫`, with continuous derivative `S'` in the uniform norm, and let `Ψ_μ(1)` be the
return map of the propagator of `ζ' = S μ t ζ`. Suppose that `Ψ_a(1)` and `Ψ_b(1)` have no fixed
vector, so that the asymptotic operators `A_a`, `A_b` are invertible, and that every crossing
`μ ∈ (a, b)`, a parameter at which `Ψ_μ(1)` has a fixed vector, is regular: the Conley–Zehnder
crossing form `Γ_μ : v ↦ ω₀(∂_μ Ψ_μ(1) v, v)` on the fixed vectors of `Ψ_μ(1)` is nondegenerate.
Then the spectral flow of the asymptotic operators `A_μ = J₀ (d/dt - S μ)` from `a` to `b` is the
sum over the crossings of `sigNeg Γ_μ - sigPos Γ_μ`. -/
theorem domainSpectralFlow_I_smul_loopOperator_eq_finsum
    {S S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {a b : ℝ}
    (hS : ∀ μ ∈ Icc a b, ∀ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0)
    (hd : ∀ μ, HasDerivAt S (S' μ) μ) (hS' : Continuous S') (hab : a ≤ b)
    (ha : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S a r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hb : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S b r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hreg : ∀ μ ∈ Ioo a b,
      End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 →
        ((imInnerSymplecticForm F).crossingForm
          ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
          ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
            F →ₗ[ℝ] F)).Nondegenerate) :
    domainSpectralFlow ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
        (fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) a b =
      ∑ᶠ μ ∈ Ioo a b,
        ((sigNeg ((imInnerSymplecticForm F).crossingForm
            ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
            ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
              F →ₗ[ℝ] F)) : ℤ) -
          sigPos ((imInnerSymplecticForm F).crossingForm
            ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
            ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
              F →ₗ[ℝ] F))) := by
  have hderiv (μ : ℝ) : HasDerivAt (fun ν ↦ I • CircleSobolev.loopOperator 1 (S ν))
      (-(I • CircleSobolev.mulLoop 1 (by norm_num) (S' μ))) μ := by
    have h := (CircleSobolev.hasDerivAt_loopOperator 1 (hd μ)).const_smul I
    rw [smul_neg] at h
    exact h
  have hequiv (μ : ℝ) (hμ : μ ∈ Ioo a b) :=
    equivalent_domainCrossingForm_I_smul_loopOperator_neg_crossingForm hd hS'
      (hS μ (Ioo_subset_Icc_self hμ))
  rw [domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm
    (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one) hab
    (continuous_iff_continuousAt.2 fun μ ↦ (hderiv μ).continuousAt).continuousOn
    (fun μ hμ ↦ CircleSobolev.real_inner_I_smul_loopOperator_comm 1 (S μ) (hS μ hμ))
    (fun μ hμ ↦
      CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator 1 (hS μ hμ))
    ((ker_I_smul_loopOperator_eq_bot_iff _).2 ha) ((ker_I_smul_loopOperator_eq_bot_iff _).2 hb)
    (fun μ _ _ ↦ hderiv μ) fun μ hμ hk ↦ ?_]
  · -- The spectral crossing form is minus the Conley–Zehnder crossing form.
    refine finsum_mem_congr rfl fun μ hμ ↦ ?_
    rw [(hequiv μ hμ).sigPos_eq, (hequiv μ hμ).sigNeg_eq, sigPos_neg, sigNeg_neg]
  · obtain ⟨e⟩ := hequiv μ hμ
    refine e.nondegenerate_iff.2 ((QuadraticMap.nondegenerate_neg _).2 (hreg μ hμ ?_))
    by_contra h
    exact hk ((ker_I_smul_loopOperator_eq_bot_iff _).2 h)

/-- The affine reparametrization `s ↦ a + s (b - a)` maps `(0, 1)` onto `(a, b)`. -/
private theorem bijOn_add_mul_sub_Ioo {a b : ℝ} (hab : a < b) :
    BijOn (fun s : ℝ ↦ a + s * (b - a)) (Ioo 0 1) (Ioo a b) := by
  have hd : 0 < b - a := sub_pos.2 hab
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, fun s _ s' _ h ↦ ?_,
    fun μ hμ ↦ ⟨(μ - a) / (b - a), ⟨?_, ?_⟩, ?_⟩⟩
  · nlinarith [hs.1]
  · nlinarith [hs.2]
  · exact mul_right_cancel₀ hd.ne' (add_left_cancel h)
  · exact div_pos (sub_pos.2 hμ.1) hd
  · exact (div_lt_one hd).2 (by linarith [hμ.2])
  · simp [div_mul_cancel₀ _ hd.ne']

omit [FiniteDimensional ℂ F] in
/-- Away from the crossings the crossing form has signature `0`. -/
private theorem sigPos_sub_sigNeg_crossingForm_eq_zero (ω : SymplecticForm F) {A : F →L[ℝ] F}
    (hA : ¬ End.HasEigenvalue (A : F →ₗ[ℝ] F) 1) (A' : F →L[ℝ] F) :
    (sigPos (ω.crossingForm (A : F →ₗ[ℝ] F) (A' : F →ₗ[ℝ] F)) : ℤ) -
      sigNeg (ω.crossingForm (A : F →ₗ[ℝ] F) (A' : F →ₗ[ℝ] F)) = 0 := by
  have h0 : finrank ℝ (End.eigenspace (A : F →ₗ[ℝ] F) 1) = 0 := by
    rw [End.hasEigenvalue_iff, not_not] at hA
    rw [hA, finrank_bot]
  rw [QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ h0,
    QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ h0, Nat.cast_zero, sub_zero]

/-- The return maps of a `C¹` family of loops are differentiable in the parameter. -/
private theorem hasDerivAt_dysonSeriesLeft_one {S S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hd : ∀ μ, HasDerivAt S (S' μ) μ) (hS' : Continuous S') (μ : ℝ) :
    HasDerivAt (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1)
      (deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ) μ :=
  (hasDerivAt_dysonSeriesLeft_parameter (p := fun ν r ↦ S ν r) (p' := fun ν r ↦ S' ν r)
    (continuous_uncurry_apply_coe (continuous_of_hasDerivAt hd))
    (continuous_uncurry_apply_coe hS') (hasDerivAt_apply_coe hd) μ 1).differentiableAt.hasDerivAt

omit [FiniteDimensional ℂ F] in
/-- Scaling the derivative scales the crossing form. -/
private theorem crossingForm_smul_eq (ω : SymplecticForm F) (A A' : F →L[ℝ] F) (c : ℝ) :
    ω.crossingForm (A : F →ₗ[ℝ] F) ((c • A' : F →L[ℝ] F) : F →ₗ[ℝ] F) =
      c • ω.crossingForm (A : F →ₗ[ℝ] F) (A' : F →ₗ[ℝ] F) := by
  ext v
  simp [SymplecticForm.crossingForm_apply]

omit [FiniteDimensional ℂ F] in
/-- Scaling the derivative by a positive number does not change the signature of the crossing
form. -/
private theorem sigPos_sub_sigNeg_crossingForm_smul (ω : SymplecticForm F) (A A' : F →L[ℝ] F)
    {c : ℝ} (hc : 0 < c) :
    (sigPos (ω.crossingForm (A : F →ₗ[ℝ] F) ((c • A' : F →L[ℝ] F) : F →ₗ[ℝ] F)) : ℤ) -
        sigNeg (ω.crossingForm (A : F →ₗ[ℝ] F) ((c • A' : F →L[ℝ] F) : F →ₗ[ℝ] F)) =
      (sigPos (ω.crossingForm (A : F →ₗ[ℝ] F) (A' : F →ₗ[ℝ] F)) : ℤ) -
        sigNeg (ω.crossingForm (A : F →ₗ[ℝ] F) (A' : F →ₗ[ℝ] F)) := by
  rw [crossingForm_smul_eq, QuadraticForm.sigPos_smul_of_pos _ hc,
    QuadraticForm.sigNeg_smul_of_pos _ hc]

/-- **The spectral flow of the asymptotic operators is the Conley–Zehnder index of the return
maps.** Under the hypotheses of `TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_finsum`,
with `a < b`, let `R` be a path of linear symplectic maps following the return maps
`Ψ_{a + s (b - a)}(1)`, `s ∈ [0, 1]`. Then the spectral flow of the asymptotic operators
`A_μ = J₀ (d/dt - S μ)` from `a` to `b` is the Conley–Zehnder index of `R`. -/
theorem domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex
    {S S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {a b : ℝ}
    (hS : ∀ μ ∈ Icc a b, ∀ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0)
    (hd : ∀ μ, HasDerivAt S (S' μ) μ) (hS' : Continuous S') (hab : a < b)
    (ha : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S a r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hb : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S b r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hreg : ∀ μ ∈ Ioo a b,
      End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 →
        ((imInnerSymplecticForm F).crossingForm
          ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
          ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
            F →ₗ[ℝ] F)).Nondegenerate)
    {B₀ B₁ : F →L[ℝ] F} (R : Path B₀ B₁)
    (hR : ∀ s u v, imInnerSymplecticForm F (R s u) (R s v) = imInnerSymplecticForm F u v)
    (hRf : ∀ s : unitInterval, R s = dysonSeriesLeft (fun r : ℝ ↦ S (a + s * (b - a)) r) 1) :
    (domainSpectralFlow ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
        (fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) a b : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex R hR := by
  have hd' : 0 < b - a := sub_pos.2 hab
  -- The signature of the Conley–Zehnder crossing form of the return maps at `μ`.
  let Γ : ℝ → ℤ := fun μ ↦
    (sigPos ((imInnerSymplecticForm F).crossingForm
        ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
        ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
          F →ₗ[ℝ] F)) : ℤ) -
      sigNeg ((imInnerSymplecticForm F).crossingForm
        ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
        ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) : F →ₗ[ℝ] F))
  have hcd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * (b - a)) (b - a) s :=
    (((hasDerivAt_id' s).mul_const (b - a)).const_add a).congr_deriv (one_mul _)
  have hbij := bijOn_add_mul_sub_Ioo hab
  have hend (μ : ℝ) (hμ : ¬ End.HasEigenvalue
      ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) : Γ μ = 0 :=
    sigPos_sub_sigNeg_crossingForm_eq_zero _ hμ _
  -- Along the segment, the derivative of the return maps is `b - a` times that in the parameter.
  have hscale (s : ℝ) : _ = Γ (a + s * (b - a)) :=
    sigPos_sub_sigNeg_crossingForm_smul _ _ _ hd'
  have hsum : ∑ᶠ s ∈ Ioo (0 : ℝ) 1, Γ (a + s * (b - a)) = ∑ᶠ μ ∈ Ioo a b, Γ μ :=
    finsum_mem_eq_of_bijOn _ hbij fun _ _ ↦ rfl
  rw [(imInnerSymplecticForm F).conleyZehnderIndex_eq_neg_crossingForm_add_finsum R hR
      (f := fun s ↦ dysonSeriesLeft (fun r : ℝ ↦ S (a + s * (b - a)) r) 1)
      (f' := fun s ↦ (b - a) • deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1)
        (a + s * (b - a))) hRf
      (fun s _ _ ↦ ((hasDerivAt_dysonSeriesLeft_one hd hS' _).scomp s (hcd s)).hasDerivWithinAt)
      fun s hs hE ↦ ?_,
    domainSpectralFlow_I_smul_loopOperator_eq_finsum hS hd hS' hab.le ha hb hreg]
  · simp only [hscale]
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel]
    rw [hend a ha, hend b hb, hsum, add_zero, Int.cast_zero, zero_div, zero_add, ← Int.cast_neg]
    simp_rw [← finsum_neg_distrib]
    exact congrArg _ (finsum_congr fun μ ↦ finsum_congr fun _ ↦ by simp only [Γ]; ring)
  · -- Every crossing is interior and regular.
    rw [crossingForm_smul_eq, QuadraticMap.nondegenerate_smul_iff (IsUnit.mk0 _ hd'.ne')]
    rcases hs.1.eq_or_lt with rfl | hs₀
    · exact absurd (by simpa using hE) ha
    rcases hs.2.eq_or_lt with rfl | hs₁
    · exact absurd (by simpa using hE) hb
    exact hreg _ (hbij.mapsTo ⟨hs₀, hs₁⟩) hE

/-- **The spectral flow of the asymptotic operators is a Conley–Zehnder difference.** Under the
hypotheses of `TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_finsum`, let `Ψ₀` and `Ψ₁`
be the propagators of `ζ' = S a t ζ` and `ζ' = S b t ζ` on `[0, 1]`, paths of linear symplectic
maps from the identity. Then the spectral flow of the asymptotic operators
`A_μ = J₀ (d/dt - S μ)` from `a` to `b` is `CZ(Ψ₁) - CZ(Ψ₀)`. -/
theorem domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub
    {S S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {a b : ℝ}
    (hS : ∀ μ ∈ Icc a b, ∀ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0)
    (hd : ∀ μ, HasDerivAt S (S' μ) μ) (hS' : Continuous S') (hab : a ≤ b)
    (ha : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S a r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hb : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S b r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hreg : ∀ μ ∈ Ioo a b,
      End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 →
        ((imInnerSymplecticForm F).crossingForm
          ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
          ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
            F →ₗ[ℝ] F)).Nondegenerate)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (h₀ : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r : ℝ ↦ S a r) t)
    (h₁ : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r : ℝ ↦ S b r) t) :
    (domainSpectralFlow ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
        (fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) a b : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  rcases hab.eq_or_lt with rfl | hab
  · -- Over a single parameter there is no spectral flow, and the two paths agree.
    rw [domainSpectralFlow_I_smul_loopOperator_eq_finsum hS hd hS' le_rfl ha hb hreg,
      Ioo_self, finsum_mem_empty, (imInnerSymplecticForm F).conleyZehnderIndex_congr Ψ₀ Ψ₁ hΨ₀
        fun t ↦ by rw [h₀, h₁]]
    simp
  set ω := imInnerSymplecticForm F
  -- The square of propagators along the segment of parameters from `a` to `b`.
  have hmem (s : unitInterval) : a + s * (b - a) ∈ Icc a b :=
    ⟨by nlinarith [unitInterval.nonneg s], by nlinarith [unitInterval.le_one s]⟩
  have hSc : Continuous (uncurry fun (ν r : ℝ) ↦ S ν r) :=
    continuous_uncurry_apply_coe (continuous_of_hasDerivAt hd)
  let G : C(unitInterval × unitInterval, F →L[ℝ] F) :=
    ⟨fun p ↦ dysonSeriesLeft (fun r : ℝ ↦ S (a + p.1 * (b - a)) r) p.2,
      (continuous_parametric_dysonSeriesLeft (p := fun ε r ↦ S ε r) hSc).comp
        ((continuous_const.add ((continuous_subtypeVal.comp continuous_fst).mul
          continuous_const)).prodMk (continuous_subtypeVal.comp continuous_snd))⟩
  have hG (p : unitInterval × unitInterval) (u v : F) : ω (G p u) (G p v) = ω u v := by
    change ω (dysonSeriesLeft (fun r : ℝ ↦ S (a + p.1 * (b - a)) r) p.2 u)
      (dysonSeriesLeft (fun r : ℝ ↦ S (a + p.1 * (b - a)) r) p.2 v) = ω u v
    have hB (u w : F) : ω.toBilinForm.toContinuousBilinearMap u w = ω u w :=
      LinearMap.toContinuousBilinearMap_apply _ _ _
    simpa only [hB] using apply_dysonSeriesLeft_apply_dysonSeriesLeft
      (AddCircle.continuous_comp_coe (S (a + p.1 * (b - a))))
      ω.toBilinForm.toContinuousBilinearMap (fun r u w ↦ by
        simpa only [hB, ω, imInnerSymplecticForm_apply] using hS _ (hmem p.1) r u w) p.2 u v
  -- Its edge at time `1`, the path of return maps.
  let R : Path B₀ B₁ :=
    { toFun := fun s ↦ G (s, 1)
      continuous_toFun := G.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by simpa [G] using (h₀ 1).symm
      target' := by simpa [G] using (h₁ 1).symm }
  rw [ω.conleyZehnderIndex_eq_add_of_forall_eq_one Ψ₀ Ψ₁ R G hG (fun t ↦ by simp [G, h₀])
      (fun t ↦ by simp [G, h₁]) (fun s ↦ rfl) fun s ↦ dysonSeriesLeft_zero _,
    add_sub_cancel_left]
  exact domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex hS hd hS' hab ha hb hreg R _
    fun s ↦ rfl

end TauCeti.Floer
