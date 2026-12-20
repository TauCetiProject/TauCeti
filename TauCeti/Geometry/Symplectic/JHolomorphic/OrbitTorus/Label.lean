/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.TwistSign
import TauCeti.Algebra.Module.SignTwisted
import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Classification
import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Parity
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.ODE.DysonSeries.SymmetricLoop
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Hyperbolic
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.LoopHomotopy
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.LoopInterpolation
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ModelIndex
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# The twisted signs of an orbit torus are read off its return map

Let `γ` be a closed orbit of period `d` of the suspension flow of a surface diffeomorphism and
`C = S¹ × γ` its orbit torus, the torus `ℂ ⧸ Λ` with periods `ℓ` and `d i`. In a unitary
trivialization of its normal line the normal operator of `C` is `∂s + i ∂t + S(t)`, for a
`d`-periodic loop `S` of symmetric real-linear maps of `ℂ`, that is the operator
`2 (∂bar + ν + μ conj)` with `S (Im z) w = 2 (ν z w + μ z conj w)`; every smooth periodic loop has
such smooth coefficients on `ℂ ⧸ Λ` (`TauCeti.exists_contMDiff_apply_im_eq_two_mul`), and they are
unique. The linearized return map of `γ` is `P = Ψ(d)`, for the propagator `Ψ` of `w' = i S(t) w`.
Taubes's label `(σ, i)` of `C` is read off the four determinant signs of the normal operator twisted
by the sign characters of `Λ` (`TauCeti.torusTwistSign`); Ionel and Parker read it off the signs of
`det (1 ∓ P)` (`TauCeti.orbitTorusTwistSign`). This file proves that the two agree for every such
loop:

* **The twisted signs** (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign`). For every sign
  character `χ` whose sign prescribed by `P` is nonzero, the twisted determinant sign is that sign:
  `+` for `χ` nontrivial on the circle, `sgn det (1 - P)` for the trivial character and
  `sgn det (1 + P)` for the character nontrivial on the orbit only.
* **The local series** (`TauCeti.X_mul_derivative_torusWeightSeries_torusTwistSign`). If no
  iterate of `P` has the eigenvalue `1`, the local series `f_(σ, i)` of the label read off the
  twisted signs satisfies `t f' = f ∑_{k ≥ 1} sgn det (1 - P ^ k) t ^ k`: it is the local factor of
  the orbit in the zeta function of the return map.

Before, the identification was known for the model loops only: the constant loops and the
constant loops read in a rotating frame
(`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`), one for every Conley–Zehnder
index (`TauCeti.exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq`), and the identification
propagates along continuous families of loops whose return maps stay nondegenerate
(`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous`).

**The proof for the trivial character.** Let `det (1 - P) ≠ 0`. Read in the basis `(1, i)`, the
propagator `t ↦ Ψ(t d)` is a path of symplectic `2 × 2` matrices from the identity, whose
Conley–Zehnder index is an integer `m`; let `S_m` be a nondegenerate model loop of index `m`. By the
Conley–Zehnder classification (`TauCeti.GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq`),
the propagators of `S_m` and of `S` are joined by a homotopy of paths from the identity whose
endpoints stay nondegenerate. It is realized by a continuous family of smooth periodic symmetric
loops `S'_s` whose propagators are uniformly close to the paths of the homotopy
(`TauCeti.exists_continuous_loops_dysonSeriesLeft_eq_of_continuous`). Close enough, the
propagators of `S'_0` and of `S_m`, and those of `S'_1` and of `S`, are joined by segments of
invertible maps, so `S'_0` is joined to `S_m`, and `S'_1` to `S`, by loops with the same return maps
(`TauCeti.exists_loops_dysonSeriesLeft_eq_of_forall_isUnit`). Along these three families the
return maps stay nondegenerate, so the identification passes from `S_m` to `S`.

**The twist along the orbit.** Read in the frame rotating by `e^(-π t i / d)`, the loop `S`
becomes a loop `S₁` with return map `-P`, and the sign of `S` twisted along the orbit is the
untwisted sign of `S₁` (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_rotate`), which is
`sgn det (1 + P)` by the case above. The characters nontrivial on the circle carry the sign `+` on
both sides (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero`).

The finite covers of the orbit torus, whose return maps are the iterates of `P`, are not treated
here, and neither is the identification of the normal operator of an actual orbit torus of a
symplectic suspension with such a loop.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2 (the operators of the orbit tori and the signs of `det (1 ∓ P)`).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Section 2.4 (the Conley–Zehnder index).
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate Function Set Matrix
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### The coefficients of a periodic loop on the orbit torus -/

section Coefficients

variable {S : ℝ → ℂ →L[ℝ] ℂ} {ℓ d : ℝ} {Λ : AddSubgroup ℂ} {e : ℤ × ℤ ≃+ Λ}

/-- On the orbit torus with periods `e (1, 0) = ℓ` and `e (0, 1) = d i`, the imaginary part of
every period is an integer multiple of `d`. -/
private theorem exists_im_eq_intCast_mul (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    (g : Λ) : ∃ n : ℤ, (g : ℂ).im = n * d := by
  obtain ⟨⟨m, n⟩, rfl⟩ := e.surjective g
  refine ⟨n, ?_⟩
  have h := Λ.subtype.apply_addEquiv_prod_int e m n
  rw [AddSubgroup.subtype_apply, AddSubgroup.subtype_apply, AddSubgroup.subtype_apply, he₁,
    he₂] at h
  simp [h]

/-- A real-linear map of `ℂ` is `w ↦ 2 (ν w + μ conj w)` for `ν = (f 1 - i f i) / 4` and
`μ = (f 1 + i f i) / 4`. -/
private theorem apply_eq_two_mul_coeff (f : ℂ →L[ℝ] ℂ) (w : ℂ) :
    f w = 2 * ((f 1 - I * f I) / 4 * w + (f 1 + I * f I) / 4 * conj w) := by
  have hw : f w = w.re * f 1 + w.im * f I := by
    have hw' : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [hw']
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [hw]
  conv_rhs => rw [← Complex.re_add_im w]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The coefficients of `w ↦ 2 (ν w + μ conj w)` are determined by the map. -/
private theorem coeff_eq_of_two_mul_eq {ν μ ν' μ' : ℂ}
    (h : ∀ w : ℂ, 2 * (ν * w + μ * conj w) = 2 * (ν' * w + μ' * conj w)) : ν = ν' ∧ μ = μ' := by
  have h₁ := h 1
  have h₂ := h I
  simp only [map_one, mul_one, Complex.conj_I] at h₁ h₂
  constructor
  · linear_combination (h₁ - I * h₂) / 4 + (ν - ν' + μ' - μ) / 2 * Complex.I_sq
  · linear_combination (h₁ + I * h₂) / 4 + (μ + ν' - μ' - ν) / 2 * Complex.I_sq

variable [DiscreteTopology Λ]

/-- **The coefficients of a periodic loop.** Let `e` be a basis of the lattice `Λ` with
`e (1, 0) = ℓ` and `e (0, 1) = d i`, so that `ℂ ⧸ Λ` is an orbit torus of period `d`. Every
`Cⁿ`, `d`-periodic loop `S` of real-linear maps of `ℂ` is written
`S (Im z) w = 2 (ν z w + μ z conj w)` with `Cⁿ` coefficients `ν`, `μ` on `ℂ ⧸ Λ`: the normal
operator `∂s + i ∂t + S(t)` of the orbit torus is the operator `2 (∂bar + ν + μ conj)` of
`TauCeti.torusTwistSign`. -/
theorem exists_contMDiff_apply_im_eq_two_mul {n : ℕ∞ω} (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) (hS : ContDiff ℝ n S) (hper : Periodic S d) :
    ∃ ν μ : ℂ ⧸ Λ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ν ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n μ ∧
      ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w) := by
  -- The coefficients on `ℂ`, which are `Λ`-periodic because `S` is `d`-periodic.
  set ν₀ : ℂ → ℂ := fun z ↦ (S z.im 1 - I * S z.im I) / 4
  set μ₀ : ℂ → ℂ := fun z ↦ (S z.im 1 + I * S z.im I) / 4
  have hper' (g : Λ) (z : ℂ) : S (z + Λ.subtype g).im = S z.im := by
    obtain ⟨n, hn⟩ := exists_im_eq_intCast_mul he₁ he₂ g
    rw [AddSubgroup.subtype_apply, Complex.add_im, hn]
    exact hper.int_mul n z.im
  have hν₀ : ν₀ ∈ signTwisted ℝ Λ.subtype 0 :=
    mem_signTwisted_zero.2 fun g z ↦ by simp only [ν₀, hper' g z]
  have hμ₀ : μ₀ ∈ signTwisted ℝ Λ.subtype 0 :=
    mem_signTwisted_zero.2 fun g z ↦ by simp only [μ₀, hper' g z]
  set ν := signTwistedZeroEquivQuotientFun ℝ Λ ⟨ν₀, hν₀⟩
  set μ := signTwistedZeroEquivQuotientFun ℝ Λ ⟨μ₀, hμ₀⟩
  have hνc : (fun z : ℂ ↦ ν z) = ν₀ := funext fun z ↦ signTwistedZeroEquivQuotientFun_apply_mk _ z
  have hμc : (fun z : ℂ ↦ μ z) = μ₀ := funext fun z ↦ signTwistedZeroEquivQuotientFun_apply_mk _ z
  -- The coefficients on `ℂ` are smooth.
  have hSim (v : ℂ) : ContDiff ℝ n fun z : ℂ ↦ S z.im v :=
    (hS.comp Complex.imCLM.contDiff).clm_apply contDiff_const
  refine ⟨ν, μ, ?_, ?_, fun z w ↦ ?_⟩
  · refine (Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ω) le_top ν).2 ?_
    rw [Function.comp_def, hνc]
    exact contMDiff_iff_contDiff.2 (((hSim 1).sub (contDiff_const.mul (hSim I))).div_const 4)
  · refine (Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ω) le_top μ).2 ?_
    rw [Function.comp_def, hμc]
    exact contMDiff_iff_contDiff.2 (((hSim 1).add (contDiff_const.mul (hSim I))).div_const 4)
  · rw [congrFun hνc z, congrFun hμc z]
    exact apply_eq_two_mul_coeff (S z.im) w

omit [DiscreteTopology Λ] in
/-- The coefficients `ν`, `μ` with `S (Im z) w = 2 (ν z w + μ z conj w)` are determined by `S`. -/
private theorem coeff_eq_of_apply_im_eq {ν μ ν' μ' : ℂ ⧸ Λ → ℂ}
    (h : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (h' : ∀ (z : ℂ) w, S z.im w = 2 * (ν' z * w + μ' z * conj w)) : ν = ν' ∧ μ = μ' := by
  have key (z : ℂ) := coeff_eq_of_two_mul_eq fun w ↦ (h z w).symm.trans (h' z w)
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  · exact (key z).1
  · exact (key z).2

end Coefficients

/-! ### Propagators as paths of symplectic matrices -/

section Propagator

/-- A real-linear map of `ℂ` as a matrix indexed by `Fin 1 ⊕ Fin 1`: its matrix in the basis
`(1, i)`, reindexed from `Fin 2`. -/
private def toSumMatrix (f : ℂ →L[ℝ] ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  reindex finSumFinEquiv.symm finSumFinEquiv.symm
    (LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ))

private theorem reindex_toSumMatrix (f : ℂ →L[ℝ] ℂ) :
    reindex finSumFinEquiv finSumFinEquiv (toSumMatrix f) =
      LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ) := by
  simp [toSumMatrix]

private theorem det_toSumMatrix (f : ℂ →L[ℝ] ℂ) : (toSumMatrix f).det = f.det := by
  rw [toSumMatrix, det_reindex_self, LinearMap.det_toMatrix]

private theorem continuous_toSumMatrix : Continuous toSumMatrix := by
  let L : (ℂ →L[ℝ] ℂ) →ₗ[ℝ] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    (reindexLinearEquiv ℝ ℝ finSumFinEquiv.symm finSumFinEquiv.symm).toLinearMap ∘ₗ
      (LinearMap.toMatrix basisOneI basisOneI).toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ
  exact L.continuous_of_finiteDimensional.congr fun f ↦ by simp [L, toSumMatrix]

/-- A matrix indexed by `Fin 1 ⊕ Fin 1` as a real-linear map of `ℂ`, read in the basis `(1, i)`
after reindexing to `Fin 2`. -/
private def ofSumMatrix (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin basisOneI basisOneI (reindex finSumFinEquiv finSumFinEquiv M))

private theorem toMatrix_ofSumMatrix (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    LinearMap.toMatrix basisOneI basisOneI ((ofSumMatrix M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      reindex finSumFinEquiv finSumFinEquiv M := by
  simp [ofSumMatrix]

private theorem ofSumMatrix_eq_of_reindex_eq {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    {f : ℂ →L[ℝ] ℂ}
    (h : reindex finSumFinEquiv finSumFinEquiv M =
      LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ)) : ofSumMatrix M = f := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [ofSumMatrix, LinearMap.coe_toContinuousLinearMap, h, Matrix.toLin_toMatrix]

private theorem det_ofSumMatrix (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    (ofSumMatrix M).det = M.det := by
  rw [ContinuousLinearMap.det, ofSumMatrix, LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_toLin, det_reindex_self]

private theorem ofSumMatrix_one : ofSumMatrix 1 = 1 :=
  ofSumMatrix_eq_of_reindex_eq (by
    rw [reindex_apply, submatrix_one_equiv, ContinuousLinearMap.one_def,
      ContinuousLinearMap.coe_id, LinearMap.toMatrix_id])

private theorem continuous_ofSumMatrix : Continuous ofSumMatrix := by
  let L : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ →ₗ[ℝ] ℂ →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap : (ℂ →ₗ[ℝ] ℂ) ≃ₗ[ℝ] ℂ →L[ℝ] ℂ).toLinearMap ∘ₗ
      (Matrix.toLin basisOneI basisOneI).toLinearMap ∘ₗ
        (reindexLinearEquiv ℝ ℝ finSumFinEquiv finSumFinEquiv).toLinearMap
  exact L.continuous_of_finiteDimensional.congr fun M ↦ by simp [L, ofSumMatrix]

/-- A determinant-one real-linear map of `ℂ` as a symplectic `2 × 2` matrix, with inverse its
adjugate. -/
private def toGLSymplectic (f : ℂ →L[ℝ] ℂ) (hf : f.det = 1) : GLSymplectic (Fin 1) ℝ :=
  ⟨⟨toSumMatrix f, adjugate (toSumMatrix f),
    by rw [mul_adjugate, det_toSumMatrix, hf, one_smul],
    by rw [adjugate_mul, det_toSumMatrix, hf, one_smul]⟩,
    by
      rw [GLSymplectic.mem_iff_mem_symplecticGroup, mem_symplecticGroup_iff_det_eq_one]
      exact (det_toSumMatrix f).trans hf⟩

private theorem coe_toGLSymplectic (f : ℂ →L[ℝ] ℂ) (hf : f.det = 1) :
    ((toGLSymplectic f hf : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      toSumMatrix f :=
  rfl

variable {S : ℝ → ℂ →L[ℝ] ℂ} {d : ℝ}

/-- The propagator `Ψ = dysonSeriesLeft (i S)` of the loop equation `w' = i S(t) w`. -/
private abbrev prop (S : ℝ → ℂ →L[ℝ] ℂ) : ℝ → ℂ →L[ℝ] ℂ :=
  dysonSeriesLeft fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t

/-- **The propagator of a symmetric loop as a path of symplectic matrices.** For a continuous
loop `S` of symmetric maps, `t ↦ Ψ(t d)`, read in the basis `(1, i)`, is a path of symplectic
`2 × 2` matrices from the identity, which follows the propagator of `S`. -/
private def propagatorPath (hS : Continuous S) (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    (d : ℝ) :
    Path (1 : GLSymplectic (Fin 1) ℝ)
      (toGLSymplectic (prop S d) (det_dysonSeriesLeft_eq_one hS hsym d)) where
  toFun t := toGLSymplectic (prop S (t * d)) (det_dysonSeriesLeft_eq_one hS hsym _)
  continuous_toFun := by
    have hP : Continuous fun t : unitInterval ↦ toSumMatrix (prop S (t * d)) :=
      continuous_toSumMatrix.comp ((continuous_dysonSeriesLeft (continuous_const.clm_comp hS)).comp
        (continuous_subtypeVal.mul continuous_const))
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨hP, ?_⟩) _
    exact hP.matrix_adjugate
  source' := by
    refine Subtype.ext (Units.ext ?_)
    simp only [Set.Icc.coe_zero, zero_mul, dysonSeriesLeft_zero, coe_toGLSymplectic,
      OneMemClass.coe_one, Units.val_one]
    rw [toSumMatrix, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id,
      LinearMap.toMatrix_id, reindex_apply, submatrix_one_equiv]
  target' := by
    refine Subtype.ext (Units.ext ?_)
    simp only [Set.Icc.coe_one, one_mul, coe_toGLSymplectic]

private theorem followsPropagator_propagatorPath (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (d : ℝ) :
    FollowsPropagator S d (propagatorPath hS hsym d) :=
  followsPropagator_iff.2 fun _ ↦ reindex_toSumMatrix _

/-- A path following the propagator of `S` is the propagator, read as real-linear maps. -/
private theorem ofSumMatrix_eq_of_followsPropagator {d : ℝ} {A B : GLSymplectic (Fin 1) ℝ}
    {γ : Path A B} (hγ : FollowsPropagator S d γ) (t : unitInterval) :
    ofSumMatrix ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      prop S (t * d) :=
  ofSumMatrix_eq_of_reindex_eq (followsPropagator_iff.1 hγ t)

end Propagator

/-! ### Auxiliary facts on loops -/

section Loops

/-- Near the values on `[0, d]` of a continuous path of determinant-one maps of `ℂ`, all maps are
invertible, uniformly: there is `δ > 0` such that every map within `δ` of one of these values is a
unit. -/
private theorem exists_pos_forall_isUnit {Ψ : ℝ → ℂ →L[ℝ] ℂ} (hΨ : Continuous Ψ)
    (hdet : ∀ t, (Ψ t).det = 1) (d : ℝ) :
    ∃ δ > 0, ∀ t ∈ Icc 0 d, ∀ y, ‖y - Ψ t‖ < δ → IsUnit y := by
  have hKU : Ψ '' Icc 0 d ⊆ {x | IsUnit x} := by
    rintro _ ⟨t, -, rfl⟩
    exact ContinuousLinearMap.isInvertible_iff_isUnit.1
      (ContinuousLinearMap.isInvertible_iff_det_ne_zero.2 (by rw [hdet]; exact one_ne_zero))
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image hΨ).exists_thickening_subset_open Units.isOpen hKU
  refine ⟨δ, hδ, fun t ht y hy ↦ hsub ?_⟩
  exact Metric.mem_thickening_iff.2 ⟨Ψ t, mem_image_of_mem Ψ ht, by rwa [dist_eq_norm]⟩

private theorem norm_add_smul_sub_sub_self_le {a b : ℂ →L[ℝ] ℂ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖a + τ • (b - a) - a‖ ≤ ‖b - a‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hτ.2

private theorem norm_add_smul_sub_sub_le {a b : ℂ →L[ℝ] ℂ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖a + τ • (b - a) - b‖ ≤ ‖b - a‖ := by
  rw [show a + τ • (b - a) - b = (1 - τ) • (a - b) by module, norm_smul,
    Real.norm_of_nonneg (by linarith [hτ.2]), norm_sub_rev]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hτ.1])

/-- Reading `t ∈ [0, d]` as the time `t / d ∈ [0, 1]` and back gives `t`. -/
private theorem projIcc_div_mul {d t : ℝ} (hd : 0 < d) (ht : t ∈ Icc 0 d) :
    ((projIcc 0 1 zero_le_one (t / d) : unitInterval) : ℝ) * d = t := by
  rw [projIcc_of_mem _ ⟨div_nonneg ht.1 hd.le, (div_le_one hd).2 ht.2⟩, div_mul_cancel₀ _ hd.ne']

/-- The loop `S` read in the frame rotating by `e^(-θ t i)`:
`w ↦ e^(-θ t i) S(t) (e^(θ t i) w) - θ w`. Read back in the frame rotating by `e^(θ t i)` it is `S`
again, in the sense of `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_rotate`. -/
private def unrotateLoop (S : ℝ → ℂ →L[ℝ] ℂ) (θ t : ℝ) : ℂ →L[ℝ] ℂ :=
  (cexp (-(θ * t * I)) • ContinuousLinearMap.id ℝ ℂ) ∘L S t ∘L
    (cexp (θ * t * I) • ContinuousLinearMap.id ℝ ℂ) - θ • ContinuousLinearMap.id ℝ ℂ

variable {S : ℝ → ℂ →L[ℝ] ℂ} {d : ℝ}

private theorem unrotateLoop_apply (θ t : ℝ) (w : ℂ) :
    unrotateLoop S θ t w = cexp (-(θ * t * I)) * S t (cexp (θ * t * I) * w) - θ * w := by
  simp [unrotateLoop, Complex.real_smul]

private theorem cexp_mul_cexp_neg (θ t : ℝ) : cexp (θ * t * I) * cexp (-(θ * t * I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem contDiff_unrotateLoop (hS : ContDiff ℝ ∞ S) (θ : ℝ) :
    ContDiff ℝ ∞ (unrotateLoop S θ) := by
  have hl : ContDiff ℝ ∞ fun t : ℝ ↦ (θ : ℂ) * t * I :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const
  have h₁ : ContDiff ℝ ∞ fun t : ℝ ↦ cexp (-(θ * t * I)) • ContinuousLinearMap.id ℝ ℂ :=
    (Complex.contDiff_exp.comp hl.neg).smul contDiff_const
  have h₂ : ContDiff ℝ ∞ fun t : ℝ ↦ cexp (θ * t * I) • ContinuousLinearMap.id ℝ ℂ :=
    (Complex.contDiff_exp.comp hl).smul contDiff_const
  exact (h₁.clm_comp (hS.clm_comp h₂)).sub contDiff_const

private theorem periodic_unrotateLoop (hper : Periodic S d) (hd : d ≠ 0) :
    Periodic (unrotateLoop S (Real.pi / d)) d := fun t ↦ by
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  have hsplit : ((Real.pi / d : ℝ) : ℂ) * ((t + d : ℝ) : ℂ) * I =
      ((Real.pi / d : ℝ) : ℂ) * t * I + Real.pi * I := by
    push_cast
    field_simp
  have h₁ : cexp (((Real.pi / d : ℝ) : ℂ) * ((t + d : ℝ) : ℂ) * I) =
      -cexp (((Real.pi / d : ℝ) : ℂ) * t * I) := by
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h₂ : cexp (-(((Real.pi / d : ℝ) : ℂ) * ((t + d : ℝ) : ℂ) * I)) =
      -cexp (-(((Real.pi / d : ℝ) : ℂ) * t * I)) := by
    rw [hsplit, neg_add, Complex.exp_add, Complex.exp_neg (Real.pi * I), Complex.exp_pi_mul_I]
    ring
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [unrotateLoop_apply, unrotateLoop_apply, h₁, h₂, hper t]
  simp only [neg_mul, map_neg, mul_neg, neg_neg]

private theorem inner_unrotateLoop (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (θ t : ℝ)
    (v w : ℂ) : ⟪unrotateLoop S θ t v, w⟫ = ⟪v, unrotateLoop S θ t w⟫ := by
  have hb : ‖cexp (θ * t * I)‖ = 1 := by
    rw [show (θ : ℂ) * t * I = ((θ * t : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set b := cexp (θ * t * I)
  set a := cexp (-(θ * t * I))
  have hba (x : ℂ) : b * (a * x) = x := by rw [← mul_assoc, cexp_mul_cexp_neg, one_mul]
  rw [unrotateLoop_apply, unrotateLoop_apply, inner_sub_left, inner_sub_right]
  congr 1
  · calc ⟪a * S t (b * v), w⟫ = ⟪b * (a * S t (b * v)), b * w⟫ :=
          (Complex.inner_mul_mul_of_norm_eq_one hb _ _).symm
      _ = ⟪b * v, b * (a * S t (b * w))⟫ := by rw [hba, hba]; exact hsym _ _ _
      _ = ⟪v, a * S t (b * w)⟫ := Complex.inner_mul_mul_of_norm_eq_one hb _ _
  · rw [← Complex.real_smul, ← Complex.real_smul, real_inner_smul_left, real_inner_smul_right]

/-- The coefficients of the loop read in the rotating frame: `ν` is shifted by `-θ / 2` and `μ` is
multiplied by `e^(-2 θ t i)`. -/
private theorem unrotateLoop_apply_im {ν μ : ℂ → ℂ}
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) (θ : ℝ) (z w : ℂ) :
    unrotateLoop S θ z.im w = 2 * ((ν z - (θ / 2 : ℝ)) * w +
      μ z * cexp (-(2 * θ * z.im * I)) * conj w) := by
  have hconj : conj (cexp (θ * z.im * I)) = cexp (-(θ * z.im * I)) := by
    rw [← Complex.exp_conj]
    simp
  have hsq : cexp (-(θ * z.im * I)) * cexp (-(θ * z.im * I)) = cexp (-(2 * θ * z.im * I)) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [unrotateLoop_apply, hνμ, map_mul, hconj]
  have h := cexp_mul_cexp_neg θ z.im
  push_cast
  linear_combination (2 * ν z * w) * h + (2 * μ z * conj w) * hsq

/-- Read in the frame rotating by `e^(-π t i / d)`, the return map at time `d` changes sign. -/
private theorem prop_eq_neg_prop_unrotateLoop (hS : Continuous S) (hd : d ≠ 0) :
    dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d =
      -dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L unrotateLoop S (Real.pi / d) t)
        d := by
  have hU : Continuous (unrotateLoop S (Real.pi / d)) := by
    have hl : Continuous fun t : ℝ ↦ ((Real.pi / d : ℝ) : ℂ) * t * I := by fun_prop
    exact ((((Complex.continuous_exp.comp hl.neg).smul continuous_const).clm_comp
      (hS.clm_comp ((Complex.continuous_exp.comp hl).smul continuous_const))).sub continuous_const)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h := dysonSeriesLeft_apply_of_rotate
    (M := fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L unrotateLoop S (Real.pi / d) t)
    (M' := fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) (continuous_const.clm_comp hU)
    (continuous_const.clm_comp hS) (θ := Real.pi / d) (fun t w ↦ by
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, unrotateLoop_apply]
      have h := cexp_mul_cexp_neg (Real.pi / d) t
      linear_combination (-(I * S t (cexp (((Real.pi / d : ℝ) : ℂ) * t * I) * w))) * h) d v
  have hπ : ((Real.pi / d : ℝ) : ℂ) * d * I = Real.pi * I := by
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    push_cast
    field_simp
  rw [hπ, Complex.exp_pi_mul_I, neg_one_smul] at h
  exact h

end Loops

/-! ### Comparison with the model loops -/

section Comparison

variable {ℓ d : ℝ} {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {e : ℤ × ℤ ≃+ Λ}

/-- **The identification propagates through connected families.** Along a continuous family of
smooth `d`-periodic symmetric loops over a preconnected space, whose return maps all prescribe a
nonzero sign for `χ`, the twisted sign of `χ` is the prescribed sign at every member as soon as it
is at one, whatever the smooth coefficients chosen to present the members. -/
private theorem torusTwistSign_eq_of_preconnectedSpace {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) (χ : Λ →+ ZMod 2)
    {Sf : X → ℝ → ℂ →L[ℝ] ℂ} (hcont : Continuous (uncurry Sf))
    (hsmooth : ∀ x, ContDiff ℝ ∞ (Sf x)) (hper : ∀ x, Periodic (Sf x) d)
    (hsym : ∀ x t v w, ⟪Sf x t v, w⟫ = ⟪v, Sf x t w⟫)
    (hne : ∀ x, orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((prop (Sf x) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0)
    {x₀ x : X} {ν₀ μ₀ ν μ : ℂ ⧸ Λ → ℂ} (hν₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₀)
    (hμ₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₀)
    (hνμ₀ : ∀ (z : ℂ) w, Sf x₀ z.im w = 2 * (ν₀ z * w + μ₀ z * conj w))
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, Sf x z.im w = 2 * (ν z * w + μ z * conj w))
    (h₀ : torusTwistSign A hν₀ hμ₀ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix
      basisOneI basisOneI ((prop (Sf x₀) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom)) :
    torusTwistSign A hν hμ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix
      basisOneI basisOneI ((prop (Sf x) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  choose ν' μ' hν' hμ' hνμ' using fun y ↦
    exists_contMDiff_apply_im_eq_two_mul he₁ he₂ (hsmooth y) (hper y)
  obtain ⟨rfl, rfl⟩ := coeff_eq_of_apply_im_eq hνμ₀ (hνμ' x₀)
  obtain ⟨rfl, rfl⟩ := coeff_eq_of_apply_im_eq hνμ (hνμ' x)
  have key := torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous A hν' hμ' hp
    hp_top hℓ hd hsym (fun y ↦ (hsmooth y).of_le (by simp)) hper hνμ' hcont one_pos one_pos 0 e
    (by rw [he₁, Nat.cast_one, one_mul]) (by rw [he₂]; push_cast; ring) χ isPreconnected_univ
    (fun y _ ↦ by rw [pow_one]; exact hne y) (mem_univ x₀) (mem_univ x)
    (by rw [pow_one]; exact h₀)
  rwa [pow_one] at key

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- The untwisted sign prescribed by a matrix without the eigenvalue `1` is nonzero. -/
private theorem orbitTorusTwistSign_comp_zero_ne_zero {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : (1 - P).det ≠ 0) :
    orbitTorusTwistSign P ((0 : Λ →+ ZMod 2).comp e.toAddMonoidHom) ≠ 0 := by
  rwa [AddMonoidHom.zero_comp, orbitTorusTwistSign_zero, sign_ne_zero]

/-- **The model loops carry the signs of their return maps**, in any presentation
`S (Im z) w = 2 (ν z w + μ z conj w)` of the rotating model loop
`TauCeti.orbitTorusRotatingLoop k a b d` by smooth coefficients: these are the coefficients of
`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`. -/
private theorem torusTwistSign_orbitTorusRotatingLoop (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) {k : ℤ} {a b : ℝ}
    {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, orbitTorusRotatingLoop k a b d z.im w = 2 * (ν z * w + μ z * conj w))
    (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix basisOneI
      basisOneI ((prop (orbitTorusRotatingLoop k a b d) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
      (χ.comp e.toAddMonoidHom) := by
  have hc (z : ℂ) := coeff_eq_of_two_mul_eq fun w ↦
    (hνμ z w).symm.trans (orbitTorusRotatingLoop_apply k a b d z.im w)
  obtain rfl : ν = fun _ ↦ ((a + k * Real.pi / (2 * d) : ℝ) : ℂ) := funext fun x ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hc z).1
  exact torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign A k hp hp_top hℓ hd he₁ he₂ hμ
    (fun z ↦ (hc z).2) (orbitTorusRotatingLoop_apply k a b d) χ

/-- **Joining a loop by loops with the same return map.** If two smooth `d`-periodic symmetric
loops `S₀` and `S₁` have the same return map, which prescribes a nonzero sign for `χ`, and the
segments between their propagators on `[0, d]` consist of invertible maps, then the twisted sign
of `χ` is the prescribed sign for `S₁` as soon as it is for `S₀`. -/
private theorem torusTwistSign_eq_of_forall_isUnit (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) (χ : Λ →+ ZMod 2)
    {S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ} (hS₀ : ContDiff ℝ ∞ S₀) (hS₁ : ContDiff ℝ ∞ S₁)
    (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d) (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫)
    (hsym₁ : ∀ t v w, ⟪S₁ t v, w⟫ = ⟪v, S₁ t w⟫) (hret : prop S₁ d = prop S₀ d)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, IsUnit (prop S₀ t + τ • (prop S₁ t - prop S₀ t)))
    (hne : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((prop S₀ d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0)
    {ν₀ μ₀ ν₁ μ₁ : ℂ ⧸ Λ → ℂ} (hν₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₀)
    (hμ₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₀)
    (hνμ₀ : ∀ (z : ℂ) w, S₀ z.im w = 2 * (ν₀ z * w + μ₀ z * conj w))
    (hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₁) (hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₁)
    (hνμ₁ : ∀ (z : ℂ) w, S₁ z.im w = 2 * (ν₁ z * w + μ₁ z * conj w))
    (h₀ : torusTwistSign A hν₀ hμ₀ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix
      basisOneI basisOneI ((prop S₀ d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom)) :
    torusTwistSign A hν₁ hμ₁ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix
      basisOneI basisOneI ((prop S₁ d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  obtain ⟨J, hJc, hJ0, hJ1, hJ⟩ := exists_loops_dysonSeriesLeft_eq_of_forall_isUnit hS₀ hS₁ hd.le
    hper₀ hper₁ hsym₀ hsym₁ hret hseg
  have h := torusTwistSign_eq_of_preconnectedSpace A hp hp_top hℓ hd he₁ he₂ χ hJc
    (fun τ ↦ (hJ τ).1) (fun τ ↦ (hJ τ).2.1) (fun τ ↦ (hJ τ).2.2.1)
    (fun τ ↦ by simp only [prop, (hJ τ).2.2.2]; exact hne) (x₀ := 0) (x := 1) hν₀ hμ₀
    (by rw [hJ0]; exact hνμ₀) hν₁ hμ₁ (by rw [hJ1]; exact hνμ₁) (by rw [hJ0]; exact h₀)
  rwa [hJ1] at h

/-- **A homotopy to a model loop.** For a continuous `d`-periodic symmetric loop `S` whose return
map has no eigenvalue `1`, there are a nondegenerate model loop
`TauCeti.orbitTorusRotatingLoop k a b d` and a continuous homotopy `G (s, t)` of paths of
determinant-one maps from the identity, from the propagator `t ↦ Ψ_m(t d)` of the model at `s = 0`
to the propagator `t ↦ Ψ(t d)` of `S` at `s = 1`, whose endpoints `G (s, 1)` have no eigenvalue
`1`: the Conley–Zehnder classification, read as real-linear maps of `ℂ`. -/
private theorem exists_homotopy_prop_orbitTorusRotatingLoop {S : ℝ → ℂ →L[ℝ] ℂ}
    (hS : Continuous S) (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (hd : 0 < d)
    (hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((prop S d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0) :
    ∃ (a b : ℝ) (k : ℤ) (G : unitInterval × unitInterval → ℂ →L[ℝ] ℂ), Continuous G ∧
      (∀ q, (G q).det = 1) ∧ (∀ s, G (s, 0) = 1) ∧
      (∀ t, G (0, t) = prop (orbitTorusRotatingLoop k a b d) (t * d)) ∧
      (∀ t, G (1, t) = prop S (t * d)) ∧
      ∀ s, (1 - LinearMap.toMatrix basisOneI basisOneI
        ((G (s, 1) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0 := by
  -- The propagator of `S` as a path of symplectic matrices, and a model loop of the same index.
  have hB : (1 - ((toGLSymplectic (prop S d) (det_dysonSeriesLeft_eq_one hS hsym d) :
      GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det ≠ 0 := by
    rwa [coe_toGLSymplectic, ← det_one_sub_reindex finSumFinEquiv, reindex_toSumMatrix]
  obtain ⟨m, hm, -⟩ :=
    GLSymplectic.exists_int_conleyZehnderIndex_eq_of_one (propagatorPath hS hsym d) hB
  obtain ⟨a, b, k, Bm, γm, hγm, hBm, hidx⟩ :=
    exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq hd m
  -- The homotopy of the Conley–Zehnder classification, read as real-linear maps of `ℂ`.
  obtain ⟨F, hF0, hF1, hFs0, hFs1⟩ :=
    GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq γm _ hBm hB (hidx.trans hm.symm)
  refine ⟨a, b, k, fun q ↦
    ofSumMatrix ((F q : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
    continuous_ofSumMatrix.comp
      (Units.continuous_val.comp (continuous_subtypeVal.comp F.continuous)), fun q ↦ ?_,
    fun s ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_⟩
  · rw [det_ofSumMatrix]
    exact mem_symplecticGroup_iff_det_eq_one.1
      (GLSymplectic.mem_iff_mem_symplecticGroup.1 (F q).property)
  · simp only [hFs0, OneMemClass.coe_one, Units.val_one, ofSumMatrix_one]
  · simp only [hF0]
    exact ofSumMatrix_eq_of_followsPropagator hγm t
  · simp only [hF1]
    exact ofSumMatrix_eq_of_followsPropagator (followsPropagator_propagatorPath hS hsym d) t
  · rw [toMatrix_ofSumMatrix, det_one_sub_reindex]
    exact hFs1 s

/-- **The untwisted sign of an orbit torus is the sign of `det (1 - P)`.** For a smooth
`d`-periodic loop `S` of symmetric maps whose return map `P` has no eigenvalue `1`, the
determinant sign of the normal operator of the orbit torus is `sgn det (1 - P)`. -/
private theorem torusTwistSign_zero_eq_of_det_ne_zero (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ContDiff ℝ ∞ S) (hper : Periodic S d)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((prop S d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0) :
    torusTwistSign A hν hμ hp hp_top 0 = orbitTorusTwistSign
      (LinearMap.toMatrix basisOneI basisOneI ((prop S d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
      ((0 : Λ →+ ZMod 2).comp e.toAddMonoidHom) := by
  -- A homotopy from the propagator of a model loop `Sm` to that of `S`.
  obtain ⟨a, b, k, G, hGc, hGdet, hG0, hGm, hGS, hGne⟩ :=
    exists_homotopy_prop_orbitTorusRotatingLoop hS.continuous hsym hd hdet
  set Sm := orbitTorusRotatingLoop k a b d
  have hSm : ContDiff ℝ ∞ Sm := contDiff_orbitTorusRotatingLoop k a b d
  have hSmper : Periodic Sm d := periodic_orbitTorusRotatingLoop k a b hd.ne'
  have hSmsym : ∀ t v w, ⟪Sm t v, w⟫ = ⟪v, Sm t w⟫ := inner_orbitTorusRotatingLoop k a b d
  have hSmne : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((prop Sm d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0 := by
    have h := hGne 0
    rwa [hGm, Set.Icc.coe_one, one_mul] at h
  -- Loops `Sf s` realizing the homotopy, with propagators uniformly close to it: close enough
  -- that the segments to the propagators of `Sm` and of `S` consist of invertible maps.
  obtain ⟨δm, hδm, hδmU⟩ := exists_pos_forall_isUnit
    (continuous_dysonSeriesLeft (continuous_const.clm_comp hSm.continuous))
    (det_dysonSeriesLeft_eq_one hSm.continuous hSmsym) d
  obtain ⟨δS, hδS, hδSU⟩ := exists_pos_forall_isUnit
    (continuous_dysonSeriesLeft (continuous_const.clm_comp hS.continuous))
    (det_dysonSeriesLeft_eq_one hS.continuous hsym) d
  obtain ⟨Sf, hSfc, hSfs, hSfp, hSfsym, hSfret, hSfclose⟩ :=
    exists_continuous_loops_dysonSeriesLeft_eq_of_continuous hGc hGdet hG0 hd (lt_min hδm hδS)
  have hSfsym' (s t v w) : ⟪Sf s t v, w⟫ = ⟪v, Sf s t w⟫ := hSfsym s t v w
  have hclose (s : unitInterval) (t) (ht : t ∈ Icc 0 d) :
      ‖prop (Sf s) t - G (s, projIcc 0 1 zero_le_one (t / d))‖ < min δm δS := hSfclose s t ht
  -- The model, with its coefficients, carries the signs of its return map.
  obtain ⟨νm, μm, hνm, hμm, hνμm⟩ := exists_contMDiff_apply_im_eq_two_mul he₁ he₂ hSm hSmper
  -- Step 1: from the model to `Sf 0`, by loops with the return map of the model.
  obtain ⟨ν₁, μ₁, hν₁, hμ₁, hνμ₁⟩ := exists_contMDiff_apply_im_eq_two_mul he₁ he₂ (hSfs 0) (hSfp 0)
  have h₁ := torusTwistSign_eq_of_forall_isUnit A hp hp_top hℓ hd he₁ he₂ 0 hSm (hSfs 0) hSmper
    (hSfp 0) hSmsym (hSfsym' 0) (by simp only [prop, hSfret 0]; rw [hGm, Set.Icc.coe_one, one_mul])
    (fun τ hτ t ht ↦ hδmU t ht _ ((norm_add_smul_sub_sub_self_le hτ).trans_lt
      (by simpa [hGm, projIcc_div_mul hd ht] using (hclose 0 t ht).trans_le (min_le_left _ _))))
    (orbitTorusTwistSign_comp_zero_ne_zero hSmne) hνm hμm hνμm hν₁ hμ₁ hνμ₁
    (torusTwistSign_orbitTorusRotatingLoop A hp hp_top hℓ hd he₁ he₂ hνm hμm hνμm 0)
  -- Step 2: along the loops realizing the homotopy, whose return maps stay nondegenerate.
  obtain ⟨ν₂, μ₂, hν₂, hμ₂, hνμ₂⟩ := exists_contMDiff_apply_im_eq_two_mul he₁ he₂ (hSfs 1) (hSfp 1)
  have h₂ := torusTwistSign_eq_of_preconnectedSpace A hp hp_top hℓ hd he₁ he₂ 0 hSfc hSfs hSfp
    hSfsym' (fun s ↦ orbitTorusTwistSign_comp_zero_ne_zero (by
      simp only [prop, hSfret s]; exact hGne s)) (x₀ := 0)
    (x := 1) hν₁ hμ₁ hνμ₁ hν₂ hμ₂ hνμ₂ h₁
  -- Step 3: from `Sf 1` to `S`, by loops with the return map of `S`.
  exact torusTwistSign_eq_of_forall_isUnit A hp hp_top hℓ hd he₁ he₂ 0 (hSfs 1) hS (hSfp 1) hper
    (hSfsym' 1) hsym (by simp only [prop, hSfret 1]; rw [hGS, Set.Icc.coe_one, one_mul])
    (fun τ hτ t ht ↦ hδSU t ht _ ((norm_add_smul_sub_sub_le hτ).trans_lt (by
      rw [norm_sub_rev]
      simpa [hGS, projIcc_div_mul hd ht] using (hclose 1 t ht).trans_le (min_le_right _ _))))
    (orbitTorusTwistSign_comp_zero_ne_zero (by simp only [prop, hSfret 1]; exact hGne 1)) hν₂ hμ₂
    hνμ₂ hν hμ hνμ h₂

/-- **The sign of an orbit torus twisted along the orbit.** For the sign character `χ` trivial on
the circle and nontrivial on the orbit, the twisted sign is `sgn det (1 + P)` when this is
nonzero: in the frame rotating by `e^(-π t i / d)` the loop becomes untwisted, with return map
`-P`. -/
private theorem torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero_orbit (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ContDiff ℝ ∞ S) (hper : Periodic S d)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) {χ : Λ →+ ZMod 2}
    (h₁₀ : χ (e (1, 0)) = 0) (h₀₁ : χ (e (0, 1)) ≠ 0)
    (hχ : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  have he₁' : (e (1, 0) : ℂ) = ((1 : ℕ) : ℂ) * ℓ := by rw [he₁, Nat.cast_one, one_mul]
  have he₂' : (e (0, 1) : ℂ) = ((0 : ℤ) : ℂ) * ℓ + ((1 : ℕ) : ℂ) * d * I := by
    rw [he₂]
    push_cast
    ring
  have hχe₁ : (χ.comp e.toAddMonoidHom) (1, 0) = 0 := h₁₀
  have hχe₂ : (χ.comp e.toAddMonoidHom) (0, 1) ≠ 0 := h₀₁
  set S₁ := unrotateLoop S (Real.pi / d)
  have hS₁ : ContDiff ℝ ∞ S₁ := contDiff_unrotateLoop hS _
  have hS₁per : Periodic S₁ d := periodic_unrotateLoop hper hd.ne'
  have hS₁sym : ∀ t v w, ⟪S₁ t v, w⟫ = ⟪v, S₁ t w⟫ := inner_unrotateLoop hsym _
  obtain ⟨ν₁, μ₁, hν₁, hμ₁, hνμ₁⟩ := exists_contMDiff_apply_im_eq_two_mul he₁ he₂ hS₁ hS₁per
  have hc (z : ℂ) := coeff_eq_of_two_mul_eq fun w ↦ (hνμ₁ z w).symm.trans
    (unrotateLoop_apply_im (ν := fun z : ℂ ↦ ν z) (μ := fun z : ℂ ↦ μ z) hνμ (Real.pi / d) z w)
  have hP := prop_eq_neg_prop_unrotateLoop hS.continuous hd.ne'
  have hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((prop S₁ d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0 := by
    have h := hχ
    rw [hP, orbitTorusTwistSign_def] at h
    simp only [hχe₁, hχe₂, ↓reduceIte, ne_eq, sign_eq_zero_iff] at h
    rwa [ContinuousLinearMap.toLinearMap_neg, map_neg, ← sub_eq_add_neg] at h
  -- In the rotating frame the twist along the orbit is undone.
  have hι : χ + ((1 : ℤ) * (1 : ℕ) : ℤ) •
      (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp e.symm.toAddMonoidHom = 0 := by
    have h₀₁' : χ (e (0, 1)) = 1 := by
      have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact key _ h₀₁
    exact AddMonoidHom.ext_of_addEquiv_prod_int e
      (by simp [h₁₀, prodIntAddMonoidHomEquiv_apply])
      (by simp [h₀₁', prodIntAddMonoidHomEquiv_apply, CharTwo.add_self_eq_zero])
  have h := torusTwistSign_eq_orbitTorusTwistSign_of_rotate A hν₁ hμ₁ hp hp_top hd.ne' (q := 1)
    (n := 1) 0 e he₁' he₂' 1 hν hμ (fun z ↦ ?_) (fun z ↦ ?_) hS₁.continuous hS.continuous hνμ₁ hνμ
    (χ := χ) (by
      rw [hι, pow_one]
      exact torusTwistSign_zero_eq_of_det_ne_zero A hp hp_top hℓ hd he₁ he₂ hS₁ hS₁per hS₁sym hν₁
        hμ₁ hνμ₁ hdet)
  · rwa [pow_one] at h
  · rw [(hc z).1]
    push_cast
    ring
  · rw [(hc z).2, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
    rw [Complex.exp_zero, mul_one]

/-- **The twisted signs of an orbit torus are the signs of its return map.** Let `ℂ ⧸ Λ` be the
orbit torus with periods `e (1, 0) = ℓ` and `e (0, 1) = d i`, and let its normal operator
`∂bar + ν + μ conj`, with smooth coefficients, be the orbit-torus operator of a smooth `d`-periodic
loop `S` of symmetric real-linear maps of `ℂ`: `S (Im z) w = 2 (ν z w + μ z conj w)`. Let `P` be
the matrix in the basis `(1, i)` of the return map `Ψ(d)` of the loop equation `w' = i S(t) w`.
For every sign character `χ` whose sign `TauCeti.orbitTorusTwistSign P (χ ∘ e)` prescribed by
the return map is nonzero, the determinant sign of the operator twisted by `χ` is that sign:
`+` for `χ` nontrivial on the circle, `sgn det (1 - P)` for the trivial character and
`sgn det (1 + P)` for the character nontrivial on the orbit only.

So when `P` has neither `1` nor `-1` as an eigenvalue, the label of the orbit torus is the one its
return map prescribes, for every loop and not only for the model loops of
`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`. -/
theorem torusTwistSign_eq_orbitTorusTwistSign (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ContDiff ℝ ∞ S) (hper : Periodic S d)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) {χ : Λ →+ ZMod 2}
    (hχ : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  have he₁' : (e (1, 0) : ℂ) = ((1 : ℕ) : ℂ) * ℓ := by rw [he₁, Nat.cast_one, one_mul]
  have he₂' : (e (0, 1) : ℂ) = ((0 : ℤ) : ℂ) * ℓ + ((1 : ℕ) : ℂ) * d * I := by
    rw [he₂]
    push_cast
    ring
  by_cases h₁₀ : χ (e (1, 0)) = 0
  swap
  · -- A character nontrivial on the circle: both signs are `+`.
    have h := torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero A hν hμ hp hp_top hℓ hd hsym
      (hS.of_le (by simp)) hper hνμ one_pos one_pos 0 e he₁' he₂' h₁₀
    rwa [pow_one] at h
  by_cases h₀₁ : χ (e (0, 1)) = 0
  · -- The trivial character.
    obtain rfl : χ = 0 := AddMonoidHom.ext_of_addEquiv_prod_int e (by simpa using h₁₀)
      (by simpa using h₀₁)
    refine torusTwistSign_zero_eq_of_det_ne_zero A hp hp_top hℓ hd he₁ he₂ hS hper hsym hν hμ hνμ ?_
    rwa [AddMonoidHom.zero_comp, orbitTorusTwistSign_zero, sign_ne_zero] at hχ
  exact torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero_orbit A hp hp_top hℓ hd he₁ he₂ hS
    hper hsym hν hμ hνμ h₁₀ h₀₁ hχ

open PowerSeries in
/-- **The local series of an orbit torus is the local zeta factor of its orbit.** Under the
hypotheses of `TauCeti.torusTwistSign_eq_orbitTorusTwistSign`, suppose that no iterate of the return
map `P` has the eigenvalue `1`. Then the local series `f = f_(σ, i)` of the orbit torus, with its
label read off the twisted determinant signs of its normal operator, `σ` the untwisted sign and `i`
the twist label of the four signs, satisfies
`t f' = f ∑_{k ≥ 1} sgn det (1 - P ^ k) t ^ k`: it is `1 - t` for a positive hyperbolic orbit,
`1 + t` for a negative hyperbolic one and `1 / (1 - t)` for an elliptic one. -/
theorem X_mul_derivative_torusWeightSeries_torusTwistSign [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hrank : Module.finrank ℤ Λ = 2) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ContDiff ℝ ∞ S) (hper : Periodic S d)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hP : ∀ k ≠ 0, (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ k).det ≠ 0) :
    X * d⁄dX (torusWeightSeries (decide (torusTwistSign A hν hμ hp hp_top 0 = 1))
        (twistLabel hrank (torusTwistSign A hν hμ hp hp_top))) =
      torusWeightSeries (decide (torusTwistSign A hν hμ hp hp_top 0 = 1))
          (twistLabel hrank (torusTwistSign A hν hμ hp hp_top)) *
        mk fun k ↦ if k = 0 then 0 else (SignType.sign (1 - LinearMap.toMatrix basisOneI basisOneI
          ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
            ℂ →ₗ[ℝ] ℂ) ^ k).det : ℤ) := by
  set P := LinearMap.toMatrix basisOneI basisOneI
    ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ)
  have hP₁ : (1 - P).det ≠ 0 := by simpa using hP 1 one_ne_zero
  have hP₂ : (1 + P).det ≠ 0 := by
    have h := hP 2 two_ne_zero
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) - P ^ 2 = (1 - P) * (1 + P) by noncomm_ring,
      det_mul] at h
    exact right_ne_zero_of_mul h
  -- All four twisted signs are the signs of the return map, read through the basis `e`.
  have hs : torusTwistSign A hν hμ hp hp_top =
      orbitTorusTwistSign P ∘ e.symm.addMonoidHomCongrLeft := funext fun χ ↦ by
    rw [Function.comp_apply, torusTwistSign_eq_orbitTorusTwistSign A hp hp_top hℓ hd he₁ he₂ hS
      hper hsym hν hμ hνμ ((forall_orbitTorusTwistSign_ne_zero_iff P).2 ⟨hP₁, hP₂⟩ _)]
    congr 1
  have hlabel : twistLabel hrank (torusTwistSign A hν hμ hp hp_top) =
      twistLabel (by simp) (orbitTorusTwistSign P) :=
    Fin.ext (by rw [val_twistLabel, val_twistLabel, hs, twistIndex_comp_addMonoidHomCongrLeft])
  have h₀ : torusTwistSign A hν hμ hp hp_top 0 = orbitTorusTwistSign P 0 := by
    rw [hs, Function.comp_apply, map_zero]
  have hdet : P.det = 1 := by
    rw [LinearMap.det_toMatrix]
    exact det_dysonSeriesLeft_eq_one hS.continuous hsym d
  rw [hlabel, h₀]
  exact X_mul_derivative_torusWeightSeries_orbitTorusTwistSign hdet hP

end Comparison

end TauCeti
