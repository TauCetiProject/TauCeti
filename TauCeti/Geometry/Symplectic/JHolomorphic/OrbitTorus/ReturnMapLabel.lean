/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ModelIndex
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.TwistSign
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Classification
import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Parity
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.ODE.DysonSeries.SymmetricLoop
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.LoopHomotopy
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.LoopInterpolation
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# The labels of orbit tori are read off their return maps

Let `γ` be a closed orbit of period `d > 0` of the suspension flow of an area-preserving surface
diffeomorphism, and `C = S¹ × γ` its orbit torus, the torus `ℂ ⧸ Λ` with periods `ℓ` and `d i`. In a
unitary trivialization of its normal line, the normal operator of `C` is `∂s + i ∂t + S(t)` for a
`d`-periodic loop `S` of symmetric real-linear maps of `ℂ`, which is the operator
`∂bar + ν + μ conj` on `ℂ ⧸ Λ` when `S(t) = 2 (ν + μ conj)` at the points of imaginary part `t`
(`TauCeti.orbitTorusOperator_comp_equivRealProdCLM_symm_apply`). In Taubes's count the torus carries
the label read off the determinant signs `TauCeti.torusTwistSign` of this operator twisted by the
sign characters `χ` of `Λ`. The return map `P`, the propagator of `w' = i S(t) w` at time `d`,
prescribes the signs `TauCeti.orbitTorusTwistSign P`: `+` for `χ` nontrivial on the circle, and
`sgn det (1 - P)` or `sgn det (1 + P)` for `χ` trivial on the circle, according as `χ` is trivial
on the orbit or not.

This file proves that the twisted signs of every orbit torus are the signs its return map
prescribes (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign`), with no hypothesis on the loop beyond
symmetry and smooth coefficients, degenerate loops included. Previously this was known where the
prescribed sign vanishes (`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`), for
characters nontrivial on the circle, for the model loops of
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Hyperbolic`, and along families of
nondegenerate loops starting at a loop where it holds
(`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous`).

**The proof.** Read in the basis `(1, i)`, the propagator of `S` over one period is a path of
symplectic `2 × 2` matrices from the identity (`TauCeti.exists_path_followsPropagator`). Let `χ` be
trivial on the circle and on the orbit, and `det (1 - P) ≠ 0`. The path has an integer
Conley–Zehnder index, which is also the index of a model loop `TauCeti.orbitTorusRotatingLoop`
(`TauCeti.exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq`), and the two paths are homotopic
through paths from the identity whose endpoints `Q` keep `det (1 - Q) ≠ 0`
(`TauCeti.GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq`). This homotopy is realized by a
continuous family of smooth loops with these endpoints as return maps
(`TauCeti.exists_continuous_loops_dysonSeriesLeft_eq_of_continuous`), whose propagators are so
close to the two given paths that its end loops are joined to `S` and to the model loop by loops
with constant return maps (`TauCeti.exists_loops_dysonSeriesLeft_eq_of_forall_isUnit`). Along all
three families the identification of the twisted sign of `χ` with the prescribed sign propagates,
and at the model loop it holds (`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`).
For `χ` trivial on the circle but not on the orbit, and `det (1 + P) ≠ 0`, the same argument runs
for the loop read in the frame rotating by `e^(π i t / d)`, whose return map is `-P`, and the
identification is rotated back (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_rotate`).

The finite covers of the orbit torus, whose return maps are the powers `P ^ n`, are not treated
here.

## Main results

* `TauCeti.exists_path_followsPropagator`: the propagator of a symmetric loop is followed by a path
  of symplectic matrices from the identity.
* `TauCeti.torusTwistSign_eq_orbitTorusTwistSign`: every twisted sign of an orbit torus is the
  sign prescribed by its return map.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate Function Matrix Set
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

namespace TauCeti

/-! ### Paths of symplectic matrices following a propagator -/

section Path

/-- The matrix, indexed by `Fin 1 ⊕ Fin 1`, of a real-linear map of `ℂ` in the basis `(1, i)`. -/
private def finSumMatrixₗ : (ℂ →L[ℝ] ℂ) →ₗ[ℝ] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (reindexLinearEquiv ℝ ℝ finSumFinEquiv.symm finSumFinEquiv.symm).toLinearMap ∘ₗ
    (LinearMap.toMatrix basisOneI basisOneI).toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ

private theorem reindex_finSumMatrixₗ (f : ℂ →L[ℝ] ℂ) :
    reindex finSumFinEquiv finSumFinEquiv (finSumMatrixₗ f) =
      LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ) := by
  simp [finSumMatrixₗ]

private theorem det_finSumMatrixₗ (f : ℂ →L[ℝ] ℂ) : (finSumMatrixₗ f).det = f.det := by
  rw [← det_reindex_self finSumFinEquiv, reindex_finSumMatrixₗ, LinearMap.det_toMatrix]

/-- A real-linear map of `ℂ` of determinant one as a symplectic `2 × 2` matrix, in the basis
`(1, i)`. -/
private def toGLSymplectic (f : ℂ →L[ℝ] ℂ) (hf : f.det = 1) : GLSymplectic (Fin 1) ℝ :=
  ⟨⟨finSumMatrixₗ f, adjugate (finSumMatrixₗ f),
    by rw [mul_adjugate, det_finSumMatrixₗ, hf, one_smul],
    by rw [adjugate_mul, det_finSumMatrixₗ, hf, one_smul]⟩,
    by rw [GLSymplectic.mem_iff_mem_symplecticGroup, mem_symplecticGroup_iff_det_eq_one]
       exact (det_finSumMatrixₗ f).trans hf⟩

private theorem coe_toGLSymplectic (f : ℂ →L[ℝ] ℂ) (hf : f.det = 1) :
    ((toGLSymplectic f hf : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      finSumMatrixₗ f :=
  (rfl)

/-- **Every symmetric loop has a path of symplectic matrices following its propagator.** For a
continuous path `S` of symmetric real-linear maps of `ℂ` and every `d`, the propagator `Ψ` of
`w' = i S(t) w` has determinant one, and its matrices in the basis `(1, i)` at the times `t d`,
`t ∈ [0, 1]`, form a path of symplectic matrices from the identity. -/
theorem exists_path_followsPropagator {S : ℝ → ℂ →L[ℝ] ℂ} (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (d : ℝ) :
    ∃ (B : GLSymplectic (Fin 1) ℝ) (γ : Path 1 B), FollowsPropagator S d γ := by
  have hdet := det_dysonSeriesLeft_eq_one hS hsym
  have hM : Continuous fun t : unitInterval ↦ finSumMatrixₗ
      (dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d)) :=
    finSumMatrixₗ.continuous_of_finiteDimensional.comp
      ((continuous_dysonSeriesLeft (continuous_const.clm_comp hS)).comp
        (continuous_subtypeVal.mul continuous_const))
  let f : unitInterval → GLSymplectic (Fin 1) ℝ := fun t ↦ toGLSymplectic _ (hdet (t * d))
  have hf : Continuous f :=
    Continuous.subtype_mk (Units.continuous_iff.2 ⟨hM, hM.matrix_adjugate⟩) _
  refine ⟨f 1, { toFun := f, continuous_toFun := hf, source' := ?_, target' := rfl },
    followsPropagator_iff.2 fun t ↦ ?_⟩
  · refine Subtype.ext (Units.ext ?_)
    simp only [f, coe_toGLSymplectic, Set.Icc.coe_zero, zero_mul, dysonSeriesLeft_zero]
    simp [finSumMatrixₗ]
  · simp only [Path.coe_mk_mk, f, coe_toGLSymplectic]
    exact reindex_finSumMatrixₗ _

/-- The real-linear map of `ℂ` whose matrix in the basis `(1, i)` is a given matrix indexed by
`Fin 1 ⊕ Fin 1`. -/
private def ofFinSumMatrixₗ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ →ₗ[ℝ] (ℂ →L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    (Matrix.toLin basisOneI basisOneI).toLinearMap ∘ₗ
      (reindexLinearEquiv ℝ ℝ finSumFinEquiv finSumFinEquiv).toLinearMap

private theorem toMatrix_ofFinSumMatrixₗ (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    LinearMap.toMatrix basisOneI basisOneI (ofFinSumMatrixₗ M : ℂ →ₗ[ℝ] ℂ) =
      reindex finSumFinEquiv finSumFinEquiv M := by
  simp [ofFinSumMatrixₗ]

private theorem ofFinSumMatrixₗ_eq_of_reindex_eq {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    {f : ℂ →L[ℝ] ℂ}
    (h : reindex finSumFinEquiv finSumFinEquiv M = LinearMap.toMatrix basisOneI basisOneI
      (f : ℂ →ₗ[ℝ] ℂ)) :
    ofFinSumMatrixₗ M = f :=
  ContinuousLinearMap.coe_injective
    ((LinearMap.toMatrix basisOneI basisOneI).injective ((toMatrix_ofFinSumMatrixₗ M).trans h))

private theorem det_ofFinSumMatrixₗ (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    (ofFinSumMatrixₗ M).det = M.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, toMatrix_ofFinSumMatrixₗ,
    det_reindex_self]

end Path

/-! ### Coefficients of loops on the orbit torus -/

section Coefficients

variable {Λ : AddSubgroup ℂ} {ℓ d : ℝ} {e : ℤ × ℤ ≃+ Λ}

/-- On the orbit torus with periods `ℓ` and `d i`, the imaginary parts of the periods are integer
multiples of `d`. -/
private theorem exists_im_eq_intCast_mul (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) (g : Λ) : ∃ n : ℤ, (g : ℂ).im = n * d := by
  obtain ⟨⟨m, n⟩, rfl⟩ := e.surjective g
  have hp : ((m, n) : ℤ × ℤ) = m • (1, 0) + n • (0, 1) := by ext <;> simp
  refine ⟨n, ?_⟩
  rw [hp, map_add, map_zsmul, map_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
    AddSubgroup.coe_zsmul, he₁, he₂]
  simp

/-- The coefficients `a`, `b` of a real-linear map `w ↦ 2 (a w + b conj w)` of `ℂ` are determined
by the map. -/
private theorem eq_and_eq_of_two_mul_add_mul_conj {a b a' b' : ℂ}
    (h : ∀ w : ℂ, 2 * (a * w + b * conj w) = 2 * (a' * w + b' * conj w)) : a = a' ∧ b = b' := by
  have h' : wirtingerPartsCLM (2 * a) (2 * b) = wirtingerPartsCLM (2 * a') (2 * b') :=
    ContinuousLinearMap.ext fun w ↦ by
      simp only [wirtingerPartsCLM_apply, smul_eq_mul]
      linear_combination h w
  obtain ⟨h₁, h₂⟩ := wirtingerPartsCLM_inj.1 h'
  exact ⟨mul_left_cancel₀ two_ne_zero h₁, mul_left_cancel₀ two_ne_zero h₂⟩

/-- The coefficients `ν`, `μ` on the torus of a loop `S(t) = 2 (ν + μ conj)` are determined by the
loop. -/
private theorem coeff_eq_of_apply_eq {S : ℝ → ℂ →L[ℝ] ℂ} {ν μ ν' μ' : ℂ ⧸ Λ → ℂ}
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hνμ' : ∀ (z : ℂ) w, S z.im w = 2 * (ν' z * w + μ' z * conj w)) : ν = ν' ∧ μ = μ' := by
  have h (z : ℂ) := eq_and_eq_of_two_mul_add_mul_conj fun w ↦ (hνμ z w).symm.trans (hνμ' z w)
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  exacts [(h z).1, (h z).2]

/-- **Smooth periodic loops have smooth coefficients on the orbit torus.** On the orbit torus with
periods `ℓ` and `d i`, a smooth `d`-periodic loop `S` of real-linear maps of `ℂ` is
`S(t) = 2 (ν + μ conj)` at the points of imaginary part `t`, for smooth `ν μ : ℂ ⧸ Λ → ℂ`. -/
private theorem exists_coeff [DiscreteTopology Λ] (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ContDiff ℝ ∞ S)
    (hper : Periodic S d) :
    ∃ ν μ : ℂ ⧸ Λ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ ∧
      ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w) := by
  have hper' (g : Λ) (z : ℂ) : S (z + Λ.subtype g).im = S z.im := by
    obtain ⟨n, hn⟩ := exists_im_eq_intCast_mul he₁ he₂ g
    rw [AddSubgroup.coe_subtype, add_im, hn]
    exact hper.int_mul n z.im
  -- The coefficients on `ℂ`: `S(t) = 2 (ν + μ conj)` with `ν = (S(t) 1 - i S(t) i) / 4` and
  -- `μ = (S(t) 1 + i S(t) i) / 4`.
  have hSc : ContDiff ℝ ∞ fun z : ℂ ↦ S z.im := hS.comp Complex.imCLM.contDiff
  have hmem (c : ℂ) : (fun z : ℂ ↦ (S z.im 1 + c * S z.im I) / 4) ∈
      signTwisted ℝ Λ.subtype (0 : Λ →+ ZMod 2) :=
    mem_signTwisted_zero.2 fun g z ↦ by simp only [hper' g z]
  have hsmooth (c : ℂ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (signTwistedZeroEquivQuotientFun ℝ Λ ⟨_, hmem c⟩) := by
    refine (Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ∞) (by simp) _).2 ?_
    have h : signTwistedZeroEquivQuotientFun ℝ Λ ⟨_, hmem c⟩ ∘ ((↑) : ℂ → ℂ ⧸ Λ) =
        fun z : ℂ ↦ (S z.im 1 + c * S z.im I) / 4 :=
      funext (signTwistedZeroEquivQuotientFun_apply_mk _)
    rw [h]
    exact contMDiff_iff_contDiff.2 (((hSc.clm_apply contDiff_const).add
      (contDiff_const.mul (hSc.clm_apply contDiff_const))).div_const 4)
  refine ⟨_, _, hsmooth (-I), hsmooth I, fun z w ↦ ?_⟩
  simp only [signTwistedZeroEquivQuotientFun_apply_mk]
  have hw : S z.im w = w.re * S z.im 1 + w.im * S z.im I := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [show (w.re : ℂ) + w.im * I = w.re • (1 : ℂ) + w.im • I by simp [Complex.real_smul],
      map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [hw]
  conv_rhs => rw [← Complex.re_add_im w]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  linear_combination (w.im * S z.im I) * I_sq

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The twisted signs of the torus depend on the loop `S(t) = 2 (ν + μ conj)` only. -/
private theorem torusTwistSign_congr_loop {S : ℝ → ℂ →L[ℝ] ℂ} {ν μ ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hνμ' : ∀ (z : ℂ) w, S z.im w = 2 * (ν' z * w + μ' z * conj w)) (hp : 1 < p)
    (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ = torusTwistSign A hν' hμ' hp hp_top χ := by
  obtain ⟨rfl, rfl⟩ := coeff_eq_of_apply_eq hνμ hνμ'
  rfl

/-- **Propagation along a family of loops with nondegenerate return maps.** On the orbit torus with
periods `ℓ` and `d i`, let `x ↦ S x` be a continuous family, over a preconnected space, of smooth
`d`-periodic symmetric loops whose return maps `P_x` all have `det (1 - P_x) ≠ 0`, and let `χ` be
trivial on the orbit `e (0, 1)`. If the twisted sign of `χ` at `S x₀` is the sign prescribed by
`P_(x₀)`, then the twisted sign of `χ` at `S x₁` is the sign prescribed by `P_(x₁)`. -/
private theorem torusTwistSign_eq_orbitTorusTwistSign_of_family {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {S : X → ℝ → ℂ →L[ℝ] ℂ} (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    (hcont : Continuous (uncurry S)) (hS : ∀ x, ContDiff ℝ ∞ (S x))
    (hper : ∀ x, Periodic (S x) d) (hsym : ∀ x t v w, ⟪S x t v, w⟫ = ⟪v, S x t w⟫)
    (hdet : ∀ x, (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)).det ≠ 0)
    {χ : Λ →+ ZMod 2} (hχ : χ (e (0, 1)) = 0) {x₀ x₁ : X} {ν₀ μ₀ ν₁ μ₁ : ℂ ⧸ Λ → ℂ}
    (hν₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₀) (hμ₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₀)
    (hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₁) (hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₁)
    (hνμ₀ : ∀ (z : ℂ) w, S x₀ z.im w = 2 * (ν₀ z * w + μ₀ z * conj w))
    (hνμ₁ : ∀ (z : ℂ) w, S x₁ z.im w = 2 * (ν₁ z * w + μ₁ z * conj w))
    (h₀ : torusTwistSign A hν₀ hμ₀ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x₀ t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom)) :
    torusTwistSign A hν₁ hμ₁ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x₁ t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  choose ν μ hν hμ hνμ using fun x ↦ exists_coeff he₁ he₂ (hS x) (hper x)
  have he₁' : (e (1, 0) : ℂ) = ((1 : ℕ) : ℂ) * ℓ := by rw [he₁]; simp
  have he₂' : (e (0, 1) : ℂ) = ((0 : ℤ) : ℂ) * ℓ + ((1 : ℕ) : ℂ) * d * I := by rw [he₂]; simp
  -- Every prescribed sign along the family is nonzero: `χ` is trivial on the orbit.
  have hne (x : X) (_ : x ∈ univ) : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ 1) (χ.comp e.toAddMonoidHom) ≠ 0 := by
    rw [pow_one, orbitTorusTwistSign_def]
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply, hχ,
      ite_true]
    split_ifs
    · exact sign_ne_zero.2 (hdet x)
    · decide
  have key := torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous A hν hμ hp
    hp_top hℓ hd hsym (fun x ↦ contDiff_infty.1 (hS x) 1) hper hνμ hcont one_pos one_pos 0 e he₁'
    he₂' χ isPreconnected_univ hne (mem_univ x₀) (mem_univ x₁)
    (by rw [pow_one, ← torusTwistSign_congr_loop A hν₀ hμ₀ _ _ hνμ₀ (hνμ x₀)]; exact h₀)
  rw [pow_one] at key
  rw [torusTwistSign_congr_loop A hν₁ hμ₁ _ _ hνμ₁ (hνμ x₁)]
  exact key

end Coefficients

/-! ### Characters trivial along the orbit -/

section Untwisted

/-- **A symmetric loop read in a rotating frame.** For a continuous loop `S` of symmetric
real-linear maps of `ℂ` and `θ ∈ ℝ`, the loop `S'(t) v = e^(θ t i) S(t) (e^(-θ t i) v) + θ v`, which
is `S` read in the frame rotating by `e^(θ t i)`, is again a loop of symmetric maps, and
its propagator is the propagator of `S` followed by the rotation by `e^(θ t i)`
(`TauCeti.dysonSeriesLeft_apply_of_rotate`). -/
private theorem exists_rotate_loop {S : ℝ → ℂ →L[ℝ] ℂ} (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (θ : ℝ) :
    ∃ S' : ℝ → ℂ →L[ℝ] ℂ, (∀ t v w, ⟪S' t v, w⟫ = ⟪v, S' t w⟫) ∧
      (∀ (t : ℝ) v, S' t v = cexp (θ * t * I) * S t (cexp (-(θ * t * I)) * v) + θ * v) ∧
      ∀ (t : ℝ) v, dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' s) t v =
        cexp (θ * t * I) *
          dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) t v := by
  have hu : Continuous fun t : ℝ ↦ cexp (θ * t * I) := by fun_prop
  have hu' : Continuous fun t : ℝ ↦ cexp (-(θ * t * I)) := by fun_prop
  have hS'c : Continuous fun t : ℝ ↦ (cexp (θ * t * I) • ContinuousLinearMap.id ℝ ℂ) ∘L S t ∘L
      (cexp (-(θ * t * I)) • ContinuousLinearMap.id ℝ ℂ) + θ • ContinuousLinearMap.id ℝ ℂ :=
    ((hu.smul continuous_const).clm_comp (hS.clm_comp (hu'.smul continuous_const))).add
      continuous_const
  have hS' (t : ℝ) (v : ℂ) : ((cexp (θ * t * I) • ContinuousLinearMap.id ℝ ℂ) ∘L S t ∘L
      (cexp (-(θ * t * I)) • ContinuousLinearMap.id ℝ ℂ) + θ • ContinuousLinearMap.id ℝ ℂ) v =
      cexp (θ * t * I) * S t (cexp (-(θ * t * I)) * v) + θ * v := by
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_id', Pi.add_apply, Pi.smul_apply, id_eq, smul_eq_mul,
      Complex.real_smul]
  -- Multiplication by `e^(θ t i)` is orthogonal, with inverse multiplication by `e^(-θ t i)`.
  have hc (t : ℝ) : conj (cexp (θ * t * I)) = cexp (-(θ * t * I)) := by
    rw [← Complex.exp_conj, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I, mul_neg]
  have hmul (t : ℝ) (x y : ℂ) : ⟪cexp (θ * t * I) * x, y⟫ = ⟪x, cexp (-(θ * t * I)) * y⟫ := by
    simp only [Complex.inner, map_mul, hc]
    ring_nf
  have hmul' (t : ℝ) (x y : ℂ) : ⟪cexp (-(θ * t * I)) * x, y⟫ = ⟪x, cexp (θ * t * I) * y⟫ := by
    simp only [Complex.inner, map_mul, ← hc, conj_conj]
    ring_nf
  have hinv (t : ℝ) (v : ℂ) : cexp (-(θ * t * I)) * (cexp (θ * t * I) * v) = v := by
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  refine ⟨_, fun t v w ↦ ?_, hS', fun t v ↦ dysonSeriesLeft_apply_of_rotate
    (continuous_const.clm_comp hS) (continuous_const.clm_comp hS'c) (fun s v ↦ ?_) t v⟩
  · rw [hS', hS', inner_add_left, inner_add_right, hmul, hsym, hmul']
    congr 1
    simp only [Complex.inner, map_mul, conj_ofReal]
    ring_nf
  · simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hS', hinv]
    ring

variable {Λ : AddSubgroup ℂ} {ℓ d : ℝ} {e : ℤ × ℤ ≃+ Λ}

/-- A loop with smooth coefficients on the orbit torus is smooth and `d`-periodic. -/
private theorem contDiff_and_periodic_of_coeff [DiscreteTopology Λ] (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) :
    ContDiff ℝ ∞ S ∧ Periodic S d := by
  have hS : S = fun t : ℝ ↦ (2 * ν (((t : ℂ) * I : ℂ) : ℂ ⧸ Λ)) • ContinuousLinearMap.id ℝ ℂ +
      (2 * μ (((t : ℂ) * I : ℂ) : ℂ ⧸ Λ)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    refine funext fun t ↦ ContinuousLinearMap.ext fun w ↦ ?_
    have h := hνμ (t * I) w
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h
    rw [h]
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_id',
      ContinuousLinearEquiv.coe_coe, Pi.add_apply, Pi.smul_apply, id_eq, Complex.conjCLE_apply,
      smul_eq_mul]
    ring
  have hc (f : ℂ ⧸ Λ → ℂ) (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
      ContDiff ℝ ∞ fun t : ℝ ↦ 2 * f (((t : ℂ) * I : ℂ) : ℂ ⧸ Λ) := by
    have h := contMDiff_iff_contDiff.1
      ((Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ∞) (by simp) f).1 hf)
    exact contDiff_const.mul (h.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hper (f : ℂ ⧸ Λ → ℂ) (t : ℝ) : f ((((t + d : ℝ) : ℂ) * I : ℂ) : ℂ ⧸ Λ) =
      f (((t : ℂ) * I : ℂ) : ℂ ⧸ Λ) := by
    have h : (((t + d : ℝ) : ℂ) * I : ℂ) = (t : ℂ) * I + ((e (0, 1) : Λ) : ℂ) := by
      rw [he₂]
      push_cast
      ring
    rw [h, QuotientAddGroup.mk_add_of_mem _ (e (0, 1)).property]
  refine ⟨hS ▸ ((hc ν hν).smul contDiff_const).add ((hc μ hμ).smul contDiff_const),
    fun t ↦ ?_⟩
  rw [hS]
  simp only [hper]

/-- **A homotopy to a model loop.** The propagator path of a symmetric loop `S` whose return map
`P` has `det (1 - P) ≠ 0` is homotopic, through paths from `1` of determinant-one maps whose
endpoints `Q` keep `det (1 - Q) ≠ 0`, to the propagator path of a model loop
`TauCeti.orbitTorusRotatingLoop k a b d` of the same Conley–Zehnder index. -/
private theorem exists_orbitTorusRotatingLoop_homotopy (hd : 0 < d) {S : ℝ → ℂ →L[ℝ] ℂ}
    (hS : Continuous S) (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    (hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)).det ≠ 0) :
    ∃ (a b : ℝ) (k : ℤ) (G : unitInterval × unitInterval → ℂ →L[ℝ] ℂ), Continuous G ∧
      (∀ q, (G q).det = 1) ∧ (∀ s, G (s, 0) = 1) ∧
      (∀ t : unitInterval, G (0, t) =
        dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d)) ∧
      (∀ t : unitInterval, G (1, t) = dysonSeriesLeft
        (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L orbitTorusRotatingLoop k a b d s) (t * d)) ∧
      ∀ s, (1 - LinearMap.toMatrix basisOneI basisOneI ((G (s, 1) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠
        0 := by
  obtain ⟨B, γ, hγ⟩ := exists_path_followsPropagator hS hsym d
  have hγ₁ := followsPropagator_iff.1 hγ 1
  rw [γ.target, Set.Icc.coe_one, one_mul] at hγ₁
  have hB : (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det ≠
      0 := by
    rwa [← det_one_sub_reindex finSumFinEquiv, hγ₁]
  obtain ⟨m, hm, -⟩ := GLSymplectic.exists_int_conleyZehnderIndex_eq_of_one γ hB
  obtain ⟨a, b, k, B', γ', hγ', hB', hCZ⟩ :=
    exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq hd m
  obtain ⟨F, hF₀, hF₁, hFs₀, hFs₁⟩ :=
    GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq γ γ' hB hB' (hm.trans hCZ.symm)
  -- The homotopy read as maps of `ℂ` in the basis `(1, i)`.
  refine ⟨a, b, k, fun q ↦ ofFinSumMatrixₗ
      ((F q : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
    ofFinSumMatrixₗ.continuous_of_finiteDimensional.comp
      (Units.continuous_val.comp (continuous_subtypeVal.comp F.continuous)), fun q ↦ ?_,
    fun s ↦ ofFinSumMatrixₗ_eq_of_reindex_eq (by rw [hFs₀]; simp),
    fun t ↦ ofFinSumMatrixₗ_eq_of_reindex_eq (by rw [hF₀]; exact followsPropagator_iff.1 hγ t),
    fun t ↦ ofFinSumMatrixₗ_eq_of_reindex_eq (by rw [hF₁]; exact followsPropagator_iff.1 hγ' t),
    fun s ↦ by rw [toMatrix_ofFinSumMatrixₗ, det_one_sub_reindex]; exact hFs₁ s⟩
  rw [det_ofFinSumMatrixₗ]
  exact mem_symplecticGroup_iff_det_eq_one.1
    (GLSymplectic.mem_iff_mem_symplecticGroup.1 (F q).property)

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Joining two loops with the same return map.** On the orbit torus with periods `ℓ` and `d i`,
let `S₀` and `S₁` be smooth `d`-periodic symmetric loops with the same return map `P`, with
`det (1 - P) ≠ 0`, whose propagators are uniformly close on `[0, d]`. For a sign character `χ`
trivial on the orbit `e (0, 1)`, the twisted sign of `χ` at `S₀` is the sign prescribed by `P`
exactly when it is at `S₁`: the two loops are joined by loops with return map `P`
(`TauCeti.exists_loops_dysonSeriesLeft_eq_of_forall_isUnit`). -/
private theorem torusTwistSign_eq_orbitTorusTwistSign_iff_of_dist_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) {S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ} (hS₀ : ContDiff ℝ ∞ S₀)
    (hS₁ : ContDiff ℝ ∞ S₁) (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫) (hsym₁ : ∀ t v w, ⟪S₁ t v, w⟫ = ⟪v, S₁ t w⟫)
    (hret : dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₁ t) d =
      dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ t) d)
    (hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)).det ≠ 0)
    {δ : ℝ} (hδ : ∀ t ∈ Icc 0 d, ∀ A : ℂ →L[ℝ] ℂ,
      ‖A - dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ s) t‖ < δ → IsUnit A)
    (hclose : ∀ t ∈ Icc 0 d, ‖dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₁ s) t -
      dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ s) t‖ < δ)
    {χ : Λ →+ ZMod 2} (hχ : χ (e (0, 1)) = 0) {ν₀ μ₀ ν₁ μ₁ : ℂ ⧸ Λ → ℂ}
    (hν₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₀) (hμ₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₀)
    (hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₁) (hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₁)
    (hνμ₀ : ∀ (z : ℂ) w, S₀ z.im w = 2 * (ν₀ z * w + μ₀ z * conj w))
    (hνμ₁ : ∀ (z : ℂ) w, S₁ z.im w = 2 * (ν₁ z * w + μ₁ z * conj w)) :
    torusTwistSign A hν₀ hμ₀ hp hp_top χ =
        orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
          ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ t) d : ℂ →L[ℝ] ℂ) :
            ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ↔
      torusTwistSign A hν₁ hμ₁ hp hp_top χ =
        orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
          ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₁ t) d : ℂ →L[ℝ] ℂ) :
            ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  have : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨J, hJc, hJ₀, hJ₁, hJ⟩ := exists_loops_dysonSeriesLeft_eq_of_forall_isUnit hS₀ hS₁
    hd.le hper₀ hper₁ hsym₀ hsym₁ hret
    (fun τ hτ t ht ↦ hδ t ht _ (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt (hclose t ht)))
  have hJS (τ : unitInterval) := (hJ τ).1
  have hJper (τ : unitInterval) := (hJ τ).2.1
  have hJsym (τ : unitInterval) := (hJ τ).2.2.1
  have hJdet (τ : unitInterval) : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L J τ t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)).det ≠ 0 := by
    rw [(hJ τ).2.2.2]
    exact hdet
  constructor <;> intro h
  · have h' := torusTwistSign_eq_orbitTorusTwistSign_of_family A hp hp_top hℓ hd he₁ he₂ hJc hJS
      hJper hJsym hJdet hχ (x₀ := 0) (x₁ := 1) hν₀ hμ₀ hν₁ hμ₁ (by rw [hJ₀]; exact hνμ₀)
      (by rw [hJ₁]; exact hνμ₁) (by rw [hJ₀]; exact h)
    rwa [hJ₁] at h'
  · have h' := torusTwistSign_eq_orbitTorusTwistSign_of_family A hp hp_top hℓ hd he₁ he₂ hJc hJS
      hJper hJsym hJdet hχ (x₀ := 1) (x₁ := 0) hν₁ hμ₁ hν₀ hμ₀ (by rw [hJ₁]; exact hνμ₁)
      (by rw [hJ₀]; exact hνμ₀) (by rw [hJ₁]; exact h)
    rwa [hJ₀] at h'

/-- At the model loop `TauCeti.orbitTorusRotatingLoop k a b d`, with any smooth coefficients, every
twisted sign is the sign prescribed by its return map
(`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`). -/
private theorem torusTwistSign_eq_orbitTorusTwistSign_of_orbitTorusRotatingLoop (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) (k : ℤ) (a b : ℝ) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, orbitTorusRotatingLoop k a b d z.im w = 2 * (ν z * w + μ z * conj w))
    (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L
          orbitTorusRotatingLoop k a b d t) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
        (χ.comp e.toAddMonoidHom) := by
  have hcoeff (z : ℂ) := eq_and_eq_of_two_mul_add_mul_conj fun w ↦
    (hνμ z w).symm.trans (orbitTorusRotatingLoop_apply k a b d z.im w)
  obtain rfl : ν = fun _ ↦ ((a + k * Real.pi / (2 * d) : ℝ) : ℂ) := funext fun x ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hcoeff z).1
  exact torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign A k hp hp_top hℓ hd he₁ he₂ hμ
    (fun z ↦ (hcoeff z).2) (fun t w ↦ orbitTorusRotatingLoop_apply k a b d t w) χ

/-- **The twisted signs of an orbit torus with `det (1 - P) ≠ 0`, trivial along the orbit.** On the
orbit torus with periods `ℓ` and `d i`, let `S(t) = 2 (ν + μ conj)` be a symmetric loop with smooth
coefficients whose return map `P` has `det (1 - P) ≠ 0`. For every sign character `χ` trivial on
the orbit `e (0, 1)`, the twisted sign of `χ` is the sign prescribed by `P`.

The propagator path of `S` is homotopic, through paths whose endpoints keep `det (1 - ·) ≠ 0`, to
the propagator path of a model loop of the same Conley–Zehnder index. That homotopy is realized by
a continuous family of smooth loops, whose ends are joined to `S` and to the model loop by
families of loops with constant return maps; along all three families the twisted sign of `χ` and
the prescribed sign propagate, and at the model loop they agree. -/
private theorem torusTwistSign_eq_orbitTorusTwistSign_of_det_one_sub_ne_zero (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) {S : ℝ → ℂ →L[ℝ] ℂ} (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)).det ≠ 0)
    {χ : Λ →+ ZMod 2} (hχ : χ (e (0, 1)) = 0) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  have : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨hS, hper⟩ := contDiff_and_periodic_of_coeff he₂ hν hμ hνμ
  -- A homotopy `G` from the propagator path of `S` to that of a model loop `M`.
  obtain ⟨a, b, k, G, hG, hGdet, hG₀, hGS, hGM, hdetG⟩ :=
    exists_orbitTorusRotatingLoop_homotopy hd hS.continuous hsym hdet
  have hMc := contDiff_orbitTorusRotatingLoop k a b d
  have hMper := periodic_orbitTorusRotatingLoop k a b d
  -- Loops `L s` realizing `G`, with propagators close to the paths of `S` and `M`.
  have hδ (T : ℝ → ℂ →L[ℝ] ℂ) (hT : Continuous T) : ∃ δ > 0,
      ∀ x ∈ dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L T s) '' Icc 0 d,
        ∀ y, ‖y - x‖ < δ → IsUnit y := by
    have hM : Continuous fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L T s :=
      continuous_const.clm_comp hT
    exact (isCompact_Icc.image (continuous_dysonSeriesLeft hM)).exists_pos_forall_isUnit
      (by rintro _ ⟨t, -, rfl⟩; exact isUnit_dysonSeriesLeft hM t)
  obtain ⟨δS, hδS, hδS'⟩ := hδ S hS.continuous
  obtain ⟨δM, hδM, hδM'⟩ := hδ _ hMc.continuous
  obtain ⟨L, hLc, hL, hLper, hLsym, hLret, hLclose⟩ :=
    exists_continuous_loops_dysonSeriesLeft_eq_of_continuous hG hGdet hG₀ hd (lt_min hδS hδM)
  have hproj {t : ℝ} (ht : t ∈ Icc 0 d) :
      ((projIcc 0 1 zero_le_one (t / d) : unitInterval) : ℝ) * d = t := by
    rw [projIcc_of_mem _ ⟨div_nonneg ht.1 hd.le, (div_le_one hd).2 ht.2⟩, div_mul_cancel₀ _ hd.ne']
  obtain ⟨νM, μM, hνM, hμM, hνμM⟩ := exists_coeff he₁ he₂ hMc hMper
  obtain ⟨ν₀, μ₀, hν₀, hμ₀, hνμ₀⟩ := exists_coeff he₁ he₂ (hL 0) (hLper 0)
  obtain ⟨ν₁, μ₁, hν₁, hμ₁, hνμ₁⟩ := exists_coeff he₁ he₂ (hL 1) (hLper 1)
  -- From the model loop to `L 1`, along `L` to `L 0`, and from `L 0` to `S`.
  have h₁ := (torusTwistSign_eq_orbitTorusTwistSign_iff_of_dist_lt A hp hp_top hℓ hd he₁ he₂ hMc
    (hL 1) hMper (hLper 1) (inner_orbitTorusRotatingLoop k a b d) (fun t v w ↦ hLsym 1 t v w)
    (by rw [hLret 1, hGM 1, Set.Icc.coe_one, one_mul])
    (by have h := hdetG 1; rwa [hGM 1, Set.Icc.coe_one, one_mul] at h)
    (fun t ht ↦ hδM' _ (mem_image_of_mem _ ht))
    (fun t ht ↦ by
      have h := hLclose 1 t ht
      rw [hGM, hproj ht] at h
      exact h.trans_le (min_le_right _ _)) hχ hνM hμM hν₁ hμ₁ hνμM hνμ₁).1
    (torusTwistSign_eq_orbitTorusTwistSign_of_orbitTorusRotatingLoop A hp hp_top hℓ hd he₁ he₂ k a
      b hνM hμM hνμM χ)
  have h₂ := torusTwistSign_eq_orbitTorusTwistSign_of_family A hp hp_top hℓ hd he₁ he₂ hLc hL
    hLper (fun s t v w ↦ hLsym s t v w) (fun s ↦ by rw [hLret s]; exact hdetG s) hχ (x₀ := 1)
    (x₁ := 0) hν₁ hμ₁ hν₀ hμ₀ hνμ₁ hνμ₀ h₁
  exact (torusTwistSign_eq_orbitTorusTwistSign_iff_of_dist_lt A hp hp_top hℓ hd he₁ he₂ hS (hL 0)
    hper (hLper 0) hsym (fun t v w ↦ hLsym 0 t v w)
    (by rw [hLret 0, hGS 1, Set.Icc.coe_one, one_mul]) hdet
    (fun t ht ↦ hδS' _ (mem_image_of_mem _ ht))
    (fun t ht ↦ by
      have h := hLclose 0 t ht
      rw [hGS, hproj ht] at h
      exact h.trans_le (min_le_left _ _)) hχ hν hμ hν₀ hμ₀ hνμ hνμ₀).2 h₂

omit [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **A loop in the frame rotating by half a turn along the orbit.** On the orbit torus with
periods `ℓ` and `d i`, a symmetric loop `S(t) = 2 (ν + μ conj)` with smooth coefficients, read in
the frame rotating by `e^(π i t / d)`, is a symmetric loop `S'(t) = 2 (ν' + μ' conj)` with smooth
coefficients `ν' = ν + π / (2 d)` and `μ'`, where `μ = μ' e^(-2π i Im z / d)`, and with return map
`-P` for the return map `P` of `S`. -/
private theorem exists_rotate_half (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    (hd : 0 < d) {S : ℝ → ℂ →L[ℝ] ℂ} (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) :
    ∃ (S' : ℝ → ℂ →L[ℝ] ℂ) (μ' : ℂ ⧸ Λ → ℂ), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ' ∧
      (∀ t v w, ⟪S' t v, w⟫ = ⟪v, S' t w⟫) ∧
      (∀ (z : ℂ) w, S' z.im w = 2 * ((ν z + ((Real.pi / (2 * d) : ℝ) : ℂ)) * w + μ' z * conj w)) ∧
      (∀ z : ℂ, μ z = μ' z * cexp (2 * ((-1 : ℤ) : ℂ) * Real.pi * I * z.im / d)) ∧
      dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' t) d =
        -dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d := by
  have hd' : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  -- The phase `e^(2π i Im z / d)` on the torus.
  have hφ (g : Λ) : cexp (2 * Real.pi * I * ((d⁻¹ • Complex.imCLM : ℂ →L[ℝ] ℝ) g : ℂ)) = 1 := by
    obtain ⟨n, hn⟩ := exists_im_eq_intCast_mul he₁ he₂ g
    rw [FunLike.coe_smul, Pi.smul_apply, Complex.imCLM_apply, hn, smul_eq_mul,
      show ((d⁻¹ * (n * d) : ℝ) : ℂ) = n by push_cast; field_simp,
      show 2 * Real.pi * I * n = n * (2 * Real.pi * I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  obtain ⟨S', hsym', hS', hret⟩ := exists_rotate_loop hS hsym (Real.pi / d)
  refine ⟨S', fun x ↦ μ x * torusLinearPhase Λ _ hφ x,
    contDiff_mul.comp_contMDiff (hμ.prodMk_space (contMDiff_torusLinearPhase hφ)), hsym',
    fun z w ↦ ?_, fun z ↦ ?_, ContinuousLinearMap.ext fun z ↦ ?_⟩
  · dsimp only
    have hc : conj (cexp (-((Real.pi / d : ℝ) * z.im * I))) =
        cexp ((Real.pi / d : ℝ) * z.im * I) := by
      rw [← Complex.exp_conj, map_neg, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I, mul_neg,
        neg_neg]
    have h₁ : cexp ((Real.pi / d : ℝ) * z.im * I) * cexp (-((Real.pi / d : ℝ) * z.im * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h₂ : cexp (2 * Real.pi * I * ((d⁻¹ * z.im : ℝ) : ℂ)) =
        cexp ((Real.pi / d : ℝ) * z.im * I) * cexp ((Real.pi / d : ℝ) * z.im * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [hS', hνμ, map_mul, hc, torusLinearPhase_mk, linearPhase_apply, FunLike.coe_smul,
      Pi.smul_apply, Complex.imCLM_apply, smul_eq_mul, h₂]
    push_cast at h₁ ⊢
    linear_combination (2 * ν z * w) * h₁
  · rw [mul_assoc, torusLinearPhase_mk, linearPhase_apply, ← Complex.exp_add, FunLike.coe_smul,
      Pi.smul_apply, Complex.imCLM_apply, smul_eq_mul]
    push_cast
    field_simp
    ring_nf
    rw [Complex.exp_zero, mul_one]
  · rw [hret, show ((Real.pi / d : ℝ) : ℂ) * d * I = Real.pi * I by push_cast; field_simp,
      Complex.exp_pi_mul_I, neg_one_mul, FunLike.coe_neg, Pi.neg_apply]

/-- **The twisted signs of an orbit torus with `det (1 + P) ≠ 0`, nontrivial along the orbit.**
On the orbit torus with periods `ℓ` and `d i`, let `S(t) = 2 (ν + μ conj)` be a symmetric loop with
smooth coefficients whose return map `P` has `det (1 + P) ≠ 0`. For every sign character `χ`
nontrivial on the orbit `e (0, 1)`, the twisted sign of `χ` is the sign prescribed by `P`: read in
the frame rotating by `e^(π i t / d)`, the loop `S` becomes a loop `S'` with return map `-P`,
whose twisted signs at the characters trivial on the orbit are those of its return map, and
rotating back (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_rotate`) gives the twisted sign
of `χ` at `S`. -/
private theorem torusTwistSign_eq_orbitTorusTwistSign_of_det_one_add_ne_zero (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) {S : ℝ → ℂ →L[ℝ] ℂ} (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hdet : (1 + LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)).det ≠ 0)
    {χ : Λ →+ ZMod 2} (hχ : χ (e (0, 1)) ≠ 0) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  obtain ⟨hS, -⟩ := contDiff_and_periodic_of_coeff he₂ hν hμ hνμ
  obtain ⟨S', μ', hμ', hsym', hνμ', hμμ', hret⟩ :=
    exists_rotate_half he₁ he₂ hd hS.continuous hsym hμ hνμ
  have hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ ν x + ((Real.pi / (2 * d) : ℝ) : ℂ) :=
    hν.add contMDiff_const
  obtain ⟨hS'c, -⟩ := contDiff_and_periodic_of_coeff he₂ hν' hμ' hνμ'
  -- `S'` at `χ + ι`, for the character `ι` nontrivial on the orbit only: trivial on the orbit.
  set ι : Λ →+ ZMod 2 :=
    (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp e.symm.toAddMonoidHom with hι
  have hχ' : (χ + ι) (e (0, 1)) = 0 := by
    have key : ∀ x : ZMod 2, x ≠ 0 → x + 1 = 0 := by decide
    simpa [hι, prodIntAddMonoidHomEquiv_apply] using key _ hχ
  have h' := torusTwistSign_eq_orbitTorusTwistSign_of_det_one_sub_ne_zero A hp hp_top hℓ hd he₁
    he₂ hsym' hν' hμ' hνμ'
    (by rwa [hret, ContinuousLinearMap.toLinearMap_neg, map_neg, sub_neg_eq_add]) hχ'
  have hιι : χ + (((-1 : ℤ) * (1 : ℕ) : ℤ)) • ι = χ + ι := by
    congr 1
    ext x
    simp [ZMod.neg_eq_self_mod_two]
  -- Rotating back by `e^(-π i t / d)` gives `S` at `χ`.
  have he₁' : (e (1, 0) : ℂ) = ((1 : ℕ) : ℂ) * ℓ := by rw [he₁]; simp
  have he₂' : (e (0, 1) : ℂ) = ((0 : ℤ) : ℂ) * ℓ + ((1 : ℕ) : ℂ) * d * I := by rw [he₂]; simp
  have h := torusTwistSign_eq_orbitTorusTwistSign_of_rotate A hν' hμ' hp hp_top hd.ne' 0 e he₁'
    he₂' (-1) hν hμ (fun z ↦ by push_cast; ring) hμμ' hS'c.continuous hS.continuous hνμ' hνμ
    (χ := χ) (by rw [pow_one, hιι]; exact h')
  rwa [pow_one] at h

/-- **Every twisted sign of an orbit torus is the sign prescribed by its return map.** On the
orbit torus `ℂ ⧸ Λ` with periods `ℓ > 0` and `d i`, `d > 0`, given by a basis `e` of `Λ`, let
`S(t) = 2 (ν + μ conj)`, at the points of imaginary part `t`, be a loop of symmetric real-linear
maps of `ℂ` with smooth coefficients `ν μ : ℂ ⧸ Λ → ℂ`, so that `∂bar + ν + μ conj` is the normal
operator `∂s + i ∂t + S(t)` of the orbit torus in a unitary trivialization, and let `P` be the
return map of `S`, the propagator of `w' = i S(t) w` at time `d`. For every sign character `χ`, the
determinant sign of the operator twisted by `χ` is the sign
`TauCeti.orbitTorusTwistSign P (χ ∘ e)` prescribed by `P`: `+` for `χ` nontrivial on the circle
`e (1, 0)`, and otherwise `sgn det (1 - P)` or `sgn det (1 + P)` according as `χ` is trivial on the
orbit `e (0, 1)` or not. So the label `(σ, i)` of every orbit torus, degenerate or not, is the label
its return map prescribes.

Where the prescribed sign vanishes this is
`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`. Otherwise the propagator path of
`S` (`TauCeti.exists_path_followsPropagator`) is homotopic, through paths whose endpoints keep the
relevant determinant nonzero, to the propagator path of a model loop
`TauCeti.orbitTorusRotatingLoop` of the same Conley–Zehnder index
(`TauCeti.GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq`,
`TauCeti.exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq`). The homotopy is realized by smooth
loops (`TauCeti.exists_continuous_loops_dysonSeriesLeft_eq_of_continuous`), joined at both ends
through loops with constant return maps
(`TauCeti.exists_loops_dysonSeriesLeft_eq_of_forall_isUnit`).
The identification propagates along these families
(`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous`) from the model
loop, where it holds (`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`). For `χ`
nontrivial on the orbit the argument runs in the frame rotating by `e^(π i t / d)`, which turns
`det (1 + P)` into `det (1 - (-P))`. -/
theorem torusTwistSign_eq_orbitTorusTwistSign (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  obtain ⟨hS, hper⟩ := contDiff_and_periodic_of_coeff he₂ hν hμ hνμ
  have he₁' : (e (1, 0) : ℂ) = ((1 : ℕ) : ℂ) * ℓ := by rw [he₁]; simp
  have he₂' : (e (0, 1) : ℂ) = ((0 : ℤ) : ℂ) * ℓ + ((1 : ℕ) : ℂ) * d * I := by rw [he₂]; simp
  -- Where the prescribed sign vanishes, so does the twisted sign.
  by_cases h₀ : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) = 0
  · rw [h₀]
    exact (torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero A hν hμ hp hp_top hℓ hd hsym
      (contDiff_infty.1 hS 1) hper hνμ one_pos one_pos 0 e he₁' he₂' χ).2 (by rwa [pow_one])
  by_cases h₁ : χ (e (1, 0)) = 0
  · rw [orbitTorusTwistSign_def] at h₀
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply, h₁,
      ite_true] at h₀
    by_cases h₂ : χ (e (0, 1)) = 0
    · simp only [h₂, ↓reduceIte, sign_eq_zero_iff] at h₀
      exact torusTwistSign_eq_orbitTorusTwistSign_of_det_one_sub_ne_zero A hp hp_top hℓ hd he₁ he₂
        hsym hν hμ hνμ h₀ h₂
    · simp only [h₂, ↓reduceIte, sign_eq_zero_iff] at h₀
      exact torusTwistSign_eq_orbitTorusTwistSign_of_det_one_add_ne_zero A hp hp_top hℓ hd he₁ he₂
        hsym hν hμ hνμ h₀ h₂
  · have h := torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero A hν hμ hp hp_top hℓ hd hsym
      (contDiff_infty.1 hS 1) hper hνμ one_pos one_pos 0 e he₁' he₂' h₁
    rwa [pow_one] at h

end Untwisted

end TauCeti
