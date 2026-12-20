/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.FinOne
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.Analysis.ODE.DysonSeries.SymmetricLoop
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# Conley–Zehnder indices of the model loops of orbit tori

Let `γ` be a closed orbit of period `d > 0` of the suspension flow of an area-preserving surface
map. In a unitary trivialization of the normal line of the orbit torus `S¹ × γ`, identified with
`ℂ`, the normal operator is `∂s + i ∂t + S(t)` for a `d`-periodic loop `S` of symmetric real-linear
maps of `ℂ`, and the linearized return map is `P = Ψ(d)`, where `Ψ` is the propagator of the loop
equation `w' = i S(t) w`. Read in the basis `(1, i)` of `ℂ`, which the twisted signs
`TauCeti.orbitTorusTwistSign` use, the propagator over one period is a path of symplectic `2 × 2`
matrices from the identity to the matrix of `P`; its Conley–Zehnder index
`TauCeti.GLSymplectic.conleyZehnderIndex` is the index of the orbit in that trivialization. Here a
path `γ` in `TauCeti.GLSymplectic (Fin 1) ℝ` *follows the propagator* of `S`
(`TauCeti.FollowsPropagator`) when, for every `t ∈ [0, 1]`, the matrix of `γ t`, reindexed from
`Fin 1 ⊕ Fin 1` to `Fin 2` by `finSumFinEquiv`, is the matrix of `Ψ(t d)` in the basis `(1, i)`.
Two paths following the same propagator have the same index
(`TauCeti.FollowsPropagator.conleyZehnderIndex_eq`), and for a continuous loop of symmetric maps the
propagator itself, read in this basis, is such a path from the identity
(`TauCeti.exists_path_followsPropagator`), since `Ψ(t)` has determinant one.

**Rotating frames.** Let `k` be even and let `S'` be the loop `S` read in the frame rotating by
`e^(k π i t / d)`, that is `S'(t) (e^(k π i t / d) v) = e^(k π i t / d) (S(t) v + (k π / d) v)`.
The propagator of `S'` is the propagator of `S` followed by the rotation
(`TauCeti.dysonSeriesLeft_apply_of_rotate`), so the loop `TauCeti.GLSymplectic.rotationLoop` of
`k / 2` turns times a path following the propagator of `S` follows the propagator of `S'`
(`TauCeti.FollowsPropagator.rotationLoop_mul`). That loop has index `-k`, so by the loop axiom
(`TauCeti.GLSymplectic.conleyZehnderIndex_mul`) the change of frame lowers the index by `k`
(`TauCeti.FollowsPropagator.conleyZehnderIndex_eq_sub_of_rotate`).

The twisted determinant signs of the orbit-torus operator are known to be the signs that the
return map prescribes for two families of *model loops*: the constant loops `2 (a + c conj)`
(`TauCeti.torusTwistSign_const_eq_orbitTorusTwistSign`) and the constant loops read in a frame
rotating by `e^(k π i t / d)`,

`S(t) w = 2 ((a + k π / (2 d)) w + b e^(2 k π i t / d) conj w)`,

the loop `TauCeti.orbitTorusRotatingLoop`
(`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`). By the Conley–Zehnder
classification of nondegenerate symplectic paths
(`TauCeti.GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq`), the propagator path from the
identity of a nondegenerate model loop (return map without eigenvalue `1`) is homotopic, through
such paths, to every nondegenerate path of the same index.
Comparing the label of an arbitrary nondegenerate orbit torus with that of a model loop still
requires lifting such a homotopy to a family of nondegenerate loops, which this file does not do.
This file computes the indices of the models and shows that every integer occurs.

* **Complex-linear constant loops.** For `S(t) = 2 a`, the propagator is the rotation
  `w ↦ e^(2 a t i) w`, and a path following it has index `-(⌊a d / π⌋ + ⌈a d / π⌉)`
  (`TauCeti.conleyZehnderIndex_eq_neg_floor_add_ceil_of_forall_apply_eq_mul`), by the computation
  on rotations `TauCeti.GLSymplectic.conleyZehnderIndex_map_ofUnitary_diagonalExpPath`. For
  `a d / π` not an integer, this is the odd integer `-(2 ⌊a d / π⌋ + 1)`.
* **A positive hyperbolic constant loop.** For `S(t) w = 2 b conj w`, the propagator is
  `w ↦ cosh (2 b t) w + sinh (2 b t) i conj w`, whose matrix
  `[[cosh (2 b t), sinh (2 b t)], [sinh (2 b t), cosh (2 b t)]]` is the hyperbolic path
  `TauCeti.GLSymplectic.hyperbolicPath`, of index `0`
  (`TauCeti.GLSymplectic.conleyZehnderIndex_hyperbolicPath`). So a path following the propagator
  has index `0` (`TauCeti.conleyZehnderIndex_eq_zero_of_forall_apply_eq_mul_conj`).
* **The rotated hyperbolic loop.** Read in the frame rotating by `e^(k π i t / d)` with `k` even
  (`TauCeti.orbitTorusRotatingLoop_apply_cexp_mul`), the hyperbolic loop `2 b conj` becomes
  `TauCeti.orbitTorusRotatingLoop k 0 b d`, and a path following its propagator has index `-k`
  (`TauCeti.conleyZehnderIndex_eq_neg_of_forall_apply_eq_rotate`).

Hence every integer `m` is the index of a model loop of the rotating family whose return map has no
eigenvalue `1` (`TauCeti.exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq`): for odd `m` the
complex-linear loop `S(t) = -m π / d`, and for even `m` the hyperbolic loop `2 conj` read in the
frame of winding `k = -m`.

## Main results

* `TauCeti.FollowsPropagator`: a path of symplectic matrices following the propagator of a loop.
* `TauCeti.FollowsPropagator.conleyZehnderIndex_eq_sub_of_rotate`: reading a loop in a rotating
  frame of even winding `k` lowers the index by `k`.
* `TauCeti.exists_path_followsPropagator`: every continuous loop of symmetric maps has a path from
  the identity following its propagator.
* `TauCeti.ofSumMatrix`, `TauCeti.FollowsPropagator.ofSumMatrix_eq`: a matrix indexed by
  `Fin 1 ⊕ Fin 1` as a real-linear map of `ℂ`; a path following a propagator is the propagator,
  read as such maps.
* `TauCeti.conleyZehnderIndex_eq_neg_floor_add_ceil_of_forall_apply_eq_mul`: the index of the
  complex-linear constant loop `2 a`.
* `TauCeti.conleyZehnderIndex_eq_zero_of_forall_apply_eq_mul_conj`: the index of the hyperbolic
  constant loop `2 b conj`.
* `TauCeti.conleyZehnderIndex_eq_neg_of_forall_apply_eq_rotate`: the index of that loop in a
  rotating frame of even winding `k` is `-k`.
* `TauCeti.exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq`: every integer is the index of a
  nondegenerate model loop.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Section 2.4.
-/

public section

noncomputable section

open Complex Matrix ComplexConjugate
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Paths following a propagator -/

/-- A path `γ` of symplectic `2 × 2` matrices *follows the propagator* of the loop `S` over
`[0, d]` when, for every `t ∈ [0, 1]`, the matrix of `γ t`, reindexed from `Fin 1 ⊕ Fin 1` to
`Fin 2` by `finSumFinEquiv`, is the matrix in the basis `(1, i)` of `Ψ(t d)`, where `Ψ` is the
propagator of `w' = i S(t) w`. -/
def FollowsPropagator (S : ℝ → ℂ →L[ℝ] ℂ) (d : ℝ) {A B : GLSymplectic (Fin 1) ℝ}
    (γ : Path A B) : Prop :=
  ∀ t : unitInterval, reindex finSumFinEquiv finSumFinEquiv
      ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
    LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)

variable {S : ℝ → ℂ →L[ℝ] ℂ}

theorem followsPropagator_iff {d : ℝ} {A B : GLSymplectic (Fin 1) ℝ} {γ : Path A B} :
    FollowsPropagator S d γ ↔ ∀ t : unitInterval, reindex finSumFinEquiv finSumFinEquiv
        ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) :=
  Iff.rfl

/-- Two paths following the same propagator have the same Conley–Zehnder index. -/
theorem FollowsPropagator.conleyZehnderIndex_eq {d : ℝ} {A B A' B' : GLSymplectic (Fin 1) ℝ}
    {γ : Path A B} {γ' : Path A' B'} (hγ : FollowsPropagator S d γ)
    (hγ' : FollowsPropagator S d γ') :
    GLSymplectic.conleyZehnderIndex γ = GLSymplectic.conleyZehnderIndex γ' :=
  GLSymplectic.conleyZehnderIndex_congr γ γ' fun t ↦ Subtype.ext (Units.ext
    ((reindex finSumFinEquiv finSumFinEquiv).injective ((hγ t).trans (hγ' t).symm)))

/-- **The propagator in a rotating frame.** Let `k` be even, `d ≠ 0`, and let the loop `S'` be the
loop `S` read in the frame rotating by `e^(k π i t / d)`:
`S'(t) (e^(k π i t / d) v) = e^(k π i t / d) (S(t) v + (k π / d) v)`. If `γ` follows the propagator
of `S` over `[0, d]`, then the rotation loop of `k / 2` turns times `γ` follows the propagator
of `S'`. -/
theorem FollowsPropagator.rotationLoop_mul {S' : ℝ → ℂ →L[ℝ] ℂ} (hS : Continuous S)
    (hS' : Continuous S') {d : ℝ} (hd : d ≠ 0) {k : ℤ} (hk : Even k)
    (hSS' : ∀ t v, S' t (cexp ((k * Real.pi / d : ℝ) * t * I) * v) =
      cexp ((k * Real.pi / d : ℝ) * t * I) * (S t v + (k * Real.pi / d : ℝ) * v))
    {A B : GLSymplectic (Fin 1) ℝ} {γ : Path A B} (hγ : FollowsPropagator S d γ) :
    FollowsPropagator S' d ((GLSymplectic.rotationLoop hk).mul γ) := fun t ↦ by
  have hΨ : dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' s) (t * d) =
      (wirtingerPartsCLM (cexp ((k * Real.pi * t : ℝ) * I)) 0).comp
        (dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d)) := by
    have hθ : ((k * Real.pi / d : ℝ) : ℂ) * ((t * d : ℝ) : ℂ) = ((k * Real.pi * t : ℝ) : ℂ) := by
      rw [← ofReal_mul]
      congr 1
      field_simp
    have hMM' : ∀ s v, ((I • ContinuousLinearMap.id ℝ ℂ) ∘L S' s)
        (cexp ((k * Real.pi / d : ℝ) * s * I) • v) = cexp ((k * Real.pi / d : ℝ) * s * I) •
          (((I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) v + ((k * Real.pi / d : ℝ) * I) • v) :=
      fun s v ↦ by
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, hSS']
        ring
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [dysonSeriesLeft_apply_of_rotate (continuous_const.clm_comp hS)
      (continuous_const.clm_comp hS') hMM', hθ, ContinuousLinearMap.comp_apply,
      wirtingerPartsCLM_apply, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [Path.mul_apply, Subgroup.coe_mul, Units.val_mul, ← coe_reindexAlgEquiv ℝ ℝ, map_mul,
    coe_reindexAlgEquiv, hγ t, hΨ, GLSymplectic.rotationLoop_apply,
    GLSymplectic.reindex_coe_map_ofUnitary_diagonalExpPath_apply,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp basisOneI basisOneI basisOneI,
    toMatrix_wirtingerPartsCLM, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  simp

/-- **The index in a rotating frame.** Let `k` be even, `d ≠ 0`, and let the loop `S'` be the
loop `S` read in the frame rotating by `e^(k π i t / d)`:
`S'(t) (e^(k π i t / d) v) = e^(k π i t / d) (S(t) v + (k π / d) v)`. If `γ` follows the propagator
of `S` and `γ'` follows the propagator of `S'` over `[0, d]`, then the index of `γ'` is the index of
`γ` minus `k`. -/
theorem FollowsPropagator.conleyZehnderIndex_eq_sub_of_rotate {S' : ℝ → ℂ →L[ℝ] ℂ}
    (hS : Continuous S) (hS' : Continuous S') {d : ℝ} (hd : d ≠ 0) {k : ℤ} (hk : Even k)
    (hSS' : ∀ t v, S' t (cexp ((k * Real.pi / d : ℝ) * t * I) * v) =
      cexp ((k * Real.pi / d : ℝ) * t * I) * (S t v + (k * Real.pi / d : ℝ) * v))
    {A B A' B' : GLSymplectic (Fin 1) ℝ} {γ : Path A B} {γ' : Path A' B'}
    (hγ : FollowsPropagator S d γ) (hγ' : FollowsPropagator S' d γ') :
    GLSymplectic.conleyZehnderIndex γ' = GLSymplectic.conleyZehnderIndex γ - k := by
  have h := GLSymplectic.conleyZehnderIndex_rotationLoop hk
  rw [GLSymplectic.conleyZehnderIndex_eq_neg_two_mul_maslovIndex] at h
  rw [hγ'.conleyZehnderIndex_eq (hγ.rotationLoop_mul hS hS' hd hk hSS'),
    GLSymplectic.conleyZehnderIndex_mul]
  linear_combination h

/-! ### The propagator path of a symmetric loop -/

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

/-- For a continuous loop `S` of symmetric maps, `t ↦ Ψ(t d)`, read in the basis `(1, i)`, as a
path of symplectic `2 × 2` matrices from the identity. -/
private def propagatorPath (hS : Continuous S) (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    (d : ℝ) :
    Path (1 : GLSymplectic (Fin 1) ℝ)
      (toGLSymplectic (dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) d)
        (det_dysonSeriesLeft_eq_one hS hsym d)) where
  toFun t := toGLSymplectic
    (dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d))
    (det_dysonSeriesLeft_eq_one hS hsym _)
  continuous_toFun := by
    have hP : Continuous fun t : unitInterval ↦ toSumMatrix
        (dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d)) :=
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

private theorem coe_propagatorPath_apply (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (d : ℝ) (t : unitInterval) :
    ((propagatorPath hS hsym d t : GL (Fin 1 ⊕ Fin 1) ℝ) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      toSumMatrix (dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d)) :=
  coe_toGLSymplectic _ (det_dysonSeriesLeft_eq_one hS hsym _)

/-- **Every symmetric loop has a path following its propagator.** For a continuous loop `S` of
symmetric maps, `t ↦ Ψ(t d)`, read in the basis `(1, i)`, is a path of symplectic `2 × 2` matrices
from the identity, which follows the propagator of `S`. -/
theorem exists_path_followsPropagator (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (d : ℝ) :
    ∃ (B : GLSymplectic (Fin 1) ℝ) (γ : Path 1 B), FollowsPropagator S d γ :=
  ⟨_, propagatorPath hS hsym d, followsPropagator_iff.2 fun t ↦ by
    rw [coe_propagatorPath_apply, reindex_toSumMatrix]⟩

/-- A matrix indexed by `Fin 1 ⊕ Fin 1` as a real-linear map of `ℂ`, read in the basis `(1, i)`
after reindexing to `Fin 2`. -/
def ofSumMatrix (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin basisOneI basisOneI (reindex finSumFinEquiv finSumFinEquiv M))

/-- The matrix in the basis `(1, i)` of `ofSumMatrix M` is `M`, reindexed to `Fin 2`. -/
theorem toMatrix_ofSumMatrix (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    LinearMap.toMatrix basisOneI basisOneI ((ofSumMatrix M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      reindex finSumFinEquiv finSumFinEquiv M := by
  simp [ofSumMatrix]

/-- A real-linear map of `ℂ` whose matrix in the basis `(1, i)` is `M`, reindexed to `Fin 2`, is
`ofSumMatrix M`. -/
theorem ofSumMatrix_eq_of_reindex_eq {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    {f : ℂ →L[ℝ] ℂ}
    (h : reindex finSumFinEquiv finSumFinEquiv M =
      LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ)) : ofSumMatrix M = f := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [ofSumMatrix, LinearMap.coe_toContinuousLinearMap, h, Matrix.toLin_toMatrix]

/-- `ofSumMatrix` preserves determinants. -/
theorem det_ofSumMatrix (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    (ofSumMatrix M).det = M.det := by
  rw [ContinuousLinearMap.det, ofSumMatrix, LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_toLin, det_reindex_self]

/-- `ofSumMatrix 1` is the identity. -/
@[simp]
theorem ofSumMatrix_one : ofSumMatrix 1 = 1 :=
  ofSumMatrix_eq_of_reindex_eq (by
    rw [reindex_apply, submatrix_one_equiv, ContinuousLinearMap.one_def,
      ContinuousLinearMap.coe_id, LinearMap.toMatrix_id])

/-- `ofSumMatrix` is continuous. -/
theorem continuous_ofSumMatrix : Continuous ofSumMatrix := by
  let L : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ →ₗ[ℝ] ℂ →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap : (ℂ →ₗ[ℝ] ℂ) ≃ₗ[ℝ] ℂ →L[ℝ] ℂ).toLinearMap ∘ₗ
      (Matrix.toLin basisOneI basisOneI).toLinearMap ∘ₗ
        (reindexLinearEquiv ℝ ℝ finSumFinEquiv finSumFinEquiv).toLinearMap
  exact L.continuous_of_finiteDimensional.congr fun M ↦ by simp [L, ofSumMatrix]

/-- A path following the propagator of `S` is the propagator, read as real-linear maps of `ℂ`. -/
theorem FollowsPropagator.ofSumMatrix_eq {d : ℝ} {A B : GLSymplectic (Fin 1) ℝ}
    {γ : Path A B} (hγ : FollowsPropagator S d γ) (t : unitInterval) :
    ofSumMatrix ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :=
  ofSumMatrix_eq_of_reindex_eq (followsPropagator_iff.1 hγ t)

/-! ### Propagators of the model loops -/

/-- The propagator of the complex-linear constant loop `2 a` is the rotation by `2 a t`. -/
private theorem dysonSeriesLeft_orbitTorusConstLoop_rotation (a t : ℝ) :
    dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L orbitTorusConstLoop a 0) t =
      wirtingerPartsCLM (cexp ((2 * a * t : ℝ) * I)) 0 := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have h := eq_dysonSeriesLeft_apply
    (M := fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L orbitTorusConstLoop a 0) continuous_const
    (w := fun t ↦ cexp ((2 * a * t : ℝ) * I) * w) (fun s ↦ ?_) t
  · simpa [wirtingerPartsCLM_apply, mul_comm] using h.symm
  have h₁ : HasDerivAt (fun t : ℝ ↦ ((2 * a * t : ℝ) : ℂ) * I) ((2 * a : ℝ) * I) s := by
    simpa using (((hasDerivAt_id s).const_mul (2 * a)).ofReal_comp).mul_const I
  refine HasDerivAt.congr_deriv ((h₁.cexp).mul_const w) ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, orbitTorusConstLoop_apply]
  push_cast
  ring

/-- The propagator of the hyperbolic constant loop `2 b conj` is
`w ↦ cosh (2 b t) w + sinh (2 b t) i conj w`. -/
private theorem dysonSeriesLeft_orbitTorusConstLoop_hyperbolic (b t : ℝ) :
    dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L orbitTorusConstLoop 0 b) t =
      wirtingerPartsCLM (Real.cosh (2 * b * t) : ℂ) (Real.sinh (2 * b * t) * I) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have h := eq_dysonSeriesLeft_apply
    (M := fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L orbitTorusConstLoop 0 b) continuous_const
    (w := fun t ↦ (Real.cosh (2 * b * t) : ℂ) * w + Real.sinh (2 * b * t) * (I * conj w))
    (fun s ↦ ?_) t
  · rw [wirtingerPartsCLM_apply]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm
  have hc := ((Real.hasDerivAt_cosh (2 * b * s)).comp s
    ((hasDerivAt_id s).const_mul (2 * b))).ofReal_comp
  have hs := ((Real.hasDerivAt_sinh (2 * b * s)).comp s
    ((hasDerivAt_id s).const_mul (2 * b))).ofReal_comp
  refine HasDerivAt.congr_deriv ((hc.mul_const w).add (hs.mul_const (I * conj w))) ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, orbitTorusConstLoop_apply, map_add, map_mul,
    conj_ofReal, conj_I, conj_conj]
  push_cast
  linear_combination (2 * b * Complex.sinh (2 * b * s) * w) * I_sq

/-! ### Paths following the model propagators -/

/-- The realified rotation path `t ↦ e^(2 a d t i)` follows the propagator of the loop `2 a`. -/
private theorem followsPropagator_orbitTorusConstLoop_diagonalExpPath (a d : ℝ) :
    FollowsPropagator (fun _ ↦ orbitTorusConstLoop a 0) d
      ((diagonalExpPath (Fin 1) (2 * a * d)).map GLSymplectic.continuous_ofUnitary) := fun t ↦ by
  have h : 2 * a * (t * d) = 2 * a * d * t := by ring
  rw [GLSymplectic.reindex_coe_map_ofUnitary_diagonalExpPath_apply,
    dysonSeriesLeft_orbitTorusConstLoop_rotation, toMatrix_wirtingerPartsCLM, h,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  simp

/-- The hyperbolic path `t ↦ hyperbolic (2 b d t)` follows the propagator of the loop
`2 b conj`. -/
private theorem followsPropagator_orbitTorusConstLoop_hyperbolicPath (b d : ℝ) :
    FollowsPropagator (fun _ ↦ orbitTorusConstLoop 0 b) d
      (GLSymplectic.hyperbolicPath (2 * b * d)) :=
  fun t ↦ by
  have h : 2 * b * (t * d) = 2 * b * d * t := by ring
  rw [GLSymplectic.hyperbolicPath_apply, GLSymplectic.reindex_coe_hyperbolic,
    dysonSeriesLeft_orbitTorusConstLoop_hyperbolic, toMatrix_wirtingerPartsCLM, h]
  generalize 2 * b * d * (t : ℝ) = x
  simp [Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im]

/-- The product of the rotation loop and the hyperbolic path follows the propagator of the
hyperbolic loop read in the rotating frame. -/
private theorem followsPropagator_orbitTorusRotatingLoop {d : ℝ} (hd : d ≠ 0) {k : ℤ} (hk : Even k)
    (b : ℝ) :
    FollowsPropagator (orbitTorusRotatingLoop k 0 b d) d
      ((GLSymplectic.rotationLoop hk).mul (GLSymplectic.hyperbolicPath (2 * b * d))) :=
  (followsPropagator_orbitTorusConstLoop_hyperbolicPath b d).rotationLoop_mul continuous_const
    (continuous_orbitTorusRotatingLoop k 0 b d) hd hk
    (orbitTorusRotatingLoop_apply_cexp_mul hd k 0 b)

/-! ### The indices of the model loops -/

/-- **The index of a complex-linear constant loop.** For the constant loop `S(t) = 2 a`, whose
propagator is the rotation `w ↦ e^(2 a t i) w`, a path of symplectic matrices following the
propagator over `[0, d]` in the basis `(1, i)` has Conley–Zehnder index
`-(⌊a d / π⌋ + ⌈a d / π⌉)`. -/
theorem conleyZehnderIndex_eq_neg_floor_add_ceil_of_forall_apply_eq_mul {d a : ℝ}
    (hS : ∀ t w, S t w = 2 * (a * w)) {A B : GLSymplectic (Fin 1) ℝ} (γ : Path A B)
    (hγ : FollowsPropagator S d γ) :
    GLSymplectic.conleyZehnderIndex γ = -(⌊a * d / Real.pi⌋ + ⌈a * d / Real.pi⌉ : ℤ) := by
  obtain rfl : S = fun _ ↦ orbitTorusConstLoop a 0 :=
    funext fun t ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [hS, orbitTorusConstLoop_apply]
      push_cast
      ring
  rw [hγ.conleyZehnderIndex_eq (followsPropagator_orbitTorusConstLoop_diagonalExpPath a d),
    GLSymplectic.conleyZehnderIndex_map_ofUnitary_diagonalExpPath]
  have h : 2 * a * d / (2 * Real.pi) = a * d / Real.pi := by
    field_simp
  rw [h, Fintype.card_unique, Nat.cast_one, neg_one_mul]

/-- **The index of a hyperbolic constant loop.** For the constant loop `S(t) w = 2 b conj w`, a
path of symplectic matrices following its propagator over `[0, d]` in the basis `(1, i)` has
Conley–Zehnder index `0`. -/
theorem conleyZehnderIndex_eq_zero_of_forall_apply_eq_mul_conj {d b : ℝ}
    (hS : ∀ t w, S t w = 2 * (b * conj w)) {A B : GLSymplectic (Fin 1) ℝ} (γ : Path A B)
    (hγ : FollowsPropagator S d γ) :
    GLSymplectic.conleyZehnderIndex γ = 0 := by
  obtain rfl : S = fun _ ↦ orbitTorusConstLoop 0 b :=
    funext fun t ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [hS, orbitTorusConstLoop_apply]
      push_cast
      ring
  -- The propagator is the hyperbolic path
  -- `[[cosh (2 b t), sinh (2 b t)], [sinh (2 b t), cosh (2 b t)]]`.
  rw [hγ.conleyZehnderIndex_eq (followsPropagator_orbitTorusConstLoop_hyperbolicPath b d),
    GLSymplectic.conleyZehnderIndex_hyperbolicPath]

/-- **The index of the hyperbolic loop in a rotating frame.** Let `k` be even and consider the loop
`S(t) w = 2 ((k π / (2 d)) w + b e^(2 k π i t / d) conj w)`, the loop `2 b conj` read in the frame
rotating by `e^(k π i t / d)`. A path of symplectic matrices following its propagator over
`[0, d]` in the basis `(1, i)` has Conley–Zehnder index `-k`. -/
theorem conleyZehnderIndex_eq_neg_of_forall_apply_eq_rotate {d b : ℝ} (hd : d ≠ 0) {k : ℤ}
    (hk : Even k)
    (hS : ∀ t w, S t w = 2 * (((k * Real.pi / (2 * d) : ℝ) : ℂ) * w +
      b * cexp (2 * k * Real.pi * I * t / d) * conj w))
    {A B : GLSymplectic (Fin 1) ℝ} (γ : Path A B) (hγ : FollowsPropagator S d γ) :
    GLSymplectic.conleyZehnderIndex γ = -k := by
  obtain rfl : S = orbitTorusRotatingLoop k 0 b d :=
    funext fun t ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [hS, orbitTorusRotatingLoop_apply, zero_add]
  -- The loop is the hyperbolic loop `2 b conj`, of index `0`, read in the rotating frame.
  rw [(followsPropagator_orbitTorusConstLoop_hyperbolicPath b d).conleyZehnderIndex_eq_sub_of_rotate
      continuous_const (continuous_orbitTorusRotatingLoop k 0 b d) hd hk
      (orbitTorusRotatingLoop_apply_cexp_mul hd k 0 b) hγ,
    GLSymplectic.conleyZehnderIndex_hyperbolicPath, zero_sub]

/-- For odd `m = 2 n + 1`, the complex-linear constant loop `-(2 n + 1) π / d` is a nondegenerate
model loop of index `m`. -/
private theorem exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq_two_mul_add_one {d : ℝ}
    (hd : 0 < d) (n : ℤ) :
    ∃ (a b : ℝ) (k : ℤ) (B : GLSymplectic (Fin 1) ℝ) (γ : Path 1 B),
      FollowsPropagator (orbitTorusRotatingLoop k a b d) d γ ∧
        (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det ≠ 0 ∧
        GLSymplectic.conleyZehnderIndex γ = (2 * n + 1 : ℤ) := by
  set a : ℝ := -((2 * n + 1 : ℤ) * Real.pi) / (2 * d) with ha
  have hS : orbitTorusRotatingLoop 0 a 0 d = fun _ ↦ orbitTorusConstLoop a 0 :=
    funext fun t ↦ ContinuousLinearMap.ext fun w ↦ by
      simp [orbitTorusRotatingLoop_apply, orbitTorusConstLoop_apply]
  let γ : Path (1 : GLSymplectic (Fin 1) ℝ) _ :=
    ((diagonalExpPath (Fin 1) (2 * a * d)).map GLSymplectic.continuous_ofUnitary).cast
      (by simp [← Pi.one_def]) rfl
  have hγ : FollowsPropagator (fun _ ↦ orbitTorusConstLoop a 0) d γ :=
    followsPropagator_orbitTorusConstLoop_diagonalExpPath a d
  refine ⟨a, 0, 0, _, γ, hS ▸ hγ, ?_, ?_⟩
  · -- The end matrix is the rotation by `-(2 n + 1) π`, that is `-1`.
    have hθ : 2 * a * d * ((1 : unitInterval) : ℝ) = (-n - 1 : ℤ) * (2 * Real.pi) + Real.pi := by
      rw [ha]
      field_simp
      push_cast
      ring
    have hB := GLSymplectic.det_one_sub_coe_map_ofUnitary_diagonalExpPath_apply (2 * a * d) 1
    rw [Path.target, hθ, Real.cos_int_mul_two_pi_add_pi] at hB
    rw [hθ, hB]
    norm_num
  · have hx : a * d / Real.pi = -(n : ℝ) - 1 / 2 := by
      rw [ha]
      field_simp
      push_cast
      ring
    -- At the half-integer `-n - 1 / 2`, the floor is `-n - 1` and the ceiling is `-n`.
    have hfl : ⌊-(n : ℝ) - 1 / 2⌋ = -n - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hce : ⌈-(n : ℝ) - 1 / 2⌉ = -n := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [conleyZehnderIndex_eq_neg_floor_add_ceil_of_forall_apply_eq_mul
      (S := fun _ ↦ orbitTorusConstLoop a 0) (a := a)
      (fun _ w ↦ by simp [orbitTorusConstLoop_apply]) _ hγ, hx, hfl, hce]
    push_cast
    ring

/-- **Every integer is the index of a nondegenerate model loop.** Let `d > 0`. For every integer
`m` there are reals `a`, `b` and an integer `k` such that the loop
`TauCeti.orbitTorusRotatingLoop k a b d`,
`S(t) w = 2 ((a + k π / (2 d)) w + b e^(2 k π i t / d) conj w)`, the constant loop
`2 (a + b conj)` read in the frame rotating by `e^(k π i t / d)`, has a propagator over `[0, d]`
that is followed, in the basis `(1, i)`, by a path `γ` of symplectic matrices from the identity
whose end matrix `B` has no eigenvalue `1` and whose Conley–Zehnder index is `m`. For odd `m` the
loop is the complex-linear constant loop `-m π / d`, and for even `m` it is the hyperbolic loop
`2 conj` read in the frame of winding `k = -m`. -/
theorem exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq {d : ℝ} (hd : 0 < d) (m : ℤ) :
    ∃ (a b : ℝ) (k : ℤ) (B : GLSymplectic (Fin 1) ℝ) (γ : Path 1 B),
      FollowsPropagator (orbitTorusRotatingLoop k a b d) d γ ∧
        (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det ≠ 0 ∧
        GLSymplectic.conleyZehnderIndex γ = m := by
  rcases Int.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · -- The hyperbolic loop `2 conj` in the frame of winding `-(n + n)`.
    have hk : Even (-(n + n)) := ⟨-n, by ring⟩
    let γ : Path (1 : GLSymplectic (Fin 1) ℝ) _ :=
      ((GLSymplectic.rotationLoop hk).mul (GLSymplectic.hyperbolicPath (2 * 1 * d))).cast
        (mul_one 1).symm rfl
    have hγ : FollowsPropagator (orbitTorusRotatingLoop (-(n + n)) 0 1 d) d γ :=
      followsPropagator_orbitTorusRotatingLoop hd.ne' hk 1
    refine ⟨0, 1, -(n + n), _, γ, hγ, ?_, ?_⟩
    · -- The end matrix is positive hyperbolic.
      rw [one_mul, GLSymplectic.det_one_sub_coe_hyperbolic]
      have h := Real.one_lt_cosh.2 (by positivity : 2 * 1 * d ≠ 0)
      linarith
    · rw [conleyZehnderIndex_eq_neg_of_forall_apply_eq_rotate hd.ne' hk
        (fun t w ↦ by rw [orbitTorusRotatingLoop_apply, zero_add]) _ hγ]
      push_cast
      ring
  · exact exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq_two_mul_add_one hd n

end TauCeti
