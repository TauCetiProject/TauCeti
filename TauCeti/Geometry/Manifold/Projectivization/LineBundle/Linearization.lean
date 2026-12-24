/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Analysis.MvPolynomial.ContDiff

/-!
# The linearization of the section of a homogeneous polynomial

A homogeneous polynomial `P` of degree `d` defines the section `[u] ↦ P u` of the line bundle `𝒪(d)`
on projective space (`Projectivization.homogeneousSection`). At a zero `[v]`, its linearization
(`TauCeti.sectionLinearization`), a linear map from the tangent space at `[v]` to the fibre, is the
derivative of `P` at `v`: it kills the tangent vector `Projectivization.mfderivMk v w`, the
derivative of `u ↦ [u]` along `w`, exactly when the derivative of `P` at `v` along `w` vanishes
(`Projectivization.sectionLinearization_homogeneousSection_mfderivMk_eq_zero_iff`). For a linear
form `P` this says that `w` is itself a zero of `P`.

In the frame of the standard chart at a coordinate `i` with `v i ≠ 0`, the section has the
coordinate `P u / u i ^ d` at `[u]`, whose derivative at a zero `v` of `P` along `w` is that of `P`
divided by `v i ^ d`.

## Main results

* `Projectivization.sectionLinearization_homogeneousSection_mfderivMk_eq_zero_iff`: the kernel of
  the linearization at a zero, read through the projection from the space of homogeneous
  coordinates.
* `Projectivization.forall_homogeneousSection_X_eq_zero_iff`,
  `Projectivization.eq_zero_of_forall_sectionLinearization_homogeneousSection_X`: the sections of
  `𝒪(1)` defined by all homogeneous coordinates but one meet in one point, transversely.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1
  (sections of `𝒪(d)` and homogeneous polynomials) and §3 (tangent spaces of hypersurfaces).
-/

public section

open Bundle Filter MvPolynomial TauCeti
open scoped Manifold Topology LinearAlgebra.Projectivization

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) 𝕜}
  {v : Fin (n + 1) → 𝕜}

/-- In homogeneous coordinates `u`, the section of `𝒪(d)` defined by a homogeneous polynomial `P` of
degree `d` has the coordinate `P u / u i ^ d` in the frame of the chart `i`. -/
theorem twistTransition_mul_homogeneousSection_mk (hP : P.IsHomogeneous d) (i : Fin (n + 1))
    (hv : v ≠ 0) :
    twistTransition (d : ℤ) ((twistCore (d : ℤ)).indexAt (mk 𝕜 v hv)) i (mk 𝕜 v hv) *
        homogeneousSection d P (mk 𝕜 v hv) = eval v P / v i ^ d := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep 𝕜 v hv
  rw [twistTransition_mul_homogeneousSection, ← ha, Units.smul_def, hP.eval_smul, Pi.smul_apply,
    smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ a.ne_zero)]

/-- **The linearization of the section of a homogeneous polynomial at a zero.** Let `P` be a
homogeneous polynomial of degree `d` and `v ≠ 0` a zero of `P`. The linearization at `[v]` of the
section of `𝒪(d)` defined by `P` kills the derivative of `u ↦ [u]` along `w` exactly when the
derivative of `P` at `v` along `w` vanishes. -/
theorem sectionLinearization_homogeneousSection_mfderivMk_eq_zero_iff (hP : P.IsHomogeneous d)
    (hv : v ≠ 0) (h₀ : eval v P = 0) (w : Fin (n + 1) → 𝕜) :
    sectionLinearization (F := 𝕜) (E := (twistCore (𝕜 := 𝕜) (d : ℤ)).Fiber) 𝓘(𝕜, Fin n → 𝕜) id
        (homogeneousSection d P) (mk 𝕜 v hv) (mfderivMk v w) = 0 ↔
      fderiv 𝕜 (fun u ↦ eval u P) v w = 0 := by
  set x := mk 𝕜 v hv
  set i := (twistCore (𝕜 := 𝕜) (d : ℤ)).indexAt x
  have hi : v i ≠ 0 := apply_indexAt_twistCore_mk_ne_zero (d : ℤ) hv
  have hx := mem_baseSet_trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (d : ℤ)).Fiber x
  -- The coordinate of the section in the frame at `[v]` is `P u / u i ^ d` at `[u]`.
  have hd := ((mdifferentiableAt_totalSpace_iff _ _).1
    (((contMDiff_homogeneousSection hP 1) x).mdifferentiableAt one_ne_zero)).2
  have hPv : DifferentiableAt 𝕜 (fun u ↦ eval u P) v :=
    (ContDiff.aeval_mvPolynomial (n := 1) (fun i ↦ contDiff_apply 𝕜 (fun _ ↦ 𝕜) i) P).differentiable
      one_ne_zero v
  have hiv : DifferentiableAt 𝕜 (fun u : Fin (n + 1) → 𝕜 ↦ (u i ^ d)⁻¹) v := by
    fun_prop (disch := exact pow_ne_zero _ hi)
  have hF := mfderiv_mfderivMk_of_eventually_eq (F := fun u ↦ eval u P * (u i ^ d)⁻¹) hv hd
    (hPv.mul hiv) (Eventually.of_forall fun u hu ↦
      (twistCore_trivializationAt_apply_snd (d : ℤ) x (mk 𝕜 u hu) _).trans
        ((twistTransition_mul_homogeneousSection_mk hP i hu).trans (div_eq_mul_inv _ _))) w
  have hF' : fderiv 𝕜 (fun u ↦ eval u P * (u i ^ d)⁻¹) v w =
      (v i ^ d)⁻¹ * fderiv 𝕜 (fun u ↦ eval u P) v w := by
    simp [fderiv_fun_mul hPv hiv, h₀]
  -- The kernel of the linearization is that of the derivative of this coordinate.
  have hker := ker_sectionLinearization (b := id)
    (e := trivializationAt 𝕜 (twistCore (d : ℤ)).Fiber x) (s := homogeneousSection (𝕜 := 𝕜) d P)
    continuousAt_id hx hd
    ((homogeneousSection_mk_eq_zero_iff hP v hv).2 h₀)
  refine (SetLike.ext_iff.1 hker (mfderivMk v w)).trans ((Eq.congr_left (hF.trans hF')).trans
    (mul_eq_zero_iff_left (inv_ne_zero (pow_ne_zero d hi))))

/-! ### Coordinate sections of the hyperplane bundle -/

/-- The sections of `𝒪(1)` defined by the homogeneous coordinates other than the coordinate `j`
vanish together only at the coordinate point `[e_j]`. -/
theorem forall_homogeneousSection_X_eq_zero_iff {j : Fin (n + 1)} {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)} :
    (∀ i, homogeneousSection 1 (X (j.succAbove i)) x = 0) ↔
      x = mk 𝕜 (Pi.single j 1) (by simp) := by
  induction x using Projectivization.ind with | h v hv =>
  simp only [homogeneousSection_mk_eq_zero_iff (isHomogeneous_X 𝕜 _) v hv, eval_X]
  rw [mk_eq_mk_iff']
  constructor
  · refine fun h ↦ ⟨v j, funext fun k ↦ ?_⟩
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
    · simp
    · simp [h i]
  · rintro ⟨a, rfl⟩ i
    simp

/-- **The coordinate sections meet transversely at a coordinate point.** At the common zero of the
sections of `𝒪(1)` defined by the homogeneous coordinates other than the coordinate `j`, only the
zero tangent vector is killed by all their linearizations. -/
theorem eq_zero_of_forall_sectionLinearization_homogeneousSection_X {j : Fin (n + 1)}
    {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)} (hx : ∀ i, homogeneousSection 1 (X (j.succAbove i)) x = 0)
    {ξ : TangentSpace 𝓘(𝕜, Fin n → 𝕜) x}
    (hξ : ∀ i, sectionLinearization (F := 𝕜) (E := (twistCore (𝕜 := 𝕜) ((1 : ℕ) : ℤ)).Fiber)
      𝓘(𝕜, Fin n → 𝕜) id (homogeneousSection 1 (X (j.succAbove i))) x ξ = 0) : ξ = 0 := by
  obtain rfl := forall_homogeneousSection_X_eq_zero_iff.1 hx
  have hv : (Pi.single j 1 : Fin (n + 1) → 𝕜) ≠ 0 := by simp
  obtain ⟨w, rfl⟩ := surjective_mfderivMk hv ξ
  -- The coordinates of `w` other than the coordinate `j` vanish, so `w` is a multiple of `e_j`.
  have hw (i : Fin n) : w (j.succAbove i) = 0 := by
    have h := (sectionLinearization_homogeneousSection_mfderivMk_eq_zero_iff
      (isHomogeneous_X 𝕜 _) hv (by simp) w).1 (hξ i)
    simpa [fderiv_apply] using h
  have hw' : w = w j • Pi.single j 1 := by
    funext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
    · simp
    · simp [hw i]
  have hker : w ∈ (mfderivMk (Pi.single j 1 : Fin (n + 1) → 𝕜)).ker := by
    rw [ker_mfderivMk hv]
    exact Submodule.mem_span_singleton.2 ⟨w j, hw'.symm⟩
  exact hker

end Projectivization
