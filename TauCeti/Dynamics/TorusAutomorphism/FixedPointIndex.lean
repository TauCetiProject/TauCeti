/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Zeta
public import TauCeti.Dynamics.TorusAutomorphism
public import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract
public import TauCeti.Geometry.Manifold.FixedPointIndex.Basic
public import TauCeti.Topology.Homotopy.Homotopic.Translation
import TauCeti.Topology.Instances.AddCircle.Torus

/-!
# The fixed-point index of a linear map of a torus

Let `p > 0` and let an integer matrix `A` act on the torus `Tⁿ = ι → AddCircle p` by
`x ↦ A • x` (`Matrix.smulVecHom`). This file computes Dold's fixed-point index
`ContinuousMap.globalFixedPointIndex` of this map and of its iterates, degenerate ones included,
and identifies the fixed-point index zeta function of `x ↦ A • x` with its Lefschetz zeta function.

**Degenerate maps.** If `det (1 - A) = 0`, the map induced by `1 - A` is not surjective
(`Matrix.smulVecHom_addCircle_surjective_iff`); for a point `c` outside its image, the affine map
`x ↦ A • x + c` has no fixed point, since `A • x + c = x` says `c = (1 - A) • x`. It is homotopic
to `x ↦ A • x` through the translations by a path from `0` to `c`, so the index of `x ↦ A • x` is
`0 = det (1 - A)` (`Matrix.globalFixedPointIndex_smulVecHom_eq_zero`). The fixed points of
`x ↦ A • x` are then not isolated: they contain a circle, and no count of them is defined.

**Nondegenerate maps.** For `A ∈ GL(ι, ℤ)` with `det (1 - A) ≠ 0`, every fixed point is
nondegenerate and has the sign `sgn det (1 - A)`, and there are `|det (1 - A)|` of them, so the
index, which is then the signed count of the fixed points
(`TauCeti.globalFixedPointIndex_eq_finsum_sign_det`), is `det (1 - A)`.

So for every `A ∈ GL(ι, ℤ)` the index of `x ↦ A • x` is `det (1 - A)`
(`AddCircle.globalFixedPointIndex_generalLinearGroup_smul`), which is its Lefschetz number
(`Matrix.lefschetzNumber_smulVecHom`). Applied to the iterates, the map of `Aⁿ`, this is the
Lefschetz–Hopf theorem for every iterate of `x ↦ A • x`
(`AddCircle.globalFixedPointIndex_iterate_generalLinearGroup_smul_eq_lefschetzNumber`), and the
fixed-point index zeta function `exp (∑ₙ i(fⁿ) tⁿ / n)` of `x ↦ A • x` is its Lefschetz zeta
function `exp (∑ₙ det (1 - Aⁿ) tⁿ / n)`
(`AddCircle.fixedPointIndexZeta_generalLinearGroup_smul_eq_lefschetzZeta`). Since the fixed-point
index zeta function is a homotopy invariant (`ContinuousMap.fixedPointIndexZeta_eq_of_homotopic`),
the same holds for every continuous self-map of the torus homotopic to `x ↦ A • x`. For the
identity of a torus of positive dimension, all of whose points are degenerate fixed points, it is
`1` (`AddCircle.fixedPointIndexZeta_id`).

Through the comparison of the orbit zeta function of a perturbation with the fixed-point index
zeta function
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta`),
this computes the specialized orbit zeta function of the mapping torus of every diffeomorphism of
a torus with nondegenerate periodic points which is homotopic to a linear map, such as a
Hamiltonian perturbation of the identity of the two-torus, for which it is `1`.

## Main results

* `Matrix.globalFixedPointIndex_smulVecHom_eq_zero`: if `det (1 - A) = 0`, the fixed-point index
  of `x ↦ A • x` is `0`.
* `AddCircle.globalFixedPointIndex_generalLinearGroup_smul`,
  `AddCircle.globalFixedPointIndex_iterate_generalLinearGroup_smul`: for `A ∈ GL(ι, ℤ)`, the
  fixed-point index of the `n`-th iterate of `x ↦ A • x` is `det (1 - Aⁿ)`.
* `AddCircle.globalFixedPointIndex_iterate_generalLinearGroup_smul_eq_lefschetzNumber`: the
  Lefschetz–Hopf theorem for the iterates of a toral automorphism.
* `AddCircle.fixedPointIndexZeta_generalLinearGroup_smul_eq_lefschetzZeta`: its fixed-point index
  zeta function is its Lefschetz zeta function.
* `AddCircle.fixedPointIndexZeta_id`: for the identity of a torus of positive dimension it is `1`.

## References

* A. Dold, *Fixed point indices of iterated maps*, Invent. Math. 74 (1983), 419–435.
* R. F. Brown, *The Lefschetz Fixed Point Theorem*, Scott, Foresman and Co., 1971, Chapter VIII
  (the fixed-point index and the Lefschetz–Hopf theorem).
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, Lemma 3.1 (the zeta function of a symplectic map of a surface).
-/

public section

noncomputable section

open Function TauCeti
open scoped Manifold

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)]

/-- **The fixed-point index of a degenerate linear map of a torus.** If `det (1 - A) = 0`, the map
`x ↦ A • x` of the torus `ι → AddCircle p` has fixed-point index `0`: for a point `c` outside the
image of `1 - A`, it is homotopic to the map `x ↦ A • x + c`, which has no fixed points. -/
theorem globalFixedPointIndex_smulVecHom_eq_zero {A : Matrix ι ι ℤ} (hA : (1 - A).det = 0) :
    (A.smulVecHom (AddCircle p)).toContinuousMap.globalFixedPointIndex = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, (1 - A).smulVecHom (AddCircle p) x ≠ c := by
    simpa [Surjective] using (smulVecHom_addCircle_surjective_iff p (1 - A)).not.2 (not_not.2 hA)
  -- The translation by `c` is homotopic to the identity, the torus being path connected.
  have h := (PathConnectedSpace.joined 0 c).homotopic_id_addRight.symm.comp
    (ContinuousMap.Homotopic.refl (A.smulVecHom (AddCircle p)).toContinuousMap)
  rw [ContinuousMap.id_comp] at h
  rw [← ContinuousMap.globalFixedPointIndex_eq_of_homotopic h]
  refine ContinuousMap.globalFixedPointIndex_eq_zero_of_forall_ne _ fun x hx ↦ hc x ?_
  -- A fixed point `A • x + c = x` of the affine map would give `(1 - A) • x = c`.
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_addRight,
    ContinuousAddMonoidHom.coe_toContinuousMap] at hx
  rw [smulVecHom_sub_apply, smulVecHom_one, ContinuousAddMonoidHom.coe_id, id_eq,
    sub_eq_iff_eq_add']
  exact hx.symm

end Matrix

namespace AddCircle

variable (p : ℝ) [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The fixed-point index of a toral automorphism.** For `A ∈ GL(ι, ℤ)`, the map `x ↦ A • x` of
the torus `ι → AddCircle p` has fixed-point index `det (1 - A)`. When `det (1 - A) ≠ 0` this is
the signed count of its fixed points; when `det (1 - A) = 0` its fixed points are not isolated, and
the index is `0`. -/
theorem globalFixedPointIndex_generalLinearGroup_smul (A : GL ι ℤ) :
    (⟨fun y ↦ A • y, continuous_const_smul A⟩ :
        C(ι → AddCircle p, ι → AddCircle p)).globalFixedPointIndex =
      (1 - (A : Matrix ι ι ℤ)).det := by
  by_cases hA : (1 - (A : Matrix ι ι ℤ)).det = 0
  · rw [hA, ← Matrix.globalFixedPointIndex_smulVecHom_eq_zero p hA,
      continuousMap_eq_smulVecHom (f := ⟨fun y ↦ A • y, continuous_const_smul A⟩) rfl,
      ContinuousAddMonoidHom.toContinuousMap_eq_ofClass]
  · -- Every fixed point is nondegenerate, so the index is the signed count of the fixed points.
    have := IsEuclideanNeighborhoodRetract.of_isManifold (M := ι → AddCircle p)
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
    rw [globalFixedPointIndex_eq_finsum_sign_det (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      fun x hx ↦ (isNondegenerateFixedPt_generalLinearGroup_smul_iff p A hx).2 hA]
    exact finsum_sign_det_id_sub_fixedPointDerivative_generalLinearGroup_smul p A

/-- **The fixed-point indices of the iterates of a toral automorphism.** For `A ∈ GL(ι, ℤ)`, the
`n`-th iterate of the map `x ↦ A • x` of the torus `ι → AddCircle p` has fixed-point index
`det (1 - Aⁿ)`, whether or not its fixed points are isolated. -/
theorem globalFixedPointIndex_iterate_generalLinearGroup_smul (A : GL ι ℤ) (n : ℕ) :
    (⟨(fun y ↦ A • y)^[n], (continuous_const_smul A).iterate n⟩ :
        C(ι → AddCircle p, ι → AddCircle p)).globalFixedPointIndex =
      (1 - (A : Matrix ι ι ℤ) ^ n).det := by
  have h : (⟨(fun y ↦ A • y)^[n], (continuous_const_smul A).iterate n⟩ :
      C(ι → AddCircle p, ι → AddCircle p)) = ⟨fun y ↦ (A ^ n) • y, continuous_const_smul _⟩ :=
    ContinuousMap.ext fun y ↦ by simp only [ContinuousMap.coe_mk, smul_iterate]
  rw [h, globalFixedPointIndex_generalLinearGroup_smul, Units.val_pow_eq_pow_val]

/-- **The Lefschetz–Hopf theorem for the iterates of a toral automorphism.** For `A ∈ GL(ι, ℤ)`
and a field `k` of characteristic zero, the fixed-point index of the `n`-th iterate of the map
`x ↦ A • x` of the torus `ι → AddCircle p` is its Lefschetz number: both are `det (1 - Aⁿ)`. No
nondegeneracy is assumed. -/
theorem globalFixedPointIndex_iterate_generalLinearGroup_smul_eq_lefschetzNumber (k : Type)
    [Field k] [CharZero k] (A : GL ι ℤ) (n : ℕ) :
    ((⟨(fun y ↦ A • y)^[n], (continuous_const_smul A).iterate n⟩ :
        C(ι → AddCircle p, ι → AddCircle p)).globalFixedPointIndex : k) =
      (⟨(fun y ↦ A • y)^[n], (continuous_const_smul A).iterate n⟩ :
        C(ι → AddCircle p, ι → AddCircle p)).lefschetzNumber k := by
  rw [globalFixedPointIndex_iterate_generalLinearGroup_smul,
    ← finsum_sign_det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul p A n,
    finsum_sign_det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul_eq_lefschetzNumber]

/-- **The fixed-point index zeta function of a toral automorphism is its Lefschetz zeta
function.** For `A ∈ GL(ι, ℤ)` and a field `k` of characteristic zero, the fixed-point index zeta
function `exp (∑ₙ i(fⁿ) tⁿ / n)` of the map `f(x) = A • x` of the torus `ι → AddCircle p` is its
Lefschetz zeta function `exp (∑ₙ L(fⁿ) tⁿ / n)`, degenerate iterates included. -/
theorem fixedPointIndexZeta_generalLinearGroup_smul_eq_lefschetzZeta (k : Type) [Field k]
    [Algebra ℚ k] (A : GL ι ℤ) :
    (⟨fun y ↦ A • y, continuous_const_smul A⟩ :
        C(ι → AddCircle p, ι → AddCircle p)).fixedPointIndexZeta k =
      (⟨fun y ↦ A • y, continuous_const_smul A⟩ :
        C(ι → AddCircle p, ι → AddCircle p)).lefschetzZeta k := by
  have := algebraRat.charZero k
  simp_rw [ContinuousMap.fixedPointIndexZeta_def, ContinuousMap.lefschetzZeta_def,
    ContinuousMap.coe_mk, globalFixedPointIndex_iterate_generalLinearGroup_smul_eq_lefschetzNumber]

omit [Fintype ι] [DecidableEq ι] in
/-- **The fixed-point index zeta function of the identity of a torus is `1`.** On a torus
`ι → AddCircle p` of positive dimension, every point is a degenerate fixed point of every iterate of
the identity, and every index `i(idⁿ) = det (1 - 1) = 0` vanishes. So the dynamical zeta function of
a perturbation of the identity with nondegenerate periodic points is `1`, and no product over the
degenerate periodic orbits of the identity is involved. -/
theorem fixedPointIndexZeta_id [Finite ι] [Nonempty ι] (k : Type) [Field k] [Algebra ℚ k] :
    (ContinuousMap.id (ι → AddCircle p)).fixedPointIndexZeta k = 1 := by
  classical
  have := Fintype.ofFinite ι
  have h : ContinuousMap.id (ι → AddCircle p) =
      ⟨fun y ↦ (1 : GL ι ℤ) • y, continuous_const_smul _⟩ :=
    ContinuousMap.ext fun y ↦ (one_smul _ y).symm
  simp_rw [h, ContinuousMap.fixedPointIndexZeta_def, ContinuousMap.coe_mk,
    globalFixedPointIndex_iterate_generalLinearGroup_smul]
  simp only [Matrix.GeneralLinearGroup.coe_one, one_pow, sub_self, Matrix.det_zero, Int.cast_zero]
  -- Every coefficient `i(idⁿ) / n` vanishes, and `exp` has constant coefficient `1`.
  rw [show (PowerSeries.mk fun n : ℕ ↦ (n : ℚ)⁻¹ • (0 : k)) = 0 from
      PowerSeries.ext fun _ ↦ by simp,
    PowerSeries.subst_zero_eq_C_constantCoeff]
  simp

end AddCircle
