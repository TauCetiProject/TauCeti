/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Dynamics.TorusAutomorphism
public import TauCeti.Dynamics.TorusAutomorphism.Torsion.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Homology
import TauCeti.Algebra.AddCircle
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang

/-!
# Torsion labels of the closed orbits of a linear torus map

Let `p > 0`, let `A ∈ GL(ι, ℤ)` act on the torus `T = ι → AddCircle p`, let `φ` be a
diffeomorphism of `T` with `φ x = A • x`, and let `Y_φ` be its smooth mapping torus. A point `x` of
period `d` of `φ`, with `det (1 - Aᵈ) ≠ 0`, has a torsion label `τ_d x ∈ ℤⁱ ⧸ (1 - A) ℤⁱ`
(`Matrix.torsionLabel`): if `x = [t]` with `(1 - Aᵈ) t = p v`, then `τ_d x = [v]`. This file shows
that the torsion label is the class of the closed orbit through `x` relative to the closed orbit of
period `d` through `0`:

`[γ_x] - [γ_0] = -ι (τ_d x)` in `H₁(Y_φ; ℤ)`

(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero`), where
`[γ_x]` is `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass` and
`ι : ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` (`TauCeti.SmoothMappingTorus.fiberCokernelHom`) is induced by the
inclusion of the fibre through `H₁(T; ℤ) = ℤⁱ` (`TauCeti.torusFirstHomologyEquiv`). It is well
defined because the inclusion of the fibre is homotopic to its composite with `φ`.

The map `ι` is injective (`TauCeti.SmoothMappingTorus.fiberCokernelHom_injective`): by the Wang
sequence of the mapping torus, the kernel of the map induced on `H₁` by the inclusion of the fibre
is the image of `1 - φ_*` (`TauCeti.MappingTorus.ker_homologyMap_fibreInclusionChainMap`), and
`1 - A⁻¹ = (1 - A) (-A⁻¹)` has the same image as `1 - A`. So two points of period `d` have closed
orbits of the same integral class exactly when they have the same torsion label
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_closedOrbitHomologyClass_iff`). The
counting laws of the labels in `TauCeti.Dynamics.TorusAutomorphism.Torsion.Basic` thus describe how
the closed orbits of each period are distributed over the integral classes of `H₁(Y_φ; ℤ)` lying
over the same period.

The formula comes from the comparison of two closed orbits of the same period
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass`) applied to
the image `q` of the segment from `0` to `t` and the image `φᵈ ∘ q` of the segment from `0` to
`Aᵈ t`. The loop `φᵈ ∘ q` followed by `q` backwards lifts to a path in `ι → ℝ` from `0` to
`Aᵈ t - t = -p v`, so it is homologous to the straight loop winding `-v i` times around the `i`-th
circle (`TauCeti.loopClass_trans_symm_eq_loopClass_torusLoop`).

## Main definitions

* `TauCeti.SmoothMappingTorus.fiberCokernelHom`: the map `ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` induced by
  the inclusion of the fibre.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero_of_mulVec_eq`: `[γ_[t]] - [γ_0]` is
  minus the image of the class `v` of `H₁(T; ℤ) = ℤⁱ` when `(1 - Aᵈ) t = p v`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero`:
  `[γ_x] - [γ_0] = -ι (τ_d x)`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom`:
  `[γ_x] = d [γ₀] - ι (τ_d x)`, where `[γ₀]` is the class of the closed orbit of period `1`
  through `0`.
* `TauCeti.SmoothMappingTorus.fiberCokernelHom_injective`: `ι` is injective.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_closedOrbitHomologyClass_iff`: closed
  orbits of the same period have the same class exactly when their points have the same torsion
  label.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158.
* A. Hatcher, *Algebraic Topology*, Example 2.48 (the Wang sequence of a mapping torus) and
  Theorem 2A.1 (the Hurewicz theorem in degree one).
-/

public noncomputable section

open TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open Matrix

variable {n : ℕ∞ω} {d : ℕ} {p : ℝ} [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : GL ι ℤ} {φ : (ι → AddCircle p) ≃ₘ^n⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}

/-- **The closed orbit through `[t]` relative to the closed orbit through `0`.** If `[t]` is a point
of period `d` of `x ↦ A • x` with `(1 - Aᵈ) t = p v`, the class of its closed orbit minus that of
the closed orbit of period `d` through `0` is minus the image under the inclusion of the fibre of
the class of `H₁(ι → AddCircle p; ℤ) = ℤⁱ` corresponding to `v`. -/
theorem closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero_of_mulVec_eq
    (hφ : ⇑φ = fun y ↦ A • y) {t : ι → ℝ} {v : ι → ℤ}
    (ht : (1 - (A : Matrix ι ι ℤ) ^ d).map ((↑) : ℤ → ℝ) *ᵥ t = fun i ↦ (v i : ℝ) * p)
    (hx : Function.IsPeriodicPt φ d (fun i ↦ (t i : AddCircle p)))
    (h0 : Function.IsPeriodicPt φ d 0) :
    closedOrbitHomologyClass hx - closedOrbitHomologyClass h0 =
      -ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)
        ((torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm v) := by
  set B : Matrix ι ι ℝ := ((A : Matrix ι ι ℤ) ^ d).map ((↑) : ℤ → ℝ) with hB
  -- in the universal cover, `Aᵈ` moves `t` by the lattice vector `-p v`
  have hBt : B *ᵥ t - t = fun i ↦ ((-v i : ℤ) : ℝ) * p := by
    rw [Matrix.map_sub _ Int.cast_sub, Matrix.map_one _ Int.cast_zero Int.cast_one, ← hB,
      Matrix.sub_mulVec, Matrix.one_mulVec] at ht
    rw [← neg_sub, ht]
    ext i
    simp [neg_mul]
  have hφd (u : ι → ℝ) :
      (⇑φ)^[d] (fun i ↦ (u i : AddCircle p)) = fun i ↦ ((B *ᵥ u) i : AddCircle p) := by
    rw [hφ, smul_iterate]
    dsimp only
    rw [AddCircle.generalLinearGroup_smul_coe_pi, Units.val_pow_eq_pow_val]
  -- the images of the segments from `0` to `t` and to `B t`, two paths from `0` to `[t]`
  let π : C(ι → ℝ, ι → AddCircle p) := ⟨fun u i ↦ (u i : AddCircle p), by fun_prop⟩
  have hπ (w : ι → ℝ) : π w = fun i ↦ (w i : AddCircle p) := rfl
  have hπ0 : π 0 = 0 := by
    ext i
    simp [hπ]
  have hπB : π (B *ᵥ t) = fun i ↦ (t i : AddCircle p) := by
    ext i
    rw [hπ, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨-v i, by rw [zsmul_eq_mul, ← Pi.sub_apply, hBt]⟩
  let q : Path (0 : ι → AddCircle p) (fun i ↦ (t i : AddCircle p)) :=
    ((Path.segment 0 t).map π.continuous).cast hπ0.symm rfl
  let q' : Path (0 : ι → AddCircle p) (fun i ↦ (t i : AddCircle p)) :=
    ((Path.segment 0 (B *ᵥ t)).map π.continuous).cast hπ0.symm hπB.symm
  have hq (s : unitInterval) : q s = fun i ↦ ((s * t i : ℝ) : AddCircle p) := by
    simp [q, hπ, Path.segment_apply, AffineMap.lineMap_apply_module]
  have hq' (s : unitInterval) : q' s = fun i ↦ ((s * (B *ᵥ t) i : ℝ) : AddCircle p) := by
    simp [q', hπ, Path.segment_apply, AffineMap.lineMap_apply_module]
  have hqq (s : unitInterval) : q' s = (⇑φ)^[d] (q s) := by
    have h := hφd ((s : ℝ) • t)
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul] at h
    rw [hq, hq', h]
  rw [closedOrbitHomologyClass_sub_closedOrbitHomologyClass hx h0 q q' hqq, ← map_neg, ← map_neg,
    torusFirstHomologyEquiv_symm_apply,
    loopClass_trans_symm_eq_loopClass_torusLoop ℤ (k := -v) q q' hq hq'
      (by rw [hBt]; ext i; simp)]

/-- The inclusion of the fibre does not distinguish the class `A v` of `H₁(ι → AddCircle p; ℤ) = ℤⁱ`
from the class `v`: it is homotopic to its composite with `φ`, which acts on `H₁` by `A`. -/
theorem singularHomologyMap_fiberInclusion_torusFirstHomologyEquiv_symm_mulVec
    (hφ : ⇑φ = fun y ↦ A • y) (v : ι → ℤ) :
    ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)
        ((torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm
          ((A : Matrix ι ι ℤ) *ᵥ v)) =
      ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)
        ((torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm v) := by
  set e := torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne'
  have hA : e.symm ((A : Matrix ι ι ℤ) *ᵥ v) =
      ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩ (e.symm v) := by
    rw [LinearEquiv.symm_apply_eq,
      AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ]
    have := torusFirstHomologyEquiv_homologyMap_smulVecHom (A : Matrix ι ι ℤ)
      (Fact.out : 0 < p).ne' (e.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  rw [hA, singularHomologyMap_fiberInclusion_singularHomologyMap]

variable (φ) in
/-- The map from `ℤⁱ ⧸ (1 - A) ℤⁱ` to the first homology of the mapping torus of `x ↦ A • x`
induced by the inclusion of the fibre, through `H₁(ι → AddCircle p; ℤ) = ℤⁱ`. -/
def fiberCokernelHom (hφ : ⇑φ = fun y ↦ A • y) :
    (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup →+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  QuotientAddGroup.lift _
    ((ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)).toAddMonoidHom.comp
    (torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm.toAddMonoidHom)
    (by
      rintro _ ⟨u, rfl⟩
      simp [singularHomologyMap_fiberInclusion_torusFirstHomologyEquiv_symm_mulVec hφ])

/-- The class of `v` is sent to the image under the inclusion of the fibre of the class of
`H₁(ι → AddCircle p; ℤ)` corresponding to `v`, that of the straight loop winding `v i` times
around the `i`-th circle. -/
@[simp]
theorem fiberCokernelHom_mk (hφ : ⇑φ = fun y ↦ A • y) (v : ι → ℤ) :
    fiberCokernelHom φ hφ (QuotientAddGroup.mk v) =
      ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)
        ((torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm v) :=
  (rfl)

/-- The map `ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` induced by the inclusion of the fibre is injective:
by the Wang sequence, the kernel of the inclusion on `H₁` of the fibre is the image of
`1 - φ_*`. -/
theorem fiberCokernelHom_injective (hφ : ⇑φ = fun y ↦ A • y) :
    Function.Injective (fiberCokernelHom φ hφ) := by
  set e := torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne'
  set ψ := φ.toHomeomorph.symm
  rw [injective_iff_map_eq_zero]
  intro c hv
  induction c using QuotientAddGroup.induction_on with | H v => ?_
  rw [fiberCokernelHom_mk] at hv
  -- through `Y_φ ≃ₜ T_ψ`, the inclusion of the fibre is the fibre inclusion of `T_ψ`
  have hcomp : (⟨homeomorphMappingTorus φ, (homeomorphMappingTorus φ).continuous⟩ :
      C(SmoothMappingTorus φ, MappingTorus ψ)).comp (fiberInclusion φ) = MappingTorus.incl ψ :=
    ContinuousMap.ext fun y ↦ by simp [homeomorphMappingTorus_mk, ψ]
  have hker : e.symm v ∈ LinearMap.ker (HomologicalComplex.homologyMap
      (MappingTorus.fibreInclusionChainMap ψ (ModuleCat.of ℤ ℤ)) 1).hom := by
    have h := congrArg (ContinuousMap.singularHomologyMap ℤ 1
      ⟨homeomorphMappingTorus φ, (homeomorphMappingTorus φ).continuous⟩) hv
    rw [← ContinuousMap.singularHomologyMap_comp, hcomp, map_zero] at h
    rw [LinearMap.mem_ker, MappingTorus.fibreInclusionChainMap_def]
    -- `ContinuousMap.singularHomologyMap` is by definition (an `abbrev`) the homology map of the
    -- singular chain functor, so `h` is the goal.
    exact h
  rw [MappingTorus.ker_homologyMap_fibreInclusionChainMap] at hker
  obtain ⟨z, hz⟩ := hker
  -- `ψ` is `y ↦ A⁻¹ • y`, which acts on `H₁` of the torus by the matrix `A⁻¹`
  have hψ : (⟨ψ, ψ.continuous⟩ : C(ι → AddCircle p, ι → AddCircle p)) =
      ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).smulVecHom (AddCircle p) :=
    AddCircle.continuousMap_eq_smulVecHom <| funext fun y ↦
      (Homeomorph.symm_apply_eq _).2 (by simp [hφ])
  have hψz : e ((HomologicalComplex.homologyMap
      (MappingTorus.monodromyChainMap ψ (ModuleCat.of ℤ ℤ)) 1).hom z) =
        ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ) *ᵥ e z := by
    have h := torusFirstHomologyEquiv_homologyMap_smulVecHom ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ)
      (Fact.out : 0 < p).ne' z
    rw [← hψ] at h
    rw [MappingTorus.monodromyChainMap_def]
    -- as for `hker`, `h` is the goal once `ContinuousMap.singularHomologyMap` is unfolded
    exact h
  have hz' : v = e z - ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ) *ᵥ e z := by
    rw [LinearMap.sub_apply, LinearMap.id_apply] at hz
    rw [← hψz, ← map_sub, hz, LinearEquiv.apply_symm_apply]
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨-(((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ) *ᵥ e z), ?_⟩
  rw [hz', Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  abel

/-- Every iterate of `φ(x) = A • x` fixes `0`. -/
theorem isPeriodicPt_zero_of_coe_eq_smul (hφ : ⇑φ = fun y ↦ A • y) (m : ℕ) :
    Function.IsPeriodicPt φ m 0 :=
  hφ ▸ AddCircle.isPeriodicPt_generalLinearGroup_smul_zero p A m

/-- **The torsion label is the class of the closed orbit relative to the orbit through `0`.** For
a point `x` of period `d` of `x ↦ A • x`, the class of its closed orbit minus that of the closed
orbit of period `d` through `0` is minus the image of its torsion label `τ_d x` under the map
`ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` induced by the inclusion of the fibre. -/
theorem closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero (hφ : ⇑φ = fun y ↦ A • y)
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x : ι → AddCircle p}
    (hx : Function.IsPeriodicPt φ d x) (h0 : Function.IsPeriodicPt φ d 0) :
    closedOrbitHomologyClass hx - closedOrbitHomologyClass h0 =
      -fiberCokernelHom φ hφ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
        ⟨x, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx)⟩) := by
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq x
  obtain ⟨v, hv⟩ := (Matrix.coe_mem_ker_smulVecHom_iff _ p t).1
    (AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx))
  rw [Matrix.torsionLabel_coe_pi _ d hd _ hv, fiberCokernelHom_mk,
    closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero_of_mulVec_eq hφ hv]

/-- **The class of a closed orbit of a linear torus map.** For a point `y` of period `d` of
`φ(x) = A • x` with `det (1 - Aᵈ) ≠ 0`, the class of its closed orbit is
`[γ_y] = d [γ₀] - ι (τ_d y)` in `H₁(Y_φ; ℤ)`, where `[γ₀]` is the class of the closed orbit of
period `1` through the fixed point `0`, `τ_d y` is the torsion label of `y` and
`ι : ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` is induced by the inclusion of the fibre. -/
theorem closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom (hφ : ⇑φ = fun y ↦ A • y)
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {y : ι → AddCircle p}
    (hy : Function.IsPeriodicPt φ d y) :
    closedOrbitHomologyClass hy =
      d • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
        fiberCokernelHom φ hφ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd
          (Fact.out : 0 < p).ne' ⟨y, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hy)⟩) := by
  have h0 := isPeriodicPt_zero_of_coe_eq_smul hφ d
  -- The closed orbit of period `d` through `0` runs `d` times around the one of period `1`.
  have hc (m : ℕ) (hm : m = d * 1) (h : Function.IsPeriodicPt φ m 0) :
      closedOrbitHomologyClass h =
        d • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) := by
    subst hm
    exact closedOrbitHomologyClass_const_mul _ d
  have key := closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hy h0
  rw [hc d (mul_one d).symm h0] at key
  rw [sub_eq_iff_eq_add.1 key]
  abel

/-- **Closed orbits with the same torsion label.** Two points of period `d` of `x ↦ A • x` have
closed orbits of the same integral class in `H₁(Y_φ; ℤ)` exactly when they have the same torsion
label. -/
theorem closedOrbitHomologyClass_eq_closedOrbitHomologyClass_iff (hφ : ⇑φ = fun y ↦ A • y)
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x x' : ι → AddCircle p}
    (hx : Function.IsPeriodicPt φ d x) (hx' : Function.IsPeriodicPt φ d x') :
    closedOrbitHomologyClass hx = closedOrbitHomologyClass hx' ↔
      Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
          ⟨x, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx)⟩ =
        Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
          ⟨x', AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx')⟩ := by
  have h0 := isPeriodicPt_zero_of_coe_eq_smul hφ d
  rw [← sub_left_inj (a := closedOrbitHomologyClass h0),
    closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hx h0,
    closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hx' h0, neg_inj,
    (fiberCokernelHom_injective hφ).eq_iff]

end TauCeti.SmoothMappingTorus
