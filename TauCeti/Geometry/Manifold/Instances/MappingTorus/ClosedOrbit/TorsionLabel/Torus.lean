/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Dynamics.TorusAutomorphism
public import TauCeti.Dynamics.TorusAutomorphism.Torsion.Basic
public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel.Basic
import TauCeti.Algebra.AddCircle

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
inclusion of the fibre through `H₁(T; ℤ) = ℤⁱ` (`TauCeti.torusFirstHomologyEquiv`).

This is the torus case of the torsion labels of an arbitrary mapping torus, in
`TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel.Basic`. Since `φ_*` acts
on `H₁(T; ℤ) = ℤⁱ` by `A`, the cokernel `ℤⁱ ⧸ (1 - A) ℤⁱ` is the coinvariants
`H₁(T; ℤ) ⧸ (1 - φ_*)` of the monodromy (`TauCeti.SmoothMappingTorus.cokernelCoinvariantsEquiv`),
and `ι` is the injective map of the coinvariants induced by the inclusion of the fibre
(`TauCeti.SmoothMappingTorus.fiberCokernelHom_injective`). Through this identification
`Matrix.torsionLabel` is the torsion label of `x` relative to the fixed point `0`
(`TauCeti.SmoothMappingTorus.cokernelCoinvariantsEquiv_torsionLabel`). So two points of period `d`
have closed orbits of the same integral class exactly when they have the same torsion label
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_closedOrbitHomologyClass_iff`). The
counting laws of the labels in `TauCeti.Dynamics.TorusAutomorphism.Torsion.Basic` thus describe how
the closed orbits of each period are distributed over the integral classes of `H₁(Y_φ; ℤ)` lying
over the same period.

For a diffeomorphism `φ(x) = A • x`, let `[γ₀]` be the class of the closed orbit through the fixed
point `0`, of time period `1`. The map `(c, n) ↦ n [γ₀] - ι c` is an isomorphism
`ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ ≃ H₁(Y_φ; ℤ)` (`TauCeti.SmoothMappingTorus.torsionPeriodClassEquiv`), the
isomorphism `TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv` of the fixed point `0` read
through `cokernelCoinvariantsEquiv`. It sends the torsion label and the period `d` of a point of
period `d` to the class of its closed orbit
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`).

The formula comes from the comparison of two closed orbits of the same period
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass`) applied to
the image `q` of the segment from `0` to `t` and the image `φᵈ ∘ q` of the segment from `0` to
`Aᵈ t`. The loop `φᵈ ∘ q` followed by `q` backwards lifts to a path in `ι → ℝ` from `0` to
`Aᵈ t - t = -p v`, so it is homologous to the straight loop winding `-v i` times around the `i`-th
circle (`TauCeti.loopClass_trans_symm_eq_loopClass_torusLoop`).

## Main definitions

* `TauCeti.SmoothMappingTorus.cokernelCoinvariantsEquiv`: the isomorphism
  `ℤⁱ ⧸ (1 - A) ℤⁱ ≃ H₁(T; ℤ) ⧸ (1 - φ_*)`.
* `TauCeti.SmoothMappingTorus.fiberCokernelHom`: the map `ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` induced by
  the inclusion of the fibre.
* `TauCeti.SmoothMappingTorus.torsionPeriodClassHom`,
  `TauCeti.SmoothMappingTorus.torsionPeriodClassEquiv`: the isomorphism
  `ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ ≃ H₁(Y_φ; ℤ)`, `(c, n) ↦ n [γ₀] - ι c`.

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
* `TauCeti.SmoothMappingTorus.cokernelCoinvariantsEquiv_torsionLabel`: `Matrix.torsionLabel` is
  the torsion label of the mapping torus relative to the fixed point `0`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_closedOrbitHomologyClass_iff`: closed
  orbits of the same period have the same class exactly when their points have the same torsion
  label.
* `TauCeti.SmoothMappingTorus.timePeriodHom_fiberCokernelHom`: the classes coming from the fibre
  have time period zero.
* `TauCeti.SmoothMappingTorus.snd_torsionPeriodClassEquiv_symm_apply`: the period coordinate of a
  class of `H₁(Y_φ; ℤ)` is its time period.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`: the class of a
  closed orbit is `d [γ₀] - ι (τ_d x)`.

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

/-- Under `H₁(ι → AddCircle p; ℤ) = ℤⁱ`, the map induced on `H₁` by `φ(x) = A • x` is the matrix
`A`. -/
theorem singularHomologyMap_torusFirstHomologyEquiv_symm (hφ : ⇑φ = fun y ↦ A • y) (v : ι → ℤ) :
    ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩
        ((torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm v) =
      (torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm
        ((A : Matrix ι ι ℤ) *ᵥ v) := by
  set e := torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne'
  rw [eq_comm, LinearEquiv.symm_apply_eq,
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ]
  have := torusFirstHomologyEquiv_homologyMap_smulVecHom (A : Matrix ι ι ℤ)
    (Fact.out : 0 < p).ne' (e.symm v)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this.symm

/-- Under `H₁(ι → AddCircle p; ℤ) = ℤⁱ`, the image of `1 - φ_*` is `(1 - A) ℤⁱ`. -/
theorem map_range_torusFirstHomologyEquiv_symm (hφ : ⇑φ = fun y ↦ A • y) :
    (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).map
        (torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm.toLinearMap =
      LinearMap.range (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩) := by
  set e := torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne'
  -- `1 - φ_*` is `1 - A` read through `e`
  have hsub : e.symm.toLinearMap ∘ₗ (1 - (A : Matrix ι ι ℤ)).mulVecLin =
      (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩) ∘ₗ
        e.symm.toLinearMap := by
    refine LinearMap.ext fun u ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, singularHomologyMap_torusFirstHomologyEquiv_symm hφ,
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
  rw [← LinearMap.range_comp, hsub, LinearMap.range_comp_of_range_eq_top _ e.symm.range]

variable (φ) in
/-- **The cokernel of `1 - A` is the coinvariants of the monodromy.** For `φ(x) = A • x`, the
identification `H₁(ι → AddCircle p; ℤ) = ℤⁱ` induces an isomorphism
`ℤⁱ ⧸ (1 - A) ℤⁱ ≃ H₁(ι → AddCircle p; ℤ) ⧸ (1 - φ_*)`. -/
def cokernelCoinvariantsEquiv (hφ : ⇑φ = fun y ↦ A • y) :
    (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup ≃+
      ((singularChains ℤ).obj (TopCat.of (ι → AddCircle p))).homology 1 ⧸ LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩) :=
  QuotientAddGroup.congr _ _
    (torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm.toAddEquiv
    (by
      rw [← map_range_torusFirstHomologyEquiv_symm hφ, Submodule.map_toAddSubgroup]
      -- the `AddEquiv` and `LinearMap` coercions of the inverse to `→+` agree pointwise
      exact congrArg (AddSubgroup.map · _) <| AddMonoidHom.ext fun v ↦ by
        simp only [AddMonoidHom.coe_ofClass, LinearEquiv.coe_toLinearMap,
          LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply])

@[simp]
theorem cokernelCoinvariantsEquiv_mk (hφ : ⇑φ = fun y ↦ A • y) (v : ι → ℤ) :
    cokernelCoinvariantsEquiv φ hφ (QuotientAddGroup.mk v) = Submodule.Quotient.mk
      ((torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm v) :=
  QuotientAddGroup.congr_mk _ _ _ _ v

@[simp]
theorem cokernelCoinvariantsEquiv_symm_mk (hφ : ⇑φ = fun y ↦ A • y)
    (z : ((singularChains ℤ).obj (TopCat.of (ι → AddCircle p))).homology 1) :
    (cokernelCoinvariantsEquiv φ hφ).symm (Submodule.Quotient.mk z) = QuotientAddGroup.mk
      (torusFirstHomologyEquiv (fun _ : ι ↦ p) (fun _ ↦ (Fact.out : 0 < p).ne') z) := by
  rw [AddEquiv.symm_apply_eq, cokernelCoinvariantsEquiv_mk, LinearEquiv.symm_apply_apply]

variable (φ) in
/-- The map from `ℤⁱ ⧸ (1 - A) ℤⁱ` to the first homology of the mapping torus of `x ↦ A • x`
induced by the inclusion of the fibre, through `H₁(ι → AddCircle p; ℤ) = ℤⁱ`: the composite of
`TauCeti.SmoothMappingTorus.cokernelCoinvariantsEquiv` with
`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap`. -/
def fiberCokernelHom (hφ : ⇑φ = fun y ↦ A • y) :
    (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup →+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  (fiberCoinvariantsMap φ ℤ 1).toAddMonoidHom.comp (cokernelCoinvariantsEquiv φ hφ).toAddMonoidHom

theorem fiberCokernelHom_apply (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :
    fiberCokernelHom φ hφ c = fiberCoinvariantsMap φ ℤ 1 (cokernelCoinvariantsEquiv φ hφ c) :=
  (rfl)

/-- The class of `v` is sent to the image under the inclusion of the fibre of the class of
`H₁(ι → AddCircle p; ℤ)` corresponding to `v`, that of the straight loop winding `v i` times
around the `i`-th circle. -/
@[simp]
theorem fiberCokernelHom_mk (hφ : ⇑φ = fun y ↦ A • y) (v : ι → ℤ) :
    fiberCokernelHom φ hφ (QuotientAddGroup.mk v) =
      ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)
        ((torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne').symm v) := by
  rw [fiberCokernelHom_apply, cokernelCoinvariantsEquiv_mk, fiberCoinvariantsMap_mk]

/-- The map `ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` induced by the inclusion of the fibre is injective:
by the Wang sequence, the kernel of the inclusion on `H₁` of the fibre is the image of
`1 - φ_*` (`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`). -/
theorem fiberCokernelHom_injective (hφ : ⇑φ = fun y ↦ A • y) :
    Function.Injective (fiberCokernelHom φ hφ) :=
  (fiberCoinvariantsMap_injective φ ℤ 1).comp (cokernelCoinvariantsEquiv φ hφ).injective

/-- `φ(x) = A • x` fixes `0`. -/
theorem isFixedPt_zero_of_coe_eq_smul (hφ : ⇑φ = fun y ↦ A • y) : Function.IsFixedPt φ 0 := by
  simp [Function.IsFixedPt, hφ]

/-- Every iterate of `φ(x) = A • x` fixes `0`. -/
theorem isPeriodicPt_zero_of_coe_eq_smul (hφ : ⇑φ = fun y ↦ A • y) (m : ℕ) :
    Function.IsPeriodicPt φ m 0 :=
  (isFixedPt_zero_of_coe_eq_smul hφ).isPeriodicPt m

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

/-- **The class of a closed orbit through its torsion label.** For a point `y` of period `d` of
`x ↦ A • x`, the class of its closed orbit is `d` times the class `[γ₀]` of the closed orbit of
period `1` through `0`, minus the image of its torsion label `τ_d y` under the inclusion of the
fibre: `[γ_y] = d [γ₀] - ι (τ_d y)`. -/
theorem closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom (hφ : ⇑φ = fun y ↦ A • y)
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {y : ι → AddCircle p}
    (hy : Function.IsPeriodicPt φ d y) (h0 : Function.IsPeriodicPt φ 1 0) :
    closedOrbitHomologyClass hy = d • closedOrbitHomologyClass h0 -
      fiberCokernelHom φ hφ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
        ⟨y, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hy)⟩) := by
  have h0d := isPeriodicPt_zero_of_coe_eq_smul hφ d
  -- The closed orbit of period `d` through `0` is the `d`-fold cover of the one of period `1`;
  -- `simp` transports its class along the propositional equality `d * 1 = d` of periods.
  have hcover : closedOrbitHomologyClass h0d = d • closedOrbitHomologyClass h0 := by
    simpa only [mul_one] using closedOrbitHomologyClass_const_mul h0 d
  rw [← hcover, sub_eq_add_neg,
    ← closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hy h0d]
  abel

/-- **The torsion label of a linear torus map is the torsion label of its mapping torus.** For a
point `x` of period `d` of `x ↦ A • x`, with `det (1 - Aᵈ) ≠ 0`, the identification
`ℤⁱ ⧸ (1 - A) ℤⁱ ≃ H₁(ι → AddCircle p; ℤ) ⧸ (1 - φ_*)` sends the torsion label `τ_d x` of
`Matrix.torsionLabel` to the torsion label of `x` relative to the fixed point `0`
(`TauCeti.SmoothMappingTorus.torsionLabel`). -/
theorem cokernelCoinvariantsEquiv_torsionLabel (hφ : ⇑φ = fun y ↦ A • y)
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x : ι → AddCircle p}
    (hx : Function.IsPeriodicPt φ d x) :
    cokernelCoinvariantsEquiv φ hφ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd
        (Fact.out : 0 < p).ne' ⟨x, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx)⟩) =
      torsionLabel φ (isFixedPt_zero_of_coe_eq_smul hφ) hx := by
  apply fiberCoinvariantsMap_injective φ ℤ 1
  have h := closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom hφ hd hx
    (isPeriodicPt_zero_of_coe_eq_smul hφ 1)
  rw [closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap (isFixedPt_zero_of_coe_eq_smul hφ),
    fiberCokernelHom_apply] at h
  exact (sub_right_injective h).symm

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

/-! ### The first homology of the mapping torus -/

namespace TauCeti.SmoothMappingTorus

variable {d : ℕ} {p : ℝ} [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι] {A : GL ι ℤ}
  {φ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}

/-- **Fibre classes have time period zero.** The classes of `H₁(Y_φ; ℤ)` coming from
`ℤⁱ / (1 - A) ℤⁱ` through the inclusion of the fibre have time period zero. -/
@[simp]
theorem timePeriodHom_fiberCokernelHom (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :
    timePeriodHom φ (fiberCokernelHom φ hφ c) = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H v => rw [fiberCokernelHom_mk, timePeriodHom_singularHomologyMap_fiberInclusion]

/-- The classes of `H₁(Y_φ; ℤ)` coming from the fibre through
`TauCeti.SmoothMappingTorus.fiberCokernelHom` have integral time period `0`. -/
@[simp]
theorem intTimePeriodHom_fiberCokernelHom (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :
    intTimePeriodHom φ (fiberCokernelHom φ hφ c) = 0 :=
  Int.cast_injective (α := ℝ) <| by simp

variable (φ) in
/-- **The class of a torsion label and a period.** For the mapping torus of `φ(x) = A • x`, the map
`ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ → H₁(Y_φ; ℤ)` sending `(c, n)` to `n [γ₀] - ι c`, where `[γ₀]` is the class
of the closed orbit through the fixed point `0`, of time period `1`, and
`ι : ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` is induced by the inclusion of the fibre
(`TauCeti.SmoothMappingTorus.fiberCokernelHom`). It sends the torsion label and the period of a
periodic point of `φ` to the class of its closed orbit
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`), and it is an
isomorphism (`TauCeti.SmoothMappingTorus.torsionPeriodClassEquiv`). It is the map
`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassHom` of the fixed point `0`, read through
`TauCeti.SmoothMappingTorus.cokernelCoinvariantsEquiv`. -/
def torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ →+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  (coinvariantsPeriodClassHom φ (isFixedPt_zero_of_coe_eq_smul hφ)).comp
    ((cokernelCoinvariantsEquiv φ hφ).toAddMonoidHom.prodMap (AddMonoidHom.id ℤ))

@[simp]
theorem torsionPeriodClassHom_apply (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) (n : ℤ) :
    torsionPeriodClassHom φ hφ (c, n) =
      n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
        fiberCokernelHom φ hφ c := by
  rw [torsionPeriodClassHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_prodMap, Prod.map_apply,
    AddMonoidHom.id_apply, coinvariantsPeriodClassHom_apply, fiberCokernelHom_apply]
  -- the two classes `[γ₀]` differ only in the proof that `0` has period `1`
  rfl

/-- The class of a torsion label `c` and a period `n` has time period `n`. -/
@[simp]
theorem timePeriodHom_torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y)
    (a : ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ) :
    timePeriodHom φ (torsionPeriodClassHom φ hφ a) = a.2 := by
  obtain ⟨c, n⟩ := a
  induction c using QuotientAddGroup.induction_on with
  | H v => simp

/-- The class of a torsion label `c` and a period `n` has integral time period `n`. -/
@[simp]
theorem intTimePeriodHom_torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y)
    (a : ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ) :
    intTimePeriodHom φ (torsionPeriodClassHom φ hφ a) = a.2 :=
  Int.cast_injective (α := ℝ) (by simp)

/-- The map `(c, n) ↦ n [γ₀] - ι c` is injective: the period is read off from the time period,
and the inclusion of the fibre is injective on `ℤⁱ ⧸ (1 - A) ℤⁱ`
(`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassHom_injective`). -/
theorem torsionPeriodClassHom_injective (hφ : ⇑φ = fun y ↦ A • y) :
    Function.Injective (torsionPeriodClassHom φ hφ) :=
  (coinvariantsPeriodClassHom_injective _).comp
    ((cokernelCoinvariantsEquiv φ hφ).injective.prodMap Function.injective_id)

/-- The map `(c, n) ↦ n [γ₀] - ι c` is surjective: a class `h` differs from `N(h) [γ₀]` by a class
of time period zero, which comes from the fibre
(`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassHom_surjective`). So `H₁(Y_φ; ℤ)` is
`ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ`. -/
theorem torsionPeriodClassHom_surjective (hφ : ⇑φ = fun y ↦ A • y) :
    Function.Surjective (torsionPeriodClassHom φ hφ) :=
  (coinvariantsPeriodClassHom_surjective _).comp
    ((cokernelCoinvariantsEquiv φ hφ).surjective.prodMap Function.surjective_id)

variable (φ) in
/-- **The first homology of the mapping torus of a linear torus map.** For the mapping torus of
`φ(x) = A • x`, the isomorphism `ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ ≃ H₁(Y_φ; ℤ)`, `(c, n) ↦ n [γ₀] - ι c`
(`TauCeti.SmoothMappingTorus.torsionPeriodClassHom`). -/
def torsionPeriodClassEquiv (hφ : ⇑φ = fun y ↦ A • y) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ ≃+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  AddEquiv.ofBijective (torsionPeriodClassHom φ hφ)
    ⟨torsionPeriodClassHom_injective hφ, torsionPeriodClassHom_surjective hφ⟩

@[simp]
theorem coe_torsionPeriodClassEquiv (hφ : ⇑φ = fun y ↦ A • y) :
    ⇑(torsionPeriodClassEquiv φ hφ) = torsionPeriodClassHom φ hφ :=
  (rfl)

/-- The period coordinate of a class of `H₁(Y_φ; ℤ)` in
`TauCeti.SmoothMappingTorus.torsionPeriodClassEquiv` is its time period. -/
@[simp]
theorem snd_torsionPeriodClassEquiv_symm_apply (hφ : ⇑φ = fun y ↦ A • y)
    (h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((torsionPeriodClassEquiv φ hφ).symm h).2 = intTimePeriodHom φ h := by
  conv_rhs => rw [← (torsionPeriodClassEquiv φ hφ).apply_symm_apply h]
  rw [coe_torsionPeriodClassEquiv, intTimePeriodHom_torsionPeriodClassHom]

/-- **The class of a closed orbit from its torsion label and its period.** For a point `x` of period
`d` of `φ(x) = A • x`, with `det (1 - Aᵈ) ≠ 0`, the class of its closed orbit in `H₁(Y_φ; ℤ)` is
`d [γ₀] - ι (τ_d x)`, where `τ_d x` is its torsion label. -/
theorem closedOrbitHomologyClass_eq_torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y)
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x : ι → AddCircle p}
    (hx : Function.IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx = torsionPeriodClassHom φ hφ
      (Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
        ⟨x, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx)⟩, d) := by
  rw [closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom hφ hd hx
    (isPeriodicPt_zero_of_coe_eq_smul hφ 1), torsionPeriodClassHom_apply, natCast_zsmul]

end TauCeti.SmoothMappingTorus
