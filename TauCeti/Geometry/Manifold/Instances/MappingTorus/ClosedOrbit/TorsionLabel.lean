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

`[γ_x] - [γ_0] = -j (τ_d x)` in `H₁(Y_φ; ℤ)`

(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero`), where
`[γ_x]` is `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass` and
`j : ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` (`TauCeti.SmoothMappingTorus.fiberCokernelHom`) is induced by the
inclusion of the fibre through `H₁(T; ℤ) = ℤⁱ` (`TauCeti.torusFirstHomologyEquiv`). It is well
defined because the inclusion of the fibre is homotopic to its composite with `φ`.

The map `j` is injective (`TauCeti.SmoothMappingTorus.fiberCokernelHom_injective`): by the Wang
sequence of the mapping torus, the kernel of the map induced on `H₁` by the inclusion of the fibre
is the image of `1 - φ_*` (`TauCeti.MappingTorus.ker_homologyMap_fibreInclusionChainMap`), and
`1 - A⁻¹ = (1 - A) (-A⁻¹)` has the same image as `1 - A`. So two points of period `d` have closed
orbits of the same integral class exactly when they have the same torsion label
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_closedOrbitHomologyClass_iff`). The
counting laws of the labels in `TauCeti.Dynamics.TorusAutomorphism.Torsion.Basic` thus describe how
the closed orbits of each period are distributed over the integral classes of `H₁(Y_φ; ℤ)` lying
over the same period.

**Torsion and period coordinates.** Let `[γ₀]` be the class of the closed orbit of period `1`
through the fixed point `0`. The map `(c, n) ↦ n [γ₀] - j c` is an isomorphism
`ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ ≃ H₁(Y_φ; ℤ)` (`TauCeti.SmoothMappingTorus.torsionPeriodEquiv`): the time
period `N` reads off `n`, and a class of time period `0` comes from the fibre, since the torus is
path-connected (`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). In these
coordinates the class of the closed orbit through a point `x` of period `d` is `(τ_d x, d)`
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodHom`).

The formula comes from the comparison of two closed orbits of the same period
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass`) applied to
the image `q` of the segment from `0` to `t` and the image `φᵈ ∘ q` of the segment from `0` to
`Aᵈ t`. The loop `φᵈ ∘ q` followed by `q` backwards lifts to a path in `ι → ℝ` from `0` to
`Aᵈ t - t = -p v`, so it is homologous to the straight loop winding `-v i` times around the `i`-th
circle (`TauCeti.loopClass_trans_symm_eq_loopClass_torusLoop`).

## Main definitions

* `TauCeti.SmoothMappingTorus.fiberCokernelHom`: the map `ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` induced by
  the inclusion of the fibre.
* `TauCeti.SmoothMappingTorus.torsionPeriodHom`, `TauCeti.SmoothMappingTorus.torsionPeriodEquiv`:
  the coordinates `(c, n) ↦ n [γ₀] - j c` of `H₁(Y_φ; ℤ)` by torsion labels and periods.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero_of_mulVec_eq`: `[γ_[t]] - [γ_0]` is
  minus the image of the class `v` of `H₁(T; ℤ) = ℤⁱ` when `(1 - Aᵈ) t = p v`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero`:
  `[γ_x] - [γ_0] = -j (τ_d x)`.
* `TauCeti.SmoothMappingTorus.fiberCokernelHom_injective`: `j` is injective.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_closedOrbitHomologyClass_iff`: closed
  orbits of the same period have the same class exactly when their points have the same torsion
  label.
* `TauCeti.SmoothMappingTorus.timePeriodHom_fiberCokernelHom`: the classes coming from the fibre
  have time period zero.
* `TauCeti.SmoothMappingTorus.torsionPeriodEquiv`: `H₁(Y_φ; ℤ) ≃ ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodHom`: in these coordinates
  the class of a closed orbit is its torsion label and its period.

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
  have hker : e.symm v ∈ LinearMap.ker (HomologicalComplex.homologyMap
      (MappingTorus.fibreInclusionChainMap ψ (ModuleCat.of ℤ ℤ)) 1).hom := by
    -- through `Y_φ ≃ₜ T_ψ`, the inclusion of the fibre is the fibre inclusion of `T_ψ`
    rw [LinearMap.mem_ker, ← singularHomologyMap_homeomorphMappingTorus_fiberInclusion φ, hv,
      map_zero]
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
    -- `ContinuousMap.singularHomologyMap` is by definition (an `abbrev`) the homology map of the
    -- singular chain functor, so `h` is the goal
    exact h
  have hz' : v = e z - ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ) *ᵥ e z := by
    rw [LinearMap.sub_apply, LinearMap.id_apply] at hz
    rw [← hψz, ← map_sub, hz, LinearEquiv.apply_symm_apply]
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨-(((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ) *ᵥ e z), ?_⟩
  rw [hz', Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  abel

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
  have h0 : Function.IsPeriodicPt φ d 0 :=
    hφ ▸ AddCircle.isPeriodicPt_generalLinearGroup_smul_zero p A d
  rw [← sub_left_inj (a := closedOrbitHomologyClass h0),
    closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hx h0,
    closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hx' h0, neg_inj,
    (fiberCokernelHom_injective hφ).eq_iff]

end TauCeti.SmoothMappingTorus

/-! ### The torsion and period coordinates of the first homology -/

namespace TauCeti.SmoothMappingTorus

open Function

variable {p : ℝ} [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι] {A : GL ι ℤ}
  {φ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}

/-- The point `0` of the torus is a fixed point, so a point of every period, of a diffeomorphism
acting by `x ↦ A • x`. -/
theorem isPeriodicPt_zero_of_coe_eq_smul (hφ : ⇑φ = fun y ↦ A • y) (n : ℕ) :
    IsPeriodicPt φ n 0 :=
  hφ ▸ AddCircle.isPeriodicPt_generalLinearGroup_smul_zero p A n

variable (φ) in
/-- **The torsion and period coordinates of `H₁(Y_φ; ℤ)`.** For a diffeomorphism `φ` of the
torus acting by `x ↦ A • x`, the additive map `ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ → H₁(Y_φ; ℤ)`,
`(c, n) ↦ n [γ₀] - j c`, where `[γ₀]` is the class of the closed orbit of period `1` through the
fixed point `0` and `j` is induced by the inclusion of the fibre
(`TauCeti.SmoothMappingTorus.fiberCokernelHom`). It sends the torsion label and the period of a
periodic point to the class of its closed orbit
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodHom`), and it is bijective
(`TauCeti.SmoothMappingTorus.torsionPeriodEquiv`). -/
def torsionPeriodHom (hφ : ⇑φ = fun y ↦ A • y) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ →+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  (zmultiplesHom _ (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))).comp
      (AddMonoidHom.snd _ _) -
    (fiberCokernelHom φ hφ).comp (AddMonoidHom.fst _ _)

@[simp]
theorem torsionPeriodHom_apply (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) (n : ℤ) :
    torsionPeriodHom φ hφ (c, n) =
      n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
        fiberCokernelHom φ hφ c :=
  (rfl)

/-- **The class of a closed orbit in torsion and period coordinates.** For a point `x` of period
`d` of `φ x = A • x` with `det (1 - Aᵈ) ≠ 0`, the class of its closed orbit is
`d [γ₀] - j (τ_d x)`, the image under `TauCeti.SmoothMappingTorus.torsionPeriodHom` of its torsion
label `τ_d x` and its period `d`. -/
theorem closedOrbitHomologyClass_eq_torsionPeriodHom (hφ : ⇑φ = fun y ↦ A • y) {d : ℕ}
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x : ι → AddCircle p}
    (hx : IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx = torsionPeriodHom φ hφ
      (Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
        ⟨x, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx)⟩, d) := by
  have h0 := isPeriodicPt_zero_of_coe_eq_smul hφ d
  have h := closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hx h0
  -- The closed orbit of period `d` through `0` is `d` times the one of period `1`.
  rw [closedOrbitHomologyClass_congr h0 ((isPeriodicPt_zero_of_coe_eq_smul hφ 1).const_mul d)
    (mul_one d).symm, closedOrbitHomologyClass_const_mul (isPeriodicPt_zero_of_coe_eq_smul hφ 1) d,
    sub_eq_iff_eq_add] at h
  rw [torsionPeriodHom_apply, natCast_zsmul, h]
  abel

/-- **Fibre classes have time period zero.** The classes of `H₁(Y_φ; ℤ)` coming from
`ℤⁱ / (1 - A) ℤⁱ` through the inclusion of the fibre have time period zero. -/
@[simp]
theorem timePeriodHom_fiberCokernelHom (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :
    timePeriodHom φ (fiberCokernelHom φ hφ c) = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H v =>
    have hincl : fiberInclusion φ = ⟨mk φ 0, (contMDiff_mk φ 0).continuous⟩ :=
      ContinuousMap.ext fun y ↦ fiberInclusion_apply y
    rw [fiberCokernelHom_mk, hincl, timePeriodHom_singularHomologyMap_mk]

/-- The classes of `H₁(Y_φ; ℤ)` coming from the fibre through
`TauCeti.SmoothMappingTorus.fiberCokernelHom` have integral time period `0`. -/
@[simp]
theorem intTimePeriodHom_fiberCokernelHom (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :
    intTimePeriodHom φ (fiberCokernelHom φ hφ c) = 0 :=
  Int.cast_injective (α := ℝ) <| by simp

/-- The time period of the image of `(c, n)` under
`TauCeti.SmoothMappingTorus.torsionPeriodHom` is `n`: the classes coming from the fibre have time
period `0`, and the closed orbit through `0` of period `1` has time period `1`. -/
theorem intTimePeriodHom_torsionPeriodHom (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) (n : ℤ) :
    intTimePeriodHom φ (torsionPeriodHom φ hφ (c, n)) = n := by
  simp

/-- The coordinates `TauCeti.SmoothMappingTorus.torsionPeriodHom` of `H₁(Y_φ; ℤ)` are injective:
the time period recovers the period, and the inclusion of the fibre is injective on
`ℤⁱ ⧸ (1 - A) ℤⁱ` (`TauCeti.SmoothMappingTorus.fiberCokernelHom_injective`). -/
theorem torsionPeriodHom_injective (hφ : ⇑φ = fun y ↦ A • y) :
    Injective (torsionPeriodHom φ hφ) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, n⟩ h
  obtain rfl : n = 0 := by
    rw [← intTimePeriodHom_torsionPeriodHom hφ c n, h, map_zero]
  rw [torsionPeriodHom_apply, zero_smul, zero_sub, neg_eq_zero] at h
  rw [(fiberCokernelHom_injective hφ).eq_iff.1 (h.trans (map_zero _).symm), Prod.mk_zero_zero]

/-- The coordinates `TauCeti.SmoothMappingTorus.torsionPeriodHom` of `H₁(Y_φ; ℤ)` are surjective:
a class `h` differs from `N(h) [γ₀]` by a class of time period `0`, which comes from the fibre
since the torus is path-connected
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). -/
theorem torsionPeriodHom_surjective (hφ : ⇑φ = fun y ↦ A • y) :
    Surjective (torsionPeriodHom φ hφ) := by
  intro h
  set γ₀ := closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1)
  obtain ⟨z, hz⟩ := (intTimePeriodHom_eq_zero_iff_mem_range φ (h - intTimePeriodHom φ h • γ₀)).1
    (by simp [γ₀])
  refine ⟨(-QuotientAddGroup.mk ((torusFirstHomologyEquiv (fun _ : ι ↦ p)
    fun _ ↦ (Fact.out : 0 < p).ne') z), intTimePeriodHom φ h), ?_⟩
  rw [torsionPeriodHom_apply, map_neg, fiberCokernelHom_mk, LinearEquiv.symm_apply_apply, hz]
  abel

variable (φ) in
/-- **The first homology of the mapping torus of a linear torus automorphism.** For a
diffeomorphism `φ` of the torus `ι → AddCircle p` acting by `x ↦ A • x`,
`H₁(Y_φ; ℤ) ≃ ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ` through `(c, n) ↦ n [γ₀] - j c`
(`TauCeti.SmoothMappingTorus.torsionPeriodHom`). The second coordinate of a class is its time
period (`TauCeti.SmoothMappingTorus.intTimePeriodHom_torsionPeriodHom`). -/
def torsionPeriodEquiv (hφ : ⇑φ = fun y ↦ A • y) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ ≃+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  AddEquiv.ofBijective (torsionPeriodHom φ hφ)
    ⟨torsionPeriodHom_injective hφ, torsionPeriodHom_surjective hφ⟩

@[simp]
theorem coe_torsionPeriodEquiv (hφ : ⇑φ = fun y ↦ A • y) :
    ⇑(torsionPeriodEquiv φ hφ) = torsionPeriodHom φ hφ :=
  (rfl)

/-- The period coordinate of a class of `H₁(Y_φ; ℤ)` in
`TauCeti.SmoothMappingTorus.torsionPeriodEquiv` is its time period. -/
@[simp]
theorem snd_torsionPeriodEquiv_symm_apply (hφ : ⇑φ = fun y ↦ A • y)
    (h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((torsionPeriodEquiv φ hφ).symm h).2 = intTimePeriodHom φ h := by
  conv_rhs => rw [← (torsionPeriodEquiv φ hφ).apply_symm_apply h]
  rw [coe_torsionPeriodEquiv, ← Prod.mk.eta (p := (torsionPeriodEquiv φ hφ).symm h),
    intTimePeriodHom_torsionPeriodHom]

end TauCeti.SmoothMappingTorus
