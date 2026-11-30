/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Dynamics.TorusAutomorphism.TorsionLabel
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Homology
import TauCeti.Algebra.AddCircle
import TauCeti.Dynamics.TorusAutomorphism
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
counting laws of the labels in `TauCeti.Dynamics.TorusAutomorphism.TorsionLabel` thus describe how
the closed orbits of each period are distributed over the integral classes of `H₁(Y_φ; ℤ)` lying
over the same period.

The formula comes from the comparison of two closed orbits of the same period
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass`) applied to
the image `q` of the segment from `0` to `t` and the image `φᵈ ∘ q` of the segment from `0` to
`Aᵈ t`. The loop `φᵈ ∘ q` followed by `q` backwards lifts to a path in `ι → ℝ` from `0` to
`Aᵈ t - t = -p v`, so it is homologous to the straight loop winding `-v i` times around the `i`-th
circle.

## Main definitions

* `TauCeti.SmoothMappingTorus.fiberCokernelHom`: the map `ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` induced by
  the inclusion of the fibre.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero_of_mulVec_eq`: `[γ_[t]] - [γ_0]` is
  minus the image of the class `v` of `H₁(T; ℤ) = ℤⁱ` when `(1 - Aᵈ) t = p v`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero`:
  `[γ_x] - [γ_0] = -ι (τ_d x)`.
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

omit [Fact (0 < p)] [Fintype ι] [DecidableEq ι] in
/-- The loop that runs from `0` to `[u]` along the image of a segment and comes back along the image
of the segment from `0` to `[t]` is homologous to the straight loop `torusLoop p k`, when
`u - t = p k`: both lift to paths in `ι → ℝ` from `0` to `p k`. -/
private theorem loopClass_trans_symm_eq_torusLoop {x : ι → AddCircle p} (q q' : Path 0 x)
    {t u : ι → ℝ} {k : ι → ℤ} (hq : ∀ s : unitInterval, q s = fun i ↦ ((s * t i : ℝ) : AddCircle p))
    (hq' : ∀ s : unitInterval, q' s = fun i ↦ ((s * u i : ℝ) : AddCircle p))
    (hk : u - t = fun i ↦ (k i : ℝ) * p) :
    loopClass ℤ (X := TopCat.of (ι → AddCircle p)) (q'.trans q.symm) =
      loopClass ℤ (torusLoop (fun _ : ι ↦ p) k) := by
  rw [loopClass_eq_iff]
  let π : C(ι → ℝ, ι → AddCircle p) := ⟨fun u i ↦ (u i : AddCircle p), by fun_prop⟩
  have hπ (w : ι → ℝ) : π w = fun i ↦ (w i : AddCircle p) := rfl
  let L₁ := (Path.segment 0 u).trans (Path.segment u (u - t))
  let L₂ := Path.segment (0 : ι → ℝ) (u - t)
  have hhom : Path.Homotopic (L₁.map π.continuous) (L₂.map π.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map π
  have e₁ : (q'.trans q.symm).toContinuousMap = (L₁.map π.continuous).toContinuousMap := by
    ext s i : 2
    simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, L₁, Path.trans_apply,
      Path.symm_apply]
    split_ifs
    · simp [hq', hπ, Path.segment_apply, AffineMap.lineMap_apply_module]
    · -- the two points differ by `u - t = p k`
      simp only [hq, hπ, Path.segment_apply, AffineMap.lineMap_apply_module,
        unitInterval.coe_symm_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨-k i, ?_⟩
      have hki := congrFun hk i
      simp only [Pi.sub_apply] at hki
      rw [zsmul_eq_mul, Int.cast_neg, neg_mul, ← hki]
      ring
  have e₂ : (torusLoop (fun _ : ι ↦ p) k).toContinuousMap =
      (L₂.map π.continuous).toContinuousMap := by
    ext s i : 2
    simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, L₂, hπ,
      Path.segment_apply, AffineMap.lineMap_apply_module, hk, torusLoop_apply]
    simp [mul_comm]
  rw [e₁, e₂]
  exact pathChain_sub_mem_boundaries₁_of_homotopy ℤ hhom.some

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
    rw [hq, hq', show (fun i ↦ ((s * t i : ℝ) : AddCircle p)) =
      fun i ↦ ((((s : ℝ) • t) i : ℝ) : AddCircle p) from rfl, hφd, Matrix.mulVec_smul]
    simp
  rw [closedOrbitHomologyClass_sub_closedOrbitHomologyClass hx h0 q q' hqq, ← map_neg, ← map_neg,
    torusFirstHomologyEquiv_symm_apply,
    loopClass_trans_symm_eq_torusLoop (k := -v) q q' hq hq' (by rw [hBt]; ext i; simp)]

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
  have hφA : (⟨φ, φ.continuous⟩ : C(ι → AddCircle p, ι → AddCircle p)) =
      (A : Matrix ι ι ℤ).smulVecHom (AddCircle p) :=
    ContinuousMap.ext fun y ↦
      (congrFun hφ y).trans (AddCircle.generalLinearGroup_smul_eq_smulVecHom p A y)
  have hA : e.symm ((A : Matrix ι ι ℤ) *ᵥ v) =
      ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩ (e.symm v) := by
    rw [LinearEquiv.symm_apply_eq, hφA]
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
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Matrix.mulVecLin_apply,
        Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, map_sub,
        singularHomologyMap_fiberInclusion_torusFirstHomologyEquiv_symm_mulVec hφ, sub_self])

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
    exact h
  rw [MappingTorus.ker_homologyMap_fibreInclusionChainMap] at hker
  obtain ⟨z, hz⟩ := hker
  -- `ψ` is `y ↦ A⁻¹ • y`, which acts on `H₁` of the torus by the matrix `A⁻¹`
  have hψ : (⟨ψ, ψ.continuous⟩ : C(ι → AddCircle p, ι → AddCircle p)) =
      ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).smulVecHom (AddCircle p) := by
    refine ContinuousMap.ext fun y ↦ ?_
    rw [ContinuousMap.coe_mk, ContinuousMap.coe_ofClass,
      ← AddCircle.generalLinearGroup_smul_eq_smulVecHom]
    refine (Homeomorph.symm_apply_eq _).2 ?_
    simp [hφ]
  have hψz : e ((HomologicalComplex.homologyMap
      (MappingTorus.monodromyChainMap ψ (ModuleCat.of ℤ ℤ)) 1).hom z) =
        ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ) *ᵥ e z := by
    have h := torusFirstHomologyEquiv_homologyMap_smulVecHom ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ)
      (Fact.out : 0 < p).ne' z
    rw [← hψ] at h
    rw [MappingTorus.monodromyChainMap_def]
    exact h
  have hz' : v = e z - ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ) *ᵥ e z := by
    rw [LinearMap.sub_apply, LinearMap.id_apply] at hz
    rw [← hψz, ← map_sub, hz, LinearEquiv.apply_symm_apply]
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨-(((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ) *ᵥ e z), ?_⟩
  rw [hz', Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  abel

/-- A point of period `d` of `x ↦ A • x` lies in the kernel of the map of the torus induced by
`1 - Aᵈ`, the domain of its torsion label `Matrix.torsionLabel`. -/
theorem mem_ker_smulVecHom_of_isPeriodicPt (hφ : ⇑φ = fun y ↦ A • y) {x : ι → AddCircle p}
    (hx : Function.IsPeriodicPt φ d x) :
    x ∈ ((1 - (A : Matrix ι ι ℤ) ^ d).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker := by
  rw [← SetLike.mem_coe, ← AddCircle.ptsOfPeriod_generalLinearGroup_smul_eq_ker, ← hφ]
  exact hx

/-- **The torsion label is the class of the closed orbit relative to the orbit through `0`.** For
a point `x` of period `d` of `x ↦ A • x`, the class of its closed orbit minus that of the closed
orbit of period `d` through `0` is minus the image of its torsion label `τ_d x` under the map
`ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` induced by the inclusion of the fibre. -/
theorem closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero (hφ : ⇑φ = fun y ↦ A • y)
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x : ι → AddCircle p}
    (hx : Function.IsPeriodicPt φ d x) (h0 : Function.IsPeriodicPt φ d 0) :
    closedOrbitHomologyClass hx - closedOrbitHomologyClass h0 =
      -fiberCokernelHom φ hφ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
        ⟨x, mem_ker_smulVecHom_of_isPeriodicPt hφ hx⟩) := by
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq x
  obtain ⟨v, hv⟩ := (Matrix.coe_mem_ker_smulVecHom_iff _ p t).1
    (mem_ker_smulVecHom_of_isPeriodicPt hφ hx)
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
          ⟨x, mem_ker_smulVecHom_of_isPeriodicPt hφ hx⟩ =
        Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
          ⟨x', mem_ker_smulVecHom_of_isPeriodicPt hφ hx'⟩ := by
  have h0 : Function.IsPeriodicPt φ d 0 := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, hφ, smul_iterate]
  rw [← sub_left_inj (a := closedOrbitHomologyClass h0),
    closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hx h0,
    closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hx' h0, neg_inj,
    (fiberCokernelHom_injective hφ).eq_iff]

end TauCeti.SmoothMappingTorus
