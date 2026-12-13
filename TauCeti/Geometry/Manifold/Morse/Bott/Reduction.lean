/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Pi
public import TauCeti.Algebra.Homology.Contraction.Perturbation.Triangular
public import TauCeti.Geometry.Manifold.Morse.Bott.Complex
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Reducing the Bott complex to the homology of its components

The Bott complex of a Morse–Bott function (`TauCeti.BottChainData`) is built from chain complexes
`(M C, ∂_C)` of geometric chains on the critical components `C`, with the total differential
`D = (-1)^λ ∂ + F`: the internal part `(-1)^λ_C ∂_C` on each component
(`TauCeti.BottChainData.internalDifferential`) and the trajectory correspondences `F_CD` between
components (`TauCeti.BottChainData.trajectoryDifferential`). A finite model replaces the chains on
each component by a smaller complex `(N C, ∂'_C)`, typically its homology with zero differential.
This file transfers the Bott differential to the finite model by homological perturbation, and
identifies the transferred differential with the Bott differential of new Bott data on the
components `N C`.

**The diagonal contraction.** Special contractions `c C` of `(M C, ∂_C)` onto `(N C, ∂'_C)`,
rescaled by the signs `(-1)^λ_C` (`TauCeti.LinearSpecialContraction.unitsSMul`), form a
contraction of `(∏_C M C, (-1)^λ ∂)` onto `(∏_C N C, (-1)^λ ∂')`
(`TauCeti.BottChainData.diagonalContraction`). Its homotopy is `h = (-1)^λ_C h_C` on each
component.

**Cascades.** The perturbation lemma transfers the perturbation `F` of the internal differential
through the operator `X = (1 + F h)⁻¹ F`. Its component from `C` to `D` is the
*cascade map* `X_CD : M C → M D` (`TauCeti.BottChainData.cascade`). The inverse is
`Ring.inverse`, so `X` is the perturbation operator only when `1 + F h` is a unit; otherwise it is
the junk value `0`. Every nonconstant trajectory lowers the value of the function, so for values
`v C` with `v C ≤ v D → P_CD = 0` the perturbation `F` is strictly triangular and `1 + F h` is a
unit. Then `X_CD` vanishes unless `v D < v C`
(`TauCeti.BottChainData.cascade_eq_zero`) and satisfies the recursion

`X_CD = F_CD - ∑_E F_ED ((-1)^λ_E h_E) X_CE`

(`TauCeti.BottChainData.cascade_eq_sub_sum`). Unrolling it, `X_CD` is the alternating sum over the
chains `C = E₀, E₁, …, E_m = D` of components of strictly decreasing value of the composites
`F h F ⋯ h F`: a correspondence from `C` to `E₁`, then the contracting homotopy of the chains on
`E₁`, then a correspondence to `E₂`, and so on. At the level of chains they play the role of the
cascades of Frauenfelder's cascade complex, in which flow lines between critical components
alternate with flow lines of auxiliary Morse functions on the components.

**The transferred Bott data.** The transferred differential `(-1)^λ ∂' + p X i` of the perturbation
lemma has the shape of a Bott differential on `∏_C N C`, with the correspondences `p_D X_CD i_C`
and the internal boundaries `∂'`; since it squares to zero, it is the Bott differential of Bott data
on the components `N C` (`TauCeti.BottChainData.transfer`,
`TauCeti.BottChainData.transfer_correspondence`,
`TauCeti.BottChainData.differential_transfer`). These are the genuine transferred data only when
`1 + F h` is a unit; otherwise `X = 0` and they keep only the internal boundaries `∂'`. For values
strictly lowered by the pushforwards, `1 + F h` is a unit and the perturbation lemma gives a
special contraction of the Bott differential `D` on `∏_C M C` onto the transferred differential on
`∏_C N C` (`TauCeti.BottChainData.reduction`), the reduction of the geometric chains to the finite
model.

**The total degree.** Suppose that the chains `M C` and `N C` are graded so that the boundaries
lower the chain degree by one, the pushforward from `C` to `D` shifts it by `d_CD = λ_C - λ_D - 1`,
and the component contractions have inclusion and projection of degree zero and homotopy of
degree one. For values strictly lowered by the pushforwards, the trajectory part `F` and the
perturbation operator `X` then lower the total degree `chain degree + λ_C` by one, so the cascades
shift the chain degree by `d_CD` (`TauCeti.BottChainData.cascade_mem`) and the transferred Bott data
are graded in the same way (`TauCeti.BottChainData.transfer_boundary_mem`,
`TauCeti.BottChainData.transfer_pushforward_mem`). The inclusion, projection and homotopy of the
reduction preserve the total degree, the last raising it by one
(`TauCeti.BottChainData.reduction_incl_mem_totalDegree`,
`TauCeti.BottChainData.reduction_proj_mem_totalDegree`,
`TauCeti.BottChainData.reduction_homotopy_mem_totalDegree`), so the reduction is a homotopy
equivalence from the Bott chain complex of the chains to the Bott chain complex of the finite model
(`TauCeti.BottChainData.reductionHomotopyEquiv`), and the two have isomorphic homology in every
total degree.

**No higher corrections.** If no component both receives and emits trajectories, then the value
`1` on the components emitting trajectories and `0` on the others is lowered by the pushforwards
(`TauCeti.BottChainData.emitValue`), every composite `F_ED h F_CE` vanishes and the cascades are
the correspondences themselves: `X_CD = F_CD` (`TauCeti.BottChainData.cascade_eq_correspondence`).
The transferred Bott data then have the compressed pushforwards `p_D P_CD i_C`
(`TauCeti.BottChainData.transfer_pushforward_eq_comp`): the reduction introduces no higher transfer
corrections.

## Main definitions

* `TauCeti.BottChainData.internalDifferential`, `TauCeti.BottChainData.trajectoryDifferential`:
  the internal and trajectory parts of the Bott differential.
* `TauCeti.BottChainData.diagonalContraction`: the contraction of the internal part assembled from
  contractions of the components.
* `TauCeti.BottChainData.cascade`: the components of the perturbation operator.
* `TauCeti.BottChainData.transfer`: the transferred Bott data on the contracted components.
* `TauCeti.BottChainData.reduction`: the special contraction of the Bott differential onto the
  transferred differential.
* `TauCeti.BottChainData.emitValue`: a value function lowered by the pushforwards when no component
  both receives and emits trajectories.
* `TauCeti.BottChainData.reductionHomotopyEquiv`: the homotopy equivalence of Bott chain complexes
  given by the reduction, for graded chains and contractions.
* `TauCeti.BottChainData.reductionOfTransferEq`,
  `TauCeti.BottChainData.reductionHomotopyEquivOfTransferEq`: the reduction and the homotopy
  equivalence onto given Bott data, typically a finite model, equal to the transferred data.

## Main results

* `TauCeti.BottChainData.internalDifferential_add_trajectoryDifferential`: the Bott differential
  is the sum of its internal and trajectory parts.
* `TauCeti.BottChainData.differential_transfer`: the Bott differential of the transferred data is
  the transferred differential of the perturbation lemma.
* `TauCeti.BottChainData.cascade_eq_zero`, `TauCeti.BottChainData.cascade_eq_sub_sum`: the
  cascades vanish unless the value decreases, and satisfy the cascade recursion.
* `TauCeti.BottChainData.cascade_eq_correspondence`,
  `TauCeti.BottChainData.transfer_pushforward_eq_comp`: without components that both receive and
  emit trajectories, there are no higher transfer corrections.
* `TauCeti.BottChainData.cascade_mem`, `TauCeti.BottChainData.transfer_pushforward_mem`: the
  cascades and the transferred pushforwards shift the chain degree by `d_CD`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4–6.2.5 (the Morse–Bott complex and its homology).
* U. Frauenfelder, *The Arnold–Givental conjecture and moment Floer homology*, International
  Mathematics Research Notices 2004, Appendix A (Morse homology with cascades).
* M. Crainic, *On the perturbation lemma, and deformations*, Section 2 (the perturbation lemma).
-/

public section

open LinearMap

namespace TauCeti.BottChainData

variable {ι R : Type*} [Semiring R] [Fintype ι] {M N : ι → Type*}
  [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] [∀ C, AddCommGroup (N C)] [∀ C, Module R (N C)]
  (B : BottChainData R ι M)

/-! ### The internal and trajectory parts of the Bott differential -/

/-- **The internal part of the Bott differential**: the boundary `(-1)^λ_C ∂_C` of the chains on
each component. -/
def internalDifferential : Module.End R (∀ C, M C) :=
  piMap fun C ↦ (B.rank C : ℤ).negOnePow • B.boundary C

@[simp]
theorem internalDifferential_apply (x : ∀ C, M C) (D : ι) :
    B.internalDifferential x D = (B.rank D : ℤ).negOnePow • B.boundary D (x D) :=
  (rfl)

/-- **The trajectory part of the Bott differential**: the sum of the correspondences `F_CD` from
each component `C` to each component `D`. -/
def trajectoryDifferential : Module.End R (∀ C, M C) :=
  LinearMap.pi fun D ↦ ∑ C, B.correspondence C D ∘ₗ proj C

@[simp]
theorem trajectoryDifferential_apply (x : ∀ C, M C) (D : ι) :
    B.trajectoryDifferential x D = ∑ C, B.correspondence C D (x C) := by
  simp [trajectoryDifferential, LinearMap.sum_apply]

/-- **The Bott differential is the sum of its internal and trajectory parts.** -/
theorem internalDifferential_add_trajectoryDifferential :
    B.internalDifferential + B.trajectoryDifferential = B.differential :=
  LinearMap.ext fun x ↦ funext fun D ↦ by simp

/-- The internal part of the Bott differential squares to zero. -/
theorem internalDifferential_comp_internalDifferential :
    B.internalDifferential ∘ₗ B.internalDifferential = 0 :=
  LinearMap.ext fun x ↦ funext fun D ↦ by
    simp [LinearMapClass.map_smul_of_tower, ← LinearMap.comp_apply (B.boundary D),
      B.boundary_comp_boundary D]

/-- Adding the trajectory part does not change the square of the internal part: both square to
zero. -/
private theorem internalDifferential_add_trajectoryDifferential_comp_self :
    (B.internalDifferential + B.trajectoryDifferential) ∘ₗ
        (B.internalDifferential + B.trajectoryDifferential) =
      B.internalDifferential ∘ₗ B.internalDifferential := by
  rw [internalDifferential_add_trajectoryDifferential, differential_comp_differential,
    internalDifferential_comp_internalDifferential]

/-! ### The diagonal contraction and the cascades -/

variable {dN : ∀ C, Module.End R (N C)} (c : ∀ C, LinearSpecialContraction (B.boundary C) (dN C))

/-- **The diagonal contraction of the Bott complex**: special contractions `c C` of the chains
`(M C, ∂_C)` on the components onto `(N C, ∂'_C)`, rescaled by the signs `(-1)^λ_C`, assemble into
a contraction of the internal part `(-1)^λ ∂` of the Bott differential onto `(-1)^λ ∂'`. -/
def diagonalContraction :
    LinearSpecialContraction B.internalDifferential
      (piMap fun C ↦ (B.rank C : ℤ).negOnePow • dN C) :=
  LinearSpecialContraction.pi fun C ↦ (c C).unitsSMul _

@[simp]
theorem diagonalContraction_incl : (B.diagonalContraction c).incl = piMap fun C ↦ (c C).incl := by
  simp [diagonalContraction]

@[simp]
theorem diagonalContraction_proj : (B.diagonalContraction c).proj = piMap fun C ↦ (c C).proj := by
  simp [diagonalContraction]

@[simp]
theorem diagonalContraction_homotopy :
    (B.diagonalContraction c).homotopy =
      piMap fun C ↦ (B.rank C : ℤ).negOnePow • (c C).homotopy := by
  simp [diagonalContraction]

variable [DecidableEq ι]

/-- The component of the trajectory part from `C` to `D` is the correspondence `F_CD`. -/
theorem proj_comp_trajectoryDifferential_comp_single (C D : ι) :
    proj D ∘ₗ B.trajectoryDifferential ∘ₗ single R M C = B.correspondence C D := by
  refine LinearMap.ext fun y ↦ ?_
  rw [comp_apply, comp_apply, proj_apply, trajectoryDifferential_apply,
    Fintype.sum_eq_single C fun C' hC' ↦ by rw [single_apply, Pi.single_eq_of_ne hC', map_zero],
    single_apply, Pi.single_eq_same]

/-- **The cascade map** from `C` to `D`: the component `X_CD` of the perturbation operator
`X = (1 + F h)⁻¹ F` that transfers the trajectory part `F` of the Bott differential along the
diagonal contraction (`TauCeti.BottChainData.cascade_def`). The inverse is `Ring.inverse`, so
this is the perturbation operator only when `1 + F h` is a unit, and otherwise the junk value `0`.
For values strictly lowered by the pushforwards, `1 + F h` is a unit and the cascade satisfies the
cascade recursion (`TauCeti.BottChainData.cascade_eq_sub_sum`); unrolling it, informally, gives
the alternating sum of the composites `F h F ⋯ h F` along chains of components of decreasing value,
with the signed homotopies `(-1)^λ_E h_E`. -/
noncomputable def cascade (C D : ι) : M C →ₗ[R] M D :=
  proj D ∘ₗ (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ single R M C

theorem cascade_def (C D : ι) :
    B.cascade c C D =
      proj D ∘ₗ (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
        single R M C :=
  (rfl)

/-- The transferred differential has the shape of a Bott differential, with the internal
boundaries `∂'_C` and the correspondences `p_D X_CD i_C`. -/
private theorem perturbedDifferential_apply (x : ∀ C, N C) (D : ι) :
    (B.diagonalContraction c).perturbedDifferential B.trajectoryDifferential x D =
      (B.rank D : ℤ).negOnePow • dN D (x D) +
        ∑ C, (bottCorrespondenceExponent B.rank B.dim C D).negOnePow •
          (bottCorrespondenceExponent B.rank B.dim C D).negOnePow •
            ((c D).proj ∘ₗ B.cascade c C D ∘ₗ (c C).incl) (x C) := by
  simp only [smul_smul, Int.units_mul_self, one_smul]
  have hx : (B.diagonalContraction c).incl x = ∑ C, Pi.single C ((c C).incl (x C)) := by
    conv_lhs => rw [← sum_single_apply M ((B.diagonalContraction c).incl x)]
    simp
  rw [LinearSpecialContraction.perturbedDifferential_def, LinearMap.add_apply, Pi.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, hx, map_sum, diagonalContraction_proj]
  simp only [coe_piMap, Pi.map_apply, Finset.sum_apply, map_sum, LinearMap.comp_apply,
    LinearMap.smul_apply, cascade_def, proj_apply, single_apply]

omit [DecidableEq ι] in
/-- The transferred differential squares to zero. -/
private theorem perturbedDifferential_comp_perturbedDifferential :
    (B.diagonalContraction c).perturbedDifferential B.trajectoryDifferential ∘ₗ
      (B.diagonalContraction c).perturbedDifferential B.trajectoryDifferential = 0 :=
  (B.diagonalContraction c).perturbedDifferential_comp_perturbedDifferential_eq_zero _
    B.internalDifferential_add_trajectoryDifferential_comp_self
    B.internalDifferential_comp_internalDifferential

/-- **The transferred Bott data** on the contracted components `N C`: the internal boundaries
`∂'_C` and the pushforwards `(-1)^g_CD p_D X_CD i_C`, so that the correspondences are the
compressions `p_D X_CD i_C` of the cascades (`TauCeti.BottChainData.transfer_correspondence`).
Its Bott differential is the transferred differential of the perturbation lemma
(`TauCeti.BottChainData.differential_transfer`), which squares to zero. Since `X` is defined
through `Ring.inverse`, these are the genuine transferred data only when `1 + F h` is a unit, for
instance for values strictly lowered by the pushforwards (`TauCeti.BottChainData.reduction`);
otherwise `X = 0` and the pushforwards vanish. -/
noncomputable def transfer : BottChainData R ι N :=
  ofDifferential B.rank B.dim dN
    (fun C D ↦ (bottCorrespondenceExponent B.rank B.dim C D).negOnePow •
      ((c D).proj ∘ₗ B.cascade c C D ∘ₗ (c C).incl))
    ((B.diagonalContraction c).perturbedDifferential B.trajectoryDifferential)
    (fun C ↦ (c C).dN_comp_dN_eq_zero (B.boundary_comp_boundary C))
    (B.perturbedDifferential_apply c) (B.perturbedDifferential_comp_perturbedDifferential c)

@[simp]
theorem transfer_rank : (B.transfer c).rank = B.rank :=
  ofDifferential_rank ..

@[simp]
theorem transfer_dim : (B.transfer c).dim = B.dim :=
  ofDifferential_dim ..

@[simp]
theorem transfer_boundary : (B.transfer c).boundary = dN :=
  ofDifferential_boundary ..

@[simp]
theorem transfer_pushforward (C D : ι) :
    (B.transfer c).pushforward C D = (bottCorrespondenceExponent B.rank B.dim C D).negOnePow •
      ((c D).proj ∘ₗ B.cascade c C D ∘ₗ (c C).incl) := by
  rw [transfer, ofDifferential_pushforward]

/-- **The correspondences of the transferred Bott data** are the compressions `p_D X_CD i_C` of
the cascades. -/
@[simp]
theorem transfer_correspondence (C D : ι) :
    (B.transfer c).correspondence C D = (c D).proj ∘ₗ B.cascade c C D ∘ₗ (c C).incl := by
  rw [correspondence_def, transfer_pushforward, transfer_rank, transfer_dim, smul_smul,
    Int.units_mul_self, one_smul]

/-- **The Bott differential of the transferred data is the transferred differential**
`(-1)^λ ∂' + p X i` of the perturbation lemma. -/
theorem differential_transfer :
    (B.transfer c).differential =
      (B.diagonalContraction c).perturbedDifferential B.trajectoryDifferential :=
  differential_ofDifferential ..

/-! ### Values lowered by the trajectories -/

section Value

variable {α : Type*} [LinearOrder α] (v : ι → α) (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
include hv

/-- The order on the components in which `C < D` when `v D < v C`, along which the trajectory part
of the Bott differential is strictly triangular. -/
private abbrev valueOrder : Preorder ι :=
  Preorder.lift fun C ↦ OrderDual.toDual (v C)

omit [Fintype ι] [DecidableEq ι] hv in
/-- In the value order, `C < D` exactly when `v D < v C`. -/
private theorem valueOrder_lt_iff {C D : ι} :
    letI := valueOrder v
    C < D ↔ v D < v C :=
  Iff.rfl

omit hv in
/-- The coordinate idempotents of `∏_C M C`. -/
private theorem completeOrthogonalIdempotents :
    CompleteOrthogonalIdempotents fun C ↦ (single R M C ∘ₗ proj C : Module.End R (∀ C, M C)) :=
  completeOrthogonalIdempotents_single_comp_proj R M

/-- The trajectory part of the Bott differential is strictly triangular for the value order. -/
private theorem isStrictlyTriangular_trajectoryDifferential :
    letI := valueOrder v
    IsStrictlyTriangular (fun C ↦ (single R M C ∘ₗ proj C : Module.End R (∀ C, M C)))
      B.trajectoryDifferential := by
  let := valueOrder v
  refine isStrictlyTriangular_iff.2 fun C D hCD ↦ LinearMap.ext fun x ↦ ?_
  have h := LinearMap.congr_fun (B.proj_comp_trajectoryDifferential_comp_single C D) (x C)
  rw [valueOrder_lt_iff, not_lt] at hCD
  rw [correspondence_def, hv C D hCD, smul_zero, LinearMap.zero_apply] at h
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, proj_apply] at h ⊢
  rw [h, map_zero, LinearMap.zero_apply]

omit [DecidableEq ι] in
/-- `1 + F h` is invertible: `F h` is strictly triangular, hence nilpotent. -/
private theorem isUnit_one_add_mul_homotopy :
    IsUnit (1 + B.trajectoryDifferential * (B.diagonalContraction c).homotopy) := by
  classical
  let := valueOrder v
  exact (B.diagonalContraction c).isUnit_one_add_mul_homotopy_of_isStrictlyTriangular _
    completeOrthogonalIdempotents
    (LinearSpecialContraction.commute_single_comp_proj_pi_homotopy _)
    (B.isStrictlyTriangular_trajectoryDifferential v hv)

/-- **The reduction of the Bott differential to the finite model.** For values strictly lowered by
the pushforwards, the perturbation lemma turns the diagonal contraction into a special contraction
of the Bott differential `D` on `∏_C M C` onto the transferred differential, the Bott differential
of the transferred data. This is a contraction of ungraded endomorphisms; for graded chains and
contractions it preserves the total degree and is a homotopy equivalence of Bott chain complexes
(`TauCeti.BottChainData.reductionHomotopyEquiv`). -/
noncomputable def reduction :
    LinearSpecialContraction B.differential (B.transfer c).differential :=
  ((B.diagonalContraction c).perturb B.trajectoryDifferential
    B.internalDifferential_add_trajectoryDifferential_comp_self
    (B.isUnit_one_add_mul_homotopy c v hv)).copy _ _ _
    B.internalDifferential_add_trajectoryDifferential (B.differential_transfer c).symm rfl rfl rfl

/-- The inclusion of the reduction is `i - h X i`. -/
@[simp]
theorem reduction_incl :
    (B.reduction c v hv).incl = (B.diagonalContraction c).incl -
      (B.diagonalContraction c).homotopy ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).incl := by
  rw [reduction, LinearSpecialContraction.copy_incl, LinearSpecialContraction.perturb_incl]

/-- The projection of the reduction is `p - p X h`. -/
@[simp]
theorem reduction_proj :
    (B.reduction c v hv).proj = (B.diagonalContraction c).proj -
      (B.diagonalContraction c).proj ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).homotopy := by
  rw [reduction, LinearSpecialContraction.copy_proj, LinearSpecialContraction.perturb_proj]

/-- The homotopy of the reduction is `h - h X h`. -/
@[simp]
theorem reduction_homotopy :
    (B.reduction c v hv).homotopy = (B.diagonalContraction c).homotopy -
      (B.diagonalContraction c).homotopy ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).homotopy := by
  rw [reduction, LinearSpecialContraction.copy_homotopy, LinearSpecialContraction.perturb_homotopy]

section TransferEq

variable {B' : BottChainData R ι N} (h : B.transfer c = B')

/-- **The reduction onto known Bott data.** If the transferred Bott data are some given Bott data
`B'`, typically a finite model, the reduction `TauCeti.BottChainData.reduction` is a special
contraction of the Bott differential of `B` onto that of `B'`, with the same inclusion, projection
and homotopy. -/
noncomputable def reductionOfTransferEq : LinearSpecialContraction B.differential B'.differential :=
  (B.reduction c v hv).copy _ _ _ rfl (by rw [h]) rfl rfl rfl

/-- The inclusion of the reduction onto known Bott data is that of the reduction. -/
@[simp]
theorem reductionOfTransferEq_incl :
    (B.reductionOfTransferEq c v hv h).incl = (B.reduction c v hv).incl :=
  LinearSpecialContraction.copy_incl ..

/-- The projection of the reduction onto known Bott data is that of the reduction. -/
@[simp]
theorem reductionOfTransferEq_proj :
    (B.reductionOfTransferEq c v hv h).proj = (B.reduction c v hv).proj :=
  LinearSpecialContraction.copy_proj ..

/-- The homotopy of the reduction onto known Bott data is that of the reduction. -/
@[simp]
theorem reductionOfTransferEq_homotopy :
    (B.reductionOfTransferEq c v hv h).homotopy = (B.reduction c v hv).homotopy :=
  LinearSpecialContraction.copy_homotopy ..

end TransferEq

/-- **Cascades lower the value**: the cascade map from `C` to `D` vanishes unless `v D < v C`. -/
theorem cascade_eq_zero {C D : ι} (h : v C ≤ v D) : B.cascade c C D = 0 := by
  let := valueOrder v
  have hX := ((B.diagonalContraction c).isStrictlyTriangular_perturbationSeries _
    completeOrthogonalIdempotents
    (LinearSpecialContraction.commute_single_comp_proj_pi_homotopy _)
    (B.isStrictlyTriangular_trajectoryDifferential v hv)).mul_mul_eq_zero
      ((valueOrder_lt_iff v).not.2 (not_lt.2 h))
  refine LinearMap.ext fun y ↦ ?_
  have h := congr_fun (LinearMap.congr_fun hX (Pi.single C y)) D
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, proj_apply, single_apply,
    Pi.single_eq_same, LinearMap.zero_apply, Pi.zero_apply] at h
  simpa [cascade_def] using h

/-- **The cascade recursion**: `X_CD = F_CD - ∑_E F_ED ((-1)^λ_E h_E) X_CE`. Unrolling it writes
`X_CD` as the alternating sum, over the chains `C = E₀, E₁, …, E_m = D` of components of strictly
decreasing value, of the composites of the correspondences `F` interleaved with the signed
homotopies of the intermediate components. -/
theorem cascade_eq_sub_sum (C D : ι) :
    B.cascade c C D = B.correspondence C D -
      ∑ E, B.correspondence E D ∘ₗ ((B.rank E : ℤ).negOnePow • (c E).homotopy) ∘ₗ
        B.cascade c C E := by
  refine LinearMap.ext fun y ↦ ?_
  -- the fixed-point equation `F h X = F - X` of the perturbation operator, applied to `y` on `C`
  -- and read on `D`
  have h := congr_fun (LinearMap.congr_fun
    ((B.diagonalContraction c).comp_homotopy_comp_perturbationSeries _
      (B.isUnit_one_add_mul_homotopy c v hv)) (Pi.single C y)) D
  have hF := LinearMap.congr_fun (B.proj_comp_trajectoryDifferential_comp_single C D) y
  simp only [LinearMap.comp_apply, proj_apply, single_apply] at hF
  rw [LinearMap.sub_apply, Pi.sub_apply, hF] at h
  simp only [LinearMap.comp_apply, trajectoryDifferential_apply, diagonalContraction_homotopy,
    coe_piMap, Pi.map_apply] at h
  simp only [cascade_def, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    proj_apply, single_apply]
  rw [h]
  abel

end Value

/-! ### Components that do not both receive and emit trajectories -/

section ReceiveOrEmit

omit [Fintype ι] [DecidableEq ι] in
/-- **A value function when no component both receives and emits trajectories**: `1` on the
components emitting some trajectory and `0` on the others. It is lowered by the pushforwards
(`TauCeti.BottChainData.pushforward_eq_zero_of_emitValue_le`). -/
noncomputable def emitValue (E : ι) : ℕ :=
  open scoped Classical in if ∀ D, B.pushforward E D = 0 then 0 else 1

omit [DecidableEq ι] in
/-- `TauCeti.BottChainData.emitValue` vanishes exactly on the components emitting no
trajectories. -/
@[simp]
theorem emitValue_eq_zero_iff {E : ι} : B.emitValue E = 0 ↔ ∀ D, B.pushforward E D = 0 := by
  rw [emitValue]
  split_ifs with h <;> simp_all

omit [DecidableEq ι] in
/-- `TauCeti.BottChainData.emitValue` is `1` exactly on the components emitting some
trajectory. -/
@[simp]
theorem emitValue_eq_one_iff {E : ι} : B.emitValue E = 1 ↔ ∃ D, B.pushforward E D ≠ 0 := by
  rw [emitValue]
  split_ifs with h <;> simp_all

variable (hE : ∀ E, (∀ C, B.pushforward C E = 0) ∨ ∀ D, B.pushforward E D = 0)
include hE

omit [DecidableEq ι] in
/-- If no component both receives and emits trajectories, the pushforwards lower
`TauCeti.BottChainData.emitValue`. -/
theorem pushforward_eq_zero_of_emitValue_le (C D : ι) (h : B.emitValue C ≤ B.emitValue D) :
    B.pushforward C D = 0 := by
  classical
  by_cases hC : ∀ D, B.pushforward C D = 0
  · exact hC D
  · have hD : ¬∀ D', B.pushforward D D' = 0 := fun hD ↦ by
      rw [← emitValue_eq_zero_iff] at hC hD
      omega
    exact (hE D).resolve_right hD C

/-- **No higher transfer corrections.** If no component both receives and emits trajectories,
the cascade maps are the correspondences themselves. -/
theorem cascade_eq_correspondence (C D : ι) : B.cascade c C D = B.correspondence C D := by
  have hv := B.pushforward_eq_zero_of_emitValue_le hE
  rw [B.cascade_eq_sub_sum c _ hv, sub_eq_self]
  refine Finset.sum_eq_zero fun E _ ↦ ?_
  rcases hE E with h | h
  · -- `E` receives no trajectories, so the cascades into `E` vanish
    have hF (C' : ι) : B.correspondence C' E = 0 := by rw [correspondence_def, h, smul_zero]
    rw [B.cascade_eq_sub_sum c _ hv, hF, zero_sub, neg_eq_zero.2 (Finset.sum_eq_zero fun _ _ ↦ by
      rw [hF, zero_comp]), comp_zero, comp_zero]
  · rw [correspondence_def, h, smul_zero, zero_comp]

/-- **The transferred pushforwards without higher corrections.** If no component both receives
and emits trajectories, the pushforwards of the transferred Bott data are the compressions
`p_D P_CD i_C` of the pushforwards along the component contractions. -/
theorem transfer_pushforward_eq_comp (C D : ι) :
    (B.transfer c).pushforward C D = (c D).proj ∘ₗ B.pushforward C D ∘ₗ (c C).incl := by
  rw [transfer_pushforward, B.cascade_eq_correspondence c hE, correspondence_def, smul_comp,
    comp_smul, smul_smul, Int.units_mul_self, one_smul]

end ReceiveOrEmit

end TauCeti.BottChainData

/-! ### The total degree -/

namespace TauCeti.BottChainData

open LinearMap

variable {ι R : Type*} [Ring R] [Fintype ι] [DecidableEq ι] {M N : ι → Type*}
  [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] [∀ C, AddCommGroup (N C)] [∀ C, Module R (N C)]
  (B : BottChainData R ι M) {dN : ∀ C, Module.End R (N C)}
  (c : ∀ C, LinearSpecialContraction (B.boundary C) (dN C))
  {α : Type*} [LinearOrder α] (v : ι → α) (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
  {S : ∀ C, ℤ → Submodule R (M C)} {T : ∀ C, ℤ → Submodule R (N C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hincl : ∀ C j, ∀ y ∈ T C j, (c C).incl y ∈ S C j)
  (hproj : ∀ C j, ∀ x ∈ S C j, (c C).proj x ∈ T C j)
  (hhomotopy : ∀ C j, ∀ x ∈ S C j, (c C).homotopy x ∈ S C (j + 1))

omit [DecidableEq ι] in
include hpushforward in
/-- The trajectory part of the Bott differential lowers the total degree by one. -/
private theorem isHomogeneous_trajectoryDifferential :
    IsHomogeneous B.trajectoryDifferential (B.totalDegree S) (B.totalDegree S) (-1) := by
  refine isHomogeneous_def.2 fun k x hx ↦ ?_
  rw [mem_totalDegree_iff] at hx ⊢
  intro D
  rw [trajectoryDifferential_apply]
  refine sum_mem fun C _ ↦ ?_
  rw [correspondence_apply, Units.smul_def]
  refine zsmul_mem ?_ _
  convert hpushforward C D _ _ (hx C) using 2
  rw [bottDegreeShift_def]
  ring

include hincl in
/-- The inclusion of the diagonal contraction preserves the total degree. -/
private theorem isHomogeneous_diagonalContraction_incl :
    IsHomogeneous (B.diagonalContraction c).incl ((B.transfer c).totalDegree T)
      (B.totalDegree S) 0 := by
  refine isHomogeneous_def.2 fun k y hy ↦ ?_
  simp only [mem_totalDegree_iff, transfer_rank, add_zero, diagonalContraction_incl, coe_piMap,
    Pi.map_apply] at hy ⊢
  exact fun C ↦ hincl C _ _ (hy C)

include hproj in
/-- The projection of the diagonal contraction preserves the total degree. -/
private theorem isHomogeneous_diagonalContraction_proj :
    IsHomogeneous (B.diagonalContraction c).proj (B.totalDegree S)
      ((B.transfer c).totalDegree T) 0 := by
  refine isHomogeneous_def.2 fun k x hx ↦ ?_
  simp only [mem_totalDegree_iff, transfer_rank, add_zero, diagonalContraction_proj, coe_piMap,
    Pi.map_apply] at hx ⊢
  exact fun C ↦ hproj C _ _ (hx C)

omit [DecidableEq ι] in
include hhomotopy in
/-- The homotopy of the diagonal contraction raises the total degree by one, stated at degree
`-(-1)` as the perturbation lemmas for a perturbation of degree `-1` take it. -/
private theorem isHomogeneous_diagonalContraction_homotopy :
    IsHomogeneous (B.diagonalContraction c).homotopy (B.totalDegree S) (B.totalDegree S)
      (-(-1)) := by
  refine isHomogeneous_def.2 fun k x hx ↦ ?_
  simp only [mem_totalDegree_iff, diagonalContraction_homotopy, coe_piMap, Pi.map_apply,
    LinearMap.smul_apply, Units.smul_def] at hx ⊢
  refine fun C ↦ zsmul_mem ?_ _
  convert hhomotopy C _ _ (hx C) using 2
  ring

omit [DecidableEq ι] in
include hv hpushforward hhomotopy in
/-- The perturbation operator lowers the total degree by one. -/
private theorem isHomogeneous_perturbationSeries :
    IsHomogeneous ((B.diagonalContraction c).perturbationSeries B.trajectoryDifferential)
      (B.totalDegree S) (B.totalDegree S) (-1) := by
  classical
  let := valueOrder v
  -- `F h` is strictly triangular for the value order, hence nilpotent
  have hnil : (B.trajectoryDifferential * (B.diagonalContraction c).homotopy) ^ Fintype.card ι =
      0 :=
    ((B.isStrictlyTriangular_trajectoryDifferential v hv).mul_of_forall_commute
      (LinearSpecialContraction.commute_single_comp_proj_pi_homotopy _)).pow_card_eq_zero
      completeOrthogonalIdempotents
  exact (B.diagonalContraction c).isHomogeneous_perturbationSeries
    (B.isHomogeneous_trajectoryDifferential hpushforward)
    (B.isHomogeneous_diagonalContraction_homotopy c hhomotopy)
    fun z ↦ ⟨Fintype.card ι, by rw [hnil, LinearMap.zero_apply]⟩

include hv hpushforward hhomotopy in
/-- **The cascades shift the chain degree by `d_CD = λ_C - λ_D - 1`**, as the pushforwards do,
when the homotopies of the component contractions raise it by one and the values are lowered by
the pushforwards. -/
theorem cascade_mem {C D : ι} {j : ℤ} {x : M C} (hx : x ∈ S C j) :
    B.cascade c C D x ∈ S D (j + bottDegreeShift B.rank C D) := by
  have hsingle : Pi.single C x ∈ B.totalDegree S (j + B.rank C) := by
    rw [mem_totalDegree_iff]
    intro E
    rcases eq_or_ne E C with rfl | hE
    · simpa using hx
    · simp [Pi.single_eq_of_ne hE]
  have h := (B.mem_totalDegree_iff S).1
    ((B.isHomogeneous_perturbationSeries c v hv hpushforward hhomotopy).map_mem hsingle) D
  rw [cascade_def, LinearMap.comp_apply, LinearMap.comp_apply, single_apply, proj_apply]
  convert h using 2
  rw [bottDegreeShift_def]
  ring

include hv hpushforward hincl hproj hhomotopy in
/-- **The transferred pushforwards shift the chain degree by `d_CD`**, when the component
contractions preserve the gradings and the values are lowered by the pushforwards. -/
theorem transfer_pushforward_mem {C D : ι} {j : ℤ} {y : N C} (hy : y ∈ T C j) :
    (B.transfer c).pushforward C D y ∈ T D (j + bottDegreeShift (B.transfer c).rank C D) := by
  rw [transfer_pushforward, transfer_rank, LinearMap.smul_apply, Units.smul_def]
  exact zsmul_mem (hproj D _ _ (B.cascade_mem c v hv hpushforward hhomotopy (hincl C j y hy))) _

include hboundary hincl hproj in
/-- **The transferred boundaries lower the chain degree by one**, when the component contractions
preserve the gradings: the boundary of the retract is `p ∂ i`. -/
theorem transfer_boundary_mem {C : ι} {j : ℤ} {y : N C} (hy : y ∈ T C j) :
    (B.transfer c).boundary C y ∈ T C (j - 1) := by
  rw [transfer_boundary, ← (c C).proj_incl_apply y, ← (c C).proj_dM_apply]
  exact hproj C _ _ (hboundary C _ _ (hincl C _ _ hy))

include hv hpushforward hincl hhomotopy in
/-- The inclusion of the reduction preserves the total degree. -/
theorem reduction_incl_mem_totalDegree {k : ℤ} {y : ∀ C, N C}
    (hy : y ∈ (B.transfer c).totalDegree T k) :
    (B.reduction c v hv).incl y ∈ B.totalDegree S k := by
  rw [reduction, LinearSpecialContraction.copy_incl]
  simpa only [add_zero] using ((B.diagonalContraction c).isHomogeneous_perturb_incl
    (B.isHomogeneous_diagonalContraction_incl c hincl)
    (B.isHomogeneous_diagonalContraction_homotopy c hhomotopy)
    (B.isHomogeneous_perturbationSeries c v hv hpushforward hhomotopy) _ _).map_mem hy

include hv hpushforward hproj hhomotopy in
/-- The projection of the reduction preserves the total degree. -/
theorem reduction_proj_mem_totalDegree {k : ℤ} {x : ∀ C, M C} (hx : x ∈ B.totalDegree S k) :
    (B.reduction c v hv).proj x ∈ (B.transfer c).totalDegree T k := by
  rw [reduction, LinearSpecialContraction.copy_proj]
  simpa only [add_zero] using ((B.diagonalContraction c).isHomogeneous_perturb_proj
    (B.isHomogeneous_diagonalContraction_proj c hproj)
    (B.isHomogeneous_diagonalContraction_homotopy c hhomotopy)
    (B.isHomogeneous_perturbationSeries c v hv hpushforward hhomotopy) _ _).map_mem hx

include hv hpushforward hhomotopy in
/-- The homotopy of the reduction raises the total degree by one. -/
theorem reduction_homotopy_mem_totalDegree {k : ℤ} {x : ∀ C, M C} (hx : x ∈ B.totalDegree S k) :
    (B.reduction c v hv).homotopy x ∈ B.totalDegree S (k + 1) := by
  rw [reduction, LinearSpecialContraction.copy_homotopy]
  simpa only [neg_neg] using ((B.diagonalContraction c).isHomogeneous_perturb_homotopy
    (B.isHomogeneous_diagonalContraction_homotopy c hhomotopy)
    (B.isHomogeneous_perturbationSeries c v hv hpushforward hhomotopy) _ _).map_mem hx

end TauCeti.BottChainData

/-! ### The reduction as a homotopy equivalence of Bott chain complexes -/

namespace TauCeti.BottChainData

open CategoryTheory

universe v

variable {ι R : Type*} [Ring R] [Fintype ι] [DecidableEq ι] {M N : ι → Type v}
  [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] [∀ C, AddCommGroup (N C)] [∀ C, Module R (N C)]
  (B : BottChainData R ι M) {dN : ∀ C, Module.End R (N C)}
  (c : ∀ C, LinearSpecialContraction (B.boundary C) (dN C))
  {α : Type*} [LinearOrder α] (v : ι → α) (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
  {S : ∀ C, ℤ → Submodule R (M C)} {T : ∀ C, ℤ → Submodule R (N C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hincl : ∀ C j, ∀ y ∈ T C j, (c C).incl y ∈ S C j)
  (hproj : ∀ C j, ∀ x ∈ S C j, (c C).proj x ∈ T C j)
  (hhomotopy : ∀ C j, ∀ x ∈ S C j, (c C).homotopy x ∈ S C (j + 1))

/-- **The reduction of the Bott chain complex to the finite model.** For values strictly lowered by
the pushforwards and gradings in which the boundaries lower the chain degree by one, the
pushforward from `C` to `D` shifts it by `d_CD` and the component contractions `c C` have
inclusion and projection of degree zero and homotopy of degree one, the reduction
`TauCeti.BottChainData.reduction` is a homotopy equivalence from the Bott chain complex of `B` to
that of the transferred Bott data: its projection is a chain map to the transferred complex, its
inclusion a chain map back, the projection retracts the inclusion, and the homotopy of the
reduction contracts the other composite. -/
noncomputable def reductionHomotopyEquiv :
    HomotopyEquiv (B.chainComplex hboundary hpushforward)
      ((B.transfer c).chainComplex
        (fun _ _ _ hy ↦ B.transfer_boundary_mem c hboundary hincl hproj hy)
        (fun _ _ _ _ hy ↦ B.transfer_pushforward_mem c v hv hpushforward hincl hproj hhomotopy hy))
    where
  hom := B.chainComplexHom (B.transfer c) _ _ _ _ (B.reduction c v hv).proj
    (fun _ _ hx ↦ B.reduction_proj_mem_totalDegree c v hv hpushforward hproj hhomotopy hx)
    (fun _ x _ ↦ ((B.reduction c v hv).proj_dM_apply x).symm)
  inv := (B.transfer c).chainComplexHom B _ _ _ _ (B.reduction c v hv).incl
    (fun _ _ hy ↦ B.reduction_incl_mem_totalDegree c v hv hpushforward hincl hhomotopy hy)
    (fun _ y _ ↦ (B.reduction c v hv).dM_incl_apply y)
  homotopyHomInvId :=
    (Homotopy.ofEq (chainComplexHom_comp_chainComplexHom ..)).trans <|
      (B.chainComplexHomotopy B _ _ _ _
        (f := (B.reduction c v hv).incl ∘ₗ (B.reduction c v hv).proj) (g := LinearMap.id)
        (-(B.reduction c v hv).homotopy) (fun _ _ hx ↦ hx) (fun _ _ _ ↦ rfl)
        (fun _ _ hx ↦
          neg_mem (B.reduction_homotopy_mem_totalDegree c v hv hpushforward hhomotopy hx))
        fun _ x _ ↦ by
          rw [LinearMap.comp_apply, (B.reduction c v hv).incl_proj_apply, LinearMap.neg_apply,
            LinearMap.neg_apply, map_neg, LinearMap.id_apply]
          abel).trans
      (Homotopy.ofEq (B.chainComplexHom_id hboundary hpushforward))
  homotopyInvHomId := Homotopy.ofEq <| by
    simp only [chainComplexHom_comp_chainComplexHom, LinearContraction.proj_comp_incl,
      chainComplexHom_id]

/-- The chain map from the Bott chain complex to the transferred one is the projection of the
reduction on chains. -/
@[simp]
theorem reductionHomotopyEquiv_hom_f_apply (k : ℤ) (x : B.totalDegree S k) :
    (((B.reductionHomotopyEquiv c v hv hboundary hpushforward hincl hproj hhomotopy).hom.f k).hom
        x : (B.transfer c).totalDegree T k).val = (B.reduction c v hv).proj x.val :=
  chainComplexHom_f_apply ..

/-- The chain map from the transferred Bott chain complex back to that of `B` is the inclusion of
the reduction on chains. -/
@[simp]
theorem reductionHomotopyEquiv_inv_f_apply (k : ℤ) (y : (B.transfer c).totalDegree T k) :
    (((B.reductionHomotopyEquiv c v hv hboundary hpushforward hincl hproj hhomotopy).inv.f k).hom
        y : B.totalDegree S k).val = (B.reduction c v hv).incl y.val :=
  chainComplexHom_f_apply ..

/-- The homotopy contracting the composite of the inclusion after the projection is, from total
degree `i` to total degree `j = i + 1`, the negative of the homotopy of the reduction on chains. -/
theorem reductionHomotopyEquiv_homotopyHomInvId_hom_apply {i j : ℤ} (hij : i + 1 = j)
    (x : (B.chainComplex hboundary hpushforward).X i) :
    ((((B.reductionHomotopyEquiv c v hv hboundary hpushforward hincl hproj
        hhomotopy).homotopyHomInvId.hom i j).hom x : B.totalDegree S j)).val =
      -(B.reduction c v hv).homotopy (x : B.totalDegree S i).val := by
  simp only [reductionHomotopyEquiv, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply,
    zero_add, add_zero]
  exact B.chainComplexHomotopy_hom_apply B hboundary hpushforward hboundary hpushforward _ _ _ _
    _ hij x

section TransferEq

variable {B' : BottChainData R ι N} (h : B.transfer c = B')
  (hboundary' : ∀ C j, ∀ y ∈ T C j, B'.boundary C y ∈ T C (j - 1))
  (hpushforward' : ∀ C D j, ∀ y ∈ T C j,
    B'.pushforward C D y ∈ T D (j + bottDegreeShift B'.rank C D))

/-- **The reduction of the Bott chain complex onto known Bott data.** Under the hypotheses of
`TauCeti.BottChainData.reductionHomotopyEquiv`, if the transferred Bott data are some given Bott
data `B'`, typically a finite model, graded in the same way, the reduction is a homotopy
equivalence from the Bott chain complex of `B` to that of `B'`. Its chain maps are the projection
and inclusion of `TauCeti.BottChainData.reductionOfTransferEq`. -/
noncomputable def reductionHomotopyEquivOfTransferEq :
    HomotopyEquiv (B.chainComplex hboundary hpushforward)
      (B'.chainComplex hboundary' hpushforward') :=
  (B.reductionHomotopyEquiv c v hv hboundary hpushforward hincl hproj hhomotopy).trans <|
    HomotopyEquiv.ofIso <|
      (B.transfer c).chainComplexIsoOfLinearEquiv B' _ _ hboundary' hpushforward'
        (LinearEquiv.refl R _) (fun k ↦ by subst h; exact Submodule.map_id _)
        (fun x ↦ by rw [h, LinearEquiv.refl_apply, LinearEquiv.refl_apply])

/-- The chain map from the Bott chain complex of `B` to that of `B'` is the projection of the
reduction on chains. -/
@[simp]
theorem reductionHomotopyEquivOfTransferEq_hom_f_apply (k : ℤ) (x : B.totalDegree S k) :
    (((B.reductionHomotopyEquivOfTransferEq c v hv hboundary hpushforward hincl hproj hhomotopy h
        hboundary' hpushforward').hom.f k).hom x : B'.totalDegree T k).val =
      (B.reductionOfTransferEq c v hv h).proj x.val := by
  simp only [reductionHomotopyEquivOfTransferEq, HomotopyEquiv.trans_hom, HomotopyEquiv.ofIso,
    HomologicalComplex.comp_f, ModuleCat.hom_comp]
  rw [reductionOfTransferEq_proj,
    ← B.reductionHomotopyEquiv_hom_f_apply c v hv hboundary hpushforward hincl hproj hhomotopy k x]
  -- What remains is definitional, which `rw` cannot see through (the chains of the complexes
  -- are only definitionally the total-degree submodules): the isomorphism is
  -- `LinearEquiv.refl` on chains, which is the identity by definition.
  exact (B.transfer c).chainComplexIsoOfLinearEquiv_hom_f_apply B' _ _ _ _ _ _ _ k _

/-- The chain map from the Bott chain complex of `B'` to that of `B` is the inclusion of the
reduction on chains. -/
@[simp]
theorem reductionHomotopyEquivOfTransferEq_inv_f_apply (k : ℤ) (y : B'.totalDegree T k) :
    (((B.reductionHomotopyEquivOfTransferEq c v hv hboundary hpushforward hincl hproj hhomotopy h
        hboundary' hpushforward').inv.f k).hom y : B.totalDegree S k).val =
      (B.reductionOfTransferEq c v hv h).incl y.val := by
  simp only [reductionHomotopyEquivOfTransferEq, HomotopyEquiv.trans_inv, HomotopyEquiv.ofIso,
    HomologicalComplex.comp_f, ModuleCat.hom_comp]
  rw [reductionOfTransferEq_incl]
  -- As above, the inverse of the isomorphism is `(LinearEquiv.refl R _).symm` on chains, which is
  -- the identity by definition.
  exact (B.reductionHomotopyEquiv_inv_f_apply c v hv hboundary hpushforward hincl hproj hhomotopy k
    _).trans (congrArg _ ((B.transfer c).chainComplexIsoOfLinearEquiv_inv_f_apply B' _ _ _ _ _ _ _
      k _))

end TransferEq

end TauCeti.BottChainData
