/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Pi
public import TauCeti.Algebra.Homology.Contraction.Perturbation.Triangular
public import TauCeti.Geometry.Manifold.Morse.Bott.Complex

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
model. This is a contraction of ungraded modules with
endomorphisms: its compatibility with the total-degree grading of the Bott complex is not
addressed here.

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
of the transferred data. This is a contraction of ungraded endomorphisms; its compatibility with
the total-degree grading is not addressed here. -/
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
