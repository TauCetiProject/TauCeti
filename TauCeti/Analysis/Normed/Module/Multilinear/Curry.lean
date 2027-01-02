/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Reindexing and currying continuous multilinear maps

Mathlib's `ContinuousMultilinearMap.domDomCongrₗᵢ` packages the reindexing of the arguments of a
continuous multilinear map along an equivalence of index types as a linear isometric equivalence,
and `continuousMultilinearCurryLeftEquiv` packages `ContinuousMultilinearMap.curryLeft` the same
way. This file records the evaluation lemmas identifying these equivalences with the underlying
operations, and how joining the last variable with Mathlib's
`continuousMultilinearCurryRightEquiv'` interacts with separating the first one.

Separating the last variable of a continuous multilinear map with
`ContinuousMultilinearMap.curryRight` preserves distances, so it is `1`-Lipschitz; it also
sends `0` to `0`.

For a fixed vector `h`, evaluating an `(m + 1)`-linear map `M` with `h` in the last argument,
`M ↦ (v ↦ M (v₁, …, v_m, h))`, is a continuous linear map from `(m + 1)`-linear maps to `m`-linear
maps with operator norm at most `‖h‖`. It commutes with fixing the first argument by
`ContinuousMultilinearMap.curryLeft`. This is the operation that turns the `(m + 1)`-st
derivative of a map into the `m`-th derivative of its directional derivative in the direction
`h`, with `h` in the last slot.

## Main declarations

* `ContinuousMultilinearMap.domDomCongrₗᵢ_apply`: `domDomCongrₗᵢ` applied to a map is
  `ContinuousMultilinearMap.domDomCongr`.
* `ContinuousMultilinearMap.edist_curryRight` and
  `ContinuousMultilinearMap.lipschitzWith_curryRight`: separating the last variable preserves
  distances.
* `ContinuousMultilinearMap.curryRight_zero`: separating the last variable of `0` gives `0`.
* `ContinuousMultilinearMap.curryLeft_continuousMultilinearCurryRightEquiv'_symm`: separating the
  first variable commutes with joining the last one.
* `continuousMultilinearCurryLeftEquiv_eq_curryLeft`: `continuousMultilinearCurryLeftEquiv`
  applied to a map is `ContinuousMultilinearMap.curryLeft`.
* `ContinuousLinearMap.compContinuousMultilinearMap_curryLeft`: separating the first variable
  commutes with postcomposition by a continuous linear map.
* `ContinuousLinearMap.continuousMultilinearCurryLeftEquiv_symm_comp_compL` and
  `ContinuousLinearMap.continuousMultilinearCurryFin1_symm_comp_compL`: joining the first
  variable commutes with postcomposition by a continuous linear map.
* `ContinuousLinearMap.compContinuousMultilinearMapL_comp_continuousMultilinearCurryFin0_symm`:
  postcomposition by a continuous linear map commutes with the identification of `0`-multilinear
  maps with constants, as an identity of continuous linear maps.
* `TauCeti.continuousMultilinearCurryFin2`: the currying linear isometry from continuous
  `2`-multilinear maps to curried continuous bilinear maps, together with its evaluation lemmas
  (`TauCeti.continuousMultilinearCurryFin2_apply`,
  `TauCeti.continuousMultilinearCurryFin2_symm_apply`) and the left currying of the `1`- and
  `2`-variable inverse curryings
  (`ContinuousLinearMap.curryLeft_continuousMultilinearCurryFin1_symm`,
  `ContinuousLinearMap.curryLeft_continuousMultilinearCurryFin2_symm`).
* `ContinuousMultilinearMap.applyLastL`: evaluation with `h` in the last argument, as a
  continuous linear map; `ContinuousMultilinearMap.norm_applyLastL_le` bounds its operator norm
  by `‖h‖`, so it is `‖h‖`-Lipschitz (`ContinuousMultilinearMap.lipschitzWith_applyLastL`), and
  `ContinuousMultilinearMap.applyLastL_comp_curryLeft` says it commutes with `curryLeft`.
* `ContinuousMultilinearMap.apply_const_eq_curryLeft`: on the diagonal `(h, …, h)`, a map agrees
  with its left currying at `h`.
-/

public section

namespace ContinuousMultilinearMap

section domDomCongr

variable {𝕜 ι ι' E F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [Fintype ι']
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Evaluation of the isometric reindexing of continuous multilinear maps. -/
@[simp]
theorem domDomCongrₗᵢ_apply (σ : ι ≃ ι') (g : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) :
    domDomCongrₗᵢ 𝕜 E F σ g = g.domDomCongr σ :=
  rfl

end domDomCongr

section curryRight

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {n : ℕ} {Ei : Fin (n + 1) → Type*} [∀ i, NormedAddCommGroup (Ei i)]
  [∀ i, NormedSpace 𝕜 (Ei i)]

/-- Separating the last variable of the zero multilinear map gives the zero map. -/
@[simp]
theorem curryRight_zero : (0 : ContinuousMultilinearMap 𝕜 Ei G).curryRight = 0 :=
  (continuousMultilinearCurryRightEquiv 𝕜 Ei G).map_zero

/-- Separating the last variable of a continuous multilinear map preserves distances. -/
@[simp]
theorem edist_curryRight (f g : ContinuousMultilinearMap 𝕜 Ei G) :
    edist f.curryRight g.curryRight = edist f g :=
  (continuousMultilinearCurryRightEquiv 𝕜 Ei G).edist_map f g

/-- Separating the last variable of a continuous multilinear map is `1`-Lipschitz. -/
theorem lipschitzWith_curryRight :
    LipschitzWith 1 fun f : ContinuousMultilinearMap 𝕜 Ei G ↦ f.curryRight :=
  LipschitzWith.of_edist_le fun f g ↦ (edist_curryRight f g).le

end curryRight

end ContinuousMultilinearMap

section CurryRight

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Separating the first variable commutes with joining the last one: for an `(n + 1)`-multilinear
map `M` with values in `E →L[𝕜] F`, the first variable of the `(n + 2)`-multilinear map obtained by
joining the last variable of `M` may be separated before the join. -/
theorem ContinuousMultilinearMap.curryLeft_continuousMultilinearCurryRightEquiv'_symm {n : ℕ}
    (M : E [×(n + 1)]→L[𝕜] (E →L[𝕜] F)) (v : E) :
    ((continuousMultilinearCurryRightEquiv' 𝕜 (n + 1) E F).symm M).curryLeft v =
      (continuousMultilinearCurryRightEquiv' 𝕜 n E F).symm (M.curryLeft v) :=
  ContinuousMultilinearMap.ext fun w ↦ by simp

end CurryRight

section CurryLeft

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ} {Ei : Fin (n + 1) → Type*}
  [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace 𝕜 (Ei i)] {G : Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Left currying of an `(n + 1)`-multilinear map by the currying equivalence is
`ContinuousMultilinearMap.curryLeft`. -/
theorem continuousMultilinearCurryLeftEquiv_eq_curryLeft (f : ContinuousMultilinearMap 𝕜 Ei G) :
    continuousMultilinearCurryLeftEquiv 𝕜 Ei G f = f.curryLeft := by
  ext x v
  rw [continuousMultilinearCurryLeftEquiv_apply, ContinuousMultilinearMap.curryLeft_apply]

/-- Separating the first variable commutes with postcomposition by a continuous linear map. -/
theorem ContinuousLinearMap.compContinuousMultilinearMap_curryLeft {G' : Type*}
    [NormedAddCommGroup G'] [NormedSpace 𝕜 G'] (g : G →L[𝕜] G')
    (f : ContinuousMultilinearMap 𝕜 Ei G) :
    (g.compContinuousMultilinearMap f).curryLeft =
      (compContinuousMultilinearMapL 𝕜 (fun i : Fin n ↦ Ei i.succ) G G' g).comp f.curryLeft := by
  ext x v
  simp

/-- Joining the first variable with `continuousMultilinearCurryLeftEquiv` commutes with
postcomposition by a continuous linear map. -/
theorem ContinuousLinearMap.continuousMultilinearCurryLeftEquiv_symm_comp_compL {G' : Type*}
    [NormedAddCommGroup G'] [NormedSpace 𝕜 G'] (g : G →L[𝕜] G') :
    ((continuousMultilinearCurryLeftEquiv 𝕜 Ei G').symm :
        (Ei 0 →L[𝕜] ContinuousMultilinearMap 𝕜 (fun i : Fin n ↦ Ei i.succ) G') →L[𝕜]
          ContinuousMultilinearMap 𝕜 Ei G').comp
        (compL 𝕜 (Ei 0) _ _ (compContinuousMultilinearMapL 𝕜 (fun i : Fin n ↦ Ei i.succ) G G' g)) =
      (compContinuousMultilinearMapL 𝕜 Ei G G' g).comp
        ((continuousMultilinearCurryLeftEquiv 𝕜 Ei G).symm :
          (Ei 0 →L[𝕜] ContinuousMultilinearMap 𝕜 (fun i : Fin n ↦ Ei i.succ) G) →L[𝕜]
            ContinuousMultilinearMap 𝕜 Ei G) := by
  ext D m
  simp only [coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  simp

end CurryLeft

section CurryFin

variable {𝕜 E G G' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup G'] [NormedSpace 𝕜 G']

/-- Postcomposition with a continuous linear map commutes with the identification
`continuousMultilinearCurryFin0` of `0`-multilinear maps with their constant values. -/
theorem ContinuousLinearMap.compContinuousMultilinearMapL_comp_continuousMultilinearCurryFin0_symm
    (g : G →L[𝕜] G') :
    (compContinuousMultilinearMapL 𝕜 (fun _ : Fin 0 ↦ E) G G' g).comp
        ((continuousMultilinearCurryFin0 𝕜 E G).symm.toContinuousLinearEquiv :
          G →L[𝕜] E [×0]→L[𝕜] G) =
      ((continuousMultilinearCurryFin0 𝕜 E G').symm.toContinuousLinearEquiv :
          G' →L[𝕜] E [×0]→L[𝕜] G').comp g := by
  ext x m
  simp

/-- Reading a continuous linear map as a `1`-multilinear map with
`continuousMultilinearCurryFin1` commutes with postcomposition by a continuous linear map. -/
theorem ContinuousLinearMap.continuousMultilinearCurryFin1_symm_comp_compL (g : G →L[𝕜] G') :
    ((continuousMultilinearCurryFin1 𝕜 E G').symm : (E →L[𝕜] G') →L[𝕜] E [×1]→L[𝕜] G').comp
        (compL 𝕜 E G G' g) =
      (compContinuousMultilinearMapL 𝕜 (fun _ : Fin 1 ↦ E) G G' g).comp
        ((continuousMultilinearCurryFin1 𝕜 E G).symm : (E →L[𝕜] G) →L[𝕜] E [×1]→L[𝕜] G) := by
  ext D m
  simp

end CurryFin

namespace TauCeti

section CurryFin2

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The currying linear isometry from continuous multilinear maps on `Fin 2` to
continuous bilinear maps in curried form. -/
noncomputable def continuousMultilinearCurryFin2 :
    (E [×2]→L[𝕜] F) ≃ₗᵢ[𝕜] E →L[𝕜] E →L[𝕜] F :=
  (continuousMultilinearCurryRightEquiv' 𝕜 1 E F).trans
    (continuousMultilinearCurryFin1 𝕜 E (E →L[𝕜] F))

/-- The currying isometry evaluates a multilinear map on its two arguments in order. -/
@[simp]
theorem continuousMultilinearCurryFin2_apply (f : E [×2]→L[𝕜] F) (x y : E) :
    continuousMultilinearCurryFin2 𝕜 E F f x y = f ![x, y] := by
  simp [continuousMultilinearCurryFin2]

/-- The inverse currying isometry evaluates its arguments in their original order. -/
@[simp]
theorem continuousMultilinearCurryFin2_symm_apply
    (g : E →L[𝕜] E →L[𝕜] F) (m : Fin 2 → E) :
    (continuousMultilinearCurryFin2 𝕜 E F).symm g m = g (m 0) (m 1) := by
  simp [continuousMultilinearCurryFin2, Fin.init]

variable {𝕜 E F} in
/-- Left currying the `1`-multilinear map of a continuous linear map `L` gives back `L`, with its
values read as `0`-multilinear maps. -/
@[simp]
theorem _root_.ContinuousLinearMap.curryLeft_continuousMultilinearCurryFin1_symm (L : E →L[𝕜] F) :
    ((continuousMultilinearCurryFin1 𝕜 E F).symm L).curryLeft =
      (continuousMultilinearCurryFin0 𝕜 E F).symm.toLinearIsometry.toContinuousLinearMap.comp L :=
  ContinuousLinearMap.ext fun v ↦ ContinuousMultilinearMap.ext fun w ↦ by simp

variable {𝕜 E F} in
/-- Left currying the `2`-multilinear map of a curried bilinear map `B` gives back `B`, with its
values read as `1`-multilinear maps. -/
@[simp]
theorem _root_.ContinuousLinearMap.curryLeft_continuousMultilinearCurryFin2_symm
    (B : E →L[𝕜] E →L[𝕜] F) :
    ((continuousMultilinearCurryFin2 𝕜 E F).symm B).curryLeft =
      (continuousMultilinearCurryFin1 𝕜 E F).symm.toLinearIsometry.toContinuousLinearMap.comp B :=
  ContinuousLinearMap.ext fun v ↦ ContinuousMultilinearMap.ext fun w ↦ by simp

end CurryFin2

end TauCeti

noncomputable section applyLast

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜 F) in
/-- Evaluation of an `(m + 1)`-linear map with `h` in the last argument, as a continuous linear
map to `m`-linear maps. -/
def applyLastL (m : ℕ) (h : E) : (E [×(m + 1)]→L[𝕜] F) →L[𝕜] (E [×m]→L[𝕜] F) :=
  ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin m ↦ E) (E →L[𝕜] F) F
      (ContinuousLinearMap.apply 𝕜 F h) ∘L
    ((continuousMultilinearCurryRightEquiv' 𝕜 m E F).toContinuousLinearEquiv :
      (E [×(m + 1)]→L[𝕜] F) →L[𝕜] (E [×m]→L[𝕜] E →L[𝕜] F))

/-- `applyLastL 𝕜 F m h M` evaluates `M` with `h` in the last argument. -/
@[simp]
theorem applyLastL_apply (m : ℕ) (h : E) (M : E [×(m + 1)]→L[𝕜] F) (v : Fin m → E) :
    applyLastL 𝕜 F m h M v = M (Fin.snoc v h) := by
  simp [applyLastL]

/-- Evaluation with `h` in the last argument has operator norm at most `‖h‖`. -/
theorem norm_applyLastL_le (m : ℕ) (h : E) : ‖applyLastL 𝕜 F m h‖ ≤ ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun M ↦ ?_
  refine opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [applyLastL_apply]
  exact (M.norm_map_snoc_le v h).trans_eq (by ring)

/-- Evaluation with `h` in the last argument is `‖h‖`-Lipschitz. -/
theorem lipschitzWith_applyLastL (m : ℕ) (h : E) : LipschitzWith ‖h‖₊ (applyLastL 𝕜 F m h) :=
  (applyLastL 𝕜 F m h).lipschitzWith.weaken (by exact_mod_cast norm_applyLastL_le m h)

/-- Evaluation in the last argument commutes with fixing the first argument. -/
theorem applyLastL_comp_curryLeft (m : ℕ) (h : E) (M : E [×(m + 2)]→L[𝕜] F) :
    (applyLastL 𝕜 F m h).comp M.curryLeft = (applyLastL 𝕜 F (m + 1) h M).curryLeft := by
  ext v w
  simp [Fin.cons_snoc_eq_snoc_cons]

/-- On the diagonal `(h, …, h)`, an `(n + 1)`-linear map agrees with its left currying at `h`
evaluated on the diagonal. -/
theorem apply_const_eq_curryLeft {n : ℕ} (L : E [×(n + 1)]→L[𝕜] F) (h : E) :
    L (fun _ ↦ h) = L.curryLeft h fun _ ↦ h := by
  rw [curryLeft_apply]
  congr 1
  ext i
  cases i using Fin.cases <;> simp

end ContinuousMultilinearMap

end applyLast
