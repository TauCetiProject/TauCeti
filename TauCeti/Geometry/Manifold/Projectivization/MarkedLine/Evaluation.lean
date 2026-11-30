/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The space of three-pointed lines and its evaluation map

A line of `ℙⁿ = ℙ 𝕜 (Fin (n + 1) → 𝕜)` with three distinct marked points is the map
`ℙ¹ → ℙⁿ` induced by an injective linear map `A : 𝕜² → 𝕜ⁿ⁺¹`, marked at the images of
`0 = [0 : 1]`, `1 = [1 : 1]` and `∞ = [1 : 0]`, and `A` is determined by the marked line up to a
nonzero scalar. This file realizes the space of these marked lines as an open subset of a
projective space and studies its evaluation at the marked points.

The linear maps `𝕜² → 𝕜ⁿ⁺¹` are identified with `𝕜²ⁿ⁺²` by their two columns
(`TauCeti.markedLineCoords`), so the marked lines up to scalars are the points of the open subset
`TauCeti.markedLineSpace n` of `ℙ²ⁿ⁺¹ = ℙ 𝕜 (Fin (2 * n + 1 + 1) → 𝕜)` whose homogeneous
coordinates are injective (`TauCeti.isOpen_markedLineSpace`, over a complete field). As an open
subset of `ℙ²ⁿ⁺¹` it is a manifold of dimension `2 n + 1`. The evaluation at the marked points
(`TauCeti.markedLineEval`) sends `[A]` to `([A [0 : 1]], [A [1 : 1]], [A [1 : 0]])` in
`ℙⁿ × ℙⁿ × ℙⁿ`; it is `C^r` on the space of marked lines for every `r`, including the analytic
order `ω` (`TauCeti.contMDiffOn_markedLineEval`). Its derivative at `[A]`, read through the
derivative of the projection `𝕜²ⁿ⁺² ∖ 0 → ℙ²ⁿ⁺¹`, is the derivative `TauCeti.markedPointsMFDeriv`
of the evaluation in homogeneous coordinates
(`TauCeti.mfderiv_markedLineEval_mfderivMk`).

Let `H = ℙ(ker φ)` be a hyperplane and `p ≠ q` points off `H`. Then:

* **One point.** The evaluation sends exactly one marked line into `H × {p} × {q}`: the line
  through `p` and `q`, marked at its point on `H`
  (`TauCeti.markedLineSpace_inter_preimage_markedLineEval`).
* **Transversality.** At that marked line the range of the derivative of the evaluation and the
  tangent space `T_h H × 0 × 0` of `H × {p} × {q}` span the tangent space of `ℙⁿ × ℙⁿ × ℙⁿ`
  (`TauCeti.range_mfderiv_markedLineEval_sup_eq_top`), and only the zero tangent vector is sent
  into `T_h H × 0 × 0` (`TauCeti.comap_mfderiv_markedLineEval_eq_bot`).

So the evaluation is transverse to `H × {p} × {q}` and meets it in a single point, as the
three-point count of a hyperplane class and two point classes in the class of a line requires. As in
`TauCeti.Geometry.Manifold.Projectivization.MarkedLine`, `T_h H` is the image of `ker φ` under the
derivative of the projection at a representative of `h`. The derivative statements are the
transfers, along the projection, of `TauCeti.range_markedPointsMFDeriv_markedLine_sup_eq_top` and
`TauCeti.comap_markedPointsMFDeriv_markedLine`, whose line of rescalings is exactly the kernel of
the derivative of the projection (`Projectivization.ker_mfderivMk`); the single point is
`TauCeti.mem_ker_markedLineIncidence_iff_map` with `TauCeti.ker_markedLineIncidence`.

Only lines with three distinct marked points are treated. The compactification of this space by
stable maps with contracted components, on which the evaluation is defined everywhere, is not
constructed here, and orientations are not treated.

## Main declarations

* `Projectivization.mfderiv_linearProjection_mfderivMk`: the derivative of the map
  `[w] ↦ [G w]` induced by a linear map `G`, read through the projection.
* `TauCeti.markedLineCoords`: homogeneous coordinates of marked lines.
* `TauCeti.markedLineSpace`: the space of lines with three distinct marked points.
* `TauCeti.markedLineEval`: the evaluation at the three marked points.
* `TauCeti.contMDiffOn_markedLineEval`, `TauCeti.mfderiv_markedLineEval_mfderivMk`: its smoothness
  and its derivative.
* `TauCeti.markedLineSpace_inter_preimage_markedLineEval`,
  `TauCeti.range_mfderiv_markedLineEval_sup_eq_top`,
  `TauCeti.comap_mfderiv_markedLineEval_eq_bot`: it meets `H × {p} × {q}` transversally in a single
  point.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  arXiv:alg-geom/9608011, §10, for the lines through two points meeting a hyperplane in the
  computation of the quantum cohomology of `ℙⁿ`.
-/

public section

open Function Module Projectivization Set Submodule
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n : ℕ}

namespace Projectivization

/-- **The derivative of a linear projection.** For a linear map `G` and `v ≠ 0` with `G v ≠ 0`,
the derivative at `[v]` of the map `[w] ↦ [G w]` induced by `G`, applied to the image of a vector
`w` under the derivative of the projection at `v`, is the image of `G w` under the derivative of the
projection at `G v`. -/
theorem mfderiv_linearProjection_mfderivMk (G : (Fin (m + 1) → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜)
    {v : Fin (m + 1) → 𝕜} (hv : v ≠ 0) (hGv : G v ≠ 0) (w : Fin (m + 1) → 𝕜) :
    mfderiv 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin n → 𝕜) (linearProjection G) (mk 𝕜 v hv)
        (mfderivMk v w) =
      mfderivMk (G v) (G w) := by
  classical
  -- The projection, with an arbitrary value at `0`, has derivative `mfderivMk v` at `v`.
  set g : (Fin (m + 1) → 𝕜) → ℙ 𝕜 (Fin (m + 1) → 𝕜) :=
    fun w ↦ if hw : w = 0 then mk 𝕜 (Pi.single 0 1) (by simp) else mk 𝕜 w hw
  have hG : Continuous G := LinearMap.continuous_on_pi G
  set G' : (Fin (m + 1) → 𝕜) →L[𝕜] Fin (n + 1) → 𝕜 := ⟨G, hG⟩
  have hgv : g v = mk 𝕜 v hv := by simp [g, hv]
  have hg : HasMFDerivAt 𝓘(𝕜, Fin (m + 1) → 𝕜) 𝓘(𝕜, Fin m → 𝕜) g v
      ((mfderivMk v).comp (ContinuousLinearMap.id 𝕜 _)) := by
    refine hasMFDerivAt_of_eventually_eq_mk (F := id) (hasMFDerivAt_id v) ?_
    filter_upwards [isOpen_ne.mem_nhds hv] with y hy
    exact ⟨hy, by simp [g, hy]⟩
  have hLP : MDifferentiableAt 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin n → 𝕜) (linearProjection G) (g v) := by
    rw [hgv]
    exact ((contMDiffOn_linearProjection G 1).contMDiffAt
      ((isOpen_linearProjectionDomain hG).mem_nhds
        ((mk_mem_linearProjectionDomain_iff G hv).2 hGv))).mdifferentiableAt one_ne_zero
  -- Near `v`, the composite of the projection and `[w] ↦ [G w]` is `w ↦ [G w]`.
  have hcomp : HasMFDerivAt 𝓘(𝕜, Fin (m + 1) → 𝕜) 𝓘(𝕜, Fin n → 𝕜) (linearProjection G ∘ g) v
      ((mfderivMk (G' v)).comp G') := by
    refine hasMFDerivAt_of_eventually_eq_mk G'.hasMFDerivAt ?_
    filter_upwards [isOpen_ne.mem_nhds hv,
      (isOpen_ne_fun hG continuous_const).mem_nhds hGv] with y hy hGy
    refine ⟨hGy, ?_⟩
    simp only [Function.comp_apply, g, hy, ↓reduceDIte]
    exact linearProjection_mk G hy hGy
  have h := (hLP.hasMFDerivAt.comp v hg).mfderiv.symm.trans hcomp.mfderiv
  rw [hgv] at h
  exact DFunLike.congr_fun h w

end Projectivization

namespace TauCeti

/-! ### Homogeneous coordinates of marked lines -/

/-- The identification of `Fin 2 × Fin (n + 1)` with `Fin (2 * n + 1 + 1)` that lists the first
column of a linear map `𝕜² → 𝕜ⁿ⁺¹` before the second. -/
def markedLineIndexEquiv (n : ℕ) : Fin 2 × Fin (n + 1) ≃ Fin (2 * n + 1 + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

variable (𝕜) in
/-- **Homogeneous coordinates of marked lines.** The linear isomorphism between `𝕜²ⁿ⁺²` and the
linear maps `A : 𝕜² → 𝕜ⁿ⁺¹` reading the coordinates of `A [1 : 0]` and then of `A [0 : 1]` as a
single vector (`TauCeti.markedLineCoords_single`). -/
noncomputable def markedLineCoords (n : ℕ) :
    (Fin (2 * n + 1 + 1) → 𝕜) ≃ₗ[𝕜] (Fin 2 → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜 :=
  (LinearEquiv.funCongrLeft 𝕜 𝕜 (markedLineIndexEquiv n)).trans <|
    (LinearEquiv.curry 𝕜 𝕜 (Fin 2) (Fin (n + 1))).trans
      (LinearEquiv.piRing 𝕜 (Fin (n + 1) → 𝕜) (Fin 2) 𝕜).symm

/-- The column `i` of the linear map with homogeneous coordinates `v` is the block `i` of `v`. -/
@[simp]
theorem markedLineCoords_single (v : Fin (2 * n + 1 + 1) → 𝕜) (i : Fin 2) (j : Fin (n + 1)) :
    markedLineCoords 𝕜 n v (Pi.single i 1) j = v (markedLineIndexEquiv n (i, j)) := by
  fin_cases i <;> simp [markedLineCoords]

/-- The linear map with homogeneous coordinates `v` is the linear combination of its two columns. -/
theorem markedLineCoords_eq_linearCombination (v : Fin (2 * n + 1 + 1) → 𝕜) :
    markedLineCoords 𝕜 n v =
      Fintype.linearCombination 𝕜 fun i ↦ markedLineCoords 𝕜 n v (Pi.single i 1) := by
  classical
  exact (Pi.basisFun 𝕜 (Fin 2)).ext fun i ↦ by simp [Fintype.linearCombination_apply_single]

/-- The linear map with homogeneous coordinates `v` is injective exactly when its two columns are
linearly independent. -/
theorem injective_markedLineCoords_iff (v : Fin (2 * n + 1 + 1) → 𝕜) :
    Injective (markedLineCoords 𝕜 n v) ↔
      LinearIndependent 𝕜 fun i ↦ markedLineCoords 𝕜 n v (Pi.single i 1) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination,
    ← markedLineCoords_eq_linearCombination]

/-! ### The space of three-pointed lines -/

variable (𝕜 n) in
/-- **The space of three-pointed lines** of `ℙⁿ`: the points of `ℙ²ⁿ⁺¹` whose homogeneous
coordinates are an injective linear map `𝕜² → 𝕜ⁿ⁺¹`. A point `[A]` is the line `ℙ(A)` marked at
the images of `[0 : 1]`, `[1 : 1]` and `[1 : 0]`; injectivity of `A` does not depend on the
representative (`TauCeti.mk_mem_markedLineSpace_iff`). -/
def markedLineSpace : Set (ℙ 𝕜 (Fin (2 * n + 1 + 1) → 𝕜)) :=
  {x | Injective (markedLineCoords 𝕜 n x.rep)}

@[simp]
theorem mk_mem_markedLineSpace_iff {v : Fin (2 * n + 1 + 1) → 𝕜} (hv : v ≠ 0) :
    mk 𝕜 v hv ∈ markedLineSpace 𝕜 n ↔ Injective (markedLineCoords 𝕜 n v) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep 𝕜 v hv
  rw [markedLineSpace, mem_ofPred_eq, ← ha, Units.smul_def, map_smul]
  exact ⟨fun h x y hxy ↦ h (by simp [hxy]),
    fun h x y hxy ↦ h (smul_right_injective _ a.ne_zero (by simpa using hxy))⟩

/-- Over a complete field, **the space of three-pointed lines is open** in `ℙ²ⁿ⁺¹`, so it is a
manifold of dimension `2 n + 1`. -/
theorem isOpen_markedLineSpace [CompleteSpace 𝕜] : IsOpen (markedLineSpace 𝕜 n) := by
  rw [← isQuotientMap_mk'.isOpen_preimage]
  have hc : Continuous fun v : Fin (2 * n + 1 + 1) → 𝕜 ↦
      fun i : Fin 2 ↦ markedLineCoords 𝕜 n v (Pi.single i 1) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simpa using continuous_apply (markedLineIndexEquiv n (i, j))
  convert ((isOpen_setOfPred_linearIndependent (𝕜 := 𝕜) (E := Fin (n + 1) → 𝕜)
    (ι := Fin 2)).preimage hc).preimage continuous_subtypeVal using 1
  ext ⟨v, hv⟩
  simp [mk'_eq_mk, mk_mem_markedLineSpace_iff hv, injective_markedLineCoords_iff]

/-- Homogeneous coordinates of a point of the space of marked lines do not vanish at a nonzero
vector. -/
theorem markedLineCoords_ne_zero {v : Fin (2 * n + 1 + 1) → 𝕜} {hv : v ≠ 0}
    (h : mk 𝕜 v hv ∈ markedLineSpace 𝕜 n) {t : Fin 2 → 𝕜} (ht : t ≠ 0) :
    markedLineCoords 𝕜 n v t ≠ 0 :=
  fun h₀ ↦ ht ((mk_mem_markedLineSpace_iff hv).1 h (h₀.trans (map_zero _).symm))

/-! ### The evaluation at the marked points -/

/-- The value at `t ∈ 𝕜²` of the linear map with homogeneous coordinates `v`, as a linear function
of `v`. -/
noncomputable def markedLineValue (n : ℕ) (t : Fin 2 → 𝕜) :
    (Fin (2 * n + 1 + 1) → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜 :=
  LinearMap.applyₗ t ∘ₗ (markedLineCoords 𝕜 n).toLinearMap

@[simp]
theorem markedLineValue_apply (t : Fin 2 → 𝕜) (v : Fin (2 * n + 1 + 1) → 𝕜) :
    markedLineValue n t v = markedLineCoords 𝕜 n v t :=
  (rfl)

variable (𝕜 n) in
/-- **The evaluation of three-pointed lines at their marked points**, `[A] ↦ ([A [0 : 1]],
[A [1 : 1]], [A [1 : 0]])`, from `ℙ²ⁿ⁺¹` to `ℙⁿ × ℙⁿ × ℙⁿ`. It is meaningful on the space of
marked lines `TauCeti.markedLineSpace 𝕜 n` (`TauCeti.markedLineEval_mk`), and has arbitrary values
where a value of `A` at a marked point vanishes. -/
noncomputable def markedLineEval :
    ℙ 𝕜 (Fin (2 * n + 1 + 1) → 𝕜) →
      ℙ 𝕜 (Fin (n + 1) → 𝕜) × ℙ 𝕜 (Fin (n + 1) → 𝕜) × ℙ 𝕜 (Fin (n + 1) → 𝕜) :=
  fun x ↦ (linearProjection (markedLineValue n (Pi.single 1 1)) x,
    linearProjection (markedLineValue n 1) x,
    linearProjection (markedLineValue n (Pi.single 0 1)) x)

/-- On the space of marked lines, the evaluation sends `[v]` to the images of `[0 : 1]`, `[1 : 1]`
and `[1 : 0]` under the map `ℙ¹ → ℙⁿ` induced by the injective linear map `A` with homogeneous
coordinates `v`. -/
theorem markedLineEval_mk {v : Fin (2 * n + 1 + 1) → 𝕜} (hv : v ≠ 0)
    (hA : Injective (markedLineCoords 𝕜 n v)) :
    markedLineEval 𝕜 n (mk 𝕜 v hv) =
      (map (markedLineCoords 𝕜 n v) hA (mk 𝕜 (Pi.single 1 1) (by simp)),
        map (markedLineCoords 𝕜 n v) hA (mk 𝕜 1 one_ne_zero),
        map (markedLineCoords 𝕜 n v) hA (mk 𝕜 (Pi.single 0 1) (by simp))) := by
  have h {t : Fin 2 → 𝕜} (ht : t ≠ 0) :=
    markedLineCoords_ne_zero ((mk_mem_markedLineSpace_iff hv).2 hA) ht
  simp only [markedLineEval, map_mk]
  rw [linearProjection_mk _ hv (h (by simp)), linearProjection_mk _ hv (h one_ne_zero),
    linearProjection_mk _ hv (h (by simp))]
  rfl

/-- The space of marked lines lies in the domain of each of the three components of the
evaluation. -/
theorem markedLineSpace_subset_linearProjectionDomain {t : Fin 2 → 𝕜} (ht : t ≠ 0) :
    markedLineSpace 𝕜 n ⊆ linearProjectionDomain (markedLineValue n t) := by
  intro x hx
  rw [← mk_rep x] at hx
  rw [mem_linearProjectionDomain_iff, markedLineValue_apply]
  exact markedLineCoords_ne_zero hx ht

/-- **The evaluation of marked lines is `C^r`** on the space of marked lines, for every `r`; for
`r = ω` it is analytic there. -/
theorem contMDiffOn_markedLineEval (r : ℕ∞ω) :
    ContMDiffOn 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
      (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜)
        (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜))) r
      (markedLineEval 𝕜 n) (markedLineSpace 𝕜 n) := by
  have h (t : Fin 2 → 𝕜) (ht : t ≠ 0) := (contMDiffOn_linearProjection (markedLineValue n t) r).mono
    (markedLineSpace_subset_linearProjectionDomain ht)
  exact (h _ (by simp)).prodMk ((h _ one_ne_zero).prodMk (h _ (by simp)))

/-- **The derivative of the evaluation of marked lines.** At a point `[v]` of the space of marked
lines, the derivative of the evaluation, applied to the image of a vector `w` under the derivative
of the projection at `v`, is the derivative `TauCeti.markedPointsMFDeriv` of the evaluation in
homogeneous coordinates at the linear map with coordinates `v`, applied to the linear map with
coordinates `w`. -/
theorem mfderiv_markedLineEval_mfderivMk {v : Fin (2 * n + 1 + 1) → 𝕜} (hv : v ≠ 0)
    (h : mk 𝕜 v hv ∈ markedLineSpace 𝕜 n) (w : Fin (2 * n + 1 + 1) → 𝕜) :
    mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
        (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜)
        (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜)))
        (markedLineEval 𝕜 n) (mk 𝕜 v hv) (mfderivMk v w) =
      markedPointsMFDeriv (markedLineCoords 𝕜 n v) (markedLineCoords 𝕜 n w) := by
  have hd (t : Fin 2 → 𝕜) (ht : t ≠ 0) : MDifferentiableAt 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
      𝓘(𝕜, Fin n → 𝕜) (linearProjection (markedLineValue n t)) (mk 𝕜 v hv) :=
    ((contMDiffOn_linearProjection (markedLineValue n t) 1).contMDiffAt
      ((isOpen_linearProjectionDomain (LinearMap.continuous_on_pi _)).mem_nhds
        (markedLineSpace_subset_linearProjectionDomain ht h))).mdifferentiableAt one_ne_zero
  have hne {t : Fin 2 → 𝕜} (ht : t ≠ 0) : markedLineValue n t v ≠ 0 :=
    markedLineCoords_ne_zero h ht
  have h₀ : Pi.single (M := fun _ : Fin 2 ↦ 𝕜) 1 1 ≠ 0 := by simp
  have h₂ : Pi.single (M := fun _ : Fin 2 ↦ 𝕜) 0 1 ≠ 0 := by simp
  -- The three components of the evaluation are the linear projections of the three values.
  have hE : HasMFDerivAt 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
      (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜)
        (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜)))
      (markedLineEval 𝕜 n) (mk 𝕜 v hv) _ :=
    (hd _ h₀).hasMFDerivAt.prodMk ((hd _ one_ne_zero).hasMFDerivAt.prodMk (hd _ h₂).hasMFDerivAt)
  rw [hE.mfderiv, markedPointsMFDeriv_apply]
  exact Prod.ext (mfderiv_linearProjection_mfderivMk _ hv (hne h₀) w)
    (Prod.ext (mfderiv_linearProjection_mfderivMk _ hv (hne one_ne_zero) w)
      (mfderiv_linearProjection_mfderivMk _ hv (hne h₂) w))

/-- **The range of the derivative of the evaluation** at a point `[v]` of the space of marked lines
is the range of its derivative `TauCeti.markedPointsMFDeriv` in homogeneous coordinates. -/
theorem range_mfderiv_markedLineEval {v : Fin (2 * n + 1 + 1) → 𝕜} (hv : v ≠ 0)
    (h : mk 𝕜 v hv ∈ markedLineSpace 𝕜 n) :
    LinearMap.range (mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
        (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜)
        (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜)))
        (markedLineEval 𝕜 n) (mk 𝕜 v hv)).toLinearMap =
      LinearMap.range (markedPointsMFDeriv (markedLineCoords 𝕜 n v)) := by
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨w, rfl⟩ := surjective_mfderivMk hv X
    exact ⟨markedLineCoords 𝕜 n w, (mfderiv_markedLineEval_mfderivMk hv h w).symm⟩
  · rintro ⟨A, rfl⟩
    obtain ⟨w, rfl⟩ := (markedLineCoords 𝕜 n).surjective A
    exact ⟨mfderivMk v w, mfderiv_markedLineEval_mfderivMk hv h w⟩

/-! ### The marked line through two points meeting a hyperplane -/

variable {φ : Dual 𝕜 (Fin (n + 1) → 𝕜)}

/-- **The evaluation meets `H × {p} × {q}` in a single point.** Let `p ≠ q` be points of `ℙⁿ` off
the hyperplane `H = ℙ(ker φ)`, and let `v₀` be homogeneous coordinates of the line through `p` and
`q` marked at its point on `H` (`TauCeti.markedLine`). Then `[v₀]` is the only marked line which
the evaluation sends into `H × {p} × {q}`. -/
theorem markedLineSpace_inter_preimage_markedLineEval {p q : ℙ 𝕜 (Fin (n + 1) → 𝕜)} (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {v₀ : Fin (2 * n + 1 + 1) → 𝕜} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords 𝕜 n v₀ = markedLine φ p.rep q.rep) :
    markedLineSpace 𝕜 n ∩ markedLineEval 𝕜 n ⁻¹'
        (((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q}) =
      {mk 𝕜 v₀ hv₀} := by
  rw [mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  have hpq' : LinearIndependent 𝕜 ![p.rep, q.rep] := by
    rw [← independent_mk_iff_LinearIndependent p.rep_ne_zero q.rep_ne_zero, mk_rep, mk_rep]
    exact (independent_pair_iff_ne p q).2 hpq
  have hM : Injective (markedLineCoords 𝕜 n v₀) := h₀ ▸ markedLine_injective hpq' hp hq
  ext x
  obtain ⟨v, hv, rfl⟩ : ∃ v, ∃ hv : v ≠ 0, mk 𝕜 v hv = x := ⟨x.rep, x.rep_ne_zero, mk_rep x⟩
  simp only [mem_inter_iff, mem_preimage, Set.mem_prod, mem_singleton_iff,
    mk_mem_markedLineSpace_iff hv]
  constructor
  · rintro ⟨hA, hev⟩
    rw [markedLineEval_mk hv hA] at hev
    -- The linear map of `v` solves the incidence conditions, so it is a multiple of the marked
    -- line.
    have hker := (mem_ker_markedLineIncidence_iff_map hA).2 hev
    rw [ker_markedLineIncidence hp, ← h₀] at hker
    obtain ⟨c, hc⟩ := mem_span_singleton.1 hker
    rw [mk_eq_mk_iff' 𝕜 v v₀ hv hv₀]
    exact ⟨c, (markedLineCoords 𝕜 n).injective (by rw [map_smul, hc])⟩
  · intro hx
    refine ⟨(mk_mem_markedLineSpace_iff hv).1 (hx ▸ (mk_mem_markedLineSpace_iff hv₀).2 hM), ?_⟩
    rw [hx, markedLineEval_mk hv₀ hM]
    refine (mem_ker_markedLineIncidence_iff_map hM).1 ?_
    rw [h₀]
    exact LinearMap.mem_ker.2 markedLineIncidence_markedLine

variable {v w : Fin (n + 1) → 𝕜}

/-- **The evaluation of marked lines is transverse to `H × {p} × {q}`.** At the point `[v₀]` of the
space of marked lines whose linear map is the line through `[v]` and `[w]` marked at its point `h`
on `H = ℙ(ker φ)`, for `v` and `w` linearly independent and off `ker φ`, the range of the derivative
of the evaluation and the tangent space `T_h H × 0 × 0` of `H × {[v]} × {[w]}` span the tangent
space of `ℙⁿ × ℙⁿ × ℙⁿ`. Here `T_h H` is the image of `ker φ` under the derivative of the
projection at a representative of `h`. -/
theorem range_mfderiv_markedLineEval_sup_eq_top (hvw : LinearIndependent 𝕜 ![v, w])
    (hv : φ v ≠ 0) (hw : φ w ≠ 0) {v₀ : Fin (2 * n + 1 + 1) → 𝕜} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords 𝕜 n v₀ = markedLine φ v w) :
    LinearMap.range (mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
        (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜)
        (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜)))
        (markedLineEval 𝕜 n) (mk 𝕜 v₀ hv₀)).toLinearMap ⊔
        ((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
          ⊥ = ⊤ := by
  have h : mk 𝕜 v₀ hv₀ ∈ markedLineSpace 𝕜 n :=
    (mk_mem_markedLineSpace_iff hv₀).2 (h₀ ▸ markedLine_injective hvw hv hw)
  rw [range_mfderiv_markedLineEval hv₀ h, h₀]
  exact range_markedPointsMFDeriv_markedLine_sup_eq_top hvw hv hw

/-- **The derivative of the evaluation meets `T_h H × 0 × 0` only in zero.** At the point `[v₀]` of
the space of marked lines whose linear map is the line through `[v]` and `[w]` marked at its point
`h` on `H = ℙ(ker φ)`, for `v` and `w` linearly independent and off `ker φ`, the only tangent vector
that the derivative of the evaluation sends into `T_h H × 0 × 0` is zero. Together with
`TauCeti.range_mfderiv_markedLineEval_sup_eq_top`, the evaluation meets `H × {[v]} × {[w]}`
transversally at `[v₀]`, in a point of dimension zero. -/
theorem comap_mfderiv_markedLineEval_eq_bot (hvw : LinearIndependent 𝕜 ![v, w])
    (hv : φ v ≠ 0) (hw : φ w ≠ 0) {v₀ : Fin (2 * n + 1 + 1) → 𝕜} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords 𝕜 n v₀ = markedLine φ v w) :
    (((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
        ⊥).comap (mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
          (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜)
        (ModelWithCorners.prod 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜)))
          (markedLineEval 𝕜 n) (mk 𝕜 v₀ hv₀)).toLinearMap = ⊥ := by
  have h : mk 𝕜 v₀ hv₀ ∈ markedLineSpace 𝕜 n :=
    (mk_mem_markedLineSpace_iff hv₀).2 (h₀ ▸ markedLine_injective hvw hv hw)
  rw [eq_bot_iff]
  intro X hX
  obtain ⟨u, rfl⟩ := surjective_mfderivMk hv₀ X
  -- The variation `u` is sent into `T_h H × 0 × 0`, so its linear map lies on the marked line.
  have hX' : markedPointsMFDeriv (markedLineCoords 𝕜 n v₀) (markedLineCoords 𝕜 n u) ∈
      ((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
        ⊥ := by
    rw [← mfderiv_markedLineEval_mfderivMk hv₀ h]
    exact hX
  rw [h₀, ← Submodule.mem_comap, comap_markedPointsMFDeriv_markedLine hvw hv hw, ← h₀,
    mem_span_singleton] at hX'
  -- A variation along the marked line itself is a multiple of `v₀`, killed by the projection.
  obtain ⟨c, hc⟩ := hX'
  have hu : u = c • v₀ := (markedLineCoords 𝕜 n).injective (by rw [map_smul, hc])
  -- The tangent space of `ℙ²ⁿ⁺¹` at `[v₀]` is its model space `𝕜²ⁿ⁺¹`.
  change mfderivMk v₀ u ∈ (⊥ : Submodule 𝕜 (Fin (2 * n + 1) → 𝕜))
  rw [Submodule.mem_bot, ← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker, ker_mfderivMk hv₀,
    hu]
  exact smul_mem _ _ (mem_span_singleton_self v₀)

end TauCeti
