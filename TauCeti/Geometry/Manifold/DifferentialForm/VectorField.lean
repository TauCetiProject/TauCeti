/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# Exterior differentiation evaluated on vector fields

The invariant formula for the exterior derivative expresses its evaluation on differentiable
vector fields as an alternating sum of directional derivatives and a sum of Lie-bracket terms.
It is useful when the fields are adapted to a distribution rather than to a coordinate chart.
For pairwise commuting fields, such as a coordinate frame, the bracket terms drop out and the
formula holds in every degree (`TauCeti.mextDeriv_apply_vectorField_of_mlieBracket_eq_zero`).
The within-set statements also apply at boundary and corner points.

For vector fields `V` and `W` on which a one-form `φ` vanishes near `x`, the formula reduces to
`φ_x ([V, W]_x) = -dφ_x (V_x, W_x)`
(`TauCeti.RoughForm.apply_mlieBracket_eq_neg_mextDeriv_of_eventually_eq_zero`). For a real
one-form `α` this is `TauCeti.RoughForm.apply_mlieBracket_eq_neg_mextDeriv`, so the bracket stays
in the kernel exactly when `dα` vanishes on the fields
(`TauCeti.RoughForm.mlieBracket_mem_ker_iff`).

On a boundaryless model, if one of the fields `V i₀` vanishes at `x`, the derivative at `x` of the
evaluation of a form on the fields only differentiates `V i₀`, read in the preferred chart at `x`
(`TauCeti.mvfderiv_apply_vectorField_of_eq_zero`; for a one-form, and for a two-form whose first
field vanishes, `TauCeti.mvfderiv_apply_vectorField_fin_one_of_eq_zero` and
`TauCeti.mvfderiv_apply_vectorField_fin_two_of_eq_zero` state this with explicit tuples). This
computes linearizations of vector fields at their zeros, such as Hamiltonian vector fields at
critical points.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 14.29 and
  Proposition 14.32.
* Mathlib's `extDerivWithin_apply_vectorField`, the flat invariant formula transported here
  through the preferred extended chart.
-/

public section

noncomputable section

open Set Filter Bundle VectorField
open scoped Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold I 1 M]
  {k : ℕ} {s : Set M} {x : M}

private theorem inChartAt_apply_mpullbackWithin_eventuallyEq
    (φ : RoughForm I M F k) (V : Fin k → (y : M) → TangentSpace I y) :
    (fun z ↦ φ.inChartAt x z
      (fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (V i) (range I) z))
      =ᶠ[𝓝[range I] (extChartAt I x x)]
        (fun y ↦ φ y (V · y)) ∘ (extChartAt I x).symm := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  have heval := RoughForm.inChartAt_apply φ x z
    (fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, E) I
      (extChartAt I x).symm (V i) (range I) z)
  refine heval.trans ?_
  congr 1
  funext i
  exact (isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse _

/-- In the preferred chart at `x`, differentiating the evaluation of a form's coordinate
expression on the coordinate expressions of vector fields gives the manifold derivative of the
evaluation of the form on the fields. -/
theorem fderivWithin_inChartAt_apply_mpullbackWithin
    (φ : RoughForm I M F k) (V : Fin k → (y : M) → TangentSpace I y)
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x)
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x))
    (hV : ∀ i, DifferentiableWithinAt ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (V i) (range I))
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x)) :
    fderivWithin ℝ (fun z ↦ φ.inChartAt x z
      (fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (V i) (range I) z))
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) =
        mvfderivWithin I (fun y ↦ φ y (V · y)) s x := by
  have heq := inChartAt_apply_mpullbackWithin_eventuallyEq (x := x) φ V
  have hpoint := heq.self_of_nhdsWithin (mem_range_self (chartAt H x x))
  have heqs := heq.filter_mono (nhdsWithin_mono _
    (inter_subset_right (s := (extChartAt I x).symm ⁻¹' s)))
  have hpflat := (hφ.continuousAlternatingMap_apply hV).congr_of_eventuallyEq heqs.symm hpoint.symm
  have hp := hpflat.mdifferentiableWithinAt_of_comp_extChartAt_symm
  rw [hp.mvfderivWithin]
  simpa only [writtenInExtChartAt, extChartAt_self_eq, PartialEquiv.refl_coe,
    modelWithCornersSelf_coe, Function.id_comp] using heqs.fderivWithin_eq hpoint

/-- **The derivative of a form on vector fields at a zero of one field.** On a boundaryless model,
if the field `V i₀` vanishes at `x`, the derivative at `x` of `y ↦ φ_y(V_0 y, …, V_(k-1) y)` only
differentiates `V i₀`: it is `φ_x` evaluated on the fields at `x`, with slot `i₀` replaced by the
derivative of the coordinate expression of `V i₀` in the preferred chart at `x`. -/
theorem mvfderiv_apply_vectorField_of_eq_zero [I.Boundaryless] {φ : RoughForm I M F k}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x)
    {V : Fin k → (y : M) → TangentSpace I y}
    (hV : ∀ i, MDifferentiableAt I I.tangent (fun y ↦ (V i y : TangentBundle I M)) x)
    {i₀ : Fin k} (h₀ : V i₀ x = 0) (w : TangentSpace I x) :
    mvfderiv I (fun y ↦ φ y (V · y)) x w = φ x (Function.update (V · x) i₀
      (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (V i₀) (range I))
        (extChartAt I x x) w)) := by
  let U : Fin k → E → E := fun i ↦
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (V i) (range I)
  have hU : ∀ i, DifferentiableAt ℝ (U i) (extChartAt I x x) := fun i ↦
    (hV i).differentiableAt_mpullbackWithin_extChartAt_symm
  have hUx : ∀ i, U i (extChartAt I x x) = V i x := fun i ↦
    VectorField.mpullbackWithin_extChartAt_symm_self _ _
  have hφ' := φ.differentiableAt_inChartAt hφ
  -- Read the function in the chart at `x`, where the derivative of the vanishing slot is the only
  -- surviving term.
  have h := fderivWithin_inChartAt_apply_mpullbackWithin (s := univ) φ V
    hφ'.differentiableWithinAt (fun i ↦ (hU i).differentiableWithinAt)
  rw [mvfderivWithin_univ, preimage_univ, univ_inter,
    fderivWithin_of_mem_nhds (by rw [I.range_eq_univ]; exact univ_mem)] at h
  have key := fderiv_continuousAlternatingMap_apply_apply_of_eq_zero (g := U) hφ' hU
    ((hUx i₀).trans h₀) w
  rw [h, RoughForm.inChartAt_extChartAt_self, funext hUx] at key
  exact key

/-- **The derivative of a one-form on a vector field at its zero.** On a boundaryless model, if
`V` vanishes at `x`, the derivative at `x` of `y ↦ φ_y(V y)` is `φ_x` evaluated on the derivative
of the coordinate expression of `V` in the preferred chart at `x`. -/
theorem mvfderiv_apply_vectorField_fin_one_of_eq_zero [I.Boundaryless] {φ : RoughForm I M F 1}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) y (φ y)) x)
    {V : (y : M) → TangentSpace I y}
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (h₀ : V x = 0) (w : TangentSpace I x) :
    mvfderiv I (fun y ↦ φ y ![V y]) x w = φ x ![fderiv ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (range I))
        (extChartAt I x x) w] := by
  have h := mvfderiv_apply_vectorField_of_eq_zero (i₀ := 0) hφ (V := ![V])
    (fun i ↦ by fin_cases i; exact hV) h₀ w
  have hV' : ∀ y, (![V] · y) = ![V y] := fun y ↦ by funext i; fin_cases i; rfl
  simp only [hV', Matrix.cons_val_zero] at h
  exact h.trans (congrArg (φ x) (Fin.update_cons_zero ..))

/-- **The derivative of a two-form on vector fields at a zero of the first field.** On a
boundaryless model, if `V` vanishes at `x`, the derivative at `x` of `y ↦ φ_y(V y, W y)` is
`φ_x(L w, W x)`, where `L` is the derivative of the coordinate expression of `V` in the preferred
chart at `x`. -/
theorem mvfderiv_apply_vectorField_fin_two_of_eq_zero [I.Boundaryless] {φ : RoughForm I M F 2}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)) x)
    {V W : (y : M) → TangentSpace I y}
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x)
    (h₀ : V x = 0) (w : TangentSpace I x) :
    mvfderiv I (fun y ↦ φ y ![V y, W y]) x w = φ x ![fderiv ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (range I))
        (extChartAt I x x) w, W x] := by
  have h := mvfderiv_apply_vectorField_of_eq_zero (i₀ := 0) hφ (V := ![V, W])
    (fun i ↦ by fin_cases i; exacts [hV, hW]) h₀ w
  have hVW : ∀ y, (![V, W] · y) = ![V y, W y] := fun y ↦ by funext i; fin_cases i <;> rfl
  simp only [hVW, Matrix.cons_val_zero] at h
  exact h.trans (congrArg (φ x) (Fin.update_cons_zero ..))

/-- The invariant exterior-derivative formula within a subset, in positive degree.
The bracket sum uses pairs `(i.castSucc, j.succ)` with `i ≤ j`, so its sign is the negative
of the usual sum indexed by strictly increasing pairs. -/
theorem mextDerivWithin_apply_vectorField {n : ℕ}
    {φ : RoughForm I M F (n + 1)}
    {V : Fin (n + 2) → (y : M) → TangentSpace I y}
    (hφ : MDifferentiableWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin (n + 1)]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (n + 1)]→L[ℝ] F) y (φ y)) s x)
    (hV : ∀ i, MDifferentiableWithinAt I I.tangent
      (fun y ↦ (V i y : TangentBundle I M)) s x)
    (hs : UniqueMDiffWithinAt I s x) :
    mextDerivWithin φ s x (V · x) =
      (∑ i, (-1) ^ i.val •
        mvfderivWithin I (fun y ↦ φ y (i.removeNth (V · y))) s x (V i x)) -
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1) ^ (i + j : ℕ) •
        φ x (Matrix.vecCons (mlieBracketWithin I (V i.castSucc) (V j.succ) s x)
          (j.removeNth <| i.castSucc.removeNth (V · x))) := by
  -- Read both the form and the fields in the preferred chart, without requiring completeness.
  let V' : Fin (n + 2) → E → E := fun i ↦
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (V i) (range I)
  let s' : Set E := (extChartAt I x).symm ⁻¹' s ∩ range I
  have hφ' : DifferentiableWithinAt ℝ (φ.inChartAt x) s' (extChartAt I x x) :=
    φ.differentiableWithinAt_inChartAt hφ
  have hV' : ∀ i, DifferentiableWithinAt ℝ (V' i) s' (extChartAt I x x) := by
    exact fun i ↦ (hV i).differentiableWithinAt_mpullbackWithin_extChartAt_symm
  -- At the chart centre, the tangent coordinates and the transported bracket are unchanged.
  have hvalue (i : Fin (n + 2)) : V' i (extChartAt I x x) = V i x :=
    VectorField.mpullbackWithin_extChartAt_symm_self (V i) x
  have hbracket (i j : Fin (n + 2)) :
      lieBracketWithin ℝ (V' i) (V' j) s' (extChartAt I x x) =
        mlieBracketWithin I (V i) (V j) s x :=
    VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm (V i) (V j) s x
  -- Apply the flat invariant formula, then transport its directional terms by germ equality.
  rw [mextDerivWithin_def]
  have hflat := extDerivWithin_apply_vectorField hφ' hV' hs
  have hvalues : (V' · (extChartAt I x x)) = (V · x) := funext hvalue
  rw [hvalues] at hflat
  refine hflat.trans ?_
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    have hd := fderivWithin_inChartAt_apply_mpullbackWithin (s := s) φ
      (fun j ↦ V (i.succAbove j)) hφ' (fun j ↦ hV' (i.succAbove j))
    simp only [hvalue]
    simp +unfoldPartialApp only [Fin.removeNth, V', s']
    convert! congrArg (fun f : TangentSpace I x →L[ℝ] F ↦ f (V i x)) hd using 1
  · simp only [hbracket, RoughForm.inChartAt_extChartAt_self]
    rfl

/-- The invariant exterior-derivative formula on positive-degree forms. Each directional
term differentiates the scalar or vector-valued evaluation of the form on the other fields. -/
theorem mextDeriv_apply_vectorField {n : ℕ} {φ : RoughForm I M F (n + 1)}
    {V : Fin (n + 2) → (y : M) → TangentSpace I y}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (n + 1)]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (n + 1)]→L[ℝ] F) y (φ y)) x)
    (hV : ∀ i, MDifferentiableAt I I.tangent
      (fun y ↦ (V i y : TangentBundle I M)) x) :
    mextDeriv φ x (V · x) =
      (∑ i, (-1) ^ i.val •
        mvfderiv I (fun y ↦ φ y (i.removeNth (V · y))) x (V i x)) -
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1) ^ (i + j : ℕ) •
        φ x (Matrix.vecCons (mlieBracket I (V i.castSucc) (V j.succ) x)
          (j.removeNth <| i.castSucc.removeNth (V · x))) := by
  simpa only [mextDerivWithin_univ, mvfderivWithin_univ, mlieBracketWithin_univ] using
    mextDerivWithin_apply_vectorField hφ.mdifferentiableWithinAt
      (fun i ↦ (hV i).mdifferentiableWithinAt) (uniqueMDiffWithinAt_univ I)

/-- The invariant exterior-derivative formula for pairwise commuting vector fields, in every
degree: `dφ(V₀, …, Vₙ) = ∑ᵢ (-1)ⁱ Vᵢ(φ(V₀, …, V̂ᵢ, …, Vₙ))`. -/
theorem mextDeriv_apply_vectorField_of_mlieBracket_eq_zero {n : ℕ} {φ : RoughForm I M F n}
    {V : Fin (n + 1) → (y : M) → TangentSpace I y}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] F) y (φ y)) x)
    (hV : ∀ i, MDifferentiableAt I I.tangent (fun y ↦ (V i y : TangentBundle I M)) x)
    (hVV : ∀ i j, mlieBracket I (V i) (V j) x = 0) :
    mextDeriv φ x (V · x) =
      ∑ i, (-1) ^ i.val • mvfderiv I (fun y ↦ φ y (i.removeNth (V · y))) x (V i x) := by
  cases n with
  | zero =>
    have h := mextDeriv_ofFunction_apply (I := I) (fun y ↦ φ y 0) x (V 0 x)
    rw [← φ.eq_ofFunction] at h
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    have hv : (V · x) = ![V 0 x] := funext fun i ↦ by fin_cases i; rfl
    have hf : (fun y ↦ φ y (Fin.removeNth 0 (V · y))) = fun y ↦ φ y 0 :=
      funext fun y ↦ congrArg (φ y) (Subsingleton.elim _ _)
    rw [hv, hf]
    exact h
  | succ n =>
    rw [mextDeriv_apply_vectorField hφ hV, sub_eq_self]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hVV, (φ x).map_coord_zero 0 (Matrix.cons_val_zero _ _), smul_zero]

/-- The exterior derivative of a one-form on two differentiable vector fields, within a subset:
`dφ(V, W) = V(φ(W)) - W(φ(V)) - φ([V, W])`. -/
theorem mextDerivWithin_apply_one {φ : RoughForm I M F 1}
    {V W : (y : M) → TangentSpace I y}
    (hφ : MDifferentiableWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) y (φ y)) s x)
    (hV : MDifferentiableWithinAt I I.tangent
      (fun y ↦ (V y : TangentBundle I M)) s x)
    (hW : MDifferentiableWithinAt I I.tangent
      (fun y ↦ (W y : TangentBundle I M)) s x)
    (hs : UniqueMDiffWithinAt I s x) :
    mextDerivWithin φ s x ![V x, W x] =
      mvfderivWithin I (fun y ↦ φ y ![W y]) s x (V x) -
        mvfderivWithin I (fun y ↦ φ y ![V y]) s x (W x) -
        φ x ![mlieBracketWithin I V W s x] := by
  have h := mextDerivWithin_apply_vectorField (V := ![V, W]) hφ
    (fun i ↦ by fin_cases i <;> assumption) hs
  simp +unfoldPartialApp [Fin.sum_univ_two, Fin.removeNth,
    sub_eq_add_neg] at h
  -- Evaluation commutes with these finite tuples; normalize them before comparing the formula.
  have htuple (y : M) : (fun i ↦ ![V, W] i y) = ![V y, W y] := by
    funext i
    fin_cases i <;> rfl
  have hWtuple (y : M) : (fun _ : Fin 1 ↦ W y) = ![W y] := by
    funext i
    fin_cases i
    rfl
  have hVtuple (y : M) : (fun i : Fin 1 ↦ ![V, W] (Fin.succAbove 1 i) y) = ![V y] := by
    funext i
    fin_cases i
    rfl
  have hempty : (fun _ : Fin 0 ↦ W x) = ![] := Subsingleton.elim _ _
  simpa only [htuple, hWtuple, hVtuple, hempty, sub_eq_add_neg] using h

/-- For a one-form and vector fields differentiable at a point, the exterior derivative is
the commutator of directional evaluations, corrected by evaluating the form on the Lie bracket. -/
theorem mextDeriv_apply_one {φ : RoughForm I M F 1}
    {V W : (y : M) → TangentSpace I y}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) y (φ y)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x) :
    mextDeriv φ x ![V x, W x] =
      mvfderiv I (fun y ↦ φ y ![W y]) x (V x) -
        mvfderiv I (fun y ↦ φ y ![V y]) x (W x) - φ x ![mlieBracket I V W x] := by
  simpa only [mextDerivWithin_univ, mvfderivWithin_univ, mlieBracketWithin_univ] using
    mextDerivWithin_apply_one hφ.mdifferentiableWithinAt hV.mdifferentiableWithinAt
      hW.mdifferentiableWithinAt (uniqueMDiffWithinAt_univ I)

/-- For a two-form and three vector fields differentiable at a point, the invariant formula
`dφ(U, V, W) = U(φ(V, W)) - V(φ(U, W)) + W(φ(U, V)) - φ([U, V], W) + φ([U, W], V) - φ([V, W], U)`.
-/
theorem mextDeriv_apply_two {φ : RoughForm I M F 2}
    {U V W : (y : M) → TangentSpace I y}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)) x)
    (hU : MDifferentiableAt I I.tangent (fun y ↦ (U y : TangentBundle I M)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x) :
    mextDeriv φ x ![U x, V x, W x] =
      mvfderiv I (fun y ↦ φ y ![V y, W y]) x (U x) -
        mvfderiv I (fun y ↦ φ y ![U y, W y]) x (V x) +
        mvfderiv I (fun y ↦ φ y ![U y, V y]) x (W x) -
        φ x ![mlieBracket I U V x, W x] + φ x ![mlieBracket I U W x, V x] -
        φ x ![mlieBracket I V W x, U x] := by
  have h := mextDeriv_apply_vectorField (n := 1) (V := fun i y ↦ ![U y, V y, W y] i) hφ
    (fun i ↦ by fin_cases i <;> assumption)
  simp +unfoldPartialApp only [Nat.reduceAdd, Nat.succ_eq_add_one, Int.reduceNeg, Fin.removeNth,
    Fin.sum_univ_succ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero,
    Fin.zero_succAbove, Matrix.cons_val_zero, Fin.val_succ, Matrix.cons_val_succ, zero_add, pow_one,
    Fin.succ_zero_eq_one, Finset.univ_unique, Fin.default_eq_zero, Fin.val_eq_zero, even_two,
    Even.neg_pow, one_pow, Matrix.cons_val_fin_one, Finset.sum_singleton, Fin.succ_one_eq_two,
    Finset.Ici_zero_eq_univ, Fin.castSucc_zero, one_smul, neg_smul, Finset.sum_neg_distrib,
    Fin.castSucc_succ] at h
  -- Normalize the remaining tuples, which `simp` leaves as functions of `Fin.succAbove`.
  have hsum (g : Fin 2 → F) : ∑ j ≥ (1 : Fin 2), g j = g 1 := by
    rw [show Finset.Ici (1 : Fin 2) = {1} by decide, Finset.sum_singleton]
  have hW₁ : (fun _ : Fin 1 ↦ W x) = ![W x] := by
    funext i; fin_cases i; rfl
  have hV₁ : (fun i ↦ ![V x, W x] (Fin.succAbove 1 i)) = ![V x] := by
    funext i; fin_cases i; rfl
  have hU₁ : (fun i ↦ ![U x, V x, W x] (Fin.succAbove 1 (Fin.succAbove 1 i))) = ![U x] := by
    funext i; fin_cases i; rfl
  have hUW : (fun y ↦ φ y fun i : Fin 2 ↦ ![U y, V y, W y] (Fin.succAbove 1 i)) =
      fun y ↦ φ y ![U y, W y] := by
    funext y; exact congrArg (φ y) (by funext i; fin_cases i <;> rfl)
  have hUV : (fun y ↦ φ y fun i : Fin 2 ↦ ![U y, V y, W y] (Fin.succAbove 2 i)) =
      fun y ↦ φ y ![U y, V y] := by
    funext y; exact congrArg (φ y) (by funext i; fin_cases i <;> rfl)
  rw [h, hsum]
  simp only [hW₁, hV₁, hU₁]
  rw [hUW, hUV]
  simp only [one_smul, Fin.isValue, Fin.val_one, pow_succ, pow_zero, one_mul, neg_mul, neg_neg]
  abel

section Kernel

variable {V W : (y : M) → TangentSpace I y}

namespace RoughForm

/-- **Cartan's formula on the kernel of a vector-valued one-form.** For vector fields `V` and `W`
on which a one-form `φ` vanishes near `x`, `φ_x ([V, W]_x) = -dφ_x (V_x, W_x)`. -/
theorem apply_mlieBracket_eq_neg_mextDeriv_of_eventually_eq_zero {φ : RoughForm I M F 1}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) y (φ y)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x)
    (hVφ : ∀ᶠ y in 𝓝 x, φ y ![V y] = 0) (hWφ : ∀ᶠ y in 𝓝 x, φ y ![W y] = 0) :
    φ x ![mlieBracket I V W x] = -mextDeriv φ x ![V x, W x] := by
  have hzero {U : (y : M) → TangentSpace I y} (hU : ∀ᶠ y in 𝓝 x, φ y ![U y] = 0) :
      mvfderiv I (fun y ↦ φ y ![U y]) x = 0 := by
    have hU' : (fun y ↦ φ y ![U y]) =ᶠ[𝓝 x] fun _ ↦ (0 : F) := hU
    ext v
    simp [mvfderiv, hU'.mfderiv_eq]
  rw [mextDeriv_apply_one hφ hV hW, hzero hVφ, hzero hWφ]
  simp

variable {α : RoughForm I M ℝ 1}

/-- **Cartan's formula for the Levi form.** For vector fields `V` and `W` tangent to the kernel of
a one-form `α` near `x`, `α_x ([V, W]_x) = -dα_x (V_x, W_x)`. -/
theorem apply_mlieBracket_eq_neg_mextDeriv
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x)
    (hVα : ∀ᶠ y in 𝓝 x, V y ∈ α.ker y) (hWα : ∀ᶠ y in 𝓝 x, W y ∈ α.ker y) :
    α x ![mlieBracket I V W x] = -mextDeriv α x ![V x, W x] :=
  apply_mlieBracket_eq_neg_mextDeriv_of_eventually_eq_zero hα hV hW
    (hVα.mono fun _ ↦ mem_ker.mp) (hWα.mono fun _ ↦ mem_ker.mp)

/-- For vector fields `V` and `W` tangent to the kernel of a one-form `α` near `x`, the bracket
`[V, W]_x` lies in `ker α_x` exactly when `dα_x (V_x, W_x) = 0`. -/
theorem mlieBracket_mem_ker_iff
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x)
    (hVα : ∀ᶠ y in 𝓝 x, V y ∈ α.ker y) (hWα : ∀ᶠ y in 𝓝 x, W y ∈ α.ker y) :
    mlieBracket I V W x ∈ α.ker x ↔ mextDeriv α x ![V x, W x] = 0 := by
  rw [mem_ker, apply_mlieBracket_eq_neg_mextDeriv hα hV hW hVα hWα, neg_eq_zero]

end RoughForm

end Kernel

namespace SmoothForm

/-- The invariant exterior-derivative formula for a bundled smooth form. -/
theorem mextDeriv_apply_vectorField {n : ℕ} {φ : SmoothForm I M F (n + 1)}
    {V : Fin (n + 2) → (y : M) → TangentSpace I y}
    (hV : ∀ i, MDifferentiableAt I I.tangent
      (fun y ↦ (V i y : TangentBundle I M)) x) :
    mextDeriv φ.val x (V · x) =
      (∑ i, (-1) ^ i.val •
        mvfderiv I (fun y ↦ φ.val y (i.removeNth (V · y))) x (V i x)) -
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1) ^ (i + j : ℕ) •
        φ.val x (Matrix.vecCons (mlieBracket I (V i.castSucc) (V j.succ) x)
          (j.removeNth <| i.castSucc.removeNth (V · x))) := by
  exact TauCeti.mextDeriv_apply_vectorField (φ.mdifferentiableAt x) hV

/-- The invariant formula for the exterior derivative of a bundled smooth one-form. -/
theorem mextDeriv_apply_one {φ : SmoothForm I M F 1}
    {V W : (y : M) → TangentSpace I y}
    (hV : MDifferentiableAt I I.tangent
      (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent
      (fun y ↦ (W y : TangentBundle I M)) x) :
    mextDeriv φ.val x ![V x, W x] =
      mvfderiv I (fun y ↦ φ.val y ![W y]) x (V x) -
        mvfderiv I (fun y ↦ φ.val y ![V y]) x (W x) -
        φ.val x ![mlieBracket I V W x] := by
  exact TauCeti.mextDeriv_apply_one (φ.mdifferentiableAt x) hV hW

/-- The invariant formula for the exterior derivative of a bundled smooth two-form on three
vector fields: `dφ(U, V, W) = U(φ(V, W)) - V(φ(U, W)) + W(φ(U, V)) - φ([U, V], W) +
φ([U, W], V) - φ([V, W], U)`. -/
theorem mextDeriv_apply_two {φ : SmoothForm I M F 2}
    {U V W : (y : M) → TangentSpace I y}
    (hU : MDifferentiableAt I I.tangent (fun y ↦ (U y : TangentBundle I M)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x) :
    mextDeriv φ.val x ![U x, V x, W x] =
      mvfderiv I (fun y ↦ φ.val y ![V y, W y]) x (U x) -
        mvfderiv I (fun y ↦ φ.val y ![U y, W y]) x (V x) +
        mvfderiv I (fun y ↦ φ.val y ![U y, V y]) x (W x) -
        φ.val x ![mlieBracket I U V x, W x] + φ.val x ![mlieBracket I U W x, V x] -
        φ.val x ![mlieBracket I V W x, U x] :=
  TauCeti.mextDeriv_apply_two (φ.mdifferentiableAt x) hU hV hW

end SmoothForm

end TauCeti
