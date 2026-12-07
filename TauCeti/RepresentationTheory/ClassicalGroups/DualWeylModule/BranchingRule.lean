/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.ProductRep
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Count
public import TauCeti.RepresentationTheory.OfGL

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Decomposition
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic

/-!
# Branching rule and intertwiner lines for Schur-matrix Weyl representations

This file connects the Schur-matrix model `TauCeti.DualWeylModule.schurRep` (and its multi-place
Kronecker product `TauCeti.DualWeylModule.prodSchurRep`) to the multiplicity-free branching rule
from `GL (N + 1) ℂ` to `GL N ℂ` (`TauCeti.nonempty_equiv_rationalWeylRep_comp_glBlockSucc`).

## Main results

* `TauCeti.DualWeylModule.mem_interlacingWeights_of_rowLen_split`: splitting the columns of a
  diagram `μ` into a diagram `γ` (losing a box) and `κ'` (keeping a box) produces an interlacing
  highest weight `(weightOfShape N μ₀).shift (e + d)` for `GL N` below
  `(weightOfShape (N + 1) μ).shift e` for `GL (N + 1)`.
* `TauCeti.DualWeylModule.schurRep_glBlockSucc_equivariant_iff_unitary`: a complex matrix
  intertwines `schurRep μ e ∘ glBlockSucc` with `schurRep μ₀ e₀` on `GL (Fin N) ℂ` if and only
  if it intertwines them on `unitaryGroup (Fin N) ℂ`.
* `TauCeti.DualWeylModule.finrank_intertwiningMap_ofGL_schurRep_comp_glBlockSucc`: the space of
  `GL (Fin N) ℂ`-intertwiners from `(ofGL (schurRep μ e)).comp (glBlockSucc ℂ N)` to
  `ofGL (schurRep μ₀ e₀)` has dimension `1` when `(weightOfShape N μ₀).shift e₀` interlaces
  `(weightOfShape (N + 1) μ).shift e`, and `0` otherwise.
* `TauCeti.DualWeylModule.exists_ne_zero_schurRep_glBlockSucc_equivariant`: for an interlacing
  pair at one place, there is a nonzero `GL (Fin N) ℂ`-equivariant matrix spanning all
  `unitaryGroup (Fin N) ℂ`-equivariant matrices.
* `TauCeti.DualWeylModule.exists_ne_zero_prodSchurRep_glBlockSucc_equivariant`: for a finite
  family of interlacing pairs, the Kronecker product of single-place intertwiners gives a nonzero
  `∏ τ, GL (Fin (N τ)) ℂ`-equivariant matrix.
* `TauCeti.DualWeylModule.coe_prodSchurRep_mulSingle`,
  `TauCeti.DualWeylModule.prodSchurRep_glBlockSucc_mulSingle_equivariant`, and
  `TauCeti.DualWeylModule.prodSchurRep_glBlockSucc_equivariant_iff_unitary`: a complex matrix
  intertwines `prodSchurRep μ e` (along `glBlockSucc`) with `prodSchurRep μ₀ e₀` on
  `∏ τ, GL (Fin (N τ)) ℂ` if and only if it intertwines them on
  `∏ τ, unitaryGroup (Fin (N τ)) ℂ`.
* `TauCeti.DualWeylModule.ne_zero_of_spans_unitary_branching` and
  `TauCeti.DualWeylModule.prodSchurRep_glBlockSucc_equivariant_iff_exists_smul`: under the shape
  bounds `∀ τ, (μ τ).colLen 0 ≤ N τ + 1`, `∀ τ, (μ₀ τ).colLen 0 ≤ N τ` and interlacing at every
  place, any matrix whose complex multiples exhaust the
  `∏ τ, unitaryGroup (Fin (N τ)) ℂ`-equivariant matrices is nonzero; if in addition it is
  unitary-equivariant, its complex multiples coincide with the
  `∏ τ, GL (Fin (N τ)) ℂ`-equivariant matrices.

## References

* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Grad. Texts in Math.
  **255**, Springer (2009), Theorem 8.1.1 (multiplicity-free branching from `GL_N` to `GL_{N-1}`).
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Grad. Texts in Math. **129**,
  Springer (1991), Lecture 15.
-/

public section

open Matrix Module Representation

namespace TauCeti.DualWeylModule

section SinglePlace

variable {N : ℕ} {μ μ₀ : YoungDiagram} {e e₀ : ℤ}

/-- **Interlacing from column splitting.** If `μ` has row lengths `γ.rowLen i + κ'.rowLen i` for
`i < N + 1` and `μ₀` satisfies `μ₀.rowLen i + d = γ.rowLen (i + 1) + κ'.rowLen i` for `i < N`,
then the shifted dominant weight `(weightOfShape N μ₀).shift (e + d)` interlaces
`(weightOfShape (N + 1) μ).shift e`, with successive gaps `γ.rowLen i - γ.rowLen (i + 1)` and
`κ'.rowLen i - κ'.rowLen (i + 1)`. -/
theorem mem_interlacingWeights_of_rowLen_split {γ κ' : YoungDiagram} {d : ℕ}
    (hμ : ∀ i : Fin (N + 1), μ.rowLen i = γ.rowLen i + κ'.rowLen i)
    (hμ₀ : ∀ i : Fin N, μ₀.rowLen i + d = γ.rowLen (i + 1) + κ'.rowLen i) :
    (weightOfShape N μ₀).shift (e + d) ∈
      interlacingWeights ((weightOfShape (N + 1) μ).shift e) := by
  rw [mem_interlacingWeights, interlaces_iff]
  refine ⟨Nat.le_succ N, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have h1 := hμ j
    have h0 := hμ₀ i
    have hγ : γ.rowLen (i + 1) ≤ γ.rowLen i := γ.rowLen_anti i (i + 1) (Nat.le_succ i)
    rw [hij] at h1
    simp only [DominantWeight.shift, weightOfShape, hij]
    omega
  · have h2 := hμ j
    have h0 := hμ₀ i
    have hj : (j : ℕ) = i + 1 := by omega
    have hκ' : κ'.rowLen (i + 1) ≤ κ'.rowLen i := κ'.rowLen_anti i (i + 1) (Nat.le_succ i)
    rw [hj] at h2
    simp only [DominantWeight.shift, weightOfShape, hj]
    omega

variable [DecidableEq (BoundedSSYT (N + 1) μ)] [DecidableEq (BoundedSSYT N μ₀)]

/-- **Unitary trick for branching intertwiners.** A complex matrix intertwines
`schurRep μ e ∘ glBlockSucc` with `schurRep μ₀ e₀` for all `g : GL (Fin N) ℂ` if and only if it
does so for all unitary matrices `u : unitaryGroup (Fin N) ℂ`. -/
theorem schurRep_glBlockSucc_equivariant_iff_unitary
    (T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) μ) ℂ) :
    (∀ g : GL (Fin N) ℂ,
      T * (schurRep (R := ℂ) (N := N + 1) μ e (glBlockSucc ℂ N g) : Matrix _ _ ℂ) =
        (schurRep (R := ℂ) (N := N) μ₀ e₀ g : Matrix _ _ ℂ) * T) ↔
    (∀ u : unitaryGroup (Fin N) ℂ,
      T * (schurRep (R := ℂ) (N := N + 1) μ e
          (glBlockSucc ℂ N (Unitary.toUnits u)) : Matrix _ _ ℂ) =
        (schurRep (R := ℂ) (N := N) μ₀ e₀ (Unitary.toUnits u) : Matrix _ _ ℂ) * T) := by
  constructor
  · intro h u
    exact h (Unitary.toUnits u)
  · intro hu g
    have hint : Representation.IsIntertwiningMap
        ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
        (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀)) T.mulVecLin :=
      IsRationalRep.isIntertwiningMap_of_comp_toUnits
        ((isRationalRep_ofGL_schurRep (N + 1) μ e).comp_glBlockSucc)
        (isRationalRep_ofGL_schurRep N μ₀ e₀)
        ⟨fun u v ↦ by
          simpa [Representation.ofGL_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
            Matrix.smul_mulVec] using congrArg (· *ᵥ v) (hu u)⟩
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun v ↦ ?_
    simpa [Representation.ofGL_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.smul_mulVec] using hint.isIntertwining g v

/-- **Multiplicity-free branching dimension for Schur-matrix representations.** When
`μ.colLen 0 ≤ N + 1` and `μ₀.colLen 0 ≤ N`, the space of `GL (Fin N) ℂ`-intertwiners from
`(ofGL (schurRep μ e)).comp (glBlockSucc ℂ N)` to `ofGL (schurRep μ₀ e₀)` has dimension `1` if
`(weightOfShape N μ₀).shift e₀` interlaces `(weightOfShape (N + 1) μ).shift e`, and `0`
otherwise. -/
theorem finrank_intertwiningMap_ofGL_schurRep_comp_glBlockSucc
    (hμ : μ.colLen 0 ≤ N + 1) (hμ₀ : μ₀.colLen 0 ≤ N) :
    finrank ℂ (IntertwiningMap
        ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
        (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀))) =
      if (weightOfShape N μ₀).shift e₀ ∈ interlacingWeights ((weightOfShape (N + 1) μ).shift e)
      then 1 else 0 := by
  classical
  set l : DominantWeight (N + 1) := (weightOfShape (N + 1) μ).shift e
  set m : DominantWeight N := (weightOfShape N μ₀).shift e₀
  obtain ⟨e₁⟩ := nonempty_equiv_ofGL_schurRep_rationalWeylRep (N + 1) μ hμ e
  obtain ⟨e₂⟩ := nonempty_equiv_ofGL_schurRep_rationalWeylRep N μ₀ hμ₀ e₀
  obtain ⟨ebr⟩ := nonempty_equiv_rationalWeylRep_comp_glBlockSucc N l
  let _ (j : interlacingWeights l) :
      AddCommGroup (weylModuleOfShape ℂ N (j : DominantWeight N).detShiftShape).toSubmodule :=
    inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ N m.detShiftShape).toSubmodule := inferInstance
  let eComp : Representation.Equiv
      ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
      (Representation.directSum fun j : interlacingWeights l ↦ rationalWeylRep ℂ N j) :=
    Representation.Equiv.trans
      { toLinearEquiv := e₁.toLinearEquiv
        isIntertwining' g := e₁.isIntertwining' (glBlockSucc ℂ N g) } ebr
  let eCongr : IntertwiningMap
      ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
      (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀)) ≃ₗ[ℂ]
      IntertwiningMap
        (Representation.directSum fun j : interlacingWeights l ↦ rationalWeylRep ℂ N j)
        (rationalWeylRep ℂ N m) :=
    { toFun f := (e₂.toIntertwiningMap.comp f).comp eComp.symm.toIntertwiningMap
      invFun f := (e₂.symm.toIntertwiningMap.comp f).comp eComp.toIntertwiningMap
      left_inv f := IntertwiningMap.ext <| LinearMap.ext fun x ↦ by simp
      right_inv f := IntertwiningMap.ext <| LinearMap.ext fun x ↦ by simp
      map_add' _ _ := IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by simp
      map_smul' _ _ := IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by simp }
  rw [(eCongr.trans (IntertwiningMap.directSumLeftLinearEquiv
      (fun j : interlacingWeights l ↦ rationalWeylRep ℂ N j) (rationalWeylRep ℂ N m))).finrank_eq,
    Module.finrank_pi_fintype]
  have hdim (j : interlacingWeights l) :
      finrank ℂ (IntertwiningMap (rationalWeylRep ℂ N j) (rationalWeylRep ℂ N m)) =
        if (j : DominantWeight N) = m then 1 else 0 := by
    by_cases hjm : (j : DominantWeight N) = m
    · rw [hjm]; simp [IsIrreducible.finrank_intertwiningMap_self]
    · have : IsEmpty ((rationalWeylRep ℂ N j).Equiv (rationalWeylRep ℂ N m)) :=
        ⟨fun e ↦ hjm ((nonempty_equiv_rationalWeylRep_iff ℂ).mp ⟨e⟩)⟩
      simp [hjm, finrank_zero_of_subsingleton]
  simp_rw [hdim]
  rw [Finset.sum_coe_sort (interlacingWeights l)
    (fun j : DominantWeight N ↦ if j = m then 1 else 0)]
  simp [Finset.sum_ite_eq']

/-- **Existence and uniqueness of a single-place branching intertwiner.** When `μ.colLen 0 ≤ N + 1`,
`μ₀.colLen 0 ≤ N`, and `(weightOfShape N μ₀).shift e₀` interlaces
`(weightOfShape (N + 1) μ).shift e`, there is a nonzero `GL (Fin N) ℂ`-equivariant matrix `T₀`
whose complex multiples are all `unitaryGroup (Fin N) ℂ`-equivariant matrices. -/
theorem exists_ne_zero_schurRep_glBlockSucc_equivariant
    (hμ : μ.colLen 0 ≤ N + 1) (hμ₀ : μ₀.colLen 0 ≤ N)
    (hint : (weightOfShape N μ₀).shift e₀ ∈
      interlacingWeights ((weightOfShape (N + 1) μ).shift e)) :
    ∃ T₀ : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) μ) ℂ,
      T₀ ≠ 0 ∧
      (∀ g : GL (Fin N) ℂ,
        T₀ * (schurRep (R := ℂ) (N := N + 1) μ e (glBlockSucc ℂ N g) : Matrix _ _ ℂ) =
          (schurRep (R := ℂ) (N := N) μ₀ e₀ g : Matrix _ _ ℂ) * T₀) ∧
      ∀ T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) μ) ℂ,
        (∀ u : unitaryGroup (Fin N) ℂ,
          T * (schurRep (R := ℂ) (N := N + 1) μ e
              (glBlockSucc ℂ N (Unitary.toUnits u)) : Matrix _ _ ℂ) =
            (schurRep (R := ℂ) (N := N) μ₀ e₀ (Unitary.toUnits u) : Matrix _ _ ℂ) * T) →
        ∃ c : ℂ, T = c • T₀ := by
  have hfin : finrank ℂ (IntertwiningMap
      ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
      (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀))) = 1 := by
    simp [finrank_intertwiningMap_ofGL_schurRep_comp_glBlockSucc hμ hμ₀, hint]
  obtain ⟨f₀, hf₀_ne, hf₀_span⟩ := finrank_eq_one_iff'.mp hfin
  refine ⟨LinearMap.toMatrix' f₀.toLinearMap, ?_, ?_, ?_⟩
  · intro h0
    apply hf₀_ne
    refine IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)
    simpa [LinearMap.toMatrix'_apply, Matrix.mulVecLin_apply] using
      congrArg (fun M : Matrix _ _ ℂ ↦ M *ᵥ v) h0
  · intro g
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun v ↦ ?_
    simpa [Representation.ofGL_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.smul_mulVec] using congrArg (· v) (f₀.isIntertwining' g)
  · intro T hTu
    have hTg := (schurRep_glBlockSucc_equivariant_iff_unitary T).mpr hTu
    let fT : IntertwiningMap
        ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
        (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀)) :=
      ⟨T.mulVecLin, fun g ↦ LinearMap.ext fun v ↦ by
        simpa [Representation.ofGL_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          Matrix.smul_mulVec] using congrArg (· *ᵥ v) (hTg g)⟩
    obtain ⟨c, hc⟩ := hf₀_span fT
    refine ⟨c, ?_⟩
    have hmat := congrArg (fun f ↦ LinearMap.toMatrix' f.toLinearMap) hc.symm
    simpa [fT] using hmat

end SinglePlace

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
variable {N : Φ → ℕ} {μ μ₀ : Φ → YoungDiagram} {e e₀ : Φ → ℤ}
variable [∀ τ, DecidableEq (BoundedSSYT (N τ + 1) (μ τ))]
variable [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ₀ τ))]

/-- **Existence of a nonzero multi-place branching intertwiner.** When the shifted highest weight
`(weightOfShape (N τ) (μ₀ τ)).shift (e₀ τ)` interlaces `(weightOfShape (N τ + 1) (μ τ)).shift (e τ)`
at every place `τ`, the Kronecker product of single-place intertwiners yields a nonzero
`∏ τ, GL (Fin (N τ)) ℂ`-equivariant matrix. -/
theorem exists_ne_zero_prodSchurRep_glBlockSucc_equivariant
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ + 1) (hμ₀ : ∀ τ, (μ₀ τ).colLen 0 ≤ N τ)
    (hint : ∀ τ, (weightOfShape (N τ) (μ₀ τ)).shift (e₀ τ) ∈
      interlacingWeights ((weightOfShape (N τ + 1) (μ τ)).shift (e τ))) :
    ∃ T₀ : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ,
      T₀ ≠ 0 ∧
      ∀ g : ∀ τ, GL (Fin (N τ)) ℂ,
        T₀ * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
            (fun τ ↦ glBlockSucc ℂ (N τ) (g τ)) : Matrix _ _ ℂ) =
          (prodSchurRep (R := ℂ) (N := N) μ₀ e₀ g : Matrix _ _ ℂ) * T₀ := by
  choose T hT_ne hT_eq _ using fun τ ↦
    exists_ne_zero_schurRep_glBlockSucc_equivariant (hμ τ) (hμ₀ τ) (hint τ)
  refine ⟨kroneckerPi T, ?_, ?_⟩
  · have hpair : ∀ τ, ∃ i j, T τ i j ≠ 0 := fun τ ↦ by
      by_contra hall
      push Not at hall
      exact hT_ne τ (Matrix.ext fun i j ↦ hall i j)
    choose i j hij using hpair
    intro h0
    have hprod := congrFun (congrFun h0 i) j
    simp only [kroneckerPi_apply, Matrix.zero_apply] at hprod
    exact Finset.prod_ne_zero_iff.mpr (fun τ _ ↦ hij τ) hprod
  · intro g
    rw [coe_prodSchurRep_eq_kroneckerPi, coe_prodSchurRep_eq_kroneckerPi,
      ← kroneckerPi_mul, ← kroneckerPi_mul]
    congr 1
    funext τ
    exact hT_eq τ (g τ)

/-- Evaluating `prodSchurRep` on a single-coordinate group element `Pi.mulSingle τ₀ k` gives a
Kronecker product equal to `1` at every place `τ ≠ τ₀` and `schurRep (μ τ₀) (e τ₀) k` at `τ₀`. -/
theorem coe_prodSchurRep_mulSingle (τ₀ : Φ) (k : GL (Fin (N τ₀)) ℂ) :
    (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
        (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ₀ k) : Matrix _ _ ℂ) =
      kroneckerPi (Function.update
        (β := fun τ ↦ Matrix (BoundedSSYT (N τ) (μ₀ τ)) (BoundedSSYT (N τ) (μ₀ τ)) ℂ)
        (fun _ ↦ 1) τ₀ (schurRep (R := ℂ) (N := N τ₀) (μ₀ τ₀) (e₀ τ₀) k : Matrix _ _ ℂ)) := by
  rw [coe_prodSchurRep_eq_kroneckerPi]
  congr 1
  funext τ
  by_cases hτ : τ = τ₀
  · subst hτ; simp
  · simp [hτ]

/-- **Single-coordinate unitary trick for multi-place branching intertwiners.** If a complex matrix
`T` intertwines `prodSchurRep μ e` (along `glBlockSucc`) with `prodSchurRep μ₀ e₀` on
`∏ τ, unitaryGroup (Fin (N τ)) ℂ`, then it intertwines them on every single-coordinate element
`Pi.mulSingle τ₀ h` (`h : GL (Fin (N τ₀)) ℂ`). -/
theorem prodSchurRep_glBlockSucc_mulSingle_equivariant
    (T : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ)
    (hu : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
          (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T)
    (τ₀ : Φ) (h : GL (Fin (N τ₀)) ℂ) :
    T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
        (fun τ ↦ glBlockSucc ℂ (N τ)
          (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ₀ h τ)) : Matrix _ _ ℂ) =
      (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
        (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ₀ h) : Matrix _ _ ℂ) * T := by
  let singleGL (k : GL (Fin (N τ₀)) ℂ) : ∀ τ, GL (Fin (N τ)) ℂ :=
    Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ₀ k
  have hgl (k : GL (Fin (N τ₀)) ℂ) :
      (fun τ ↦ glBlockSucc ℂ (N τ) (singleGL k τ)) =
        Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ + 1)) ℂ) τ₀ (glBlockSucc ℂ (N τ₀) k) := by
    funext τ; by_cases hτ : τ = τ₀ <;> [subst hτ; skip] <;> [simp [singleGL]; simp [singleGL, hτ]]
  have hmul (a : ∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (b : ∀ τ, BoundedSSYT (N τ + 1) (μ τ))
      (k : GL (Fin (N τ₀)) ℂ) :
      (T * Units.val (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (singleGL k τ)))) a b =
        ((Matrix.of fun i j ↦ T (Function.update a τ₀ i) (Function.update b τ₀ j)) *
          Units.val (schurRep (R := ℂ) (N := N τ₀ + 1) (μ τ₀) (e τ₀)
            (glBlockSucc ℂ (N τ₀) k))) (a τ₀) (b τ₀) ∧
      (Units.val (prodSchurRep (R := ℂ) (N := N) μ₀ e₀ (singleGL k)) * T) a b =
        (Units.val (schurRep (R := ℂ) (N := N τ₀) (μ₀ τ₀) (e₀ τ₀) k) *
          (Matrix.of fun i j ↦ T (Function.update a τ₀ i) (Function.update b τ₀ j)))
          (a τ₀) (b τ₀) := by
    rw [hgl, coe_prodSchurRep_mulSingle (N := fun τ ↦ N τ + 1) (μ₀ := μ) (e₀ := e),
      coe_prodSchurRep_mulSingle (N := N) (μ₀ := μ₀) (e₀ := e₀),
      mul_kroneckerPi_update_one, kroneckerPi_update_one_mul, Matrix.mul_apply, Matrix.mul_apply]
    simp
  ext a b
  let S : Matrix (BoundedSSYT (N τ₀) (μ₀ τ₀)) (BoundedSSYT (N τ₀ + 1) (μ τ₀)) ℂ :=
    Matrix.of fun i j ↦ T (Function.update a τ₀ i) (Function.update b τ₀ j)
  have hS := (schurRep_glBlockSucc_equivariant_iff_unitary (μ := μ τ₀) (μ₀ := μ₀ τ₀)
      (e := e τ₀) (e₀ := e₀ τ₀) S).mpr fun u₀ ↦ by
    ext i j
    have h1 := hmul (Function.update a τ₀ i) (Function.update b τ₀ j) (Unitary.toUnits u₀)
    have hu0 := congrFun (congrFun (hu (Pi.mulSingle (M := fun τ ↦ unitaryGroup (Fin (N τ)) ℂ)
      τ₀ u₀)) (Function.update a τ₀ i)) (Function.update b τ₀ j)
    have hms_τ : ∀ τ, Unitary.toUnits
        (Pi.mulSingle (M := fun τ ↦ unitaryGroup (Fin (N τ)) ℂ) τ₀ u₀ τ) =
        singleGL (Unitary.toUnits u₀) τ := fun τ ↦ by
      by_cases hτ : τ = τ₀
      · subst hτ; simp [singleGL]
      · simp [singleGL, hτ]
    simp only [hms_τ, Function.update_idem, Function.update_self] at hu0 h1
    exact h1.1.symm.trans (hu0.trans h1.2)
  exact (hmul a b h).1.trans ((congrFun (congrFun (hS h) (a τ₀)) (b τ₀)).trans (hmul a b h).2.symm)

/-- **Multi-place unitary trick for branching intertwiners.** A complex matrix intertwines
`prodSchurRep μ e` (along `glBlockSucc`) with `prodSchurRep μ₀ e₀` for all
`g : ∀ τ, GL (Fin (N τ)) ℂ` if and only if it does so for all
`u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ`. -/
theorem prodSchurRep_glBlockSucc_equivariant_iff_unitary
    (T : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ) :
    (∀ g : ∀ τ, GL (Fin (N τ)) ℂ,
      T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := N) μ₀ e₀ g : Matrix _ _ ℂ) * T) ↔
    (∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
          (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T) := by
  refine ⟨fun h u ↦ h fun τ ↦ Unitary.toUnits (u τ), fun hu g ↦ ?_⟩
  have hprod : ∀ s : Finset Φ,
      T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (if τ ∈ s then g τ else 1)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := N) μ₀ e₀ (fun τ ↦ if τ ∈ s then g τ else 1) :
          Matrix _ _ ℂ) * T := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have h1 : (fun τ ↦ if τ ∈ (∅ : Finset Φ) then g τ else 1) = 1 := funext fun _ ↦ by simp
      have h2 : (fun τ ↦ glBlockSucc ℂ (N τ) (if τ ∈ (∅ : Finset Φ) then g τ else 1)) = 1 :=
        funext fun _ ↦ by simp
      rw [h1, h2, map_one, map_one, Units.val_one, Units.val_one, Matrix.mul_one, Matrix.one_mul]
    | cons τ s hτ ih =>
      have hfac : (fun x ↦ if x ∈ Finset.cons τ s hτ then g x else 1) =
          Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ (g τ) *
            fun x ↦ if x ∈ s then g x else 1 := by
        funext x; by_cases hx : x = τ
        · subst hx; simp [hτ]
        · simp [hx]
      have hfacL : (fun x ↦ glBlockSucc ℂ (N x) (if x ∈ Finset.cons τ s hτ then g x else 1)) =
          (fun x ↦ glBlockSucc ℂ (N x)
            (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ (g τ) x)) *
          (fun x ↦ glBlockSucc ℂ (N x) (if x ∈ s then g x else 1)) := by
        funext x
        rw [show (if x ∈ Finset.cons τ s hτ then g x else 1) =
          (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ (g τ) *
            fun y ↦ if y ∈ s then g y else 1) x from congrFun hfac x, Pi.mul_apply, map_mul]
        rfl
      rw [hfac, hfacL, map_mul, map_mul, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc,
        prodSchurRep_glBlockSucc_mulSingle_equivariant T hu τ (g τ),
        Matrix.mul_assoc, ih, Matrix.mul_assoc]
  simpa using hprod Finset.univ

/-- **Nonvanishing of a spanning branching matrix.** If every
`∏ τ, unitaryGroup (Fin (N τ)) ℂ`-equivariant matrix is a complex multiple of `br`, then `br ≠ 0`
whenever the shifted highest weights interlace at every place. -/
theorem ne_zero_of_spans_unitary_branching
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ + 1) (hμ₀ : ∀ τ, (μ₀ τ).colLen 0 ≤ N τ)
    (hint : ∀ τ, (weightOfShape (N τ) (μ₀ τ)).shift (e₀ τ) ∈
      interlacingWeights ((weightOfShape (N τ + 1) (μ τ)).shift (e τ)))
    (br : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ)
    (hspan : ∀ T : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ,
      (∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
            (fun τ ↦ glBlockSucc ℂ (N τ) (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
          (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
            (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T) →
      ∃ c : ℂ, T = c • br) :
    br ≠ 0 := by
  obtain ⟨T₀, hT₀_ne, hT₀_eq⟩ :=
    exists_ne_zero_prodSchurRep_glBlockSucc_equivariant hμ hμ₀ hint
  obtain ⟨c, hc⟩ := hspan T₀ fun u ↦ hT₀_eq fun τ ↦ Unitary.toUnits (u τ)
  rintro rfl
  simp [hc] at hT₀_ne

/-- **Characterization of the branching intertwiner line.** If `br` is
`∏ τ, unitaryGroup (Fin (N τ)) ℂ`-equivariant and its complex multiples exhaust the
`∏ τ, unitaryGroup (Fin (N τ)) ℂ`-equivariant matrices, then a complex matrix `T` is
`∏ τ, GL (Fin (N τ)) ℂ`-equivariant if and only if `T = c • br` for some `c : ℂ`. -/
theorem prodSchurRep_glBlockSucc_equivariant_iff_exists_smul
    (br : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ)
    (hbr : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
          (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * br)
    (hspan : ∀ T : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ,
      (∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
            (fun τ ↦ glBlockSucc ℂ (N τ) (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
          (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
            (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T) →
      ∃ c : ℂ, T = c • br)
    (T : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ) :
    (∀ g : ∀ τ, GL (Fin (N τ)) ℂ,
      T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := N) μ₀ e₀ g : Matrix _ _ ℂ) * T) ↔
    ∃ c : ℂ, T = c • br :=
  (prodSchurRep_glBlockSucc_equivariant_iff_unitary T).trans
    ⟨hspan T, by rintro ⟨c, rfl⟩ u; rw [Matrix.smul_mul, Matrix.mul_smul, hbr u]⟩

end MultiPlace

end TauCeti.DualWeylModule
