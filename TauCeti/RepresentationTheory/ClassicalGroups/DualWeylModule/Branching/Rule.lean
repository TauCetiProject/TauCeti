/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Count
public import TauCeti.RepresentationTheory.OfGL

import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic

/-!
# Branching rule and intertwiner lines for Schur-matrix Weyl representations

This file connects the Schur-matrix model `TauCeti.DualWeylModule.schurRep` (and its multi-place
Kronecker product `TauCeti.DualWeylModule.prodSchurRep`) to the multiplicity-free branching rule
from `GL (N + 1) ℂ` to `GL N ℂ` (`TauCeti.nonempty_equiv_rationalWeylRep_comp_glBlockSucc`).

## Main results

* `TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_comp_glBlockSucc`: the restriction to
  `GL (Fin N) ℂ` is a direct sum of Schur-matrix representations, one per interlacing weight.
* `TauCeti.DualWeylModule.schurRep_glBlockSucc_equivariant_iff_unitary`: a complex matrix
  intertwines `schurRep μ e ∘ glBlockSucc` with `schurRep μ₀ e₀` on `GL (Fin N) ℂ` if and only
  if it intertwines them on `unitaryGroup (Fin N) ℂ`.
* `TauCeti.DualWeylModule.finrank_intertwiningMap_ofGL_schurRep_comp_glBlockSucc`: when
  `μ.colLen 0 ≤ N + 1` and `μ₀.colLen 0 ≤ N`, the space of `GL (Fin N) ℂ`-intertwiners from
  `(ofGL (schurRep μ e)).comp (glBlockSucc ℂ N)` to `ofGL (schurRep μ₀ e₀)` has dimension `1`
  when `(weightOfShape N μ₀).shift e₀` interlaces `(weightOfShape (N + 1) μ).shift e`, and `0`
  otherwise.
* `TauCeti.DualWeylModule.finrank_intertwiningMap_ofGL_schurRep_comp_glBlockSucc_comp_toUnits`
  gives the same dimension for the unitary block action.
* `TauCeti.DualWeylModule.exists_ne_zero_schurRep_glBlockSucc_equivariant`: when
  `μ.colLen 0 ≤ N + 1`, `μ₀.colLen 0 ≤ N`, and `(weightOfShape N μ₀).shift e₀` interlaces
  `(weightOfShape (N + 1) μ).shift e`, there is a nonzero `GL (Fin N) ℂ`-equivariant matrix
  spanning all `unitaryGroup (Fin N) ℂ`-equivariant matrices.
* `TauCeti.DualWeylModule.colLen_le_and_mem_interlacingWeights_of_ne_zero_equivariant`: conversely,
  a nonzero `unitaryGroup (Fin N) ℂ`-equivariant matrix forces both shape bounds and interlacing.
* `TauCeti.DualWeylModule.exists_ne_zero_prodSchurRep_glBlockSucc_equivariant`: for a finite
  family satisfying `(μ τ).colLen 0 ≤ N τ + 1`, `(μ₀ τ).colLen 0 ≤ N τ`, and interlacing at every
  place `τ`, the Kronecker product of single-place intertwiners gives a nonzero
  `∏ τ, GL (Fin (N τ)) ℂ`-equivariant matrix.
* `TauCeti.DualWeylModule.prodSchurRep_glBlockSucc_equivariant_iff_unitary`: a complex matrix
  intertwines `prodSchurRep μ e` (along `glBlockSucc`) with `prodSchurRep μ₀ e₀` on
  `∏ τ, GL (Fin (N τ)) ℂ` if and only if it intertwines them on
  `∏ τ, unitaryGroup (Fin (N τ)) ℂ`.
* `TauCeti.DualWeylModule.exists_eq_smul_kroneckerPi_of_prodSchurRep_glBlockSucc_equivariant`:
  any Kronecker product of nonzero single-place `unitaryGroup (Fin (N τ)) ℂ`-equivariant matrices
  spans all `∏ τ, unitaryGroup (Fin (N τ)) ℂ`-equivariant complex matrices (the shape bounds and
  interlacing are derived from the existence of nonzero intertwiners).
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

## Provenance

`TauCeti.DualWeylModule.exists_eq_smul_kroneckerPi_of_prodSchurRep_glBlockSucc_equivariant`
supplies the Kronecker-product spanning step for the multi-place branching uniqueness in
`New.GL.exists_branching_matrix` in `grh/src/Lib/GLn/Branching/IntegralMap.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), in Tau Ceti's semistandard-tableau model `prodSchurRep`.
-/

public section

open Matrix Module Representation

namespace TauCeti.DualWeylModule

section SinglePlace

variable {N : ℕ} {μ μ₀ : YoungDiagram} {e e₀ : ℤ}
variable [DecidableEq (BoundedSSYT (N + 1) μ)] [DecidableEq (BoundedSSYT N μ₀)]

attribute [local instance] Classical.decEq in
/-- The restriction of the determinant-twisted Schur action to the upper-left block is a direct
sum of Schur actions, one for each interlacing weight. The summands use their determinant-shifted
shapes. -/
theorem nonempty_equiv_ofGL_schurRep_comp_glBlockSucc (hμ : μ.colLen 0 ≤ N + 1) (e : ℤ) :
    let l := (weightOfShape (N + 1) μ).shift e
    Nonempty (Representation.Equiv ((ofGL (schurRep (R := ℂ) μ e)).comp (glBlockSucc ℂ N))
      (directSum fun m : interlacingWeights l ↦
        ofGL (schurRep (m : DominantWeight N).detShiftShape (m : DominantWeight N).detShift))) := by
  intro l
  let _ (m : interlacingWeights l) :
      AddCommGroup (weylModuleOfShape ℂ N (m : DominantWeight N).detShiftShape).toSubmodule :=
    inferInstance
  obtain ⟨eqμ⟩ := nonempty_equiv_ofGL_schurRep_rationalWeylRep (N + 1) μ hμ e
  obtain ⟨br⟩ := nonempty_equiv_rationalWeylRep_comp_glBlockSucc N l
  have h (m : DominantWeight N) : Nonempty
      ((ofGL (schurRep (R := ℂ) m.detShiftShape m.detShift)).Equiv (rationalWeylRep ℂ N m)) := by
    have hw := nonempty_equiv_ofGL_schurRep_rationalWeylRep
      N m.detShiftShape m.colLen_zero_detShiftShape_le m.detShift
    rwa [m.shift_weightOfShape_detShiftShape] at hw
  exact ⟨((eqμ.res (glBlockSucc ℂ N)).trans br).trans
    (directSumEquivCongr fun m ↦ (h m).some.symm)⟩

private theorem isIntertwiningMap_schurRep_glBlockSucc_iff
    (T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) μ) ℂ) :
    Representation.IsIntertwiningMap
        ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
        (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀)) T.mulVecLin ↔
      ∀ g : GL (Fin N) ℂ,
        T * (schurRep (R := ℂ) (N := N + 1) μ e (glBlockSucc ℂ N g) : Matrix _ _ ℂ) =
          (schurRep (R := ℂ) (N := N) μ₀ e₀ g : Matrix _ _ ℂ) * T := by
  rw [← MonoidHom.comp_id (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀))]
  exact isIntertwiningMap_ofGL_comp_mulVecLin_iff (schurRep (R := ℂ) (N := N + 1) μ e)
    (schurRep (R := ℂ) (N := N) μ₀ e₀) (glBlockSucc ℂ N) (MonoidHom.id _) T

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
  · intro hu
    have hu' : Representation.IsIntertwiningMap
        (((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N)).comp
          Unitary.toUnits)
        ((Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀)).comp Unitary.toUnits)
        T.mulVecLin := by
      rw [MonoidHom.comp_assoc]
      exact (isIntertwiningMap_ofGL_comp_mulVecLin_iff (schurRep (R := ℂ) (N := N + 1) μ e)
        (schurRep (R := ℂ) (N := N) μ₀ e₀) ((glBlockSucc ℂ N).comp Unitary.toUnits)
        Unitary.toUnits T).mpr hu
    exact (isIntertwiningMap_schurRep_glBlockSucc_iff T).mp
      (IsRationalRep.isIntertwiningMap_of_comp_toUnits
        ((isRationalRep_ofGL_schurRep (N + 1) μ e).comp_glBlockSucc)
        (isRationalRep_ofGL_schurRep N μ₀ e₀) hu')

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
  obtain ⟨e₁⟩ := nonempty_equiv_ofGL_schurRep_rationalWeylRep (N + 1) μ hμ e
  obtain ⟨e₂⟩ := nonempty_equiv_ofGL_schurRep_rationalWeylRep N μ₀ hμ₀ e₀
  exact ((e₁.res (glBlockSucc ℂ N)).intertwiningMapCongr e₂).finrank_eq.trans
    (finrank_intertwiningMap_from_rationalWeylRep_comp_glBlockSucc _ _)

/-- The space of maps from the larger Schur representation to the smaller one intertwining the
unitary block action has dimension one for interlacing weights and zero otherwise. -/
theorem finrank_intertwiningMap_ofGL_schurRep_comp_glBlockSucc_comp_toUnits
    (hμ : μ.colLen 0 ≤ N + 1) (hμ₀ : μ₀.colLen 0 ≤ N) :
    finrank ℂ (IntertwiningMap
        (((ofGL (schurRep (R := ℂ) μ e)).comp (glBlockSucc ℂ N)).comp Unitary.toUnits)
        ((ofGL (schurRep (R := ℂ) μ₀ e₀)).comp Unitary.toUnits)) =
      if (weightOfShape N μ₀).shift e₀ ∈ interlacingWeights ((weightOfShape (N + 1) μ).shift e)
      then 1 else 0 := by
  have hρ := (isRationalRep_ofGL_schurRep (N + 1) μ e).comp_glBlockSucc
  have hσ := isRationalRep_ofGL_schurRep N μ₀ e₀
  exact (hρ.intertwiningMapEquiv hσ).finrank_eq.trans
    (finrank_intertwiningMap_ofGL_schurRep_comp_glBlockSucc hμ hμ₀)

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
    exact hf₀_ne (IntertwiningMap.ext (LinearMap.toMatrix'.injective (h0.trans (map_zero _).symm)))
  · refine (isIntertwiningMap_schurRep_glBlockSucc_iff (LinearMap.toMatrix' f₀.toLinearMap)).mp ?_
    rw [LinearMap.mulVecLin_toMatrix']
    exact ⟨fun g v ↦ congrArg (· v) (f₀.isIntertwining' g)⟩
  · intro T hTu
    have hintT := (isIntertwiningMap_schurRep_glBlockSucc_iff T).mpr
      ((schurRep_glBlockSucc_equivariant_iff_unitary T).mpr hTu)
    let fT : IntertwiningMap
        ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
        (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀)) :=
      ⟨T.mulVecLin, fun g ↦ LinearMap.ext fun v ↦ hintT.isIntertwining g v⟩
    obtain ⟨c, hc⟩ := hf₀_span fT
    refine ⟨c, ?_⟩
    have hmat := congrArg (fun f ↦ LinearMap.toMatrix' f.toLinearMap) hc.symm
    rw [IntertwiningMap.toLinearMap_smul, map_smul] at hmat
    exact (Matrix.toMatrix'_mulVecLin T).symm.trans hmat

/-- **Converse to single-place branching existence.** If there is a nonzero
`unitaryGroup (Fin N) ℂ`-equivariant matrix between `schurRep μ e ∘ glBlockSucc` and
`schurRep μ₀ e₀`, then `μ.colLen 0 ≤ N + 1`, `μ₀.colLen 0 ≤ N`, and
`(weightOfShape N μ₀).shift e₀` interlaces `(weightOfShape (N + 1) μ).shift e`. -/
theorem colLen_le_and_mem_interlacingWeights_of_ne_zero_equivariant
    {B : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) μ) ℂ} (hB_ne : B ≠ 0)
    (hB_eq : ∀ u : unitaryGroup (Fin N) ℂ,
      B * (schurRep (R := ℂ) (N := N + 1) μ e
          (glBlockSucc ℂ N (Unitary.toUnits u)) : Matrix _ _ ℂ) =
        (schurRep (R := ℂ) (N := N) μ₀ e₀ (Unitary.toUnits u) : Matrix _ _ ℂ) * B) :
    μ.colLen 0 ≤ N + 1 ∧ μ₀.colLen 0 ≤ N ∧
      (weightOfShape N μ₀).shift e₀ ∈
        interlacingWeights ((weightOfShape (N + 1) μ).shift e) := by
  have hμ : μ.colLen 0 ≤ N + 1 := by
    by_contra hlt
    have : IsEmpty (BoundedSSYT (N + 1) μ) :=
      BoundedSSYT.isEmpty_of_lt_colLen (Nat.lt_of_not_ge hlt)
    exact hB_ne (Matrix.ext fun _ c ↦ isEmptyElim c)
  have hμ₀ : μ₀.colLen 0 ≤ N := by
    by_contra hlt
    have : IsEmpty (BoundedSSYT N μ₀) :=
      BoundedSSYT.isEmpty_of_lt_colLen (Nat.lt_of_not_ge hlt)
    exact hB_ne (Matrix.ext fun r _ ↦ isEmptyElim r)
  refine ⟨hμ, hμ₀, ?_⟩
  by_contra hnot
  have hfin : Module.finrank ℂ (IntertwiningMap
      ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
      (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀))) = 0 := by
    simp [finrank_intertwiningMap_ofGL_schurRep_comp_glBlockSucc hμ hμ₀, hnot]
  have hsub := Module.finrank_zero_iff.mp hfin
  have hgl := (isIntertwiningMap_schurRep_glBlockSucc_iff B).mpr
    ((schurRep_glBlockSucc_equivariant_iff_unitary B).mpr hB_eq)
  let fB := B.mulVecLin.intertwiningMap_of_isIntertwiningMap
    ((Representation.ofGL (schurRep (R := ℂ) (N := N + 1) μ e)).comp (glBlockSucc ℂ N))
    (Representation.ofGL (schurRep (R := ℂ) (N := N) μ₀ e₀))
    hgl.isIntertwining
  have hf0 : fB = 0 := Subsingleton.elim _ _
  exact hB_ne <| Matrix.mulVecLin_injective
    ((congrArg IntertwiningMap.toLinearMap hf0).trans
      (by rw [IntertwiningMap.zero_toLinearMap, Matrix.mulVecLin_zero]))

end SinglePlace

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
variable {N : Φ → ℕ} {μ μ₀ : Φ → YoungDiagram} {e e₀ : Φ → ℤ}
variable [∀ τ, DecidableEq (BoundedSSYT (N τ + 1) (μ τ))]
variable [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ₀ τ))]

/-- **Existence of a nonzero multi-place branching intertwiner.** When `(μ τ).colLen 0 ≤ N τ + 1`,
`(μ₀ τ).colLen 0 ≤ N τ`, and the shifted highest weight `(weightOfShape (N τ) (μ₀ τ)).shift (e₀ τ)`
interlaces `(weightOfShape (N τ + 1) (μ τ)).shift (e τ)` at every place `τ`, the Kronecker product
of single-place intertwiners yields a nonzero `∏ τ, GL (Fin (N τ)) ℂ`-equivariant matrix. -/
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
  · obtain ⟨i, j, hij⟩ := Matrix.exists_kroneckerPi_ne_zero hT_ne
    intro h0
    exact hij (by rw [h0, Matrix.zero_apply])
  · intro g
    rw [coe_prodSchurRep_eq_kroneckerPi, coe_prodSchurRep_eq_kroneckerPi,
      ← kroneckerPi_mul, ← kroneckerPi_mul]
    congr 1
    funext τ
    exact hT_eq τ (g τ)

/-- **Single-coordinate slice equivalence for multi-place branching intertwiners.** Intertwining
`prodSchurRep μ e` (along `glBlockSucc`) with `prodSchurRep μ₀ e₀` at `Pi.mulSingle τ₀ h` is
equivalent to every `τ₀`-slice intertwining `schurRep (μ τ₀) (e τ₀) (glBlockSucc _ _ h)` with
`schurRep (μ₀ τ₀) (e₀ τ₀) h`. -/
private theorem prodSchurRep_glBlockSucc_mulSingle_equivariant_iff_slice
    (T : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ)
    (τ₀ : Φ) (h : GL (Fin (N τ₀)) ℂ) :
    T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
        (fun τ ↦ glBlockSucc ℂ (N τ)
          (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ₀ h τ)) : Matrix _ _ ℂ) =
      (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
        (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ₀ h) : Matrix _ _ ℂ) * T ↔
    ∀ (i : ∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (j : ∀ τ, BoundedSSYT (N τ + 1) (μ τ)),
      (Matrix.of fun r c ↦ T (Function.update i τ₀ r) (Function.update j τ₀ c)) *
          (schurRep (R := ℂ) (N := N τ₀ + 1) (μ τ₀) (e τ₀)
            (glBlockSucc ℂ (N τ₀) h) : Matrix _ _ ℂ) =
        (schurRep (R := ℂ) (N := N τ₀) (μ₀ τ₀) (e₀ τ₀) h : Matrix _ _ ℂ) *
          Matrix.of fun r c ↦ T (Function.update i τ₀ r) (Function.update j τ₀ c) := by
  have hgl : (fun τ ↦ glBlockSucc ℂ (N τ) (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ₀ h τ)) =
      Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ + 1)) ℂ) τ₀ (glBlockSucc ℂ (N τ₀) h) :=
    funext fun τ ↦ Pi.apply_mulSingle (fun τ ↦ glBlockSucc ℂ (N τ)) (fun _ ↦ map_one _) τ₀ h τ
  rw [hgl, coe_prodSchurRep_mulSingle (N := fun τ ↦ N τ + 1) μ e,
    coe_prodSchurRep_mulSingle (N := N) μ₀ e₀, mul_kroneckerPi_update_one_eq_iff_slice]

/-- **Unitary slice equivariance for multi-place branching intertwiners.** If `T` intertwines
`prodSchurRep μ e` (along `glBlockSucc`) with `prodSchurRep μ₀ e₀` on
`∏ τ, unitaryGroup (Fin (N τ)) ℂ`, then every `τ₀`-slice of `T` is
`unitaryGroup (Fin (N τ₀)) ℂ`-equivariant. -/
private theorem prodSchurRep_glBlockSucc_slice_equivariant
    (T : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ)
    (hu : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
          (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T)
    (τ₀ : Φ) (i : ∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (j : ∀ τ, BoundedSSYT (N τ + 1) (μ τ))
    (u₀ : unitaryGroup (Fin (N τ₀)) ℂ) :
    (Matrix.of fun r c ↦ T (Function.update i τ₀ r) (Function.update j τ₀ c)) *
        (schurRep (R := ℂ) (N := N τ₀ + 1) (μ τ₀) (e τ₀)
          (glBlockSucc ℂ (N τ₀) (Unitary.toUnits u₀)) : Matrix _ _ ℂ) =
      (schurRep (R := ℂ) (N := N τ₀) (μ₀ τ₀) (e₀ τ₀) (Unitary.toUnits u₀) : Matrix _ _ ℂ) *
        Matrix.of fun r c ↦ T (Function.update i τ₀ r) (Function.update j τ₀ c) := by
  have hu0 := hu (Pi.mulSingle (M := fun τ ↦ unitaryGroup (Fin (N τ)) ℂ) τ₀ u₀)
  have hms : ∀ τ, Unitary.toUnits
      (Pi.mulSingle (M := fun τ ↦ unitaryGroup (Fin (N τ)) ℂ) τ₀ u₀ τ) =
      Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ₀ (Unitary.toUnits u₀) τ := fun τ ↦
    Pi.apply_mulSingle
      (fun τ ↦ (Unitary.toUnits : unitaryGroup (Fin (N τ)) ℂ →* GL (Fin (N τ)) ℂ))
      (fun _ ↦ map_one _) τ₀ u₀ τ
  simp_rw [hms] at hu0
  exact (prodSchurRep_glBlockSucc_mulSingle_equivariant_iff_slice T τ₀
    (Unitary.toUnits u₀)).mp hu0 i j

/-- **Single-coordinate unitary trick for multi-place branching intertwiners.** If a complex matrix
`T` intertwines `prodSchurRep μ e` (along `glBlockSucc`) with `prodSchurRep μ₀ e₀` on
`∏ τ, unitaryGroup (Fin (N τ)) ℂ`, then it intertwines them on every single-coordinate element
`Pi.mulSingle τ₀ h` (`h : GL (Fin (N τ₀)) ℂ`). -/
private theorem prodSchurRep_glBlockSucc_mulSingle_equivariant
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
        (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) ℂ) τ₀ h) : Matrix _ _ ℂ) * T :=
  (prodSchurRep_glBlockSucc_mulSingle_equivariant_iff_slice T τ₀ h).mpr fun i j ↦
    (schurRep_glBlockSucc_equivariant_iff_unitary (μ := μ τ₀) (μ₀ := μ₀ τ₀)
      (e := e τ₀) (e₀ := e₀ τ₀)
      (Matrix.of fun r c ↦ T (Function.update i τ₀ r) (Function.update j τ₀ c))).mpr
      (prodSchurRep_glBlockSucc_slice_equivariant T hu τ₀ i j) h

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
  let H : Submonoid (∀ τ, GL (Fin (N τ)) ℂ) :=
    { carrier := {x | T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (x τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := N) μ₀ e₀ x : Matrix _ _ ℂ) * T}
      one_mem' := by
        have h1 : (fun τ ↦ glBlockSucc ℂ (N τ) ((1 : ∀ τ, GL (Fin (N τ)) ℂ) τ)) = 1 :=
          funext fun _ ↦ map_one _
        simp only [Set.mem_ofPred_eq, h1, map_one, Units.val_one, Matrix.mul_one, Matrix.one_mul]
      mul_mem' {x y} hx hy := by
        have hmul : (fun τ ↦ glBlockSucc ℂ (N τ) ((x * y) τ)) =
            (fun τ ↦ glBlockSucc ℂ (N τ) (x τ)) * fun τ ↦ glBlockSucc ℂ (N τ) (y τ) :=
          funext fun _ ↦ map_mul _ _ _
        simp only [Set.mem_ofPred_eq, hmul, map_mul, Units.val_mul, ← Matrix.mul_assoc]
        rw [hx, Matrix.mul_assoc, hy, Matrix.mul_assoc] }
  exact Submonoid.pi_mem_of_mulSingle_mem (H := H) g fun τ ↦
    prodSchurRep_glBlockSucc_mulSingle_equivariant T hu τ (g τ)

/-- **Any Kronecker product of nonzero single-place branching intertwiners spans the multi-place
intertwiner line.** If each `B τ` is a nonzero `unitaryGroup (Fin (N τ)) ℂ`-equivariant matrix,
then every `∏ τ, unitaryGroup (Fin (N τ)) ℂ`-equivariant matrix `T` is a complex multiple of
`kroneckerPi B`. -/
theorem exists_eq_smul_kroneckerPi_of_prodSchurRep_glBlockSucc_equivariant
    (B : ∀ τ, Matrix (BoundedSSYT (N τ) (μ₀ τ)) (BoundedSSYT (N τ + 1) (μ τ)) ℂ)
    (hB_ne : ∀ τ, B τ ≠ 0)
    (hB_eq : ∀ τ (u : unitaryGroup (Fin (N τ)) ℂ),
      B τ * (schurRep (R := ℂ) (N := N τ + 1) (μ τ) (e τ)
          (glBlockSucc ℂ (N τ) (Unitary.toUnits u)) : Matrix _ _ ℂ) =
        (schurRep (R := ℂ) (N := N τ) (μ₀ τ) (e₀ τ) (Unitary.toUnits u) : Matrix _ _ ℂ) * B τ)
    (T : Matrix (∀ τ, BoundedSSYT (N τ) (μ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (μ τ)) ℂ)
    (hT : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) μ e
          (fun τ ↦ glBlockSucc ℂ (N τ) (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := N) μ₀ e₀
          (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T) :
    ∃ c : ℂ, T = c • kroneckerPi B := by
  refine Matrix.exists_eq_smul_kroneckerPi_of_slice B T fun τ₀ i j ↦ ?_
  obtain ⟨hμ, hμ₀, hint⟩ :=
    colLen_le_and_mem_interlacingWeights_of_ne_zero_equivariant (hB_ne τ₀) (hB_eq τ₀)
  obtain ⟨T₀, _, _, hspan₀⟩ :=
    exists_ne_zero_schurRep_glBlockSucc_equivariant hμ hμ₀ hint
  obtain ⟨cB, hcB⟩ := hspan₀ (B τ₀) (hB_eq τ₀)
  have hcB_ne : cB ≠ 0 := by rintro rfl; exact hB_ne τ₀ (by simpa using hcB)
  obtain ⟨cT, hcT⟩ := hspan₀ _ (prodSchurRep_glBlockSucc_slice_equivariant T hT τ₀ i j)
  exact ⟨cT * cB⁻¹, by rw [hcT, hcB, smul_smul, inv_mul_cancel_right₀ hcB_ne]⟩

/-- **Nonvanishing of a spanning branching matrix.** When `(μ τ).colLen 0 ≤ N τ + 1`,
`(μ₀ τ).colLen 0 ≤ N τ`, and the shifted highest weights interlace at every place `τ`, if every
`∏ τ, unitaryGroup (Fin (N τ)) ℂ`-equivariant matrix is a complex multiple of `br`, then
`br ≠ 0`. -/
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
