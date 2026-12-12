/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Glued.GluingMap
import TauCeti.Analysis.Sobolev.Strip.Glued.Kernel
import TauCeti.Analysis.Sobolev.Strip.Stabilizer
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Linear gluing over the strip with exact stabilizers

Let `D₁` and `D₂` be first-order operators over the strip `ℝ × [0, 1]`, from a Sobolev space
`jetClosure p S` to `Lᵖ`, with coefficient fields `M₁` and `M₂`, and let `D_R` be the operator of
the glued coefficient field along a neck of length `2 R`. Stabilizing the pieces by
`ιᵢ : Sᵢ → Lᵖ` and the glued operator by the translated stabilizers `j_R`, the obstruction map
`b_R` of `TauCeti.StripSobolev.gluingObstruction` fits into the exact sequence
`0 → ker D_R → E₁ × E₂ → S₁ × S₂ → coker D_R → 0`, where `Eᵢ` is the kernel of the stabilized
piece `(ξ, σ) ↦ Dᵢ ξ + ιᵢ σ`.

This file reads that sequence through the kernels and cokernels of the pieces themselves. Call a
stabilizer `ι : S → Lᵖ` of `D` **exact** if `ι` is injective and its range meets the range of `D`
only in `0`. Exactly then `ξ ↦ (ξ, 0)` identifies `ker D` with the stabilized kernel
(`ContinuousLinearMap.kerCoprodHom_bijective_iff`). If moreover the range of `ι` is a complement
of the range of `D`, as for the stabilizers of a Fredholm operator built in
`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero`, the stabilizer `S` maps
isomorphically onto the cokernel `Lᵖ ⧸ range D`
(`ContinuousLinearMap.parameterToCoker_bijective_iff`).

* **The gluing map on the kernels of the pieces.** For a right inverse `Q` of the stabilized glued
  operator `A_R`, `TauCeti.StripSobolev.gluingPieceKerMap` sends `(ξ₁, ξ₂) ∈ ker D₁ × ker D₂` to
  the pregluing of `((ξ₁, 0), (ξ₂, 0))` corrected along the range of `Q`. With exact stabilizers it
  is bijective exactly when the gluing map `E₁ × E₂ → E_R` of
  `TauCeti.StripSobolev.gluingKerMap` is (`TauCeti.StripSobolev.gluingPieceKerMap_bijective_iff`),
  and so for every sufficiently long neck
  (`TauCeti.StripSobolev.exists_forall_ge_forall_gluingPieceKerMap_bijective`).
* **The exact sequence.** Through a bijective gluing map on the kernels of the pieces, the
  sequence

  `0 → ker D_R → ker D₁ × ker D₂ → S₁ × S₂ → coker D_R → 0`

  is exact (`TauCeti.StripSobolev.gluingPieceKerInclusion_injective`,
  `TauCeti.StripSobolev.exact_gluingPieceKerInclusion_gluingPieceObstruction`,
  `TauCeti.StripSobolev.exact_gluingPieceObstruction_parameterToCoker`, and
  `ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective` for the last map, onto
  because `A_R` has the right inverse `Q`). Its middle map `b_R`
  (`TauCeti.StripSobolev.gluingPieceObstruction`) is minus the stabilizer component of the
  correction of the pregluing (`TauCeti.StripSobolev.gluingPieceObstruction_apply`). Two
  Fredholm pieces admit finite-dimensional stabilizers complementing their ranges, so that
  `Sᵢ ≃ coker Dᵢ`, for which the sequence is exact for every sufficiently long neck
  (`exists_forall_ge_exists_gluingPieceKerMap_bijective_of_isFredholm`).
* **Splitting.** Through these maps, the kernel of `D_R` is `ker D₁ × ker D₂` exactly when `b_R`
  vanishes (`TauCeti.StripSobolev.gluingPieceKerInclusion_surjective_iff`). Likewise
  `S₁ × S₂ → coker D_R` is injective, hence an isomorphism, exactly when `b_R` vanishes
  (`TauCeti.StripSobolev.parameterToCoker_injective_iff_gluingPieceObstruction_eq_zero`). When
  moreover the ranges of the stabilizers complement the ranges of the pieces, so that
  `Sᵢ ≃ coker Dᵢ`, a vanishing `b_R` gives `coker D₁ × coker D₂ ≃ coker D_R`
  (`TauCeti.StripSobolev.gluingCokerEquiv`). In general `b_R` does not vanish. On the line, the
  pieces `d/ds + tanh s` and `d/ds - tanh s` have kernel and cokernel of dimensions `(1, 0)` and
  `(0, 1)`, while their glued operators are invertible
  (`TauCeti.Analysis.ODE.TrajectoryOperator.Neck`); in the exact sequence of such a gluing, `b_R`
  is then an isomorphism `ℝ ≃ ℝ` cancelling the kernel of the first piece against the cokernel of
  the second. When both pieces are onto there
  are no obstruction spaces at all: the glued operator is onto and its kernel is
  `ker D₁ × ker D₂` for every sufficiently long neck
  (`exists_forall_ge_surjective_and_nonempty_linearEquiv_ker_jetOperator_gluedCoeff`).

## Main definitions

* `TauCeti.StripSobolev.gluingPieceKerMap`: the gluing map `ker D₁ × ker D₂ → E_R`.
* `TauCeti.StripSobolev.gluingPieceObstruction`: the obstruction map
  `b_R : ker D₁ × ker D₂ → S₁ × S₂`.
* `TauCeti.StripSobolev.gluingPieceKerInclusion`: the map `ker D_R → ker D₁ × ker D₂`.
* `TauCeti.StripSobolev.gluingCokerEquiv`: the isomorphism
  `coker D₁ × coker D₂ ≃ coker D_R` when `b_R` vanishes and the ranges of the stabilizers
  complement the ranges of the pieces.

## Main results

* `TauCeti.StripSobolev.exact_gluingPieceKerInclusion_gluingPieceObstruction`,
  `TauCeti.StripSobolev.exact_gluingPieceObstruction_parameterToCoker`: the exact sequence of
  linear gluing through the kernels of the pieces.
* `TauCeti.StripSobolev.exists_forall_ge_forall_gluingPieceKerMap_bijective`: with exact
  stabilizers, the gluing map on the kernels of the pieces is bijective for long necks.
* `exists_forall_ge_exists_gluingPieceKerMap_bijective_of_isFredholm`: Fredholm pieces have
  stabilizers complementing their ranges for which this holds.
* `exists_forall_ge_surjective_and_nonempty_linearEquiv_ker_jetOperator_gluedCoeff`: gluing onto
  pieces gives an onto operator whose kernel is the product of the kernels of the pieces.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3 (the Fredholm index of the linearized Floer operator and
  its behaviour under gluing).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti.StripSobolev

open ContinuousLinearMap

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsTranslationInvariant S] [IsCutoffInvariant S]

section ExactSequence

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure}
  {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
  {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
  (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
    (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
      (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))

/-- **The gluing map on the kernels of the pieces.** For a right inverse `Q` of the stabilized
glued operator `A_R`, the map `ker D₁ × ker D₂ → E_R` sending `(ξ₁, ξ₂)` to `p - Q (A_R p)` for the
pregluing `p` of `((ξ₁, 0), (ξ₂, 0))` (`TauCeti.StripSobolev.coe_gluingPieceKerMap_apply`): the
gluing map `TauCeti.StripSobolev.gluingKerMap` on the elements `(ξᵢ, 0)` of the stabilized
kernels. With exact stabilizers it is bijective exactly when that gluing map is
(`TauCeti.StripSobolev.gluingPieceKerMap_bijective_iff`). -/
def gluingPieceKerMap :
    ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker ×
        ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker →L[ℝ]
      (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker :=
  (gluingKerMap hQ).comp ((kerCoprodHom _ ι₁).prodMap (kerCoprodHom _ ι₂))

/-- The gluing map on the kernels of the pieces sends `(ξ₁, ξ₂)` to `p - Q (A_R p)`, for the
pregluing `p` of `((ξ₁, 0), (ξ₂, 0))`. -/
theorem coe_gluingPieceKerMap_apply
    (k : ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker ×
      ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker) :
    (gluingPieceKerMap hQ k : jetClosure p S × (S₁ × S₂)) =
      neckPreglue R (((k.1 : jetClosure p S), (0 : S₁)), ((k.2 : jetClosure p S), (0 : S₂))) -
        Q ((((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))
              (neckPreglue R (((k.1 : jetClosure p S), (0 : S₁)),
                ((k.2 : jetClosure p S), (0 : S₂))))) := by
  simp only [gluingPieceKerMap, comp_apply, coe_gluingKerMap_apply, coe_prodMap', Prod.map_fst,
    Prod.map_snd, kerCoprodHom_apply]

/-- **Bijectivity through exact stabilizers.** If each stabilizer `ιᵢ` is injective with range
meeting the range of `Dᵢ` only in `0`, the gluing map on the kernels of the pieces is bijective
exactly when the gluing map `E₁ × E₂ → E_R` of the stabilized kernels is. -/
theorem gluingPieceKerMap_bijective_iff
    (hd₁ : Disjoint ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).range
      ι₁.range) (hι₁ : Function.Injective ι₁)
    (hd₂ : Disjoint ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).range
      ι₂.range) (hι₂ : Function.Injective ι₂) :
    Function.Bijective (gluingPieceKerMap hQ) ↔ Function.Bijective (gluingKerMap hQ) := by
  rw [gluingPieceKerMap, coe_comp, coe_prodMap']
  exact Function.Bijective.of_comp_iff _
    (((kerCoprodHom_bijective_iff _ _).2 ⟨hd₁, hι₁⟩).prodMap
      ((kerCoprodHom_bijective_iff _ _).2 ⟨hd₂, hι₂⟩))

/-- **The obstruction map on the kernels of the pieces.** The map
`b_R : ker D₁ × ker D₂ → S₁ × S₂` reading off the stabilizer components of the gluing map on the
kernels of the pieces; it is the obstruction map `TauCeti.StripSobolev.gluingObstruction` on the
elements `(ξᵢ, 0)` of the stabilized kernels
(`TauCeti.StripSobolev.gluingObstruction_comp_prodMap_kerCoprodHom`), and the middle map of the
exact sequence `0 → ker D_R → ker D₁ × ker D₂ → S₁ × S₂ → coker D_R → 0`. -/
def gluingPieceObstruction :
    ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker ×
        ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker →L[ℝ] S₁ × S₂ :=
  (parameterProj ((jetOperator p stripMeasure
    (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
      (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R)).comp (gluingPieceKerMap hQ)

/-- The obstruction map is minus the stabilizer component of `Q (A_R p)`, for the pregluing `p` of
`((ξ₁, 0), (ξ₂, 0))`. -/
theorem gluingPieceObstruction_apply
    (k : ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker ×
      ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker) :
    gluingPieceObstruction hQ k = -(Q ((((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))
          (neckPreglue R (((k.1 : jetClosure p S), (0 : S₁)),
            ((k.2 : jetClosure p S), (0 : S₂)))))).2 := by
  simp only [gluingPieceObstruction, comp_apply, parameterProj_apply, coe_gluingPieceKerMap_apply,
    Prod.snd_sub, neckPreglue_apply_snd, Prod.mk_zero_zero, zero_sub]

/-- The obstruction map on the kernels of the pieces is the obstruction map of the stabilized
kernels on the elements `(ξᵢ, 0)`. -/
theorem gluingObstruction_comp_prodMap_kerCoprodHom :
    (gluingObstruction hQ).comp ((kerCoprodHom _ ι₁).prodMap (kerCoprodHom _ ι₂)) =
      gluingPieceObstruction hQ := by
  refine ContinuousLinearMap.ext fun k ↦ ?_
  simp only [comp_apply, gluingObstruction_apply, gluingPieceObstruction_apply, coe_prodMap',
    Prod.map_fst, Prod.map_snd, kerCoprodHom_apply, Prod.mk_zero_zero, zero_sub]

/-- **The kernel of the glued operator in the kernels of the pieces.** When the gluing map on the
kernels of the pieces is bijective, the map `ker D_R → ker D₁ × ker D₂` sending `ξ` to the preimage
of `(ξ, 0) ∈ E_R` under that gluing map
(`TauCeti.StripSobolev.gluingPieceKerMap_gluingPieceKerInclusion`). It is the first map of the
exact sequence of linear gluing. -/
noncomputable def gluingPieceKerInclusion (h : Function.Bijective (gluingPieceKerMap hQ)) :
    ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).ker →ₗ[ℝ]
      ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker ×
        ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker :=
  (LinearEquiv.ofBijective (gluingPieceKerMap hQ).toLinearMap h).symm.toLinearMap ∘ₗ
    (kerCoprodHom ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R)).toLinearMap

/-- The gluing map on the kernels of the pieces sends the image of `ξ ∈ ker D_R` to
`(ξ, 0) ∈ E_R`. -/
theorem gluingPieceKerMap_gluingPieceKerInclusion (h : Function.Bijective (gluingPieceKerMap hQ))
    (ξ : ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).ker) :
    gluingPieceKerMap hQ (gluingPieceKerInclusion hQ h ξ) =
      kerCoprodHom ((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R) ξ :=
  (LinearEquiv.ofBijective (gluingPieceKerMap hQ).toLinearMap h).apply_symm_apply _

/-- **Exactness at `ker D_R`.** The map `ker D_R → ker D₁ × ker D₂` is injective. -/
theorem gluingPieceKerInclusion_injective (h : Function.Bijective (gluingPieceKerMap hQ)) :
    Function.Injective (gluingPieceKerInclusion hQ h) :=
  injective_symm_comp_kerCoprodHom _ _ _

/-- **Exactness at `ker D₁ × ker D₂`.** When the gluing map on the kernels of the pieces is
bijective, the pairs of kernel elements with vanishing obstruction are exactly the images of
`ker D_R`. -/
theorem exact_gluingPieceKerInclusion_gluingPieceObstruction
    (h : Function.Bijective (gluingPieceKerMap hQ)) :
    Function.Exact (gluingPieceKerInclusion hQ h) (gluingPieceObstruction hQ) :=
  exact_symm_comp_kerCoprodHom_parameterProj_comp _ _
    (LinearEquiv.ofBijective (gluingPieceKerMap hQ).toLinearMap h)

/-- **Exactness at `S₁ × S₂`.** When the gluing map on the kernels of the pieces is onto, the
obstructions are exactly the stabilizer directions whose images vanish in the cokernel
`Lᵖ / range D_R`. The map `S₁ × S₂ → coker D_R` is itself onto, as `A_R` has the right inverse `Q`
(`ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`). -/
theorem exact_gluingPieceObstruction_parameterToCoker
    (h : Function.Surjective (gluingPieceKerMap hQ)) :
    Function.Exact (gluingPieceObstruction hQ) (parameterToCoker ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R)) :=
  exact_parameterProj_comp_parameterToCoker _ _ (g := (gluingPieceKerMap hQ).toLinearMap) h

/-- **Splitting of the kernel.** When the gluing map on the kernels of the pieces is bijective,
`ker D_R → ker D₁ × ker D₂` is onto, so that `ker D_R ≃ ker D₁ × ker D₂`, exactly when the
obstruction map vanishes. -/
theorem gluingPieceKerInclusion_surjective_iff (h : Function.Bijective (gluingPieceKerMap hQ)) :
    Function.Surjective (gluingPieceKerInclusion hQ h) ↔ gluingPieceObstruction hQ = 0 :=
  (surjective_symm_comp_kerCoprodHom_iff _ _
    (LinearEquiv.ofBijective (gluingPieceKerMap hQ).toLinearMap h)).trans
      (toLinearMap_eq_zero (f := gluingPieceObstruction hQ))

/-- **Splitting of the stabilizers.** When the gluing map on the kernels of the pieces is onto,
`S₁ × S₂ → coker D_R` is injective, so that `S₁ × S₂ ≃ coker D_R`, exactly when the obstruction map
vanishes. -/
theorem parameterToCoker_injective_iff_gluingPieceObstruction_eq_zero
    (h : Function.Surjective (gluingPieceKerMap hQ)) :
    Function.Injective (parameterToCoker ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R)) ↔ gluingPieceObstruction hQ = 0 :=
  (parameterToCoker_injective_iff _ _ (g := (gluingPieceKerMap hQ).toLinearMap) h).trans
    (toLinearMap_eq_zero (f := gluingPieceObstruction hQ))

/-- **Splitting of the cokernel.** Let the stabilizers `ιᵢ` be injective with ranges complementing
the ranges of `Dᵢ`, so that `Sᵢ ≃ coker Dᵢ`, and let the gluing map on the kernels of the pieces be
onto with vanishing obstruction map. Then the cokernel of the glued operator is the product of the
cokernels of the pieces: the class of `ι₁ σ₁` and that of `ι₂ σ₂` go to the class of
`j_R (σ₁, σ₂)` (`TauCeti.StripSobolev.gluingCokerEquiv_mk`). -/
noncomputable def gluingCokerEquiv (h : Function.Surjective (gluingPieceKerMap hQ))
    (hb : gluingPieceObstruction hQ = 0)
    (hc₁ : IsCompl ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).range
      ι₁.range) (hι₁ : Function.Injective ι₁)
    (hc₂ : IsCompl ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).range
      ι₂.range) (hι₂ : Function.Injective ι₂) :
    ((Lp W p stripMeasure ⧸
        ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).range) ×
      (Lp W p stripMeasure ⧸
        ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).range)) ≃ₗ[ℝ]
      Lp W p stripMeasure ⧸ ((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).range :=
  ((parameterToCokerEquiv _ ι₁ hc₁ hι₁).prodCongr (parameterToCokerEquiv _ ι₂ hc₂ hι₂)).symm.trans
    (LinearEquiv.ofBijective _
      ⟨(parameterToCoker_injective_iff_gluingPieceObstruction_eq_zero hQ h).2 hb,
        (parameterToCoker_surjective_iff_coprod_surjective _ _).2 hQ.surjective⟩)

/-- The isomorphism `coker D₁ × coker D₂ ≃ coker D_R` sends the classes of `ι₁ σ₁` and `ι₂ σ₂` to
the class of `j_R (σ₁, σ₂) = (ι₁ σ₁)(· + R, ·) + (ι₂ σ₂)(· - R, ·)`. -/
theorem gluingCokerEquiv_mk (h : Function.Surjective (gluingPieceKerMap hQ))
    (hb : gluingPieceObstruction hQ = 0)
    (hc₁ : IsCompl ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).range
      ι₁.range) (hι₁ : Function.Injective ι₁)
    (hc₂ : IsCompl ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).range
      ι₂.range) (hι₂ : Function.Injective ι₂) (σ₁ : S₁) (σ₂ : S₂) :
    gluingCokerEquiv hQ h hb hc₁ hι₁ hc₂ hι₂
        (Submodule.Quotient.mk (ι₁ σ₁), Submodule.Quotient.mk (ι₂ σ₂)) =
      Submodule.Quotient.mk (gluedStabilizer ι₁ ι₂ R (σ₁, σ₂)) := by
  rw [gluingCokerEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply, parameterToCokerEquiv_symm_mk, parameterToCokerEquiv_symm_mk]
  exact (LinearEquiv.ofBijective_apply _ _).trans
    ((parameterToCoker_apply _ _ _).trans (Submodule.mkQ_apply _ _))

end ExactSequence

section LongNeck

variable [CompleteSpace W] {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **The gluing isomorphism of the kernels of the pieces.** Let `D₁` and `D₂` be first-order
operators over the strip with essentially bounded coefficient fields `M₁` and `M₂` whose ends
match, `M₁(s, t) → M(t)` as `s → +∞` and `M₂(s, t) → M(t)` as `s → -∞` uniformly in `t`, with
finite-dimensional kernels. Let `ιᵢ : Sᵢ → Lᵖ` be exact stabilizers (injective, with ranges meeting
the ranges of `Dᵢ` only in `0`), the sections `ι₁ σ₁` vanishing for `s > T` and `ι₂ σ₂` for
`s < -T`, such that the stabilized operators `(ξ, σ) ↦ Dᵢ ξ + ιᵢ σ` have bounded linear right
inverses `Qᵢ`. Then for every sufficiently long neck the stabilized glued operator has right
inverses `Q` with `‖Q‖ ≤ 4 (‖Q₁‖ + ‖Q₂‖)`, and, for any given bound `C`, for every right inverse
`Q` with `‖Q‖ ≤ C` the gluing map on the kernels of the pieces
(`TauCeti.StripSobolev.gluingPieceKerMap`) is a linear isomorphism `ker D₁ × ker D₂ ≃ E_R`, so
that the exact sequence `0 → ker D_R → ker D₁ × ker D₂ → S₁ × S₂ → coker D_R → 0` holds. -/
theorem exists_forall_ge_forall_gluingPieceKerMap_bijective
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T : ℝ}
    (hT₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hT₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    (hd₁ : Disjoint ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).range
      ι₁.range) (hι₁ : Function.Injective ι₁)
    (hd₂ : Disjoint ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).range
      ι₂.range) (hι₂ : Function.Injective ι₂)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker]
    (C : ℝ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, (∃ Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂),
      Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) ∧ ‖Q‖ ≤ 4 * (‖Q₁‖ + ‖Q₂‖)) ∧
      ∀ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective (gluingPieceKerMap hQ) := by
  -- The stabilized kernels are the kernels of the pieces, hence finite-dimensional.
  have := Module.Finite.equiv
    (LinearEquiv.ofBijective _ ((kerCoprodHom_bijective_iff _ ι₁).2 ⟨hd₁, hι₁⟩))
  have := Module.Finite.equiv
    (LinearEquiv.ofBijective _ ((kerCoprodHom_bijective_iff _ ι₂).2 ⟨hd₂, hι₂⟩))
  obtain ⟨R₀, hR₀⟩ :=
    exists_forall_ge_forall_gluingKerMap_bijective hp hM₁ hM₂ h₁ h₂ hT₁ hT₂ hQ₁ hQ₂ C
  exact ⟨R₀, fun R hR ↦ ⟨(hR₀ R hR).1, fun Q hQ hQn ↦
    (gluingPieceKerMap_bijective_iff hQ hd₁ hι₁ hd₂ hι₂).2 ((hR₀ R hR).2 Q hQ hQn)⟩⟩

variable [CompleteSpace V] in
/-- **Linear gluing of Fredholm pieces through their kernels and cokernels.** Let `D₁` and `D₂` be
first-order operators over the strip, from `jetClosure p S` to `Lᵖ`, `p ≠ ∞`, with essentially
bounded coefficient fields `M₁` and `M₂` whose ends match, and suppose that `D₁` and `D₂` are
Fredholm. There are finite-dimensional stabilizers `S₁` and `S₂`, topological complements of the
ranges of `D₁` and `D₂` (so that `Sᵢ ≃ coker Dᵢ` by
`ContinuousLinearMap.parameterToCoker_bijective_iff`), such that for every sufficiently long neck
the glued operator `D_R` stabilized by the translates of `S₁` and `S₂` to the ends of the neck has a
right inverse `Q` whose gluing map on the kernels of the pieces is a linear isomorphism
`ker D₁ × ker D₂ ≃ E_R`. Through it the sequence
`0 → ker D_R → ker D₁ × ker D₂ → S₁ × S₂ → coker D_R → 0` is exact
(`TauCeti.StripSobolev.exact_gluingPieceKerInclusion_gluingPieceObstruction`,
`TauCeti.StripSobolev.exact_gluingPieceObstruction_parameterToCoker`). -/
theorem exists_forall_ge_exists_gluingPieceKerMap_bijective_of_isFredholm
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    (hD₁ : ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).IsFredholm)
    (hD₂ : ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).IsFredholm) :
    ∃ S₁ S₂ : Submodule ℝ (Lp W p stripMeasure),
      S₁.IsTopCompl ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).range ∧
      S₂.IsTopCompl ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).range ∧
      FiniteDimensional ℝ S₁ ∧ FiniteDimensional ℝ S₂ ∧
      ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer S₁.subtypeL S₂.subtypeL R))),
        Function.Bijective (gluingPieceKerMap hQ) := by
  obtain ⟨S₁, S₂, hc₁, hc₂, hS₁, hS₂, T, hT₁, hT₂, Q₁, Q₂, hQ₁, hQ₂, -⟩ :=
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_isFredholm hp hM₁ hM₂
      h₁ h₂ hD₁ hD₂
  have := hD₁.finite_ker
  have := hD₂.finite_ker
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_forall_gluingPieceKerMap_bijective hp hM₁ hM₂ h₁ h₂ hT₁ hT₂
    (by simpa using hc₁.isCompl.symm.disjoint) Subtype.val_injective
    (by simpa using hc₂.isCompl.symm.disjoint) Subtype.val_injective hQ₁ hQ₂ (4 * (‖Q₁‖ + ‖Q₂‖))
  refine ⟨S₁, S₂, hc₁, hc₂, hS₁, hS₂, R₀, fun R hR ↦ ?_⟩
  obtain ⟨Q, hQ, hQn⟩ := (hR₀ R hR).1
  exact ⟨Q, hQ, (hR₀ R hR).2 Q hQ hQn⟩

/-- **Gluing onto pieces.** Let `D₁` and `D₂` be first-order operators over the strip, from
`jetClosure p S` to `Lᵖ`, `p ≠ ∞`, with essentially bounded coefficient fields `M₁` and `M₂` whose
ends match, and suppose that `D₁` and `D₂` have bounded linear right inverses and
finite-dimensional kernels. Then for every sufficiently long neck the glued operator `D_R` is onto
and its kernel is isomorphic to `ker D₁ × ker D₂`. -/
theorem exists_forall_ge_surjective_and_nonempty_linearEquiv_ker_jetOperator_gluedCoeff
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    {Q₁ Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S}
    (hQ₁ : ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker] :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, Function.Surjective ((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL) ∧
      Nonempty (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).ker ≃ₗ[ℝ]
        ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker ×
          ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker) := by
  -- Onto pieces need no obstruction spaces: stabilize by the zero stabilizers on the zero space,
  -- which are exact. The obstruction map then vanishes and the exact sequence of linear gluing
  -- collapses to `0 → ker D_R → ker D₁ × ker D₂ → 0`.
  have hd : ∀ D : jetClosure p S →L[ℝ] Lp W p stripMeasure,
      Disjoint D.range (0 : Unit →L[ℝ] Lp W p stripMeasure).range := fun D ↦ by
    simp
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_forall_gluingPieceKerMap_bijective hp hM₁ hM₂ h₁ h₂ (T := 0)
    (ι₁ := (0 : Unit →L[ℝ] Lp W p stripMeasure)) (ι₂ := (0 : Unit →L[ℝ] Lp W p stripMeasure))
    ae_zero_apply_eq_zero ae_zero_apply_eq_zero (hd _) (Function.injective_of_subsingleton _)
    (hd _) (Function.injective_of_subsingleton _)
    (Q₁ := Q₁.prod (0 : Lp W p stripMeasure →L[ℝ] Unit))
    (Q₂ := Q₂.prod (0 : Lp W p stripMeasure →L[ℝ] Unit))
    (by rw [ContinuousLinearMap.coprod_zero_comp_prod_zero, hQ₁])
    (by rw [ContinuousLinearMap.coprod_zero_comp_prod_zero, hQ₂])
    (4 * (‖Q₁.prod (0 : Lp W p stripMeasure →L[ℝ] Unit)‖ +
      ‖Q₂.prod (0 : Lp W p stripMeasure →L[ℝ] Unit)‖))
  refine ⟨R₀, fun R hR ↦ ?_⟩
  obtain ⟨Q, hQ, hQn⟩ := (hR₀ R hR).1
  have h := (hR₀ R hR).2 Q hQ hQn
  -- Surjectivity is that of the stabilized glued operator, with the zero stabilizers dropped.
  obtain ⟨Q', hQ', -⟩ :=
    exists_rightInverse_of_coprod_gluedStabilizer_zero ⟨Q, ContinuousLinearMap.ext hQ, hQn⟩
  exact ⟨fun y ↦ ⟨Q' y, DFunLike.congr_fun hQ' y⟩, ⟨(LinearEquiv.ofBijective _
    ⟨gluingPieceKerInclusion_injective hQ h,
      (gluingPieceKerInclusion_surjective_iff hQ h).2 (Subsingleton.elim _ _)⟩)⟩⟩

end LongNeck

end TauCeti.StripSobolev
