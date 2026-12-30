/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Widesubcategory
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.LieAlgebra
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Hamiltonian
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Isomonodromy
import TauCeti.RingTheory.LaurentSeries.DualNumber

/-!
# Infinitesimal arrows between `PGL₂`-opers

The isomonodromy groupoid of `PGL₂`-opers over the dual numbers `R[ε]` has as objects the Laurent
series `p ∈ R[ε]⸨X⸩`, the coordinates of the connections `d + [[0, p], [1, 0]] dX`, and as arrows
all gauge transformations between these connections
(`TauCeti.ProjectiveGeneralLinear.OperTangentIsomonodromyGroupoid`). This file determines the arrows
which are the identity modulo `ε`, if `2` is invertible.

Let `q` be the reduction of `p` modulo `ε`. For a Laurent series `v` over `R` let `x_v` be the
traceless matrix with lower left entry `v` whose infinitesimal gauge transformation preserves the
canonical form (`TauCeti.ProjectiveGeneralLinear.operGaugeGenerator`). Then the arrows out of `p`
which are the identity modulo `ε` are the loops `1 - ε x_v`, for a unique `v`, and

`1 - ε x_v : p ⟶ p + ε P_q(v)`, `P_q(v) = v q' + 2 v' q - (1/2) v'''`.

So their targets are the opers obtained from `p` by the infinitesimal coordinate changes `v ∂_X`
(`TauCeti.ProjectiveGeneralLinear.operLieDeriv`), and composition of arrows is addition of the
labels `v`. The case of a constant `p` is that of the arrows out of the constant deformation of an
oper over `R`.

The label `v` is a cotangent vector of the space of opers, a gradient for the residue pairing. The
tangent vector of the gauge transformation is `-x_v`, with a sign, because the gauge action
`g · (d + A) = d + g A g⁻¹ - g' g⁻¹` differentiates to minus the adjoint connection.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.infinitesimalOperLoop k q v`: the loop `1 - ε x_v`.
* `TauCeti.ProjectiveGeneralLinear.infinitesimalOperArrow k p v`: the arrow `p ⟶ p + ε P_q(v)`.
* `TauCeti.ProjectiveGeneralLinear.infinitesimalOperArrowEquiv k p`: the arrows out of `p` which are
  the identity modulo `ε` are the Laurent series `v` over `R`.
* `TauCeti.ProjectiveGeneralLinear.InfinitesimalOperGroupoid k R`: the groupoid of opers over
  `R[ε]` and arrows which are the identity modulo `ε`, with the labels
  `TauCeti.ProjectiveGeneralLinear.InfinitesimalOperGroupoid.label` and the arrows
  `TauCeti.ProjectiveGeneralLinear.InfinitesimalOperGroupoid.homOfLabel` with given labels.

## Main results

* `TauCeti.ProjectiveGeneralLinear.pointGauge_dualNumberPoint_operTangent_eq_iff`: the
  classification over the dual numbers `B[ε]` of an arbitrary differential ring `B`.
* `TauCeti.ProjectiveGeneralLinear.exists_gauge_eq_infinitesimalOperLoop`: an arrow which is the
  identity modulo `ε` is given by a loop `1 - ε x_v`.
* `TauCeti.ProjectiveGeneralLinear.mapAlgHom_fstHom_eq_of_gauge_mem_loopTangentKer`: such an arrow
  does not change the reduction of the oper modulo `ε`.
* `TauCeti.ProjectiveGeneralLinear.gauge_comp_eq_infinitesimalOperLoop_add` and
  `TauCeti.ProjectiveGeneralLinear.gauge_inv_eq_infinitesimalOperLoop_neg`: composition adds the
  labels, and the inverse arrow has the opposite label.
* `TauCeti.ProjectiveGeneralLinear.infinitesimalOperLoop_infinitesimalOperArrowEquiv_symm`: the
  inverse of `infinitesimalOperArrowEquiv` sends an arrow to its label.
* `TauCeti.ProjectiveGeneralLinear.InfinitesimalOperGroupoid.label_comp`: the label is additive on
  composites in the groupoid of infinitesimal arrows.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2, for the Lie algebroid
  of the isomonodromy groupoid of opers.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.2, for the action of vector fields on projective connections.
-/

public section

open CategoryTheory Derivation Matrix TrivSqZeroExt WithConv
open TauCeti.HopfAlgebra
open scoped DualNumber LaurentSeries

namespace TauCeti.ProjectiveGeneralLinear

universe u v

/-! ### Opers over the dual numbers of a differential ring -/

section DualNumber

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- The oper over `B[ε]` with coordinate `p = q + ε r` is the first-order deformation
`[[0, q], [1, 0]] + ε [[0, r], [0, 0]]` of the oper with coordinate `q`. -/
theorem operTangent_eq_dualNumberTangentEquiv (p : B[ε]) :
    operTangent R p =
      dualNumberTangentEquiv (operTangent R p.fst, tangentOfMatrix 2 !![0, p.snd; 0, 0]) := by
  rw [dualNumberTangentEquiv_apply, operTangent_def, operTangent_def, mapValue_tangentOfMatrix,
    mapValue_tangentOfMatrix, ← _root_.map_smul, ← map_add]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp

variable [Invertible (2 : B)]

/-- **Infinitesimal gauge transformations between opers.** Over the dual numbers `B[ε]`, the point
`1 + ε x` of `PGL₂` carries the oper with coordinate `p` to the oper with coordinate `p'` exactly
when `x = -x_v` and `p' = p + ε P_q(v)` for some `v`, where `q` is the classical part of `p` and
`P_q(v) = v q' + 2 v' q - (1/2) v'''`. -/
theorem pointGauge_dualNumberPoint_operTangent_eq_iff
    {x : Derivation R (coordinateHopfAlgebra 2 R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) B)} {p p' : B[ε]} :
    D.mapCoeffsToDualNumber.pointGauge x.dualNumberPoint (operTangent R p) = operTangent R p' ↔
      ∃ v : B, x = tangentOfMatrix 2 (-operGaugeGenerator D p.fst v) ∧
        p' = p + inr (v * D p.fst + 2 * (D v * p.fst) - ⅟(2 : B) * D (D (D v))) := by
  rw [operTangent_eq_dualNumberTangentEquiv p, operTangent_eq_dualNumberTangentEquiv p',
    pointGauge_dualNumberPoint_dualNumberTangentEquiv, dualNumberTangentEquiv.injective.eq_iff,
    Prod.mk.injEq, operTangent_inj]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : IsUnit ((2 : ℕ) : B) := by simpa using isUnit_of_invertible (2 : B)
    -- `x` is given by a traceless matrix `-A`, and `∇A` has only an upper right entry
    obtain ⟨A, hA, hx⟩ := exists_trace_eq_zero_tangentOfMatrix_eq 2 h2' (-x)
    obtain rfl : tangentOfMatrix 2 (-A) = x := by rw [map_neg, hx, neg_neg]
    rw [operTangent_def, adConnection_tangentOfMatrix, map_neg, map_neg, sub_neg_eq_add,
      ← map_add, tangentOfMatrix_eq_iff_of_trace_eq 2 h2'.isRegular.left
        (by simp [trace_add, hA, trace_fin_two])] at h2
    have hA' : D.matrixAdConnection (operMatrix p.fst) A = !![0, p'.snd - p.snd; 0, 0] := by
      rw [← sub_eq_iff_eq_add'.2 h2.symm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hAv := (eq_operGaugeGenerator_iff D hA).2 ⟨_, hA'⟩
    refine ⟨A 1 0, by rw [← hAv], TrivSqZeroExt.ext (by simp [h1]) ?_⟩
    rw [hAv, matrixAdConnection_operMatrix_operGaugeGenerator] at hA'
    have h01 := congr($hA' 0 1)
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h01
    simp [h01]
  · rintro ⟨v, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [operTangent_def, adConnection_tangentOfMatrix, map_neg,
      matrixAdConnection_operMatrix_operGaugeGenerator, ← map_sub]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]

end DualNumber

/-! ### Opers on the punctured formal disc over the dual numbers -/

section Laurent

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (k : Type u) [CommRing k] {R : Type v} [CommRing R] [Algebra k R] [Invertible (2 : R)]

/-- **The loop `1 - ε x_v`** in `PGL₂` over the dual numbers `R[ε]`, for the traceless matrix `x_v`
with lower left entry `v` whose infinitesimal gauge transformation preserves the canonical form of
the oper with coordinate `q`. -/
noncomputable def infinitesimalOperLoop (q v : R⸨X⸩) :
    loopTangentKer k (coordinateHopfAlgebra 2 k) R :=
  derivationMulEquivLoopTangentKer k _ R <| .ofAdd <|
    tangentOfMatrix 2 (-operGaugeGenerator (relativeLaurentSeriesDerivation k R) q v)

theorem infinitesimalOperLoop_def (q v : R⸨X⸩) :
    infinitesimalOperLoop k q v = derivationMulEquivLoopTangentKer k _ R (.ofAdd
      (tangentOfMatrix 2 (-operGaugeGenerator (relativeLaurentSeriesDerivation k R) q v))) :=
  (rfl)

@[simp]
theorem infinitesimalOperLoop_zero (q : R⸨X⸩) : infinitesimalOperLoop k q 0 = 1 := by
  simp [infinitesimalOperLoop_def]

/-- Sums of labels correspond to products of loops. -/
theorem infinitesimalOperLoop_add (q v w : R⸨X⸩) :
    infinitesimalOperLoop k q (v + w) =
      infinitesimalOperLoop k q v * infinitesimalOperLoop k q w := by
  simp only [infinitesimalOperLoop_def, operGaugeGenerator_add, neg_add, map_add, ofAdd_add,
    map_mul]

/-- The loop with label `-v` is the inverse of the loop with label `v`. -/
theorem infinitesimalOperLoop_neg (q v : R⸨X⸩) :
    infinitesimalOperLoop k q (-v) = (infinitesimalOperLoop k q v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← infinitesimalOperLoop_add, neg_add_cancel,
    infinitesimalOperLoop_zero]

/-- The loop `1 - ε x_v` determines its label `v`. -/
theorem infinitesimalOperLoop_injective (q : R⸨X⸩) :
    Function.Injective (infinitesimalOperLoop k q) := fun v w h ↦ by
  rw [infinitesimalOperLoop_def, infinitesimalOperLoop_def, EmbeddingLike.apply_eq_iff_eq,
    EmbeddingLike.apply_eq_iff_eq, tangentOfMatrix_eq_iff_of_trace_eq 2
      (by simpa using (isUnit_of_invertible (2 : R⸨X⸩)).isRegular.left) (by simp)] at h
  simpa using congr($h 1 0)

variable {k}

/-- **Loops which are the identity modulo `ε`, between opers.** Such a loop carries the oper over
`R[ε]` with coordinate `p` to the oper with coordinate `p'` exactly when it is `1 - ε x_v` and
`p' = p + ε P_q(v)` for some Laurent series `v` over `R`, where `q` is the reduction of `p`. -/
theorem pointGauge_loopTangentKer_operTangent_eq_iff
    {g : loopTangentKer k (coordinateHopfAlgebra 2 k) R} {p p' : R[ε]⸨X⸩} :
    (relativeLaurentSeriesDerivation k R[ε]).pointGauge g (operTangent k p) = operTangent k p' ↔
      ∃ v : R⸨X⸩, g = infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p) v ∧
        p' = p + (HahnSeries.dualNumberEquiv k).symm
          (inr (operLieDeriv v (HahnSeries.mapAlgHom (fstHom k R R) p))) := by
  obtain ⟨x, rfl⟩ := (derivationMulEquivLoopTangentKer k _ R).surjective g
  -- read everything in `R⸨X⸩[ε]`, by the isomorphism `e`
  let e := HahnSeries.dualNumberEquiv (Γ := ℤ) (A := R) k
  let ψ : R⸨X⸩[ε] →ₐ[k] R[ε]⸨X⸩ := e.symm.toAlgHom
  have hψe (b : R⸨X⸩[ε]) : ψ b = e.symm b := AlgEquiv.toAlgHom_apply _ _
  have hop (p : R[ε]⸨X⸩) : operTangent k p = Derivation.mapValue ψ (operTangent k (e p)) := by
    rw [mapValue_operTangent (R := k) (B := R⸨X⸩[ε]) (C := R[ε]⸨X⸩) ψ, hψe, e.symm_apply_apply]
  have hD (b : R⸨X⸩[ε]) : relativeLaurentSeriesDerivation k R[ε] (ψ b) =
      ψ ((relativeLaurentSeriesDerivation k R).mapCoeffsToDualNumber b) := by
    obtain ⟨f, rfl⟩ := e.surjective b
    rw [HahnSeries.mapCoeffsToDualNumber_dualNumberEquiv, hψe, hψe, e.symm_apply_apply,
      e.symm_apply_apply]
  have hψ : Function.Injective (Derivation.mapValue (A := coordinateHopfAlgebra 2 k) ψ) :=
    fun _ _ h ↦ eq_of_forall_mapValue_eq (fun _ : Unit ↦ ψ)
      (fun _ _ h ↦ e.symm.injective (by simpa only [hψe] using h ())) fun _ ↦ h
  rw [coe_derivationMulEquivLoopTangentKer_apply, hop p, hop p',
    ← mapValue_pointGauge (relativeLaurentSeriesDerivation k R).mapCoeffsToDualNumber ψ
      (relativeLaurentSeriesDerivation k R[ε]) hD, hψ.eq_iff,
    pointGauge_dualNumberPoint_operTangent_eq_iff]
  refine exists_congr fun v ↦ and_congr ?_ ?_
  · rw [HahnSeries.fst_dualNumberEquiv, infinitesimalOperLoop_def, EmbeddingLike.apply_eq_iff_eq]
    rw [← Multiplicative.ofAdd_symm_eq, Equiv.symm_apply_eq]
  · rw [← e.injective.eq_iff, map_add e, AlgEquiv.apply_symm_apply, HahnSeries.fst_dualNumberEquiv,
      operLieDeriv_eq]
    simp only [relativeLaurentSeriesDerivation_apply, laurentSeriesAlgebraDerivation_apply]

variable (k) in
/-- **The infinitesimal arrow** `1 - ε x_v : p ⟶ p + ε P_q(v)` of the isomonodromy groupoid of
`PGL₂`-opers over the dual numbers `R[ε]`, for a Laurent series `v` over `R` and the reduction `q`
of `p` modulo `ε`. -/
noncomputable def infinitesimalOperArrow (p : R[ε]⸨X⸩) (v : R⸨X⸩) :
    IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p ⟶
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k)
        (p + (HahnSeries.dualNumberEquiv k).symm
          (inr (operLieDeriv v (HahnSeries.mapAlgHom (fstHom k R R) p)))) :=
  IsomonodromyGroupoid.homMk (infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p) v)
    (pointGauge_loopTangentKer_operTangent_eq_iff.2 ⟨v, rfl, rfl⟩)

-- `simp` indexes the carrier of `coordinateHopfAlgebra 2 k`, which occurs in the types of arrows,
-- differently in a lemma and in a goal. The `simp` lemmas about given arrows therefore use
-- `no_index`.

/-- The gauge transformation of the infinitesimal arrow with label `v` is the loop `1 - ε x_v`. -/
@[simp]
theorem gauge_infinitesimalOperArrow (p : R[ε]⸨X⸩) (v : R⸨X⸩) :
    IsomonodromyGroupoid.gauge (H := no_index _) (infinitesimalOperArrow k p v) =
      infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p) v :=
  IsomonodromyGroupoid.gauge_homMk _ _

/-- An infinitesimal arrow is the identity modulo `ε`. -/
theorem gauge_infinitesimalOperArrow_mem (p : R[ε]⸨X⸩) (v : R⸨X⸩) :
    IsomonodromyGroupoid.gauge (infinitesimalOperArrow k p v) ∈
      loopTangentKer k (coordinateHopfAlgebra 2 k) R := by
  rw [gauge_infinitesimalOperArrow]
  exact SetLike.coe_mem _

/-- **Every arrow which is the identity modulo `ε` is infinitesimal**: its gauge transformation is
a loop `1 - ε x_v`, and its target is `p + ε P_q(v)`. The label `v` is unique, by
`TauCeti.ProjectiveGeneralLinear.infinitesimalOperLoop_injective`. -/
theorem exists_gauge_eq_infinitesimalOperLoop {p p' : R[ε]⸨X⸩}
    {f : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p ⟶
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p'}
    (hf : IsomonodromyGroupoid.gauge f ∈ loopTangentKer k (coordinateHopfAlgebra 2 k) R) :
    ∃ v : R⸨X⸩, IsomonodromyGroupoid.gauge f =
        infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p) v ∧
      p' = p + (HahnSeries.dualNumberEquiv k).symm
        (inr (operLieDeriv v (HahnSeries.mapAlgHom (fstHom k R R) p))) := by
  have h := IsomonodromyGroupoid.pointGauge_gauge f
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  obtain ⟨v, hv, hp⟩ := (pointGauge_loopTangentKer_operTangent_eq_iff (g := ⟨_, hf⟩)).1 h
  exact ⟨v, congrArg Subtype.val hv, hp⟩

/-- The target of an arrow with gauge transformation `1 - ε x_v` is `p + ε P_q(v)`. -/
theorem eq_add_of_gauge_eq_infinitesimalOperLoop {p p' : R[ε]⸨X⸩} {v : R⸨X⸩}
    {f : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p ⟶
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p'}
    (hf : IsomonodromyGroupoid.gauge f =
      infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p) v) :
    p' = p + (HahnSeries.dualNumberEquiv k).symm
      (inr (operLieDeriv v (HahnSeries.mapAlgHom (fstHom k R R) p))) := by
  obtain ⟨w, hw, rfl⟩ := exists_gauge_eq_infinitesimalOperLoop (hf ▸ SetLike.coe_mem _)
  rw [infinitesimalOperLoop_injective k _ (Subtype.ext (hf.symm.trans hw))]

omit [Invertible (2 : R)] in
/-- Two opers over `R[ε]` which are related by an arrow which is the identity modulo `ε` have the
same reduction modulo `ε`. Here `2` need not be invertible. -/
theorem mapAlgHom_fstHom_eq_of_gauge_mem_loopTangentKer {p p' : R[ε]⸨X⸩}
    {f : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p ⟶
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p'}
    (hf : IsomonodromyGroupoid.gauge f ∈ loopTangentKer k (coordinateHopfAlgebra 2 k) R) :
    HahnSeries.mapAlgHom (fstHom k R R) p' = HahnSeries.mapAlgHom (fstHom k R R) p := by
  have h := IsomonodromyGroupoid.pointGauge_gauge f
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  have hφ (x : R[ε]⸨X⸩) := mapValue_operTangent (R := k) (B := R[ε]⸨X⸩) (C := R⸨X⸩)
    (HahnSeries.mapAlgHom (fstHom k R R)) x
  rw [← operTangent_inj (R := k), ← hφ, ← hφ, ← h,
    mapValue_pointGauge _ _ _ (relativeLaurentSeriesDerivation_mapAlgHom (fstHom k R R)),
    mem_loopTangentKer_iff.1 hf, pointGauge_one]

section Labels

variable {p p' p'' : R[ε]⸨X⸩} {v w : R⸨X⸩}
  {f : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p ⟶
    IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p'}
  {f' : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p' ⟶
    IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p''}

/-- **Composition of infinitesimal arrows adds the labels**: if `f : p ⟶ p'` and `f' : p' ⟶ p''`
have the labels `v` and `w`, then `f ≫ f'` has the label `v + w`. -/
theorem gauge_comp_eq_infinitesimalOperLoop_add
    (hf : IsomonodromyGroupoid.gauge f =
      infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p) v)
    (hf' : IsomonodromyGroupoid.gauge f' =
      infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p') w) :
    IsomonodromyGroupoid.gauge (f ≫ f') =
      infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p) (v + w) := by
  rw [mapAlgHom_fstHom_eq_of_gauge_mem_loopTangentKer (hf ▸ SetLike.coe_mem _)] at hf'
  rw [IsomonodromyGroupoid.gauge_comp, hf, hf', add_comm, infinitesimalOperLoop_add,
    Subgroup.coe_mul]

/-- **The inverse of an infinitesimal arrow has the opposite label**: if `f : p ⟶ p'` has the label
`v`, then `inv f : p' ⟶ p` has the label `-v`. -/
theorem gauge_inv_eq_infinitesimalOperLoop_neg
    (hf : IsomonodromyGroupoid.gauge f =
      infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p) v) :
    IsomonodromyGroupoid.gauge (inv f) =
      infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p') (-v) := by
  rw [mapAlgHom_fstHom_eq_of_gauge_mem_loopTangentKer (hf ▸ SetLike.coe_mem _),
    IsomonodromyGroupoid.gauge_inv, hf, infinitesimalOperLoop_neg, InvMemClass.coe_inv]

end Labels

/-- The composite of the arrows `p ⟶ p + ε P_q(v)` and `p + ε P_q(v) ⟶ p + ε P_q(v) + ε P_q(w)`
with the labels `v` and `w` has the label `v + w`. -/
theorem gauge_infinitesimalOperArrow_comp (p : R[ε]⸨X⸩) (v w : R⸨X⸩) :
    IsomonodromyGroupoid.gauge (infinitesimalOperArrow k p v ≫ infinitesimalOperArrow k _ w) =
      infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p) (v + w) :=
  gauge_comp_eq_infinitesimalOperLoop_add (gauge_infinitesimalOperArrow p v)
    (gauge_infinitesimalOperArrow _ w)

variable (k) in
/-- **The classification of infinitesimal arrows**: the arrows of the isomonodromy groupoid of
`PGL₂`-opers over `R[ε]` which start at `p` and are the identity modulo `ε`, with varying target,
are the Laurent series `v` over `R`. -/
noncomputable def infinitesimalOperArrowEquiv (p : R[ε]⸨X⸩) :
    R⸨X⸩ ≃ Σ p' : R[ε]⸨X⸩,
      {f : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε])
          (operTangent k) p ⟶
        IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p' //
          IsomonodromyGroupoid.gauge f ∈ loopTangentKer k (coordinateHopfAlgebra 2 k) R} :=
  .ofBijective (fun v ↦ ⟨_, infinitesimalOperArrow k p v, gauge_infinitesimalOperArrow_mem p v⟩) <|
    by
    refine ⟨fun v w h ↦ ?_, fun ⟨p', f, hf⟩ ↦ ?_⟩
    · have hg := congrArg (fun x ↦ IsomonodromyGroupoid.gauge x.2.val) h
      rw [gauge_infinitesimalOperArrow, gauge_infinitesimalOperArrow] at hg
      exact infinitesimalOperLoop_injective k _ (Subtype.ext hg)
    · obtain ⟨v, hv, rfl⟩ := exists_gauge_eq_infinitesimalOperLoop hf
      refine ⟨v, Sigma.ext rfl (heq_of_eq (Subtype.ext (IsomonodromyGroupoid.hom_ext ?_)))⟩
      rw [gauge_infinitesimalOperArrow, hv]

/-- The arrow with label `v` is `TauCeti.ProjectiveGeneralLinear.infinitesimalOperArrow`. -/
@[simp]
theorem infinitesimalOperArrowEquiv_apply (p : R[ε]⸨X⸩) (v : R⸨X⸩) :
    infinitesimalOperArrowEquiv k p v =
      ⟨_, infinitesimalOperArrow k p v, gauge_infinitesimalOperArrow_mem p v⟩ :=
  (rfl)

/-- The label of the arrow `TauCeti.ProjectiveGeneralLinear.infinitesimalOperArrow k p v` is `v`. -/
@[simp]
theorem infinitesimalOperArrowEquiv_symm_infinitesimalOperArrow (p : R[ε]⸨X⸩) (v : R⸨X⸩) :
    (infinitesimalOperArrowEquiv k p).symm
      (no_index ⟨_, infinitesimalOperArrow k p v, gauge_infinitesimalOperArrow_mem p v⟩) = v := by
  rw [← infinitesimalOperArrowEquiv_apply, Equiv.symm_apply_apply]

/-- **The label of an arrow**: the inverse of
`TauCeti.ProjectiveGeneralLinear.infinitesimalOperArrowEquiv` sends an arrow `f` which is the
identity modulo `ε` to the Laurent series `v` for which the gauge transformation of `f` is
`1 - ε x_v`. -/
@[simp]
theorem infinitesimalOperLoop_infinitesimalOperArrowEquiv_symm {p p' : R[ε]⸨X⸩}
    {f : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p ⟶
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p'}
    (hf : IsomonodromyGroupoid.gauge f ∈ loopTangentKer k (coordinateHopfAlgebra 2 k) R) :
    (infinitesimalOperLoop k (HahnSeries.mapAlgHom (fstHom k R R) p)
        ((infinitesimalOperArrowEquiv k p).symm (no_index ⟨p', f, hf⟩)) :
          WithConv (coordinateHopfAlgebra 2 k →ₐ[k] R[ε]⸨X⸩)) =
      IsomonodromyGroupoid.gauge f := by
  have h := (infinitesimalOperArrowEquiv k p).apply_symm_apply ⟨p', f, hf⟩
  rw [infinitesimalOperArrowEquiv_apply] at h
  exact (gauge_infinitesimalOperArrow p _).symm.trans
    (congrArg (fun x ↦ IsomonodromyGroupoid.gauge x.2.val) h)

/-- The target of an arrow which is the identity modulo `ε` is `p + ε P_q(v)`, for the label `v`
of the arrow. -/
theorem eq_add_operLieDeriv_infinitesimalOperArrowEquiv_symm {p p' : R[ε]⸨X⸩}
    {f : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p ⟶
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p'}
    (hf : IsomonodromyGroupoid.gauge f ∈ loopTangentKer k (coordinateHopfAlgebra 2 k) R) :
    p' = p + (HahnSeries.dualNumberEquiv k).symm
      (inr (operLieDeriv ((infinitesimalOperArrowEquiv k p).symm ⟨p', f, hf⟩)
        (HahnSeries.mapAlgHom (fstHom k R R) p))) :=
  eq_add_of_gauge_eq_infinitesimalOperLoop
    (infinitesimalOperLoop_infinitesimalOperArrowEquiv_symm hf).symm

end Laurent

/-! ### The groupoid of infinitesimal arrows -/

section Groupoid

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (k : Type u) [CommRing k] (R : Type v) [CommRing R] [Algebra k R]

/-- The property of an arrow between `PGL₂`-opers over the dual numbers `R[ε]` that its gauge
transformation is the identity modulo `ε`. -/
abbrev infinitesimalGauge : MorphismProperty
    (OperTangentIsomonodromyGroupoid (relativeLaurentSeriesDerivation k R[ε])) :=
  IsomonodromyGroupoid.gaugeMem (loopTangentKer k (coordinateHopfAlgebra 2 k) R)

variable {k R}

variable (k R) in
/-- **The groupoid of infinitesimal arrows of `PGL₂`-opers** over the dual numbers `R[ε]`: its
objects are the opers over `R[ε]`, and its arrows are the gauge transformations between them which
are the identity modulo `ε`. -/
abbrev InfinitesimalOperGroupoid : Type _ := WideSubcategory (infinitesimalGauge k R)

namespace InfinitesimalOperGroupoid

variable (k R) in
/-- The objects of the groupoid of infinitesimal arrows are the Laurent series over `R[ε]`, as
coordinates of `PGL₂`-opers in canonical form. -/
-- Exposed so that the arrows between the values are, by definition, arrows between the underlying
-- objects `IsomonodromyGroupoid.objEquiv _ _ p`.
@[expose] noncomputable def objEquiv : R[ε]⸨X⸩ ≃ InfinitesimalOperGroupoid k R where
  toFun p := ⟨IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε])
    (operTangent k) p⟩
  invFun a := (IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε])
    (operTangent k)).symm a.obj
  left_inv _ := Equiv.symm_apply_apply _ _
  right_inv _ := WideSubcategory.ext (Equiv.apply_symm_apply _ _)

/-- The oper underlying an object of the groupoid of infinitesimal arrows. -/
@[simp]
theorem obj_objEquiv (p : R[ε]⸨X⸩) : (objEquiv k R p).obj =
    IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R[ε]) (operTangent k) p :=
  rfl

/-- The reduction modulo `ε` of an oper over `R[ε]`. -/
noncomputable def reduction (a : InfinitesimalOperGroupoid k R) : R⸨X⸩ :=
  HahnSeries.mapAlgHom (fstHom k R R) ((objEquiv k R).symm a)

/-- The reduction of the oper with coordinate `p` has coordinate `p` modulo `ε`. -/
@[simp]
theorem reduction_objEquiv (p : R[ε]⸨X⸩) :
    reduction (objEquiv k R p) = HahnSeries.mapAlgHom (fstHom k R R) p := by
  rw [reduction, Equiv.symm_apply_apply]

variable {a a' a'' : InfinitesimalOperGroupoid k R}

/-- The gauge transformation of an infinitesimal arrow is the identity modulo `ε`. -/
theorem gauge_hom_mem (f : a ⟶ a') :
    IsomonodromyGroupoid.gauge f.hom ∈ loopTangentKer k (coordinateHopfAlgebra 2 k) R :=
  (IsomonodromyGroupoid.gaugeMem_iff f.hom).1 f.property

/-- Infinitesimal arrows do not change the reduction of an oper modulo `ε`. -/
theorem reduction_eq_of_hom (f : a ⟶ a') : reduction a' = reduction a := by
  obtain ⟨p, rfl⟩ := (objEquiv k R).surjective a
  obtain ⟨p', rfl⟩ := (objEquiv k R).surjective a'
  rw [reduction_objEquiv, reduction_objEquiv]
  exact mapAlgHom_fstHom_eq_of_gauge_mem_loopTangentKer (gauge_hom_mem f)

variable [Invertible (2 : R)]

private theorem exists_label (f : a ⟶ a') : ∃ v : R⸨X⸩,
    IsomonodromyGroupoid.gauge f.hom = infinitesimalOperLoop k (reduction a) v := by
  obtain ⟨p, rfl⟩ := (objEquiv k R).surjective a
  obtain ⟨p', rfl⟩ := (objEquiv k R).surjective a'
  rw [reduction_objEquiv]
  exact ⟨_, (infinitesimalOperLoop_infinitesimalOperArrowEquiv_symm (gauge_hom_mem f)).symm⟩

/-- **The label of an infinitesimal arrow**: the Laurent series `v` over `R` for which its gauge
transformation is `1 - ε x_v`. -/
noncomputable def label (f : a ⟶ a') : R⸨X⸩ := (exists_label f).choose

/-- The gauge transformation of an infinitesimal arrow is the one of its label. -/
theorem gauge_hom_eq_infinitesimalOperLoop_label (f : a ⟶ a') :
    IsomonodromyGroupoid.gauge f.hom = infinitesimalOperLoop k (reduction a) (label f) :=
  (exists_label f).choose_spec

/-- The label is determined by the gauge transformation. -/
theorem label_eq_iff {f : a ⟶ a'} {v : R⸨X⸩} :
    label f = v ↔ IsomonodromyGroupoid.gauge f.hom = infinitesimalOperLoop k (reduction a) v := by
  rw [gauge_hom_eq_infinitesimalOperLoop_label, SetLike.coe_eq_coe,
    (infinitesimalOperLoop_injective k _).eq_iff]

section ObjEquiv

variable {p p' : R[ε]⸨X⸩}

/-- The label of an arrow `f` between the opers with coordinates `p` and `p'` is the Laurent series
which corresponds to `f` under the classification
`TauCeti.ProjectiveGeneralLinear.infinitesimalOperArrowEquiv`. -/
theorem label_eq_infinitesimalOperArrowEquiv_symm (f : objEquiv k R p ⟶ objEquiv k R p') :
    label f = (infinitesimalOperArrowEquiv k p).symm ⟨p', f.hom, gauge_hom_mem f⟩ := by
  rw [label_eq_iff, reduction_objEquiv]
  exact (infinitesimalOperLoop_infinitesimalOperArrowEquiv_symm (gauge_hom_mem f)).symm

/-- **The target of an infinitesimal arrow** `f` out of `p` is `p + ε P_q(v)`, for the reduction `q`
of `p` modulo `ε` and the label `v` of `f`. -/
theorem eq_add_operLieDeriv_label (f : objEquiv k R p ⟶ objEquiv k R p') :
    p' = p + (HahnSeries.dualNumberEquiv k).symm
      (inr (operLieDeriv (label f) (HahnSeries.mapAlgHom (fstHom k R R) p))) := by
  rw [label_eq_infinitesimalOperArrowEquiv_symm]
  exact eq_add_operLieDeriv_infinitesimalOperArrowEquiv_symm (gauge_hom_mem f)

variable (k) in
/-- **The infinitesimal arrow with a given label** `v` out of the oper with coordinate `p`: the
arrow `TauCeti.ProjectiveGeneralLinear.infinitesimalOperArrow k p v`. -/
noncomputable def homOfLabel (p : R[ε]⸨X⸩) (v : R⸨X⸩) :
    objEquiv k R p ⟶ objEquiv k R (p + (HahnSeries.dualNumberEquiv k).symm
      (inr (operLieDeriv v (HahnSeries.mapAlgHom (fstHom k R R) p)))) :=
  ⟨infinitesimalOperArrow k p v,
    (IsomonodromyGroupoid.gaugeMem_iff _).2 (gauge_infinitesimalOperArrow_mem p v)⟩

/-- The gauge transformation underlying the arrow with label `v`. -/
@[simp]
theorem hom_homOfLabel (p : R[ε]⸨X⸩) (v : R⸨X⸩) :
    (homOfLabel k p v).hom = infinitesimalOperArrow k p v :=
  (rfl)

/-- The arrow with label `v` has label `v`. -/
@[simp]
theorem label_homOfLabel (p : R[ε]⸨X⸩) (v : R⸨X⸩) : label (homOfLabel k p v) = v := by
  rw [label_eq_iff, hom_homOfLabel, reduction_objEquiv]
  exact gauge_infinitesimalOperArrow p v

end ObjEquiv

/-- The label of an identity is zero. -/
@[simp]
theorem label_id (a : InfinitesimalOperGroupoid k R) : label (𝟙 a) = 0 := by
  rw [label_eq_iff, WideSubcategory.id_def, IsomonodromyGroupoid.gauge_id,
    infinitesimalOperLoop_zero, OneMemClass.coe_one]

/-- **Composition of infinitesimal arrows adds the labels.** -/
@[simp]
theorem label_comp (f : a ⟶ a') (f' : a' ⟶ a'') : label (f ≫ f') = label f + label f' := by
  obtain ⟨p, rfl⟩ := (objEquiv k R).surjective a
  obtain ⟨p', rfl⟩ := (objEquiv k R).surjective a'
  obtain ⟨p'', rfl⟩ := (objEquiv k R).surjective a''
  have hf := gauge_hom_eq_infinitesimalOperLoop_label f
  have hf' := gauge_hom_eq_infinitesimalOperLoop_label f'
  rw [reduction_objEquiv] at hf hf'
  rw [label_eq_iff, WideSubcategory.comp_def, reduction_objEquiv]
  exact gauge_comp_eq_infinitesimalOperLoop_add hf hf'

/-- The inverse of an infinitesimal arrow has the opposite label. -/
@[simp]
theorem label_inv (f : a ⟶ a') : label (CategoryTheory.inv f) = -label f :=
  eq_neg_of_add_eq_zero_right <| by rw [← label_comp f, IsIso.hom_inv_id, label_id]

/-- An infinitesimal arrow is determined by its source, its target and its label. -/
@[ext]
theorem hom_ext {f f' : a ⟶ a'} (h : label f = label f') : f = f' :=
  WideSubcategory.hom_ext _ <| IsomonodromyGroupoid.hom_ext <| by
    rw [gauge_hom_eq_infinitesimalOperLoop_label, h, gauge_hom_eq_infinitesimalOperLoop_label]

end InfinitesimalOperGroupoid

end Groupoid

end TauCeti.ProjectiveGeneralLinear
