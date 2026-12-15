/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SchurComplement

/-!
# Fredholm block operators and their Schur complements

Let `M = ((A.coprod B).prod (C.coprod D)) : E₁ × E₂ → F₁ × F₂` be a `2 × 2` block operator whose
upper left block `A : E₁ ≃L[K] F₁` is invertible, with Schur complement `S = D - C A⁻¹ B`.
Up to continuous linear equivalences of domain and codomain, `M` is the block-diagonal operator
`A ⊕ S` (`ContinuousLinearEquiv.exists_coprod_prod_coprod_eq_comp_prodMap_comp`). Hence `M` is
Fredholm exactly when `S` is (`ContinuousLinearEquiv.isFredholm_coprod_prod_coprod_iff`), and
then the two indices agree (`ContinuousLinearEquiv.index_coprod_prod_coprod`).

This is how the Fredholm theory of an operator with an invertible *fast* block is reduced to that
of its *slow* Schur complement.

**The Lyapunov–Schmidt form.** An operator `[L B] : E × G → F`, `(x, σ) ↦ L x + B σ`, whose fast
block `L` is injective with a complement `ker P` of its range, for some `P : F →L[K] Y` with
`P ∘ L` invertible, becomes such a block operator once its target is split as `F ≃ Y × ker P`
by `y ↦ (P y, Π y)`, with `Π` the projection onto `ker P` along the range of `L`. This is
`ContinuousLinearEquiv.equivOfRightInverse` for `P` and its right inverse `L ∘ (P ∘ L)⁻¹`
(`ContinuousLinearMap.snd_equivOfRightInverse_eq_projectionOntoL`). The blocks are then
`P ∘ L`, `P ∘ B`, `0` and `Π ∘ B`, and the Schur complement is the reduced operator `Π ∘ B`.
Hence `[L B]` is Fredholm exactly when the reduced operator is
(`ContinuousLinearMap.isFredholm_coprod_iff_of_isInvertible_comp`). The two have the same index
whether or not they are Fredholm (`ContinuousLinearMap.index_coprod_of_isInvertible_comp`).

**Split operators.** An operator `T : P × E →L[K] F` whose target is split by an invertible
`y ↦ (Π_f y, Π_s y) : F → Y × W`, with invertible fast block `Π_f ∘ T ∘ inr = A`, is Fredholm
exactly when its Schur complement `Π_s T inl - Π_s T inr A⁻¹ Π_f T inl` is
(`ContinuousLinearMap.isFredholm_iff_isFredholm_schurComplement`), and then the two have the same
index (`ContinuousLinearMap.index_eq_index_schurComplement`).
-/

public section

open ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {K E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField K]
  [TopologicalSpace E₁] [AddCommGroup E₁] [Module K E₁] [IsTopologicalAddGroup E₁]
  [TopologicalSpace E₂] [AddCommGroup E₂] [Module K E₂] [IsTopologicalAddGroup E₂]
  [TopologicalSpace F₁] [AddCommGroup F₁] [Module K F₁] [IsTopologicalAddGroup F₁]
  [TopologicalSpace F₂] [AddCommGroup F₂] [Module K F₂] [IsTopologicalAddGroup F₂]

variable (A : E₁ ≃L[K] F₁) (B : E₂ →L[K] F₁) (C : E₁ →L[K] F₂) (D : E₂ →L[K] F₂)

/-- A block operator with invertible upper left block `A` is Fredholm exactly when its Schur
complement `D - C A⁻¹ B` is. -/
theorem isFredholm_coprod_prod_coprod_iff :
    (((A : E₁ →L[K] F₁).coprod B).prod (C.coprod D)).IsFredholm ↔
      (A.schurComplement B C D).IsFredholm := by
  obtain ⟨L, U, h⟩ := exists_coprod_prod_coprod_eq_comp_prodMap_comp A B C D
  have hL : (L.symm : F₁ × F₂ →L[K] F₁ × F₂) ∘L ((A : E₁ →L[K] F₁).coprod B).prod (C.coprod D) =
      ((A : E₁ →L[K] F₁).prodMap (A.schurComplement B C D)) ∘L
        (U : E₁ × E₂ →L[K] E₁ × E₂) := by
    rw [h]
    ext x <;> simp
  rw [isFredholm_iff_of_comp_eq U L.symm hL, isFredholm_prodMap_iff, and_iff_right A.isFredholm]

/-- The index of a block operator with invertible upper left block `A` is the index of its Schur
complement `D - C A⁻¹ B`, when the latter is Fredholm. -/
theorem index_coprod_prod_coprod (hS : (A.schurComplement B C D).IsFredholm) :
    (((A : E₁ →L[K] F₁).coprod B).prod (C.coprod D)).index =
      (A.schurComplement B C D).index := by
  obtain ⟨L, U, h⟩ := exists_coprod_prod_coprod_eq_comp_prodMap_comp A B C D
  rw [h, index_equiv_comp, index_comp_equiv, A.isFredholm.index_prodMap hS,
    A.index_eq_zero, zero_add]

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {K E F G Y : Type*} [NontriviallyNormedField K]
  [TopologicalSpace E] [AddCommGroup E] [Module K E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [AddCommGroup F] [Module K F] [IsTopologicalAddGroup F]
  [TopologicalSpace G] [AddCommGroup G] [Module K G] [IsTopologicalAddGroup G]
  [TopologicalSpace Y] [AddCommGroup Y] [Module K Y] [IsTopologicalAddGroup Y]
  {L : E →L[K] F} {P : F →L[K] Y}

/-- **Fredholmness under the Lyapunov–Schmidt reduction.** If `P ∘ L` is invertible, the operator
`(x, σ) ↦ L x + B σ` is Fredholm exactly when the reduced operator `Π ∘ B` is, for the projection
`Π` onto `ker P` along the range of `L`. Their indices agree by
`ContinuousLinearMap.index_coprod_of_isInvertible_comp`. -/
theorem isFredholm_coprod_iff_of_isInvertible_comp (h : (P ∘L L).IsInvertible)
    {B : G →L[K] F} :
    (L.coprod B).IsFredholm ↔
      (P.ker.projectionOntoL L.range (isTopCompl_range_ker_of_isInvertible_comp h).symm ∘L
        B).IsFredholm := by
  obtain ⟨A, hA⟩ := id h
  have hr := rightInverse_comp_inverse_of_isInvertible_comp h
  have hblock : (ContinuousLinearEquiv.equivOfRightInverse P _ hr).toContinuousLinearMap ∘L
      L.coprod B =
      ((A : E →L[K] Y).coprod (P ∘L B)).prod ((0 : E →L[K] P.ker).coprod
        (P.ker.projectionOntoL L.range (isTopCompl_range_ker_of_isInvertible_comp h).symm ∘L
          B)) := by
    ext x <;> simp [hA, snd_equivOfRightInverse_eq_projectionOntoL h]
  have hschur : A.schurComplement (P ∘L B) 0
      (P.ker.projectionOntoL L.range (isTopCompl_range_ker_of_isInvertible_comp h).symm ∘L B) =
      P.ker.projectionOntoL L.range (isTopCompl_range_ker_of_isInvertible_comp h).symm ∘L B := by
    simp [ContinuousLinearEquiv.schurComplement_def]
  rw [isFredholm_iff_of_comp_eq (.refl K (E × G)) (.equivOfRightInverse P _ hr)
    (hblock.trans (comp_id _).symm), ContinuousLinearEquiv.isFredholm_coprod_prod_coprod_iff,
    hschur]

/-! ### Split operators -/

section Split

variable {K P E F Y W : Type*} [NontriviallyNormedField K]
  [TopologicalSpace P] [AddCommGroup P] [Module K P] [IsTopologicalAddGroup P]
  [TopologicalSpace E] [AddCommGroup E] [Module K E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [AddCommGroup F] [Module K F]
  [TopologicalSpace Y] [AddCommGroup Y] [Module K Y] [IsTopologicalAddGroup Y]
  [TopologicalSpace W] [AddCommGroup W] [Module K W] [IsTopologicalAddGroup W]
  {T : P × E →L[K] F} {πf : F →L[K] Y} {πs : F →L[K] W} {A : E ≃L[K] Y}

/-- A split operator `T : P × E →L[K] F` with invertible fast block `Π_f ∘ T ∘ inr = A`, split by
an invertible `y ↦ (Π_f y, Π_s y)`, is Fredholm exactly when its Schur complement `D - C A⁻¹ B`
is. -/
theorem isFredholm_iff_isFredholm_schurComplement (hA : πf ∘L T ∘L inr K P E = A)
    (hΘ : (πf.prod πs).IsInvertible) :
    T.IsFredholm ↔ (A.schurComplement (πf ∘L T ∘L inl K P E) (πs ∘L T ∘L inr K P E)
      (πs ∘L T ∘L inl K P E)).IsFredholm := by
  obtain ⟨Θ, hΘ⟩ := hΘ
  rw [← ContinuousLinearEquiv.isFredholm_coprod_prod_coprod_iff,
    coprod_prod_coprod_eq_prod_comp_comp_prodComm hA, ← hΘ]
  refine isFredholm_iff_of_comp_eq (ContinuousLinearEquiv.prodComm K P E) Θ ?_
  ext v <;> simp

/-- A split operator `T : P × E →L[K] F` with invertible fast block `Π_f ∘ T ∘ inr = A`, split by
an invertible `y ↦ (Π_f y, Π_s y)`, has the index of its Schur complement `D - C A⁻¹ B` when the
latter is Fredholm. -/
theorem index_eq_index_schurComplement (hA : πf ∘L T ∘L inr K P E = A)
    (hΘ : (πf.prod πs).IsInvertible)
    (hS : (A.schurComplement (πf ∘L T ∘L inl K P E) (πs ∘L T ∘L inr K P E)
      (πs ∘L T ∘L inl K P E)).IsFredholm) :
    T.index = (A.schurComplement (πf ∘L T ∘L inl K P E) (πs ∘L T ∘L inr K P E)
      (πs ∘L T ∘L inl K P E)).index := by
  obtain ⟨Θ, hΘ⟩ := hΘ
  rw [← ContinuousLinearEquiv.index_coprod_prod_coprod _ _ _ _ hS,
    coprod_prod_coprod_eq_prod_comp_comp_prodComm hA, ← hΘ, index_equiv_comp,
    index_comp_equiv]

end Split

end ContinuousLinearMap
