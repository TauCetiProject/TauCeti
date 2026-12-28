/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Opposite
import TauCeti.Algebra.Homology.ShortComplex.Opposite

/-!
# The homology sequence of an opposite short exact sequence

Let `S : X₁ ⟶ X₂ ⟶ X₃` be a short exact sequence of complexes of shape `c` in an abelian category
`C`. The opposite complexes form a short exact sequence `X₃.op ⟶ X₂.op ⟶ X₁.op` of complexes of
shape `c.symm` in `Cᵒᵖ` (`CategoryTheory.ShortComplex.ShortExact.map_opFunctor`). Mathlib identifies
the homology of `K.op` with the opposite of the homology of `K` (`HomologicalComplex.homologyOp`).
This file shows that, under these identifications, the connecting map
`Hⱼ(X₁.op) ⟶ Hᵢ(X₃.op)` of the opposite sequence is the opposite of the connecting map
`Hᵢ(X₃) ⟶ Hⱼ(X₁)` of `S`, without a sign
(`CategoryTheory.ShortComplex.ShortExact.map_opFunctor_δ_comp_homologyOp_hom`). It is Mathlib's
`CategoryTheory.ShortComplex.SnakeInput.op_δ` for the snake-lemma input of the homology sequence.

For complexes indexed by `ℕ`, the opposite of a cochain complex is a chain complex. The map of chain
complexes opposite to a map `φ` of cochain complexes is `CochainComplex.opMap φ`. It is
`HomologicalComplex.opFunctor` on `φ`, with the shape `(ComplexShape.up ℕ).symm` read as
`ComplexShape.down ℕ`, to which it is equal by definition. This is the form which can be extended to
degrees in `ℤ` along `ComplexShape.embeddingDownNat`.

## Main definitions and results

* `HomologicalComplex.op_homologyπ_homologyOp_hom`,
  `HomologicalComplex.op_homologyι_opcyclesOpIso_hom` and
  `HomologicalComplex.op_opcyclesToCycles_cyclesOpIso_hom`: the maps between homology, cycles and
  opcycles of an opposite complex.
* `CategoryTheory.ShortComplex.ShortExact.map_opFunctor_δ_comp_homologyOp_hom`: the connecting maps
  of an opposite short exact sequence.
* `CochainComplex.opMap`: the map of chain complexes opposite to a map of cochain complexes.
* `CochainComplex.shortExact_opMap_δ_comp_homologyOp_hom`: the connecting maps for `opMap`.
-/

public section

open CategoryTheory Category Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex C c)

/-- The projection of the cycles of the opposite complex onto its homology is the opposite of the
inclusion of the homology into the opcycles. -/
@[reassoc]
lemma op_homologyπ_homologyOp_hom (i : ι) [K.HasHomology i] :
    K.op.homologyπ i ≫ (K.homologyOp i).hom = (K.cyclesOpIso i).hom ≫ (K.homologyι i).op :=
  -- `K.op.sc i` is `(K.sc i).op` by definition.
  (K.sc i).op_homologyπ_homologyOpIso_hom

/-- The inclusion of the homology of the opposite complex into its opcycles is the opposite of the
projection of the cycles onto the homology. -/
@[reassoc]
lemma op_homologyι_opcyclesOpIso_hom (i : ι) [K.HasHomology i] :
    K.op.homologyι i ≫ (K.opcyclesOpIso i).hom = (K.homologyOp i).hom ≫ (K.homologyπ i).op := by
  rw [← cancel_epi (K.op.homologyπ i), homology_π_ι_assoc, op_homologyπ_homologyOp_hom_assoc,
    ← op_comp, homology_π_ι, op_comp]
  -- `K.op.sc i` is `(K.sc i).op` by definition.
  exact (congrArg (K.op.iCycles i ≫ ·) (K.sc i).op_pOpcycles_opcyclesOpIso_hom).trans
    ((K.sc i).cyclesOpIso_hom_pOpcycles_op_assoc _).symm

/-- The map from opcycles to cycles induced by the differential of the opposite complex is the
opposite of the one of the original complex. -/
@[reassoc]
lemma op_opcyclesToCycles_cyclesOpIso_hom (i j : ι) [K.HasHomology i] [K.HasHomology j] :
    K.op.opcyclesToCycles j i ≫ (K.cyclesOpIso i).hom =
      (K.opcyclesOpIso j).hom ≫ (K.opcyclesToCycles i j).op := by
  -- `K.op.sc i` is `(K.sc i).op` by definition.
  have h₁ : K.op.pOpcycles j ≫ (K.opcyclesOpIso j).hom = (K.iCycles j).op :=
    (K.sc j).op_pOpcycles_opcyclesOpIso_hom
  have h₂ : (K.cyclesOpIso i).hom ≫ (K.pOpcycles i).op = K.op.iCycles i :=
    (K.sc i).cyclesOpIso_hom_pOpcycles_op
  rw [← cancel_epi (K.op.pOpcycles j), ← cancel_mono (K.pOpcycles i).op]
  simp only [assoc, h₂, reassoc_of% h₁, ← op_comp, opcyclesToCycles_iCycles, p_fromOpcycles]
  simp

end HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex.HomologySequence

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) {i j : ι} (hij : c.Rel i j)

include hS in
/-- The opposite of a short exact sequence of complexes is short exact. -/
lemma map_opFunctor : (S.op.map (HomologicalComplex.opFunctor C c)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  exact fun i ↦ ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i).op

/-- The morphism from the snake-lemma input of the opposite of `S` to the opposite of that of `S`,
given by the identifications of the homology, opcycles and cycles of an opposite complex. -/
private noncomputable def opSnakeInputHom :
    snakeInput hS.map_opFunctor j i hij ⟶ (snakeInput hS i j hij).op where
  f₀ :=
    { τ₁ := (S.X₃.homologyOp j).hom
      τ₂ := (S.X₂.homologyOp j).hom
      τ₃ := (S.X₁.homologyOp j).hom
      comm₁₂ := (HomologicalComplex.homologyOp_hom_naturality S.g j).symm
      comm₂₃ := (HomologicalComplex.homologyOp_hom_naturality S.f j).symm }
  f₁ :=
    { τ₁ := (S.X₃.opcyclesOpIso j).hom
      τ₂ := (S.X₂.opcyclesOpIso j).hom
      τ₃ := (S.X₁.opcyclesOpIso j).hom
      comm₁₂ := (HomologicalComplex.opcyclesOpIso_hom_naturality S.g j).symm
      comm₂₃ := (HomologicalComplex.opcyclesOpIso_hom_naturality S.f j).symm }
  f₂ :=
    { τ₁ := (S.X₃.cyclesOpIso i).hom
      τ₂ := (S.X₂.cyclesOpIso i).hom
      τ₃ := (S.X₁.cyclesOpIso i).hom
      comm₁₂ := (HomologicalComplex.cyclesOpIso_hom_naturality S.g i).symm
      comm₂₃ := (HomologicalComplex.cyclesOpIso_hom_naturality S.f i).symm }
  f₃ :=
    { τ₁ := (S.X₃.homologyOp i).hom
      τ₂ := (S.X₂.homologyOp i).hom
      τ₃ := (S.X₁.homologyOp i).hom
      comm₁₂ := (HomologicalComplex.homologyOp_hom_naturality S.g i).symm
      comm₂₃ := (HomologicalComplex.homologyOp_hom_naturality S.f i).symm }
  comm₀₁ := ShortComplex.hom_ext _ _ (S.X₃.op_homologyι_opcyclesOpIso_hom j).symm
    (S.X₂.op_homologyι_opcyclesOpIso_hom j).symm (S.X₁.op_homologyι_opcyclesOpIso_hom j).symm
  comm₁₂ := ShortComplex.hom_ext _ _ (S.X₃.op_opcyclesToCycles_cyclesOpIso_hom i j).symm
    (S.X₂.op_opcyclesToCycles_cyclesOpIso_hom i j).symm
    (S.X₁.op_opcyclesToCycles_cyclesOpIso_hom i j).symm
  comm₂₃ := ShortComplex.hom_ext _ _ (S.X₃.op_homologyπ_homologyOp_hom i).symm
    (S.X₂.op_homologyπ_homologyOp_hom i).symm (S.X₁.op_homologyπ_homologyOp_hom i).symm

/-- **The connecting maps of the opposite of a short exact sequence.** Under the identifications
`HomologicalComplex.homologyOp` of the homology of an opposite complex, the connecting map of the
opposite of `S` in degrees `j ⟶ i` is the opposite of the connecting map of `S` in degrees
`i ⟶ j`. -/
@[reassoc]
lemma map_opFunctor_δ_comp_homologyOp_hom :
    hS.map_opFunctor.δ j i hij ≫ (S.X₃.homologyOp i).hom =
      (S.X₁.homologyOp j).hom ≫ (hS.δ i j hij).op :=
  (SnakeInput.naturality_δ (opSnakeInputHom hS hij)).trans
    (congrArg _ (snakeInput hS i j hij).op_δ)

end CategoryTheory.ShortComplex.ShortExact

namespace CochainComplex

section HasZeroMorphisms

variable {V : Type*} [Category* V] [HasZeroMorphisms V] {A B D : CochainComplex V ℕ}

/-- The map of chain complexes opposite to a map of cochain complexes indexed by `ℕ`. -/
noncomputable def opMap (φ : A ⟶ B) : (B.op : ChainComplex Vᵒᵖ ℕ) ⟶ A.op :=
  (HomologicalComplex.opFunctor V (ComplexShape.up ℕ)).map φ.op

@[simp]
lemma opMap_f (φ : A ⟶ B) (n : ℕ) : (opMap φ).f n = (φ.f n).op := (rfl)

@[reassoc]
lemma opMap_comp (φ : A ⟶ B) (ψ : B ⟶ D) : opMap (φ ≫ ψ) = opMap ψ ≫ opMap φ := (rfl)

@[simp]
lemma opMap_zero : opMap (0 : A ⟶ B) = 0 := (rfl)

/-- The identifications of the homology of an opposite complex are natural. -/
@[reassoc]
lemma homologyMap_opMap_comp_homologyOp_hom (φ : A ⟶ B) (n : ℕ) [A.HasHomology n]
    [B.HasHomology n] :
    HomologicalComplex.homologyMap (opMap φ) n ≫ (A.homologyOp n).hom =
      (B.homologyOp n).hom ≫ (HomologicalComplex.homologyMap φ n).op :=
  HomologicalComplex.homologyOp_hom_naturality φ n

end HasZeroMorphisms

section Abelian

variable {V : Type*} [Category* V] [Abelian V] {A B : CochainComplex V ℕ}

instance (φ : A ⟶ B) [Mono φ] : Epi (opMap φ) :=
  inferInstanceAs (Epi ((HomologicalComplex.opFunctor V (ComplexShape.up ℕ)).map φ.op))

instance (φ : A ⟶ B) [Epi φ] : Mono (opMap φ) :=
  inferInstanceAs (Mono ((HomologicalComplex.opFunctor V (ComplexShape.up ℕ)).map φ.op))

variable {S : ShortComplex (CochainComplex V ℕ)} (hS : S.ShortExact)

include hS in
/-- The opposite of a short exact sequence of cochain complexes is a short exact sequence of chain
complexes. -/
lemma shortExact_opMap :
    (ShortComplex.mk (opMap S.g) (opMap S.f)
      (by rw [← opMap_comp, S.zero, opMap_zero])).ShortExact :=
  hS.map_opFunctor

/-- The connecting map of the opposite of a short exact sequence `S` of cochain complexes is the
opposite of the connecting map of `S`. -/
@[reassoc]
lemma shortExact_opMap_δ_comp_homologyOp_hom (n : ℕ) :
    (shortExact_opMap hS).δ (n + 1) n rfl ≫ (S.X₃.homologyOp n).hom =
      (S.X₁.homologyOp (n + 1)).hom ≫ (hS.δ n (n + 1) rfl).op :=
  hS.map_opFunctor_δ_comp_homologyOp_hom _

end Abelian

end CochainComplex
