/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Centralizer
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Traces and dimensions of dualizable objects in braided monoidal categories

Let `C` be a braided monoidal category and let `(X, Y)` be an exact pairing, so that `Y` is a
right dual of `X`. The *trace* of an endomorphism `f : X ⟶ X` is the scalar

```
𝟙_ C ⟶ X ⊗ Y ⟶ X ⊗ Y ⟶ Y ⊗ X ⟶ 𝟙_ C
```

formed by the coevaluation, `f ▷ Y`, the braiding and the evaluation, and the *dimension* of `X`
is the trace of its identity. No rigidity is assumed: only `X` is required to be dualizable.
This is the setting of stable homotopy theory, where the dimension of a finite spectrum is its
Euler characteristic, and of the higher semiadditive categories of Carmeli, Schlank and
Yanovski, whose bootstrap theorem for higher semiadditivity takes as input the dimensions, in the
ring `End (𝟙_ C)`, of dualizable objects such as `BᵏC_p`. In a symmetric rigid category with
its canonical spherical structure this trace is the categorical trace `TauCeti.trace`, by
`TauCeti.trace_eq_braidedTrace`.

The trace does not depend on the chosen dual (`TauCeti.braidedTrace_eq_of_exactPairing`), and it
is cyclic: for `f : X ⟶ X'` and `g : X' ⟶ X` between dualizable objects,
`braidedTrace Y (f ≫ g) = braidedTrace Y' (g ≫ f)` (`TauCeti.braidedTrace_comp_comm`). Hence
isomorphic objects have equal dimensions. The unit has dimension `𝟙`, and in a preadditive
category the trace is additive whenever tensoring with the dual is additive (as it is in a
preadditive monoidal category). The dimension of a dualizable finite biproduct of dualizable
objects is the sum of the dimensions of the summands, with no additivity assumption on the tensor
product; for instance a biproduct of `n` copies of the unit has dimension `n`.
The trace is multiplicative for a pair of objects whose duals centralize each other, in
particular in a symmetric monoidal category, so there dimensions multiply under tensor
products. A braided strong monoidal functor carries traces to traces, read through its unit
comparison.

## Main declarations

* `TauCeti.braidedTrace`: the trace of an endomorphism of a dualizable object;
* `TauCeti.braidedDim`: the dimension of a dualizable object;
* `TauCeti.braidedTrace_eq_of_exactPairing`: the trace is independent of the dual;
* `TauCeti.braidedTrace_comp_comm`: cyclicity, and `TauCeti.braidedDim_eq_of_iso`;
* `TauCeti.braidedDim_unit`, `TauCeti.braidedDim_biproduct`, `TauCeti.braidedDim_tensor`: the
  dimension of the unit, of a finite biproduct and of a tensor product;
* `TauCeti.braidedTrace_tensorHom_of_braidedCentralizer`: multiplicativity of the trace for
  objects whose duals centralize each other;
* `CategoryTheory.Functor.map_braidedTrace`: braided strong monoidal functors preserve traces;
* `CategoryTheory.Functor.braidedTrace_eq_smul_of_map`: a faithful linear one also reflects the
  traces that are scalars.

## References

* A. Dold and D. Puppe, *Duality, trace, and transfer*, Proceedings of the International
  Conference on Geometric Topology (Warsaw, 1978), 1980
* K. Ponto and M. Shulman, *Traces in symmetric monoidal categories*, Expositiones Mathematicae
  32 (2014)
* S. Carmeli, T. M. Schlank and L. Yanovski, *Ambidexterity in chromatic homotopy theory*,
  Inventiones Mathematicae 228 (2022), Theorem 4.3.10
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing Limits

universe w v₁ v₂ u₁ u₂

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C]

/-- The trace of an endomorphism `f` of `X`, formed with the exact pairing `(X, Y)`: the
coevaluation, followed by `f ▷ Y`, the braiding `X ⊗ Y ≅ Y ⊗ X` and the evaluation. It does not
depend on the choice of `Y` (`TauCeti.braidedTrace_eq_of_exactPairing`). -/
noncomputable def braidedTrace {X : C} (Y : C) [ExactPairing X Y] (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Y ≫ f ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y

theorem braidedTrace_def {X : C} (Y : C) [ExactPairing X Y] (f : X ⟶ X) :
    braidedTrace Y f = η_ X Y ≫ f ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y :=
  (rfl)

/-- The dimension of an object `X` with a right dual `Y`: the trace of the identity of `X`. It
does not depend on the choice of `Y` (`TauCeti.braidedDim_eq_of_exactPairing`). -/
noncomputable def braidedDim (X Y : C) [ExactPairing X Y] : 𝟙_ C ⟶ 𝟙_ C :=
  braidedTrace Y (𝟙 X)

theorem braidedDim_def (X Y : C) [ExactPairing X Y] :
    braidedDim X Y = η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y := by
  rw [braidedDim, braidedTrace_def, id_whiskerRight, Category.id_comp]

@[simp]
theorem braidedTrace_id (X Y : C) [ExactPairing X Y] : braidedTrace Y (𝟙 X) = braidedDim X Y :=
  (rfl)

/-- **Cyclicity of the trace**: for `f : X ⟶ X'` and `g : X' ⟶ X` between dualizable objects,
the trace of `f ≫ g` is the trace of `g ≫ f`. -/
theorem braidedTrace_comp_comm {X X' : C} (Y Y' : C) [ExactPairing X Y] [ExactPairing X' Y']
    (f : X ⟶ X') (g : X' ⟶ X) : braidedTrace Y (f ≫ g) = braidedTrace Y' (g ≫ f) := by
  -- Move `f` around the loop through its mate `Y' ⟶ Y`.
  let m := rightMate (inferInstance : ExactPairing X Y) (inferInstance : ExactPairing X' Y') f
  calc
    braidedTrace Y (f ≫ g) = (η_ X Y ≫ f ▷ Y) ≫ g ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y := by
      rw [braidedTrace_def, comp_whiskerRight, Category.assoc, Category.assoc]
    _ = η_ X' Y' ≫ g ▷ Y' ≫ (β_ X Y').hom ≫ m ▷ X ≫ ε_ X Y := by
      rw [← coevaluation_comp_rightMate, Category.assoc, whisker_exchange_assoc,
        braiding_naturality_right_assoc]
    _ = braidedTrace Y' (g ≫ f) := by
      rw [rightMate_comp_evaluation, ← braiding_naturality_left_assoc, braidedTrace_def,
        comp_whiskerRight, Category.assoc]

/-- The trace does not depend on the choice of right dual. -/
theorem braidedTrace_eq_of_exactPairing {X : C} (Y Y' : C) [ExactPairing X Y] [ExactPairing X Y']
    (f : X ⟶ X) : braidedTrace Y f = braidedTrace Y' f := by
  simpa using braidedTrace_comp_comm Y Y' (𝟙 X) f

/-- The dimension does not depend on the choice of right dual. -/
theorem braidedDim_eq_of_exactPairing (X Y Y' : C) [ExactPairing X Y] [ExactPairing X Y'] :
    braidedDim X Y = braidedDim X Y' :=
  braidedTrace_eq_of_exactPairing Y Y' (𝟙 X)

/-- The trace is invariant under conjugation by an isomorphism. -/
theorem braidedTrace_conj {X X' : C} (Y Y' : C) [ExactPairing X Y] [ExactPairing X' Y']
    (e : X ≅ X') (f : X ⟶ X) : braidedTrace Y' (e.inv ≫ f ≫ e.hom) = braidedTrace Y f := by
  rw [braidedTrace_comp_comm Y' Y, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Isomorphic dualizable objects have the same dimension. -/
theorem braidedDim_eq_of_iso {X X' : C} (Y Y' : C) [ExactPairing X Y] [ExactPairing X' Y']
    (e : X ≅ X') : braidedDim X Y = braidedDim X' Y' := by
  rw [← braidedTrace_id, ← braidedTrace_conj Y Y' e, Category.id_comp, e.inv_hom_id,
    braidedTrace_id]

/-- The trace of a scalar, computed with the self-pairing of the unit, is the scalar itself. -/
@[simp]
theorem braidedTrace_unit (a : 𝟙_ C ⟶ 𝟙_ C) : braidedTrace (𝟙_ C) a = a := by
  rw [braidedTrace_def, ExactPairing.unit_coevaluation, ExactPairing.unit_evaluation,
    braiding_tensorUnit_left, unitors_equal]
  simp

/-- The unit has dimension `𝟙`. -/
@[simp]
theorem braidedDim_unit : braidedDim (𝟙_ C) (𝟙_ C) = 𝟙 (𝟙_ C) :=
  braidedTrace_unit _

section Zero

variable [HasZeroMorphisms C]

@[simp]
theorem braidedTrace_zero {X : C} (Y : C) [ExactPairing X Y] : braidedTrace Y (0 : X ⟶ X) = 0 := by
  -- `Y` has `X` as a left dual, so whiskering by `Y` preserves zero morphisms.
  let : HasLeftDual Y := ⟨X⟩
  rw [braidedTrace_def, zero_whiskerRight_of_hasLeftDual, zero_comp, comp_zero]

/-- Every endomorphism of a zero object has trace zero. -/
theorem braidedTrace_eq_zero_of_isZero {X : C} (Y : C) [ExactPairing X Y] (hX : IsZero X)
    (f : X ⟶ X) : braidedTrace Y f = 0 := by
  rw [braidedTrace_def, coevaluation_eq_zero_of_isZero_left hX, zero_comp]

/-- A zero object has dimension zero. -/
theorem braidedDim_eq_zero_of_isZero {X : C} (Y : C) [ExactPairing X Y] (hX : IsZero X) :
    braidedDim X Y = 0 :=
  braidedTrace_eq_zero_of_isZero Y hX (𝟙 X)

open scoped ZeroObject in
/-- The zero object has dimension zero. -/
@[simp]
theorem braidedDim_zero [HasZeroObject C] (Y : C) [ExactPairing (0 : C) Y] :
    braidedDim (0 : C) Y = 0 :=
  braidedDim_eq_zero_of_isZero Y (isZero_zero C)

end Zero

section Preadditive

variable [Preadditive C]

@[simp]
theorem braidedTrace_add {X : C} (Y : C) [ExactPairing X Y] [(tensorRight Y).Additive]
    (f g : X ⟶ X) : braidedTrace Y (f + g) = braidedTrace Y f + braidedTrace Y g := by
  have h : (f + g) ▷ Y = f ▷ Y + g ▷ Y := (tensorRight Y).map_add
  rw [braidedTrace_def, h, Preadditive.add_comp, Preadditive.comp_add, braidedTrace_def,
    braidedTrace_def]

/-- The trace as an additive map from the endomorphisms of `X` to the scalars. -/
private noncomputable def braidedTraceAddHom {X : C} (Y : C) [ExactPairing X Y]
    [(tensorRight Y).Additive] :
    (X ⟶ X) →+ (𝟙_ C ⟶ 𝟙_ C) :=
  AddMonoidHom.mk' (braidedTrace Y) (braidedTrace_add Y)

@[simp]
theorem braidedTrace_neg {X : C} (Y : C) [ExactPairing X Y] [(tensorRight Y).Additive]
    (f : X ⟶ X) : braidedTrace Y (-f) = -braidedTrace Y f :=
  map_neg (braidedTraceAddHom Y) f

@[simp]
theorem braidedTrace_sub {X : C} (Y : C) [ExactPairing X Y] [(tensorRight Y).Additive]
    (f g : X ⟶ X) : braidedTrace Y (f - g) = braidedTrace Y f - braidedTrace Y g :=
  map_sub (braidedTraceAddHom Y) f g

@[simp]
theorem braidedTrace_sum {X : C} (Y : C) [ExactPairing X Y] [(tensorRight Y).Additive]
    {ι : Type w} (s : Finset ι) (f : ι → (X ⟶ X)) :
    braidedTrace Y (∑ i ∈ s, f i) = ∑ i ∈ s, braidedTrace Y (f i) :=
  map_sum (braidedTraceAddHom Y) f s

@[simp]
theorem braidedTrace_smul {R : Type w} [Semiring R] [Linear R C] {X : C} (Y : C)
    [ExactPairing X Y] [(tensorRight Y).Linear R] (r : R) (f : X ⟶ X) :
    braidedTrace Y (r • f) = r • braidedTrace Y f := by
  have h : (r • f) ▷ Y = r • f ▷ Y := (tensorRight Y).map_smul r f
  rw [braidedTrace_def, h, Linear.smul_comp, Linear.comp_smul, braidedTrace_def]

variable {ι : Type w} [Fintype ι] (X Y : ι → C) [HasBiproduct X] [∀ i, ExactPairing (X i) (Y i)]

/-- **Additivity of the trace over a finite biproduct**: the trace of an endomorphism of `⨁ X`,
computed with any right dual `Z` of `⨁ X`, is the sum of the traces of its diagonal components. -/
theorem braidedTrace_biproduct (Z : C) [ExactPairing (⨁ X) Z] (f : ⨁ X ⟶ ⨁ X) :
    braidedTrace Z f = ∑ i, braidedTrace (Y i) (biproduct.ι X i ≫ f ≫ biproduct.π X i) := by
  -- Tensoring with `Z` is a right adjoint, so it preserves the biproduct `⨁ X`.
  let : HasLeftDual Z := ⟨⨁ X⟩
  have : (tensorRight Z).PreservesZeroMorphisms := ⟨fun _ _ ↦ zero_whiskerRight_of_hasLeftDual ..⟩
  have : PreservesLimitsOfSize.{w, w} (tensorRight Z) :=
    (tensorRightAdjunction (⨁ X) Z).rightAdjoint_preservesLimits
  have := preservesBiproduct_of_preservesProduct (tensorRight Z) (f := X)
  have h : ∑ i, biproduct.π X i ▷ Z ≫ biproduct.ι X i ▷ Z = 𝟙 ((⨁ X) ⊗ Z) :=
    IsBilimit.total (isBilimitOfPreserves (tensorRight Z) (biproduct.isBilimit X))
  calc
    braidedTrace Z f = ∑ i, braidedTrace Z (biproduct.π X i ≫ biproduct.ι X i ≫ f) := by
      rw [braidedTrace_def, ← Category.id_comp (f ▷ Z), ← h]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, braidedTrace_def, comp_whiskerRight,
        Category.assoc]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
      rw [braidedTrace_comp_comm Z (Y i), Category.assoc]

/-- The dimension of a finite biproduct, computed with any right dual `Z` of `⨁ X`, is the sum of
the dimensions of the summands. -/
theorem braidedDim_biproduct_of_exactPairing (Z : C) [ExactPairing (⨁ X) Z] :
    braidedDim (⨁ X) Z = ∑ i, braidedDim (X i) (Y i) := by
  rw [← braidedTrace_id, braidedTrace_biproduct X Y]
  simp

variable [MonoidalPreadditive C]

/-- The dimension of a finite biproduct, computed with the biproduct of the duals, is the sum of
the dimensions of the summands. -/
@[simp]
theorem braidedDim_biproduct [HasBiproduct Y] :
    braidedDim (⨁ X) (⨁ Y) = ∑ i, braidedDim (X i) (Y i) :=
  braidedDim_biproduct_of_exactPairing X Y (⨁ Y)

-- A biproduct of copies of the unit indexed by a finite type `ι` has dimension the cardinality
-- of `ι`.
example [HasBiproduct fun _ : ι ↦ 𝟙_ C] :
    braidedDim (⨁ fun _ : ι ↦ 𝟙_ C) (⨁ fun _ : ι ↦ 𝟙_ C) = Fintype.card ι • 𝟙 (𝟙_ C) := by
  simp

end Preadditive

/-- **Multiplicativity of the trace**: if the duals `Y₁` and `Y₂` centralize each other, the
trace of a tensor product of endomorphisms, computed with the tensor product pairing, is the
product of their traces. -/
theorem braidedTrace_tensorHom_of_braidedCentralizer {X₁ X₂ : C} (Y₁ Y₂ : C) [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (h : braidedCentralizer Y₁ Y₂) (f₁ : X₁ ⟶ X₁) (f₂ : X₂ ⟶ X₂) :
    braidedTrace (Y₂ ⊗ Y₁) (f₁ ⊗ₘ f₂) = braidedTrace Y₁ f₁ ≫ braidedTrace Y₂ f₂ := by
  let := exactPairing_swap X₁ Y₁
  let := exactPairing_swap X₂ Y₂
  set s := braidedTrace Y₂ f₂ with hs_def
  -- As the double braiding of `Y₂ ⊗ Y₁` is trivial, the braided evaluation of the tensor product
  -- pairing is the evaluation of the tensor product of the swapped pairings.
  have he : (β_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)).hom ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) =
      ε_ (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) := by
    rw [braidedCentralizer_iff, Iso.hom_comp_eq_id] at h
    rw [braiding_comp_tensor_evaluation, ← h, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      ExactPairing.tensor_evaluation, exactPairing_swap_evaluation, exactPairing_swap_evaluation]
  -- The scalar `s`, acting on `X₁`, acts on `X₁ ⊗ Y₁` from the right.
  have hs : ((ρ_ X₁).inv ≫ X₁ ◁ s ≫ (ρ_ X₁).hom) ▷ Y₁ =
      (ρ_ (X₁ ⊗ Y₁)).inv ≫ (X₁ ⊗ Y₁) ◁ s ≫ (ρ_ (X₁ ⊗ Y₁)).hom := by
    calc
      _ = X₁ ◁ ((λ_ Y₁).inv ≫ s ▷ Y₁ ≫ (λ_ Y₁).hom) := by monoidal
      _ = _ := by rw [leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom]; monoidal
  rw [braidedTrace_def, he, ExactPairing.coevaluation_tensorHom_whiskerRight_evaluation,
    exactPairing_swap_evaluation, exactPairing_swap_evaluation, ← braidedTrace_def Y₂ f₂, ← hs_def,
    comp_whiskerRight, hs]
  simp only [Category.assoc, whiskerLeft_scalar_comp, Iso.inv_hom_id_assoc, braidedTrace_def]

/-- If the duals `Y₁` and `Y₂` centralize each other, the dimension of the tensor product of
dualizable objects is the product of their dimensions. -/
theorem braidedDim_tensor_of_braidedCentralizer (X₁ Y₁ X₂ Y₂ : C) [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (h : braidedCentralizer Y₁ Y₂) :
    braidedDim (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = braidedDim X₁ Y₁ ≫ braidedDim X₂ Y₂ := by
  rw [← braidedTrace_id, ← id_tensorHom_id, braidedTrace_tensorHom_of_braidedCentralizer Y₁ Y₂ h,
    braidedTrace_id, braidedTrace_id]

end Braided

section Symmetric

variable [SymmetricCategory C]

/-- **Multiplicativity of the trace** in a symmetric monoidal category: the trace of a tensor
product of endomorphisms, computed with the tensor product pairing, is the product of their
traces. -/
@[simp]
theorem braidedTrace_tensorHom {X₁ X₂ : C} (Y₁ Y₂ : C) [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    (f₁ : X₁ ⟶ X₁) (f₂ : X₂ ⟶ X₂) :
    braidedTrace (Y₂ ⊗ Y₁) (f₁ ⊗ₘ f₂) = braidedTrace Y₁ f₁ ≫ braidedTrace Y₂ f₂ :=
  braidedTrace_tensorHom_of_braidedCentralizer Y₁ Y₂
    (braidedCentralizer_iff.2 (SymmetricCategory.symmetry Y₂ Y₁)) f₁ f₂

/-- In a symmetric monoidal category the dimension of a tensor product of dualizable objects is
the product of their dimensions. -/
@[simp]
theorem braidedDim_tensor (X₁ Y₁ X₂ Y₂ : C) [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    braidedDim (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = braidedDim X₁ Y₁ ≫ braidedDim X₂ Y₂ :=
  braidedDim_tensor_of_braidedCentralizer X₁ Y₁ X₂ Y₂
    (braidedCentralizer_iff.2 (SymmetricCategory.symmetry Y₂ Y₁))

/-- In a symmetric monoidal category the trace of `f₁ ▷ X₂` is the trace of `f₁` times the
dimension of `X₂`. -/
@[simp]
theorem braidedTrace_whiskerRight {X₁ : C} (Y₁ X₂ Y₂ : C) [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (f₁ : X₁ ⟶ X₁) :
    braidedTrace (Y₂ ⊗ Y₁) (f₁ ▷ X₂) = braidedTrace Y₁ f₁ ≫ braidedDim X₂ Y₂ := by
  rw [← tensorHom_id, braidedTrace_tensorHom, braidedTrace_id]

/-- In a symmetric monoidal category the trace of `X₁ ◁ f₂` is the dimension of `X₁` times the
trace of `f₂`. -/
@[simp]
theorem braidedTrace_whiskerLeft (X₁ Y₁ : C) {X₂ : C} (Y₂ : C) [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (f₂ : X₂ ⟶ X₂) :
    braidedTrace (Y₂ ⊗ Y₁) (X₁ ◁ f₂) = braidedDim X₁ Y₁ ≫ braidedTrace Y₂ f₂ := by
  rw [← id_tensorHom, braidedTrace_tensorHom, braidedTrace_id]

end Symmetric

end TauCeti

namespace CategoryTheory.Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal TauCeti

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- **A braided strong monoidal functor preserves traces**: the image of the trace of `f` is the
trace of the image of `f`, read through the unit comparisons of `F`. Any right dual `Y'` of
`F.obj X` may be used on the right. -/
theorem map_braidedTrace (F : C ⥤ D) [F.Braided] {X : C} (Y : C) [ExactPairing X Y] (Y' : D)
    [ExactPairing (F.obj X) Y'] (f : X ⟶ X) :
    F.map (braidedTrace Y f) = η F ≫ braidedTrace Y' (F.map f) ≫ ε F := by
  let := F.mapExactPairing X Y
  rw [← braidedTrace_eq_of_exactPairing (F.obj Y) Y', braidedTrace_def, braidedTrace_def,
    mapExactPairing_coevaluation, mapExactPairing_evaluation]
  simp only [Category.assoc, Monoidal.η_ε_assoc, Monoidal.η_ε, Category.comp_id,
    ← Functor.LaxBraided.braided_assoc, Functor.map_comp]
  rw [δ_natural_left_assoc, Monoidal.δ_μ_assoc]

/-- A faithful linear braided strong monoidal functor reflects the traces that are scalars: if the
trace of `F.map f` is multiplication by `r`, then so is the trace of `f`. -/
theorem braidedTrace_eq_smul_of_map {R : Type w} [Semiring R] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Braided] [F.Faithful]
    [F.Linear R] {X : C} (Y : C) [ExactPairing X Y] (Y' : D) [ExactPairing (F.obj X) Y']
    {f : X ⟶ X} {r : R} (h : braidedTrace Y' (F.map f) = r • 𝟙 (𝟙_ D)) :
    braidedTrace Y f = r • 𝟙 (𝟙_ C) := by
  apply F.map_injective
  rw [F.map_braidedTrace Y Y' f, h, F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Monoidal.η_ε]

/-- A braided strong monoidal functor preserves dimensions, read through its unit comparisons. -/
theorem map_braidedDim (F : C ⥤ D) [F.Braided] (X Y : C) [ExactPairing X Y] (Y' : D)
    [ExactPairing (F.obj X) Y'] :
    F.map (braidedDim X Y) = η F ≫ braidedDim (F.obj X) Y' ≫ ε F := by
  rw [← braidedTrace_id, map_braidedTrace F Y Y', F.map_id, braidedTrace_id]

end CategoryTheory.Functor
