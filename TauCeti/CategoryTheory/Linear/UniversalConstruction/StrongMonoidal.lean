/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.UniversalConstruction.Monoidal

/-!
# Strong tensor comparisons from finite identity resolutions

For a multiplicative evaluation at the tensor unit, the tensor comparison on states is
invertible whenever its first factor has a finite identity resolution through the unit.
The other factor is arbitrary. The inverse applies each outgoing map of the resolution
to the first factor, and pairs the resulting state with the corresponding filling.
Thus the result requires neither a basis nor a field, and applies to retracts of finite
sums of the unit as well as to such sums themselves.

If every object has such a resolution and evaluation sends the identity to one, the
existing lax monoidal state functor is strong monoidal. Its tensor and unit maps remain
the canonical placement and empty-filling maps, so their previously proved coherence and
unsigned braiding compatibility apply.

This is the tensor part of Goertz–Marino–Wedrich, *Monoidal 2-categories from foam
evaluation*, arXiv:2602.11120v1, Lemma 3.26(1), using finite identity resolutions in
place of biproduct decompositions. No existence of resolutions for a foam theory is
asserted here.
-/

public section

noncomputable section

namespace TauCeti.UniversalConstruction

open CategoryTheory MonoidalCategory TensorProduct

universe u v w

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
  (ev : (𝟙_ C ⟶ 𝟙_ C) →ₗ[R] R)
  (hmul : ∀ a b : 𝟙_ C ⟶ 𝟙_ C, ev (a ≫ b) = ev a * ev b)

/-- Placing a unit state beside a state acts by its evaluation after the left unitor. -/
theorem stateMap_leftUnitor_stateTensor {Y : C} (x : State (𝟙_ C) ev (𝟙_ C))
    (y : State (𝟙_ C) ev Y) :
    stateMap (𝟙_ C) ev (λ_ Y).hom (stateTensor ev (𝟙_ C) Y x y) =
      unitEvaluation (𝟙_ C) ev hmul x • y := by
  obtain ⟨a, rfl⟩ := (radical (𝟙_ C) ev (𝟙_ C)).mkQ_surjective x
  rw [Submodule.mkQ_apply, unitEvaluation_mk]
  conv_lhs => rw [mk_unit (𝟙_ C) ev hmul a]
  simp only [map_smul, LinearMap.smul_apply, stateTensor_unit_left]

include hmul in
/-- Testing the first tensor factor contracts it to the outgoing pairing scalar. -/
theorem stateMap_tensor_test_left {X Y : C} (b : X ⟶ 𝟙_ C)
    (x : State (𝟙_ C) ev X) (y : State (𝟙_ C) ev Y) :
    stateMap (𝟙_ C) ev (b ▷ Y ≫ (λ_ Y).hom) (stateTensor ev X Y x y) =
      statePairing (𝟙_ C) ev X x b • y := by
  rw [stateMap_comp, LinearMap.comp_apply]
  have ht := stateTensor_naturality ev b (𝟙 Y) x y
  simp only [stateMap_id, LinearMap.id_apply, tensorHom_id] at ht
  rw [← ht, stateMap_leftUnitor_stateTensor ev hmul]
  obtain ⟨a, rfl⟩ := (radical (𝟙_ C) ev X).mkQ_surjective x
  simp

private def tensorInverse {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C)) (Y : C) :
    State (𝟙_ C) ev (X ⊗ Y) →ₗ[R] State (𝟙_ C) ev X ⊗[R] State (𝟙_ C) ev Y :=
  ∑ i ∈ s, (TensorProduct.mk R _ _ (Submodule.Quotient.mk (a i))).comp
    (stateMap (𝟙_ C) ev (b i ▷ Y ≫ (λ_ Y).hom))

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private theorem tensorInverse_apply {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C)) (Y : C)
    (z : State (𝟙_ C) ev (X ⊗ Y)) :
    tensorInverse ev s a b Y z = ∑ i ∈ s, Submodule.Quotient.mk (a i) ⊗ₜ[R]
      stateMap (𝟙_ C) ev (b i ▷ Y ≫ (λ_ Y).hom) z := by
  simp [tensorInverse]

private theorem tensorComparison_tensorInverse {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))
    (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X) (Y : C) (z : State (𝟙_ C) ev (X ⊗ Y)) :
    tensorComparison ev X Y (tensorInverse ev s a b Y z) = z := by
  obtain ⟨c, rfl⟩ := (radical (𝟙_ C) ev (X ⊗ Y)).mkQ_surjective z
  simp only [Submodule.mkQ_apply, tensorInverse_apply, map_sum,
    tensorComparison_tmul, stateMap_mk, stateTensor_mk,
    leftUnitor_inv_comp_tensorHom, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight]
  simp only [← Submodule.mkQ_apply]
  rw [← map_sum, ← Preadditive.comp_sum, ← sum_whiskerRight, h]
  simp

include hmul in
private theorem tensorInverse_tensorComparison {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))
    (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X) (Y : C)
    (z : State (𝟙_ C) ev X ⊗[R] State (𝟙_ C) ev Y) :
    tensorInverse ev s a b Y (tensorComparison ev X Y z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [tensorComparison_tmul, tensorInverse_apply]
    simp only [stateMap_tensor_test_left ev hmul, tmul_smul, smul_tmul', ← sum_tmul]
    congr 1
    obtain ⟨c, rfl⟩ := (radical (𝟙_ C) ev X).mkQ_surjective x
    simp only [Submodule.mkQ_apply, statePairing_mk, pairing_apply]
    have hc (i : ι) : ev (c ≫ b i) • (Submodule.Quotient.mk (a i) : State (𝟙_ C) ev X) =
        Submodule.Quotient.mk (c ≫ b i ≫ a i) := by
      have hm := congrArg (stateMap (𝟙_ C) ev (a i))
        (mk_unit (𝟙_ C) ev hmul (c ≫ b i))
      simpa using hm.symm
    simp_rw [hc]
    simp only [← Submodule.mkQ_apply]
    rw [← map_sum, ← Preadditive.comp_sum, h]
    simp

/-- A finite identity resolution of the first factor makes the canonical state tensor
comparison an equivalence. No resolution of the second factor is required. -/
def tensorEquivOfIdEqSum {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))
    (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X) (Y : C) :
    (State (𝟙_ C) ev X ⊗[R] State (𝟙_ C) ev Y) ≃ₗ[R] State (𝟙_ C) ev (X ⊗ Y) :=
  LinearEquiv.ofLinearMap (tensorComparison ev X Y) (tensorInverse ev s a b Y)
    (LinearMap.ext (tensorComparison_tensorInverse ev s a b h Y))
    (LinearMap.ext (tensorInverse_tensorComparison ev hmul s a b h Y))

@[simp] theorem tensorEquivOfIdEqSum_apply {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))
    (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X) (Y : C)
    (z : State (𝟙_ C) ev X ⊗[R] State (𝟙_ C) ev Y) :
    tensorEquivOfIdEqSum ev hmul s a b h Y z = tensorComparison ev X Y z := (rfl)

/-- The inverse tensor comparison uses the outgoing maps and fillings of the resolution. -/
theorem tensorEquivOfIdEqSum_symm_apply {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))
    (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X) (Y : C) (z : State (𝟙_ C) ev (X ⊗ Y)) :
    (tensorEquivOfIdEqSum ev hmul s a b h Y).symm z =
      ∑ i ∈ s, Submodule.Quotient.mk (a i) ⊗ₜ[R]
        stateMap (𝟙_ C) ev (b i ▷ Y ≫ (λ_ Y).hom) z :=
  tensorInverse_apply ev s a b Y z

section Functor

-- ModuleCat's tensor unit uses the same universe for scalars and module carriers.
variable {R : Type v} [CommRing R] [Linear R C] [MonoidalLinear R C]
  (ev : (𝟙_ C ⟶ 𝟙_ C) →ₗ[R] R)
  (hmul : ∀ a b : 𝟙_ C ⟶ 𝟙_ C, ev (a ≫ b) = ev a * ev b)
  (hone : ev (𝟙 (𝟙_ C)) = 1)

/-- Finite identity resolutions through the unit upgrade the canonical lax monoidal
state functor to a strong monoidal functor. The tensor and unit maps are unchanged. -/
@[instance_reducible]
def stateFunctorMonoidalOfIdEqSum
    (h : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (𝟙_ C ⟶ X)) (b : Fin n → (X ⟶ 𝟙_ C)),
      ∑ i, b i ≫ a i = 𝟙 X) :
    (stateFunctor (𝟙_ C) ev).Monoidal := by
  letI : IsIso (Functor.LaxMonoidal.ε (stateFunctor (𝟙_ C) ev)) := by
    have he : (unitEquiv (𝟙_ C) ev hmul hone).symm.toModuleIso.hom =
        Functor.LaxMonoidal.ε (stateFunctor (𝟙_ C) ev) := by
      apply ModuleCat.hom_ext
      ext r
      simp [unitComparison_apply]
    rw [← he]
    exact (unitEquiv (𝟙_ C) ev hmul hone).symm.toModuleIso.isIso_hom
  letI (X Y : C) : IsIso (Functor.LaxMonoidal.μ (stateFunctor (𝟙_ C) ev) X Y) := by
    obtain ⟨n, a, b, hab⟩ := h X
    exact (tensorEquivOfIdEqSum ev hmul Finset.univ a b hab Y).toModuleIso.isIso_hom
  exact (Functor.CoreMonoidal.ofLaxMonoidal (stateFunctor (𝟙_ C) ev)).toMonoidal

/-- For a braided source, the strong state functor preserves the braiding. In particular,
this supplies the symmetric monoidal comparison when the source is symmetric. -/
@[instance_reducible]
def stateFunctorBraidedOfIdEqSum [BraidedCategory C]
    (h : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (𝟙_ C ⟶ X)) (b : Fin n → (X ⟶ 𝟙_ C)),
      ∑ i, b i ≫ a i = 𝟙 X) :
    (stateFunctor (𝟙_ C) ev).Braided where
  toMonoidal := stateFunctorMonoidalOfIdEqSum ev hmul hone h
  braided X Y := Functor.LaxBraided.braided (F := stateFunctor (𝟙_ C) ev) X Y

end Functor

end TauCeti.UniversalConstruction
