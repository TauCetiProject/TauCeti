/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Limits
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Subobjects of the tensor unit of a rigid abelian category

Let `C` be a rigid monoidal abelian category. Tensoring with an object is exact, because it has
adjoints on both sides. Every subobject `U` of the tensor unit is
then a direct summand (`TauCeti.isSplitMono_of_mono_tensorUnit`), so the subobjects of `𝟙_ C` are
the images of the idempotents of the ring `End (𝟙_ C)`. In particular the unit is simple exactly
when this ring is nontrivial and has no idempotents besides `0` and `1`
(`TauCeti.simple_tensorUnit_iff`), for instance when `End (𝟙_ C)` is a field
(`TauCeti.simple_tensorUnit_of_bijective_algebraMap`). This is the reason why a tensor category
over a field `k`, whose definition only asks that `End (𝟙_ C) = k`, has a simple unit.

For the splitting, let `V` be the cokernel of `i : U ⟶ 𝟙_ C`. The composite of the epimorphism
`U ⟶ U ⊗ V` and the monomorphism `U ⊗ V ⟶ V` is zero, so `U ⊗ V = 0`, and symmetrically
`V ⊗ U = 0`. It follows that every morphism `V ⟶ U ⊗ Z` is zero, that is, `Uᘁ ⊗ V = 0`. So
`Uᘁ ⊗ i` identifies `Uᘁ ⊗ U` with `Uᘁ`, the evaluation of `U` becomes a morphism `Uᘁ ⟶ 𝟙_ C`, and
the coevaluation followed by this morphism is a retraction of `i`.

## References

* P. Deligne, J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 1.17.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [Abelian C]

section

variable {U V : C} {i : U ⟶ 𝟙_ C} {q : 𝟙_ C ⟶ V} [Mono i] [Epi q]

/-- A subobject and the corresponding quotient of the unit have zero tensor product. -/
private theorem isZero_sub_tensor_quot (w : i ≫ q = 0) : IsZero (U ⊗ V) := by
  have h₁ : Mono (i ▷ V) := inferInstanceAs (Mono ((tensorRight V).map i))
  have h₂ : Epi (U ◁ q) := inferInstanceAs (Epi ((tensorLeft U).map q))
  have h : U ◁ q ≫ i ▷ V = 0 := by
    rw [whisker_exchange, ← cancel_epi (ρ_ U).inv, ← cancel_mono (λ_ V).hom]
    simp [w, unitors_equal]
  have h0 : i ▷ V = 0 := by rwa [← cancel_epi (U ◁ q), comp_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (i ▷ V), h0, comp_zero, comp_zero]

/-- A quotient and the corresponding subobject of the unit have zero tensor product. -/
private theorem isZero_quot_tensor_sub (w : i ≫ q = 0) : IsZero (V ⊗ U) := by
  have h₁ : Mono (V ◁ i) := inferInstanceAs (Mono ((tensorLeft V).map i))
  have h₂ : Epi (q ▷ U) := inferInstanceAs (Epi ((tensorRight U).map q))
  have h : q ▷ U ≫ V ◁ i = 0 := by
    rw [← whisker_exchange, ← cancel_epi (λ_ U).inv, ← cancel_mono (ρ_ V).hom]
    simp [w, ← unitors_equal]
  have h0 : V ◁ i = 0 := by rwa [← cancel_epi (q ▷ U), comp_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (V ◁ i), h0, comp_zero, comp_zero]

/-- If `0 ⟶ U ⟶ 𝟙_ C ⟶ V ⟶ 0` is exact, then the right dual of `U` has zero tensor product
with `V`. -/
private theorem isZero_rightDual_tensor_quot (w : i ≫ q = 0)
    (hS : (ShortComplex.mk i q w).Exact) : IsZero (Uᘁ ⊗ V) := by
  rw [IsZero.iff_id_eq_zero]
  refine (tensorLeftHomEquiv V U Uᘁ (Uᘁ ⊗ V)).injective ?_
  generalize tensorLeftHomEquiv V U Uᘁ (Uᘁ ⊗ V) (𝟙 _) = f
  -- It suffices that the image `Y` of a morphism `f : V ⟶ U ⊗ Z` is zero. It is a quotient of `V`,
  -- so `U ⊗ Y = 0`, and a subobject of `U ⊗ Z`, so `V ⊗ Y = 0`.
  suffices f = 0 by
    rw [this]
    simp [tensorLeftHomEquiv]
  have hU : IsZero (U ⊗ image f) := by
    have : Epi (U ◁ factorThruImage f) :=
      inferInstanceAs (Epi ((tensorLeft U).map (factorThruImage f)))
    exact (isZero_sub_tensor_quot w).of_epi (U ◁ factorThruImage f)
  have hV : IsZero (V ⊗ image f) := by
    have : Mono (V ◁ image.ι f) := inferInstanceAs (Mono ((tensorLeft V).map (image.ι f)))
    exact (((tensorRight _).map_isZero (isZero_quot_tensor_sub w)).of_iso
      (α_ V U _).symm).of_mono (V ◁ image.ι f)
  have h : IsZero (𝟙_ C ⊗ image f) :=
    (hS.map (tensorRight (image f))).isZero_X₂ (hU.eq_of_src _ _) (hV.eq_of_tgt _ _)
  rw [← image.fac f, (h.of_iso (λ_ _).symm).eq_of_src (image.ι f) 0, comp_zero]

end

/-- **Subobjects of the unit are direct summands**: in a rigid monoidal abelian category, every
monomorphism into the tensor unit is split. -/
theorem isSplitMono_of_mono_tensorUnit {U : C} (i : U ⟶ 𝟙_ C) [Mono i] : IsSplitMono i := by
  have w := cokernel.condition i
  have hS : (ShortComplex.mk i (cokernel.π i) w).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)
  -- `Uᘁ ◁ i` is an isomorphism, so the evaluation factors through it.
  have h₁ : Mono (Uᘁ ◁ i) := inferInstanceAs (Mono ((tensorLeft (Uᘁ)).map i))
  have h₂ : Epi (Uᘁ ◁ i) := (hS.map (tensorLeft (Uᘁ))).epi_f
    ((isZero_rightDual_tensor_quot w hS).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (Uᘁ ◁ i)
  let j : Uᘁ ⟶ 𝟙_ C := (ρ_ (Uᘁ)).inv ≫ inv (Uᘁ ◁ i) ≫ ε_ U Uᘁ
  have hj : Uᘁ ◁ i ≫ (ρ_ (Uᘁ)).hom ≫ j = ε_ U Uᘁ := by simp [j]
  refine ⟨⟨⟨η_ U Uᘁ ≫ U ◁ j ≫ (ρ_ U).hom, ?_⟩⟩⟩
  -- Slide `i` past the coevaluation and use a zigzag identity of `U`.
  have h : i ≫ η_ U Uᘁ = (λ_ U).inv ≫ η_ U Uᘁ ▷ U ≫ (α_ U Uᘁ U).hom ≫
      U ◁ (Uᘁ ◁ i ≫ (ρ_ (Uᘁ)).hom) := by
    calc
      i ≫ η_ U Uᘁ = (λ_ U).inv ≫ (𝟙_ C ◁ i ≫ η_ U Uᘁ ▷ 𝟙_ C) ≫ (ρ_ _).hom := by
        simp [← unitors_equal]
      _ = _ := by rw [whisker_exchange]; simp
  rw [reassoc_of% h, ← whiskerLeft_comp_assoc, Category.assoc, hj,
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- **Simplicity of the unit** of a rigid monoidal abelian category: the tensor unit is simple
exactly when its endomorphism ring is nontrivial and has no idempotents besides `0` and `1`. -/
theorem simple_tensorUnit_iff :
    Simple (𝟙_ C) ↔ Nontrivial (End (𝟙_ C)) ∧
      ∀ e : End (𝟙_ C), IsIdempotentElem e → e = 0 ∨ e = 1 := by
  constructor
  · intro _
    exact ⟨inferInstance, fun _ he ↦ IsIdempotentElem.iff_eq_zero_or_one.1 he⟩
  · rintro ⟨_, he⟩
    have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun h ↦ one_ne_zero (α := End (𝟙_ C)) (End.ext h)
    refine ⟨fun {U} i _ ↦ ⟨fun _ h0 ↦ h1 ?_, fun h0 ↦ ?_⟩⟩
    · rw [← IsIso.inv_hom_id i, ← cancel_epi i, IsIso.hom_inv_id_assoc, h0, zero_comp]
    · -- The idempotent of a retraction `r` of `i` is not zero, so it is the identity.
      obtain ⟨⟨r, hr⟩⟩ := isSplitMono_of_mono_tensorUnit i
      rcases he (End.of (r ≫ i)) (End.ext (by simp [reassoc_of% hr])) with h | h
      · refine absurd ?_ h0
        have h' : r ≫ i = 0 := congrArg End.asHom h
        rw [← Category.id_comp i, ← hr, Category.assoc, h', comp_zero]
      · exact ⟨r, hr, congrArg End.asHom h⟩

/-- If the endomorphisms of the unit of a rigid monoidal abelian category are the scalars of a
field `k`, as in the definition of a tensor category over `k`, then the unit is simple. -/
theorem simple_tensorUnit_of_bijective_algebraMap (k : Type w) [Field k] [Linear k C]
    (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) : Simple (𝟙_ C) := by
  have := (RingEquiv.ofBijective _ h).symm.toMulEquiv.isDomain
  exact simple_tensorUnit_iff.2 ⟨inferInstance, fun _ ↦ IsIdempotentElem.iff_eq_zero_or_one.1⟩

end TauCeti
