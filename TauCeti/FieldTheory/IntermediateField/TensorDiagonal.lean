/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.FieldTheory.IntermediateField.FilteredColimit

/-!
# The tensor diagonals of finite subextensions

For an algebraic extension `L / K`, the rings `L ⊗[E] L` over finite
intermediate fields `E` form a filtered diagram. The multiplication maps
exhibit `L` as its colimit. On spectra this expresses the diagonal as an
inverse limit of the fibre products over the finite stages.
-/

public section

open CategoryTheory Limits TensorProduct

namespace TauCeti.IntermediateField

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The tensor squares of `L` over the finite intermediate fields of `L / K`. -/
@[expose]
noncomputable def tensorDiagonalDiagram : FiniteSubextension K L ⥤ CommRingCat.{u} where
  obj E := .of (L ⊗[E.val] L)
  map {E F} f :=
    letI : Algebra E.val F.val :=
      (_root_.IntermediateField.inclusion (leOfHom f)).toRingHom.toAlgebra
    letI : IsScalarTower E.val F.val L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    CommRingCat.ofHom (Algebra.TensorProduct.mapOfCompatibleSMul F.val E.val L L L).toRingHom
  map_id E := by
    apply CommRingCat.hom_ext
    exact Algebra.TensorProduct.ringHom_ext (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun _ ↦ rfl)
  map_comp f g := by
    apply CommRingCat.hom_ext
    exact Algebra.TensorProduct.ringHom_ext (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun _ ↦ rfl)

/-- The transition map between tensor diagonals preserves pure tensors. -/
lemma tensorDiagonalDiagram_map_tmul {E F : FiniteSubextension K L} (f : E ⟶ F)
    (x y : L) : (tensorDiagonalDiagram K L).map f (x ⊗ₜ[E.val] y) = x ⊗ₜ[F.val] y := rfl

/-- The multiplication maps from the tensor diagonals to the ambient field. -/
@[expose]
noncomputable def tensorDiagonalCocone : Cocone (tensorDiagonalDiagram K L) where
  pt := .of L
  ι :=
    { app E := CommRingCat.ofHom (Algebra.TensorProduct.lmul' E.val (S := L)).toRingHom
      naturality E F f := by
        apply CommRingCat.hom_ext
        exact Algebra.TensorProduct.ringHom_ext
          (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun _ ↦ rfl) }

/-- The cocone leg evaluates a pure tensor by multiplication. -/
lemma tensorDiagonalCocone_ι_app_tmul (E : FiniteSubextension K L) (x y : L) :
    (tensorDiagonalCocone K L).ι.app E (x ⊗ₜ[E.val] y) = x * y := rfl

variable {K L}

private lemma cocone_app_tmul (c : Cocone (tensorDiagonalDiagram K L))
    {E F : FiniteSubextension K L} (f : E ⟶ F) (x y : L) :
    c.ι.app F (x ⊗ₜ[F.val] y) = c.ι.app E (x ⊗ₜ[E.val] y) := by
  exact ConcreteCategory.congr_hom (c.w f) (x ⊗ₜ[E.val] y)

/-- Multiplication exhibits an algebraic field extension as the filtered
colimit of its tensor squares over the finite intermediate fields. -/
noncomputable def isColimitTensorDiagonalCocone [Algebra.IsAlgebraic K L] :
    IsColimit (tensorDiagonalCocone K L) := by
  let E₀ : FiniteSubextension K L := ⟨⊥, inferInstance⟩
  let desc (c : Cocone (tensorDiagonalDiagram K L)) : CommRingCat.of L ⟶ c.pt :=
    CommRingCat.ofHom ((c.ι.app E₀).hom.comp Algebra.TensorProduct.includeLeftRingHom)
  have left (c : Cocone (tensorDiagonalDiagram K L)) (E : FiniteSubextension K L) (x : L) :
      c.ι.app E (x ⊗ₜ[E.val] 1) = desc c x :=
    cocone_app_tmul c (homOfLE (show E₀ ≤ E from (bot_le : ⊥ ≤ E.val))) x 1
  have right (c : Cocone (tensorDiagonalDiagram K L)) (E : FiniteSubextension K L) (x : L) :
      c.ι.app E (1 ⊗ₜ[E.val] x) = desc c x := by
    let F : FiniteSubextension K L :=
      ⟨_root_.IntermediateField.adjoin K {x},
        _root_.IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩
    obtain ⟨G, hEG, hFG⟩ := directed_of (α := FiniteSubextension K L) (· ≤ ·) E F
    have hx : x ∈ G.val := hFG (_root_.IntermediateField.mem_adjoin_simple_self K x)
    let y : G.val := ⟨x, hx⟩
    have hy : x ⊗ₜ[G.val] (1 : L) = (1 : L) ⊗ₜ[G.val] x :=
      (Algebra.TensorProduct.algebraMap_apply
        (R := G.val) (S := G.val) (A := L) (B := L) y).symm.trans
        (Algebra.TensorProduct.algebraMap_apply' (R := G.val) (A := L) (B := L) y)
    rw [← cocone_app_tmul c (homOfLE hEG), ← hy]
    exact left c G x
  refine { desc := desc, fac := ?_, uniq := ?_ }
  · intro c E
    apply CommRingCat.hom_ext
    apply Algebra.TensorProduct.ringHom_ext <;> apply RingHom.ext
    · intro x
      -- The multiplication map sends the left tensor factor to x * 1.
      change desc c (x * 1) = c.ι.app E (x ⊗ₜ[E.val] 1)
      rw [mul_one, left]
    · intro x
      -- The multiplication map sends the right tensor factor to 1 * x.
      change desc c (1 * x) = c.ι.app E (1 ⊗ₜ[E.val] x)
      rw [one_mul, right]
  · intro c f hf
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    -- Evaluate the cocone equation at x ⊗ 1 in the bottom stage.
    change L at x
    have h := ConcreteCategory.congr_hom (hf E₀) (x ⊗ₜ[E₀.val] (1 : L))
    change f (x * (1 : L)) = c.ι.app E₀ (x ⊗ₜ[E₀.val] (1 : L)) at h
    change f x = desc c x
    simpa only [mul_one, left] using h

end TauCeti.IntermediateField
