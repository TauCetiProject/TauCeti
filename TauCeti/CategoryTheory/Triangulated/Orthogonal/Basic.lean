/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Triangulated.HomExact
import TauCeti.CategoryTheory.Triangulated.Triangle.Map

/-!
# Orthogonality of outer vertices of triangles

Let `P` be a class of objects of a pretriangulated category, stable under shifts, and let
`T : X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` be a distinguished triangle. Then `X₃` is right orthogonal to `P` if
and only if every morphism from an object of `P` to `X₂` factors uniquely through `X₁ ⟶ X₂`, that
is, `X₁ ⟶ X₂` is `P`-colocal
(`CategoryTheory.ObjectProperty.rightOrthogonal_obj₃_iff_isColocal`). This is the long exact
sequence of `Hom(K, -)` for objects `K` of `P`: surjectivity at `K` kills the image of
`Hom(K, X₂)` in `Hom(K, X₃)`, and injectivity at `K⟦-1⟧` kills the connecting map to
`Hom(K, X₁⟦1⟧)`.

This is how one shows that an object built as a cone is orthogonal to a class of objects
satisfying a lifting property, as for curved modules with projective underlying graded module
and totalizations of short exact sequences.

Consequently, if only the zero objects are right orthogonal to `P`, then `P` is detecting
(`CategoryTheory.ObjectProperty.isDetecting_of_rightOrthogonal_le_isZero`).

Dually, `X₁` is left orthogonal to `P` if and only if every morphism from `X₂` to an object of `P`
factors uniquely through `X₂ ⟶ X₃`, that is, `X₂ ⟶ X₃` is `P`-local
(`CategoryTheory.ObjectProperty.leftOrthogonal_obj₁_iff_isLocal`); rotating, `X₃` is left orthogonal
to `P` if and only if `X₁ ⟶ X₂` is `P`-local
(`CategoryTheory.ObjectProperty.leftOrthogonal_obj₃_iff_isLocal`).

To deduce orthogonality from unique factorization, `P` only needs to be stable under one shift: by
`-1` in the first case (`CategoryTheory.ObjectProperty.rightOrthogonal_obj₃_of_isColocal`), and by
`1` in the second (`CategoryTheory.ObjectProperty.leftOrthogonal_obj₁_of_isLocal`).

For a single object `M`, `X₃` has no nonzero morphism to any shift of `M` if and only if
precomposition with `X₁ ⟶ X₂` is a bijection `Hom(X₂, M⟦n⟧) → Hom(X₁, M⟦n⟧)` for every `n`
(`CategoryTheory.Pretriangulated.forall_hom_shift_eq_zero_iff`), by the long exact sequence of
`Hom(-, M)`.

Consequently a morphism whose cone is left orthogonal to `P` is `P`-local: precomposition with it is
bijective on morphisms to objects of `P`
(`CategoryTheory.ObjectProperty.trW_leftOrthogonal_le_isLocal`).

Distinguished triangles with first object in `P` and third object in a class `Q` right orthogonal
to `P` are functorial in their middle object, and determined by it up to unique isomorphism
(`CategoryTheory.ObjectProperty.existsUnique_triangle_map_of_le_rightOrthogonal`,
`CategoryTheory.ObjectProperty.existsUnique_triangle_iso_of_le_rightOrthogonal`). Here `P`
only needs to be stable under the shift by `1`. The isomorphism is built from the two morphisms
extending an isomorphism of middle objects and its inverse, a generalization of the argument of
Mathlib's `CategoryTheory.Triangulated.TStructure.triangle_iso_exists` for t-structures.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ObjectProperty C)

/-- Let `P` be stable under the shift by `-1`. If the first morphism of a distinguished triangle is
`P`-colocal, that is, every morphism from an object of `P` to the second object factors uniquely
through it, then the third object is right orthogonal to `P`. -/
theorem rightOrthogonal_obj₃_of_isColocal [P.IsStableUnderShiftBy (-1 : ℤ)] {T : Triangle C}
    (hT : T ∈ distTriang C) (h : P.isColocal T.mor₁) : P.rightOrthogonal T.obj₃ := by
  intro K φ hK
  -- The connecting morphism `φ ≫ T.mor₃` vanishes, since its shift by `-1` is, up to sign and
  -- isomorphism, the composite of `φ⟦-1⟧` with the first morphism of the inverse rotation.
  have hφ : φ ≫ T.mor₃ = 0 := by
    have hφ' := (T.invRotate.comp_mor₂_injective_iff (inv_rot_of_distTriang T hT)).1
      (h _ (P.le_shift (-1 : ℤ) K hK)).1 (φ⟦(-1 : ℤ)⟧')
    rw [← (shiftFunctor C (-1 : ℤ)).map_eq_zero_iff]
    simpa [← Category.assoc, Preadditive.IsIso.comp_right_eq_zero] using hφ'
  obtain ⟨ψ, rfl⟩ := Triangle.coyoneda_exact₃ T hT φ hφ
  obtain ⟨χ, rfl⟩ := (h K hK).2 ψ
  rw [Category.assoc, comp_distTriang_mor_zero₁₂ T hT, comp_zero]

/-- A class `P` stable under the shift by `-1` such that only zero objects are right orthogonal
to `P` detects isomorphisms. -/
theorem isDetecting_of_rightOrthogonal_le_isZero [P.IsStableUnderShiftBy (-1 : ℤ)]
    (hP : P.rightOrthogonal ≤ IsZero) : P.IsDetecting := fun X Y f H ↦ by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hP _ (P.rightOrthogonal_obj₃_of_isColocal hT
    fun K hK ↦ (Function.bijective_iff_existsUnique _).2 (H K hK)))

/-- A morphism whose cone has no nonzero morphism to an object of the shift-stable class `P` is
`P`-local: precomposition with it is bijective on morphisms to objects of `P`. -/
theorem trW_leftOrthogonal_le_isLocal [P.IsStableUnderShift ℤ] :
    P.leftOrthogonal.trW ≤ P.isLocal := by
  rw [le_isLocal_iff, isLocal_trW]
  exact P.le_rightOrthogonal_leftOrthogonal

/-- For a shift-stable class `P`, the third object of a distinguished triangle is right orthogonal
to `P` if and only if the first morphism is `P`-colocal: every morphism from an object of `P` to
the second object factors uniquely through the first. -/
theorem rightOrthogonal_obj₃_iff_isColocal [P.IsStableUnderShift ℤ] {T : Triangle C}
    (hT : T ∈ distTriang C) :
    P.rightOrthogonal T.obj₃ ↔ P.isColocal T.mor₁ := by
  refine ⟨fun h ↦ ?_, P.rightOrthogonal_obj₃_of_isColocal hT⟩
  -- `T.mor₁` has its cone in `P.rightOrthogonal`, and `P` is left orthogonal to that class.
  refine (le_isColocal_iff P P.rightOrthogonal.trW).2 ?_ _ (trW.mk _ hT h)
  rw [isColocal_trW]
  exact P.le_leftOrthogonal_rightOrthogonal

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Pretriangulated

open Limits

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The third object of a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` has no nonzero
morphism to any shift of `M` if and only if precomposition with `X₁ ⟶ X₂` is a bijection
`Hom(X₂, M⟦n⟧) → Hom(X₁, M⟦n⟧)` for every `n`. -/
theorem forall_hom_shift_eq_zero_iff {T : Triangle D} (hT : T ∈ distTriang D) (M : D) :
    (∀ (n : ℤ) (φ : T.obj₃ ⟶ M⟦n⟧), φ = 0) ↔
      ∀ n : ℤ, Function.Bijective fun g : T.obj₂ ⟶ M⟦n⟧ ↦ T.mor₁ ≫ g := by
  constructor
  · intro h n
    refine ⟨T.mor₁_comp_injective hT (h n), fun k ↦ ?_⟩
    -- Every map `X₃ ⟶ M⟦n⟧⟦1⟧` vanishes, through `M⟦n⟧⟦1⟧ ≅ M⟦n + 1⟧`, so every map
    -- `X₃⟦-1⟧ ⟶ M⟦n⟧` does.
    have h₃ : ∀ φ : T.obj₃⟦(-1 : ℤ)⟧ ⟶ M⟦n⟧, φ = 0 :=
      (forall_shift_hom_eq_zero_iff T.obj₃ (M⟦n⟧) (neg_add_cancel (1 : ℤ))).2 fun φ ↦ by
        rw [← cancel_mono ((shiftFunctorAdd' D n 1 (n + 1) rfl).symm.app M).hom, zero_comp]
        exact h (n + 1) _
    -- `k` extends along `X₁ ⟶ X₂` since its composite with `X₃⟦-1⟧ ⟶ X₁` vanishes: exactness of
    -- `Hom(-, M⟦n⟧)` along `T.invRotate`, whose first vertex is `X₃⟦-1⟧` and whose second map is
    -- `T.mor₁`, by definition of `Triangle.invRotate`
    exact (Triangle.exact_leftComp (inv_rot_of_distTriang T hT) (M⟦n⟧) k).1 (h₃ _)
  · intro h n φ
    -- The composite `X₂ ⟶ X₃ ⟶ M⟦n⟧` vanishes since precomposition with `X₁ ⟶ X₂` is injective.
    have h₂ : T.mor₂ ≫ φ = 0 := (T.mor₁_comp_injective_iff hT).1 (h n).1 φ
    obtain ⟨ψ, rfl⟩ := Triangle.yoneda_exact₃ T hT φ h₂
    -- `ψ : X₁⟦1⟧ ⟶ M⟦n⟧` extends along `X₁⟦1⟧ ⟶ X₂⟦1⟧`.
    let e' : M⟦n⟧ ≅ (M⟦n - 1⟧)⟦(1 : ℤ)⟧ := (shiftFunctorAdd' D (n - 1) 1 n (by lia)).app M
    obtain ⟨θ, hθ⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (ψ ≫ e'.hom)
    obtain ⟨χ, rfl⟩ := (h (n - 1)).2 θ
    rw [← cancel_mono e'.hom, Category.assoc, ← hθ, Functor.map_comp,
      comp_distTriang_mor_zero₃₁_assoc _ hT, zero_comp, zero_comp]

end CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ObjectProperty C)

/-- Let `P` be stable under the shift by `1`. If the second morphism of a distinguished triangle is
`P`-local, that is, every morphism from the second object to an object of `P` factors uniquely
through it, then the first object is left orthogonal to `P`. -/
theorem leftOrthogonal_obj₁_of_isLocal [P.IsStableUnderShiftBy (1 : ℤ)] {T : Triangle C}
    (hT : T ∈ distTriang C) (h : P.isLocal T.mor₂) : P.leftOrthogonal T.obj₁ := by
  intro K φ hK
  -- `T.mor₃ ≫ φ⟦1⟧'` vanishes since its composite with `T.mor₂` does, so `φ` extends along
  -- `T.mor₁`.
  have hφ : T.mor₃ ≫ φ⟦(1 : ℤ)⟧' = 0 :=
    (T.rotate.mor₁_comp_injective_iff (rot_of_distTriang T hT)).1
      (h _ (P.le_shift (1 : ℤ) K hK)).1 _
  obtain ⟨ψ', hψ⟩ := Triangle.yoneda_exact₃ T.rotate (rot_of_distTriang T hT) _ hφ
  obtain ⟨ψ, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective ψ'
  obtain ⟨χ, rfl⟩ := (h K hK).2 ψ
  rw [← (shiftFunctor C (1 : ℤ)).map_eq_zero_iff, hψ]
  simp [← Functor.map_comp, comp_distTriang_mor_zero₁₂_assoc T hT]

/-- For a shift-stable class `P`, the first object of a distinguished triangle is left orthogonal
to `P` if and only if the second morphism is `P`-local: every morphism from the second object to
an object of `P` factors uniquely through the third. -/
theorem leftOrthogonal_obj₁_iff_isLocal [P.IsStableUnderShift ℤ] {T : Triangle C}
    (hT : T ∈ distTriang C) :
    P.leftOrthogonal T.obj₁ ↔ P.isLocal T.mor₂ :=
  -- `T.mor₂` has its cocone in `P.leftOrthogonal`.
  ⟨fun h ↦ P.trW_leftOrthogonal_le_isLocal _ (trW.mk' _ hT h),
    P.leftOrthogonal_obj₁_of_isLocal hT⟩

/-- For a shift-stable class `P`, the third object of a distinguished triangle is left orthogonal to
`P` if and only if the first morphism is `P`-local: every morphism from the first object to an
object of `P` factors uniquely through the second. -/
theorem leftOrthogonal_obj₃_iff_isLocal [P.IsStableUnderShift ℤ] {T : Triangle C}
    (hT : T ∈ distTriang C) : P.leftOrthogonal T.obj₃ ↔ P.isLocal T.mor₁ :=
  -- In the inverse rotation of `T`, the first object is `T.obj₃⟦-1⟧` and the second morphism is
  -- `T.mor₁`, by definition.
  (P.leftOrthogonal.prop_shift_iff_of_isStableUnderShift T.obj₃ (-1 : ℤ)).symm.trans
    (P.leftOrthogonal_obj₁_iff_isLocal (inv_rot_of_distTriang T hT))

/-! ### Functoriality and uniqueness of the triangles -/

section Unique

variable {P} [P.IsStableUnderShiftBy (1 : ℤ)] {Q : ObjectProperty C}
  (hPQ : Q ≤ P.rightOrthogonal) {T T' : Triangle C} (hT : T ∈ distTriang C)
  (hT' : T' ∈ distTriang C)

include hPQ hT hT'

/-- Let `T` and `T'` be distinguished triangles with `T.obj₁` in a class `P` stable under
the shift by `1`, and `T'.obj₃` in a class `Q` right orthogonal to `P`. Then every morphism
`T.obj₂ ⟶ T'.obj₂` extends uniquely to a morphism of triangles. -/
theorem existsUnique_triangle_map_of_le_rightOrthogonal (h₁ : P T.obj₁) (h₃' : Q T'.obj₃)
    (f : T.obj₂ ⟶ T'.obj₂) : ∃! φ : T ⟶ T', φ.hom₂ = f :=
  existsUnique_triangle_map hT hT' (fun g ↦ hPQ _ h₃' g (P.le_shift (1 : ℤ) _ h₁)) f
    (hPQ _ h₃' _ h₁)

/-- Let `P` be a class stable under the shift by `1`, and `Q` a class right orthogonal to `P`.
Distinguished triangles with first object in `P` and third object in `Q` are determined by their
middle object up to unique isomorphism. -/
theorem existsUnique_triangle_iso_of_le_rightOrthogonal (h₁ : P T.obj₁) (h₃ : Q T.obj₃)
    (h₁' : P T'.obj₁) (h₃' : Q T'.obj₃) (e : T.obj₂ ≅ T'.obj₂) :
    ∃! φ : T ≅ T', φ.hom.hom₂ = e.hom := by
  obtain ⟨φ, hφ, hφ'⟩ :=
    existsUnique_triangle_map_of_le_rightOrthogonal hPQ hT hT' h₁ h₃' e.hom
  obtain ⟨ψ, hψ, -⟩ :=
    existsUnique_triangle_map_of_le_rightOrthogonal hPQ hT' hT h₁' h₃ e.inv
  have hφψ : φ ≫ ψ = 𝟙 T :=
    (existsUnique_triangle_map_of_le_rightOrthogonal hPQ hT hT h₁ h₃ (𝟙 _)).unique
      (by simp [hφ, hψ]) rfl
  have hψφ : ψ ≫ φ = 𝟙 T' :=
    (existsUnique_triangle_map_of_le_rightOrthogonal hPQ hT' hT' h₁' h₃' (𝟙 _)).unique
      (by simp [hφ, hψ]) rfl
  exact ⟨⟨φ, ψ, hφψ, hψφ⟩, hφ, fun χ hχ ↦ Iso.ext (hφ' _ hχ)⟩

end Unique

end CategoryTheory.ObjectProperty
