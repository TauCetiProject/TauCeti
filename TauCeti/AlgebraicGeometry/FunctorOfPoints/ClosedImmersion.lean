/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Subfunctor.Image
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# Closed immersions of functors on schemes over a base

Let `B` be a scheme. A morphism `f : G ⟶ F` of presheaves on the category of schemes over `B` is a
*closed immersion* if it is representable by closed immersions: for every scheme `T` over `B` and
every point `x ∈ F(T)`, the fibre product of `G` and `T` over `F` is a closed subscheme of `T`. In
Lean this is Mathlib's `MorphismProperty.relative` for the property `MorphismProperty.over` of
morphisms of schemes over `B`. Test schemes are arbitrary, in contrast to
`TauCeti.FunctorOfPoints.IsClosedImmersion`, which is about functors on the affine site.

For a monomorphism `f` this file describes the condition by ideal sheaves: for every point
`x ∈ F(T)` there is an ideal sheaf `K` on `T` such that the image of `x` along `φ : T' ⟶ T` comes
from `G` exactly when `K` lies in the kernel of `φ`.

## Main declarations

* `AlgebraicGeometry.relative_isClosedImmersion_iff_exists_le_ker`: the criterion by ideal sheaves;
* `AlgebraicGeometry.mono_of_relative_isClosedImmersion`: closed immersions are monomorphisms;
* `AlgebraicGeometry.map_mem_range_iff_of_relative_isClosedImmersion`: whether a point comes from
  `G` can be tested after a scheme-theoretically dominant base change.
-/

public section

open CategoryTheory

universe w u

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {F G : (Over B)ᵒᵖ ⥤ Type (max w u)} {f : G ⟶ F}

/-- **Closed immersions of functors.** A monomorphism `f : G ⟶ F` of presheaves on schemes over `B`
is representable by closed immersions if and only if, for every point `x ∈ F(T)`, there is an ideal
sheaf `K` on `T` such that the image of `x` along `φ : T' ⟶ T` comes from `G` exactly when `K` lies
in the kernel of `φ`, that is, when `φ` factors through `V(K)`. -/
theorem relative_isClosedImmersion_iff_exists_le_ker [Mono f] :
    (MorphismProperty.over (X := B) @IsClosedImmersion).relative uliftYoneda.{w} f ↔
      ∀ (T : Over B) (x : F.obj (.op T)), ∃ K : T.left.IdealSheafData, ∀ ⦃T' : Over B⦄
        (φ : T' ⟶ T), F.map φ.op x ∈ (Subfunctor.range f).obj (.op T') ↔ K ≤ φ.left.ker := by
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  constructor
  · intro hf T x
    have : IsClosedImmersion (hf.rep.snd (uliftYonedaEquiv.symm x)).left := hf.property_snd _
    refine ⟨(hf.rep.snd (uliftYonedaEquiv.symm x)).left.ker, fun T' φ ↦ ?_⟩
    rw [← TauCeti.exists_over_comp_eq_iff_ker_le_ker, ← hf.rep.map_mem_range_iff,
      Equiv.apply_symm_apply]
  · intro h
    -- By definition, `P.over` is the inverse image of `P` under the forgetful functor.
    have : (P.over (X := B)).RespectsIso :=
      inferInstanceAs (P.inverseImage (Over.forget B)).RespectsIso
    refine MorphismProperty.relative_uliftYoneda_of_forall_exists_mono fun T x ↦ ?_
    obtain ⟨K, hK⟩ := h T x
    let q : Over.mk (K.subschemeι ≫ T.hom) ⟶ T := Over.homMk K.subschemeι
    have hq : IsClosedImmersion q.left := inferInstanceAs (IsClosedImmersion K.subschemeι)
    have hK' : q.left.ker = K := K.ker_subschemeι
    refine ⟨_, q, Over.mono_of_mono_left q, hq, fun T' φ ↦ ?_⟩
    rw [hK, TauCeti.exists_over_comp_eq_iff_ker_le_ker, hK']

/-- A closed immersion of presheaves on schemes over `B` is a monomorphism. -/
theorem mono_of_relative_isClosedImmersion
    (hf : (MorphismProperty.over (X := B) @IsClosedImmersion).relative uliftYoneda.{w} f) :
    Mono f := by
  refine MorphismProperty.mono_of_relative_uliftYoneda (fun _ _ q hq ↦ ?_) hf
  have : IsClosedImmersion q.left := hq
  exact Over.mono_of_mono_left q

/-- Let `f : G ⟶ F` be a closed immersion of presheaves on schemes over `B`, and let `φ : T' ⟶ T` be
scheme-theoretically dominant, for instance faithfully flat and quasi-compact, or the inclusion of a
dense open subscheme of a reduced scheme. A point of `F` over `T` comes from `G` if and only if its
image over `T'` does. -/
theorem map_mem_range_iff_of_relative_isClosedImmersion
    (hf : (MorphismProperty.over (X := B) @IsClosedImmersion).relative uliftYoneda.{w} f)
    {T T' : Over B} (φ : T' ⟶ T) [IsSchemeTheoreticallyDominant φ.left] (x : F.obj (.op T)) :
    F.map φ.op x ∈ (Subfunctor.range f).obj (.op T') ↔ x ∈ (Subfunctor.range f).obj (.op T) := by
  have := mono_of_relative_isClosedImmersion hf
  obtain ⟨K, hK⟩ := relative_isClosedImmersion_iff_exists_le_ker.mp hf T x
  have h := hK (𝟙 T)
  rw [op_id, Functor.map_id_apply] at h
  rw [h, hK φ, φ.left.ker_eq_bot, Over.id_left, Scheme.Hom.ker_eq_bot_of_isIso]

end AlgebraicGeometry
