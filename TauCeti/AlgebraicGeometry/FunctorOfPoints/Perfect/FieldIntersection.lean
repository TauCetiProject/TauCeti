/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.LocallyCorepresentable
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Functors on perfect algebras which preserve intersections of fields

Let `K` and `L` be perfect fields with maps to a perfect field `M`, and let `K₀` be their
intersection in `M`, which is again perfect. A functor `F` on perfect algebras *preserves
intersections of fields* if two points of `F` over `K` and `L` with the same image in `F(M)` always
come from a point over `K₀`. Every perfect scheme has this property, since a point of a scheme over
a field `K` is a map from its residue field to `K`. Unlike being a perfect scheme, the property only
concerns points over fields, so it passes to loci which are only described by such points.

The property is used in `TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Fiber` to
bound the dimension of a functor over `F` from below by the dimensions of the fibres.

## Main definitions

* `TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections F`: points of `F` over `K` and `L`
  which agree over `M` come from the intersection of `K` and `L`.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.IsLocallyCorepresentable.preservesFieldIntersections`: perfect
  schemes preserve intersections of fields.
* `TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections.of_isFieldwiseEmbedding`,
  `TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections.pi`,
  `TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections.prod`: the property passes to loci
  defined by conditions on field points, and to products.
* `TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections.exists_map_eq_of_isPullback`: the
  field over which the common point is defined can be taken to be the intersection.
* `TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections.map_injective`: such a functor takes
  maps from a perfect field to a nonzero perfect algebra to injective maps.

## References

* [Stacks Project, Section 26.13](https://stacks.math.columbia.edu/tag/01J5), for points of schemes
  over fields.
-/

public section

open CategoryTheory CommAlgCat TauCeti.CommAlgCat

universe v w u

namespace TauCeti.FunctorOfPoints.Perfect

variable {p : ℕ} {R : Type u} [CommRing R] {F G : PerfectFpAlgCat.{w} p R ⥤ Type v}

variable (F) in
/-- A functor `F` on perfect algebras *preserves intersections of fields* if for all maps
`φ : K ⟶ M` and `ψ : L ⟶ M` of perfect fields, two points of `F` over `K` and `L` with the same
image in `F(M)` come from a point over a perfect field `K₀` which maps to `K` and `L` over `M`. One
can take for `K₀` the intersection of `K` and `L` in `M`, by
`TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections.exists_map_eq_of_isPullback`. -/
structure PreservesFieldIntersections : Prop where
  /-- Points over `K` and `L` which agree over `M` come from a perfect field contained in both. -/
  exists_map_eq {K L M : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj) (hL : IsField L.obj)
    (hM : IsField M.obj) (φ : K ⟶ M) (ψ : L ⟶ M) {x : F.obj K} {y : F.obj L}
    (h : F.map φ x = F.map ψ y) :
    ∃ (K₀ : PerfectFpAlgCat.{w} p R) (_ : IsField K₀.obj) (α : K₀ ⟶ K) (β : K₀ ⟶ L)
      (z : F.obj K₀), α ≫ φ = β ≫ ψ ∧ F.map α z = x ∧ F.map β z = y

namespace PreservesFieldIntersections

/-- If `F` preserves intersections of fields, then two points of `F` over perfect fields `K` and `L`
with the same image over a perfect field `M` come from a point over the pullback of `K` and `L` over
`M`, that is over their intersection. -/
theorem exists_map_eq_of_isPullback (hF : PreservesFieldIntersections F)
    {P K L M : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj) (hL : IsField L.obj)
    (hM : IsField M.obj) {α : P ⟶ K} {β : P ⟶ L} {φ : K ⟶ M} {ψ : L ⟶ M}
    (hP : IsPullback α β φ ψ) {x : F.obj K} {y : F.obj L} (h : F.map φ x = F.map ψ y) :
    ∃ z : F.obj P, F.map α z = x ∧ F.map β z = y := by
  obtain ⟨K₀, -, α', β', z, h', hx, hy⟩ := hF.exists_map_eq hK hL hM φ ψ h
  refine ⟨F.map (hP.lift α' β' h') z, ?_, ?_⟩
  · rw [← Functor.map_comp_apply, hP.lift_fst, hx]
  · rw [← Functor.map_comp_apply, hP.lift_snd, hy]

/-- A functor which preserves intersections of fields takes maps from a perfect field to a nonzero
perfect algebra to injective maps. -/
theorem map_injective [Fact p.Prime] (hF : PreservesFieldIntersections F)
    {K L : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj) [Nontrivial L.obj] (φ : K ⟶ L) :
    Function.Injective (F.map φ) := by
  intro x y h
  -- Compose `φ` with the map to a residue field of `L`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal L.obj
  have hL := L.isField_residueField m
  have := hL.nontrivial
  replace h := congrArg (F.map (L.toResidueField m)) h
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply] at h
  generalize φ ≫ L.toResidueField m = φ at h
  obtain ⟨K₀, _, α, β, z, hαβ, rfl, rfl⟩ := hF.exists_map_eq hK hK hL φ φ h
  have : Mono φ := ConcreteCategory.mono_of_injective _
    (PerfectFpAlgCat.injective_hom_hom_of_isField hK φ)
  rw [(cancel_mono φ).1 hαβ]

/-- If `F` preserves intersections of fields and `f : G ⟶ F` is a fieldwise embedding, then `G`
preserves intersections of fields. This applies to the inclusion of a subfunctor for which
membership of a field point can be tested over an extension field. -/
theorem of_isFieldwiseEmbedding (hF : PreservesFieldIntersections F) {f : G ⟶ F}
    (hf : IsFieldwiseEmbedding f) : PreservesFieldIntersections G where
  exists_map_eq {K L M} hK hL hM φ ψ x y h := by
    obtain ⟨K₀, hK₀, α, β, z, hαβ, hx, hy⟩ :=
      hF.exists_map_eq hK hL hM φ ψ (x := f.app K x) (y := f.app L y) (by
        rw [← NatTrans.naturality_apply, h, NatTrans.naturality_apply])
    obtain ⟨z, rfl⟩ := hf.mem_range_of_map_mem_range hK₀ hK α ⟨x, hx.symm⟩
    exact ⟨K₀, hK₀, α, β, z, hαβ, hf.injective hK (by rw [NatTrans.naturality_apply, hx]),
      hf.injective hL (by rw [NatTrans.naturality_apply, hy])⟩

/-- The property to preserve intersections of fields is invariant under isomorphisms. -/
theorem of_iso (hF : PreservesFieldIntersections F) (e : G ≅ F) : PreservesFieldIntersections G :=
  hF.of_isFieldwiseEmbedding (.of_bijective (f := e.hom) fun K _ ↦
    ConcreteCategory.bijective_of_isIso (e.hom.app K))

/-- A product of functors which preserve intersections of fields preserves them. -/
theorem pi {ι : Type*} {F : ι → PerfectFpAlgCat.{w} p R ⥤ Type v}
    (hF : ∀ i, PreservesFieldIntersections (F i)) :
    PreservesFieldIntersections (FunctorToTypes.pi F) where
  exists_map_eq {K L M} hK hL hM φ ψ x y h := by
    have := hM.nontrivial
    obtain ⟨P, hP, α, β, hαβ, -⟩ := PerfectFpAlgCat.exists_isField_isPullback hK hL φ ψ
    choose z hx hy using fun i ↦
      (hF i).exists_map_eq_of_isPullback hK hL hM hαβ (x := x i) (y := y i) (by
        rw [← FunctorToTypes.pi_map_apply, h, FunctorToTypes.pi_map_apply])
    exact ⟨P, hP, α, β, z, hαβ.w, funext hx, funext hy⟩

/-- The product of two functors which preserve intersections of fields preserves them. -/
theorem prod {F G : PerfectFpAlgCat.{w} p R ⥤ Type v} (hF : PreservesFieldIntersections F)
    (hG : PreservesFieldIntersections G) :
    PreservesFieldIntersections (FunctorToTypes.prod F G) where
  exists_map_eq {K L M} hK hL hM φ ψ x y h := by
    have := hM.nontrivial
    obtain ⟨P, hP, α, β, hαβ, -⟩ := PerfectFpAlgCat.exists_isField_isPullback hK hL φ ψ
    -- By definition, maps act on pairs componentwise.
    obtain ⟨a, hx₁, hy₁⟩ := hF.exists_map_eq_of_isPullback hK hL hM hαβ (Prod.ext_iff.1 h).1
    obtain ⟨b, hx₂, hy₂⟩ := hG.exists_map_eq_of_isPullback hK hL hM hαβ (Prod.ext_iff.1 h).2
    exact ⟨P, hP, α, β, (a, b), hαβ.w, Prod.ext hx₁ hx₂, Prod.ext hy₁ hy₂⟩

/-- A constant functor preserves intersections of fields. -/
theorem const (X : Type v) :
    PreservesFieldIntersections ((Functor.const (PerfectFpAlgCat.{w} p R)).obj X) where
  exists_map_eq {K L M} hK hL hM φ ψ x y h := by
    have := hM.nontrivial
    obtain ⟨P, hP, α, β, hαβ, -⟩ := PerfectFpAlgCat.exists_isField_isPullback hK hL φ ψ
    exact ⟨P, hP, α, β, x, hαβ.w, rfl, h⟩

end PreservesFieldIntersections

/-- **Perfect schemes preserve intersections of fields.** -/
theorem IsLocallyCorepresentable.preservesFieldIntersections
    {F : PerfectFpAlgCat.{u} p R ⥤ Type u} (hF : IsLocallyCorepresentable F) :
    PreservesFieldIntersections F where
  exists_map_eq {K L M} hK hL hM φ ψ x y h := by
    obtain ⟨ι, E, u, hu, hcov⟩ := hF.exists_cover
    obtain ⟨i, θ, rfl⟩ := hcov K hK x
    obtain ⟨χ, hχ⟩ := (hu i).isFieldwiseEmbedding.mem_range_of_map_mem_range hL hM ψ
      ⟨θ ≫ φ, by rw [coyonedaEquiv_symm_app_apply, Functor.map_comp_apply, h]⟩
    rw [coyonedaEquiv_symm_app_apply] at hχ
    have := hM.nontrivial
    obtain ⟨P, hP, α, β, hαβ, -⟩ := PerfectFpAlgCat.exists_isField_isPullback hK hL φ ψ
    have hθχ : θ ≫ φ = χ ≫ ψ :=
      (hu i).injective (by rw [Functor.map_comp_apply, h, Functor.map_comp_apply, hχ])
    refine ⟨P, hP, α, β, F.map (hαβ.lift θ χ hθχ) (u i), hαβ.w, ?_, ?_⟩
    · rw [← Functor.map_comp_apply, hαβ.lift_fst]
    · rw [← Functor.map_comp_apply, hαβ.lift_snd, hχ]

end TauCeti.FunctorOfPoints.Perfect
