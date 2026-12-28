/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonspecial
public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative

/-!
# The rank-one nonspecial locus of a relative Picard class

Let `f : X ⟶ S` be a morphism of schemes and `x` a class in `Pic(X_T) / Pic(T)` for a scheme `T`
over `S`. Twisting a line bundle on `X_T` by a line bundle from `T` changes neither the dimension
of its global sections on the residue fibres of `X_T` over `T` nor the vanishing of their first
cohomology. So the set of points `t` of `T` at which a line bundle representing `x` has a
one-dimensional space of global sections and vanishing first cohomology on the fibre `X_t` only
depends on `x`. This is the rank-one nonspecial locus of `x`
(`relativePicardRankOneNonspecialLocus`), and it commutes with every base change
(`relativePicardRankOneNonspecialLocus_map`). So the classes whose rank-one nonspecial locus is
all of `T` form a subfunctor of the relative Picard presheaf
(`relativePicardRankOneNonspecialSubfunctor`).

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The rank-one nonspecial locus of a relative Picard class `x` over `T`: the points `t` of `T`
at which a line bundle on `X_T` representing `x` has a one-dimensional space of global sections
and vanishing first cohomology on the residue fibre `X_t`. It does not depend on the
representative, by `relativePicardRankOneNonspecialLocus_mk`. -/
def relativePicardRankOneNonspecialLocus {T : Over S} (x : (relativePicardPresheaf f).obj (op T)) :
    Set T.left :=
  {t | ∃ L : InvertibleSheaf (pullback T.hom f),
    (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) = x ∧
      t ∈ L.rankOneNonspecialLocus (pullback.fst T.hom f)}

/-- The rank-one nonspecial locus of the relative Picard class of a line bundle is the rank-one
nonspecial locus of that line bundle. -/
@[simp]
theorem relativePicardRankOneNonspecialLocus_mk {T : Over S}
    (L : InvertibleSheaf (pullback T.hom f)) :
    relativePicardRankOneNonspecialLocus f (T := T)
      (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) =
      L.rankOneNonspecialLocus (pullback.fst T.hom f) := by
  ext t
  refine ⟨?_, fun ht ↦ ⟨L, rfl, ht⟩⟩
  rintro ⟨M, hM, ht⟩
  obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hM)
  obtain ⟨N, rfl⟩ := LineBundleClass.mk_surjective n
  rw [LineBundleClass.pullbackHom_apply] at hn
  rwa [InvertibleSheaf.rankOneNonspecialLocus_congr N (L := L) (M := M)
    (by rw [hn, mul_inv_cancel_left])]

/-- The rank-one nonspecial locus of the pullback of a relative Picard class is the inverse image
of its rank-one nonspecial locus. -/
@[simp]
theorem relativePicardRankOneNonspecialLocus_map [QuasiCompact f] [QuasiSeparated f] {T T' : Over S}
    (φ : T' ⟶ T) (x : (relativePicardPresheaf f).obj (op T)) :
    relativePicardRankOneNonspecialLocus f ((relativePicardPresheaf f).map φ.op x) =
      φ.left ⁻¹' relativePicardRankOneNonspecialLocus f x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [relativePicardPresheaf_map_mk, LineBundleClass.pullback_mk]
  exact (relativePicardRankOneNonspecialLocus_mk f _).trans
    ((InvertibleSheaf.rankOneNonspecialLocus_pullback
      (Over.isPullback_pullback_map_left f φ) L).trans
        (congrArg (φ.left ⁻¹' ·) (relativePicardRankOneNonspecialLocus_mk f L).symm))

section Subfunctor

variable [QuasiCompact f] [QuasiSeparated f]

/-- The subfunctor of the relative Picard presheaf consisting of the classes which are rank-one
nonspecial at every point of the test scheme. -/
def relativePicardRankOneNonspecialSubfunctor :
    Subfunctor (relativePicardPresheaf f ⋙ forget CommGrpCat) where
  obj T := {x | relativePicardRankOneNonspecialLocus f (T := T.unop) x = Set.univ}
  map φ x hx := by
    have h := relativePicardRankOneNonspecialLocus_map f φ.unop x
    exact h.trans ((congrArg _ hx).trans Set.preimage_univ)

/-- A relative Picard class belongs to the nonspecial subfunctor exactly when its rank-one
nonspecial locus is the whole test scheme. -/
@[simp]
theorem mem_relativePicardRankOneNonspecialSubfunctor_obj_iff {T : Over S}
    {x : (relativePicardPresheaf f).obj (op T)} :
    x ∈ (relativePicardRankOneNonspecialSubfunctor f).obj (op T) ↔
      relativePicardRankOneNonspecialLocus f x = Set.univ := Iff.rfl

end Subfunctor

end

end TauCeti.AlgebraicGeometry
