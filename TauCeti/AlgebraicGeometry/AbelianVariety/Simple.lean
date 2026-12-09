/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Simple abelian varieties

A simple abelian variety has positive dimension and has only the zero and whole abelian
subvarieties over the ground field. A proper closed abelian subvariety has strictly smaller
dimension. Consequently every abelian variety of dimension one is simple, whereas a product of
two positive-dimensional abelian varieties is not simple.

A nonzero homomorphism `f : A ⟶ B` into a simple abelian variety is surjective, so `B` has
dimension at most that of `A`. When also `dim A ≤ dim B`, such an `f` is an isogeny. In particular
the nonzero endomorphisms of a simple abelian variety are exactly its self-isogenies, and its
endomorphism ring is a domain.

## Main results

* `AbelianVariety.IsSimple.surjective_of_ne_one`: a nonzero homomorphism into a simple abelian
  variety is surjective.
* `AbelianVariety.IsSimple.dim_le_of_ne_one`: a simple abelian variety has dimension at most that
  of the source of any nonzero homomorphism into it.
* `AbelianVariety.IsSimple.isIsogeny_iff_ne_one`: a homomorphism into a simple abelian variety of
  dimension at least that of the source is an isogeny exactly when it is nonzero.
* `AbelianVariety.IsSimple.isDomain_end`: the endomorphism ring of a simple abelian variety is a
  domain.

## References

* J. S. Milne, [*Abelian Varieties*, Chapter I, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf).
  The statement that a nonzero endomorphism of a simple abelian variety is an isogeny is the first
  step of the proof that its endomorphism algebra is a division algebra.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- An abelian variety is simple over its ground field if it has nonzero dimension and its only
closed abelian subvarieties are the zero variety and itself. -/
structure IsSimple (A : AbelianVariety K) : Prop where
  /-- A simple abelian variety has nonzero dimension. -/
  dim_ne_zero : A.dim ≠ 0
  /-- Every closed abelian subvariety of a simple abelian variety has dimension zero or is the
  whole variety. -/
  dim_eq_zero_or_isIso {B : AbelianVariety K} (i : B ⟶ A) :
    IsClosedImmersion (Hom.toSchemeHom i) → B.dim = 0 ∨ IsIso i

/-- A simple abelian variety has positive dimension. -/
theorem IsSimple.dim_pos (hA : IsSimple A) : 0 < A.dim :=
  lt_of_le_of_ne A.dim_nonneg hA.dim_ne_zero.symm

/-- The trivial abelian variety is not simple. -/
@[simp]
theorem not_isSimple_trivial : ¬ IsSimple (trivial K) :=
  fun h ↦ h.dim_ne_zero (dim_trivial K)

/-- A proper closed abelian subvariety has strictly smaller dimension. -/
theorem dim_lt_of_isClosedImmersion_of_not_isIso (i : B ⟶ A)
    [IsClosedImmersion (Hom.toSchemeHom i)]
    (hi : ¬ IsIso i) : B.dim < A.dim := by
  have he := (Hom.toSchemeHom i).isClosedEmbedding
  have hd : ¬ DenseRange (Hom.toSchemeHom i) := by
    intro hd
    have : IsDominant (Hom.toSchemeHom i) := ⟨hd⟩
    have := surjective_of_isDominant_of_isClosed_range (Hom.toSchemeHom i) he.isClosed_range
    have := isIso_of_isClosedImmersion_of_surjective (Hom.toSchemeHom i)
    exact hi (isIso_of_isIso_toSchemeHom i)
  exact he.isInducing.topologicalKrullDim_lt hd
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType B.toOver.hom)

/-- Simplicity is preserved by isomorphisms over the ground field. -/
theorem IsSimple.of_iso (hA : IsSimple A) (e : A ≅ B) : IsSimple B := by
  refine ⟨dim_eq_of_iso e ▸ hA.dim_ne_zero, fun i hi ↦ ?_⟩
  have hcomp : IsClosedImmersion (Hom.toSchemeHom (i ≫ e.inv)) := by
    rw [Hom.toSchemeHom_comp]
    infer_instance
  rcases hA.dim_eq_zero_or_isIso (i ≫ e.inv) hcomp with h | h
  · exact Or.inl h
  · exact Or.inr ((isIso_comp_right_iff i e.inv).mp h)

/-- Isomorphic abelian varieties are simple simultaneously. -/
theorem isSimple_iff_of_iso (e : A ≅ B) : IsSimple A ↔ IsSimple B :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every abelian variety of dimension one is simple. -/
theorem isSimple_of_dim_eq_one (hA : A.dim = 1) : IsSimple A := by
  refine ⟨hA ▸ one_ne_zero, fun {B} i hi ↦ ?_⟩
  by_cases h : IsIso i
  · exact Or.inr h
  · left
    have hB := dim_lt_of_isClosedImmersion_of_not_isIso i h
    rw [hA] at hB
    have hle : B.dim ≤ 0 := (ENat.WithBot.lt_add_one_iff (m := 0)).mp (by simpa using hB)
    exact hle.antisymm B.dim_nonneg

/-- The product of two abelian varieties of nonzero dimension is not simple. -/
theorem not_isSimple_prod (hA : A.dim ≠ 0) (hB : B.dim ≠ 0) : ¬ IsSimple (A.prod B) := by
  let i : A ⟶ A.prod B := prod.lift (𝟙 A) 1
  have : IsClosedImmersion (Hom.toSchemeHom (𝟙 A)) := by
    rw [Hom.toSchemeHom_id]
    infer_instance
  have hclosed : IsClosedImmersion (Hom.toSchemeHom i) :=
    prod.isClosedImmersion_toSchemeHom_lift_of_fst (𝟙 A) (1 : A ⟶ B)
  intro h
  rcases h.dim_eq_zero_or_isIso i hclosed with hz | hi
  · exact hA hz
  · have hd := dim_eq_of_iso (asIso i)
    rw [dim_prod, ← finrank_tangentSpace_eq_dim A] at hd
    exact hB (ENat.WithBot.natCast_add_cancel.mp (hd.symm.trans (add_zero _).symm))

/-! ### Homomorphisms into a simple abelian variety -/

/-- A homomorphism into a simple abelian variety is surjective unless it is the zero
homomorphism, written `1`. -/
theorem IsSimple.surjective_of_ne_one (hB : IsSimple B) {f : A ⟶ B} (hf : f ≠ 1) :
    Surjective (Hom.toSchemeHom f) :=
  surjective_of_ne_one_of_dim_eq_zero_or_isIso f hf hB.dim_eq_zero_or_isIso

/-- A simple abelian variety has dimension at most that of the source of any nonzero
homomorphism into it. -/
theorem IsSimple.dim_le_of_ne_one (hB : IsSimple B) {f : A ⟶ B} (hf : f ≠ 1) :
    B.dim ≤ A.dim := by
  have := hB.surjective_of_ne_one hf
  have := flat_of_surjective f
  exact (Hom.toSchemeHom f).topologicalKrullDim_le_of_flat_of_surjective

/-- A homomorphism into a simple abelian variety whose dimension is at least that of the source
is an isogeny exactly when it is nonzero. For endomorphisms of a simple abelian variety the
dimension condition holds trivially. -/
theorem IsSimple.isIsogeny_iff_ne_one (hB : IsSimple B) {f : A ⟶ B} (hdim : A.dim ≤ B.dim) :
    IsIsogeny f ↔ f ≠ 1 := by
  refine ⟨fun hf h ↦ not_isIsogeny_one hB.dim_ne_zero (h ▸ hf), fun hf ↦ ?_⟩
  have := hB.surjective_of_ne_one hf
  exact isIsogeny_of_surjective_of_dim_eq f (hdim.antisymm (hB.dim_le_of_ne_one hf))

/-- The endomorphism ring of a simple abelian variety is a domain. -/
theorem IsSimple.isDomain_end (hA : IsSimple A) : IsDomain (End A) := by
  have hiff (x : End A) : IsIsogeny (End.toHom x) ↔ x ≠ 0 := by
    rw [hA.isIsogeny_iff_ne_one le_rfl, ne_eq, ne_eq, ← End.toHom_inj, End.toHom_zero]
  have : Nontrivial (End A) := ⟨1, 0, (hiff 1).mp (End.toHom_one (A := A) ▸ isIsogeny_id A)⟩
  have : NoZeroDivisors (End A) := by
    refine ⟨fun {x y} hxy ↦ ?_⟩
    by_contra h
    rw [not_or] at h
    refine (hiff (x * y)).mp ?_ hxy
    rw [End.toHom_mul]
    exact ((hiff y).mpr h.2).comp ((hiff x).mpr h.1)
  exact NoZeroDivisors.to_isDomain _

end TauCeti.AlgebraicGeometry.AbelianVariety
