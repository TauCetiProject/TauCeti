/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Basic
public import TauCeti.CategoryTheory.Triangulated.Slicing.Basic
import TauCeti.Data.Fin.PartialProd

/-!
# Classes of Harder–Narasimhan filtrations in triangulated `K₀`

Let `C` be an essentially small pretriangulated category and `E₀ → E₁ → ⋯ → Eₙ ≅ E` a
Harder–Narasimhan filtration of `E`, with `E₀` a zero object and factors `A₀, …, Aₙ₋₁`. Its steps
sit in distinguished triangles `Eᵢ → Eᵢ₊₁ → Aᵢ → Eᵢ⟦1⟧`, so in the triangulated Grothendieck group
`TauCeti.TriangulatedK0 C` the class of each step `Eᵢ` is the sum of the classes of the factors
`Aⱼ` with `j < i`, and `[E] = [A₀] + ⋯ + [Aₙ₋₁]`. This holds for a filtration with respect to any
family `P : ℝ → ObjectProperty C` of phase slices.

For a slicing `s` of `C`, every object has a Harder–Narasimhan filtration, and every element of
`K₀` is the class of an object. So every element of `K₀` is a finite sum of classes of semistable
objects, the nonzero objects of the slices `s.P φ`, and the same holds in the image of any additive
map `v : K₀ →+ G` with `[AddZeroClass G]`, such as the class map `K₀ →+ Λ` of a pre-stability
condition when `[AddZeroClass Λ]` holds.

## Main results

* `TauCeti.HNFiltration.of_obj_eq_partialSum`: the class of the step `Eᵢ` is the sum of the classes
  of the factors `Aⱼ` with `j < i`.
* `TauCeti.HNFiltration.of_eq_sum_factor`: the class of `E` is the sum of the classes of the
  factors, and `TauCeti.HNFiltration.map_map_of_eq_sum_factor` its image `Z(v[E]) = Σᵢ Z(v[Aᵢ])`
  under additive maps `v : K₀ →+ Λ` and `Z : Λ →+ M`, for any `Λ` with `[AddZero Λ]` (a zero and
  an addition, no laws needed) and any `M` with `[AddCommMonoid M]`.
* `TauCeti.Slicing.mclosure_semistable_eq_top`: the classes of the semistable objects of a slicing
  generate `K₀` as an additive monoid.
* `TauCeti.Slicing.mclosure_image_semistable_eq_mrange`: for an additive map `v : K₀ →+ G` with
  `[AddZeroClass G]`, the images of the classes of the semistable objects generate the image of `v`
  as an additive monoid.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 3.3, the paragraph after Lemma 5.2, and §8 at Proposition 8.1, where the semistable
  objects span `K(D)`.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

namespace HNFiltration

variable {P : ℝ → ObjectProperty C} {E : C}

/-- The class in triangulated `K₀` of the step `Eᵢ` of a Harder–Narasimhan filtration is the sum
of the classes of the factors `Aⱼ` with `j < i`, the `i`-th partial sum of the classes of the
factors. -/
theorem of_obj_eq_partialSum (F : HNFiltration P E) (i : Fin (F.n + 1)) :
    (TriangulatedK0.of (F.obj i) : TriangulatedK0.{w} C) =
      Fin.partialSum (fun j ↦ TriangulatedK0.of (F.factor j)) i := by
  induction i using Fin.induction with
  | zero => simp [F.isZero_obj_zero]
  | succ i ih =>
    obtain ⟨g, h, hT⟩ := F.exists_distTriang i
    rw [Fin.partialSum_succ, ← ih, TriangulatedK0.of_eq_add_of_distTriang hT]

/-- The class in triangulated `K₀` of an object with a Harder–Narasimhan filtration is the sum of
the classes of the factors of the filtration. -/
theorem of_eq_sum_factor (F : HNFiltration P E) :
    (TriangulatedK0.of E : TriangulatedK0.{w} C) = ∑ i, TriangulatedK0.of (F.factor i) := by
  rw [← TriangulatedK0.of_congr F.isoTop, of_obj_eq_partialSum, Fin.partialSum_last]

/-- For additive maps `v : K₀ →+ Λ` and `Z : Λ →+ M`, such as the class map and the central charge
of a pre-stability condition, `Z(v[E])` is the sum of the `Z(v[Aᵢ])` over the factors `Aᵢ` of a
Harder–Narasimhan filtration of `E`. `Λ` needs only `[AddZero Λ]`, a zero and an addition with no
laws, and `M` needs `[AddCommMonoid M]` for the sum. -/
theorem map_map_of_eq_sum_factor {Λ M : Type*} [AddZero Λ] [AddCommMonoid M]
    (F : HNFiltration P E) (Z : Λ →+ M) (v : TriangulatedK0.{w} C →+ Λ) :
    Z (v (TriangulatedK0.of E)) = ∑ i, Z (v (TriangulatedK0.of (F.factor i))) := by
  simpa using congrArg (Z.comp v) F.of_eq_sum_factor

end HNFiltration

namespace Slicing

variable (s : Slicing C)

/-- The classes in triangulated `K₀` of the semistable objects of a slicing, the nonzero objects
of its slices, generate `K₀` as an additive monoid: every element of `K₀` is a finite sum of such
classes (Bridgeland uses this in §8, for Proposition 8.1). -/
theorem mclosure_semistable_eq_top :
    AddSubmonoid.closure {x : TriangulatedK0.{w} C |
      ∃ (φ : ℝ) (A : C), s.P φ A ∧ ¬ IsZero A ∧ TriangulatedK0.of A = x} = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨X, rfl⟩ := TriangulatedK0.of_surjective x
  obtain ⟨F⟩ := s.nonempty_hnFiltration X
  rw [F.of_eq_sum_factor]
  exact AddSubmonoid.sum_mem _ fun i _ ↦ AddSubmonoid.subset_closure
    ⟨F.phase i, F.factor i, F.mem_factor i, F.not_isZero_factor i, rfl⟩

/-- For an additive map `v : K₀ →+ G` out of triangulated `K₀`, with `[AddZeroClass G]`, the images
under `v` of the classes of the semistable objects of a slicing, the nonzero objects of its slices,
generate the image of `v` as an additive monoid: every element of the image is a finite sum of such
images. -/
theorem mclosure_image_semistable_eq_mrange {G : Type*} [AddZeroClass G]
    (v : TriangulatedK0.{w} C →+ G) :
    AddSubmonoid.closure (v '' {x : TriangulatedK0.{w} C |
      ∃ (φ : ℝ) (A : C), s.P φ A ∧ ¬ IsZero A ∧ TriangulatedK0.of A = x}) =
      AddMonoidHom.mrange v := by
  rw [← AddMonoidHom.map_mclosure, s.mclosure_semistable_eq_top, AddMonoidHom.mrange_eq_map]

end Slicing

end TauCeti
