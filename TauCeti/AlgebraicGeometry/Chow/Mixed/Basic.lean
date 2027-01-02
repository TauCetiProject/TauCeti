/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.Degeneracy
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.Order.Fin.Induction

/-!
# Face-admissible cycles on products of a cube and a simplex

Let `X` be a scheme. A cycle on the product `X × □ⁿ × Δᵐ` of the algebraic `n`-cube and the
algebraic `m`-simplex over `X` is face-admissible if its components meet all products of a face of
the cube and a face of the simplex in the expected dimension. These cycles interpolate between the
cubical and the simplicial cycles whose complexes define higher Chow groups.

As a model of the product we use the `n`-cube over the `m`-simplex over `X`, that is
`𝔸(ULift (Fin n); 𝔸(ULift (Fin m); X))`. Thus the faces and projections of the cube are those of
`AlgebraicGeometry.AffineSpace.cubeFace` and `AlgebraicGeometry.AffineSpace.cubeForget` over the
base `𝔸(ULift (Fin m); X)`, and a map `φ` of vertices of simplices acts through the map of cubes
`AffineSpace.map _ (simplexMap X φ)` induced by the map of bases.

A support is admissible if its inverse image in the `n`-cube over every face of the simplex is an
admissible support for cubical cycles (`Chow.IsAdmissibleMixedSupport`). The mixed cycles are the
cubical cycles over the `m`-simplex whose components satisfy this condition; they form a subgroup
`Chow.mixedCycles X j n m` of `Chow.cubicalCycles`. In dimension grading `j` their components have
dimension `j + m + n`.

## Main declarations

* `Chow.IsAdmissibleMixedSupport`: the condition on supports. It is preserved by inverse images
  under the faces of the cube (`Chow.IsAdmissibleMixedSupport.preimage_cubeFace`) and, over a
  locally Noetherian base, under the projections of the cube
  (`Chow.IsAdmissibleMixedSupport.preimage_cubeForget`) and under the maps of simplices induced by
  order-preserving maps of vertices (`Chow.IsAdmissibleMixedSupport.preimage_simplexMap`).
* `Chow.mixedCycles`: the group of mixed cycles.
* `Chow.notMem_range_map_simplexMap_succAbove_of_mem_support_mixedCycles`: no component of a mixed
  cycle lies over a proper face of the simplex.
* `Chow.mixedCyclesCodRestrict`: additive maps to the mixed cycles from maps to algebraic cycles.
* `Chow.mixedCycles_zero_right`: on the `0`-simplex every cubical cycle is a mixed cycle.

## References

* J. I. Burgos Gil, E. Feliu and Y. Takeda,
  [*On Goncharov's regulator and higher arithmetic Chow groups*](https://arxiv.org/abs/0909.5296),
  §6.4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} {j : ℤ} {l m n : ℕ}

/-- A subset of the product of the `n`-cube and the `m`-simplex over `X` is admissible in dimension
grading `j` if its intersection with the product of a face of the cube of dimension `r` and a face
of the simplex of dimension `l` always has dimension at most `j + l + r`. That is, its inverse image
in the `n`-cube over every face of the simplex is an admissible support for cubical cycles. -/
def IsAdmissibleMixedSupport (X : Scheme.{u}) (j : ℤ) (n m : ℕ)
    (Z : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))) : Prop :=
  ∀ ⦃l : ℕ⦄ (φ : Fin (l + 1) ↪o Fin (m + 1)),
    IsAdmissibleCubeSupport 𝔸(ULift.{u} (Fin l); X) (j + l) n
      (AffineSpace.map _ (simplexMap X φ) ⁻¹' Z)

/-- Mixed admissibility is admissibility on the cubes over all faces of the simplex. -/
lemma isAdmissibleMixedSupport_iff {Z : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))} :
    IsAdmissibleMixedSupport X j n m Z ↔ ∀ ⦃l : ℕ⦄ (φ : Fin (l + 1) ↪o Fin (m + 1)),
      IsAdmissibleCubeSupport 𝔸(ULift.{u} (Fin l); X) (j + l) n
        (AffineSpace.map _ (simplexMap X φ) ⁻¹' Z) :=
  Iff.rfl

namespace IsAdmissibleMixedSupport

/-- A subset of an admissible support is admissible. -/
lemma mono {Z W : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))}
    (hW : IsAdmissibleMixedSupport X j n m W) (h : Z ⊆ W) : IsAdmissibleMixedSupport X j n m Z :=
  fun _ φ ↦ (hW φ).mono (Set.preimage_mono h)

/-- An admissible support on the product of a cube and a simplex is an admissible support on the
cube over the simplex. -/
lemma isAdmissibleCubeSupport {Z : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))}
    (hZ : IsAdmissibleMixedSupport X j n m Z) :
    IsAdmissibleCubeSupport 𝔸(ULift.{u} (Fin m); X) (j + m) n Z := by
  simpa [Set.preimage_id'] using hZ (RelEmbedding.refl _)

/-- Over a locally Noetherian scheme, the inverse image of an admissible support in the cube over
any simplex mapping to the given one by an order-preserving map of vertices is an admissible support
for cubical cycles. -/
lemma isAdmissibleCubeSupport_preimage [IsLocallyNoetherian X]
    {Z : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))}
    (hZ : IsAdmissibleMixedSupport X j n m Z) (φ : Fin (l + 1) →o Fin (m + 1)) :
    IsAdmissibleCubeSupport 𝔸(ULift.{u} (Fin l); X) (j + l) n
      (AffineSpace.map _ (simplexMap X φ) ⁻¹' Z) := by
  induction φ using Fin.orderHom_induction with
  | orderEmbedding φ => exact hZ φ
  | comp_predAbove i θ ih =>
    -- The fibres of the codegeneracy have dimension one.
    have h := ih.preimage_of_relativeDimensionLE (cubeForget X i) 1
    rw [add_assoc, ← Nat.cast_add] at h
    rwa [OrderHom.comp_coe, funext (Fin.predAboveOrderHom_coe i), preimage_map_simplexMap_comp,
      simplexMap_predAbove]

/-- Over a locally Noetherian scheme, inverse images under the maps induced by order-preserving maps
of the vertices of simplices preserve admissibility, in the same dimension grading. -/
lemma preimage_simplexMap [IsLocallyNoetherian X]
    {Z : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))}
    (hZ : IsAdmissibleMixedSupport X j n m Z) (φ : Fin (l + 1) →o Fin (m + 1)) :
    IsAdmissibleMixedSupport X j n l (AffineSpace.map _ (simplexMap X φ) ⁻¹' Z) := fun _ ψ ↦ by
  rw [← preimage_map_simplexMap_comp]
  exact hZ.isAdmissibleCubeSupport_preimage (φ.comp ψ.toOrderHom)

/-- The intersection of an admissible support with a face of the cube is admissible. -/
lemma preimage_cubeFace {Z : Set 𝔸(ULift.{u} (Fin (n + 1)); 𝔸(ULift.{u} (Fin m); X))}
    (hZ : IsAdmissibleMixedSupport X j (n + 1) m Z) (i : Fin (n + 1)) (ε : Bool) :
    IsAdmissibleMixedSupport X j n m (cubeFace _ i (if ε then 1 else 0) ⁻¹' Z) := fun l φ ↦ by
  have h := (isAdmissibleCubeSupport_succ_iff.mp (hZ φ)).2 i ε
  have w := map_cubeFace (n := n) i (if ε then 1 else 0) (simplexMap X φ)
  rw [MonoidWithZeroHom.map_ite_one_zero] at w
  rwa [Scheme.Hom.preimage_preimage_eq_of_comp_eq w]

/-- Over a locally Noetherian scheme, inverse images under the coordinate projections of the cube
preserve admissibility. -/
lemma preimage_cubeForget [IsLocallyNoetherian X]
    {Z : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))}
    (hZ : IsAdmissibleMixedSupport X j n m Z) (i : Fin (n + 1)) :
    IsAdmissibleMixedSupport X j (n + 1) m (cubeForget _ i ⁻¹' Z) := fun _ φ ↦ by
  rw [Scheme.Hom.preimage_preimage_eq_of_comp_eq (map_cubeForget i (simplexMap X φ))]
  exact (hZ φ).preimage_cubeForget i

end IsAdmissibleMixedSupport

/-- The empty subset is admissible in every dimension grading. -/
@[simp]
lemma isAdmissibleMixedSupport_empty (X : Scheme.{u}) (j : ℤ) (n m : ℕ) :
    IsAdmissibleMixedSupport X j n m ∅ :=
  fun _ _ ↦ isAdmissibleCubeSupport_empty _ _ _

/-- A union is admissible exactly when both subsets are. -/
@[simp]
lemma isAdmissibleMixedSupport_union {Z W : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))} :
    IsAdmissibleMixedSupport X j n m (Z ∪ W) ↔
      IsAdmissibleMixedSupport X j n m Z ∧ IsAdmissibleMixedSupport X j n m W := by
  simp only [isAdmissibleMixedSupport_iff, Set.preimage_union, isAdmissibleCubeSupport_union,
    forall_and]

/-- Over the `0`-simplex, mixed admissibility is admissibility on the cube. -/
lemma isAdmissibleMixedSupport_zero_right_iff
    {Z : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin 0); X))} :
    IsAdmissibleMixedSupport X j n 0 Z ↔
      IsAdmissibleCubeSupport 𝔸(ULift.{u} (Fin 0); X) (j + (0 : ℕ)) n Z := by
  refine ⟨fun h ↦ h.isAdmissibleCubeSupport, fun h l φ ↦ ?_⟩
  obtain rfl : l = 0 := by simpa using Fintype.card_le_of_embedding φ.toEmbedding
  have hφ : ⇑φ = id := Subsingleton.elim (α := Fin 1 → Fin 1) _ _
  simpa [hφ] using h

/-- In cube degree `0`, the inverse image of a support on the simplex is admissible exactly when the
support is admissible for simplicial cycles. -/
lemma isAdmissibleMixedSupport_preimage_over_iff {Z : Set 𝔸(ULift.{u} (Fin m); X)} :
    IsAdmissibleMixedSupport X j 0 m
      ((𝔸(ULift.{u} (Fin 0); 𝔸(ULift.{u} (Fin m); X)) ↘ 𝔸(ULift.{u} (Fin m); X)) ⁻¹' Z) ↔
        IsAdmissibleSimplexSupport X j m Z := by
  rw [isAdmissibleMixedSupport_iff, isAdmissibleSimplexSupport_iff]
  refine forall₂_congr fun l φ ↦ ?_
  rw [isAdmissibleCubeSupport_zero_iff,
    Scheme.Hom.preimage_preimage_eq_of_comp_eq (AffineSpace.map_over _),
    (𝔸(ULift.{u} (Fin 0); 𝔸(ULift.{u} (Fin l); X)) ↘ 𝔸(ULift.{u} (Fin l); X)).surjective.forall]
  simp only [Set.mem_preimage, Scheme.Hom.height_apply_eq_height]

/-- The group of **mixed cycles** in dimension grading `j`, cube degree `n` and simplex degree `m`:
the cubical cycles over the `m`-simplex whose components meet every product of a face of the cube
and a face of the simplex in the expected dimension. -/
def mixedCycles (X : Scheme.{u}) (j : ℤ) (n m : ℕ) :
    Submodule ℤ (cubicalCycles 𝔸(ULift.{u} (Fin m); X) (j + m) n) :=
  AddSubgroup.toIntSubmodule <| (Function.locallyFinsuppWithin.supported ℤ Set.univ
    {v | IsAdmissibleMixedSupport X j n m (closure {v})}).comap (AddSubgroup.subtype _)

/-- A cubical cycle over the simplex is a mixed cycle exactly when the closures of its points are
admissible. -/
@[simp]
lemma mem_mixedCycles_iff {α : cubicalCycles 𝔸(ULift.{u} (Fin m); X) (j + m) n} :
    α ∈ mixedCycles X j n m ↔ ∀ v ∈ (α : AlgebraicCycle _ ℤ).support,
      IsAdmissibleMixedSupport X j n m (closure {v}) :=
  Iff.rfl

/-- A cubical cycle over the simplex with a single coefficient is a mixed cycle exactly when its
coefficient vanishes or the closure of its generic point is admissible. -/
lemma single_mem_mixedCycles_iff
    [DecidableEq 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))]
    {x : 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))} {r : ℤ}
    (h : Function.locallyFinsuppWithin.single x r ∈ cubicalCycles _ (j + m) n) :
    (⟨_, h⟩ : cubicalCycles _ (j + m) n) ∈ mixedCycles X j n m ↔
      r = 0 ∨ IsAdmissibleMixedSupport X j n m (closure {x}) :=
  mem_mixedCycles_iff.trans <| (Function.locallyFinsuppWithin.mem_supported
    (s := {v | IsAdmissibleMixedSupport X j n m (closure {v})})).symm.trans
      Function.locallyFinsuppWithin.single_mem_supported_iff

/-- The components of a mixed cycle have dimension `j + m + n`, and their closures are
admissible. -/
lemma mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles (α : mixedCycles X j n m)
    {v : 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))}
    (hv : v ∈ (α.val : AlgebraicCycle _ ℤ).support) :
    v ∈ pointsOfDimension _ (j + m + n) ∧ IsAdmissibleMixedSupport X j n m (closure {v}) :=
  ⟨mem_cyclesOfDimension_iff.mp (cubicalCycles_le_cyclesOfDimension α.val.property) hv,
    mem_mixedCycles_iff.mp α.property v hv⟩

/-- No component of a mixed cycle lies over a proper face of the simplex. -/
lemma notMem_range_map_simplexMap_succAbove_of_mem_support_mixedCycles
    (α : mixedCycles X j n (m + 1)) {v : 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin (m + 1)); X))}
    (hv : v ∈ (α.val : AlgebraicCycle _ ℤ).support) (i : Fin (m + 2)) :
    v ∉ Set.range (AffineSpace.map _ (simplexMap X i.succAbove)) := by
  rintro ⟨w, rfl⟩
  obtain ⟨hd, hadm⟩ := mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles α hv
  obtain ⟨b, hb, hj⟩ := (isAdmissibleMixedSupport_iff.mp hadm i.succAboveOrderEmb).exists_height_le
    (y := w) (by simpa using subset_closure rfl)
  obtain ⟨d, hd, hdj⟩ := mem_pointsOfDimension.mp hd
  rw [Scheme.Hom.height_apply_eq_height] at hd
  rw [hd] at hb
  norm_cast at hb
  push_cast at hdj
  omega

/-- Two mixed cycles agree if the underlying algebraic cycles do. -/
@[ext]
lemma mixedCycles_ext {α β : mixedCycles X j n m}
    (h : α.val.val = β.val.val) : α = β :=
  Subtype.ext (Subtype.ext h)

/-- An additive map to the algebraic cycles whose values have components of dimension `j + m + n`
with admissible closures, as a map to the mixed cycles. -/
def mixedCyclesCodRestrict {A : Type*} [AddZeroClass A]
    (F : A →+ AlgebraicCycle 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X)) ℤ)
    (hF : ∀ a, ∀ v ∈ (F a).support,
      v ∈ pointsOfDimension _ (j + m + n) ∧ IsAdmissibleMixedSupport X j n m (closure {v})) :
    A →+ mixedCycles X j n m :=
  (F.codRestrict (cubicalCycles _ (j + m) n) fun a ↦ mem_cubicalCycles_iff.mpr fun v hv ↦
    mem_admissibleCubePoints_iff.mpr
      ⟨(hF a v hv).1, (hF a v hv).2.isAdmissibleCubeSupport⟩).codRestrict (mixedCycles X j n m)
        fun a ↦ mem_mixedCycles_iff.mpr fun v hv ↦ (hF a v hv).2

/-- The underlying algebraic cycle is unchanged. -/
@[simp]
lemma coe_mixedCyclesCodRestrict_apply {A : Type*} [AddZeroClass A]
    (F : A →+ AlgebraicCycle 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X)) ℤ)
    (hF : ∀ a, ∀ v ∈ (F a).support,
      v ∈ pointsOfDimension _ (j + m + n) ∧ IsAdmissibleMixedSupport X j n m (closure {v}))
    (a : A) : ((mixedCyclesCodRestrict F hF a).val : AlgebraicCycle _ ℤ) = F a :=
  (rfl)

/-- Over the `0`-simplex, every cubical cycle is a mixed cycle. -/
@[simp]
lemma mixedCycles_zero_right (X : Scheme.{u}) (j : ℤ) (n : ℕ) : mixedCycles X j n 0 = ⊤ :=
  eq_top_iff.mpr fun α _ ↦ mem_mixedCycles_iff.mpr fun _ hv ↦
    isAdmissibleMixedSupport_zero_right_iff.mpr
      (mem_admissibleCubePoints_iff.mp (mem_cubicalCycles_iff.mp α.property hv)).2

end TauCeti.AlgebraicGeometry.Chow
