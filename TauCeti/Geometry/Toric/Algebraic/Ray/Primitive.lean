/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Geometry.Convex.Cone.LatticePoints
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
import TauCeti.Geometry.Toric.Algebraic.Cone.Finiteness

/-!
# Primitive generators of toric rays

A rational salient ray in an integral lattice contains a unique primitive lattice vector pointing
along it. This file characterizes that vector as the primitive generator and provides a canonical
choice for each ray of a toric cone.

Primitive generators give canonical integral vectors for the rays of a toric cone. They are the
vectors which enter the definition of a regular cone and, later, its affine monomial coordinates.

## Main declarations

* `TauCeti.Toric.IsPrimitiveGenerator`: a primitive lattice vector on a ray.
* `TauCeti.Toric.IsToricCone.existsUnique_primitiveGenerator`: every ray of a toric cone in an
  integral lattice has a unique primitive generator.
* `TauCeti.Toric.primitiveGenerator`: the resulting canonical lattice vector, with membership,
  nonvanishing, and primitivity lemmas.
* `TauCeti.Toric.IsPrimitiveGenerator.unique`: two primitive generators of the same salient ray in
  an integral lattice are equal.
* `TauCeti.Toric.IsPrimitiveGenerator.latticePoints_eq_multiples`: the lattice points of a salient
  ray are the natural multiples of its primitive generator.
* `TauCeti.Toric.isPrimitiveGenerator_faceEmbedding` and
  `TauCeti.Toric.primitiveGenerator_faceEmbedding`: being a primitive generator of a ray, and the
  canonical primitive generator, do not depend on which cone the ray is viewed as a face of.
* `TauCeti.Toric.IsPrimitiveGenerator.prodInl` and
  `TauCeti.Toric.IsPrimitiveGenerator.prodInr`: primitive generators remain primitive generators
  under the two inclusions into a product cone.

## References

The construction is from §1.2 of W. Fulton, *Introduction to Toric Varieties*, and §1.2 of
D. Cox, J. Little and H. Schenck, *Toric Varieties*.
-/

public section

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- A primitive lattice generator of a ray is a primitive lattice vector pointing along the ray. -/
def IsPrimitiveGenerator (i : N →+ V) {σ : PointedCone ℝ V}
    (ρ : ToricRay σ) (v : N) : Prop :=
  i v ∈ ρ ∧ IsPrimitive v

/-- The characteristic property of a primitive generator. -/
theorem isPrimitiveGenerator_iff {ρ : ToricRay σ} {v : N} :
    IsPrimitiveGenerator i ρ v ↔ i v ∈ ρ ∧ IsPrimitive v :=
  Iff.rfl

namespace IsPrimitiveGenerator

variable {ρ : ToricRay σ} {v : N}

/-- A primitive generator points along its ray. -/
theorem mem (h : IsPrimitiveGenerator i ρ v) : i v ∈ ρ := h.1

/-- A primitive generator is primitive. -/
theorem isPrimitive (h : IsPrimitiveGenerator i ρ v) : IsPrimitive v := h.2

/-- A primitive generator is nonzero. -/
theorem ne_zero (h : IsPrimitiveGenerator i ρ v) : v ≠ 0 := h.isPrimitive.ne_zero

end IsPrimitiveGenerator

/-- Being a primitive generator of a ray mentions only the cone underlying the ray, so it is
unaffected by viewing a ray of a face as a ray of the ambient cone. -/
@[simp]
theorem isPrimitiveGenerator_faceEmbedding {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ)
    (ρ : ToricRay τ) {v : N} :
    IsPrimitiveGenerator i (ToricRay.faceEmbedding hτ ρ) v ↔ IsPrimitiveGenerator i ρ v := by
  simp [isPrimitiveGenerator_iff]

section Prod

variable {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
  {i' : N' →+ V'} {τ : PointedCone ℝ V'}

/-- A primitive generator remains a primitive generator under inclusion from the first factor of
a product cone. -/
theorem IsPrimitiveGenerator.prodInl {ρ : ToricRay σ} {v : N}
    (hρ : IsPrimitiveGenerator i ρ v) (hτ : (τ : ConvexCone ℝ V').Salient) :
    IsPrimitiveGenerator (i.prodMap i') (ToricRay.prodInl hτ ρ) (v, 0) := by
  refine isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩
  · simpa using hρ.mem
  · obtain ⟨f, hf⟩ := isPrimitive_def.1 hρ.isPrimitive
    exact isPrimitive_def.2 ⟨f.comp (LinearMap.fst ℤ N N'), by simpa using hf⟩

/-- A primitive generator remains a primitive generator under inclusion from the second factor of
a product cone. -/
theorem IsPrimitiveGenerator.prodInr {ρ : ToricRay τ} {v : N'}
    (hρ : IsPrimitiveGenerator i' ρ v) (hσ : (σ : ConvexCone ℝ V).Salient) :
    IsPrimitiveGenerator (i.prodMap i') (ToricRay.prodInr hσ ρ) (0, v) := by
  refine isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩
  · simpa using hρ.mem
  · obtain ⟨f, hf⟩ := isPrimitive_def.1 hρ.isPrimitive
    exact isPrimitive_def.2 ⟨f.comp (LinearMap.snd ℤ N N'), by simpa using hf⟩

end Prod

/-- A salient ray in an integral lattice has at most one primitive generator. -/
theorem IsPrimitiveGenerator.unique {ρ : ToricRay σ} {v w : N} (hi : IsIntegralLattice i)
    (hρ : (ρ.toPointedCone : ConvexCone ℝ V).Salient)
    (hv : IsPrimitiveGenerator i ρ v) (hw : IsPrimitiveGenerator i ρ w) : v = w := by
  have hρeq : ρ.toPointedCone = PointedCone.hull ℝ {i v} :=
    ρ.eq_hull_singleton hρ hv.mem (by simpa using hi.injective.ne hv.ne_zero)
  have hwρ : i w ∈ ρ.toPointedCone := hw.mem
  rw [hρeq] at hwρ
  obtain ⟨a, ha, haw⟩ := PointedCone.mem_hull_singleton.mp hwρ
  exact (hi.eq_of_isPrimitive_of_eq_smul hv.isPrimitive hw.isPrimitive ha haw.symm).symm

/-- For an integral lattice, the lattice points of a salient ray are the natural multiples of its
primitive generator. -/
theorem IsPrimitiveGenerator.latticePoints_eq_multiples {ρ : ToricRay σ} {v : N}
    (hv : IsPrimitiveGenerator i ρ v) (hi : IsIntegralLattice i)
    (hρ : (ρ.toPointedCone : ConvexCone ℝ V).Salient) :
    ρ.toPointedCone.latticePoints i = AddSubmonoid.multiples v := by
  rw [ρ.eq_hull_singleton hρ hv.mem (hv.isPrimitive.map_ne_zero hi.injective), ← rayCone_def,
    hi.latticePoints_rayCone hv.isPrimitive]

namespace IsToricCone

/-- Every toric ray in an integral lattice has a unique primitive generator. -/
theorem existsUnique_primitiveGenerator {ρ : ToricRay σ}
    (hρ : IsToricCone i ρ.toPointedCone) (hi : IsIntegralLattice i) :
    ∃! v : N, IsPrimitiveGenerator i ρ v := by
  let _ := hi.free
  obtain ⟨n, hnρ, hn0⟩ := hρ.rational.exists_mem_ne_zero ρ.toPointedCone_ne_bot
  have hn : n ≠ 0 := fun h ↦ hn0 (by simp [h])
  obtain ⟨d, v, hd, hv, hnv⟩ := exists_eq_zsmul_isPrimitive hn
  have hdℝ : (0 : ℝ) < d := by exact_mod_cast hd
  have hvρ : i v ∈ ρ := by
    have hscaled := ρ.toPointedCone.smul_mem (inv_nonneg.mpr hdℝ.le) hnρ
    rw [hnv, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
      inv_smul_smul₀ hdℝ.ne'] at hscaled
    exact hscaled
  have hvgen : IsPrimitiveGenerator i ρ v := ⟨hvρ, hv⟩
  exact ⟨v, hvgen, fun _ hu ↦ (hvgen.unique hi hρ.salient hu).symm⟩

end IsToricCone

/-- The canonical primitive lattice generator of a ray of a toric cone. -/
noncomputable def primitiveGenerator (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) : N :=
  ((hσ.face ρ.val).existsUnique_primitiveGenerator hi).choose

/-- The canonical primitive generator satisfies the defining primitive-generator property. -/
theorem isPrimitiveGenerator_primitiveGenerator (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) (ρ : ToricRay σ) :
    IsPrimitiveGenerator i ρ (primitiveGenerator hi hσ ρ) :=
  ((hσ.face ρ.val).existsUnique_primitiveGenerator hi).choose_spec.1

/-- The image of the primitive generator lies on its ray. -/
@[simp]
theorem primitiveGenerator_mem (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) : i (primitiveGenerator hi hσ ρ) ∈ ρ :=
  (isPrimitiveGenerator_primitiveGenerator hi hσ ρ).mem

/-- The primitive generator is primitive. -/
@[simp]
theorem primitiveGenerator_isPrimitive (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) : IsPrimitive (primitiveGenerator hi hσ ρ) :=
  (isPrimitiveGenerator_primitiveGenerator hi hσ ρ).isPrimitive

/-- The primitive generator is nonzero. -/
@[simp]
theorem primitiveGenerator_ne_zero (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) : primitiveGenerator hi hσ ρ ≠ 0 :=
  (isPrimitiveGenerator_primitiveGenerator hi hσ ρ).ne_zero

/-- Every primitive generator of a ray is its canonical primitive generator. -/
theorem IsPrimitiveGenerator.eq_primitiveGenerator {v : N} (hv : IsPrimitiveGenerator i ρ v)
    (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    v = primitiveGenerator hi hσ ρ :=
  ((hσ.face ρ.val).existsUnique_primitiveGenerator hi).choose_spec.2 v hv

/-- The canonical generator of a ray spanned by a primitive lattice vector `v` is `v`. -/
@[simp]
theorem primitiveGenerator_rayConeRay (hi : IsIntegralLattice i) {v : N}
    (hσ : IsToricCone i (rayCone i v)) {hiv : i v ≠ 0} (hv : IsPrimitive v) :
    primitiveGenerator hi hσ (rayConeRay hiv) = v := by
  have h : IsPrimitiveGenerator i (rayConeRay hiv) v :=
    isPrimitiveGenerator_iff.mpr ⟨(mem_rayConeRay hiv).mpr (mem_rayCone_self i v), hv⟩
  exact (h.eq_primitiveGenerator hi hσ).symm

/-- A lattice vector is a primitive generator of a ray exactly when it is the canonical one. -/
@[simp]
theorem isPrimitiveGenerator_iff_eq_primitiveGenerator {v : N} (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) (ρ : ToricRay σ) :
    IsPrimitiveGenerator i ρ v ↔ v = primitiveGenerator hi hσ ρ :=
  ⟨fun hv ↦ hv.eq_primitiveGenerator hi hσ,
    fun hv ↦ hv ▸ isPrimitiveGenerator_primitiveGenerator hi hσ ρ⟩

/-- The canonical primitive generator of a ray of a face `τ` of a toric cone `σ` is its canonical
primitive generator as a ray of `σ`. -/
@[simp]
theorem primitiveGenerator_faceEmbedding (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ) (ρ : ToricRay τ) :
    primitiveGenerator hi hσ (ToricRay.faceEmbedding hτ ρ) =
      primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ :=
  (((isPrimitiveGenerator_faceEmbedding hτ ρ).2
    (isPrimitiveGenerator_primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).eq_primitiveGenerator
      hi hσ).symm

end TauCeti.Toric
