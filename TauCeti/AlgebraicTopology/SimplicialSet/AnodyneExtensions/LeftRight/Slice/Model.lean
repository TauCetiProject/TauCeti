/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model

/-!
# The distinguished vertex of the slice model

The contraction of the slice cone model exhibits its distinguished vertex as a
right anodyne subobject for every simplicial set.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {S : SSet.{u}}

/-- The contraction of the slice fixes its distinguished vertex, making its inclusion
right anodyne. -/
theorem rightAnodyneExtensions_const_sliceModelVertex (s : S _⦋0⦌) :
    rightAnodyneExtensions (const (sliceModelVertex s) : Δ[0] ⟶ (sliceModel S s : SSet)) := by
  let i : Δ[0] ⟶ (sliceModel S s : SSet) := const (sliceModelVertex s)
  let r := stdSimplex.isTerminalObj₀.from (sliceModel S s : SSet)
  have hi : i ▷ Δ[1] ≫ sliceModelContraction s = fst _ _ ≫ i := by
    have e : i ▷ Δ[1] = lift (const (sliceModelVertex s)) (snd Δ[0] Δ[1]) := by
      ext : 1 <;> simp [i]
    rw [e, lift_const_sliceModelVertex_sliceModelContraction, comp_const]
  have : Mono i := mono_of_mono_fac (stdSimplex.isTerminalObj₀.hom_ext (i ≫ r) (𝟙 _))
  exact rightAnodyneExtensions.of_homotopy (i := i) (sliceModelContraction s)
    (ι₀_sliceModelContraction s) r (by simp only [ι₁_sliceModelContraction, i, comp_const])
    (fst _ _) hi

end SSet
