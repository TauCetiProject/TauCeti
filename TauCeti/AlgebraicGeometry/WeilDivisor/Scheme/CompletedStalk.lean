/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Germ
public import TauCeti.FieldTheory.FunctionField.Divisor.LatticeFamily
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Lattice

/-!
# Completed stalks of the sheaf of a divisor

Let `X` be a separated Noetherian integral scheme over a field `k`, of dimension at most one, whose
codimension-one local rings are discrete valuation rings, and whose structure morphism satisfies the
existence part of the valuative criterion; a regular proper curve is the motivating case. Its
codimension-one points are the places of `k(X)`.

For a Weil divisor `D` the sheaf `𝒪_X(D)` is a subsheaf of the rational functions, so its stalk at a
codimension-one point `x` consists of the rational functions of its sections near `x`. These are
the functions `f` with `f = 0` or `ord_x f ≥ -D(x)`, a step of the order filtration of the place of
`x`. The submodule they generate in the completion of `k(X)` at `x`, over the completed local ring,
is therefore the lattice at `x` of the lattice family of `D`.

## Main declarations

* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.exists_mem_sections_iff_mem_filtration`: the
  rational functions of the sections of `𝒪_X(D)` near `x` are those that are zero or of order at
  least `-D(x)`.
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.span_completionEmbedding_image_sections`: they
  generate the lattice `Λ_x(D)` of `TauCeti.LatticeFamily.ofDivisor` in the completion.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 6.
-/

public section

open Order _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [X.Over (Spec (.of k))]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

/-- **The stalk of `𝒪_X(D)` at a codimension-one point**, inside the function field: a rational
function is a section of `𝒪_X(D)` on some neighbourhood of `x` exactly when it is zero or has order
at least `-D(x)` at `x`. -/
theorem exists_mem_sections_iff_mem_filtration (D : SchemeWeilDivisor X)
    (x : CodimensionOnePoint X) (f : X.functionField) :
    (∃ (U : X.Opens) (_ : Nonempty U), (x : X) ∈ U ∧
        ∃ s ∈ sections D U, Scheme.rationalFunctionsEquiv U s = f) ↔
      f ∈ (X.toPlace (k := k) (x : X)).filtration (-WeilDivisor.coeff D x) := by
  have key : f ∈ (X.toPlace (k := k) (x : X)).filtration (-WeilDivisor.coeff D x) ↔
      f = 0 ∨ -WeilDivisor.coeff D x ≤ X.ord f x := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp only [zero_mem, true_or]
    · rw [Place.mem_filtration_iff_le_ord _ hf, CodimensionOnePoint.toPlace_ord, or_iff_right hf]
  rw [key]
  constructor
  · rintro ⟨U, _, hxU, s, hs, rfl⟩
    exact mem_sections.mp hs x hxU
  · intro hf
    have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
    obtain ⟨U, i, hxU, hU⟩ := (exists_map_mem_sections_iff_codimensionOne D x (V := ⊤) trivial
      ((Scheme.rationalFunctionsEquiv ⊤).symm f)).mpr (by rwa [LinearEquiv.apply_symm_apply])
    have : Nonempty U := ⟨⟨x, hxU⟩⟩
    exact ⟨U, this, hxU, _, hU, by
      rw [Scheme.rationalFunctionsEquiv_map, LinearEquiv.apply_symm_apply]⟩

/-- **The completed stalk of `𝒪_X(D)` is the lattice of `D`**: in the completion of `k(X)` at the
place of a codimension-one point `x`, the sections of `𝒪_X(D)` near `x` generate, over the completed
valuation ring, the lattice at `x` of the lattice family of `D`. -/
theorem span_completionEmbedding_image_sections [X.IsSeparated]
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k))) (hdim : ∀ x : X, coheight x ≤ 1)
    (D : SchemeWeilDivisor X) (x : CodimensionOnePoint X) :
    Submodule.span (X.toPlace (k := k) (x : X)).completionPlace.integers
        ((X.toPlace (k := k) (x : X)).completionEmbedding ''
          {f | ∃ (U : X.Opens) (_ : Nonempty U), (x : X) ∈ U ∧
            ∃ s ∈ sections D U, Scheme.rationalFunctionsEquiv U s = f}) =
      LatticeFamily.ofDivisor (equivFunctionFieldDivisor hex hdim D)
        (X.toPlace (k := k) (x : X)) := by
  have hset : {f | ∃ (U : X.Opens) (_ : Nonempty U), (x : X) ∈ U ∧
      ∃ s ∈ sections D U, Scheme.rationalFunctionsEquiv U s = f} =
        ((X.toPlace (k := k) (x : X)).filtration (-WeilDivisor.coeff D x) :
          Set X.functionField) :=
    Set.ext (exists_mem_sections_iff_mem_filtration D x)
  rw [hset, Place.span_completionEmbedding_image_filtration, LatticeFamily.ofDivisor_apply,
    coeff_equivFunctionFieldDivisor_toPlace]

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor
