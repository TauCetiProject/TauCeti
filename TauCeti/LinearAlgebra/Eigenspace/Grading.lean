/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.LinearAlgebra.Eigenspace.AlgHom
public import TauCeti.LinearAlgebra.Eigenspace.Decomposition

/-!
# The grading of an algebra by the generalized eigenvalues of an endomorphism

Let `f` be a locally finite endomorphism of an algebra `A` over an algebraically closed field `K`.
Then `A` is the direct sum of the generalized eigenspaces `A(a)` of `f`, and `A(a) A(b) ⊆ A(a b)`.
So `A` is graded by the generalized eigenvalues. Neither finite dimension of `A` nor semisimplicity
of `f` is needed.

The index of the grading is a monoid `Γ`, written additively, with an injective homomorphism
`χ : Γ → K` to the multiplicative monoid of `K` whose image contains all eigenvalues of `f`. For
injective `f` one can take `Γ = Kˣ`. A smaller `Γ` is useful for weights: a homomorphism `v : Γ → ℤ`
that is only defined on `Γ`, such as the weight of Weil numbers, gives the weight grading of `A`,
which is `TauCeti.coarsenGrading (f.eigenvalueGrading χ) v` of the module
`TauCeti.RingTheory.GradedAlgebra.Coarsen`. It is a graded algebra by the instance of that module.

## Main definitions

* `AlgHom.eigenvalueGrading f χ`: the family of the generalized eigenspaces of `f` for the
  scalars `χ γ`.
* `AlgHom.gradedAlgebraEigenvalueGrading`: the structure of a graded algebra on this family, if the
  generalized eigenspaces of `f` span `A` and `χ` is injective with image containing all
  eigenvalues of `f`.
* `AlgHom.eigenvalueGradingUnits f`: the family of the generalized eigenspaces of `f` for all units
  of `K`.
* `AlgHom.gradedAlgebraEigenvalueGradingUnits`: the structure of a graded algebra on this family,
  for an injective locally finite `f` over an algebraically closed field.

## Main results

* `AlgHom.mapsTo_eigenvalueGrading_of_commute`: a linear map that commutes with `f` preserves each
  degree.
* `AlgHom.isInternal_eigenvalueGrading`: the direct sum decomposition, under the hypotheses of
  `AlgHom.gradedAlgebraEigenvalueGrading`.

## References

* P. Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS 52 (1980), (5.3.1).
-/

public section

open Module

namespace AlgHom

section CommRing

variable {K A Γ : Type*} [CommRing K] [Ring A] [Algebra K A] [AddMonoid Γ]

/-- **The family of generalized eigenspaces** of an algebra endomorphism `f` for the scalars
`χ γ`, where `χ` is a homomorphism from `Γ` to the multiplicative monoid of `K`. -/
def eigenvalueGrading (f : A →ₐ[K] A) (χ : Multiplicative Γ →* K) (γ : Γ) : Submodule K A :=
  Module.End.maxGenEigenspace f.toLinearMap (χ (.ofAdd γ))

variable (f : A →ₐ[K] A) (χ : Multiplicative Γ →* K)

/-- The part of degree `γ` is the generalized eigenspace for the scalar `χ γ`. -/
theorem eigenvalueGrading_apply (γ : Γ) :
    f.eigenvalueGrading χ γ = Module.End.maxGenEigenspace f.toLinearMap (χ (.ofAdd γ)) :=
  (rfl)

/-- An element has degree `γ` if and only if it is killed by a power of `f - χ γ`. -/
@[simp]
theorem mem_eigenvalueGrading_iff {γ : Γ} {x : A} :
    x ∈ f.eigenvalueGrading χ γ ↔
      ∃ n : ℕ, ((f.toLinearMap - χ (.ofAdd γ) • (1 : Module.End K A)) ^ n) x = 0 :=
  Module.End.mem_maxGenEigenspace _ _ _

/-- A linear endomorphism `g` that commutes with `f` preserves each degree. -/
theorem mapsTo_eigenvalueGrading_of_commute {g : Module.End K A} (h : Commute f.toLinearMap g)
    (γ : Γ) : Set.MapsTo g (f.eigenvalueGrading χ γ) (f.eigenvalueGrading χ γ) := by
  rw [eigenvalueGrading_apply]
  exact Module.End.mapsTo_maxGenEigenspace_of_comm h _

variable {f χ} in
/-- The endomorphism `f` preserves each degree. -/
theorem apply_mem_eigenvalueGrading {γ : Γ} {x : A} (hx : x ∈ f.eigenvalueGrading χ γ) :
    f x ∈ f.eigenvalueGrading χ γ :=
  f.mapsTo_eigenvalueGrading_of_commute χ (Commute.refl _) γ hx

/-- The generalized eigenspaces form a graded monoid: `1` has degree `0`, and the product of
elements of degrees `a` and `b` has degree `a + b`. This needs no hypothesis on `f` or `χ`. -/
instance : SetLike.GradedMonoid (f.eigenvalueGrading χ) where
  one_mem := Module.End.eigenspace_le_maxGenEigenspace <| by
    rw [Module.End.mem_eigenspace_iff, toLinearMap_apply, map_one, ofAdd_zero, map_one, one_smul]
  mul_mem a b x y hx hy := by
    rw [eigenvalueGrading_apply, ofAdd_add, map_mul]
    exact f.mul_mem_maxGenEigenspace hx hy

variable {f χ}

/-- If the generalized eigenspaces of `f` span `A`, and `χ` is injective with image containing all
eigenvalues of `f`, then `A` is the direct sum of the submodules `f.eigenvalueGrading χ γ`. -/
theorem isInternal_eigenvalueGrading [IsDomain K] [IsTorsionFree K A] [DecidableEq Γ]
    (hχ : Function.Injective χ) (hf : ⨆ μ, Module.End.maxGenEigenspace f.toLinearMap μ = ⊤)
    (h : ∀ μ, Module.End.HasEigenvalue f.toLinearMap μ → μ ∈ Set.range χ) :
    DirectSum.IsInternal (f.eigenvalueGrading χ) := by
  rw [funext (f.eigenvalueGrading_apply χ)]
  refine Module.End.isInternal_maxGenEigenspace_comp (hχ.comp Multiplicative.ofAdd.injective) hf
    fun μ hμ ↦ ?_
  obtain ⟨γ, rfl⟩ := h μ hμ
  exact ⟨γ.toAdd, by simp⟩

/-- **The grading of an algebra by generalized eigenvalues.** If the generalized eigenspaces of `f`
span `A`, and `χ` is injective with image containing all eigenvalues of `f`, then the family
`f.eigenvalueGrading χ` makes `A` a graded algebra. -/
-- An abbreviation, because it is used as a local instance and its data must unfold in instances.
noncomputable abbrev gradedAlgebraEigenvalueGrading [IsDomain K] [IsTorsionFree K A]
    [DecidableEq Γ] (hχ : Function.Injective χ)
    (hf : ⨆ μ, Module.End.maxGenEigenspace f.toLinearMap μ = ⊤)
    (h : ∀ μ, Module.End.HasEigenvalue f.toLinearMap μ → μ ∈ Set.range χ) :
    GradedAlgebra (f.eigenvalueGrading χ) :=
  (isInternal_eigenvalueGrading hχ hf h).gradedAlgebra

variable (f) in
/-- The family of the generalized eigenspaces of an algebra endomorphism `f` for all units of `K`.
It is `f.eigenvalueGrading χ` for the inclusion `χ` of `Kˣ` into `K`. It is an abbreviation, so the
instance and the lemmas for `eigenvalueGrading` apply to it. -/
abbrev eigenvalueGradingUnits : Additive Kˣ → Submodule K A :=
  f.eigenvalueGrading ((Units.coeHom K).comp (MulEquiv.multiplicativeAdditive Kˣ).toMonoidHom)

variable (f) in
/-- The part of degree `γ` is the generalized eigenspace for the unit `γ`. -/
@[simp]
theorem eigenvalueGradingUnits_apply (γ : Additive Kˣ) :
    f.eigenvalueGradingUnits γ = Module.End.maxGenEigenspace f.toLinearMap (γ.toMul : K) :=
  f.eigenvalueGrading_apply _ γ

end CommRing

variable {K A : Type*} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A] {f : A →ₐ[K] A}

/-- **The grading by `Kˣ`** of an algebra over an algebraically closed field: if `f` is injective
and locally finite, then the family `f.eigenvalueGradingUnits` makes `A` a graded algebra. -/
-- An abbreviation for the same reason as `gradedAlgebraEigenvalueGrading`.
noncomputable abbrev gradedAlgebraEigenvalueGradingUnits [DecidableEq (Additive Kˣ)]
    (hf : Function.Injective f) (hlf : LinearMap.IsLocallyFinite f.toLinearMap) :
    GradedAlgebra f.eigenvalueGradingUnits :=
  gradedAlgebraEigenvalueGrading
    (Units.val_injective.comp (MulEquiv.multiplicativeAdditive Kˣ).injective)
    hlf.iSup_maxGenEigenspace_eq_top fun μ hμ ↦ by
      have hμ0 : μ ≠ 0 := by
        rintro rfl
        exact Module.End.maxGenEigenspace_ne_bot_iff.2 hμ
          (Module.End.maxGenEigenspace_zero_eq_bot_of_injective
            (F := f.toLinearMap) hf)
      exact ⟨.ofAdd (.ofMul (Units.mk0 μ hμ0)), rfl⟩

end AlgHom
