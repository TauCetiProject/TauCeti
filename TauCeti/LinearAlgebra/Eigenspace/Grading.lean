/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.LinearAlgebra.Eigenspace.AlgHom
public import TauCeti.LinearAlgebra.LinearMap.LocallyFinite
public import TauCeti.RingTheory.GradedAlgebra.Coarsen
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Eigenspace.Decomposition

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
which is `TauCeti.coarsenGrading (f.eigenvalueGrading χ) v`. It is a graded algebra by the instance
for coarsened gradings.

## Main definitions

* `AlgHom.eigenvalueGrading f χ`: the family of the generalized eigenspaces of `f` for the
  scalars `χ γ`.
* `AlgHom.gradedAlgebraEigenvalueGrading`: the structure of a graded algebra on this family.
* `AlgHom.gradedAlgebraUnits`: the grading by `Kˣ` for an injective endomorphism.

## Main results

* `Module.End.iSup_maxGenEigenspace_eq_top_of_isLocallyFinite`: the generalized eigenspaces of a
  locally finite endomorphism span.
* `AlgHom.isInternal_eigenvalueGrading`: the direct sum decomposition.

## References

* P. Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS 52 (1980), (5.3.1).
-/

public section

open Module

/-- Over an algebraically closed field, the generalized eigenspaces of a locally finite
endomorphism span the space. -/
theorem Module.End.iSup_maxGenEigenspace_eq_top_of_isLocallyFinite {K V : Type*} [Field K]
    [IsAlgClosed K] [AddCommGroup V] [Module K V] {f : End K V}
    (hf : LinearMap.IsLocallyFinite f) : ⨆ μ, f.maxGenEigenspace μ = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨W, hW, hWf, hv⟩ := LinearMap.isLocallyFinite_iff.1 hf v
  have : Module.Finite K W := Module.Finite.iff_fg.2 hW
  have h : (⟨v, hv⟩ : W) ∈ ⨆ μ, maxGenEigenspace (LinearMap.restrict f hWf) μ := by
    rw [iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  have h' := Submodule.mem_map_of_mem (f := W.subtype) h
  rw [Submodule.map_iSup] at h'
  exact iSup_mono (fun μ ↦ Submodule.map_le_iff_le_comap.2
    (genEigenspace_restrict f W ⊤ μ hWf).le) h'

namespace AlgHom

section CommRing

variable {K A Γ : Type*} [CommRing K] [Ring A] [Algebra K A] [AddMonoid Γ]

/-- **The family of generalized eigenspaces** of an algebra endomorphism `f` for the scalars
`χ γ`, where `χ` is a homomorphism from `Γ` to the multiplicative monoid of `K`. -/
def eigenvalueGrading (f : A →ₐ[K] A) (χ : Multiplicative Γ →* K) (γ : Γ) : Submodule K A :=
  Module.End.maxGenEigenspace f.toLinearMap (χ (.ofAdd γ))

variable (f : A →ₐ[K] A) (χ : Multiplicative Γ →* K)

theorem eigenvalueGrading_apply (γ : Γ) :
    f.eigenvalueGrading χ γ = Module.End.maxGenEigenspace f.toLinearMap (χ (.ofAdd γ)) :=
  (rfl)

/-- An element of degree `γ` is killed by a power of `f - χ γ`. -/
theorem mem_eigenvalueGrading_iff {γ : Γ} {x : A} :
    x ∈ f.eigenvalueGrading χ γ ↔
      ∃ n : ℕ, ((f.toLinearMap - χ (.ofAdd γ) • (1 : Module.End K A)) ^ n) x = 0 :=
  Module.End.mem_maxGenEigenspace _ _ _

/-- Generalized eigenvalues multiply. -/
instance : SetLike.GradedMonoid (f.eigenvalueGrading χ) where
  one_mem := Module.End.eigenspace_le_maxGenEigenspace <| by
    rw [Module.End.mem_eigenspace_iff, toLinearMap_apply, map_one, ofAdd_zero, map_one, one_smul]
  mul_mem a b x y hx hy := by
    rw [eigenvalueGrading_apply, ofAdd_add, map_mul]
    exact f.mul_mem_maxGenEigenspace hx hy

variable {f χ}

/-- If the generalized eigenspaces of `f` span `A` and `Γ` contains all eigenvalues, then `A` is the
direct sum of the generalized eigenspaces for the elements of `Γ`. -/
theorem isInternal_eigenvalueGrading [IsDomain K] [IsTorsionFree K A] [DecidableEq Γ]
    (hχ : Function.Injective χ) (hf : ⨆ μ, Module.End.maxGenEigenspace f.toLinearMap μ = ⊤)
    (h : ∀ μ, Module.End.HasEigenvalue f.toLinearMap μ → μ ∈ Set.range χ) :
    DirectSum.IsInternal (f.eigenvalueGrading χ) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.independent_maxGenEigenspace f.toLinearMap).comp
      (hχ.comp Multiplicative.ofAdd.injective)) (eq_top_iff.2 (hf ▸ iSup_le fun μ ↦ ?_))
  by_cases hμ : Module.End.maxGenEigenspace f.toLinearMap μ = ⊥
  · exact hμ.trans_le bot_le
  · obtain ⟨γ, rfl⟩ := h μ (Module.End.maxGenEigenspace_ne_bot_iff.1 hμ)
    exact le_iSup (f.eigenvalueGrading χ) γ.toAdd

/-- **The grading of an algebra by generalized eigenvalues.** -/
noncomputable abbrev gradedAlgebraEigenvalueGrading [IsDomain K] [IsTorsionFree K A]
    [DecidableEq Γ] (hχ : Function.Injective χ)
    (hf : ⨆ μ, Module.End.maxGenEigenspace f.toLinearMap μ = ⊤)
    (h : ∀ μ, Module.End.HasEigenvalue f.toLinearMap μ → μ ∈ Set.range χ) :
    GradedAlgebra (f.eigenvalueGrading χ) :=
  { (inferInstance : SetLike.GradedMonoid (f.eigenvalueGrading χ)),
    (isInternal_eigenvalueGrading hχ hf h).chooseDecomposition with }

end CommRing

variable {K A : Type*} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A] {f : A →ₐ[K] A}

/-- **The grading by `Kˣ`** of an algebra over an algebraically closed field, given by the
generalized eigenvalues of an injective locally finite endomorphism. -/
noncomputable abbrev gradedAlgebraUnits [DecidableEq (Additive Kˣ)] (hf : Function.Injective f)
    (hlf : LinearMap.IsLocallyFinite f.toLinearMap) :
    GradedAlgebra (f.eigenvalueGrading
      ((Units.coeHom K).comp (MulEquiv.multiplicativeAdditive Kˣ).toMonoidHom)) :=
  gradedAlgebraEigenvalueGrading
    (Units.val_injective.comp (MulEquiv.multiplicativeAdditive Kˣ).injective)
    (Module.End.iSup_maxGenEigenspace_eq_top_of_isLocallyFinite hlf) fun μ hμ ↦ by
      have hμ0 : μ ≠ 0 := by
        rintro rfl
        exact Module.End.maxGenEigenspace_ne_bot_iff.2 hμ
          (Module.End.maxGenEigenspace_zero_eq_bot_of_injective
            (F := f.toLinearMap) hf)
      exact ⟨.ofAdd (.ofMul (Units.mk0 μ hμ0)), rfl⟩

end AlgHom
