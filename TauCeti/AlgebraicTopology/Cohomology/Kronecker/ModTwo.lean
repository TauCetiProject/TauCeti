/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# Evaluating mod-two cohomology classes on integral homology classes

Let `X` be a space and `w ∈ Hⁿ(X; 𝔽₂)` a mod-two singular cohomology class, for instance a
Stiefel–Whitney class (`TauCeti.stiefelWhitneyClass`). Evaluating `w` on the reduction modulo two
of integral classes gives an additive map

`⟨w, ρ -⟩ : Hₙ(X; ℤ) →+ ℤ/2`

(`TopCat.modTwoKronecker`), where `ρ : Hₙ(X; ℤ) → Hₙ(X; 𝔽₂)` is the reduction modulo two with
values in homology over the field `𝔽₂` (`TopCat.singularHomologyReductionModTwo` of
`TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo`), and the evaluation is the Kronecker map
of singular cohomology (`TopCat.singularKronecker`). This is how a mod-two class is paired with
the integral classes of surfaces mapped into `X`: the sign `(-1) ^ ⟨w₂(TQ), Γ_*[T²]⟩` along a loop
of free loops `Γ` of a manifold `Q`, which enters the Viterbo isomorphism with DG coefficients of
Barraud–Damian–Humilière–Oancea, is the torus sign (`TauCeti.RankOneLocalSystem.torusSign`) of
`⟨w₂(TQ), ρ -⟩`.

The pairing is linear in `w` and natural: `⟨f^*w, ρ x⟩ = ⟨w, ρ f_*x⟩` for a continuous map `f`
(`TopCat.modTwoKronecker_singularCohomologyMap`), since the reduction modulo two and the Kronecker
map are natural.

The pairing determines `w` exactly when the reduction modulo two is onto
(`TopCat.injective_modTwoKronecker_iff_surjective`): over the field `𝔽₂` a class is determined by
its values on homology, and every linear form on homology is the value of a class, by the universal
coefficient theorem. By the coefficient long exact sequence of `0 → ℤ → ℤ → ℤ/2 → 0`, in degree
`n + 1` this holds exactly when multiplication by two is injective on `Hₙ(X; ℤ)`
(`TopCat.injective_modTwoKronecker_succ_iff`). For instance on the real projective plane,
`H₁(RP²; ℤ) ≅ ℤ/2` has two-torsion: `H₂(RP²; ℤ) = 0`, so every pairing vanishes, while
`H²(RP²; 𝔽₂) ≅ 𝔽₂` (`TauCeti.RealProjectiveSpace.not_injective_modTwoKronecker_two`).

The space lives in the lowest universe, as the field `𝔽₂ = ZMod 2` does.

## Main definitions

* `TopCat.modTwoKronecker`: the evaluation `w ↦ ⟨w, ρ -⟩` of mod-two cohomology classes on
  integral homology classes.

## Main results

* `TopCat.modTwoKronecker_singularCohomologyMap`: naturality in the space.
* `TopCat.injective_modTwoKronecker_iff_surjective`: a class is determined by its values on
  integral classes exactly when the reduction modulo two is onto.
* `TopCat.injective_modTwoKronecker_succ_iff`: a class of degree `n + 1` is determined by its
  values on integral classes exactly when multiplication by two is injective on `Hₙ(X; ℤ)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (the universal coefficient theorem) and Section 3.A (change of coefficients).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1 (the sign
  `(-1) ^ ⟨w₂(TQ), Γ_*[T²]⟩`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TopCat

variable (X : TopCat.{0}) (n : ℕ)

/-- **The evaluation of mod-two cohomology classes on integral homology classes**: a class
`w ∈ Hⁿ(X; 𝔽₂)` gives the additive map `x ↦ ⟨w, ρ x⟩` from `Hₙ(X; ℤ)` to `ℤ/2`, the Kronecker map
(`TopCat.singularKronecker`) after the reduction modulo two
(`TopCat.singularHomologyReductionModTwo`). It is `𝔽₂`-linear in `w`. -/
def modTwoKronecker :
    X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n
      →ₗ[ZMod 2]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X →+ ZMod 2) where
  toFun w := (X.singularKronecker (ZMod 2) n w).hom.toAddMonoidHom.comp
    (X.singularHomologyReductionModTwo n)
  map_add' w w' := by ext x; simp
  map_smul' a w := by ext x; simp

variable {X n}

/-- The pairing of a mod-two class `w` with an integral class `x` is `⟨w, ρ x⟩`. -/
theorem modTwoKronecker_apply
    (w : X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :
    X.modTwoKronecker n w x =
      X.singularKronecker (ZMod 2) n w (X.singularHomologyReductionModTwo n x) :=
  (rfl)

/-- **Naturality of the pairing**, `⟨f^*w, ρ x⟩ = ⟨w, ρ f_*x⟩`: for a continuous map `f`, the
pairing of the pull-back of `w` is the pairing of `w` after the push-forward along `f`. -/
theorem modTwoKronecker_singularCohomologyMap {Y : TopCat.{0}} (f : X ⟶ Y)
    (w : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n) :
    X.modTwoKronecker n (TopCat.singularCohomologyMap f n w) =
      (Y.modTwoKronecker n w).comp
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).map f).hom.toAddMonoidHom := by
  ext x
  simp [modTwoKronecker_apply, singularHomologyReductionModTwo_naturality,
    singularKronecker_naturality]

variable (X n) in
/-- **A mod-two class is determined by its values on integral classes** exactly when the reduction
modulo two is onto: over the field `𝔽₂` a class is determined by its values on homology, and every
linear form on homology is the value of a class. -/
theorem injective_modTwoKronecker_iff_surjective :
    Function.Injective (X.modTwoKronecker n) ↔
      Function.Surjective (X.singularHomologyReductionModTwo n) := by
  -- over the field `𝔽₂` every homology module is projective, so the Kronecker map is bijective
  have hX : ∀ m, Projective (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj X) := fun _ ↦
    ModuleCat.projective_of_categoryTheory_projective _
  have : Module.Projective (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) :=
    inferInstanceAs (Module.Projective (ZMod 2) (ZMod 2))
  have hκ := X.singularKronecker_bijective_of_projective_homology
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (𝟙_ (ModuleCat.{0} (ZMod 2))) n
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · -- a class vanishing on the image of the reduction is the value of a nonzero linear form
    intro h y
    by_contra hy
    obtain ⟨φ, hφy, hφ⟩ := Submodule.exists_le_ker_of_notMem
      (p := AddSubgroup.toZModSubmodule 2 (X.singularHomologyReductionModTwo n).range)
      (v := y) fun hy' ↦ hy (by simpa using hy')
    obtain ⟨w, hw⟩ := hκ.2 (ModuleCat.ofHom φ)
    -- `ModuleCat.ofHom φ`, with values in the unit coefficient module `𝔽₂`, applies as `φ`
    have hw0 : w = 0 := h w <| AddMonoidHom.ext fun x ↦ by
      rw [modTwoKronecker_apply, hw]
      exact hφ (show X.singularHomologyReductionModTwo n x ∈ _ by simp)
    rw [hw0, map_zero] at hw
    have hy0 := congr(ModuleCat.Hom.hom $hw y)
    rw [ModuleCat.hom_zero, LinearMap.zero_apply] at hy0
    exact hφy hy0.symm
  · intro h w hw
    refine hκ.1 ?_
    rw [map_zero]
    ext y
    obtain ⟨x, rfl⟩ := h y
    simpa [modTwoKronecker_apply] using DFunLike.congr_fun hw x

variable (X n) in
/-- **A mod-two class of degree `n + 1` is determined by its values on integral classes** exactly
when multiplication by two is injective on `Hₙ(X; ℤ)`: then and only then is the reduction modulo
two onto `Hₙ₊₁(X; 𝔽₂)`. -/
theorem injective_modTwoKronecker_succ_iff :
    Function.Injective (X.modTwoKronecker (n + 1)) ↔
      Function.Injective fun y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj X ↦ (2 : ℤ) • y := by
  rw [X.injective_modTwoKronecker_iff_surjective,
    X.surjective_singularHomologyReductionModTwo_succ_iff]

end TopCat
