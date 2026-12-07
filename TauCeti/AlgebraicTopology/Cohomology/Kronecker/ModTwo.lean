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
values in homology over the field `𝔽₂` (`TopCat.singularHomologyReductionModTwo`), and the
evaluation is the Kronecker map of singular cohomology (`TopCat.singularKronecker`). This is how a
mod-two class is paired with the integral classes of surfaces mapped into `X`: the sign
`(-1) ^ ⟨w₂(TQ), Γ_*[T²]⟩` along a loop of free loops `Γ` of a manifold `Q`, which enters the
Viterbo isomorphism with DG coefficients of Barraud–Damian–Humilière–Oancea, is the torus sign
(`TauCeti.RankOneLocalSystem.torusSign`) of `⟨w₂(TQ), ρ -⟩`.

The pairing is linear in `w` and natural: `⟨f^*w, ρ x⟩ = ⟨w, ρ f_*x⟩` for a continuous map `f`
(`TopCat.modTwoKronecker_singularCohomologyMap`), since the reduction modulo two and the Kronecker
map are natural.

In degree `n + 1` the pairing determines `w` as soon as multiplication by two is injective on
`Hₙ(X; ℤ)` (`TopCat.modTwoKronecker_injective`). Indeed the reduction modulo two is then onto
`Hₙ₊₁(X; 𝔽₂)` (`TopCat.surjective_singularHomologyReductionModTwo_succ`), by the coefficient long
exact sequence of `0 → ℤ → ℤ → ℤ/2 → 0`, and over the field `𝔽₂` a class is determined by its
values on homology, by the universal coefficient theorem. The hypothesis is needed: on the real
projective plane, `H₂(RP²; ℤ) = 0`, so every pairing vanishes, while `H²(RP²; 𝔽₂) ≅ 𝔽₂`
(`TauCeti.RealProjectiveSpace.not_injective_modTwoKronecker_two`); here `H₁(RP²; ℤ) ≅ ℤ/2` has
two-torsion.

The space lives in the lowest universe, as the field `𝔽₂ = ZMod 2` does.

## Main definitions

* `TopCat.singularHomologyReductionModTwo`: the reduction modulo two `Hₙ(X; ℤ) →+ Hₙ(X; 𝔽₂)`.
* `TopCat.modTwoKronecker`: the evaluation `w ↦ ⟨w, ρ -⟩` of mod-two cohomology classes on
  integral homology classes.

## Main results

* `TopCat.singularHomologyReductionModTwo_naturality`,
  `TopCat.modTwoKronecker_singularCohomologyMap`: naturality in the space.
* `TopCat.surjective_singularHomologyReductionModTwo_succ`: the reduction is onto in degree
  `n + 1` when multiplication by two is injective on `Hₙ(X; ℤ)`.
* `TopCat.modTwoKronecker_injective`: under the same hypothesis a class of degree `n + 1` is
  determined by its values on integral classes.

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

/-- The integers as a coefficient module, identified with their lift to the lowest universe. -/
private def intCoefficientIso : ModuleCat.of ℤ ℤ ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
  (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso

/-- The field `𝔽₂` lifted to the lowest universe, identified with the unit coefficient module over
`𝔽₂`. -/
private def modTwoCoefficientIso :
    ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)) ≅ 𝟙_ (ModuleCat.{0} (ZMod 2)) :=
  (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso

variable (X : TopCat.{0}) (n : ℕ)

/-- The **reduction modulo two** `ρ : Hₙ(X; ℤ) →+ Hₙ(X; 𝔽₂)` from integral singular homology to
singular homology over the field `𝔽₂`: the map induced by the coefficient map `ℤ → ℤ/2`
(`TopCat.singularHomologyReductionMod`), read in homology over `𝔽₂`
(`TopCat.singularHomologyModTwoIso`). -/
def singularHomologyReductionModTwo :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X →+
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj X :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map intCoefficientIso.hom).app X ≫
    X.singularHomologyReductionMod 2 n ≫ (X.singularHomologyModTwoIso n).hom ≫
    (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).map
        modTwoCoefficientIso.hom).app X)).hom.toAddMonoidHom

/-- **Naturality of the reduction modulo two**: `ρ f_* x = f_* ρ x` for a continuous map `f`. -/
theorem singularHomologyReductionModTwo_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :
    Y.singularHomologyReductionModTwo n
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f x) =
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).map f (X.singularHomologyReductionModTwo n x) := by
  have h₁ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map intCoefficientIso.hom).naturality f
  have h₂ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
    (TauCeti.zmodCoefficientSequence.{0} 2).g).naturality f
  have h₃ := singularHomologyModTwoIso_hom_naturality f n
  have h₄ := ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).map
    modTwoCoefficientIso.hom).naturality f
  have h := congrArg (fun φ ↦ φ.hom x) (h₁ =≫ (Y.singularHomologyReductionMod 2 n ≫
    (Y.singularHomologyModTwoIso n).hom ≫ (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).map modTwoCoefficientIso.hom).app Y)))
  simp only [Category.assoc] at h
  rw [reassoc_of% h₂, reassoc_of% h₃, ← Functor.map_comp, h₄, Functor.map_comp] at h
  exact h

variable {n} in
/-- **The reduction modulo two is onto in degree `n + 1`** as soon as multiplication by two is
injective on `Hₙ(X; ℤ)`, by the coefficient long exact sequence of `0 → ℤ → ℤ → ℤ/2 → 0`. -/
theorem surjective_singularHomologyReductionModTwo_succ
    (h : Function.Injective fun y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj X ↦ (2 : ℤ) • y) :
    Function.Surjective (X.singularHomologyReductionModTwo (n + 1)) := by
  let e := fun m ↦ ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).mapIso intCoefficientIso).app X
  have hρ : Function.Surjective (X.singularHomologyReductionMod 2 (n + 1)) := by
    refine (X.surjective_singularHomologyReductionMod_succ_iff 2 n).2 fun y y' hy ↦ ?_
    -- transport the injectivity of `2 •` along `Hₙ(X; ℤ) ≅ Hₙ(X; ULift ℤ)`
    apply (e n).toLinearEquiv.symm.injective
    apply h
    have hy' := congrArg (e n).toLinearEquiv.symm hy
    rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, LinearEquiv.map_smul,
      LinearEquiv.map_smul] at hy'
    exact_mod_cast hy'
  have hι : ∀ {A B : ModuleCat.{0} ℤ} (i : A ≅ B), Function.Surjective i.hom :=
    fun i ↦ i.toLinearEquiv.surjective
  have hι' : Function.Surjective ((ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).map
        modTwoCoefficientIso.hom).app X)) :=
    hι ((ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).mapIso
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).mapIso
        modTwoCoefficientIso).app X))
  exact hι'.comp ((hι (X.singularHomologyModTwoIso (n + 1))).comp (hρ.comp (hι (e (n + 1)))))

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

/-- **A mod-two class of degree `n + 1` is determined by its values on integral classes** as soon
as multiplication by two is injective on `Hₙ(X; ℤ)`: the reduction modulo two is then onto
`Hₙ₊₁(X; 𝔽₂)`, and over the field `𝔽₂` a class is determined by its values on homology. -/
theorem modTwoKronecker_injective
    (h : Function.Injective fun y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj X ↦ (2 : ℤ) • y) :
    Function.Injective (X.modTwoKronecker (n + 1)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  -- over the field `𝔽₂` every homology module is projective, so the Kronecker map is bijective
  have hX : ∀ m, Projective (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj X) := fun _ ↦
    ModuleCat.projective_of_categoryTheory_projective _
  refine (X.singularKronecker_bijective_of_projective_homology _ _ (n + 1)).1 ?_
  rw [map_zero]
  ext y
  obtain ⟨x, rfl⟩ := X.surjective_singularHomologyReductionModTwo_succ h y
  exact DFunLike.congr_fun hw x

end TopCat
