/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Comparison
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Comparison
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Ordered
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# A finite projective complex computing the canonical base change maps

Let `R` be a Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a
quasi-coherent sheaf on `X` with stalks flat over `R` and finitely generated cohomology.
`exists_finite_projective_complex_cohomology_pullback_of_compactSpace` provides a complex `P` of
finite projective `R`-modules whose extensions of scalars compute the cohomology of `M` on every
base change of `X`. Here the comparison is made compatible with base change: the identification
`Hⁿ(P) ≃ Hⁿ(X, M)` carries the base change map `R' ⊗ Hⁿ(P) ⟶ Hⁿ(R' ⊗ P)` of the complex to the
canonical map `R' ⊗ Hⁿ(X, M) ⟶ Hⁿ(X ×_R R', M_{R'})`. Questions about the latter, such as its
surjectivity, are thereby questions about a complex of finite projective modules.

## References

* D. Mumford, *Abelian Varieties*, §5.
* R. Hartshorne, *Algebraic Geometry*, Proposition III.12.2.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ComplexShape TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))] (M : X.Modules)
  [M.IsQuasicoherent]

/-- **A finite projective complex computing the canonical base change maps.** Let `R` be a
Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent
sheaf on `X` with stalks flat over `R` and finitely generated cohomology. Then there are a complex
`P` of finitely generated projective `R`-modules, concentrated in nonnegative degrees, and
isomorphisms `eₙ : Hⁿ(P) ≃ Hⁿ(X, M)`, such that for every base change `Y = X ×_R R'` with
projection `g : Y ⟶ X`, the canonical map `R' ⊗ Hⁿ(X, M) ⟶ Hⁿ(Y, g^* M)` is identified, through
`eₙ` and an isomorphism `Hⁿ(R' ⊗ P) ≃ Hⁿ(Y, g^* M)`, with the base change map
`R' ⊗ Hⁿ(P) ⟶ Hⁿ(R' ⊗ P)` of the complex `P`. -/
theorem exists_finite_projective_complex_cohomologyBaseChange
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (e : ∀ n : ℕ, P.homology n ≃ₗ[R] Cohomology M n),
      P.IsStrictlyGE 0 ∧ (∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (n : ℕ),
        ∃ e' : (((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex
            _).obj P).homology n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n,
          e'.toLinearMap ∘ₗ P.homologyBaseChange (CochainComplex.prev ℤ (n : ℤ))
              (CochainComplex.next ℤ (n : ℤ)) R' =
            cohomologyBaseChange H.toCommSq M n ∘ₗ ((e n).baseChange R R' _ _).toLinearMap := by
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  obtain ⟨P, ψ, hP₀, -, hP, _, hψ, -⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  let K := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)
  let θ := orderedCechComplexToExtend R U M
  let χ : P ⟶ K.extend embeddingUpNat := ψ ≫ θ
  have hθ := homotopyEquivalences_orderedCechComplexToExtend R U M
  have : QuasiIso θ := homotopyEquivalences_le_quasiIso _ _ _ hθ
  have : QuasiIso χ := inferInstanceAs (QuasiIso (ψ ≫ θ))
  let e (n : ℕ) : P.homology n ≃ₗ[R] K.homology n :=
    (asIso (HomologicalComplex.homologyMap χ (n : ℤ)) ≪≫
      K.extendHomologyIso embeddingUpNat (embeddingUpNat_f n)).toLinearEquiv
  refine ⟨P, fun n ↦ e n ≪≫ₗ homologyCechComplexLinearEquiv (S := R) U hU hcover M n, hP₀, hP,
    fun R' _ _ Y _ g H n ↦ ?_⟩
  have : QuasiIso (((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex
      (.up ℤ)).map χ) := by
    have := hψ R' (algebraMap R R')
    have : QuasiIso (((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex
        (.up ℤ)).map θ) := homotopyEquivalences_le_quasiIso _ _ _
      ((ModuleCat.extendScalars (algebraMap R R')).homotopyEquivalences_mapHomologicalComplex_map
        θ hθ)
    rw [Functor.map_comp]
    infer_instance
  obtain ⟨e₁, he₁⟩ :=
    HomologicalComplex.exists_linearEquiv_comp_homologyBaseChange_eq χ n R'
  let d := homologyCechComplexLinearEquiv (S := R) U hU hcover M n
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : (((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex
      _).obj K).homology n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n,
      cohomologyBaseChange H.toCommSq M n ∘ₗ (d.baseChange R R' _ _).toLinearMap = e₂.toLinearMap ∘ₗ
        K.homologyBaseChange (rfl : (ComplexShape.up ℕ).prev n = _)
          (CochainComplex.next ℕ n) R' :=
    ⟨_, cohomologyBaseChange_comp_homologyCechComplexLinearEquiv H U M hU hcover n⟩
  refine ⟨e₁ ≪≫ₗ e₂, LinearMap.ext_one_tmul fun x ↦ ?_⟩
  -- Paste the comparison of `P` with the Čech complex and that of Čech with derived cohomology.
  have h₁ := congrArg e₂ (LinearMap.congr_fun he₁ (1 ⊗ₜ x))
  have h₂ := LinearMap.congr_fun he₂ (1 ⊗ₜ e n x)
  exact h₁.trans h₂.symm

end TauCeti.AlgebraicGeometry
