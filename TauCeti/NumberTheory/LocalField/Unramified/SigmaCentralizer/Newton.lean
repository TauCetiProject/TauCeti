/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.GeneralLinear
public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Morphism
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.CentralMorphism

/-!
# The central Newton morphism of the `σ`-centralizer of a decent point

Let `E` be a nonarchimedean local field with uniformizer `π`, `Breve E` the completion of its
maximal unramified extension, `σ` the Frobenius, `G` an affine group over `E` and `b ∈ G(Breve E)`.
Let the affine group `J_b` over `E` represent the `σ`-centralizer functor of `b`, and let
`ν_{b,J} : D → J_b` be its central Newton morphism
(`TauCeti.MaxUnramifiedCompletion.centralNewtonHom`).

If `b` is decent of period `r`, then `r ν_{b,J}` is a central cocharacter of `J_b`. Its value at `π`
is the element `b σ(b) ⋯ σ^(r-1)(b)` of `J_b(E) ⊆ G(Breve E)`. For a decent point the group `J_b`
exists by `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizerPointsIso`.

For `G = GL_n`, suppose that `b σ(b) ⋯ σ^(r-1)(b)` is the diagonal matrix with entries `π ^ w i`.
Then `r ν_{b,J}` sends a unit `u` of an `E`-algebra `A` to the diagonal matrix with entries
`u ^ w i ⊗ 1` over `A ⊗[E] Breve E`. This file states two cases.

* For the matrix `b ∈ GL₂(Breve E)` with rows `(0, 1)` and `(π, 0)`, whose isocrystal has the slope
  `1/2` twice, `2 ν_{b,J}` is the scalar cocharacter.
* For a diagonal matrix `b` with entries `π ^ w i`, `ν_{b,J}` is the cocharacter with weights `w`.
  It is always central in `J_b`, but `ν_b` is central in `GL_n` only if all `w i` are equal
  (`TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_mk_diagonal_zpow_iff`). For instance it is
  not central in `GL₂` for `b = diag(π, 1)`, with slopes `1` and `0`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.mapValue_lid_hom_app_centralCocharacter`: the value of
  `r ν_{b,J}` at a uniformizer, for a decent point.
* `TauCeti.MaxUnramifiedCompletion.pointsMulEquiv_hom_app_centralCocharacter`: the values of
  `r ν_{b,J}` for decent points of `GL_n` with a diagonal cocharacter, and the cases
  `TauCeti.MaxUnramifiedCompletion.pointsMulEquiv_hom_app_centralCocharacter_of_eq_antidiagonal` and
  `TauCeti.MaxUnramifiedCompletion.pointsMulEquiv_hom_app_centralCocharacter_of_eq_diagonal`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition V.3.6.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§4–5.
-/

public section

open CategoryTheory ValuativeRel WithConv
open AlgHom (mapValue twistedCentralizerBaseChange twistedCentralizerFunctor)
open TauCeti.SlopeProtorus (character scale)
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} {ϖ : (Breve E)ˣ} {r : ℕ}

section Uniformizer

variable {H : Type u} [CommSemiring H] [HopfAlgebra E H] {b : WithConv (H →ₐ[E] Breve E)}
  {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)} {J : _root_.CommHopfAlgCat.{u} E}
  (α : HopfAlgebra.pointsFunctor (R := E) (H := J) ≅
    twistedCentralizerFunctor.{u, u, u} (frobenius E : Breve E →ₐ[E] Breve E) b)

/-- **The value of `r ν_{b,J}` at a uniformizer.** Let `b ∈ G(Breve E)` be decent of period `r` for
the uniformizer `π`. The value at `π` of the central cocharacter `r ν_{b,J}` of `J_b` is the element
of `J_b(E)` whose image under `G(E ⊗[E] Breve E) ≃ G(Breve E)` is `b σ(b) ⋯ σ^(r-1)(b)`. -/
theorem mapValue_lid_hom_app_centralCocharacter (hπ : Irreducible π) {π₀ : Eˣ} (hπ₀ : (π₀ : E) = π)
    (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π)
    (hb : IsDecentPoint (frobenius E) ϖ b r l) :
    mapValue (Algebra.TensorProduct.lid E (Breve E)).toAlgHom
        (Subtype.val (p := fun y ↦ y ∈ twistedCentralizerBaseChange (frobenius E) E b)
          (α.hom.app (CommAlgCat.of E E) (BialgHom.mapDomain
            (centralCocharacter α
              (hb.character_one_comp_eq_maxUnramifiedCompletion_newtonHom hπ hϖ))
            (MultiplicativeGroup.pointsMulEquiv.symm π₀)))) =
      (mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm r b := by
  refine Eq.trans ?_ (hb.mapValue_lid_maxUnramifiedCompletion_cocharacterCentralizerHom hπ hπ₀ hϖ)
  rw [hom_app_mapDomain_centralCocharacter, MulEquiv.apply_symm_apply]

end Uniformizer

/-! ### The general linear group -/

section GeneralLinear

variable {n : ℕ} {b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)}
  {w : Fin n → ℤ} {J : _root_.CommHopfAlgCat.{u} E}
  (α : HopfAlgebra.pointsFunctor (R := E) (H := J) ≅
    twistedCentralizerFunctor.{u, u, u} (frobenius E : Breve E →ₐ[E] Breve E) b)

/-- **The central cocharacter `r ν_{b,J}` for `GL_n`.** Let `b ∈ GL_n(Breve E)` be decent of period
`r`, with the cocharacter `T ↦ diag(T ^ w i)`. Then `r ν_{b,J}` sends a unit `u` of `A` to the
diagonal matrix with entries `u ^ w i ⊗ 1`. -/
theorem pointsMulEquiv_hom_app_centralCocharacter (hπ : Irreducible π)
    (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π)
    (hb : IsDecentPoint (frobenius E) ϖ b r
      ((GeneralLinear.weightCocharacter (R := E) w).baseChangeCocharacter (Breve E)))
    {l : Breve E ⊗[E] GeneralLinear.coordinateHopfAlgebra E n →ₐc[Breve E]
      LaurentPolynomial (Breve E)}
    (hl : (character (Breve E) 1).comp l = (scale (Breve E) r).comp (newtonHom b))
    (A : CommAlgCat.{u} E) (u : Aˣ) :
    (GeneralLinear.pointsMulEquiv n
        (Subtype.val (p := fun y ↦ y ∈ twistedCentralizerBaseChange (frobenius E) A b)
          (α.hom.app A (BialgHom.mapDomain (centralCocharacter α hl)
            (MultiplicativeGroup.pointsMulEquiv.symm u)))) :
      Matrix (Fin n) (Fin n) (A ⊗[E] Breve E)) =
        Matrix.diagonal fun i ↦ ((u ^ w i : Aˣ) : A) ⊗ₜ 1 := by
  obtain rfl : l = (GeneralLinear.weightCocharacter (R := E) w).baseChangeCocharacter (Breve E) :=
    SlopeProtorus.character_comp_injective (Breve E) one_ne_zero
      (H := Breve E ⊗[E] GeneralLinear.coordinateHopfAlgebra E n)
      (hl.trans (hb.character_one_comp_eq_maxUnramifiedCompletion_newtonHom hπ hϖ).symm)
  rw [hom_app_mapDomain_centralCocharacter, MulEquiv.apply_symm_apply,
    coe_cocharacterCentralizerHom_baseChangeCocharacter, GeneralLinear.pointsMulEquiv_mapValue,
    GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter]
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  obtain rfl | hij := eq_or_ne i j
  · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      GeneralLinear.weightDiagonalUnits_apply]
    simp
  · simp [hij]

/-- **Diagonal matrices.** Let `b ∈ GL_n(Breve E)` be the diagonal matrix with entries `π ^ w i`.
Then `ν_{b,J}` is the cocharacter of `J_b` which sends a unit `u` of `A` to the diagonal matrix with
entries `u ^ w i ⊗ 1`. -/
theorem pointsMulEquiv_hom_app_centralCocharacter_of_eq_diagonal (hπ : Irreducible π)
    (hb : (GeneralLinear.pointsMulEquiv n b : Matrix (Fin n) (Fin n) (Breve E)) =
      Matrix.diagonal fun i ↦ algebraMap E (Breve E) π ^ w i)
    {l : Breve E ⊗[E] GeneralLinear.coordinateHopfAlgebra E n →ₐc[Breve E]
      LaurentPolynomial (Breve E)}
    (hl : (character (Breve E) 1).comp l = (scale (Breve E) 1).comp (newtonHom b))
    (A : CommAlgCat.{u} E) (u : Aˣ) :
    (GeneralLinear.pointsMulEquiv n
        (Subtype.val (p := fun y ↦ y ∈ twistedCentralizerBaseChange (frobenius E) A b)
          (α.hom.app A (BialgHom.mapDomain (centralCocharacter α hl)
            (MultiplicativeGroup.pointsMulEquiv.symm u)))) :
      Matrix (Fin n) (Fin n) (A ⊗[E] Breve E)) =
        Matrix.diagonal fun i ↦ ((u ^ w i : Aˣ) : A) ⊗ₜ 1 := by
  have h := GeneralLinear.isDecentPoint_of_eq_diagonal (σ := frobenius E)
    (π := Units.mk0 _ hπ.algebraMap_breve_ne_zero) (w := w) (b := b) (by simpa using hb)
  simpa using pointsMulEquiv_hom_app_centralCocharacter α hπ rfl h (mod_cast hl) A u

/-- **Slope `1/2` in `GL₂`.** Let `b ∈ GL₂(Breve E)` be the matrix with rows `(0, 1)` and `(π, 0)`.
Then `2 ν_{b,J}` is the scalar cocharacter of `J_b`. -/
theorem pointsMulEquiv_hom_app_centralCocharacter_of_eq_antidiagonal (hπ : Irreducible π)
    {b : WithConv (GeneralLinear.coordinateHopfAlgebra E 2 →ₐ[E] Breve E)}
    (α : HopfAlgebra.pointsFunctor (R := E) (H := J) ≅
      twistedCentralizerFunctor.{u, u, u} (frobenius E : Breve E →ₐ[E] Breve E) b)
    (hb : (GeneralLinear.pointsMulEquiv 2 b : Matrix (Fin 2) (Fin 2) (Breve E)) =
      !![0, 1; algebraMap E (Breve E) π, 0])
    {l : Breve E ⊗[E] GeneralLinear.coordinateHopfAlgebra E 2 →ₐc[Breve E]
      LaurentPolynomial (Breve E)}
    (hl : (character (Breve E) 1).comp l = (scale (Breve E) 2).comp (newtonHom b))
    (A : CommAlgCat.{u} E) (u : Aˣ) :
    (GeneralLinear.pointsMulEquiv 2
        (Subtype.val (p := fun y ↦ y ∈ twistedCentralizerBaseChange (frobenius E) A b)
          (α.hom.app A (BialgHom.mapDomain (centralCocharacter α hl)
            (MultiplicativeGroup.pointsMulEquiv.symm u)))) :
      Matrix (Fin 2) (Fin 2) (A ⊗[E] Breve E)) = Matrix.scalar (Fin 2) ((u : A) ⊗ₜ 1) := by
  have h := GeneralLinear.isDecentPoint_of_eq_antidiagonal (σ := frobenius E)
    (π := Units.mk0 _ hπ.algebraMap_breve_ne_zero) (b := b) (AlgHomClass.commutes _ _) hb
  simpa using pointsMulEquiv_hom_app_centralCocharacter α hπ rfl h (mod_cast hl) A u

end GeneralLinear

end TauCeti.MaxUnramifiedCompletion
