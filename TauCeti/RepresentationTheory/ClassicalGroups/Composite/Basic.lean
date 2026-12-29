/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsGroupHom
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Comp

/-!
# Composites of representations of general linear groups

Let `ρ` be a representation of a group `G` on a module with a basis `b` indexed by `Fin N`, and let
`ψ` be a representation of `GL N k`. The matrix form `Representation.matrixHom ρ b : G →* GL N k`
of `ρ` can be composed with `ψ`, and `ψ.comp (ρ.matrixHom b)` is again a representation of `G`.
The composites with the standard representation of `GL N k` and with its tensor, symmetric and
exterior powers are `ρ` and its tensor, symmetric and exterior powers.

For `G = GL n ℂ`, composites of polynomial representations are polynomial, and composites of
rational representations are rational.

If `b` consists of weight vectors, of weights `a₁, …, a_N`, then the matrix form sends `diag(t)` to
the diagonal matrix with entries the monomials `t ^ a₁, …, t ^ a_N`. So the character of the
composite at `diag(t)` is the character of `ψ` at the diagonal matrix of these monomials. For a
Weyl module of shape `μ` this is the Schur polynomial `s_μ(t ^ a₁, …, t ^ a_N)`.

## Main definitions

* `Representation.equivStdRepComp`, `Representation.tensorPowerEquivComp`,
  `Representation.symmetricPowerEquivComp`, `Representation.exteriorPowerEquivComp`: a
  representation and its tensor, symmetric and exterior powers as composites.

## Main results

* `TauCeti.IsPolynomialRep.comp_matrixHom` and `TauCeti.IsRationalRep.comp_matrixHom`: composites
  of polynomial, respectively rational, representations are polynomial, respectively rational.
* `Representation.matrixHom_diagonal`: the matrix form in a basis of weight vectors at a diagonal
  matrix.
* `Representation.character_comp_matrixHom_diagonal`: the torus character of a composite.
* `Representation.character_weylRepOfShape_comp_matrixHom_diagonal`: the case of a Weyl module.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 2 to Chapter 7, pp. 446–448, in particular (A2.159).
* The closure of polynomial representations under composition and the character of a composite are
  adapted from `EnumerativeCombinatorics.isPolynomialRep_comp` and
  `EnumerativeCombinatorics.charLaurent_comp_eq_aeval` in
  `EnumerativeCombinatorics/GLRepresentation/Composition.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0, by Colin Defant). There the character is a
  Laurent polynomial defined through eigenvalues, and the formula is for polynomial representations
  over `ℂ`; here it is an identity of traces for a basis of weight vectors.
-/

public section

open Matrix MvPolynomial TauCeti
open scoped MatrixGroups TensorProduct

universe u

namespace TauCeti

/-- Composing the standard representation of `GL N k` with a homomorphism `f` to `GL N k` gives the
representation of `f` on column vectors. -/
theorem stdRep_comp_eq_ofGL {G k : Type*} [Monoid G] [CommSemiring k] {N : ℕ}
    (f : G →* GL (Fin N) k) :
    (stdRep k N).comp f = Representation.ofGL f :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ by simp [Matrix.toLin'_apply']

end TauCeti

namespace Representation

/-! ### Representations and their powers as composites -/

variable {k G V : Type*} {N : ℕ} [Group G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V] (ρ : Representation k G V)
  (b : Module.Basis (Fin N) k V)

/-- **A representation is the composite of the standard representation with its matrix form**, up
to the equivalence given by the coordinates in the basis `b`. -/
noncomputable def equivStdRepComp : ρ.Equiv ((stdRep k N).comp (ρ.matrixHom b)) :=
  .mk (ρ.matrixHomEquiv b).toLinearEquiv fun g ↦ by
    rw [stdRep_comp_eq_ofGL]
    exact (ρ.matrixHomEquiv b).isIntertwining' g

@[simp]
theorem equivStdRepComp_apply (v : V) : ρ.equivStdRepComp b v = b.equivFun v :=
  ρ.matrixHomEquiv_apply b v

end CommSemiring

section Powers

variable [CommRing k] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
  (b : Module.Basis (Fin N) k V) (d : ℕ)

/-- **A tensor power of a representation is a composite** of the tensor power of the standard
representation of `GL N k` with the matrix form. -/
noncomputable def tensorPowerEquivComp :
    (ρ.tensorPower d).Equiv ((tensorPowerRep k N d).comp (ρ.matrixHom b)) :=
  .mk ((ρ.equivStdRepComp b).tensorPower d).toLinearEquiv fun g ↦ by
    rw [← tensorPower_comp]
    exact ((ρ.equivStdRepComp b).tensorPower d).isIntertwining' g

@[simp]
theorem tensorPowerEquivComp_apply (x : ⨂[k]^d V) :
    ρ.tensorPowerEquivComp b d x = (ρ.equivStdRepComp b).tensorPower d x :=
  (rfl)

/-- **A symmetric power of a representation is a composite** of the symmetric power of the standard
representation of `GL N k` with the matrix form. -/
noncomputable def symmetricPowerEquivComp :
    (ρ.symmetricPower d).Equiv ((symPowerRep k N d).comp (ρ.matrixHom b)) :=
  .mk ((ρ.equivStdRepComp b).symmetricPower d).toLinearEquiv fun g ↦ by
    rw [← symmetricPower_comp]
    exact ((ρ.equivStdRepComp b).symmetricPower d).isIntertwining' g

@[simp]
theorem symmetricPowerEquivComp_apply (x : Sym[k]^d V) :
    ρ.symmetricPowerEquivComp b d x = (ρ.equivStdRepComp b).symmetricPower d x :=
  (rfl)

/-- **An exterior power of a representation is a composite** of the exterior power of the standard
representation of `GL N k` with the matrix form. -/
noncomputable def exteriorPowerEquivComp :
    (ρ.exteriorPower d).Equiv ((extPowerRep k N d).comp (ρ.matrixHom b)) :=
  .mk ((ρ.equivStdRepComp b).exteriorPower d).toLinearEquiv fun g ↦ by
    rw [← exteriorPower_comp]
    exact ((ρ.equivStdRepComp b).exteriorPower d).isIntertwining' g

@[simp]
theorem exteriorPowerEquivComp_apply (x : ⋀[k]^d V) :
    ρ.exteriorPowerEquivComp b d x = (ρ.equivStdRepComp b).exteriorPower d x :=
  (rfl)

end Powers

end Representation

/-! ### Closure under composition -/

namespace TauCeti

variable {n N : ℕ} {W U : Type*} [AddCommMonoid W] [Module ℂ W] [AddCommMonoid U] [Module ℂ U]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W} {ψ : Representation ℂ (GL (Fin N) ℂ) U}

/-- **A composite of polynomial representations is polynomial.** -/
theorem IsPolynomialRep.comp_matrixHom (hρ : IsPolynomialRep ρ) (hψ : IsPolynomialRep ψ)
    (b : Module.Basis (Fin N) ℂ W) : IsPolynomialRep (ψ.comp (ρ.matrixHom b)) := by
  obtain ⟨c, -⟩ := (isPolynomialRep_iff ψ).mp hψ
  rw [isPolynomialRep_iff_forall_mem_polynomialFunctions c] at hψ ⊢
  rw [isPolynomialRep_iff_forall_mem_polynomialFunctions b] at hρ
  refine fun i j ↦ Matrix.GeneralLinearGroup.comp_mem_polynomialFunctions (hψ i j) ?_
  simpa only [Representation.coe_matrixHom] using hρ

/-- **A composite of rational representations is rational.** -/
theorem IsRationalRep.comp_matrixHom (hρ : IsRationalRep ρ) (hψ : IsRationalRep ψ)
    (b : Module.Basis (Fin N) ℂ W) : IsRationalRep (ψ.comp (ρ.matrixHom b)) := by
  obtain ⟨c, -⟩ := (isRationalRep_iff ψ).mp hψ
  rw [isRationalRep_iff_forall_mem_rationalFunctions c] at hψ ⊢
  rw [isRationalRep_iff_forall_mem_rationalFunctions b] at hρ
  refine fun i j ↦ Matrix.GeneralLinearGroup.comp_mem_rationalFunctions (hψ i j) ?_
  simpa only [Representation.coe_matrixHom] using hρ

end TauCeti

/-! ### Torus characters of composites -/

namespace Representation

variable {k : Type u} {n N : ℕ} {W U : Type*} [AddCommGroup W] [AddCommGroup U]

section CommRing

variable [CommRing k] [Module k W] [Module k U] {ρ : Representation k (GL (Fin n) k) W}
  {b : Module.Basis (Fin N) k W} {a : Fin N → Fin n → ℤ}

/-- **The matrix form in a basis of weight vectors** of weights `a j` sends `diag(t)` to the
diagonal matrix with entries the monomials `t ^ a j`. -/
theorem matrixHom_diagonal (hb : ∀ j, b j ∈ weightSpace ρ (a j)) (t : Fin n → kˣ) :
    ρ.matrixHom b (GeneralLinearGroup.diagonal t) =
      GeneralLinearGroup.diagonal fun j ↦ ∏ i, t i ^ a j i := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [coe_matrixHom, LinearMap.toMatrix_apply, apply_of_mem_weightSpace (hb j), weightChar_apply,
    torusCharacter_def]
  obtain rfl | hij := eq_or_ne i j
  · simp
  · simp [hij]

/-- **The torus character of a composite**: if `b` consists of weight vectors of `ρ`, of weights
`a j`, then the character of the composite of `ψ` with the matrix form of `ρ` at `diag(t)` is the
character of `ψ` at the diagonal matrix of the monomials `t ^ a j`. -/
theorem character_comp_matrixHom_diagonal (hb : ∀ j, b j ∈ weightSpace ρ (a j))
    (ψ : Representation k (GL (Fin N) k) U) (t : Fin n → kˣ) :
    character (ψ.comp (ρ.matrixHom b)) (GeneralLinearGroup.diagonal t) =
      ψ.character (GeneralLinearGroup.diagonal fun j ↦ ∏ i, t i ^ a j i) := by
  rw [← matrixHom_diagonal hb t, character.eq_1, character.eq_1, MonoidHom.comp_apply]

end CommRing

/-- **The torus character of a Schur functor applied to a representation**: if `b` consists of
weight vectors of `ρ`, of weights `a j`, then the character at `diag(t)` of the composite of the
Weyl module of shape `μ` with the matrix form of `ρ` is the Schur polynomial of `μ` at the
monomials `t ^ a j`. -/
theorem character_weylRepOfShape_comp_matrixHom_diagonal [Field k] [CharZero k] [Module k W]
    {ρ : Representation k (GL (Fin n) k) W} {b : Module.Basis (Fin N) k W}
    {a : Fin N → Fin n → ℤ} (hb : ∀ j, b j ∈ weightSpace ρ (a j)) (μ : YoungDiagram)
    (t : Fin n → kˣ) :
    character (V := ↥(weylModuleOfShape k N μ).toSubmodule)
        ((weylRepOfShape k N μ).comp (ρ.matrixHom b)) (GeneralLinearGroup.diagonal t) =
      eval (fun j ↦ ((∏ i, t i ^ a j i : kˣ) : k)) (diagramSchurPoly N k μ) := by
  rw [character_comp_matrixHom_diagonal hb,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]

end Representation
