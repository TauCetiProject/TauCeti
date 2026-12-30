/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsGroupHom
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Comp
import TauCeti.RepresentationTheory.Character.Basic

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
composite at `diag(t)` is the character of `ψ` at the diagonal matrix of these monomials. The case
of a Weyl module is in `TauCeti.RepresentationTheory.ClassicalGroups.Composite.WeylModule`.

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

/-- Composing the standard representation of `GL N k` with a homomorphism `f` to `GL N k` gives the
representation of `f` on column vectors. -/
theorem MonoidHom.stdRep_comp_eq_ofGL {G k : Type*} [Monoid G] [CommSemiring k] {N : ℕ}
    (f : G →* GL (Fin N) k) :
    (stdRep k N).comp f = Representation.ofGL f :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ by simp [Matrix.toLin'_apply']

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
    rw [MonoidHom.stdRep_comp_eq_ofGL]
    exact (ρ.matrixHomEquiv b).isIntertwining' g

@[simp]
theorem equivStdRepComp_apply (v : V) : ρ.equivStdRepComp b v = b.equivFun v :=
  ρ.matrixHomEquiv_apply b v

variable (d : ℕ)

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

end CommSemiring

section CommRing

variable [CommRing k] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
  (b : Module.Basis (Fin N) k V) (d : ℕ)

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

end CommRing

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

variable {k W ι : Type*} {n : ℕ} [CommRing k] [AddCommGroup W] [Module k W] [Fintype ι]
  [DecidableEq ι] {ρ : Representation k (GL (Fin n) k) W} {b : Module.Basis ι k W}
  {a : ι → Fin n → ℤ}

/-- **The matrix form in a basis of weight vectors** of weights `a j` sends `diag(t)` to the
diagonal matrix with entries the monomials `t ^ a j`. -/
theorem matrixHom_diagonal (hb : ∀ j, b j ∈ weightSpace ρ (a j)) (t : Fin n → kˣ) :
    ρ.matrixHom b (GeneralLinearGroup.diagonal t) =
      GeneralLinearGroup.diagonal fun j ↦ ∏ i, t i ^ a j i := by
  refine Units.ext ?_
  rw [coe_matrixHom, GeneralLinearGroup.coe_diagonal_apply, b.toMatrix_eq_diagonal_iff]
  intro j
  rw [apply_of_mem_weightSpace (hb j), weightChar_apply, torusCharacter_def]

/-- **The torus character of a composite**: if `b` consists of weight vectors of `ρ`, of weights
`a j`, then the character of the composite of `ψ` with the matrix form of `ρ` at `diag(t)` is the
character of `ψ` at the diagonal matrix of the monomials `t ^ a j`. The representation `ψ` may have
coefficients in another ring `R`. -/
theorem character_comp_matrixHom_diagonal {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    (hb : ∀ j, b j ∈ weightSpace ρ (a j)) (ψ : Representation R (GL ι k) U) (t : Fin n → kˣ) :
    character (ψ.comp (ρ.matrixHom b)) (GeneralLinearGroup.diagonal t) =
      ψ.character (GeneralLinearGroup.diagonal fun j ↦ ∏ i, t i ^ a j i) := by
  rw [character_comp, Function.comp_apply, matrixHom_diagonal hb t]

end Representation
