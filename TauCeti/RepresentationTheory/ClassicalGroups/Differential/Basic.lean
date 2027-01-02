/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Submodule
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.OfPoints.Differential
public import TauCeti.Algebra.Lie.DirectSum
import TauCeti.Algebra.Lie.Faithful
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-!
# The differential of a rational representation of `GL n ℂ`

A rational representation `ρ` of `GL n ℂ` (`TauCeti.IsRationalRep`), whose matrix entries are
polynomials in the entries of `g` divided by powers of `det g`, is the same thing as a
representation of the algebraic group `GLₙ`: a comodule over its coordinate Hopf algebra `O(GLₙ)`.
This file constructs that comodule, `TauCeti.IsRationalRep.comodule`, characterizes it as the
unique comodule on which each invertible matrix `g` acts by `ρ g`, and differentiates it at the
identity. Since the tangent Lie algebra of `GLₙ` is the matrix Lie algebra
(`TauCeti.GeneralLinear.tangentLieEquivMatrix`), this gives the differential

`dρ : 𝔤𝔩ₙ(ℂ) →ₗ⁅ℂ⁆ End W`,

`TauCeti.IsRationalRep.differential`, a representation of the Lie algebra of `n × n` complex
matrices. The construction is algebraic: it differentiates the matrix coefficients of `ρ`, viewed
as elements of `O(GLₙ)`, at the identity, and needs no topology on `W`. On the standard
representation `ℂⁿ` it is matrix multiplication (`TauCeti.IsRationalRep.differential_stdRep`).

Because `GLₙ` is connected and `ℂ` is algebraically closed of characteristic zero, the differential
loses nothing that the subspace and morphism structure of `ρ` sees: a subspace is
`ρ`-invariant exactly when it is `dρ`-stable, a vector is `ρ`-fixed exactly when `dρ` kills it, and
a linear map intertwines two rational representations exactly when it intertwines their
differentials. These statements let the representation theory of the Lie algebra `𝔤𝔩ₙ` be applied
to rational representations of the group, and conversely.

## Main definitions

* `TauCeti.IsRationalRep.comodule`: the `O(GLₙ)`-comodule of a rational representation.
* `TauCeti.IsRationalRep.differential`: the differential of a rational representation, a Lie
  algebra representation of `𝔤𝔩ₙ(ℂ)`.

## Main results

* `TauCeti.isRationalRep_iff_hasCoefficientsIn_pointFunctions`: the rational representations are
  those with coefficients in the coordinate functions of `GLₙ`.
* `TauCeti.IsRationalRep.basePointsRepresentation_comodule`: each invertible matrix `g` acts on
  the comodule by `ρ g`; `TauCeti.IsRationalRep.eq_comodule`: no other comodule structure does.
* `TauCeti.IsRationalRep.apply_differential_apply`: the differential is covariant for conjugation,
  `ρ(g) dρ(X) w = dρ(g X g⁻¹) ρ(g) w`.
* `TauCeti.IsRationalRep.differential_stdRep`: the standard representation differentiates to
  matrix multiplication.
* `TauCeti.IsRationalRep.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential`: the
  invariant subspaces of `ρ` are the subspaces stable under `dρ`.
* `TauCeti.IsRationalRep.isIrreducible_differential`: an irreducible rational representation is
  irreducible for `𝔤𝔩ₙ`.
* `TauCeti.IsRationalRep.lift_differential_apply_of_mem_center`: a central element of `U(𝔤𝔩ₙ)` with
  a nonzero eigenvector in an irreducible rational representation acts everywhere by the eigenvalue.
* `TauCeti.IsRationalRep.mem_invariants_iff_forall_differential_apply_eq_zero`: the invariants of
  `ρ` are the vectors killed by `dρ`.
* `TauCeti.IsRationalRep.isIntertwiningMap_iff_forall_map_differential`: the intertwiners of two
  rational representations are the intertwiners of their differentials.
* `TauCeti.IsRationalRep.map_lift_differential_apply`: they also intertwine the actions of the
  universal enveloping algebra `U(𝔤𝔩ₙ)`.
* `TauCeti.IsRationalRep.lieModuleEquivOfEquiv`: an equivalence of rational representations is an
  isomorphism of the differentiated `𝔤𝔩ₙ`-modules.
* `TauCeti.IsRationalRep.differential_tprod`: the differential of a tensor product of rational
  representations is the tensor product of their differentials, `dρ X ⊗ 1 + 1 ⊗ dσ X`.
* `TauCeti.IsRationalRep.tprodLieModuleEquiv`: isomorphisms of `𝔤𝔩ₙ`-modules out of two
  differentiated rational representations tensor to one out of their differentiated tensor
  product.
* `TauCeti.IsRationalRep.differential_directSum` and
  `TauCeti.IsRationalRep.directSumLieModuleEquiv`: the same for finite direct sums.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, Chapters 2 and 7.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 10.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
-/

public section

open WithConv TensorProduct

open scoped DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

namespace IsRationalRep

open GeneralLinear

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **Rational representations have coefficients in the coordinate functions of `GLₙ`.** -/
theorem _root_.TauCeti.isRationalRep_iff_hasCoefficientsIn_pointFunctions :
    IsRationalRep ρ ↔ ρ.HasCoefficientsIn
      (HopfAlgebra.pointFunctions (pointsMulEquiv (R := ℂ) (A := ℂ) n).symm) := by
  have hfun : HopfAlgebra.pointFunctions (pointsMulEquiv (R := ℂ) (A := ℂ) n).symm =
      Matrix.GeneralLinearGroup.rationalFunctions ℂ n := by
    ext a
    rw [HopfAlgebra.mem_pointFunctions,
      mem_rationalFunctions_iff_exists_generalLinearToPoint_apply_eq]
    simp only [pointsMulEquiv_symm_apply]
  rw [hfun, isRationalRep_iff_hasCoefficientsIn]

/-- A rational representation has coefficients in the coordinate functions of `GLₙ`. -/
theorem hasCoefficientsIn_pointFunctions (hρ : IsRationalRep ρ) : ρ.HasCoefficientsIn
    (HopfAlgebra.pointFunctions (pointsMulEquiv (R := ℂ) (A := ℂ) n).symm) :=
  isRationalRep_iff_hasCoefficientsIn_pointFunctions.mp hρ

/-- **The comodule of a rational representation.** A rational representation `ρ` of `GL n ℂ` is
a right comodule over the coordinate Hopf algebra `O(GLₙ)`: for a basis `b` of `W`, a vector `w`
coacts by `∑ᵢ bᵢ ⊗ cᵢ(w)`, where `cᵢ(w) ∈ O(GLₙ)` is the coordinate function
`g ↦ bᵢ*(ρ g w)`. This is the representation of the algebraic group `GLₙ` on which each invertible
matrix `g` acts by `ρ g` (`TauCeti.IsRationalRep.basePointsRepresentation_comodule`), and it does
not depend on the basis (`TauCeti.IsRationalRep.eq_comodule`). -/
@[instance_reducible]
noncomputable def comodule (hρ : IsRationalRep ρ) : Comodule ℂ (coordinateHopfAlgebra ℂ n) W :=
  hρ.hasCoefficientsIn_pointFunctions.comodule

/-- **The comodule of a rational representation integrates it**: the complex point of `GLₙ`
attached to `g` acts on `TauCeti.IsRationalRep.comodule` by `ρ g`. -/
theorem basePointsRepresentation_comodule (hρ : IsRationalRep ρ) (g : GL (Fin n) ℂ) :
    letI := hρ.comodule
    Comodule.basePointsRepresentation (H := coordinateHopfAlgebra ℂ n) W
      (generalLinearToPoint n g) = ρ g := by
  simpa only [pointsMulEquiv_symm_apply] using
    hρ.hasCoefficientsIn_pointFunctions.basePointsRepresentation_comodule g

/-- An invertible matrix `g` acts on `TauCeti.IsRationalRep.comodule` by `ρ g`. This is the simp
form of `TauCeti.IsRationalRep.basePointsRepresentation_comodule`. -/
@[simp]
theorem matrixAction_comodule (hρ : IsRationalRep ρ) (g : GL (Fin n) ℂ) :
    letI := hρ.comodule
    matrixAction W g = ρ g := by
  let _ := hρ.comodule
  rw [matrixAction_apply, hρ.basePointsRepresentation_comodule]

/-- Every complex point `p` of `GLₙ` acts on `TauCeti.IsRationalRep.comodule` by `ρ` of the
invertible matrix `p` names. -/
theorem basePointsRepresentation_comodule_eq_pointsMulEquiv (hρ : IsRationalRep ρ)
    (p : WithConv (coordinateHopfAlgebra ℂ n →ₐ[ℂ] ℂ)) :
    letI := hρ.comodule
    Comodule.basePointsRepresentation (H := coordinateHopfAlgebra ℂ n) W p =
      ρ (pointsMulEquiv n p) := by
  have h := basePointsRepresentation_comodule hρ (pointsMulEquiv n p)
  rwa [← pointsMulEquiv_symm_apply, MulEquiv.symm_apply_apply] at h

/-- **`TauCeti.IsRationalRep.comodule` is the only comodule integrating `ρ`**: every comodule
structure on `W` on which each complex point `g` of `GLₙ` acts by `ρ g` is
`TauCeti.IsRationalRep.comodule`. -/
theorem eq_comodule (hρ : IsRationalRep ρ) (c : Comodule ℂ (coordinateHopfAlgebra ℂ n) W)
    (hc : ∀ g : GL (Fin n) ℂ, letI := c
      Comodule.basePointsRepresentation (H := coordinateHopfAlgebra ℂ n) W
        (generalLinearToPoint n g) = ρ g) :
    c = hρ.comodule :=
  hρ.hasCoefficientsIn_pointFunctions.eq_comodule c fun g ↦ by
    simpa only [pointsMulEquiv_symm_apply] using hc g

/-- **The differential of a rational representation**: the representation `dρ` of the matrix Lie
algebra `𝔤𝔩ₙ(ℂ)` on `W` obtained by differentiating `TauCeti.IsRationalRep.comodule` at the
identity, through the identification `TauCeti.GeneralLinear.tangentLieEquivMatrix` of the tangent
Lie algebra of `GLₙ` with `n × n` matrices. In a basis, the matrix entries of `dρ X` are the
derivatives along `X` at the identity of the matrix coefficients of `ρ`. -/
noncomputable def differential (hρ : IsRationalRep ρ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W :=
  hρ.hasCoefficientsIn_pointFunctions.differential
    (tangentLieEquivMatrix (R := ℂ) (B := ℂ) n).symm

/-- The differential of a rational representation is the differential
`TauCeti.GeneralLinear.matrixDifferential` of its comodule. -/
theorem differential_eq_matrixDifferential (hρ : IsRationalRep ρ) :
    letI := hρ.comodule
    hρ.differential = matrixDifferential W := by
  let _ := hρ.comodule
  ext1 X
  rw [matrixDifferential_apply]
  exact hρ.hasCoefficientsIn_pointFunctions.differential_apply _ X

/-- A matrix acts through the differential as the tangent vector it names acts on the comodule
of the representation. -/
theorem differential_apply (hρ : IsRationalRep ρ) (X : Matrix (Fin n) (Fin n) ℂ) :
    letI := hρ.comodule
    hρ.differential X = Comodule.differential (R := ℂ) (H := coordinateHopfAlgebra ℂ n) (M := W)
      ((tangentLieEquivMatrix (R := ℂ) (B := ℂ) n).symm X) := by
  let _ := hρ.comodule
  rw [differential_eq_matrixDifferential, matrixDifferential_apply]

/-- **The differential is covariant for conjugation**: `ρ(g) dρ(X) w = dρ(g X g⁻¹) ρ(g) w`. -/
theorem apply_differential_apply (hρ : IsRationalRep ρ) (g : GL (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (w : W) :
    ρ g (hρ.differential X w) =
      hρ.differential ((g : Matrix (Fin n) (Fin n) ℂ) * X * (g⁻¹ : GL (Fin n) ℂ)) (ρ g w) := by
  let _ := hρ.comodule
  have h := matrixAction_mul_matrixDifferential_of_mul_eq W
    (Units.inv_mul_cancel_right ((g : Matrix (Fin n) (Fin n) ℂ) * X) g).symm
  rw [hρ.matrixAction_comodule, ← hρ.differential_eq_matrixDifferential] at h
  exact LinearMap.congr_fun h w

/-- **The standard representation differentiates to matrix multiplication**: a matrix `X` acts
on `ℂⁿ` through the differential of `TauCeti.stdRep` by `v ↦ X *ᵥ v`. -/
@[simp]
theorem differential_stdRep (h : IsRationalRep (stdRep ℂ n)) (X : Matrix (Fin n) (Fin n) ℂ) :
    h.differential X = Matrix.mulVecLin X := by
  have hc : h.comodule = standardComodule ℂ n := by
    refine (h.eq_comodule _ fun g ↦ LinearMap.ext fun v ↦ ?_).symm
    let _ := standardComodule ℂ n
    rw [basePointsRepresentation_eq_mulVec, pointToGeneralLinear_generalLinearToPoint,
      stdRep_apply_apply]
  rw [differential_eq_matrixDifferential, hc, matrixDifferential_standardComodule]

/-- **The invariant subspaces of a rational representation are the `𝔤𝔩ₙ`-stable subspaces**:
a subspace is preserved by every `ρ g` exactly when it is preserved by every `dρ X`. -/
theorem mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential (hρ : IsRationalRep ρ)
    (U : Submodule ℂ W) :
    U ∈ Representation.invtSubmodule ρ ↔
      ∀ X, U ∈ Module.End.invtSubmodule (hρ.differential X) :=
  hρ.hasCoefficientsIn_pointFunctions.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra ℂ n) U

/-- **An irreducible rational representation is irreducible for `𝔤𝔩ₙ`**: through its
differential, an irreducible rational representation is an irreducible module over the matrix Lie
algebra `𝔤𝔩ₙ(ℂ)`. -/
theorem isIrreducible_differential (hρ : IsRationalRep ρ) [ρ.IsIrreducible] :
    letI := LieRingModule.compLieHom W hρ.differential
    LieModule.IsIrreducible ℂ (Matrix (Fin n) (Fin n) ℂ) W :=
  (hρ.hasCoefficientsIn_pointFunctions.isIrreducible_iff_isIrreducible_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra ℂ n)).mp inferInstance

/-- **An eigenvalue of a central element on an irreducible rational representation extends from one
vector to all.** If a central element `z` of `U(𝔤𝔩ₙ)` acts by the scalar `c` on one nonzero vector
of an irreducible rational representation, through its differential, then it acts by `c` on every
vector. -/
theorem lift_differential_apply_of_mem_center (hρ : IsRationalRep ρ) [ρ.IsIrreducible]
    {z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)} (hz : z ∈ Subalgebra.center ℂ _)
    {c : ℂ} {w : W} (hw0 : w ≠ 0)
    (hw : UniversalEnvelopingAlgebra.lift ℂ hρ.differential z w = c • w) (v : W) :
    UniversalEnvelopingAlgebra.lift ℂ hρ.differential z v = c • v := by
  let _ := LieRingModule.compLieHom W hρ.differential
  let _ := LieModule.compLieHom W hρ.differential
  have _ := hρ.isIrreducible_differential
  have h := UniversalEnvelopingAlgebra.representation_eq_smul_of_mem_center_of_lieSpan_eq_top
    ℂ (Matrix (Fin n) (Fin n) ℂ) W hz (S := {w}) (c := c)
  rw [UniversalEnvelopingAlgebra.representation_def, LieModule.toEnd_compLieHom_moduleEnd] at h
  exact h (by simpa using hw) (lieSpan_singleton_eq_top_of_ne_zero hw0) v

/-- **The invariants of a rational representation are the vectors killed by `𝔤𝔩ₙ`**: a vector
is fixed by every `ρ g` exactly when every `dρ X` sends it to zero. -/
theorem mem_invariants_iff_forall_differential_apply_eq_zero (hρ : IsRationalRep ρ) (w : W) :
    w ∈ ρ.invariants ↔ ∀ X, hρ.differential X w = 0 :=
  hρ.hasCoefficientsIn_pointFunctions.mem_invariants_iff_forall_differential_apply_eq_zero _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra ℂ n) w

section Intertwining

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin n) ℂ) V}

/-- **Intertwiners of rational representations are the `𝔤𝔩ₙ`-intertwiners.** A linear map
between rational representations of `GL n ℂ` commutes with the group actions exactly when it
commutes with their differentials. -/
theorem isIntertwiningMap_iff_forall_map_differential (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    (f : W →ₗ[ℂ] V) :
    Representation.IsIntertwiningMap ρ σ f ↔
      ∀ X w, f (hρ.differential X w) = hσ.differential X (f w) :=
  hρ.hasCoefficientsIn_pointFunctions.isIntertwiningMap_iff_forall_map_differential
    hσ.hasCoefficientsIn_pointFunctions _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra ℂ n) f

/-- **Intertwiners of rational representations intertwine the enveloping-algebra actions** of
their differentials: a linear map commuting with the actions of `GL n ℂ` commutes with the action
of every element of `U(𝔤𝔩ₙ)`. -/
theorem map_lift_differential_apply (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    {f : W →ₗ[ℂ] V} (hf : Representation.IsIntertwiningMap ρ σ f)
    (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) (w : W) :
    f (UniversalEnvelopingAlgebra.lift ℂ hρ.differential u w) =
      UniversalEnvelopingAlgebra.lift ℂ hσ.differential u (f w) := by
  have hd := (hρ.isIntertwiningMap_iff_forall_map_differential hσ f).mp hf
  induction u using UniversalEnvelopingAlgebra.induction_ι generalizing w with
  | ι X => simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using hd X w
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]

/-- **Equivalent rational representations have isomorphic differentials**: an equivalence of
rational representations of `GL n ℂ` is an isomorphism between the `𝔤𝔩ₙ`-modules given by their
differentials. -/
noncomputable def lieModuleEquivOfEquiv (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    (φ : ρ.Equiv σ) :
    letI := LieRingModule.compLieHom W hρ.differential
    letI := LieRingModule.compLieHom V hσ.differential
    W ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ V :=
  hρ.hasCoefficientsIn_pointFunctions.equivLieModuleEquiv hσ.hasCoefficientsIn_pointFunctions _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra ℂ n) φ

/-- `TauCeti.IsRationalRep.lieModuleEquivOfEquiv` is the given equivalence. -/
@[simp]
theorem lieModuleEquivOfEquiv_apply (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    (φ : ρ.Equiv σ) (w : W) :
    lieModuleEquivOfEquiv hρ hσ φ w = φ w :=
  hρ.hasCoefficientsIn_pointFunctions.equivLieModuleEquiv_apply hσ.hasCoefficientsIn_pointFunctions
    _ (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra ℂ n) φ w

end Intertwining

section TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin n) ℂ) V}

/-- **The comodule of a tensor product of rational representations** is the diagonal tensor
product (`TauCeti.Comodule.tensor`) of their comodules. -/
theorem comodule_tprod (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) :
    (hρ.tprod hσ).comodule =
      (letI := hρ.comodule; letI := hσ.comodule
        Comodule.tensor ℂ (coordinateHopfAlgebra ℂ n) W V) :=
  hρ.hasCoefficientsIn_pointFunctions.comodule_tprod hσ.hasCoefficientsIn_pointFunctions

/-- **The differential of a tensor product of rational representations** is the tensor product
of their differentials, `d(ρ ⊗ σ) X = dρ X ⊗ 1 + 1 ⊗ dσ X`: differentiating carries the tensor
product of representations of `GL n ℂ` to the tensor product of representations of `𝔤𝔩ₙ(ℂ)`. -/
theorem differential_tprod (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (hρ.tprod hσ).differential X =
      (hρ.differential X).rTensor V + (hσ.differential X).lTensor W :=
  hρ.hasCoefficientsIn_pointFunctions.differential_tprod hσ.hasCoefficientsIn_pointFunctions _ X

/-- **The differential of a tensor product of rational representations** acts by the Leibniz
rule: `d(ρ ⊗ σ) X (w ⊗ v) = dρ X w ⊗ v + w ⊗ dσ X v`. -/
theorem differential_tprod_tmul (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    (X : Matrix (Fin n) (Fin n) ℂ) (w : W) (v : V) :
    (hρ.tprod hσ).differential X (w ⊗ₜ v) =
      hρ.differential X w ⊗ₜ v + w ⊗ₜ hσ.differential X v :=
  hρ.hasCoefficientsIn_pointFunctions.differential_tprod_tmul hσ.hasCoefficientsIn_pointFunctions
    _ X w v

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule (Matrix (Fin n) (Fin n) ℂ) M]
  [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) M] [AddCommGroup N] [Module ℂ N]
  [LieRingModule (Matrix (Fin n) (Fin n) ℂ) N] [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) N]

/-- **Differentiation preserves tensor products of `𝔤𝔩ₙ`-modules**: isomorphisms of `𝔤𝔩ₙ`-modules
`e₁ : W ≅ M` and `e₂ : V ≅ N`, the sources carrying the differentials of rational
representations `ρ` and `σ`, tensor to an isomorphism `W ⊗ V ≅ M ⊗ N` whose source carries the
differential of `ρ ⊗ σ` and whose target carries the tensor product `𝔤𝔩ₙ`-module structure. -/
noncomputable def tprodLieModuleEquiv (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    (e₁ : letI := LieRingModule.compLieHom W hρ.differential
      W ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ M)
    (e₂ : letI := LieRingModule.compLieHom V hσ.differential
      V ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ N) :
    letI := LieRingModule.compLieHom (W ⊗[ℂ] V) (hρ.tprod hσ).differential
    W ⊗[ℂ] V ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ M ⊗[ℂ] N :=
  -- The linear equivalences underlying `e₁` and `e₂` are extracted with the `𝔤𝔩ₙ`-module
  -- structures of the factors in scope only locally, so that they never compete with the
  -- structure on the tensor product.
  let f₁ : W ≃ₗ[ℂ] M := letI := LieRingModule.compLieHom W hρ.differential; e₁.toLinearEquiv
  let f₂ : V ≃ₗ[ℂ] N := letI := LieRingModule.compLieHom V hσ.differential; e₂.toLinearEquiv
  -- On `W ⊗ V` with the Lie tensor product structure of the factors, the bracket is
  -- `dρ X ⊗ 1 + 1 ⊗ dσ X`, which Mathlib's `TensorProduct.LieModule.map` respects.
  have hf (X : Matrix (Fin n) (Fin n) ℂ) (t : W ⊗[ℂ] V) :
      TensorProduct.congr f₁ f₂ (((hρ.differential X).rTensor V +
        (hσ.differential X).lTensor W) t) = ⁅X, TensorProduct.congr f₁ f₂ t⁆ :=
    letI := LieRingModule.compLieHom W hρ.differential
    letI := LieRingModule.compLieHom V hσ.differential
    haveI := LieModule.compLieHom W hρ.differential
    haveI := LieModule.compLieHom V hσ.differential
    (TensorProduct.LieModule.map e₁.toLieModuleHom e₂.toLieModuleHom).map_lie X t
  letI := LieRingModule.compLieHom (W ⊗[ℂ] V) (hρ.tprod hσ).differential
  { TensorProduct.congr f₁ f₂ with
    map_lie' := fun {X t} ↦ by
      simp only [LieRingModule.compLieHom_apply, Module.End.lie_apply, AddHom.toFun_eq_coe,
        LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap]
      rw [differential_tprod hρ hσ, hf] }

/-- `TauCeti.IsRationalRep.tprodLieModuleEquiv` acts on pure tensors factorwise. -/
@[simp]
theorem tprodLieModuleEquiv_tmul (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    (e₁ : letI := LieRingModule.compLieHom W hρ.differential
      W ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ M)
    (e₂ : letI := LieRingModule.compLieHom V hσ.differential
      V ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ N) (w : W) (v : V) :
    tprodLieModuleEquiv hρ hσ e₁ e₂ (w ⊗ₜ v) = e₁ w ⊗ₜ e₂ v :=
  (rfl)

end TensorProduct

section DirectSum

variable {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {σ : ∀ i, Representation ℂ (GL (Fin n) ℂ) (V i)}

/-- **The differential of a finite direct sum of rational representations** is the direct sum of
their differentials: differentiating carries direct sums of representations of `GL n ℂ` to direct
sums of representations of `𝔤𝔩ₙ(ℂ)`. -/
theorem differential_directSum (h : ∀ i, IsRationalRep (σ i)) (X : Matrix (Fin n) (Fin n) ℂ) :
    (IsRationalRep.directSum h).differential X = DirectSum.lmap fun i ↦ (h i).differential X := by
  classical
  refine DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun v ↦ ?_
  -- Each inclusion of a summand intertwines the group actions, hence the differentials.
  have hi : Representation.IsIntertwiningMap (σ i) (Representation.directSum σ)
      (DirectSum.lof ℂ ι V i) :=
    ⟨fun g w ↦ by rw [Representation.directSum_apply, DirectSum.lmap_lof]⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lmap_lof,
    ((h i).isIntertwiningMap_iff_forall_map_differential (IsRationalRep.directSum h) _).mp hi]

variable {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  [∀ i, LieRingModule (Matrix (Fin n) (Fin n) ℂ) (M i)]

/-- **Differentiation preserves finite direct sums of `𝔤𝔩ₙ`-modules**: isomorphisms of
`𝔤𝔩ₙ`-modules `e i : V i ≅ M i`, each source carrying the differential of a rational representation
`σ i`, sum to an isomorphism `⨁ i, V i ≅ ⨁ i, M i` whose source carries the differential of the
direct sum of the `σ i` and whose target carries the direct sum `𝔤𝔩ₙ`-module structure. -/
noncomputable def directSumLieModuleEquiv (h : ∀ i, IsRationalRep (σ i))
    (e : ∀ i, letI := LieRingModule.compLieHom (V i) (h i).differential
      V i ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ M i) :
    letI := LieRingModule.compLieHom (⨁ i, V i) (IsRationalRep.directSum h).differential
    (⨁ i, V i) ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ ⨁ i, M i :=
  -- As in `TauCeti.IsRationalRep.tprodLieModuleEquiv`, the underlying linear equivalence is
  -- extracted with the `𝔤𝔩ₙ`-module structures of the summands in scope only locally.
  let f : (⨁ i, V i) ≃ₗ[ℂ] ⨁ i, M i :=
    letI (i : ι) := LieRingModule.compLieHom (V i) (h i).differential
    (DirectSum.lieModuleEquivCongrRight e).toLinearEquiv
  -- On `⨁ i, V i` with the Lie direct sum structure of the summands, the bracket is
  -- `⨁ i, dσᵢ X`, which `DirectSum.lieModuleEquivCongrRight` respects.
  have hf (X : Matrix (Fin n) (Fin n) ℂ) (t : ⨁ i, V i) :
      f (DirectSum.lmap (fun i ↦ (h i).differential X) t) = ⁅X, f t⁆ :=
    letI (i : ι) := LieRingModule.compLieHom (V i) (h i).differential
    (DirectSum.lieModuleEquivCongrRight e).map_lie X t
  letI := LieRingModule.compLieHom (⨁ i, V i) (IsRationalRep.directSum h).differential
  { f with
    map_lie' := fun {X t} ↦ by
      simp only [LieRingModule.compLieHom_apply, Module.End.lie_apply, AddHom.toFun_eq_coe,
        LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap]
      rw [differential_directSum h, hf] }

/-- `TauCeti.IsRationalRep.directSumLieModuleEquiv` acts componentwise. -/
@[simp]
theorem directSumLieModuleEquiv_apply (h : ∀ i, IsRationalRep (σ i))
    (e : ∀ i, letI := LieRingModule.compLieHom (V i) (h i).differential
      V i ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ M i) (t : ⨁ i, V i) (i : ι) :
    directSumLieModuleEquiv h e t i = e i (t i) :=
  letI (i : ι) := LieRingModule.compLieHom (V i) (h i).differential
  DirectSum.lieModuleEquivCongrRight_apply e t i

end DirectSum

end IsRationalRep

end TauCeti
