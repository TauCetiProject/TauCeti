/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.RingQuot
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.CoefficientRing

import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The localized Serre presentation

The quantum factorials at each simple-root parameter are units in the Serre coefficient
ring. The divided-power Serre relations therefore define a quotient over this ring.
Scalar extension along evaluation at a generic parameter identifies this quotient with
the field-valued Serre presentation, generator for generator.

The relations use the divided-power convention of G. Lusztig, *Introduction to Quantum
Groups*, §3.1.
-/

public section

noncomputable section

open scoped DirectSum TensorProduct Ring

namespace TauCeti

open FreeAlgebra
open QuantizedEnvelopingAlgebra

namespace SerreCoefficientRing

local notation "Rₛ" => SerreCoefficientRing

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum I X Y)

/-- The divided-power Serre polynomial with coefficients in the localized parameter ring. -/
def serreSum {A : Type*} [Semiring A] [Algebra Rₛ A] (x : I → A) (i j : I) : A :=
  serreSumWithCoefficients D
    (fun n => (laurentEval (parameter ^ D.symmetrizer i) (laurentQuantumFactorial n))⁻¹ʳ) x i j

/-- The power coefficients in the localized Serre polynomial are the reciprocals of the
Laurent quantum factorials evaluated at the appropriate simple-root parameter. -/
theorem serreSum_def {A : Type*} [Semiring A] [Algebra Rₛ A] (x : I → A) (i j : I) :
    serreSum D x i j = serreSumWithCoefficients D
      (fun n => (laurentEval (parameter ^ D.symmetrizer i) (laurentQuantumFactorial n))⁻¹ʳ) x i j :=
  (rfl)

/-- The localized Serre polynomial is preserved by algebra maps. -/
@[simp]
theorem map_serreSum {A B : Type*} [Semiring A] [Semiring B] [Algebra Rₛ A] [Algebra Rₛ B]
    (φ : A →ₐ[Rₛ] B) (x : I → A) (i j : I) :
    φ (serreSum D x i j) = serreSum D (fun k => φ (x k)) i j :=
  map_serreSumWithCoefficients φ D _ x i j

section Evaluation

variable {K : Type*} [Field K] [Algebra Rₛ K]

local notation "v" => algebraMap Rₛ K (parameter : Rₛ)

private theorem algebraMap_inv_factorial (i : I) (n : ℕ) :
    algebraMap Rₛ K ((laurentEval (parameter ^ D.symmetrizer i)
      (laurentQuantumFactorial n))⁻¹ʳ) = (quantumFactorial (v ^ D.symmetrizer i) n)⁻¹ := by
  let f : Rₛ →ₐ[ℤ] K :=
    { algebraMap Rₛ K with
      commutes' := fun z => by
        have h : (algebraMap Rₛ K).comp (algebraMap ℤ Rₛ) = algebraMap ℤ K := Subsingleton.elim _ _
        exact DFunLike.congr_fun h z }
  have hq := isGenericQuantumParameter_apply_parameter f
  have hf : specialize hq = f := algHom_ext (specialize_parameter hq)
  have hd := D.symmetrizer_pos i
  rw [(isUnit_laurentEval_laurentQuantumFactorial hd n).map_ringInverse, Ring.inverse_eq_inv]
  have h := specialize_laurentEval_laurentQuantumFactorial hq hd n
  rw [hf] at h
  exact congrArg Inv.inv h

/-- Over a field algebra, the localized Serre polynomial is the field-valued Serre polynomial
at the image of the parameter. -/
theorem serreSum_algebraMap {A : Type*} [Semiring A] [Algebra K A] [Algebra Rₛ A]
    [IsScalarTower Rₛ K A] (x : I → A) (i j : I) :
    serreSum D x i j = QuantizedEnvelopingAlgebra.serreSum D v x i j := by
  have hs (r : Rₛ) (a : A) : r • a = (algebraMap Rₛ K r) • a := by
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  simp only [serreSum_def, serreSumWithCoefficients_def,
    QuantizedEnvelopingAlgebra.serreSum_def, quantumDividedPower_def, hs, map_pow, map_neg,
    map_one, algebraMap_inv_factorial D]

end Evaluation

/-- Each localized Serre polynomial is identified with zero in the free algebra quotient. -/
inductive HalfSerreRelation (D : CartanDatum I X Y) : FreeAlgebra Rₛ I → FreeAlgebra Rₛ I → Prop
  | serre (i j : I) (hij : i ≠ j) : HalfSerreRelation D (serreSum D (ι Rₛ) i j) 0

/-- The quotient of the localized free algebra by the divided-power Serre relations. -/
abbrev HalfSerre := RingQuot (HalfSerreRelation D)

/-- The quotient map for the localized Serre presentation. -/
def halfSerreMk : FreeAlgebra Rₛ I →ₐ[Rₛ] HalfSerre D :=
  RingQuot.mkAlgHom Rₛ (HalfSerreRelation D)

/-- The simple generators of the localized Serre presentation. -/
def halfSerreGenerator (i : I) : HalfSerre D := halfSerreMk D (ι Rₛ i)

/-- The quotient map sends a free generator to the corresponding localized generator. -/
@[simp]
theorem halfSerreMk_ι (i : I) : halfSerreMk D (ι Rₛ i) = halfSerreGenerator D i := (rfl)

/-- Every element of the localized Serre presentation has a free-algebra representative. -/
theorem halfSerreMk_surjective : Function.Surjective (halfSerreMk D) :=
  RingQuot.mkAlgHom_surjective Rₛ (HalfSerreRelation D)

/-- The localized Serre polynomials vanish on the simple generators of the quotient. -/
theorem serreSum_halfSerreGenerator {i j : I} (hij : i ≠ j) :
    serreSum D (halfSerreGenerator D) i j = 0 := by
  have hm := RingQuot.mkAlgHom_rel Rₛ (HalfSerreRelation.serre (D := D) i j hij)
  have hm' : halfSerreMk D (serreSum D (ι Rₛ) i j) = halfSerreMk D 0 := hm
  simpa only [map_serreSum, halfSerreMk_ι, map_zero] using hm'

/-- Algebra maps out of the localized Serre quotient are determined by the simple generators. -/
@[ext]
theorem halfSerre_algHom_ext {A : Type*} [Semiring A] [Algebra Rₛ A]
    {f g : HalfSerre D →ₐ[Rₛ] A} (h : ∀ i, f (halfSerreGenerator D i) =
      g (halfSerreGenerator D i)) : f = g :=
  RingQuot.ringQuot_ext' _ f g (FreeAlgebra.hom_ext (funext h))

/-- A family satisfying the localized Serre relations defines an algebra map out of the
localized Serre quotient. -/
def halfSerreLift {A : Type*} [Semiring A] [Algebra Rₛ A] (x : I → A)
    (hx : ∀ i j, i ≠ j → serreSum D x i j = 0) : HalfSerre D →ₐ[Rₛ] A :=
  RingQuot.liftAlgHom Rₛ ⟨FreeAlgebra.lift Rₛ x, fun a b hab => by
    cases hab with
    | serre i j hij => simpa only [map_serreSum, lift_ι_apply, map_zero] using hx i j hij⟩

/-- On representatives, the lift is evaluation in the given family. -/
@[simp]
theorem halfSerreLift_halfSerreMk {A : Type*} [Semiring A] [Algebra Rₛ A] (x : I → A)
    (hx : ∀ i j, i ≠ j → serreSum D x i j = 0) (z : FreeAlgebra Rₛ I) :
    halfSerreLift D x hx (halfSerreMk D z) = FreeAlgebra.lift Rₛ x z :=
  RingQuot.liftAlgHom_mkAlgHom_apply Rₛ _ _ z

/-- The lift sends every simple generator to the corresponding given element. -/
@[simp]
theorem halfSerreLift_generator {A : Type*} [Semiring A] [Algebra Rₛ A] (x : I → A)
    (hx : ∀ i j, i ≠ j → serreSum D x i j = 0) (i : I) :
    halfSerreLift D x hx (halfSerreGenerator D i) = x i := by
  rw [← halfSerreMk_ι, halfSerreLift_halfSerreMk, lift_ι_apply]

/-- The submodule spanned by the simple-generator words of multidegree `ν`. -/
abbrev halfSerreGradedPiece (ν : I →₀ ℕ) : Submodule Rₛ (HalfSerre D) :=
  GradedAlgebra.wordSpan Rₛ (halfSerreGenerator D) (fun i => Finsupp.single i 1) ν

instance : SetLike.GradedMonoid (halfSerreGradedPiece D) :=
  GradedAlgebra.wordSpan_gradedMonoid _ _

/-- Each localized Serre multidegree piece is finitely generated over the coefficient ring. -/
instance (ν : I →₀ ℕ) : Module.Finite Rₛ (halfSerreGradedPiece D ν) :=
  GradedAlgebra.finite_wordSpan_single Rₛ _ ν

section Grading

open _root_.DirectSum

variable [DecidableEq I]

private def halfSerreDecompose : HalfSerre D →ₐ[Rₛ] ⨁ ν, halfSerreGradedPiece D ν :=
  let f (i : I) := of (fun ν => halfSerreGradedPiece D ν) (Finsupp.single i 1)
    ⟨halfSerreGenerator D i, GradedAlgebra.mem_wordSpan_self _ _ i⟩
  halfSerreLift D f fun i j hij => by
    have hf (k : I) : f k ∈ DirectSum.summand Rₛ (fun ν => halfSerreGradedPiece D ν)
        (Finsupp.single k 1) :=
      DirectSum.of_mem_summand _ _
    have hmem : serreSum D f i j ∈ DirectSum.summand Rₛ (fun ν => halfSerreGradedPiece D ν)
        (D.serreLength i j • Finsupp.single i 1 + Finsupp.single j 1) :=
      serreSumWithCoefficients_mem_graded D _ (hf i) (hf j)
    calc
      serreSum D f i j = of _ _ ⟨0, zero_mem _⟩ := by
        apply DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (halfSerreGradedPiece D) hmem
        simpa [f] using serreSum_halfSerreGenerator D hij
      _ = 0 := map_zero _

/-- The word spans form an internal direct sum over the localized coefficient ring. -/
theorem isInternal_halfSerreGradedPiece : DirectSum.IsInternal (halfSerreGradedPiece D) :=
  GradedAlgebra.isInternal_wordSpan_of_algHom _ _ (halfSerreDecompose D)
    (by
      apply halfSerre_algHom_ext
      intro i
      simp only [AlgHom.comp_apply, halfSerreDecompose, halfSerreLift_generator,
        DirectSum.coeAlgHom_of, AlgHom.id_apply])
    fun i => by
      simp only [halfSerreDecompose, halfSerreLift_generator]
      exact DirectSum.of_mem_summand (R := Rₛ) _ _

/-- The localized Serre quotient is graded by the positive root degree monoid. -/
instance : GradedAlgebra (halfSerreGradedPiece D) :=
  (isInternal_halfSerreGradedPiece D).gradedAlgebra

end Grading

section BaseChange

open Algebra.TensorProduct

variable {K : Type*} [Field K] [Algebra Rₛ K]

local notation "v" => algebraMap Rₛ K (parameter : Rₛ)

/-- The field-valued Serre quotient inherits scalars from the localized coefficient ring. -/
local instance : Algebra Rₛ (TauCeti.HalfSerre D v) := .compHom _ (algebraMap Rₛ K)
local instance : IsScalarTower Rₛ K (TauCeti.HalfSerre D v) := .of_algebraMap_eq' rfl

private def halfSerreSpecialize : HalfSerre D →ₐ[Rₛ] TauCeti.HalfSerre D v :=
  halfSerreLift D (TauCeti.halfSerreGenerator D v) fun _ _ hij => by
    rw [serreSum_algebraMap (K := K) D]
    exact TauCeti.serreSum_halfSerreGenerator D v hij

private def halfSerreSpecializeInv : TauCeti.HalfSerre D v →ₐ[K] K ⊗[Rₛ] HalfSerre D :=
  TauCeti.halfSerreLift D v (fun i => (1 : K) ⊗ₜ[Rₛ] halfSerreGenerator D i) fun i j hij => by
    have h := congrArg (Algebra.TensorProduct.includeRight :
        HalfSerre D →ₐ[Rₛ] K ⊗[Rₛ] HalfSerre D) (serreSum_halfSerreGenerator D hij)
    rw [map_serreSum, map_zero] at h
    exact (serreSum_algebraMap (K := K) D _ i j).symm.trans h

/-- Specializing the localized Serre quotient gives the Serre presentation at every generic
field parameter. This comparison uses the evaluation map from the localized coefficient ring. -/
def halfSerreBaseChangeEquiv : K ⊗[Rₛ] HalfSerre D ≃ₐ[K] TauCeti.HalfSerre D v :=
  AlgEquiv.ofAlgHom (AlgHom.liftEquiv Rₛ K _ _ (halfSerreSpecialize D))
    (halfSerreSpecializeInv D)
    (by
      apply TauCeti.halfSerre_algHom_ext
      intro i
      simp [halfSerreSpecializeInv, halfSerreSpecialize])
    (by
      apply Algebra.TensorProduct.ext_ring
      apply halfSerre_algHom_ext
      intro i
      simp [halfSerreSpecializeInv, halfSerreSpecialize])

/-- The comparison sends a pure tensor of a simple generator to the corresponding scaled
generator. -/
@[simp]
theorem halfSerreBaseChangeEquiv_tmul_generator (a : K) (i : I) :
    halfSerreBaseChangeEquiv D (a ⊗ₜ[Rₛ] halfSerreGenerator D i) =
      a • TauCeti.halfSerreGenerator D v i := by
  simp [halfSerreBaseChangeEquiv, halfSerreSpecialize]

/-- The inverse comparison sends a field-valued generator to the scalar extension of the
localized generator. -/
@[simp]
theorem halfSerreBaseChangeEquiv_symm_generator (i : I) :
    (halfSerreBaseChangeEquiv (K := K) D).symm (TauCeti.halfSerreGenerator D v i) =
      (1 : K) ⊗ₜ[Rₛ] halfSerreGenerator D i := by
  apply (halfSerreBaseChangeEquiv D).injective
  simp

private theorem halfSerreBaseChangeEquiv_word (l : List I) :
    halfSerreBaseChangeEquiv D ((1 : K) ⊗ₜ[Rₛ] (l.map (halfSerreGenerator D)).prod) =
      (l.map (TauCeti.halfSerreGenerator D v)).prod := by
  let f : HalfSerre D →ₐ[Rₛ] TauCeti.HalfSerre D v :=
    ((halfSerreBaseChangeEquiv D).toAlgHom.restrictScalars Rₛ).comp includeRight
  have hf (i : I) : f (halfSerreGenerator D i) = TauCeti.halfSerreGenerator D v i := by
    simp [f]
  exact (map_list_prod f _).trans (by simp only [List.map_map, Function.comp_def, hf])

/-- The comparison carries the scalar extension of each localized multidegree submodule to the
corresponding field-valued multidegree submodule. -/
theorem map_halfSerreGradedPiece_baseChange (ν : I →₀ ℕ) :
    ((halfSerreGradedPiece D ν).baseChange K).map (halfSerreBaseChangeEquiv D).toLinearMap =
      TauCeti.halfSerreGradedPiece D v ν := by
  simp only [halfSerreGradedPiece, TauCeti.halfSerreGradedPiece, GradedAlgebra.wordSpan_def,
    Submodule.baseChange_span, Submodule.map_span, Set.image_image]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, (halfSerreBaseChangeEquiv_word D l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, halfSerreBaseChangeEquiv_word D l⟩

/-- Scalar extension commutes with the localized Serre presentation on every multidegree,
including along maps that have a nonzero kernel. -/
def halfSerreGradedPieceBaseChangeEquiv [DecidableEq I] (ν : I →₀ ℕ) :
    K ⊗[Rₛ] halfSerreGradedPiece D ν ≃ₗ[K] TauCeti.halfSerreGradedPiece D v ν :=
  (LinearEquiv.ofBijective ((halfSerreGradedPiece D ν).toBaseChange K)
      (DirectSum.IsInternal.toBaseChange_bijective (halfSerreGradedPiece D)
        (isInternal_halfSerreGradedPiece D) ν)).trans
    (((halfSerreBaseChangeEquiv D).toLinearEquiv.submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (map_halfSerreGradedPiece_baseChange D ν)))

/-- On a homogeneous pure tensor, the comparison on the piece agrees with the algebra
comparison. -/
@[simp]
theorem halfSerreGradedPieceBaseChangeEquiv_tmul [DecidableEq I] {ν : I →₀ ℕ}
    (a : K) (x : halfSerreGradedPiece D ν) :
    (halfSerreGradedPieceBaseChangeEquiv D ν (a ⊗ₜ[Rₛ] x) :
        TauCeti.HalfSerre D v) = halfSerreBaseChangeEquiv D (a ⊗ₜ[Rₛ] (x : HalfSerre D)) := by
  simp only [halfSerreGradedPieceBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofBijective_apply, LinearEquiv.submoduleMap_apply,
    Submodule.coe_toBaseChange_tmul, AlgEquiv.toLinearEquiv_apply]

end BaseChange

end SerreCoefficientRing

end TauCeti
