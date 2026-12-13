/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Cyclotomic.Finite
public import TauCeti.Algebra.NilHecke.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.Algebra.DirectSum.Component
import TauCeti.RingTheory.TwoSidedIdeal.Homogeneous

/-!
# Degrees in cyclotomic nilHecke algebras

The cyclotomic nilHecke algebra inherits the integer grading with dots of degree two
and divided differences of degree minus two. Its degree pieces are spanned by bounded
dot monomials followed by reduced crossing products of exactly that degree. In particular,
the grading is supported in the interval from `-2 * choose n 2` to `2 * n * (ℓ - 1)`.
The bounds include zero strands and level zero and hold over every commutative ring.

The finite homogeneous spanning sets supply the degreewise finite generation needed for
cyclotomic graded dimensions. No independence of the bounded spanning family is claimed.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the grading of nilHecke algebras.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for cyclotomic quotients.

The quotient grading uses `TwoSidedIdeal.homogeneous_span` and
`TauCeti.GradedAlgebra.isInternal_map`, as in the coloured cyclotomic grading.
-/

public section

noncomputable section

namespace TauCeti

variable {R : Type*} [CommRing R] {n ℓ : ℕ}

/-- The cyclotomic nilHecke ideal is homogeneous, since every generating dot power has
degree `2 * ℓ`. -/
theorem NilHeckeAlgebra.isHomogeneous_cyclotomicIdeal :
    (cyclotomicIdeal R n ℓ).asIdeal.IsHomogeneous (gradedPiece R n) := by
  rw [cyclotomicIdeal_def]
  apply TwoSidedIdeal.homogeneous_span
  rintro _ ⟨i, rfl⟩
  exact ⟨_, SetLike.pow_mem_graded ℓ (x_mem_gradedPiece i)⟩

namespace CyclotomicNilHeckeAlgebra

open NilHeckeAlgebra MvPolynomial

/-- The image of the degree-`j` piece of the nilHecke algebra in its cyclotomic quotient. -/
def gradedPiece (R : Type*) [CommRing R] (n ℓ : ℕ) (j : ℤ) :
    Submodule R (CyclotomicNilHeckeAlgebra R n ℓ) :=
  (NilHeckeAlgebra.gradedPiece R n j).map mkAlgHom.toLinearMap

/-- The quotient homogeneous piece is the image of the ambient homogeneous piece. -/
theorem gradedPiece_def (j : ℤ) :
    gradedPiece R n ℓ j =
      (NilHeckeAlgebra.gradedPiece R n j).map mkAlgHom.toLinearMap := (rfl)

/-- A homogeneous cyclotomic element has a representative of the same degree. -/
@[simp]
theorem mem_gradedPiece_iff {j : ℤ} {a : CyclotomicNilHeckeAlgebra R n ℓ} :
    a ∈ gradedPiece R n ℓ j ↔
      ∃ b ∈ NilHeckeAlgebra.gradedPiece R n j, mkAlgHom b = a :=
  Submodule.mem_map

/-- The quotient map preserves degrees. -/
theorem mkAlgHom_mem_gradedPiece {j : ℤ} {a : NilHeckeAlgebra R n}
    (ha : a ∈ NilHeckeAlgebra.gradedPiece R n j) :
    mkAlgHom (ℓ := ℓ) a ∈ gradedPiece R n ℓ j :=
  Submodule.mem_map.mpr ⟨a, ha, rfl⟩

/-- Multiplication in the cyclotomic quotient adds degrees. -/
instance : SetLike.GradedMonoid (gradedPiece R n ℓ) where
  one_mem := by
    simpa using mkAlgHom_mem_gradedPiece (ℓ := ℓ)
      (SetLike.one_mem_graded (NilHeckeAlgebra.gradedPiece R n))
  mul_mem _ _ _ _ hx hy := by
    obtain ⟨a, ha, rfl⟩ := mem_gradedPiece_iff.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_gradedPiece_iff.mp hy
    simpa only [← map_mul] using mkAlgHom_mem_gradedPiece (ℓ := ℓ)
      (SetLike.mul_mem_graded ha hb)

/-- The quotient pieces form an integer grading. -/
instance instGradedAlgebra : GradedAlgebra (gradedPiece R n ℓ) := by
  have hker : RingHom.ker (mkAlgHom (R := R) (n := n) (ℓ := ℓ) :
      NilHeckeAlgebra R n →+* CyclotomicNilHeckeAlgebra R n ℓ) =
      (cyclotomicIdeal R n ℓ).asIdeal := by
    ext a
    simp only [RingHom.mem_ker, RingHom.coe_coe, mkAlgHom_eq_zero_iff, TwoSidedIdeal.mem_asIdeal]
  apply DirectSum.IsInternal.gradedAlgebra
  simpa only [← gradedPiece_def] using
    (TauCeti.GradedAlgebra.isInternal_map (NilHeckeAlgebra.gradedPiece R n)
      mkAlgHom mkAlgHom_surjective (hker ▸ isHomogeneous_cyclotomicIdeal))

/-- The graded quotient map to the cyclotomic nilHecke algebra. -/
def mkGradedAlgHom : NilHeckeAlgebra.gradedPiece R n →ₐᵍ[R] gradedPiece R n ℓ where
  __ := mkAlgHom
  map_mem := mkAlgHom_mem_gradedPiece

@[simp]
theorem mkGradedAlgHom_toAlgHom :
    (mkGradedAlgHom (R := R) (n := n) (ℓ := ℓ)).toAlgHom = mkAlgHom := (rfl)

@[simp]
theorem mkGradedAlgHom_apply (a : NilHeckeAlgebra R n) :
    mkGradedAlgHom (ℓ := ℓ) a = mkAlgHom a := (rfl)

section Lift

variable {B : Type*} [Semiring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]

/-- Graded maps out of a cyclotomic quotient are determined by their composites with the
quotient map. -/
@[ext high]
theorem gradedAlgHom_ext {f g : gradedPiece R n ℓ →ₐᵍ[R] ℬ}
    (h : f.comp mkGradedAlgHom = g.comp mkGradedAlgHom) : f = g := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply hom_ext
  simpa only [GradedAlgHom.comp_toAlgHom, mkGradedAlgHom_toAlgHom] using
    congrArg GradedAlgHom.toAlgHom h

variable (f : NilHeckeAlgebra.gradedPiece R n →ₐᵍ[R] ℬ)
  (h : ∀ i, f (x i) ^ ℓ = 0)

/-- A graded representation satisfying the cyclotomic relations descends to a graded
representation of the cyclotomic quotient. -/
def liftGraded : gradedPiece R n ℓ →ₐᵍ[R] ℬ where
  __ := lift f.toAlgHom h
  map_mem := by
    intro d x hx
    obtain ⟨a, ha, rfl⟩ := mem_gradedPiece_iff.mp hx
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lift_mkAlgHom,
      GradedAlgHom.coe_toAlgHom] using f.map_mem ha

@[simp]
theorem liftGraded_toAlgHom : (liftGraded f h).toAlgHom = lift f.toAlgHom h := (rfl)

/-- The descended graded representation agrees with the original on representatives. -/
@[simp]
theorem liftGraded_mkAlgHom (a : NilHeckeAlgebra R n) :
    liftGraded f h (mkAlgHom a) = f a :=
  lift_mkAlgHom f.toAlgHom h a

/-- Composing the graded factorization with the quotient map recovers the given representation. -/
@[simp]
theorem liftGraded_comp_mkGradedAlgHom : (liftGraded f h).comp mkGradedAlgHom = f := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply AlgHom.ext
  intro a
  exact lift_mkAlgHom f.toAlgHom h a

/-- The graded factorization through the cyclotomic quotient is unique. -/
theorem liftGraded_unique (g : gradedPiece R n ℓ →ₐᵍ[R] ℬ)
    (hg : g.comp mkGradedAlgHom = f) : g = liftGraded f h :=
  gradedAlgHom_ext (hg.trans (liftGraded_comp_mkGradedAlgHom f h).symm)

end Lift

/-- Dots in the quotient have degree two. -/
theorem mkAlgHom_x_mem_gradedPiece (i : Fin n) :
    mkAlgHom (ℓ := ℓ) (x (R := R) i) ∈ gradedPiece R n ℓ 2 :=
  mkAlgHom_mem_gradedPiece (x_mem_gradedPiece i)

/-- Divided differences in the quotient have degree minus two. -/
theorem mkAlgHom_d_mem_gradedPiece (r : Fin (n - 1)) :
    mkAlgHom (ℓ := ℓ) (d (R := R) r) ∈ gradedPiece R n ℓ (-2) :=
  mkAlgHom_mem_gradedPiece (d_mem_gradedPiece r)

/-- A bounded dot monomial followed by reduced crossings has its expected total degree. -/
theorem boundedMonomialMulDPerm_mem_gradedPiece
    (aw : (Fin n → Fin ℓ) × Equiv.Perm (Fin n)) :
    boundedMonomialMulDPerm R n ℓ aw ∈ gradedPiece R n ℓ
      (2 * ∑ i, ((aw.1 i).val : ℤ) - 2 * (permCoxeterSystem n).length aw.2) := by
  rw [boundedMonomialMulDPerm_apply]
  apply mkAlgHom_mem_gradedPiece
  have hp : IsWeightedHomogeneous (fun _ => (2 : ℤ))
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (aw.1 i).val)
      (∑ i, (aw.1 i).val • (2 : ℤ)) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ =>
      (isWeightedHomogeneous_X R (fun _ => (2 : ℤ)) i).pow _
  have hm :=
    SetLike.mul_mem_graded (polynomialMap_mem_gradedPiece hp) (dPerm_mem_gradedPiece aw.2)
  convert hm using 2
  simp only [nsmul_eq_mul, ← Finset.sum_mul]
  ring

/-- Each homogeneous piece is spanned by the bounded normal forms of that exact degree. -/
theorem gradedPiece_eq_span (j : ℤ) :
    gradedPiece R n ℓ j = Submodule.span R
      (boundedMonomialMulDPerm R n ℓ ''
        {aw | 2 * ∑ i, ((aw.1 i).val : ℤ) -
          2 * (permCoxeterSystem n).length aw.2 = j}) := by
  exact (TauCeti.span_image_eq_of_span_range_eq_top (gradedPiece R n ℓ)
    (boundedMonomialMulDPerm R n ℓ)
    (fun aw => 2 * ∑ i, ((aw.1 i).val : ℤ) - 2 * (permCoxeterSystem n).length aw.2)
    boundedMonomialMulDPerm_mem_gradedPiece span_range_boundedMonomialMulDPerm j).symm

/-- Every homogeneous piece is a finite module, even over a non-Noetherian base ring. -/
instance (j : ℤ) : Module.Finite R (gradedPiece R n ℓ j) := by
  rw [Module.Finite.iff_fg, gradedPiece_eq_span]
  exact Submodule.fg_span ((Set.toFinite _).image _)

/-- The cyclotomic grading has the same lower bound as the ambient nilHecke grading. -/
theorem gradedPiece_eq_bot_of_lt {j : ℤ} (hj : j < -2 * n.choose 2) :
    gradedPiece R n ℓ j = ⊥ := by
  rw [gradedPiece_def, NilHeckeAlgebra.gradedPiece_eq_bot_of_lt hj, Submodule.map_bot]

/-- No degree exceeds twice the largest total exponent of a bounded dot monomial. -/
theorem gradedPiece_eq_bot_of_gt {j : ℤ} (hj : 2 * (n : ℤ) * (ℓ - 1 : ℕ) < j) :
    gradedPiece R n ℓ j = ⊥ := by
  rw [gradedPiece_eq_span]
  have hempty : {aw : (Fin n → Fin ℓ) × Equiv.Perm (Fin n) |
      2 * ∑ i, ((aw.1 i).val : ℤ) - 2 * (permCoxeterSystem n).length aw.2 = j} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro aw hdeg
    have hsum : ∑ i, ((aw.1 i).val : ℤ) ≤ (n : ℤ) * (ℓ - 1 : ℕ) := by
      calc _ ≤ ∑ _ : Fin n, ((ℓ - 1 : ℕ) : ℤ) :=
              Finset.sum_le_sum fun i _ => by exact_mod_cast (Nat.le_sub_one_of_lt (aw.1 i).isLt)
           _ = _ := by simp
    simp only [Set.mem_ofPred_eq] at hdeg
    nlinarith
  rw [hempty, Set.image_empty, Submodule.span_empty]

end CyclotomicNilHeckeAlgebra

end TauCeti
