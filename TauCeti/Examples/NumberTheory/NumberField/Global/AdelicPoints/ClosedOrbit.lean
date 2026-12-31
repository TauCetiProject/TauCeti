/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix

/-!
# Example: reduction theory for `SLₙ` from a closed orbit

The group `SLₙ` over `ℚ` is the stabilizer of the vector `(1, 1)` in the representation
`det ⊕ det⁻¹` of `GLₙ` on `ℚ²`. The orbit of `(1, 1)` under `GLₙ(ℝ)` is closed: it is the hyperbola
`x y = 1` for `n ≥ 1`, and a point for `n = 0`. The group `SLₙ(ℝ)` is stable under transposition. So
reduction theory for the stabilizer of a vector with closed orbit applies with `a = 1`:

* `SLₙ(𝔸) = SLₙ(ℚ) Ω`, where `Ω` is the intersection of `SLₙ(𝔸)` with finitely many translates of
  `Σₙ(1 / 2, 1 / √2) × GLₙ(ℤ̂)` by matrices in `GLₙ(ℚ)`;
* `SLₙ(ℚ)\SLₙ(𝔸_f)/U` is finite for every open subgroup `U`.
-/

public section

open Matrix NumberField Set
open TauCeti TauCeti.AdelicPoints TauCeti.GeneralLinear TauCeti.PointTopology TauCeti.RealSiegel
open scoped Pointwise

namespace TauCeti.ClosedOrbitExample

variable (n : ℕ)

/-- The coordinate morphism of the representation `det ⊕ det⁻¹` of `GLₙ` on `ℚ²`. -/
noncomputable def detRep :
    coordinateHopfAlgebra ℚ 2 →ₐc[ℚ] coordinateHopfAlgebra ℚ n :=
  let d : Fin 2 → GroupLike ℚ (coordinateHopfAlgebra ℚ n) :=
    ![determinantGroupLike ℚ n, (determinantGroupLike ℚ n)⁻¹]
  coordinateBialgHomOfMultiplicative ℚ 2 (Matrix.diagonal fun i ↦ (d i).val)
    (by
      simp only [diagonal_map, map_zero, diagonal_mul_diagonal, Bialgebra.comulAlgHom_apply,
        (d _).isGroupLikeElem_val.comul_eq_tmul_self, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one])
    (by
      simp only [diagonal_map, map_zero, Bialgebra.counitAlgHom_apply,
        (d _).isGroupLikeElem_val.counit_eq_one, diagonal_one])

/-- A matrix `g` sends `(1, 1)` to `(det g, (det g)⁻¹)`. -/
theorem matrixHom_detRep_mulVec {A : Type} [CommRing A] [Algebra ℚ A] (g : GL (Fin n) A) :
    (matrixHom (detRep n) A g : Matrix (Fin 2) (Fin 2) A) *ᵥ (algebraMap ℚ A ∘ (1 : Fin 2 → ℚ)) =
      ![(GeneralLinearGroup.det g : A), ((GeneralLinearGroup.det g)⁻¹ : Aˣ)] := by
  have h1 : (generalLinearToPoint (R := ℚ) n g).ofConv (determinantGroupLike ℚ n).val =
      (GeneralLinearGroup.det g : A) := by
    rw [point_apply_determinantGroupLike, pointToGeneralLinear_generalLinearToPoint,
      GeneralLinearGroup.val_det_apply]
  have h2 : (generalLinearToPoint (R := ℚ) n g).ofConv ((determinantGroupLike ℚ n)⁻¹).val =
      ((GeneralLinearGroup.det g)⁻¹ : Aˣ) := by
    refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
    rw [← h1, ← map_mul, ← GroupLike.val_mul, inv_mul_cancel,
      GroupLike.val_one, map_one]
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, detRep, coordinateBialgHomOfMultiplicative_X, h1, h2,
      -determinantGroupLike_val, -GroupLike.val_inv]

/-- The standard closed immersion `SLₙ → GLₙ` over `ℚ`. -/
noncomputable abbrev slImmersion :
    ClosedImmersion ℚ (SpecialLinear.coordinateHopfAlgebra ℚ n) where
  dim := n
  coord := (SpecialLinear.coordinateMap ℚ n).hom
  surjective := CommHopfAlgCat.mkQuotient_surjective _ _

/-- The points of `SLₙ` are the matrices of determinant one. -/
theorem mem_range_onPoints_slImmersion_iff {A : Type} [CommRing A] [Algebra ℚ A]
    (g : GL (Fin n) A) : g ∈ ((slImmersion n).onPoints A).range ↔ GeneralLinearGroup.det g = 1 := by
  refine (slImmersion n).mem_range_onPoints_iff.trans ?_
  have h := SpecialLinear.definingHopfIdeal_toIdeal_le_ker_iff ℚ n
    ((generalLinearToPoint (R := ℚ) n g).ofConv : coordinateHopfAlgebra ℚ n →+* A)
  rw [RingHom.coe_coe, point_apply_determinantGroupLike, pointToGeneralLinear_generalLinearToPoint,
    ← GeneralLinearGroup.val_det_apply, Units.val_eq_one] at h
  rw [← h]
  refine forall_congr' fun x ↦ ?_
  rw [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  -- Membership in the kernel of a homomorphism is by definition vanishing of the value.
  rfl

/-- `SLₙ` is the stabilizer of `(1, 1)`. -/
theorem mem_range_onPoints_slImmersion_iff_mulVec_eq (A : Type) [CommRing A] [Algebra ℚ A]
    (g : GL (Fin n) A) : g ∈ ((slImmersion n).onPoints A).range ↔
      (matrixHom (detRep n) A g : Matrix (Fin 2) (Fin 2) A) *ᵥ (algebraMap ℚ A ∘ (1 : Fin 2 → ℚ)) =
        algebraMap ℚ A ∘ (1 : Fin 2 → ℚ) := by
  rw [mem_range_onPoints_slImmersion_iff, matrixHom_detRep_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ Units.ext ?_⟩
  · ext i
    fin_cases i <;> simp [h]
  · simpa using congrFun h 0

/-- The orbit of `(1, 1)` is closed: it is the hyperbola `x y = 1` for `n ≥ 1`. -/
theorem isClosed_range_matrixHom_detRep_mulVec :
    IsClosed (range fun g : GL (Fin n) ℝ ↦
      (matrixHom (detRep n) ℝ g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (algebraMap ℚ ℝ ∘ (1 : Fin 2 → ℚ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Set.toFinite _).isClosed
  have : NeZero n := .of_pos hn
  have h : (range fun g : GL (Fin n) ℝ ↦ (matrixHom (detRep n) ℝ g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (algebraMap ℚ ℝ ∘ (1 : Fin 2 → ℚ))) = {v | v 0 * v 1 = 1} := by
    ext v
    simp only [matrixHom_detRep_mulVec]
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨g, rfl⟩
      exact (GeneralLinearGroup.det g).mul_inv
    · obtain ⟨g, hg⟩ := GeneralLinearGroup.det_surjective (n := Fin n) (Units.mkOfMulEqOne _ _ hv)
      refine ⟨g, ?_⟩
      dsimp only
      rw [hg]
      ext i
      fin_cases i <;> rfl
  rw [h]
  exact isClosed_eq (by fun_prop) continuous_const

/-- `SLₙ(ℝ)` is stable under transposition. -/
theorem star_mem_map_conj_one_range_onPoints_slImmersion (g : GL (Fin n) ℝ)
    (hg : g ∈ ((slImmersion n).onPoints ℝ).range.map (MulAut.conj 1).toMonoidHom) :
    star g ∈ ((slImmersion n).onPoints ℝ).range.map (MulAut.conj 1).toMonoidHom := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_one, one_mul, mul_one,
    mem_range_onPoints_slImmersion_iff] at hg ⊢
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, Units.coe_star, star_eq_conjTranspose, det_conjTranspose,
    ← GeneralLinearGroup.val_det_apply, hg, Units.val_one, star_one]

/-- `SLₙ(𝔸) = SLₙ(ℚ) Ω`. -/
theorem exists_finite_range_diagonal_mul_eq_univ : ∃ C : Set (GL (Fin n) ℚ), C.Finite ∧
    ((diagonal ℤ ℚ (SpecialLinear.coordinateHopfAlgebra ℚ n)).range : Set _) *
      (slImmersion n).onPoints (AdeleRing ℤ ℚ) ⁻¹' (⋃ c ∈ C,
        GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c •
          adelicDomain (MulOpposite.op (1 : GL (Fin n) ℝ) • standardDomain n (1 / 2) (√2)⁻¹)) =
            univ :=
  exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ (e := slImmersion n)
    (mem_range_onPoints_slImmersion_iff_mulVec_eq n) (isClosed_range_matrixHom_detRep_mulVec n)
    (star_mem_map_conj_one_range_onPoints_slImmersion n) le_rfl le_rfl

/-- `SLₙ(ℚ)\SLₙ(𝔸_f)/U` is finite for every open subgroup `U`. -/
theorem finite_classSet
    {U : Subgroup (FiniteAdelicPoints ℤ ℚ (SpecialLinear.coordinateHopfAlgebra ℚ n))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ (SpecialLinear.coordinateHopfAlgebra ℚ n)))) :
    Finite (ClassSet U) :=
  finite_classSet_of_isClosed_orbit (e := slImmersion n)
    (mem_range_onPoints_slImmersion_iff_mulVec_eq n) (isClosed_range_matrixHom_detRep_mulVec n)
    (star_mem_map_conj_one_range_onPoints_slImmersion n) hU

end TauCeti.ClosedOrbitExample
