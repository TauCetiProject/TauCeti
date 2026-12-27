/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Prediction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
import TauCeti.NumberTheory.WeilNumber.Power

/-!
# Checks for Arthur homomorphisms

* For the identity of `SL₂`, as an Arthur homomorphism trivial on `W`, the Langlands homomorphism is
  `w ↦ diag(χ w, (χ w)⁻¹)`, and the weights on the standard representation are `1` and `-1`. Since
  `SL₂` is the dual group of `PGL₂`, for `χ w = q ^ (1/2)` this is the Satake parameter of the
  trivial representation of `PGL₂`.
* For the projection `SL₂ → PGL₂` the values are the images of these matrices. For
  `χ w = q ^ (1/2)` this is the Satake parameter of the trivial representation of `SL₂`.
* The restriction to `W` does not determine the nilpotent element.
* An Arthur homomorphism trivial on `SL₂` can have any image, for example unbounded: nothing in the
  definition forces the eigenvalues at Frobenius to have absolute value one.
* The Satake parameter of the trivial representation of `PGL₂` satisfies the local prediction of the
  identity of `SL₂`, with weights `1` and `-1`. The matrix `diag(q ^ (1/4), q ^ (-1/4))` of a
  complementary series representation satisfies no local prediction. The matrices `1` and `-1` of
  `SL₂` have the same weights.
-/

public section

open CategoryTheory LieAlgebra Module TauCeti.Cocharacter TauCeti.Langlands WithConv
open scoped MatrixGroups TensorProduct

namespace TauCeti.Examples

universe u

variable {W : Type*} [Monoid W] {k : Type u}

section CommRing

variable [CommRing k]

/-- The Langlands homomorphism of the identity of `SL₂`. -/
example (χ : W →* kˣ) (w : W) :
    SpecialLinear.pointsMulEquiv (R := k) (A := k) 2
      ((ArthurHom.ofSl2 W (𝟙 (SpecialLinear.coordinateHopfAlgebra k 2))).langlandsHom χ w) =
        Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (χ w) := by
  rw [ArthurHom.langlandsHom_ofSl2_apply, CommHopfAlgCat.hom_id_eq_bialgHom_id,
    BialgHom.mapDomain_id, MonoidHom.id_apply, MulEquiv.apply_symm_apply]

/-- The Langlands homomorphism of `SL₂ → PGL₂`. -/
example (χ : W →* kˣ) (w : W) :
    (ArthurHom.ofSl2 W (SpecialLinear.conjugationMap 2 k)).langlandsHom χ w =
      BialgHom.mapDomain (SpecialLinear.conjugationMap 2 k).hom
        ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
          (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (χ w))) :=
  ArthurHom.langlandsHom_ofSl2_apply _ χ w

attribute [local instance] SpecialLinear.standardComodule in
/-- The standard basis vectors have weights `1` and `-1` for the identity of `SL₂`. -/
example : (Pi.single 0 1 : Fin 2 → k) ∈
      (ArthurHom.ofSl2 W (𝟙 (SpecialLinear.coordinateHopfAlgebra k 2))
        ).cocharacter.cocharacterWeightSpace (Fin 2 → k) 1 ∧
    (Pi.single 1 1 : Fin 2 → k) ∈
      (ArthurHom.ofSl2 W (𝟙 (SpecialLinear.coordinateHopfAlgebra k 2))
        ).cocharacter.cocharacterWeightSpace (Fin 2 → k) (-1) := by
  have hl : (ArthurHom.ofSl2 W (𝟙 (SpecialLinear.coordinateHopfAlgebra k 2))).cocharacter =
      SpecialLinear.simpleCorootCocharacter 1 k 0 := by
    rw [ArthurHom.cocharacter_ofSl2, CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.comp_id]
  -- The generic point of the coroot is the matrix `diag(T, T⁻¹)`.
  have hT : SpecialLinear.pointsMulEquiv (R := k) (A := LaurentPolynomial k) 2
      (toConv (SpecialLinear.simpleCorootCocharacter 1 k 0).toAlgHom) =
        Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (LaurentPolynomial.genericUnit k) := by
    rw [← BialgHom.genericPoint_self, genericPoint_eq_pointsHom]
    exact SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero _
  have key (v : Fin 2 → k) := LinearMap.congr_fun (SpecialLinear.piScalarRight_comp_endOfPoint k 2
    (toConv (SpecialLinear.simpleCorootCocharacter 1 k 0).toAlgHom)) (1 ⊗ₜ[k] v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at key
  rw [hl]
  constructor <;>
  · rw [BialgHom.mem_cocharacterWeightSpace_iff_endOfPoint]
    apply (TensorProduct.piScalarRight k (LaurentPolynomial k) (LaurentPolynomial k)
      (Fin 2)).injective
    rw [key, hT]
    ext i : 1
    fin_cases i <;> simp [Matrix.mulVec_diagonal]

end CommRing

section Field

variable [Field k]

/-- The identity of `SL₂` and the trivial Arthur homomorphism have the same restriction to `W` and
different nilpotent elements. -/
example :
    let ψ := ArthurHom.ofSl2 W (𝟙 (SpecialLinear.coordinateHopfAlgebra k 2))
    let ψ' : ArthurHom W (SpecialLinear.coordinateHopfAlgebra k 2) := ArthurHom.ofWeil 1
    ψ.weil = ψ'.weil ∧ ψ.nilpotent ≠ ψ'.nilpotent := by
  intro ψ ψ'
  refine ⟨by rw [ArthurHom.weil_ofSl2, ArthurHom.weil_ofWeil], ?_⟩
  rw [ArthurHom.nilpotent_ofWeil, ArthurHom.nilpotent_ofSl2, CommHopfAlgCat.hom_id_eq_bialgHom_id,
    derivationComp_id, LinearMap.id_apply]
  exact ((LieEquiv.symm _).injective.ne_iff' (map_zero _)).mpr
    (isSl2Triple_single (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)).e_ne_zero

/-- The homomorphism from an infinite cyclic group that sends the generator to `diag(q, q⁻¹)`,
trivial on `SL₂`: its nilpotent element is zero and its Langlands homomorphism takes the value
`diag(q, q⁻¹)`, for every `χ`. -/
example (q : kˣ) (χ : Multiplicative ℤ →* kˣ) :
    let ψ := ArthurHom.ofWeil (H := SpecialLinear.coordinateHopfAlgebra k 2)
      (zpowersHom _ ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
        (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one q)))
    ψ.nilpotent = 0 ∧
      SpecialLinear.pointsMulEquiv (R := k) (A := k) 2 (ψ.langlandsHom χ (Multiplicative.ofAdd 1)) =
        Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one q := by
  simp

end Field

section Prediction

variable {W : Type*} [Group W] {k : Type u} [Field k] [IsAlgClosed k] [Algebra ℚ k]

attribute [local instance] SpecialLinear.standardComodule in
/-- If `χ w` is a Weil `q`-number of weight one, then the matrix `diag(χ w, (χ w)⁻¹)` satisfies the
prediction of the identity of `SL₂`, and its weights on the standard representation are `1` and
`-1`. For `χ w = q ^ (1/2)` this is the Satake
parameter of the trivial representation of `PGL₂`. -/
example (χ : W →* kˣ) (ι : k →+* ℂ) {q : ℝ} (w : W) (hχ : IsWeilNumber q 1 (χ w : k)) :
    let s := (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
      (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (χ w))
    (ArthurHom.ofSl2 W (𝟙 (SpecialLinear.coordinateHopfAlgebra k 2))).IsLocalPrediction
        ⊥ χ ι q w s ∧
      weightMultiset q (Comodule.basePointsRepresentation (R := k)
        (H := SpecialLinear.coordinateHopfAlgebra k 2) (Fin 2 → k) s) = {1, -1} := by
  intro s
  have hs : (ArthurHom.ofSl2 W (𝟙 (SpecialLinear.coordinateHopfAlgebra k 2))).langlandsHom χ w =
      s := by
    rw [ArthurHom.langlandsHom_ofSl2_apply, CommHopfAlgCat.hom_id_eq_bialgHom_id,
      BialgHom.mapDomain_id, MonoidHom.id_apply]
  refine ⟨hs ▸ ArthurHom.isLocalPrediction_ofSl2 _ hχ, ?_⟩
  have hm : Comodule.basePointsRepresentation (R := k)
      (H := SpecialLinear.coordinateHopfAlgebra k 2) (Fin 2 → k) s =
        (Matrix.diagonal ![(χ w : k), (χ w : k)⁻¹]).mulVecLin := by
    refine LinearMap.ext fun v ↦ ?_
    rw [SpecialLinear.basePointsRepresentation_eq_mulVec, MulEquiv.apply_symm_apply,
      Matrix.mulVecLin_apply]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  rw [hm, weightMultiset_eq_map_aroots k, Matrix.charpoly_mulVecLin, Matrix.charpoly_diagonal,
    Fin.prod_univ_two, Polynomial.aroots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.aroots_X_sub_C, Polynomial.aroots_X_sub_C]
  simp [hχ.weilWeight_eq]

attribute [local instance] SpecialLinear.standardComodule in
/-- For `q` rational and `t ^ 4 = q`, the matrix `diag(t, t⁻¹)` satisfies no local prediction: `t`
would have to be a Weil number of weight `1/2`. For a prime power `q` this is the Satake parameter
of a complementary series representation of `PGL₂`. -/
example (ψ : ArthurHom W (SpecialLinear.coordinateHopfAlgebra k 2))
    (C : Subgroup (WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k))) (χ : W →* kˣ)
    (ι : k →+* ℂ) (w : W) {q : ℚ} (hq : 1 < q) (t : kˣ) (ht : (t : k) ^ 4 = q) :
    ¬ψ.IsLocalPrediction C χ ι q w ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
      (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one t)) := by
  intro h
  have hv : End.HasEigenvalue (Comodule.basePointsRepresentation (R := k)
      (H := SpecialLinear.coordinateHopfAlgebra k 2) (Fin 2 → k)
        ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
          (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one t))) (t : k) := by
    refine End.hasEigenvalue_of_hasEigenvector (x := Pi.single 0 1)
      ⟨End.mem_eigenspace_iff.mpr ?_, by simp⟩
    rw [SpecialLinear.basePointsRepresentation_eq_mulVec]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  obtain ⟨n, hn⟩ := isMixed_iff_forall_hasEigenvalue.mp
    ((Comodule.isMixed_basePointsRepresentation_iff _).mpr
      (h.isMixedPoint.isMixed_endOfPoint _)) _ hv
  have h4 := (ht ▸ hn.pow 4).unique (isWeilNumber_ratCast hq)
  lia

/-- The matrices `1` and `-1` of `SL₂` are distinct and have the same weights on every
finite-dimensional representation, so the weights do not determine a point up to conjugation. -/
example {q : ℝ} (hq : 1 < q) :
    let c := (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm (-1)
    c ≠ 1 ∧ ∀ (V : Type u) [AddCommGroup V] [Module k V]
      [Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) V] [FiniteDimensional k V],
        weightMultiset q (Comodule.basePointsRepresentation (R := k)
          (H := SpecialLinear.coordinateHopfAlgebra k 2) V c) =
        weightMultiset q (Comodule.basePointsRepresentation (R := k)
          (H := SpecialLinear.coordinateHopfAlgebra k 2) V 1) := by
  intro c
  have : CharZero k := algebraRat.charZero k
  have hc : c ^ 2 = 1 := by simp [c, ← map_pow]
  refine ⟨fun h ↦ ?_, fun V _ _ _ _ ↦ ?_⟩
  · have h' : (-1 : SL(2, k)) = 1 := (MulEquiv.map_eq_one_iff _).mp h
    have h00 := congr_arg (fun x : SL(2, k) ↦ (x : Matrix (Fin 2) (Fin 2) k) 0 0) h'
    simp [neg_eq_iff_add_eq_zero, one_add_one_eq_two] at h00
  · rw [(isPure_zero_of_pow_eq_one hq two_ne_zero
      (by rw [← map_pow, hc, map_one])).weightMultiset_eq,
      (isPure_zero_of_pow_eq_one hq one_ne_zero (by simp)).weightMultiset_eq]

end Prediction

end TauCeti.Examples
