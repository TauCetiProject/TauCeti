/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Nilpotent
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule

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
-/

public section

open CategoryTheory LieAlgebra TauCeti.Cocharacter TauCeti.Langlands WithConv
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
  rw [ArthurHom.langlandsHom_apply_eq_toMonoidHom, ArthurHom.toMonoidHom_apply,
    ArthurHom.sl2Points_apply, ArthurHom.weil_ofSl2, one_apply, one_mul, ArthurHom.sl2_ofSl2,
    CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply,
    MulEquiv.apply_symm_apply]

/-- The Langlands homomorphism of `SL₂ → PGL₂`. -/
example (χ : W →* kˣ) (w : W) :
    (ArthurHom.ofSl2 W (SpecialLinear.conjugationMap 2 k)).langlandsHom χ w =
      BialgHom.mapDomain (SpecialLinear.conjugationMap 2 k).hom
        ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
          (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (χ w))) := by
  rw [ArthurHom.langlandsHom_apply_eq_toMonoidHom, ArthurHom.toMonoidHom_apply,
    ArthurHom.sl2Points_apply, ArthurHom.weil_ofSl2, one_apply, one_mul,
    ArthurHom.sl2_ofSl2]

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
    rw [ArthurHom.cocharacter_def, ArthurHom.sl2_ofSl2, CommHopfAlgCat.hom_id_eq_bialgHom_id,
      BialgHom.comp_id]
  -- The generic point of the coroot is the matrix `diag(T, T⁻¹)`.
  have hT : SpecialLinear.pointsMulEquiv (R := k) (A := LaurentPolynomial k) 2
      (toConv (SpecialLinear.simpleCorootCocharacter 1 k 0).toAlgHom) =
        Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (LaurentPolynomial.genericUnit k) := by
    rw [← BialgHom.genericPoint_self, genericPoint_eq_pointsHom]
    exact SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter 0 _
  have key (v : Fin 2 → k) := LinearMap.congr_fun (SpecialLinear.piScalarRight_comp_endOfPoint k 2
    (toConv (SpecialLinear.simpleCorootCocharacter 1 k 0).toAlgHom)) (1 ⊗ₜ[k] v)
  rw [hl]
  constructor <;>
  · rw [BialgHom.mem_cocharacterWeightSpace_iff_endOfPoint]
    apply (TensorProduct.piScalarRight k (LaurentPolynomial k) (LaurentPolynomial k)
      (Fin 2)).injective
    refine (key _).trans ?_
    rw [hT]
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
  rw [ArthurHom.nilpotent_ofWeil, ArthurHom.nilpotent_def, ArthurHom.differential_apply,
    ArthurHom.sl2_ofSl2, CommHopfAlgCat.hom_id_eq_bialgHom_id, derivationComp_id,
    LinearMap.id_apply]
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

end TauCeti.Examples
