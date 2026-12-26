/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Pairing
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.CategoryTheory.Monoidal.TensorPow.SelfDual.Quotient
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.ClebschGordan
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.ConstantForms
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.LinearForms
import TauCeti.Algebra.Coalgebra.Comodule.DescOfSurjective
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso

/-!
# The binary forms are the image of the Jones–Wenzl projection

Let `V` be the standard representation of `SL₂` over a commutative ring `R`, with its self-duality
`TauCeti.SpecialLinear.standardPairing` of closed circle `-2`. The product of linear forms is a
surjective morphism `V ⊗ ⋯ ⊗ V → R_n` to the binary forms of degree `n`, where a vector `v` stands
for the linear form `v₀ X₁ - v₁ X₀`. It is the universal morphism which kills the Temperley–Lieb
generators. This is the exactness of `R_0 ⊗ R_n → R_1 ⊗ R_(n+1) → R_(n+2)`
(`TauCeti.SpecialLinear.exact_binaryFormsDetMulHom_binaryFormsMulHom`), one factor at a time.

If `n !` is invertible in `R`, the Jones–Wenzl projection exists in the Temperley–Lieb algebra on
`n` strands at loop value `-2`, and `R_n` is its image on the tensor power.

## Main definitions

* `TauCeti.SpecialLinear.tensorPowToBinaryForms`: the product of linear forms.

## Main results

* `TauCeti.SpecialLinear.tlGen_comp_eq_zero_iff_existsUnique_tensorPowToBinaryForms`: the universal
  property.
* `TauCeti.SpecialLinear.exists_section_tensorPowToBinaryForms_jonesWenzl`: the binary forms of
  degree `n` are the image of the Jones–Wenzl projection.

## References

* H. Wenzl, *On sequences of projections*, C. R. Math. Rep. Acad. Sci. Canada 9 (1987), 5–9, for the
  projections.
* G. Kuperberg, *Spiders for rank 2 Lie algebras*, Comm. Math. Phys. 180 (1996), 109–151,
  arXiv:q-alg/9712003, §2.2, for the symmetric powers of the standard representation of `sl₂` and
  the projections, called clasps there, over a field of characteristic zero.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open MvPolynomial (X)

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] standardComodule polynomialComodule standardPairing Comodule.tensor

variable (R : Type u) [CommRing R]

/-- The binary forms as an object of the category of representations of `SL₂`. -/
private noncomputable abbrev formsObj (n : ℕ) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) :=
  FGComoduleCat.of (binaryForms R n)

/-- The standard representation of `SL₂`. -/
private noncomputable abbrev stdObj : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) :=
  FGComoduleCat.of (Fin 2 → R)

/-- The tensor powers of the standard representation. -/
private noncomputable abbrev powObj (n : ℕ) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) :=
  tensorPow (stdObj R) n

/-- A morphism of representations is additive. The modules underlying objects are additive monoids
by their structure. -/
private theorem hom_apply_add {M N : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)}
    (f : M ⟶ N) (x y : M) : f (x + y) = f x + f y := by
  rw [← FGComoduleCat.hom_toLinearMap_apply, map_add, FGComoduleCat.hom_toLinearMap_apply,
    FGComoduleCat.hom_toLinearMap_apply]

/-! ### The iterated product -/

/-- The constant form `1`. -/
private noncomputable def oneForm : binaryForms R 0 :=
  ⟨1, mem_binaryForms.mpr (MvPolynomial.isHomogeneous_one _ _)⟩

private theorem exists_smul_oneForm (p : binaryForms R 0) : ∃ a : R, a • oneForm R = p := by
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (unitIsoConstantForms R).hom).2 p
  refine ⟨a, Subtype.ext ?_⟩
  rw [← ha, coe_unitIsoConstantForms_hom_apply]
  exact (MvPolynomial.C_eq_smul_one (σ := Fin 2)).symm

/-- The product of forms as a morphism of the category. -/
private noncomputable def prodMor (m n : ℕ) :
    formsObj R m ⊗ formsObj R n ⟶ formsObj R (m + n) :=
  FGComoduleCat.ofHom (binaryFormsMulHom R m n)

/-- Multiplication by the linear form attached to a vector, `V ⊗ R_n ⟶ R_(n+1)`. -/
private noncomputable def mulMor (n : ℕ) : stdObj R ⊗ formsObj R n ⟶ formsObj R (n + 1) :=
  ((standardIsoLinearForms R).hom ⊗ₘ 𝟙 (formsObj R n)) ≫
    prodMor R 1 n ≫ eqToHom (congrArg (formsObj R) (Nat.add_comm 1 n))

private theorem coe_eqToHom_apply {a b : ℕ} (h : a = b) (p : formsObj R a) :
    ((eqToHom (congrArg (formsObj R) h) p : binaryForms R b) : MvPolynomial (Fin 2) R) =
      (p : binaryForms R a) := by
  subst h
  rfl

private theorem mulMor_apply (n : ℕ)
    (t : (stdObj R ⊗ formsObj R n : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) :
    ((mulMor R n t : binaryForms R (n + 1)) : MvPolynomial (Fin 2) R) =
      (binaryFormsMulHom R 1 n
        (((standardIsoLinearForms R).hom ⊗ₘ 𝟙 (formsObj R n)) t) : MvPolynomial (Fin 2) R) :=
  coe_eqToHom_apply R (Nat.add_comm 1 n) _

private theorem coe_mulMor_tmul (n : ℕ) (v : Fin 2 → R) (p : binaryForms R n) :
    ((mulMor R n (v ⊗ₜ[R] p) : binaryForms R (n + 1)) : MvPolynomial (Fin 2) R) =
      (v 0 • (X 1 : MvPolynomial (Fin 2) R) - v 1 • X 0) * (p : MvPolynomial (Fin 2) R) := by
  rw [mulMor_apply, FGComoduleCat.tensorHom_tmul]
  exact (coe_binaryFormsMulHom_tmul _ _).trans
    (congrArg (· * _) (coe_standardIsoLinearForms_hom_apply v))

private theorem mulMor_surjective (n : ℕ) : Function.Surjective (mulMor R n) := by
  have h1 : Function.Surjective ((standardIsoLinearForms R).hom ⊗ₘ 𝟙 (formsObj R n)) :=
    (ConcreteCategory.bijective_of_isIso _).2
  have h2 : Function.Surjective (binaryFormsMulHom R 1 n) := binaryFormsMulHom_surjective
  have h3 : Function.Surjective (eqToHom (congrArg (formsObj R) (Nat.add_comm 1 n))) :=
    (ConcreteCategory.bijective_of_isIso _).2
  -- A composite of morphisms is the composite of the functions (`ConcreteCategory.comp_apply`).
  exact h3.comp (h2.comp h1)

private instance (n : ℕ) : Epi (mulMor R n) :=
  ConcreteCategory.epi_of_surjective _ (mulMor_surjective R n)

private instance : IsIso (mulMor R 0) := by
  -- Multiplication by a constant form is bijective.
  have : IsIso (prodMor R 1 0) := by
    let e : formsObj R 1 ⊗ formsObj R 0 ≅ formsObj R (1 + 0) :=
      FGComoduleCat.isoOfBijective (prodMor R 1 0).hom (binaryFormsMulHom_bijective (.inr rfl))
    have h : prodMor R 1 0 = e.hom :=
      (FGComoduleCat.isoOfBijective_hom (M := formsObj R 1 ⊗ formsObj R 0)
        (N := formsObj R (1 + 0)) (prodMor R 1 0).hom _).symm
    rw [h]
    exact e.isIso_hom
  rw [mulMor]
  infer_instance

/-- **The product of `n` linear forms**, as a morphism from the `n`-th tensor power of the standard
representation of `SL₂` to the binary forms of degree `n`. A vector `v` stands for the linear form
`v₀ X₁ - v₁ X₀`. -/
noncomputable def tensorPowToBinaryForms (n : ℕ) :
    tensorPow (FGComoduleCat.of (Fin 2 → R) :
      FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) n ⟶
        FGComoduleCat.of (binaryForms R n) :=
  (unitIsoConstantForms R).hom.tensorPowQuotient (mulMor R) n

private theorem tensorPowToBinaryForms_zero :
    tensorPowToBinaryForms R 0 = (unitIsoConstantForms R).hom :=
  Quiver.Hom.tensorPowQuotient_zero _ _

private theorem tensorPowToBinaryForms_succ (n : ℕ) :
    tensorPowToBinaryForms R (n + 1) = stdObj R ◁ tensorPowToBinaryForms R n ≫ mulMor R n :=
  Quiver.Hom.tensorPowQuotient_succ _ _ n

/-- Every binary form of degree `n` is a sum of products of `n` linear forms. -/
theorem tensorPowToBinaryForms_surjective (n : ℕ) :
    Function.Surjective (tensorPowToBinaryForms R n) := by
  induction n with
  | zero =>
    rw [tensorPowToBinaryForms_zero]
    exact (ConcreteCategory.bijective_of_isIso (unitIsoConstantForms R).hom).2
  | succ n ih =>
    have h : Function.Surjective (stdObj R ◁ tensorPowToBinaryForms R n) := by
      have h' : Function.Surjective
          (𝟙 (stdObj R) ⊗ₘ tensorPowToBinaryForms R n).hom.toLinearMap := by
        rw [FGComoduleCat.tensorHom_toLinearMap]
        exact TensorProduct.map_surjective Function.surjective_id ih
      rw [← id_tensorHom]
      -- A morphism is the same function as its linear map (`hom_toLinearMap_apply`).
      exact h'
    rw [tensorPowToBinaryForms_succ]
    -- A composite of morphisms is the composite of the functions (`ConcreteCategory.comp_apply`).
    exact (mulMor_surjective R n).comp h

instance (n : ℕ) : Epi (tensorPowToBinaryForms R n) :=
  ConcreteCategory.epi_of_surjective _ (tensorPowToBinaryForms_surjective R n)

private theorem tensorPowToBinaryForms_succ_tmul (n : ℕ) (v : Fin 2 → R) (x : powObj R n) :
    tensorPowToBinaryForms R (n + 1) (v ⊗ₜ[R] x) =
      mulMor R n (v ⊗ₜ[R] tensorPowToBinaryForms R n x) := by
  rw [tensorPowToBinaryForms_succ, ← id_tensorHom, ConcreteCategory.comp_apply]
  exact congrArg _ (FGComoduleCat.tensorHom_tmul _ _ _ _)

/-- The product of no linear forms is the constant. -/
@[simp]
theorem coe_tensorPowToBinaryForms_zero_apply (c : R) :
    ((tensorPowToBinaryForms R 0 c : binaryForms R 0) : MvPolynomial (Fin 2) R) =
      MvPolynomial.C c := by
  rw [tensorPowToBinaryForms_zero]
  exact coe_unitIsoConstantForms_hom_apply c

/-- The product multiplies by the linear form of the first factor. -/
@[simp]
theorem coe_tensorPowToBinaryForms_succ_tmul (n : ℕ) (v : Fin 2 → R)
    (x : (tensorPow (FGComoduleCat.of (Fin 2 → R)) n :
      FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) :
    ((tensorPowToBinaryForms R (n + 1) (v ⊗ₜ[R] x) : binaryForms R (n + 1)) :
        MvPolynomial (Fin 2) R) =
      (v 0 • (X 1 : MvPolynomial (Fin 2) R) - v 1 • X 0) *
        ((tensorPowToBinaryForms R n x : binaryForms R n) : MvPolynomial (Fin 2) R) := by
  rw [tensorPowToBinaryForms_succ_tmul]
  exact coe_mulMor_tmul R n v _

/-! ### The cup and the cap on elements -/

-- The modules underlying objects are additive monoids by their structure, so the formulas for the
-- cup are stated without subtraction.
private theorem tensorPowCup_apply_add (n : ℕ) (x : powObj R n) :
    tensorPowCup (stdObj R) n x +
        ((Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] ((Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] x) :
          (Fin 2 → R) ⊗[R] ((Fin 2 → R) ⊗[R] powObj R n)) =
      (Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] ((Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] x) := by
  have h0 : (@ExactPairing.coevaluation _ _ _ _ _
      (standardPairing R) (1 : R) : (Fin 2 → R) ⊗[R] (Fin 2 → R)) =
      (Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 0 1 : Fin 2 → R) -
        (Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 1 1 : Fin 2 → R) :=
    (standardPairing_coevaluation_apply R 1).trans (one_smul _ _)
  have h : (@ExactPairing.coevaluation _ _ _ _ _
      (standardPairing R) (1 : R) : (Fin 2 → R) ⊗[R] (Fin 2 → R)) +
        (Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 1 1 : Fin 2 → R) =
      (Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 0 1 : Fin 2 → R) := by
    rw [h0]
    exact sub_add_cancel ((Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 0 1 : Fin 2 → R)) _
  have h1 : tensorPowCup (stdObj R) n x = (α_ (stdObj R) (stdObj R) (powObj R n)).hom
      ((@ExactPairing.coevaluation _ _ _ _ _
          (standardPairing R) (1 : R) : (Fin 2 → R) ⊗[R] (Fin 2 → R)) ⊗ₜ[R] x) := by
    rw [tensorPowCup_def, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      FGComoduleCat.leftUnitor_inv_apply, ← tensorHom_id, FGComoduleCat.tensorHom_tmul,
      ConcreteCategory.id_apply]
  have h2 := congrArg (fun t : (Fin 2 → R) ⊗[R] (Fin 2 → R) ↦
    (TensorProduct.assoc R (Fin 2 → R) (Fin 2 → R) (powObj R n)) (t ⊗ₜ[R] x)) h
  simp only [TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul] at h2
  have h3 (t : ((Fin 2 → R) ⊗[R] (Fin 2 → R)) ⊗[R] powObj R n) :
      (α_ (stdObj R) (stdObj R) (powObj R n)).hom t =
        TensorProduct.assoc R (Fin 2 → R) (Fin 2 → R) (powObj R n) t :=
    LinearMap.congr_fun
      (FGComoduleCat.associator_hom_toLinearMap (M := stdObj R) (N := stdObj R)
        (P := powObj R n)) t
  exact (congrArg (· + _) (h1.trans (h3 _))).trans h2

private instance : Epi (ε_ (stdObj R) (stdObj R)) :=
  ConcreteCategory.epi_of_surjective _ (standardPairing_evaluation_surjective R)

/-! ### Exactness -/

/-- The tensor `e_i ⊗ (e_j p)` in `V ⊗ R_(n+1)`, for a form `p` of degree `n`. -/
private noncomputable def stdMul (n : ℕ) (i j : Fin 2) (p : binaryForms R n) :
    (stdObj R ⊗ formsObj R (n + 1) : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) :=
  ((Pi.single i 1 : Fin 2 → R) ⊗ₜ[R] mulMor R n ((Pi.single j 1 : Fin 2 → R) ⊗ₜ[R] p) :
    (Fin 2 → R) ⊗[R] binaryForms R (n + 1))

private theorem whiskerLeft_tensorPowToBinaryForms_tensorPowCup (n : ℕ) (x : powObj R n) :
    (stdObj R ◁ tensorPowToBinaryForms R (n + 1)) (tensorPowCup (stdObj R) n x) +
        stdMul R n 0 1 (tensorPowToBinaryForms R n x) =
      stdMul R n 1 0 (tensorPowToBinaryForms R n x) := by
  have h (i j : Fin 2) : (stdObj R ◁ tensorPowToBinaryForms R (n + 1))
      ((Pi.single i 1 : Fin 2 → R) ⊗ₜ[R] ((Pi.single j 1 : Fin 2 → R) ⊗ₜ[R] x)) =
        stdMul R n i j (tensorPowToBinaryForms R n x) := by
    rw [← id_tensorHom, FGComoduleCat.tensorHom_tmul, tensorPowToBinaryForms_succ_tmul]
    -- By the definition of `stdMul`.
    rfl
  rw [← h, ← h]
  exact (hom_apply_add R (stdObj R ◁ tensorPowToBinaryForms R (n + 1)) _ _).symm.trans
    (congrArg _ (tensorPowCup_apply_add R n x))

/-- A morphism kills the cup exactly when it identifies `e₀ ⊗ (e₁ p)` and `e₁ ⊗ (e₀ p)` for every
form `p`. -/
private theorem tensorPowCup_comp_eq_zero_iff (n : ℕ)
    {W : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)}
    (s : stdObj R ⊗ formsObj R (n + 1) ⟶ W) :
    tensorPowCup (stdObj R) n ≫ stdObj R ◁ tensorPowToBinaryForms R (n + 1) ≫ s = 0 ↔
      ∀ p, s (stdMul R n 0 1 p) = s (stdMul R n 1 0 p) := by
  have key (x : powObj R n) :
      s ((stdObj R ◁ tensorPowToBinaryForms R (n + 1)) (tensorPowCup (stdObj R) n x)) +
          s (stdMul R n 0 1 (tensorPowToBinaryForms R n x)) =
        s (stdMul R n 1 0 (tensorPowToBinaryForms R n x)) :=
    (hom_apply_add R s _ _).symm.trans
      (congrArg s (whiskerLeft_tensorPowToBinaryForms_tensorPowCup R n x))
  refine ⟨fun hs p ↦ ?_, fun h ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := tensorPowToBinaryForms_surjective R n p
    have h0 : s ((stdObj R ◁ tensorPowToBinaryForms R (n + 1)) (tensorPowCup (stdObj R) n x)) = 0 :=
      (ConcreteCategory.congr_hom hs x).trans (FGComoduleCat.zero_apply x)
    exact ((congrArg (· + _) h0).trans (zero_add _)).symm.trans (key x)
  · let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup R
    exact (add_eq_right.mp ((key x).trans (h _).symm)).trans (FGComoduleCat.zero_apply x).symm

/-- Up to sign, multiplication by the determinant on `1 ⊗ p` is the image of the cup. -/
private theorem binaryFormsDetMulHom_oneForm_tmul (n : ℕ) (p : binaryForms R n) :
    binaryFormsDetMulHom R 0 n (oneForm R ⊗ₜ[R] p) +
        ((standardIsoLinearForms R).hom ⊗ₘ 𝟙 (formsObj R (n + 1))) (stdMul R n 1 0 p) =
      ((standardIsoLinearForms R).hom ⊗ₘ 𝟙 (formsObj R (n + 1))) (stdMul R n 0 1 p) := by
  have hi : Function.Injective (Comodule.Hom.tensorMap
      (Subcomodule.subtype (binaryForms R (0 + 1)))
        (Subcomodule.subtype (binaryForms R (n + 1)))) :=
    TensorProduct.map_injective_of_flat_flat _ _ (Subcomodule.subtype_injective _)
      (Subcomodule.subtype_injective _)
  have h (i j : Fin 2) : Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms R (0 + 1)))
      (Subcomodule.subtype (binaryForms R (n + 1)))
        (((standardIsoLinearForms R).hom ⊗ₘ 𝟙 (formsObj R (n + 1))) (stdMul R n i j p)) =
      (((Pi.single i 1 : Fin 2 → R) 0 • X 1 - (Pi.single i 1 : Fin 2 → R) 1 • X 0) ⊗ₜ[R]
        (((Pi.single j 1 : Fin 2 → R) 0 • (X 1 : MvPolynomial (Fin 2) R) -
          (Pi.single j 1 : Fin 2 → R) 1 • X 0) * (p : MvPolynomial (Fin 2) R)) :
          MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R) := by
    rw [← coe_mulMor_tmul, ← coe_standardIsoLinearForms_hom_apply]
    refine (congrArg (Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms R (0 + 1)))
      (Subcomodule.subtype (binaryForms R (n + 1))))
        (FGComoduleCat.tensorHom_tmul (standardIsoLinearForms R).hom (𝟙 (formsObj R (n + 1)))
          (Pi.single i 1 : Fin 2 → R)
          (mulMor R n ((Pi.single j 1 : Fin 2 → R) ⊗ₜ[R] p)))).trans ?_
    exact (Comodule.Hom.tensorMap_tmul _ _ _ _).trans
      (congrArg₂ (· ⊗ₜ[R] ·) (Subcomodule.subtype_apply _ _) (Subcomodule.subtype_apply _ _))
  refine hi ?_
  refine (map_add (Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms R (0 + 1)))
    (Subcomodule.subtype (binaryForms R (n + 1)))) _ _).trans ?_
  refine (congrArg₂ (· + ·) (tensorMap_subtype_binaryFormsDetMulHom_tmul _ _) (h 1 0)).trans ?_
  refine Eq.trans ?_ (h 0 1).symm
  simp [oneForm, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

/-- Vectors are linear forms, in the first factor of `V ⊗ R_(n+1)`. -/
private noncomputable abbrev stdTensorIso (n : ℕ) :
    stdObj R ⊗ formsObj R (n + 1) ≅ formsObj R 1 ⊗ formsObj R (n + 1) :=
  tensorIso (standardIsoLinearForms R) (Iso.refl (formsObj R (n + 1)))

private theorem stdTensorIso_inv_hom_apply (n : ℕ) (t : (stdObj R ⊗ formsObj R (n + 1) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) :
    (stdTensorIso R n).inv ((stdTensorIso R n).hom t) = t :=
  Iso.hom_inv_id_apply (stdTensorIso R n) t

/-- A morphism which kills the cup kills the multiples of the determinant. -/
private theorem comp_binaryFormsDetMulHom_eq_zero (n : ℕ)
    {W : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)}
    (s : stdObj R ⊗ formsObj R (n + 1) ⟶ W)
    (hs : tensorPowCup (stdObj R) n ≫ stdObj R ◁ tensorPowToBinaryForms R (n + 1) ≫ s = 0) :
    ((stdTensorIso R n).inv ≫ s).hom.toLinearMap ∘ₗ
      (binaryFormsDetMulHom R 0 n).toLinearMap = 0 := by
  refine TensorProduct.ext' fun c p ↦ ?_
  obtain ⟨a, rfl⟩ := exists_smul_oneForm R c
  have h1 : ((stdTensorIso R n).inv ≫ s) (binaryFormsDetMulHom R 0 n (oneForm R ⊗ₜ[R] p)) = 0 := by
    have h3 (t : (stdObj R ⊗ formsObj R (n + 1) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) :
        ((stdTensorIso R n).inv ≫ s) ((stdTensorIso R n).hom t) = s t :=
      congrArg s (stdTensorIso_inv_hom_apply R n t)
    let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup R
    refine add_eq_right.mp ((hom_apply_add R ((stdTensorIso R n).inv ≫ s) _ _).symm.trans
      ((congrArg ((stdTensorIso R n).inv ≫ s)
        (binaryFormsDetMulHom_oneForm_tmul R n p)).trans ?_))
    exact (h3 _).trans (((tensorPowCup_comp_eq_zero_iff R n s).mp hs p).trans (h3 _).symm)
  rw [← TensorProduct.smul_tmul', map_smul, LinearMap.comp_apply,
    FGComoduleCat.hom_toLinearMap_apply, Comodule.Hom.coe_toLinearMap]
  exact (congrArg (a • ·) h1).trans (smul_zero a)

/-- The product `V ⊗ R_(n+1) ⟶ R_(n+2)` is a cokernel of the cup. -/
private theorem exists_eq_mulMor_comp (n : ℕ)
    {W : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)}
    (s : stdObj R ⊗ formsObj R (n + 1) ⟶ W)
    (hs : tensorPowCup (stdObj R) n ≫ stdObj R ◁ tensorPowToBinaryForms R (n + 1) ≫ s = 0) :
    ∃ t, s = mulMor R (n + 1) ≫ t := by
  let e := stdTensorIso R n
  have he := stdTensorIso_inv_hom_apply R n
  have hd := comp_binaryFormsDetMulHom_eq_zero R n s hs
  -- By exactness, `s` identifies all elements which `mulMor R (n + 1)` identifies.
  have hm (x y : (stdObj R ⊗ formsObj R (n + 1) :
      FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)))
      (hxy : mulMor R (n + 1) x = mulMor R (n + 1) y) : s x = s y := by
    let x' : binaryForms R 1 ⊗[R] binaryForms R (n + 1) := e.hom x
    let y' : binaryForms R 1 ⊗[R] binaryForms R (n + 1) := e.hom y
    have h0 : binaryFormsMulHom R (0 + 1) (n + 1) (x' - y') = 0 := by
      refine (map_sub (binaryFormsMulHom R 1 (n + 1)) x' y').trans (sub_eq_zero.mpr ?_)
      exact Subtype.ext ((mulMor_apply R (n + 1) x).symm.trans
        ((congrArg (fun p : binaryForms R (n + 2) ↦ (p : MvPolynomial (Fin 2) R)) hxy).trans
          (mulMor_apply R (n + 1) y)))
    obtain ⟨z, hz⟩ := (exact_binaryFormsDetMulHom_binaryFormsMulHom _).mp h0
    have h1 : (e.inv ≫ s) x' = (e.inv ≫ s) y' := by
      rw [← sub_add_cancel x' y', ← hz]
      refine (hom_apply_add R (e.inv ≫ s) _ _).trans ?_
      exact (congrArg (· + _) (LinearMap.congr_fun hd z)).trans (zero_add _)
    exact (congrArg s (he x)).symm.trans (h1.trans (congrArg s (he y)))
  exact ⟨FGComoduleCat.ofHom (s.hom.descOfSurjective (mulMor R (n + 1)).hom
    (mulMor_surjective R (n + 1)) hm), ConcreteCategory.hom_ext _ _ fun x ↦
      (Comodule.Hom.descOfSurjective_apply s.hom (mulMor R (n + 1)).hom _ hm x).symm⟩

/-! ### The results -/

/-- The cup is zero in the product. -/
private theorem tensorPowCup_comp_tensorPowToBinaryForms (n : ℕ) :
    tensorPowCup (stdObj R) n ≫ tensorPowToBinaryForms R (n + 2) = 0 := by
  rw [tensorPowToBinaryForms_succ]
  refine (tensorPowCup_comp_eq_zero_iff R n (mulMor R (n + 1))).mpr fun p ↦ Subtype.ext ?_
  have h (i j : Fin 2) : ((mulMor R (n + 1) (stdMul R n i j p) : binaryForms R (n + 2)) :
      MvPolynomial (Fin 2) R) =
      ((Pi.single i 1 : Fin 2 → R) 0 • (X 1 : MvPolynomial (Fin 2) R) -
          (Pi.single i 1 : Fin 2 → R) 1 • X 0) *
        (((Pi.single j 1 : Fin 2 → R) 0 • (X 1 : MvPolynomial (Fin 2) R) -
            (Pi.single j 1 : Fin 2 → R) 1 • X 0) * (p : MvPolynomial (Fin 2) R)) := by
    rw [← coe_mulMor_tmul, ← coe_mulMor_tmul]
    -- By the definition of `stdMul`.
    rfl
  refine (h 0 1).trans (Eq.trans ?_ (h 1 0).symm)
  simp
  ring

/-- The product of linear forms kills the Temperley–Lieb generators. -/
@[reassoc]
theorem tlGen_comp_tensorPowToBinaryForms {n i : ℕ} (hi : i + 1 < n) :
    tlGen (FGComoduleCat.of (Fin 2 → R)) n i ≫ tensorPowToBinaryForms R n = 0 :=
  Quiver.Hom.tlGen_comp_tensorPowQuotient _ _ (tensorPowCup_comp_tensorPowToBinaryForms R) hi

/-- **The binary forms of degree `n` are the universal quotient of the tensor power on which the
Temperley–Lieb generators vanish**, over every commutative ring: a morphism kills the generators if
and only if it factors through the product of linear forms, and then the factorization is unique. -/
theorem tlGen_comp_eq_zero_iff_existsUnique_tensorPowToBinaryForms {n : ℕ}
    {W : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)}
    (g : tensorPow (FGComoduleCat.of (Fin 2 → R)) n ⟶ W) :
    (∀ i, i + 1 < n → tlGen (FGComoduleCat.of (Fin 2 → R)) n i ≫ g = 0) ↔
      ∃! s, tensorPowToBinaryForms R n ≫ s = g :=
  Quiver.Hom.tlGen_comp_eq_zero_iff_existsUnique _ _ (tensorPowCup_comp_tensorPowToBinaryForms R)
    (fun n _ s hs ↦ exists_eq_mulMor_comp R n s hs) g

/-- **The binary forms are the image of the Jones–Wenzl projection.** If `n !` is invertible in the
commutative ring `R`, then the product of linear forms has a section `s`, and the product followed
by `s` is the Jones–Wenzl projection. So the binary forms of degree `n` are the direct summand of
the `n`-th tensor power of the standard representation which the projection cuts out. -/
theorem exists_section_tensorPowToBinaryForms_jonesWenzl {n : ℕ}
    (hn : IsUnit (n.factorial : R)) :
    ∃ s : FGComoduleCat.of (binaryForms R n) ⟶ tensorPow (FGComoduleCat.of (Fin 2 → R)) n,
      s ≫ tensorPowToBinaryForms R n = 𝟙 _ ∧
        tensorPowToBinaryForms R n ≫ s = (tensorPowTLHom (FGComoduleCat.of (Fin 2 → R))
          (standardPairing_circle R) n (TemperleyLieb.jonesWenzl (-2) n)).asHom :=
  exists_comp_eq_tensorPowTLHom_jonesWenzl _
    (fun _ hj ↦ isUnit_qInt_neg_two_of_isUnit_factorial hn hj) _
    (fun _ hi ↦ tlGen_comp_tensorPowToBinaryForms R hi) fun g hg ↦
      let ⟨s, hs, _⟩ := (tlGen_comp_eq_zero_iff_existsUnique_tensorPowToBinaryForms R g).mp hg
      ⟨s, hs.symm⟩

end TauCeti.SpecialLinear
