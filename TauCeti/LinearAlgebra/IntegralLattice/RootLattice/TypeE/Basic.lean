/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
public import TauCeti.LinearAlgebra.IntegralLattice.Level
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum
public import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin

/-!
# The exceptional root lattices `E₆`, `E₇`, `E₈` and their discriminant forms

The root lattice of an exceptional simply laced type is the integral lattice whose Gram
matrix in the simple-root basis is the corresponding Cartan matrix.  This file constructs the three
of them inside `Fin n → ℚ`, proves them even and nondegenerate, and computes their discriminant
forms:

```text
det E₆ = 3,   A_{E₆} ≃+ ℤ/3,   q(ϖ₁) = 2/3,
det E₇ = 2,   A_{E₇} ≃+ ℤ/2,   q(ϖ₇) = 3/4,
det E₈ = 1,   A_{E₈} = 0,      E₈ is unimodular.
```

Their levels are respectively `3`, `4`, and `1`, computed from these quadratic values
using `IntegralLattice.IsEven.level_eq_den` and the even-unimodular criterion.

The generators are the classes of the minuscule fundamental weights, `ϖ₁` for `E₆` and `ϖ₇` for
`E₇`, written in the simple-root coordinates that the inverse Cartan matrix dictates:

```text
3 ϖ₁ = 4α₁ + 3α₂ + 5α₃ + 6α₄ + 4α₅ + 2α₆,
2 ϖ₇ = 2α₁ + 3α₂ + 4α₃ + 6α₄ + 5α₅ + 4α₆ + 3α₇.
```

Those coordinates are verified against the lattice rather than assumed:
`form_typeE₆MinusculeWeight_typeE₆SimpleRoot` proves `⟨ϖ₁, αᵢ⟩ = δ_{i,1}` directly from the row
combinations of `CartanMatrix.E 6`, and likewise in type `E₇`.  The self-pairings
`⟨ϖ₁, ϖ₁⟩ = 4/3` and `⟨ϖ₇, ϖ₇⟩ = 3/2` follow, and give the displayed half-norm values.  The class
of `ϖ₁` has additive order exactly `3` because the first simple-root coordinate of `ϖ₁` is `4/3`,
and the discriminant group has that same order, so `ϖ₁` generates; the same argument with the
second coordinate `3/2` of `ϖ₇` and the order `2` settles type `E₇`.

The half-norm convention is `q_L(x) = ⟨x,x⟩ / 2` in `ℚ/ℤ`.  Nikulin's full-norm values for these
rows are `4/3` and `3/2`.

Both cyclic discriminant forms are presented through
`TauCeti.FiniteQuadraticModule.cyclic`, which builds the form on `ℤ/m` whose generator carries a
prescribed value; only the two torsion conditions on that value are checked here.

The Cartan matrices, their symmetry and their determinants are Mathlib's, in Bourbaki's numbering:
the branch node of the diagram is `α₄`, and `α₂` is the short arm.

## Main declarations

* `TauCeti.IntegralLattice.typeE₆RootLattice`, `typeE₇RootLattice`, `typeE₈RootLattice`: the three
  lattices, with Gram matrices `CartanMatrix.E 6`, `CartanMatrix.E 7`, `CartanMatrix.E 8`.
* `TauCeti.IntegralLattice.form_typeE₆SimpleRoot_typeE₆SimpleRoot` and its analogues: the
  simple-root Gram matrix is the Cartan matrix.
* `TauCeti.IntegralLattice.typeE₈CoordinateEquiv`: integer simple-root coordinates
  `ℤ⁸ ≃ₗ[ℤ] E₈`, in which the integral form is the Cartan form
  (`TauCeti.IntegralLattice.integralForm_typeE₈CoordinateEquiv`).
* `TauCeti.IntegralLattice.typeE₈SimpleRootBasis`: the simple roots as a `ℤ`-basis of `E₈`, in which
  the integral form is the Cartan matrix
  (`TauCeti.IntegralLattice.integralForm_typeE₈SimpleRootBasis`).
* `TauCeti.IntegralLattice.isEven_typeE₆RootLattice` and its analogues: the lattices are even.
* `TauCeti.IntegralLattice.isPosDef_typeE₆RootLattice` and its analogues: they are positive
  definite.
* `TauCeti.IntegralLattice.determinant_typeE₆RootLattice` and its analogues: the determinants are
  `3`, `2`, `1`.
* `TauCeti.IntegralLattice.typeE₆MinusculeWeight`, `typeE₇MinusculeWeight`: the minuscule
  fundamental weights `ϖ₁` and `ϖ₇`.
* `TauCeti.IntegralLattice.typeE₆DiscriminantGroupEquiv`: `ZMod 3 ≃+ A_{E₆}`.
* `TauCeti.IntegralLattice.typeE₇DiscriminantGroupEquiv`: `ZMod 2 ≃+ A_{E₇}`.
* `TauCeti.IntegralLattice.typeE₆StandardQuadraticModule` and its type-`E₇` analogue: the
  standard cyclic quadratic modules on `ZMod 3` and `ZMod 2`.
* `TauCeti.IntegralLattice.typeE₆DiscriminantQuadraticIsometry` and its type-`E₇` analogue:
  the standard cyclic modules are isometric to the corresponding discriminant forms.
* `TauCeti.IntegralLattice.discriminantQuadraticMap_typeE₆MinusculeWeightClass`: `q(ϖ₁) = 2/3`.
* `TauCeti.IntegralLattice.discriminantQuadraticMap_typeE₇MinusculeWeightClass`: `q(ϖ₇) = 3/4`.
* `TauCeti.IntegralLattice.isUnimodular_typeE₈RootLattice`: `E₈` is unimodular, so its discriminant
  form is trivial.
* `TauCeti.IntegralLattice.minimum_typeE₈RootLattice`: `E₈` has minimum `2`.
* `TauCeti.IntegralLattice.level_typeE₆RootLattice` and its analogues: the levels are `3`, `4`, `1`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §8.
* W. Ebeling, *Lattices and Codes*, Chapters 1 and 3.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, plates V, VI, VII.
-/

public section

namespace TauCeti

namespace IntegralLattice

/-! ## The root lattice of type `E₆` -/

/-- The root lattice of type `E₆`: the rank-six integral lattice on `Fin 6 → ℚ` whose Gram
matrix in the standard basis of simple roots is `CartanMatrix.E 6`. -/
noncomputable def typeE₆RootLattice : IntegralLattice (Fin 6 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 6)) (CartanMatrix.E 6) (CartanMatrix.E_isSymm 6)

/-- The `i`-th simple root of the type `E₆` root lattice, as a vector of the ambient space. -/
-- This is sealed so `Pi.basisFun_apply` does not rewrite beneath it and destabilize the simp API.
noncomputable def typeE₆SimpleRoot (i : Fin 6) : Fin 6 → ℚ := Pi.basisFun ℚ (Fin 6) i

/-- The `i`-th simple root of type `E₆` is the `i`-th standard coordinate vector. -/
@[simp]
theorem typeE₆SimpleRoot_apply (i j : Fin 6) :
    typeE₆SimpleRoot i j = if j = i then 1 else 0 := by
  simp [typeE₆SimpleRoot, Pi.basisFun_apply, Pi.single_apply]

/-- **The Gram matrix of the type `E₆` root lattice in its simple-root basis is the Cartan matrix
`CartanMatrix.E 6`.** -/
@[simp]
theorem form_typeE₆SimpleRoot_typeE₆SimpleRoot (i j : Fin 6) :
    typeE₆RootLattice.form (typeE₆SimpleRoot i) (typeE₆SimpleRoot j) =
      (((CartanMatrix.E 6) i j : ℤ) : ℚ) := by
  rw [typeE₆SimpleRoot, typeE₆SimpleRoot, typeE₆RootLattice]
  exact form_ofGramMatrix_basisFun_basisFun _ _ i j

/-- The simple roots, as a `ℤ`-basis of the type `E₆` root lattice. -/
noncomputable def typeE₆SimpleRootBasis : Module.Basis (Fin 6) ℤ typeE₆RootLattice :=
  ofGramMatrix.basis (Pi.basisFun ℚ (Fin 6)) (CartanMatrix.E 6) (CartanMatrix.E_isSymm 6)

/-- The simple-root basis agrees with the ambient simple roots. -/
@[simp]
theorem coe_typeE₆SimpleRootBasis_apply (i : Fin 6) :
    (typeE₆SimpleRootBasis i : Fin 6 → ℚ) = typeE₆SimpleRoot i :=
  ofGramMatrix.coe_basis _ _ _ i

/-- The Gram matrix in the simple-root basis is the type `E₆` Cartan matrix. -/
@[simp]
theorem gramMatrix_typeE₆SimpleRootBasis :
    typeE₆RootLattice.gramMatrix typeE₆SimpleRootBasis = CartanMatrix.E 6 :=
  gramMatrix_ofGramMatrix _ _ _

/-- Each simple-root basis vector of type `E₆` has squared norm `2`. -/
@[simp]
theorem integralNorm_typeE₆SimpleRootBasis (i : Fin 6) :
    typeE₆RootLattice.integralNorm (typeE₆SimpleRootBasis i) = 2 := by
  rw [integralNorm_apply, ← gramMatrix_apply, gramMatrix_typeE₆SimpleRootBasis]
  revert i
  decide

/-- A vector belongs to the type `E₆` root lattice exactly when all of its simple-root coordinates
are integers. -/
@[simp]
theorem mem_typeE₆RootLattice_carrier_iff (x : Fin 6 → ℚ) :
    x ∈ typeE₆RootLattice.carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i := by
  rw [typeE₆RootLattice]
  exact mem_ofGramMatrix_basisFun_carrier_iff _ _ x

/-- **The type `E₆` root lattice is positive definite**, its Gram matrix being the positive
definite Cartan matrix of the type. -/
theorem isPosDef_typeE₆RootLattice : typeE₆RootLattice.IsPosDef :=
  (isPosDef_ofGramMatrix_iff _ _ _).mpr posDef_map_intCast_cartanMatrix_E6

/-- The type `E₆` root lattice is nondegenerate, being positive definite. -/
instance instIsNondegenerateTypeE₆RootLattice : typeE₆RootLattice.IsNondegenerate :=
  ⟨(isPosDef_iff_isPosSemidef_and_nondegenerate _).mp isPosDef_typeE₆RootLattice |>.2⟩

/-- The type `E₆` root lattice is even: every diagonal Cartan entry is `2`. -/
theorem isEven_typeE₆RootLattice : typeE₆RootLattice.IsEven := by
  rw [typeE₆RootLattice, isEven_ofGramMatrix_iff]
  decide

/-- **The determinant of the type `E₆` root lattice is `3`.** -/
@[simp]
theorem determinant_typeE₆RootLattice : typeE₆RootLattice.determinant = 3 := by
  rw [typeE₆RootLattice, determinant_ofGramMatrix]
  convert CartanMatrix.E₆_det

/-- The discriminant of the type `E₆` root lattice is `3`. -/
@[simp]
theorem discriminant_typeE₆RootLattice : typeE₆RootLattice.discriminant = 3 := by
  rw [discriminant_def, determinant_typeE₆RootLattice]
  decide

/-- **The discriminant group of the type `E₆` root lattice has order `3`.** -/
@[simp]
theorem natCard_discriminantGroup_typeE₆RootLattice :
    Nat.card typeE₆RootLattice.DiscriminantGroup = 3 := by
  rw [natCard_discriminantGroup, discriminant_typeE₆RootLattice]

/-! ### The minuscule fundamental weight of type `E₆` -/

/-- The simple-root coordinates of `3ϖ₁` in type `E₆`, from Bourbaki plate V:
`3ϖ₁ = 4α₁ + 3α₂ + 5α₃ + 6α₄ + 4α₅ + 2α₆`. -/
private def typeE₆WeightCoeff : Fin 6 → ℤ := ![4, 3, 5, 6, 4, 2]

/-- The minuscule fundamental weight `ϖ₁` of type `E₆`, in simple-root coordinates. -/
def typeE₆MinusculeWeight : Fin 6 → ℚ :=
  fun j ↦ (typeE₆WeightCoeff j : ℚ) / 3

/-- The simple-root coordinates of the minuscule weight `ϖ₁` of type `E₆`:
`(4, 3, 5, 6, 4, 2) / 3`. -/
@[simp]
theorem typeE₆MinusculeWeight_apply (j : Fin 6) :
    typeE₆MinusculeWeight j =
      ((![4, 3, 5, 6, 4, 2] : Fin 6 → ℤ) j : ℚ) / 3 := by
  rw [typeE₆MinusculeWeight, typeE₆WeightCoeff]

/-- The row combinations of `CartanMatrix.E 6` against the coordinates of `3ϖ₁`. -/
private theorem sum_cartanMatrixE₆_mul_weightCoeff :
    ∀ i : Fin 6, ∑ j, (CartanMatrix.E 6) i j * typeE₆WeightCoeff j = if i = 0 then 3 else 0 := by
  decide

/-- The coordinates of `ϖ₁` are the integer coordinates `typeE₆WeightCoeff` divided by `3`. -/
private theorem typeE₆MinusculeWeight_eq_div :
    typeE₆MinusculeWeight = fun j ↦ (typeE₆WeightCoeff j : ℚ) / ((3 : ℤ) : ℚ) := by
  funext j
  simp [typeE₆MinusculeWeight]

/-- The row combinations of `CartanMatrix.E 6` against `ϖ₁` are `δ_{i, 0}`. -/
private theorem sum_cartanMatrixE₆_mul_minusculeWeight :
    ∀ i : Fin 6, ∑ j, (((CartanMatrix.E 6) i j : ℤ) : ℚ) * typeE₆MinusculeWeight j =
      if i = 0 then 1 else 0 := by
  rw [typeE₆MinusculeWeight_eq_div]
  exact Matrix.sum_mul_div_eq_ite _ typeE₆WeightCoeff 3 (by norm_num) 0
    sum_cartanMatrixE₆_mul_weightCoeff

/-- **The minuscule weight `ϖ₁` pairs to `1` with the first simple root and to `0` with the
others.** -/
@[simp]
theorem form_typeE₆MinusculeWeight_typeE₆SimpleRoot (i : Fin 6) :
    typeE₆RootLattice.form typeE₆MinusculeWeight (typeE₆SimpleRoot i) = if i = 0 then 1 else 0 := by
  rw [typeE₆SimpleRoot, typeE₆RootLattice, form_ofGramMatrix_basisFun_right]
  exact sum_cartanMatrixE₆_mul_minusculeWeight i

/-- **The self-pairing of the minuscule weight `ϖ₁` of type `E₆` is `4/3`.** -/
@[simp]
theorem form_typeE₆MinusculeWeight_self :
    typeE₆RootLattice.form typeE₆MinusculeWeight typeE₆MinusculeWeight = 4 / 3 := by
  rw [typeE₆RootLattice]
  refine (form_ofGramMatrix_basisFun_of_sum_eq_ite _ _ _ 0
    sum_cartanMatrixE₆_mul_minusculeWeight _).trans ?_
  have hcoeff : typeE₆WeightCoeff 0 = 4 := by decide
  rw [typeE₆MinusculeWeight_eq_div]
  beta_reduce
  rw [hcoeff]
  norm_num

/-- The minuscule weight `ϖ₁` lies in the dual lattice: it pairs integrally with every simple
root, hence with the whole lattice. -/
theorem typeE₆MinusculeWeight_mem_dualCarrier :
    typeE₆MinusculeWeight ∈ typeE₆RootLattice.dualCarrier := by
  rw [typeE₆RootLattice]
  exact mem_ofGramMatrix_basisFun_dualCarrier_of_sum_eq_ite _ _ _ 0
    sum_cartanMatrixE₆_mul_minusculeWeight

/-- The minuscule weight `ϖ₁` of type `E₆`, as a vector of the dual lattice. -/
noncomputable def typeE₆MinusculeWeightDual : typeE₆RootLattice.dualCarrier :=
  ⟨typeE₆MinusculeWeight, typeE₆MinusculeWeight_mem_dualCarrier⟩

/-- The minuscule weight `ϖ₁` of type `E₆`, read as an element of the dual lattice, has the same
coordinates. -/
@[simp]
theorem coe_typeE₆MinusculeWeightDual :
    (typeE₆MinusculeWeightDual : Fin 6 → ℚ) = typeE₆MinusculeWeight := by
  rw [typeE₆MinusculeWeightDual]

/-- The discriminant class of the minuscule weight `ϖ₁` of type `E₆`. -/
noncomputable def typeE₆MinusculeWeightClass : typeE₆RootLattice.DiscriminantGroup :=
  Submodule.Quotient.mk typeE₆MinusculeWeightDual

/-- The minuscule weight `ϖ₁` represents its discriminant class. -/
@[simp]
theorem mk_typeE₆MinusculeWeightDual :
    (Submodule.Quotient.mk typeE₆MinusculeWeightDual : typeE₆RootLattice.DiscriminantGroup) =
      typeE₆MinusculeWeightClass :=
  (rfl)

/-- **An integer multiple of `ϖ₁` lies in the type `E₆` root lattice exactly when `3` divides
it**: the first simple-root coordinate of `ϖ₁` is `4/3`. -/
theorem zsmul_typeE₆MinusculeWeightClass_eq_zero_iff (k : ℤ) :
    k • typeE₆MinusculeWeightClass = 0 ↔ (3 : ℤ) ∣ k := by
  rw [typeE₆MinusculeWeightClass, ← Submodule.Quotient.mk_smul,
    discriminantGroup_mk_eq_zero_iff, mem_typeE₆RootLattice_carrier_iff]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h 0
    simp only [typeE₆MinusculeWeightDual, SetLike.val_smul, Pi.smul_apply,
      typeE₆MinusculeWeight, zsmul_eq_mul] at hz
    have hcoeff : typeE₆WeightCoeff 0 = 4 := by decide
    rw [hcoeff] at hz
    push_cast at hz
    have hq : (3 : ℚ) * (z : ℚ) = 4 * (k : ℚ) := by
      field_simp at hz
      linarith
    have hz' : (3 : ℤ) * z = 4 * k := by exact_mod_cast hq
    exact ⟨z - k, by linarith⟩
  · rintro ⟨m, rfl⟩ i
    refine ⟨m * typeE₆WeightCoeff i, ?_⟩
    simp only [typeE₆MinusculeWeightDual, SetLike.val_smul, Pi.smul_apply,
      typeE₆MinusculeWeight, zsmul_eq_mul]
    push_cast
    ring

/-- **The class of the minuscule weight `ϖ₁` has additive order `3`.** -/
@[simp]
theorem addOrderOf_typeE₆MinusculeWeightClass :
    addOrderOf typeE₆MinusculeWeightClass = 3 := by
  refine addOrderOf_eq_prime ?_ fun h ↦ ?_
  · rw [← natCast_zsmul, zsmul_typeE₆MinusculeWeightClass_eq_zero_iff]
    norm_num
  · simpa using (zsmul_typeE₆MinusculeWeightClass_eq_zero_iff 1).mp (by simpa using h)

/-- **The class of the minuscule weight `ϖ₁` generates the discriminant group of type `E₆`.** -/
theorem zmultiples_typeE₆MinusculeWeightClass_eq_top :
    AddSubgroup.zmultiples typeE₆MinusculeWeightClass = ⊤ := by
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples, addOrderOf_typeE₆MinusculeWeightClass,
    natCard_discriminantGroup_typeE₆RootLattice]

/-- **The discriminant group of the type `E₆` root lattice is cyclic of order `3`**, with the class
of the minuscule weight `ϖ₁` as the image of `1`. -/
noncomputable def typeE₆DiscriminantGroupEquiv :
    ZMod 3 ≃+ typeE₆RootLattice.DiscriminantGroup :=
  zmodAddEquivOfGenerator
    (fun x ↦ by rw [zmultiples_typeE₆MinusculeWeightClass_eq_top]; exact AddSubgroup.mem_top x)
    natCard_discriminantGroup_typeE₆RootLattice

/-- Under `typeE₆DiscriminantGroupEquiv`, `1 : ZMod 3` maps to the class of the minuscule weight
`ϖ₁` of type `E₆`. -/
@[simp]
theorem typeE₆DiscriminantGroupEquiv_apply_one :
    typeE₆DiscriminantGroupEquiv 1 = typeE₆MinusculeWeightClass :=
  zmodAddEquivOfGenerator_apply_one _ _

/-- **The discriminant quadratic value of the minuscule weight `ϖ₁` of type `E₆` is `2/3`**, in the
half-norm convention. -/
@[simp]
theorem discriminantQuadraticMap_typeE₆MinusculeWeightClass :
    typeE₆RootLattice.discriminantQuadraticMap isEven_typeE₆RootLattice
        typeE₆MinusculeWeightClass = (((2 : ℚ) / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [typeE₆MinusculeWeightClass, discriminantQuadraticMap_mk]
  congr 1
  rw [coe_typeE₆MinusculeWeightDual, form_typeE₆MinusculeWeight_self]
  norm_num

/-- The level of the `E₆` root lattice is `3`. -/
@[simp]
theorem level_typeE₆RootLattice : typeE₆RootLattice.level = 3 :=
  (isEven_typeE₆RootLattice.level_eq_den _ zmultiples_typeE₆MinusculeWeightClass_eq_top
    discriminantQuadraticMap_typeE₆MinusculeWeightClass).trans (by norm_num)

/-- **The discriminant bilinear value of the minuscule weight `ϖ₁` of type `E₆` is `1/3`.** -/
@[simp]
theorem discriminantPairing_typeE₆MinusculeWeightClass_self :
    typeE₆RootLattice.discriminantPairing typeE₆MinusculeWeightClass typeE₆MinusculeWeightClass =
      (((1 : ℚ) / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [typeE₆MinusculeWeightClass, discriminantPairing_mk, coe_typeE₆MinusculeWeightDual,
    form_typeE₆MinusculeWeight_self, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff_mem_one]
  exact Submodule.mem_one.mpr ⟨1, by norm_num⟩

/-- The standard cyclic quadratic module of type `E₆`, on `ZMod 3`: the generator carries the
discriminant value `2/3` of the minuscule weight.  The two torsion conditions demanded by the
cyclic construction are `9 · (2/3) = 6` and `6 · (2/3) = 4`, both integers. -/
@[expose] noncomputable def typeE₆StandardQuadraticModule : FiniteQuadraticModule :=
  FiniteQuadraticModule.cyclic 3 (((2 : ℚ) / 3 : ℚ) : AddCircle (1 : ℚ))
    (AddCircle.zsmul_coe_eq_zero (c := 6) (by push_cast; ring))
    (AddCircle.zsmul_coe_eq_zero (c := 4) (by push_cast; ring))

/-- The generator of the standard type-`E₆` quadratic module has value `2/3`. -/
@[simp]
theorem typeE₆StandardQuadraticModule_quadratic_one :
    typeE₆StandardQuadraticModule.quadratic (1 : ZMod 3) =
      (((2 : ℚ) / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  unfold typeE₆StandardQuadraticModule
  rw [FiniteQuadraticModule.cyclic_quadratic, FiniteQuadraticModule.cyclicMap_one]

/-- The standard cyclic quadratic module of type `E₆` is isometric to the discriminant
quadratic module of the `E₆` root lattice. -/
noncomputable def typeE₆DiscriminantQuadraticIsometry :
    FiniteQuadraticModule.Isometry typeE₆StandardQuadraticModule
      (typeE₆RootLattice.discriminantQuadraticModule isEven_typeE₆RootLattice) :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator 3
    (FiniteQuadraticModule.cyclicMap 3 _ _ _)
    (typeE₆RootLattice.discriminantQuadraticMap isEven_typeE₆RootLattice)
    typeE₆DiscriminantGroupEquiv (by
      rw [typeE₆DiscriminantGroupEquiv_apply_one,
        discriminantQuadraticMap_typeE₆MinusculeWeightClass,
        FiniteQuadraticModule.cyclicMap_one])

/-- The underlying additive equivalence of the type-`E₆` quadratic isometry. -/
@[simp]
theorem typeE₆DiscriminantQuadraticIsometry_toAddEquiv :
    typeE₆DiscriminantQuadraticIsometry.toAddEquiv = typeE₆DiscriminantGroupEquiv :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator_toAddEquiv 3 _ _ _ _

/-- The type-`E₆` quadratic isometry acts through the discriminant-group equivalence. -/
@[simp]
theorem typeE₆DiscriminantQuadraticIsometry_apply (x : ZMod 3) :
    typeE₆DiscriminantQuadraticIsometry x = typeE₆DiscriminantGroupEquiv x :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator_apply 3 _ _ _ _ x

/-! ## The root lattice of type `E₇` -/

/-- The root lattice of type `E₇`: the rank-seven integral lattice on `Fin 7 → ℚ` whose
Gram matrix in the standard basis of simple roots is `CartanMatrix.E 7`. -/
noncomputable def typeE₇RootLattice : IntegralLattice (Fin 7 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 7)) (CartanMatrix.E 7) (CartanMatrix.E_isSymm 7)

/-- The `i`-th simple root of the type `E₇` root lattice, as a vector of the ambient space. -/
-- This is sealed so `Pi.basisFun_apply` does not rewrite beneath it and destabilize the simp API.
noncomputable def typeE₇SimpleRoot (i : Fin 7) : Fin 7 → ℚ := Pi.basisFun ℚ (Fin 7) i

/-- The `i`-th simple root of type `E₇` is the `i`-th standard coordinate vector. -/
@[simp]
theorem typeE₇SimpleRoot_apply (i j : Fin 7) :
    typeE₇SimpleRoot i j = if j = i then 1 else 0 := by
  simp [typeE₇SimpleRoot, Pi.basisFun_apply, Pi.single_apply]

/-- **The Gram matrix of the type `E₇` root lattice in its simple-root basis is the Cartan matrix
`CartanMatrix.E 7`.** -/
@[simp]
theorem form_typeE₇SimpleRoot_typeE₇SimpleRoot (i j : Fin 7) :
    typeE₇RootLattice.form (typeE₇SimpleRoot i) (typeE₇SimpleRoot j) =
      (((CartanMatrix.E 7) i j : ℤ) : ℚ) := by
  rw [typeE₇SimpleRoot, typeE₇SimpleRoot, typeE₇RootLattice]
  exact form_ofGramMatrix_basisFun_basisFun _ _ i j

/-- The simple roots, as a `ℤ`-basis of the type `E₇` root lattice. -/
noncomputable def typeE₇SimpleRootBasis : Module.Basis (Fin 7) ℤ typeE₇RootLattice :=
  ofGramMatrix.basis (Pi.basisFun ℚ (Fin 7)) (CartanMatrix.E 7) (CartanMatrix.E_isSymm 7)

/-- The simple-root basis agrees with the ambient simple roots. -/
@[simp]
theorem coe_typeE₇SimpleRootBasis_apply (i : Fin 7) :
    (typeE₇SimpleRootBasis i : Fin 7 → ℚ) = typeE₇SimpleRoot i :=
  ofGramMatrix.coe_basis _ _ _ i

/-- The Gram matrix in the simple-root basis is the type `E₇` Cartan matrix. -/
@[simp]
theorem gramMatrix_typeE₇SimpleRootBasis :
    typeE₇RootLattice.gramMatrix typeE₇SimpleRootBasis = CartanMatrix.E 7 :=
  gramMatrix_ofGramMatrix _ _ _

/-- Each simple-root basis vector of type `E₇` has squared norm `2`. -/
@[simp]
theorem integralNorm_typeE₇SimpleRootBasis (i : Fin 7) :
    typeE₇RootLattice.integralNorm (typeE₇SimpleRootBasis i) = 2 := by
  rw [integralNorm_apply, ← gramMatrix_apply, gramMatrix_typeE₇SimpleRootBasis]
  revert i
  decide

/-- A vector belongs to the type `E₇` root lattice exactly when all of its simple-root coordinates
are integers. -/
@[simp]
theorem mem_typeE₇RootLattice_carrier_iff (x : Fin 7 → ℚ) :
    x ∈ typeE₇RootLattice.carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i := by
  rw [typeE₇RootLattice]
  exact mem_ofGramMatrix_basisFun_carrier_iff _ _ x

/-- **The type `E₇` root lattice is positive definite**, its Gram matrix being the positive
definite Cartan matrix of the type. -/
theorem isPosDef_typeE₇RootLattice : typeE₇RootLattice.IsPosDef :=
  (isPosDef_ofGramMatrix_iff _ _ _).mpr posDef_map_intCast_cartanMatrix_E7

/-- The type `E₇` root lattice is nondegenerate, being positive definite. -/
instance instIsNondegenerateTypeE₇RootLattice : typeE₇RootLattice.IsNondegenerate :=
  ⟨(isPosDef_iff_isPosSemidef_and_nondegenerate _).mp isPosDef_typeE₇RootLattice |>.2⟩

/-- The type `E₇` root lattice is even: every diagonal Cartan entry is `2`. -/
theorem isEven_typeE₇RootLattice : typeE₇RootLattice.IsEven := by
  rw [typeE₇RootLattice, isEven_ofGramMatrix_iff]
  decide

/-- **The determinant of the type `E₇` root lattice is `2`.** -/
@[simp]
theorem determinant_typeE₇RootLattice : typeE₇RootLattice.determinant = 2 := by
  rw [typeE₇RootLattice, determinant_ofGramMatrix]
  convert CartanMatrix.E₇_det

/-- The discriminant of the type `E₇` root lattice is `2`. -/
@[simp]
theorem discriminant_typeE₇RootLattice : typeE₇RootLattice.discriminant = 2 := by
  rw [discriminant_def, determinant_typeE₇RootLattice]
  decide

/-- **The discriminant group of the type `E₇` root lattice has order `2`.** -/
@[simp]
theorem natCard_discriminantGroup_typeE₇RootLattice :
    Nat.card typeE₇RootLattice.DiscriminantGroup = 2 := by
  rw [natCard_discriminantGroup, discriminant_typeE₇RootLattice]

/-! ### The minuscule fundamental weight of type `E₇` -/

/-- The simple-root coordinates of `2ϖ₇` in type `E₇`, from Bourbaki plate VI:
`2ϖ₇ = 2α₁ + 3α₂ + 4α₃ + 6α₄ + 5α₅ + 4α₆ + 3α₇`. -/
private def typeE₇WeightCoeff : Fin 7 → ℤ := ![2, 3, 4, 6, 5, 4, 3]

/-- The minuscule fundamental weight `ϖ₇` of type `E₇`, in simple-root coordinates. -/
def typeE₇MinusculeWeight : Fin 7 → ℚ :=
  fun j ↦ (typeE₇WeightCoeff j : ℚ) / 2

/-- The coordinates of the minuscule weight of `E₇`: `(2, 3, 4, 6, 5, 4, 3) / 2`. -/
@[simp]
theorem typeE₇MinusculeWeight_apply (j : Fin 7) :
    typeE₇MinusculeWeight j =
      ((![2, 3, 4, 6, 5, 4, 3] : Fin 7 → ℤ) j : ℚ) / 2 := by
  rw [typeE₇MinusculeWeight, typeE₇WeightCoeff]

/-- The row combinations of `CartanMatrix.E 7` against the coordinates of `2ϖ₇`. -/
private theorem sum_cartanMatrixE₇_mul_weightCoeff :
    ∀ i : Fin 7, ∑ j, (CartanMatrix.E 7) i j * typeE₇WeightCoeff j = if i = 6 then 2 else 0 := by
  decide

/-- The coordinates of `ϖ₇` are the integer coordinates `typeE₇WeightCoeff` divided by `2`. -/
private theorem typeE₇MinusculeWeight_eq_div :
    typeE₇MinusculeWeight = fun j ↦ (typeE₇WeightCoeff j : ℚ) / ((2 : ℤ) : ℚ) := by
  funext j
  simp [typeE₇MinusculeWeight]

/-- The row combinations of `CartanMatrix.E 7` against `ϖ₇` are `δ_{i, 6}`. -/
private theorem sum_cartanMatrixE₇_mul_minusculeWeight :
    ∀ i : Fin 7, ∑ j, (((CartanMatrix.E 7) i j : ℤ) : ℚ) * typeE₇MinusculeWeight j =
      if i = 6 then 1 else 0 := by
  rw [typeE₇MinusculeWeight_eq_div]
  exact Matrix.sum_mul_div_eq_ite _ typeE₇WeightCoeff 2 (by norm_num) 6
    sum_cartanMatrixE₇_mul_weightCoeff

/-- **The minuscule weight `ϖ₇` pairs to `1` with the seventh simple root and to `0` with the
others.** -/
@[simp]
theorem form_typeE₇MinusculeWeight_typeE₇SimpleRoot (i : Fin 7) :
    typeE₇RootLattice.form typeE₇MinusculeWeight (typeE₇SimpleRoot i) = if i = 6 then 1 else 0 := by
  rw [typeE₇SimpleRoot, typeE₇RootLattice, form_ofGramMatrix_basisFun_right]
  exact sum_cartanMatrixE₇_mul_minusculeWeight i

/-- **The self-pairing of the minuscule weight `ϖ₇` of type `E₇` is `3/2`.** -/
@[simp]
theorem form_typeE₇MinusculeWeight_self :
    typeE₇RootLattice.form typeE₇MinusculeWeight typeE₇MinusculeWeight = 3 / 2 := by
  rw [typeE₇RootLattice]
  refine (form_ofGramMatrix_basisFun_of_sum_eq_ite _ _ _ 6
    sum_cartanMatrixE₇_mul_minusculeWeight _).trans ?_
  have hcoeff : typeE₇WeightCoeff 6 = 3 := by decide
  rw [typeE₇MinusculeWeight_eq_div]
  beta_reduce
  rw [hcoeff]
  norm_num

/-- The minuscule weight `ϖ₇` lies in the dual lattice: it pairs integrally with every simple
root, hence with the whole lattice. -/
theorem typeE₇MinusculeWeight_mem_dualCarrier :
    typeE₇MinusculeWeight ∈ typeE₇RootLattice.dualCarrier := by
  rw [typeE₇RootLattice]
  exact mem_ofGramMatrix_basisFun_dualCarrier_of_sum_eq_ite _ _ _ 6
    sum_cartanMatrixE₇_mul_minusculeWeight

/-- The minuscule weight `ϖ₇` of type `E₇`, as a vector of the dual lattice. -/
noncomputable def typeE₇MinusculeWeightDual : typeE₇RootLattice.dualCarrier :=
  ⟨typeE₇MinusculeWeight, typeE₇MinusculeWeight_mem_dualCarrier⟩

/-- The minuscule weight of `E₇`, read as an element of the dual lattice, has the same
coordinates. -/
@[simp]
theorem coe_typeE₇MinusculeWeightDual :
    (typeE₇MinusculeWeightDual : Fin 7 → ℚ) = typeE₇MinusculeWeight := by
  rw [typeE₇MinusculeWeightDual]

/-- The discriminant class of the minuscule weight `ϖ₇` of type `E₇`. -/
noncomputable def typeE₇MinusculeWeightClass : typeE₇RootLattice.DiscriminantGroup :=
  Submodule.Quotient.mk typeE₇MinusculeWeightDual

/-- The minuscule weight `ϖ₇` represents its discriminant class. -/
@[simp]
theorem mk_typeE₇MinusculeWeightDual :
    (Submodule.Quotient.mk typeE₇MinusculeWeightDual : typeE₇RootLattice.DiscriminantGroup) =
      typeE₇MinusculeWeightClass :=
  (rfl)

/-- **An integer multiple of `ϖ₇` lies in the type `E₇` root lattice exactly when `2` divides
it**: the second simple-root coordinate of `ϖ₇` is `3/2`. -/
theorem zsmul_typeE₇MinusculeWeightClass_eq_zero_iff (k : ℤ) :
    k • typeE₇MinusculeWeightClass = 0 ↔ (2 : ℤ) ∣ k := by
  rw [typeE₇MinusculeWeightClass, ← Submodule.Quotient.mk_smul,
    discriminantGroup_mk_eq_zero_iff, mem_typeE₇RootLattice_carrier_iff]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h 1
    simp only [typeE₇MinusculeWeightDual, SetLike.val_smul, Pi.smul_apply,
      typeE₇MinusculeWeight, zsmul_eq_mul] at hz
    have hcoeff : typeE₇WeightCoeff 1 = 3 := by decide
    rw [hcoeff] at hz
    push_cast at hz
    have hq : (2 : ℚ) * (z : ℚ) = 3 * (k : ℚ) := by
      field_simp at hz
      linarith
    have hz' : (2 : ℤ) * z = 3 * k := by exact_mod_cast hq
    exact ⟨z - k, by linarith⟩
  · rintro ⟨m, rfl⟩ i
    refine ⟨m * typeE₇WeightCoeff i, ?_⟩
    simp only [typeE₇MinusculeWeightDual, SetLike.val_smul, Pi.smul_apply,
      typeE₇MinusculeWeight, zsmul_eq_mul]
    push_cast
    ring

/-- **The class of the minuscule weight `ϖ₇` has additive order `2`.** -/
@[simp]
theorem addOrderOf_typeE₇MinusculeWeightClass :
    addOrderOf typeE₇MinusculeWeightClass = 2 := by
  refine addOrderOf_eq_prime ?_ fun h ↦ ?_
  · rw [← natCast_zsmul, zsmul_typeE₇MinusculeWeightClass_eq_zero_iff]
    norm_num
  · simpa using (zsmul_typeE₇MinusculeWeightClass_eq_zero_iff 1).mp (by simpa using h)

/-- **The class of the minuscule weight `ϖ₇` generates the discriminant group of type `E₇`.** -/
theorem zmultiples_typeE₇MinusculeWeightClass_eq_top :
    AddSubgroup.zmultiples typeE₇MinusculeWeightClass = ⊤ := by
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples, addOrderOf_typeE₇MinusculeWeightClass,
    natCard_discriminantGroup_typeE₇RootLattice]

/-- **The discriminant group of the type `E₇` root lattice is cyclic of order `2`**, with the class
of the minuscule weight `ϖ₇` as the image of `1`. -/
noncomputable def typeE₇DiscriminantGroupEquiv :
    ZMod 2 ≃+ typeE₇RootLattice.DiscriminantGroup :=
  zmodAddEquivOfGenerator
    (fun x ↦ by rw [zmultiples_typeE₇MinusculeWeightClass_eq_top]; exact AddSubgroup.mem_top x)
    natCard_discriminantGroup_typeE₇RootLattice

/-- The generator `1` of `ℤ/2` corresponds to the class of the minuscule weight of `E₇`. -/
@[simp]
theorem typeE₇DiscriminantGroupEquiv_apply_one :
    typeE₇DiscriminantGroupEquiv 1 = typeE₇MinusculeWeightClass :=
  zmodAddEquivOfGenerator_apply_one _ _

/-- **The discriminant quadratic value of the minuscule weight `ϖ₇` of type `E₇` is `3/4`**, in the
half-norm convention. -/
@[simp]
theorem discriminantQuadraticMap_typeE₇MinusculeWeightClass :
    typeE₇RootLattice.discriminantQuadraticMap isEven_typeE₇RootLattice
        typeE₇MinusculeWeightClass = (((3 : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [typeE₇MinusculeWeightClass, discriminantQuadraticMap_mk]
  congr 1
  rw [coe_typeE₇MinusculeWeightDual, form_typeE₇MinusculeWeight_self]
  norm_num

/-- The level of the `E₇` root lattice is `4`, not the exponent `2` of its discriminant group. -/
@[simp]
theorem level_typeE₇RootLattice : typeE₇RootLattice.level = 4 :=
  (isEven_typeE₇RootLattice.level_eq_den _ zmultiples_typeE₇MinusculeWeightClass_eq_top
    discriminantQuadraticMap_typeE₇MinusculeWeightClass).trans (by norm_num)

/-- **The discriminant bilinear value of the minuscule weight `ϖ₇` of type `E₇` is `1/2`.** -/
@[simp]
theorem discriminantPairing_typeE₇MinusculeWeightClass_self :
    typeE₇RootLattice.discriminantPairing typeE₇MinusculeWeightClass typeE₇MinusculeWeightClass =
      (((1 : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [typeE₇MinusculeWeightClass, discriminantPairing_mk, coe_typeE₇MinusculeWeightDual,
    form_typeE₇MinusculeWeight_self, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff_mem_one]
  exact Submodule.mem_one.mpr ⟨1, by norm_num⟩

/-- The standard cyclic quadratic module of type `E₇`, on `ZMod 2`: the generator carries the
discriminant value `3/4` of the minuscule weight.  Here `4` is at once the square and the twice
condition demanded by the cyclic construction, and `4 · (3/4) = 3` is an integer. -/
@[expose] noncomputable def typeE₇StandardQuadraticModule : FiniteQuadraticModule :=
  -- both conditions read `4 · (3/4) = 3`, so one proof term serves twice
  have h : (4 : ℤ) • (((3 : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ)) = 0 :=
    AddCircle.zsmul_coe_eq_zero (c := 3) (by push_cast; ring)
  FiniteQuadraticModule.cyclic 2 (((3 : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ)) h h

/-- The generator of the standard type-`E₇` quadratic module has value `3/4`. -/
@[simp]
theorem typeE₇StandardQuadraticModule_quadratic_one :
    typeE₇StandardQuadraticModule.quadratic (1 : ZMod 2) =
      (((3 : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ)) := by
  unfold typeE₇StandardQuadraticModule
  rw [FiniteQuadraticModule.cyclic_quadratic, FiniteQuadraticModule.cyclicMap_one]

/-- The standard cyclic quadratic module of type `E₇` is isometric to the discriminant
quadratic module of the `E₇` root lattice. -/
noncomputable def typeE₇DiscriminantQuadraticIsometry :
    FiniteQuadraticModule.Isometry typeE₇StandardQuadraticModule
      (typeE₇RootLattice.discriminantQuadraticModule isEven_typeE₇RootLattice) :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator 2
    (FiniteQuadraticModule.cyclicMap 2 _ _ _)
    (typeE₇RootLattice.discriminantQuadraticMap isEven_typeE₇RootLattice)
    typeE₇DiscriminantGroupEquiv (by
      rw [typeE₇DiscriminantGroupEquiv_apply_one,
        discriminantQuadraticMap_typeE₇MinusculeWeightClass,
        FiniteQuadraticModule.cyclicMap_one])

/-- The underlying additive equivalence of the type-`E₇` quadratic isometry. -/
@[simp]
theorem typeE₇DiscriminantQuadraticIsometry_toAddEquiv :
    typeE₇DiscriminantQuadraticIsometry.toAddEquiv = typeE₇DiscriminantGroupEquiv :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator_toAddEquiv 2 _ _ _ _

/-- The type-`E₇` quadratic isometry acts through the discriminant-group equivalence. -/
@[simp]
theorem typeE₇DiscriminantQuadraticIsometry_apply (x : ZMod 2) :
    typeE₇DiscriminantQuadraticIsometry x = typeE₇DiscriminantGroupEquiv x :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator_apply 2 _ _ _ _ x

/-! ## The root lattice of type `E₈` -/

/-- The root lattice of type `E₈`: the rank-eight integral lattice on `Fin 8 → ℚ` whose
Gram matrix in the standard basis of simple roots is `CartanMatrix.E 8`. -/
noncomputable def typeE₈RootLattice : IntegralLattice (Fin 8 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 8)) (CartanMatrix.E 8) (CartanMatrix.E_isSymm 8)

/-- The type `E₈` root lattice is the Gram-matrix lattice of `CartanMatrix.E 8` in standard
coordinates. -/
-- Not a `simp` lemma: the type `E₈` API is stated for `typeE₈RootLattice` itself.
theorem typeE₈RootLattice_def :
    typeE₈RootLattice =
      ofGramMatrix (Pi.basisFun ℚ (Fin 8)) (CartanMatrix.E 8) (CartanMatrix.E_isSymm 8) :=
  (rfl)

open _root_.Matrix in
/-- The rational norm of an integer vector in simple-root coordinates is its integral
Cartan norm. -/
theorem norm_typeE₈RootLattice_intCast (v : Fin 8 → ℤ) :
    typeE₈RootLattice.norm (fun j ↦ (v j : ℚ)) =
      (((v ᵥ* CartanMatrix.E 8) ⬝ᵥ v : ℤ) : ℚ) :=
  norm_ofGramMatrix_basisFun_intCast _ _ v

open _root_.Matrix in
/-- The rational form of two integer vectors in simple-root coordinates is their integral Cartan
form. -/
theorem form_typeE₈RootLattice_intCast (u w : Fin 8 → ℤ) :
    typeE₈RootLattice.form (fun j ↦ (u j : ℚ)) (fun j ↦ (w j : ℚ)) =
      (((u ᵥ* CartanMatrix.E 8) ⬝ᵥ w : ℤ) : ℚ) :=
  form_ofGramMatrix_basisFun_intCast _ _ u w

/-- The `i`-th simple root of the type `E₈` root lattice, as a vector of the ambient space. -/
-- This is sealed so `Pi.basisFun_apply` does not rewrite beneath it and destabilize the simp API.
noncomputable def typeE₈SimpleRoot (i : Fin 8) : Fin 8 → ℚ := Pi.basisFun ℚ (Fin 8) i

/-- The `i`-th simple root of type `E₈` is the `i`-th standard coordinate vector. -/
@[simp]
theorem typeE₈SimpleRoot_apply (i j : Fin 8) :
    typeE₈SimpleRoot i j = if j = i then 1 else 0 := by
  simp [typeE₈SimpleRoot, Pi.basisFun_apply, Pi.single_apply]

/-- The `i`-th simple root of type `E₈` is the `i`-th standard basis vector. -/
-- Not a `simp` lemma: the definition is sealed so that `simp` keeps `typeE₈SimpleRoot i` intact.
theorem typeE₈SimpleRoot_eq_basisFun (i : Fin 8) :
    typeE₈SimpleRoot i = Pi.basisFun ℚ (Fin 8) i := by
  rw [typeE₈SimpleRoot]

/-- **The Gram matrix of the type `E₈` root lattice in its simple-root basis is the Cartan matrix
`CartanMatrix.E 8`.** -/
@[simp]
theorem form_typeE₈SimpleRoot_typeE₈SimpleRoot (i j : Fin 8) :
    typeE₈RootLattice.form (typeE₈SimpleRoot i) (typeE₈SimpleRoot j) =
      (((CartanMatrix.E 8) i j : ℤ) : ℚ) := by
  rw [typeE₈SimpleRoot, typeE₈SimpleRoot, typeE₈RootLattice]
  exact form_ofGramMatrix_basisFun_basisFun _ _ i j

/-- The carrier of the type `E₈` root lattice is the integral span of the simple roots. -/
-- This is not a `simp` lemma: it would rewrite the left-hand side of the `simp` lemma
-- `mem_typeE₈RootLattice_carrier_iff`.
theorem typeE₈RootLattice_carrier :
    typeE₈RootLattice.carrier = Submodule.span ℤ (Set.range (Pi.basisFun ℚ (Fin 8))) := by
  rw [typeE₈RootLattice]
  exact ofGramMatrix_carrier _ _ _

/-- A vector belongs to the type `E₈` root lattice exactly when all of its simple-root coordinates
are integers. -/
@[simp]
theorem mem_typeE₈RootLattice_carrier_iff (x : Fin 8 → ℚ) :
    x ∈ typeE₈RootLattice.carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i := by
  rw [typeE₈RootLattice]
  exact mem_ofGramMatrix_basisFun_carrier_iff _ _ x

/-- **Simple-root coordinates on `E₈`**: the identification of `ℤ⁸` with the type `E₈` root
lattice sending `v` to `∑ i, v i • αᵢ`. -/
noncomputable def typeE₈CoordinateEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] typeE₈RootLattice :=
  ofGramMatrixBasisFunEquiv (CartanMatrix.E 8) (CartanMatrix.E_isSymm 8) ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [typeE₈RootLattice_carrier, ofGramMatrix_carrier])

/-- An integer coordinate vector, viewed in the type `E₈` root lattice, is its rational cast. -/
@[simp]
theorem coe_typeE₈CoordinateEquiv_apply (v : Fin 8 → ℤ) :
    (typeE₈CoordinateEquiv v : Fin 8 → ℚ) = fun j ↦ (v j : ℚ) := by
  simp [typeE₈CoordinateEquiv]

open _root_.Matrix in
/-- The integral form of the type `E₈` root lattice in simple-root coordinates is the Cartan
form. -/
@[simp]
theorem integralForm_typeE₈CoordinateEquiv (u w : Fin 8 → ℤ) :
    typeE₈RootLattice.integralForm (typeE₈CoordinateEquiv u) (typeE₈CoordinateEquiv w) =
      (u ᵥ* CartanMatrix.E 8) ⬝ᵥ w := by
  apply Int.cast_injective (α := ℚ)
  rw [integralForm_cast, coe_typeE₈CoordinateEquiv_apply, coe_typeE₈CoordinateEquiv_apply]
  exact form_typeE₈RootLattice_intCast u w

/-- The simple roots, as a `ℤ`-basis of the type `E₈` root lattice. -/
noncomputable def typeE₈SimpleRootBasis : Module.Basis (Fin 8) ℤ typeE₈RootLattice :=
  ofGramMatrix.basis (Pi.basisFun ℚ (Fin 8)) (CartanMatrix.E 8) (CartanMatrix.E_isSymm 8)

/-- The simple-root basis agrees with the ambient simple roots. -/
@[simp]
theorem coe_typeE₈SimpleRootBasis_apply (i : Fin 8) :
    (typeE₈SimpleRootBasis i : Fin 8 → ℚ) = typeE₈SimpleRoot i :=
  ofGramMatrix.coe_basis _ _ _ i

/-- The `i`-th simple-root basis vector of type `E₈` has simple-root coordinates
`Pi.single i 1`. -/
theorem typeE₈SimpleRootBasis_apply (i : Fin 8) :
    typeE₈SimpleRootBasis i = typeE₈CoordinateEquiv (Pi.single i 1) := by
  apply Subtype.ext
  rw [coe_typeE₈SimpleRootBasis_apply, coe_typeE₈CoordinateEquiv_apply]
  ext j
  simp [typeE₈SimpleRoot_apply, Pi.single_apply]

/-- The Gram matrix in the simple-root basis is the type `E₈` Cartan matrix. -/
@[simp]
theorem gramMatrix_typeE₈SimpleRootBasis :
    typeE₈RootLattice.gramMatrix typeE₈SimpleRootBasis = CartanMatrix.E 8 :=
  gramMatrix_ofGramMatrix _ _ _

/-- The simple roots of type `E₈` pair by the Cartan matrix. -/
@[simp]
theorem integralForm_typeE₈SimpleRootBasis (i j : Fin 8) :
    typeE₈RootLattice.integralForm (typeE₈SimpleRootBasis i) (typeE₈SimpleRootBasis j) =
      CartanMatrix.E 8 i j := by
  rw [← gramMatrix_apply, gramMatrix_typeE₈SimpleRootBasis]

/-- Each simple-root basis vector of type `E₈` has squared norm `2`. -/
@[simp]
theorem integralNorm_typeE₈SimpleRootBasis (i : Fin 8) :
    typeE₈RootLattice.integralNorm (typeE₈SimpleRootBasis i) = 2 := by
  rw [integralNorm_apply, integralForm_typeE₈SimpleRootBasis]
  revert i
  decide

/-- **The type `E₈` root lattice is positive definite**, its Gram matrix being the positive
definite Cartan matrix of the type. -/
theorem isPosDef_typeE₈RootLattice : typeE₈RootLattice.IsPosDef :=
  (isPosDef_ofGramMatrix_iff _ _ _).mpr posDef_map_intCast_cartanMatrix_E8

/-- The type `E₈` root lattice is nondegenerate, being positive definite. -/
instance instIsNondegenerateTypeE₈RootLattice : typeE₈RootLattice.IsNondegenerate :=
  ⟨(isPosDef_iff_isPosSemidef_and_nondegenerate _).mp isPosDef_typeE₈RootLattice |>.2⟩

/-- The type `E₈` root lattice is even: every diagonal Cartan entry is `2`. -/
theorem isEven_typeE₈RootLattice : typeE₈RootLattice.IsEven := by
  rw [typeE₈RootLattice, isEven_ofGramMatrix_iff]
  decide

/-- **The type `E₈` root lattice has minimum `2`**: it is even and positive definite, and its
simple roots are roots, of norm `2`. -/
theorem minimum_typeE₈RootLattice : typeE₈RootLattice.minimum = 2 := by
  have hmem : typeE₈SimpleRoot 0 ∈ typeE₈RootLattice.carrier :=
    (mem_typeE₈RootLattice_carrier_iff _).mpr fun i ↦
      ⟨if i = 0 then 1 else 0, by simp [typeE₈SimpleRoot_apply]⟩
  refine isPosDef_typeE₈RootLattice.minimum_eq_two isEven_typeE₈RootLattice (x := ⟨_, hmem⟩) ?_
  have h : (typeE₈RootLattice.integralNorm ⟨_, hmem⟩ : ℚ) = 2 := by
    rw [integralNorm_cast, norm_apply, form_typeE₈SimpleRoot_typeE₈SimpleRoot]
    decide
  exact_mod_cast h

/-- **The determinant of the type `E₈` root lattice is `1`.** -/
@[simp]
theorem determinant_typeE₈RootLattice : typeE₈RootLattice.determinant = 1 := by
  rw [typeE₈RootLattice, determinant_ofGramMatrix]
  convert CartanMatrix.E₈_det

/-- The discriminant of the type `E₈` root lattice is `1`. -/
@[simp]
theorem discriminant_typeE₈RootLattice : typeE₈RootLattice.discriminant = 1 := by
  rw [discriminant_def, determinant_typeE₈RootLattice]
  decide

/-- **The type `E₈` root lattice is unimodular**: its Cartan determinant is `1`. -/
theorem isUnimodular_typeE₈RootLattice : typeE₈RootLattice.IsUnimodular := by
  rw [isUnimodular_iff_isUnit_determinant, determinant_typeE₈RootLattice]
  exact isUnit_one

/-- The even unimodular `E₈` root lattice has level `1`. -/
@[simp]
theorem level_typeE₈RootLattice : typeE₈RootLattice.level = 1 :=
  typeE₈RootLattice.level_eq_one_iff.mpr
    ⟨isEven_typeE₈RootLattice, isUnimodular_typeE₈RootLattice⟩

/-- **The type `E₈` root lattice is self-dual.** -/
@[simp]
theorem dualCarrier_typeE₈RootLattice :
    typeE₈RootLattice.dualCarrier = typeE₈RootLattice.carrier :=
  (typeE₈RootLattice.isUnimodular_def.mp isUnimodular_typeE₈RootLattice).symm

/-- **The discriminant group of the type `E₈` root lattice is trivial.** -/
instance instSubsingletonDiscriminantGroupTypeE₈RootLattice :
    Subsingleton typeE₈RootLattice.DiscriminantGroup :=
  typeE₈RootLattice.isUnimodular_iff_subsingleton_discriminantGroup.mp
    isUnimodular_typeE₈RootLattice

/-- **The discriminant group of the type `E₈` root lattice has order `1`.** -/
-- This is not a `simp` lemma: `simp` already proves it by `Nat.card_unique`.
theorem natCard_discriminantGroup_typeE₈RootLattice :
    Nat.card typeE₈RootLattice.DiscriminantGroup = 1 := by
  rw [natCard_discriminantGroup, discriminant_typeE₈RootLattice]

/-- **The discriminant quadratic form of the type `E₈` root lattice is trivial**, its discriminant
group having a single element. -/
@[simp]
theorem discriminantQuadraticMap_typeE₈RootLattice (x : typeE₈RootLattice.DiscriminantGroup) :
    typeE₈RootLattice.discriminantQuadraticMap isEven_typeE₈RootLattice x = 0 := by
  rw [Subsingleton.elim x 0, map_zero]

end IntegralLattice

end TauCeti
