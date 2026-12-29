/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.Rigid
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Character
import TauCeti.CategoryTheory.Idempotents.Split
import TauCeti.CategoryTheory.Semisimple.Object

/-!
# The Frobenius–Perron character and dimension of a fusion category

The Grothendieck ring `TauCeti.SplitK0 C` of a finite semisimple monoidal category has the basis
`TauCeti.SplitK0.simpleBasis C` of simple classes, and its structure constants in that basis are
multiplicities, hence nonnegative: it is a ℤ₊-ring. For a fusion category (rigid, with simple
unit, over an algebraically closed field `k` with finite-dimensional morphism spaces) it is
moreover transitive (`TauCeti.sum_fusionCoeff_pos_right`). So the Perron–Frobenius argument of
`TauCeti/LinearAlgebra/Matrix/PerronFrobenius/Character.lean` applies: there is exactly one ring
homomorphism `SplitK0 C →+* ℝ` taking nonnegative values on the simple classes. This is the
**Frobenius–Perron character** `TauCeti.SplitK0.frobeniusPerronChar k C`. Its values on the
simple classes are positive, and its value on a simple class `S` is the spectral radius of the
fusion matrix of `S`. Its value at the class of an object is the Frobenius–Perron dimension of
that object.

Every complex character is bounded in norm on simple classes by the Frobenius–Perron character,
since its values are eigenvalues of the fusion matrices. The triangle inequality extends this
comparison to the class of every object.

By uniqueness, the character does not depend on `k`: any two fields for which `C` satisfies the
hypotheses give the same ring homomorphism (`TauCeti.SplitK0.eq_frobeniusPerronChar`).

The **Frobenius–Perron dimension** `TauCeti.frobeniusPerronDim k X` of an object `X` is the value
of the character at the class of `X`. It is multiplicative on tensor products, additive on
biproducts, `1` on the tensor unit, and invariant under taking duals, since composing the
character with duality gives a ring homomorphism which is again nonnegative on the simple classes.
It is the sum of the dimensions of the simple summands of
`X`, counted with multiplicity, so it is nonnegative and monotone along monomorphisms and
epimorphisms. A nonzero object `X` has Frobenius–Perron dimension at least `1`, because the
coevaluation embeds the unit into `X ⊗ Xᘁ`, whose dimension is the square of that of `X`. So the
Frobenius–Perron dimension vanishes exactly on zero objects.

The **Frobenius–Perron dimension of the category**, `TauCeti.frobeniusPerronGlobalDim k C`, is the
sum of the squared Frobenius–Perron dimensions of the simple classes. It is the Frobenius–Perron
counterpart of the global dimension of a pivotal structure, which it bounds in absolute value over
`ℂ`; the two agree exactly for pseudo-unitary categories.

## Main declarations

* `TauCeti.SplitK0.frobeniusPerronChar k C`: the Frobenius–Perron character.
* `TauCeti.SplitK0.frobeniusPerronChar_simpleBasis_pos`: it is positive on the simple classes.
* `TauCeti.SplitK0.eq_frobeniusPerronChar`: it is the only ring homomorphism to `ℝ` which is
  nonnegative on the simple classes.
* `TauCeti.SplitK0.spectralRadius_fusionMatrix`: its value on a simple class is the spectral
  radius of the fusion matrix.
* `TauCeti.frobeniusPerronDim k X`: the Frobenius–Perron dimension of an object.
* `TauCeti.frobeniusPerronDim_tensorObj`, `TauCeti.frobeniusPerronDim_tensorUnit` and
  `TauCeti.frobeniusPerronDim_biprod`: it is multiplicative, normalized and additive.
* `TauCeti.frobeniusPerronDim_biproduct`: additivity on finite biproducts.
* `CategoryTheory.Functor.frobeniusPerronDim_obj`: additive strong monoidal functors preserve it.
* `TauCeti.frobeniusPerronDim_rightDual` and `TauCeti.frobeniusPerronDim_leftDual`: it is
  invariant under duality.
* `TauCeti.frobeniusPerronDim_eq_sum`: it is the sum over the simple summands.
* `TauCeti.SplitK0.norm_ringHom_of_le_frobeniusPerronDim`: the value of any complex character
  on an object is bounded in norm by its Frobenius–Perron dimension.
* `TauCeti.frobeniusPerronDim_le_of_mono` and `TauCeti.frobeniusPerronDim_le_of_epi`: it is
  monotone along monomorphisms and epimorphisms.
* `TauCeti.one_le_frobeniusPerronDim`, `TauCeti.frobeniusPerronDim_eq_zero_iff` and
  `TauCeti.frobeniusPerronDim_pos_iff`: it is at least one on nonzero objects, and it vanishes
  exactly on zero objects.
* `TauCeti.frobeniusPerronDim_tensorObj_eq_one_iff`: a tensor product has dimension one exactly
  when both factors do.
* `TauCeti.isIso_of_mono_of_frobeniusPerronDim_eq` and
  `TauCeti.isIso_of_epi_of_frobeniusPerronDim_eq`: a monomorphism or an epimorphism between
  objects of equal dimension is an isomorphism.
* `TauCeti.frobeniusPerronGlobalDim k C`: the Frobenius–Perron dimension of the category, the sum
  of the squared Frobenius–Perron dimensions of the simple classes.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs **205**, AMS (2015), Sections 3.3 (Frobenius–Perron dimensions of transitive
  ℤ₊-rings) and 4.5 (Frobenius–Perron dimensions in a fusion category).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped Matrix

namespace TauCeti

universe w w' v u

namespace SplitK0

section Fusion

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C]

include k in
/-- **Transitivity** of the Grothendieck ring of a fusion category, in coordinates: every simple
class occurs in the product of any basis element with the sum of all simple classes. -/
theorem sum_simpleBasis_repr_simpleBasis_mul_simpleBasis_pos [Fintype (SimpleClasses C)]
    (T U : SimpleClasses C) :
    0 < ∑ S, (simpleBasis C).repr (simpleBasis C T * simpleBasis C S) U := by
  simp_rw [simpleBasis_repr_simpleBasis_mul_simpleBasis_eq_fusionCoeff k]
  exact_mod_cast sum_fusionCoeff_pos_right k T U

section Finite

variable [Finite (SimpleClasses C)]

include k in
/-- The Grothendieck ring of a fusion category has exactly one ring homomorphism to `ℝ` which is
nonnegative on the simple classes. -/
theorem existsUnique_ringHom_simpleBasis_nonneg :
    ∃! χ : SplitK0 C →+* ℝ, ∀ S, 0 ≤ χ (simpleBasis C S) :=
  have := Fintype.ofFinite (SimpleClasses C)
  have : Nonempty (SimpleClasses C) := ⟨SimpleClasses.classOf (𝟙_ C)⟩
  (simpleBasis C).existsUnique_ringHom_nonneg simpleBasis_repr_simpleBasis_mul_simpleBasis_nonneg
    (sum_simpleBasis_repr_simpleBasis_mul_simpleBasis_pos k)

variable (C) in
/-- The **Frobenius–Perron character** of a fusion category: the unique ring homomorphism from
the Grothendieck ring to `ℝ` which is nonnegative on the simple classes
(`TauCeti.SplitK0.eq_frobeniusPerronChar`). Its value at the class of an object is the
Frobenius–Perron dimension of that object. -/
def frobeniusPerronChar : SplitK0 C →+* ℝ :=
  (existsUnique_ringHom_simpleBasis_nonneg k).exists.choose

/-- A ring homomorphism from the Grothendieck ring of a fusion category to `ℝ` which is
nonnegative on the simple classes is the Frobenius–Perron character. -/
theorem eq_frobeniusPerronChar {χ : SplitK0 C →+* ℝ} (hχ : ∀ S, 0 ≤ χ (simpleBasis C S)) :
    χ = frobeniusPerronChar k C :=
  (existsUnique_ringHom_simpleBasis_nonneg k).unique hχ
    (existsUnique_ringHom_simpleBasis_nonneg k).exists.choose_spec

/-- The Frobenius–Perron character is positive on the simple classes. -/
theorem frobeniusPerronChar_simpleBasis_pos (S : SimpleClasses C) :
    0 < frobeniusPerronChar k C (simpleBasis C S) :=
  have := Fintype.ofFinite (SimpleClasses C)
  (simpleBasis C).ringHom_apply_pos_of_nonneg
    (sum_simpleBasis_repr_simpleBasis_mul_simpleBasis_pos k)
    (existsUnique_ringHom_simpleBasis_nonneg k).exists.choose_spec S

end Finite

/-- The value of the Frobenius–Perron character on a simple class `S` is the spectral radius of
the fusion matrix of `S`. -/
theorem spectralRadius_fusionMatrix [Fintype (SimpleClasses C)] (S : SimpleClasses C) :
    spectralRadius ℂ ((fusionMatrix k S).map (Nat.cast : ℕ → ℂ)) =
      ENNReal.ofReal (frobeniusPerronChar k C (simpleBasis C S)) := by
  classical
  rw [show (fusionMatrix k S).map (Nat.cast : ℕ → ℂ) =
      ((fusionMatrix k S).map (Nat.cast : ℕ → ℤ)).map Int.cast by ext; simp,
    fusionMatrix_eq_transpose_leftMulMatrix k, Matrix.transpose_map,
    Matrix.spectralRadius_transpose]
  exact (simpleBasis C).spectralRadius_leftMulMatrix
    simpleBasis_repr_simpleBasis_mul_simpleBasis_nonneg
    (sum_simpleBasis_repr_simpleBasis_mul_simpleBasis_pos k)
    (fun S ↦ (frobeniusPerronChar_simpleBasis_pos k S).le)
    fun T ↦ by rw [Module.Basis.repr_self, Finsupp.single_apply]; split_ifs <;> norm_num

/-- Every complex character of the Grothendieck ring is bounded on a simple class by the
Frobenius–Perron character. -/
theorem norm_ringHom_simpleBasis_le_frobeniusPerronChar [Finite (SimpleClasses C)]
    (ψ : SplitK0 C →+* ℂ) (S : SimpleClasses C) :
    ‖ψ (simpleBasis C S)‖ ≤ frobeniusPerronChar k C (simpleBasis C S) := by
  classical
  let := Fintype.ofFinite (SimpleClasses C)
  have hmem : ψ (simpleBasis C S) ∈
      spectrum ℂ ((fusionMatrix k S).map (Nat.cast : ℕ → ℂ)) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
      ⟨fun T ↦ ψ (simpleBasis C T),
        by simpa only [Function.comp_def] using (simpleBasis C).addMonoidHom_comp_ne_zero ψ,
        fusionMatrix_map_mulVec_ringHom k ψ S⟩
  have hle : (‖ψ (simpleBasis C S)‖₊ : ENNReal) ≤
      spectralRadius ℂ ((fusionMatrix k S).map (Nat.cast : ℕ → ℂ)) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le (ψ (simpleBasis C S)) (le_iSup_of_le hmem le_rfl)
  rw [spectralRadius_fusionMatrix k S] at hle
  rw [← ENNReal.ofReal_coe_nnreal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (frobeniusPerronChar_simpleBasis_pos k S).le).1 hle

end Fusion

end SplitK0

section Dim

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)]

/-- The **Frobenius–Perron dimension** of an object of a fusion category: the value of the
Frobenius–Perron character `TauCeti.SplitK0.frobeniusPerronChar` at the class of the object. -/
def frobeniusPerronDim (X : C) : ℝ :=
  SplitK0.frobeniusPerronChar k C (SplitK0.of X)

/-- The Frobenius–Perron character at the class of an object is its Frobenius–Perron
dimension. -/
@[simp]
theorem SplitK0.frobeniusPerronChar_of (X : C) :
    frobeniusPerronChar k C (of X) = frobeniusPerronDim k X :=
  (rfl)

/-- Isomorphic objects have the same Frobenius–Perron dimension. -/
theorem frobeniusPerronDim_eq_of_iso {X Y : C} (e : X ≅ Y) :
    frobeniusPerronDim k X = frobeniusPerronDim k Y := by
  rw [← SplitK0.frobeniusPerronChar_of, SplitK0.of_congr e, SplitK0.frobeniusPerronChar_of]

/-- The Frobenius–Perron dimension is multiplicative. -/
@[simp]
theorem frobeniusPerronDim_tensorObj (X Y : C) :
    frobeniusPerronDim k (X ⊗ Y) = frobeniusPerronDim k X * frobeniusPerronDim k Y := by
  rw [← SplitK0.frobeniusPerronChar_of, ← SplitK0.of_mul_of, map_mul,
    SplitK0.frobeniusPerronChar_of, SplitK0.frobeniusPerronChar_of]

/-- The tensor unit has Frobenius–Perron dimension one. -/
@[simp]
theorem frobeniusPerronDim_tensorUnit : frobeniusPerronDim k (𝟙_ C) = 1 := by
  rw [← SplitK0.frobeniusPerronChar_of, ← SplitK0.one_def, map_one]

/-- The Frobenius–Perron dimension is additive on biproducts. -/
@[simp]
theorem frobeniusPerronDim_biprod (X Y : C) :
    frobeniusPerronDim k (X ⊞ Y) = frobeniusPerronDim k X + frobeniusPerronDim k Y := by
  rw [← SplitK0.frobeniusPerronChar_of, SplitK0.of_biprod, map_add,
    SplitK0.frobeniusPerronChar_of, SplitK0.frobeniusPerronChar_of]

/-- The Frobenius–Perron dimension of a finite biproduct is the sum of the dimensions of its
summands. -/
@[simp]
theorem frobeniusPerronDim_biproduct {J : Type*} [Fintype J] (X : J → C) [HasBiproduct X] :
    frobeniusPerronDim k (⨁ X) = ∑ j, frobeniusPerronDim k (X j) := by
  rw [← SplitK0.frobeniusPerronChar_of, SplitK0.of_biproduct, map_sum]
  simp only [SplitK0.frobeniusPerronChar_of]

/-- A zero object has Frobenius–Perron dimension zero. -/
theorem frobeniusPerronDim_eq_zero_of_isZero {X : C} (hX : IsZero X) :
    frobeniusPerronDim k X = 0 := by
  rw [← SplitK0.frobeniusPerronChar_of, SplitK0.of_eq_zero_of_isZero hX, map_zero]

open ZeroObject in
/-- The zero object has Frobenius–Perron dimension zero. -/
@[simp]
theorem frobeniusPerronDim_zero : frobeniusPerronDim k (0 : C) = 0 :=
  frobeniusPerronDim_eq_zero_of_isZero k (isZero_zero C)

/-- A right dual has the same Frobenius–Perron dimension as the object. -/
@[simp]
theorem frobeniusPerronDim_rightDual (X : C) :
    frobeniusPerronDim k Xᘁ = frobeniusPerronDim k X := by
  -- Duality reverses products, so composed with the character it is again a character.
  let χ : SplitK0 C →+* ℝ :=
    { toFun := fun x ↦ SplitK0.frobeniusPerronChar k C (SplitK0.dual x)
      map_one' := by rw [SplitK0.dual_one, map_one]
      map_mul' := fun x y ↦ by rw [SplitK0.dual_mul, map_mul, mul_comm]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun x y ↦ by rw [map_add, map_add] }
  have hχ_apply (x : SplitK0 C) : χ x = SplitK0.frobeniusPerronChar k C (SplitK0.dual x) := rfl
  have hχ : χ = SplitK0.frobeniusPerronChar k C :=
    SplitK0.eq_frobeniusPerronChar k fun S ↦ by
      rw [hχ_apply, SplitK0.dual_simpleBasis]
      exact (SplitK0.frobeniusPerronChar_simpleBasis_pos k _).le
  have h := DFunLike.congr_fun hχ (SplitK0.of X)
  rwa [hχ_apply, SplitK0.dual_of, SplitK0.frobeniusPerronChar_of,
    SplitK0.frobeniusPerronChar_of] at h

/-- A left dual has the same Frobenius–Perron dimension as the object. -/
@[simp]
theorem frobeniusPerronDim_leftDual (X : C) :
    frobeniusPerronDim k (ᘁX) = frobeniusPerronDim k X := by
  -- `X` and the chosen right dual of `ᘁX` are both right duals of `ᘁX`, hence isomorphic.
  rw [← frobeniusPerronDim_rightDual k (ᘁX)]
  exact frobeniusPerronDim_eq_of_iso k
    (rightDualIso (RightRigidCategory.rightDual (ᘁX)).exact HasLeftDual.exact)

/-- A simple object has positive Frobenius–Perron dimension. -/
theorem frobeniusPerronDim_pos_of_simple (X : C) [Simple X] : 0 < frobeniusPerronDim k X := by
  rw [← SplitK0.frobeniusPerronChar_of, SplitK0.of_eq_simpleBasis]
  exact SplitK0.frobeniusPerronChar_simpleBasis_pos k _

/-- The Frobenius–Perron dimension of an object is the sum of the Frobenius–Perron dimensions of
its simple summands, counted with multiplicity. -/
theorem frobeniusPerronDim_eq_sum [Fintype (SimpleClasses C)] (X : C) :
    frobeniusPerronDim k X =
      ∑ S, (simpleMultiplicities X S : ℝ) * frobeniusPerronDim k S.repr := by
  rw [← SplitK0.frobeniusPerronChar_of, SplitK0.of_eq_sum, map_finsuppSum,
    Finsupp.sum_fintype _ _ (by simp)]
  simp

/-- Every complex character of the Grothendieck ring, evaluated on an object, has norm at most
the Frobenius–Perron dimension of that object. -/
theorem SplitK0.norm_ringHom_of_le_frobeniusPerronDim (ψ : SplitK0 C →+* ℂ) (X : C) :
    ‖ψ (SplitK0.of X)‖ ≤ frobeniusPerronDim k X := by
  let := Fintype.ofFinite (SimpleClasses C)
  rw [frobeniusPerronDim_eq_sum, SplitK0.of_eq_sum, map_finsuppSum,
    Finsupp.sum_fintype _ _ (by simp)]
  calc
    ‖∑ S : SimpleClasses C, ψ (simpleMultiplicities X S • SplitK0.of S.repr)‖ ≤
        ∑ S : SimpleClasses C, ‖ψ (simpleMultiplicities X S • SplitK0.of S.repr)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ S : SimpleClasses C,
        (simpleMultiplicities X S : ℝ) * frobeniusPerronDim k S.repr := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [map_nsmul, RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of] using
        SplitK0.norm_ringHom_simpleBasis_le_frobeniusPerronChar k ψ S

/-- The Frobenius–Perron dimension is nonnegative. -/
theorem frobeniusPerronDim_nonneg (X : C) : 0 ≤ frobeniusPerronDim k X := by
  have := Fintype.ofFinite (SimpleClasses C)
  rw [frobeniusPerronDim_eq_sum]
  exact Finset.sum_nonneg fun S _ ↦
    mul_nonneg (Nat.cast_nonneg _) (frobeniusPerronDim_pos_of_simple k S.repr).le

/-- The Frobenius–Perron dimension of an object is the sum, over the simple classes `S`, of the
dimension of the morphisms from `S` to the object times the Frobenius–Perron dimension of `S`. -/
private theorem frobeniusPerronDim_eq_sum_finrank_hom [Fintype (SimpleClasses C)] (X : C) :
    frobeniusPerronDim k X =
      ∑ S : SimpleClasses C, (Module.finrank k (S.repr ⟶ X) : ℝ) * frobeniusPerronDim k S.repr := by
  simp [frobeniusPerronDim_eq_sum k X]

/-- The Frobenius–Perron dimension of an object is the sum, over the simple classes `S`, of the
dimension of the morphisms from the object to `S` times the Frobenius–Perron dimension of `S`. -/
private theorem frobeniusPerronDim_eq_sum_finrank_homTo [Fintype (SimpleClasses C)] (X : C) :
    frobeniusPerronDim k X =
      ∑ S : SimpleClasses C, (Module.finrank k (X ⟶ S.repr) : ℝ) * frobeniusPerronDim k S.repr := by
  simp [frobeniusPerronDim_eq_sum k X]

/-- The Frobenius–Perron dimension is monotone along monomorphisms. -/
theorem frobeniusPerronDim_le_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    frobeniusPerronDim k X ≤ frobeniusPerronDim k Y := by
  have := Fintype.ofFinite (SimpleClasses C)
  rw [frobeniusPerronDim_eq_sum_finrank_hom, frobeniusPerronDim_eq_sum_finrank_hom]
  -- Composition with `f` embeds the morphisms from each simple object into `X` into those into `Y`.
  refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right ?_
    (frobeniusPerronDim_pos_of_simple k S.repr).le
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective (f := Linear.rightComp k S.repr f)
    fun g h hgh ↦ (cancel_mono f).1 hgh

/-- The Frobenius–Perron dimension is monotone along epimorphisms. -/
theorem frobeniusPerronDim_le_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] :
    frobeniusPerronDim k Y ≤ frobeniusPerronDim k X := by
  have := Fintype.ofFinite (SimpleClasses C)
  rw [frobeniusPerronDim_eq_sum_finrank_homTo, frobeniusPerronDim_eq_sum_finrank_homTo]
  -- Composition with `f` embeds the morphisms from `Y` to each simple object into those from `X`.
  refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right ?_
    (frobeniusPerronDim_pos_of_simple k S.repr).le
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective (f := Linear.leftComp k S.repr f)
    fun g h hgh ↦ (cancel_epi f).1 hgh

/-- A nonzero object has Frobenius–Perron dimension at least one. -/
theorem one_le_frobeniusPerronDim {X : C} (hX : ¬IsZero X) :
    1 ≤ frobeniusPerronDim k X := by
  -- The coevaluation is a nonzero morphism out of the simple unit, hence a monomorphism.
  have : Mono (η_ X Xᘁ) := CategoryTheory.mono_of_ne_zero_from_simple (coevaluation_ne_zero hX)
  have h := frobeniusPerronDim_le_of_mono k (η_ X Xᘁ)
  rw [frobeniusPerronDim_tensorUnit, frobeniusPerronDim_tensorObj,
    frobeniusPerronDim_rightDual] at h
  nlinarith [frobeniusPerronDim_nonneg k X]

/-- An object has Frobenius–Perron dimension zero exactly when it is a zero object. -/
@[simp]
theorem frobeniusPerronDim_eq_zero_iff (X : C) : frobeniusPerronDim k X = 0 ↔ IsZero X :=
  ⟨fun h ↦ by_contra fun hX ↦ by linarith [one_le_frobeniusPerronDim k hX],
    frobeniusPerronDim_eq_zero_of_isZero k⟩

/-- An object has positive Frobenius–Perron dimension exactly when it is nonzero. -/
theorem frobeniusPerronDim_pos_iff (X : C) :
    0 < frobeniusPerronDim k X ↔ ¬IsZero X := by
  rw [(frobeniusPerronDim_nonneg k X).lt_iff_ne', Ne, frobeniusPerronDim_eq_zero_iff]

/-- A tensor product has Frobenius–Perron dimension one exactly when both factors do. -/
theorem frobeniusPerronDim_tensorObj_eq_one_iff (X Y : C) :
    frobeniusPerronDim k (X ⊗ Y) = 1 ↔
      frobeniusPerronDim k X = 1 ∧ frobeniusPerronDim k Y = 1 := by
  rw [frobeniusPerronDim_tensorObj]
  refine ⟨fun h ↦ ?_, fun ⟨hX, hY⟩ ↦ by rw [hX, hY, one_mul]⟩
  -- Both dimensions are nonzero, hence at least one, and their product is one.
  have hX := one_le_frobeniusPerronDim k
    ((frobeniusPerronDim_eq_zero_iff k X).not.mp (left_ne_zero_of_mul_eq_one h))
  have hY := one_le_frobeniusPerronDim k
    ((frobeniusPerronDim_eq_zero_iff k Y).not.mp (right_ne_zero_of_mul_eq_one h))
  constructor <;> nlinarith

/-- A monomorphism between objects of equal Frobenius–Perron dimension is an isomorphism: its
complement in the target has dimension zero. -/
theorem isIso_of_mono_of_frobeniusPerronDim_eq {X Y : C} (f : X ⟶ Y) [Mono f]
    (h : frobeniusPerronDim k X = frobeniusPerronDim k Y) : IsIso f := by
  have := isSplitMono_of_mono f
  obtain ⟨Z, i, hi⟩ := exists_isIso_biprod_desc_of_isSplitMono f
  have hZ : frobeniusPerronDim k Z = 0 := by
    have he := frobeniusPerronDim_eq_of_iso k (@asIso _ _ _ _ _ hi)
    rw [frobeniusPerronDim_biprod] at he
    linarith
  have : IsIso (biprod.inl : X ⟶ X ⊞ Z) :=
    (Biprod.isIso_inl_iff_isZero X Z).2 ((frobeniusPerronDim_eq_zero_iff k Z).mp hZ)
  rw [← biprod.inl_desc f i]
  infer_instance

/-- An epimorphism between objects of equal Frobenius–Perron dimension is an isomorphism. -/
theorem isIso_of_epi_of_frobeniusPerronDim_eq {X Y : C} (f : X ⟶ Y) [Epi f]
    (h : frobeniusPerronDim k X = frobeniusPerronDim k Y) : IsIso f := by
  have := (IsFiniteSemisimpleCategory.isSemisimpleObject X).isSplitEpi f
  have := isIso_of_mono_of_frobeniusPerronDim_eq k (section_ f) h.symm
  exact IsIso.of_epi_section f

end Dim

section Functor

universe wD vD uD

variable {k : Type w'} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [RigidCategory D] [Linear k D] [IsFiniteSemisimpleCategory D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{wD} D] [Finite (SimpleClasses D)]

/-- An additive strong monoidal functor between fusion categories preserves the Frobenius–Perron
dimension of every object (the fusion case of EGNO, Proposition 4.5.7). -/
@[simp]
theorem _root_.CategoryTheory.Functor.frobeniusPerronDim_obj
    (F : C ⥤ D) [F.Additive] [F.Monoidal] (X : C) :
    frobeniusPerronDim.{wD} k (F.obj X) = frobeniusPerronDim.{w} k X := by
  let χ : SplitK0.{w} C →+* ℝ :=
    (SplitK0.frobeniusPerronChar.{wD} k D).comp (SplitK0.mapRingHom F)
  have hχ : χ = SplitK0.frobeniusPerronChar k C :=
    SplitK0.eq_frobeniusPerronChar k fun S ↦ by
      simpa only [χ, RingHom.comp_apply, SplitK0.simpleBasis_apply, SplitK0.mapRingHom_of,
        SplitK0.frobeniusPerronChar_of] using frobeniusPerronDim_nonneg.{wD} k (F.obj S.repr)
  simpa only [χ, RingHom.comp_apply, SplitK0.mapRingHom_of, SplitK0.frobeniusPerronChar_of] using
    DFunLike.congr_fun hχ (SplitK0.of X)

end Functor

section GlobalDim

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)]

variable (C) in
/-- The **Frobenius–Perron dimension of a fusion category**: the sum, over the simple classes, of
the squared Frobenius–Perron dimensions of their chosen representatives. -/
def frobeniusPerronGlobalDim : ℝ :=
  ∑ S : SimpleClasses C, frobeniusPerronDim k S.repr ^ 2

/-- The defining formula of the Frobenius–Perron dimension of a fusion category. -/
theorem frobeniusPerronGlobalDim_def :
    frobeniusPerronGlobalDim k C = ∑ S : SimpleClasses C, frobeniusPerronDim k S.repr ^ 2 :=
  (rfl)

/-- The Frobenius–Perron dimension of a fusion category is at least one: the class of the tensor
unit contributes `1`. -/
theorem one_le_frobeniusPerronGlobalDim :
    1 ≤ frobeniusPerronGlobalDim k C := by
  have h := Finset.single_le_sum (f := fun S : SimpleClasses C ↦ frobeniusPerronDim k S.repr ^ 2)
    (fun S _ ↦ sq_nonneg _) (Finset.mem_univ (SimpleClasses.classOf (𝟙_ C)))
  rwa [frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso (𝟙_ C)),
    frobeniusPerronDim_tensorUnit, one_pow] at h

end GlobalDim

end TauCeti
