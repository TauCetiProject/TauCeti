/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.SMatrix
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Character
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Simple

/-!
# Characters of the Grothendieck ring from the S-matrix

In a braided pivotal category `C`, taking the left partial trace over `X` of the double braiding
`(β_ X Y).hom ≫ (β_ Y X).hom` defines an endomorphism of `Y` that is invariant under isomorphism
in `X`, sends `𝟙_ C` to `𝟙 Y`, is additive on binary biproducts, and is multiplicative on tensor
products (`TauCeti.leftPartialTrace_braiding_tensor_comp_braiding`). Hence for every object `Y`
it descends to a ring homomorphism `TauCeti.SplitK0.doubleBraidingEndHom Y : SplitK0 C →+* End Y`.

When `C` is `k`-linear over an algebraically closed field `k` and `Y` is simple with
finite-dimensional endomorphisms, composing with Schur's isomorphism `End Y ≃ₐ[k] k` gives a
ring homomorphism `TauCeti.SplitK0.doubleBraidingChar k Y : SplitK0 C →+* k`, depending only on
the isomorphism class of `Y`. Tracing the scalar endomorphism shows that its value on `[X]` times
the left dimension of `Y` equals the left trace of the double braiding of `X` and `Y`.

For each simple class `j` in a finite semisimple braided pivotal category with simple tensor unit,
the dimension `d_j = simpleDim k C j` is nonzero (`TauCeti.simpleDim_ne_zero`), so the character
`TauCeti.SplitK0.sChar k C j : SplitK0 C →+* k` evaluates on the simple basis as
`[Sᵢ] ↦ S_ij / d_j`, and extends linearly to a unital `k`-algebra character
`TauCeti.SplitK0.sAlgHom k C j : (k ⊗[ℤ] SplitK0 C) →ₐ[k] k`. Expanding the product
`[Sᵢ] * [Sⱼ]` in the fusion coefficients yields the pre-modular fusion-character identity
(Etingof–Gelaki–Nikshych–Ostrik, (8.49) and Proposition 8.13.11(i)):

`∑ a, N_{ij}^a * S_al = S_il * S_jl / d_l`.

In particular, each column (and row) of the S-matrix is a common eigenvector of the fusion
matrices `TauCeti.fusionMatrix k i`, with eigenvalue `S_il / d_l`. Neither modularity
(invertibility of `S`), nor sphericality, nor characteristic zero is required for these
identities. In a spherical category the dimension character gives `dim C = ∑ i, d_i ^ 2` and
`∑ i, N_{ji}^c * d_i = d_j * d_c`. The twist of a tensor product is the tensor product of the
twists followed by the double braiding; taking traces, and decomposing `Sᵢ ⊗ Sⱼ` into simple
objects, gives the *balancing equation* `θ_i * θ_j * S_ij = ∑ m, N_{ij}^m * θ_m * d_m`
(Etingof–Gelaki–Nikshych–Ostrik, §8.13), which needs neither sphericality nor invertibility of
`S`. Over `ℂ`, under a spherical structure, the characters are
`⋆`-characters and simple dimensions are real, giving `S_{i* j} = conj S_ij`.

## Main declarations

* `TauCeti.SplitK0.doubleBraidingEndHom`: the ring homomorphism `SplitK0 C →+* End Y` induced by
  the left partial trace of the double braiding;
* `TauCeti.SplitK0.doubleBraidingChar` and `TauCeti.SplitK0.sChar`: the scalar-valued characters
  `SplitK0 C →+* k` of a simple object or simple class, satisfying
  `sChar k C j (simpleBasis C i) = sMatrix k C i j / simpleDim k C j`;
* `TauCeti.SplitK0.sAlgHom`: the induced unital `k`-algebra character `(k ⊗[ℤ] SplitK0 C) →ₐ[k] k`;
* `TauCeti.sMatrix_mul_sMatrix_eq_simpleDim_mul_sum_fusionCoeff`,
  `TauCeti.sum_fusionCoeff_mul_sMatrix`, `TauCeti.sum_finrank_hom_mul_sMatrix`: the
  fusion-character identity in division-free, fusion-coefficient, and Hom-dimension forms;
* `TauCeti.fusionMatrix_map_mulVec_sMatrix_col`, `TauCeti.fusionMatrix_map_mulVec_sMatrix_row`,
  `TauCeti.fusionMatrix_map_mul_sMatrix`: the columns and rows of the S-matrix are eigenvectors of
  the fusion matrices;
* `TauCeti.endAlgEquivOfSimple_globalDim_eq_sum_simpleDim_sq`,
  `TauCeti.sum_fusionCoeff_mul_simpleDim`: in a spherical category, `dim C = ∑ i, d_i ^ 2` and
  `∑ i, N_{ji}^c * d_i = d_j * d_c`;
* `TauCeti.thetaMatrix_apply_mul_thetaMatrix_apply_mul_sMatrix`: the balancing equation
  `θ_i * θ_j * S_ij = ∑ m, N_{ij}^m * θ_m * d_m`;
* `TauCeti.conj_simpleDim`, `TauCeti.sMatrix_dual_left`, `TauCeti.sMatrix_dual_right`: reality of
  simple dimensions and complex conjugation of S-matrix entries under duality over `ℂ`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§8.13–8.14,
  especially (8.49) and Proposition 8.13.11(i)
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ComplexConjugate Matrix
open scoped TensorProduct

universe w w' v u

namespace TauCeti

namespace SplitK0

section EndHom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

/-- The left partial trace of the double braiding over `X` at a fixed object `Y`, as a
biproduct-additive invariant taking values in `End Y`. -/
private noncomputable def doubleBraidingEndInvariant (Y : C) : AdditiveInvariant C (End Y) where
  obj X := End.of (leftPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom))
  map_iso _ _ e := congrArg End.of (e.leftPartialTrace_braiding_comp_braiding_congr Y).symm
  map_biprod X₁ X₂ := by
    rw [leftPartialTrace_braiding_biprod_comp_braiding, End.of_add]

/-- The ring homomorphism `SplitK0 C →+* End Y` sending `[X]` to the left partial trace over `X`
of the double braiding `(β_ X Y).hom ≫ (β_ Y X).hom`. -/
noncomputable def doubleBraidingEndHom (Y : C) : SplitK0.{w} C →+* End Y :=
  liftRingHom (doubleBraidingEndInvariant Y)
    (by simp [doubleBraidingEndInvariant])
    (fun X₁ X₂ ↦ by
      dsimp only [doubleBraidingEndInvariant]
      rw [leftPartialTrace_braiding_tensor_comp_braiding, End.of_comp])

/-- On the class of `X`, `doubleBraidingEndHom Y` is the left partial trace over `X` of the
double braiding with `Y`. -/
@[simp]
theorem doubleBraidingEndHom_of (Y X : C) :
    doubleBraidingEndHom Y (of X) = End.of (leftPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom)) :=
  liftRingHom_of _ _ _ X

end EndHom

section ScalarChar

variable (k : Type w') [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] [HasKernels C]
  [HasBinaryBiproducts C] [Linear k C] [EssentiallySmall.{w} C]

/-- The ring homomorphism `SplitK0 C →+* k` associated to a simple object `Y` with
finite-dimensional endomorphisms, sending `[X]` to the scalar of the left partial trace over `X`
of the double braiding with `Y`. -/
noncomputable def doubleBraidingChar (Y : C) [Simple Y] [FiniteDimensional k (Y ⟶ Y)] :
    SplitK0.{w} C →+* k :=
  (endAlgEquivOfSimple k Y).toRingHom.comp (doubleBraidingEndHom Y)

/-- Evaluation of `doubleBraidingChar k Y` on the class of an object `X`. -/
@[simp]
theorem doubleBraidingChar_of (Y : C) [Simple Y] [FiniteDimensional k (Y ⟶ Y)] (X : C) :
    doubleBraidingChar k Y (of X) =
      endAlgEquivOfSimple k Y (End.of (leftPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom))) := by
  simp [doubleBraidingChar]

/-- Isomorphic simple objects determine the same double-braiding character of `SplitK0 C`. -/
theorem _root_.CategoryTheory.Iso.doubleBraidingChar_eq {Y Y' : C} [Simple Y] [Simple Y']
    [FiniteDimensional k (Y ⟶ Y)] [FiniteDimensional k (Y' ⟶ Y')] (e : Y ≅ Y') :
    doubleBraidingChar k Y = doubleBraidingChar k Y' := by
  refine ringHom_ext fun X ↦ ?_
  have hnat : leftPartialTrace ((β_ X Y').hom ≫ (β_ Y' X).hom) =
      e.inv ≫ leftPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ e.hom := by
    rw [← leftPartialTrace_braiding_comp_braiding_naturality X e.hom, Iso.inv_hom_id_assoc]
  rw [doubleBraidingChar_of, doubleBraidingChar_of, hnat, e.endAlgEquivOfSimple_conj]

section TraceRelation

variable [MonoidalLinear k C]

/-- Multiplying `leftDim Y` by `doubleBraidingChar k Y [X]` recovers the left trace of the double
braiding of `X` and `Y`. -/
theorem doubleBraidingChar_of_smul_leftDim (Y : C) [Simple Y] [FiniteDimensional k (Y ⟶ Y)]
    (X : C) :
    doubleBraidingChar k Y (of X) • leftDim Y = leftTrace ((β_ X Y).hom ≫ (β_ Y X).hom) := by
  rw [doubleBraidingChar_of, ← leftTrace_eq_smul_leftDim k, leftTrace_leftPartialTrace]

variable [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- Reading `doubleBraidingChar_of_smul_leftDim` in `k` through `End (𝟙_ C) ≃ₐ[k] k`. -/
theorem doubleBraidingChar_of_mul_endAlgEquivOfSimple_leftDim (Y : C) [Simple Y]
    [FiniteDimensional k (Y ⟶ Y)] (X : C) :
    doubleBraidingChar k Y (of X) * endAlgEquivOfSimple k (𝟙_ C) (End.of (leftDim Y)) =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (leftTrace ((β_ X Y).hom ≫ (β_ Y X).hom))) := by
  rw [← doubleBraidingChar_of_smul_leftDim k Y X, End.of_smul, map_smul, smul_eq_mul]

end TraceRelation

section SimpleClass

variable (C)

/-- The S-matrix character of `SplitK0 C` associated to a simple class `j`: the ring homomorphism
`SplitK0 C →+* k` induced by the left partial trace of the double braiding with `j.repr`. When
`C` is finite semisimple, it sends `[Sᵢ]` to `S_ij / d_j` (`TauCeti.SplitK0.sChar_simpleBasis`). -/
noncomputable def sChar (j : SimpleClasses C) [FiniteDimensional k (j.repr ⟶ j.repr)] :
    SplitK0.{w} C →+* k :=
  doubleBraidingChar k j.repr

variable {C}

/-- The defining formula of `TauCeti.SplitK0.sChar`. -/
theorem sChar_def (j : SimpleClasses C) [FiniteDimensional k (j.repr ⟶ j.repr)] :
    sChar k C j = doubleBraidingChar k j.repr :=
  (rfl)

/-- On the class of `X`, `sChar k C j` evaluates to the scalar of the left partial trace of the
double braiding with `j.repr`. -/
@[simp]
theorem sChar_of (j : SimpleClasses C) [FiniteDimensional k (j.repr ⟶ j.repr)] (X : C) :
    sChar k C j (of X) =
      endAlgEquivOfSimple k j.repr
        (End.of (leftPartialTrace ((β_ X j.repr).hom ≫ (β_ j.repr X).hom))) := by
  rw [sChar_def, doubleBraidingChar_of]

section SimpleUnit

variable [MonoidalLinear k C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- Multiplying `sChar k C j [X]` by `d_j` gives the trace of the double braiding of `X` and
`j.repr`, read in `k`. -/
theorem sChar_of_mul_simpleDim (j : SimpleClasses C) [FiniteDimensional k (j.repr ⟶ j.repr)]
    (X : C) :
    sChar k C j (of X) * simpleDim k C j =
      endAlgEquivOfSimple k (𝟙_ C)
        (End.of (leftTrace ((β_ X j.repr).hom ≫ (β_ j.repr X).hom))) := by
  rw [sChar_def, simpleDim_def]
  exact doubleBraidingChar_of_mul_endAlgEquivOfSimple_leftDim k j.repr X

/-- On a simple representative `i.repr`, `sChar k C j [Sᵢ] * d_j = S_ij`. -/
theorem sChar_of_repr_mul_simpleDim (i j : SimpleClasses C)
    [FiniteDimensional k (j.repr ⟶ j.repr)] :
    sChar k C j (of i.repr) * simpleDim k C j = sMatrix k C i j := by
  rw [sMatrix_apply]
  exact sChar_of_mul_simpleDim k j i.repr

/-- The S-matrix character of the tensor-unit class is the left dimension character. -/
@[simp]
theorem sChar_classOf_unit
    [FiniteDimensional k ((SimpleClasses.classOf (𝟙_ C)).repr ⟶
      (SimpleClasses.classOf (𝟙_ C)).repr)] :
    sChar k C (SimpleClasses.classOf (𝟙_ C)) = leftDimChar k C := by
  refine ringHom_ext fun X ↦ ?_
  have h := sChar_of_mul_simpleDim k (SimpleClasses.classOf (𝟙_ C)) X
  rw [simpleDim_classOf_unit, mul_one,
    ← (Iso.refl X).leftTrace_braiding_comp_braiding_congr (SimpleClasses.classOfReprIso (𝟙_ C)),
    leftTrace_comm, leftTrace_braiding_unit_comp_braiding] at h
  simpa [leftDimChar_of] using h

end SimpleUnit

section AlgHom

variable (C)

/-- The unital `k`-algebra character `(k ⊗[ℤ] SplitK0 C) →ₐ[k] k` extending
`TauCeti.SplitK0.sChar k C j` by `k`-linearity. -/
noncomputable def sAlgHom (j : SimpleClasses C) [FiniteDimensional k (j.repr ⟶ j.repr)] :
    (k ⊗[ℤ] SplitK0.{w} C) →ₐ[k] k :=
  Algebra.TensorProduct.lift (Algebra.ofId k k) (sChar k C j).toIntAlgHom fun _ _ ↦ Commute.all _ _

variable {C}

/-- Evaluation of `sAlgHom k C j` on a pure tensor `r ⊗ₜ x`. -/
@[simp]
theorem sAlgHom_tmul (j : SimpleClasses C) [FiniteDimensional k (j.repr ⟶ j.repr)]
    (r : k) (x : SplitK0.{w} C) :
    sAlgHom k C j (r ⊗ₜ[ℤ] x) = r * sChar k C j x := by
  simp [sAlgHom]

end AlgHom

end SimpleClass

end ScalarChar

section SemisimpleChar

variable (k : Type w') [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
  [EssentiallySmall.{w} C]

/-- On the simple basis of `SplitK0 C`, `sChar k C j` evaluates to `S_ij / d_j`. -/
theorem sChar_simpleBasis (i j : SimpleClasses C) [FiniteDimensional k (j.repr ⟶ j.repr)] :
    sChar k C j (simpleBasis C i) = sMatrix k C i j / simpleDim k C j := by
  rw [eq_div_iff (simpleDim_ne_zero j), simpleBasis_apply, sChar_of_repr_mul_simpleDim]

/-- On the base-changed simple basis of `k ⊗[ℤ] SplitK0 C`, `sAlgHom k C j` evaluates to
`S_ij / d_j`. -/
theorem sAlgHom_baseChange_simpleBasis (i j : SimpleClasses C)
    [FiniteDimensional k (j.repr ⟶ j.repr)] :
    sAlgHom k C j ((simpleBasis C).baseChange k i) = sMatrix k C i j / simpleDim k C j := by
  rw [Module.Basis.baseChange_apply, sAlgHom_tmul, one_mul, sChar_simpleBasis]

end SemisimpleChar

end SplitK0

private local instance {C : Type u} [Category.{v} C] : EssentiallySmall.{max u v} C :=
  essentiallySmall_of_small_of_locallySmall C

section GlobalDim

variable {k : Type w'} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Linear k C] [MonoidalLinear k C]
  [HasKernels C] [HasBinaryBiproducts C] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)] [Fintype (SimpleClasses C)]

/-- In a spherical category, the global dimension, read in `k`, is the sum of the squares of the
dimensions of the simple classes. -/
theorem endAlgEquivOfSimple_globalDim_eq_sum_simpleDim_sq :
    endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) = ∑ i, simpleDim k C i ^ 2 := by
  rw [globalDim_eq_sum_leftDimChar_smul k, End.of_smul, End.of_id, map_smul, map_one, smul_eq_mul,
    mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SplitK0.leftDimChar_of, SplitK0.leftDimChar_of, leftDim_rightDual, ← leftDim_eq_rightDim,
    ← simpleDim_def, sq]

end GlobalDim

section SphericalFusion

variable {k : Type w'} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)]

/-- In a spherical fusion category, the dimensions are multiplicative over the fusion
coefficients: `∑ i, N_{ji}^c * d_i = d_j * d_c`. -/
theorem sum_fusionCoeff_mul_simpleDim (j c : SimpleClasses C) :
    ∑ i, (fusionCoeff k j i c : k) * simpleDim k C i = simpleDim k C j * simpleDim k C c := by
  -- By Frobenius reciprocity `N_{ji}^c = N_{j* c}^i`, so this is the dimension character
  -- evaluated on `[S_{j*}] * [S_c]`, and `d_{j*} = d_j`.
  have h := congrFun (SplitK0.fusionMatrix_map_mulVec_ringHom k (SplitK0.leftDimChar k C) j.dual) c
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, fusionMatrix_apply, Pi.smul_apply,
    smul_eq_mul, SplitK0.simpleBasis_apply, SplitK0.leftDimChar_of, ← simpleDim_def,
    simpleDim_dual] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fusionCoeff_dual_left]

end SphericalFusion

section FusionIdentities

variable {k : Type w'} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)]

/-- Each column `j ↦ S_jl` of the S-matrix is an eigenvector of the fusion matrix `N_i`, with
eigenvalue `S_il / d_l`. -/
theorem fusionMatrix_map_mulVec_sMatrix_col (i l : SimpleClasses C) :
    (fusionMatrix k i).map (Nat.cast : ℕ → k) *ᵥ (fun j ↦ sMatrix k C j l) =
      (sMatrix k C i l / simpleDim k C l) • fun j ↦ sMatrix k C j l := by
  have hv : (fun j ↦ sMatrix k C j l) =
      simpleDim k C l • fun j ↦ SplitK0.sChar k C l (SplitK0.simpleBasis C j) := by
    ext j
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, SplitK0.simpleBasis_apply,
      SplitK0.sChar_of_repr_mul_simpleDim]
  rw [hv, Matrix.mulVec_smul, SplitK0.fusionMatrix_map_mulVec_ringHom k (SplitK0.sChar k C l) i,
    smul_comm, SplitK0.sChar_simpleBasis]

/-- Each row `j ↦ S_lj` of the S-matrix is an eigenvector of the fusion matrix `N_i`, with
eigenvalue `S_il / d_l`. -/
theorem fusionMatrix_map_mulVec_sMatrix_row (i l : SimpleClasses C) :
    (fusionMatrix k i).map (Nat.cast : ℕ → k) *ᵥ (sMatrix k C l) =
      (sMatrix k C i l / simpleDim k C l) • sMatrix k C l := by
  have hcol : sMatrix k C l = fun j ↦ sMatrix k C j l := funext fun j ↦ sMatrix_comm l j
  rw [hcol]
  exact fusionMatrix_map_mulVec_sMatrix_col i l

/-- The columns of the S-matrix are common eigenvectors of the fusion matrices, in matrix form:
`N_i * S = S * diag (S_il / d_l)`. -/
theorem fusionMatrix_map_mul_sMatrix [DecidableEq (SimpleClasses C)] (i : SimpleClasses C) :
    (fusionMatrix k i).map (Nat.cast : ℕ → k) * sMatrix k C =
      sMatrix k C * Matrix.diagonal fun l ↦ sMatrix k C i l / simpleDim k C l := by
  ext j l
  have h := congrFun (fusionMatrix_map_mulVec_sMatrix_col (k := k) i l) j
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [Matrix.mul_apply, h, Matrix.mul_diagonal, mul_comm]

/-- **Fusion-character identity** (Etingof–Gelaki–Nikshych–Ostrik, (8.49) and
Proposition 8.13.11(i)): in a braided pivotal fusion category over an algebraically closed field
`k`, `∑ a, N_{ij}^a * S_al = S_il * S_jl / d_l`. -/
theorem sum_fusionCoeff_mul_sMatrix (i j l : SimpleClasses C) :
    ∑ a : SimpleClasses C, (fusionCoeff k i j a : k) * sMatrix k C a l =
      sMatrix k C i l * sMatrix k C j l / simpleDim k C l := by
  have h := congrFun (fusionMatrix_map_mulVec_sMatrix_col (k := k) i l) j
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, fusionMatrix_apply, Pi.smul_apply,
    smul_eq_mul, div_mul_eq_mul_div] using h

/-- **Division-free fusion-character identity**: in a braided pivotal fusion category over an
algebraically closed field `k`, `S_il * S_jl = d_l * ∑ a, N_{ij}^a * S_al`. -/
theorem sMatrix_mul_sMatrix_eq_simpleDim_mul_sum_fusionCoeff (i j l : SimpleClasses C) :
    sMatrix k C i l * sMatrix k C j l =
      simpleDim k C l * ∑ a : SimpleClasses C, (fusionCoeff k i j a : k) * sMatrix k C a l := by
  rw [sum_fusionCoeff_mul_sMatrix, mul_div_cancel₀ _ (simpleDim_ne_zero l)]

/-- **Fusion-character identity in Hom-dimension form** (Etingof–Gelaki–Nikshych–Ostrik, (8.49)):
`∑ a, finrank k (S_a ⟶ S_i ⊗ S_j) * S_al = S_il * S_jl / d_l`. -/
theorem sum_finrank_hom_mul_sMatrix (i j l : SimpleClasses C) :
    ∑ a : SimpleClasses C, (Module.finrank k (a.repr ⟶ i.repr ⊗ j.repr) : k) * sMatrix k C a l =
      sMatrix k C i l * sMatrix k C j l / simpleDim k C l := by
  simp_rw [← fusionCoeff_eq_finrank_hom k]
  exact sum_fusionCoeff_mul_sMatrix i j l

end FusionIdentities

section TwistTrace

variable {k : Type w'} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [HasKernels C] [Linear k C] [MonoidalLinear k C] [PivotalCategory C]
  [BraidedCategory C] [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The twist of `Sᵢ ⊗ Sⱼ` has trace `θ_i * θ_j * S_ij`. -/
private theorem endAlgEquivOfSimple_leftTrace_twist_tensor (i j : SimpleClasses C) :
    endAlgEquivOfSimple k (𝟙_ C)
        (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app (i.repr ⊗ j.repr)))) =
      thetaMatrix k C i i * thetaMatrix k C j j * sMatrix k C i j := by
  let := balancedOfBraidedPivotal C
  have h : (BalancedCategory.twist.hom.app i.repr ⊗ₘ BalancedCategory.twist.hom.app j.repr) ≫
      (β_ i.repr j.repr).hom ≫ (β_ j.repr i.repr).hom =
        (thetaMatrix k C i i * thetaMatrix k C j j) •
          ((β_ i.repr j.repr).hom ≫ (β_ j.repr i.repr).hom) := by
    simp only [Functor.id_obj, balancedOfBraidedPivotal_twist_hom_app_repr (k := k),
      tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul, mul_comm]
  rw [BalancedCategory.twist_tensor, h, leftTrace_smul, End.of_smul, map_smul, smul_eq_mul,
    ← sMatrix_apply]

end TwistTrace

section Balancing

variable {k : Type w'} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)]

variable (k C) in
/-- The trace of the twist, read in `k`, as a biproduct-additive invariant. -/
private noncomputable def twistTraceInvariant : SplitK0.AdditiveInvariant C k where
  obj X := endAlgEquivOfSimple k (𝟙_ C)
    (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app X)))
  map_iso X Y e := by
    let := balancedOfBraidedPivotal C
    have h : e.inv ≫ BalancedCategory.twist.hom.app X ≫ e.hom =
        BalancedCategory.twist.hom.app Y := by
      rw [BalancedCategory.twist_hom_app_comp, e.inv_hom_id_assoc]
    rw [← h, leftTrace_conj]
  map_biprod X Y := by
    let := balancedOfBraidedPivotal C
    have h : (BalancedCategory.twist.hom.app (X ⊞ Y) : X ⊞ Y ⟶ X ⊞ Y) =
        biprod.map (BalancedCategory.twist.hom.app X) (BalancedCategory.twist.hom.app Y) := by
      apply biprod.hom_ext
      · exact (BalancedCategory.twist_hom_app_comp _).trans (biprod.map_fst _ _).symm
      · exact (BalancedCategory.twist_hom_app_comp _).trans (biprod.map_snd _ _).symm
    rw [h, leftTrace_biprod_map, End.of_add, map_add]

/-- **The balancing equation** (Etingof–Gelaki–Nikshych–Ostrik, §8.13): in a braided pivotal
fusion category over an algebraically closed field, `θ_i * θ_j * S_ij = ∑ m, N_{ij}^m * θ_m * d_m`.
-/
theorem thetaMatrix_apply_mul_thetaMatrix_apply_mul_sMatrix (i j : SimpleClasses C) :
    thetaMatrix k C i i * thetaMatrix k C j j * sMatrix k C i j =
      ∑ m, (fusionCoeff k i j m : k) * (thetaMatrix k C m m * simpleDim k C m) := by
  have h := congrArg (SplitK0.lift.{max u v} (twistTraceInvariant k C))
    (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k i j)
  simp_rw [map_sum, map_zsmul, SplitK0.simpleBasis_apply, SplitK0.of_mul_of, SplitK0.lift_of,
    twistTraceInvariant, endAlgEquivOfSimple_leftTrace_twist,
    endAlgEquivOfSimple_leftTrace_twist_tensor, zsmul_eq_mul, Int.cast_natCast] at h
  exact h

end Balancing

section ComplexSpherical

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Linear ℂ C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [Finite (SimpleClasses C)]

/-- In a complex spherical fusion category, the categorical dimension of every simple class is
real. -/
@[simp]
theorem conj_simpleDim (i : SimpleClasses C) : conj (simpleDim ℂ C i) = simpleDim ℂ C i := by
  calc
    conj (simpleDim ℂ C i)
        = conj (SplitK0.leftDimChar ℂ C (SplitK0.of i.repr)) := by
          rw [SplitK0.leftDimChar_of, simpleDim_def]
    _ = SplitK0.rightDimChar ℂ C (SplitK0.of i.repr) :=
          (SplitK0.rightDimChar_apply_eq_conj (SplitK0.of i.repr)).symm
    _ = simpleDim ℂ C i := by
          rw [← SplitK0.leftDimChar_eq_rightDimChar, SplitK0.leftDimChar_of, simpleDim_def]

variable [BraidedCategory C]

/-- In a complex braided spherical fusion category, dualizing the first index conjugates the
S-matrix entry: `S_{i* j} = conj S_ij`. -/
@[simp]
theorem sMatrix_dual_left (i j : SimpleClasses C) :
    sMatrix ℂ C i.dual j = conj (sMatrix ℂ C i j) := by
  calc
    sMatrix ℂ C i.dual j
        = SplitK0.sChar ℂ C j (SplitK0.simpleBasis C i.dual) * simpleDim ℂ C j := by
          rw [SplitK0.simpleBasis_apply, SplitK0.sChar_of_repr_mul_simpleDim]
    _ = conj (SplitK0.sChar ℂ C j (SplitK0.simpleBasis C i)) * conj (simpleDim ℂ C j) := by
          rw [SplitK0.ringHom_apply_simpleBasis_dual ℂ (SplitK0.sChar ℂ C j) i, conj_simpleDim]
    _ = conj (sMatrix ℂ C i j) := by
          rw [← map_mul, SplitK0.simpleBasis_apply, SplitK0.sChar_of_repr_mul_simpleDim]

/-- In a complex braided spherical fusion category, dualizing the second index conjugates the
S-matrix entry: `S_{i j*} = conj S_ij`. -/
@[simp]
theorem sMatrix_dual_right (i j : SimpleClasses C) :
    sMatrix ℂ C i j.dual = conj (sMatrix ℂ C i j) := by
  rw [sMatrix_comm, sMatrix_dual_left, sMatrix_comm]

end ComplexSpherical

end TauCeti
