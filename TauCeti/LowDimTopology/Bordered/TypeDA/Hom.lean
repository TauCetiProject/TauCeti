/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# Morphisms of type `DA` bimodules and the morphisms they induce on box tensor products

For type `DA` bimodules `P = ^B P_A` and `P' = ^B P'_A` (`TauCeti.TypeDAStructure`) with
generators `Y` and `Y'`, a morphism `f : P → P'` has maps `f¹_{n+1} : P ⊗ A^{⊗ n} → B ⊗ P'`, which
we describe, as for the operations of `P`, by coefficient matrices `fₙ(a₁, …, aₙ)` from `Y` to
`Y'`, multilinear in the inputs. This file sets up these morphisms over a ring of characteristic
two and shows that boxing with a type `D` structure `N` over `A` (`P ↦ P ⊠ N`,
`TauCeti.TypeDAStructure.boxTypeD`) sends homomorphisms to homomorphisms, homotopies to
homotopies, sums to sums and the identity to the identity. The corresponding statements in the
type `D` argument are `TauCeti.LowDimTopology.Bordered.TypeDA.Morphism` and
`TauCeti.LowDimTopology.Bordered.TypeDA.Invariance`.

The inputs `a₁, …, aₙ` range over all of `A`, and a morphism need not vanish when an input is the
unit. Lipshitz, Ozsváth and Thurston (*Bimodules*, after (2.2.44)) take the inputs of a morphism in
the augmentation ideal `A₊`, so the morphisms here form a larger, unreduced complex. Already for the
identity bimodule over `𝔽₂`, where `A₊ = 0`, the family with the single map `f¹₃(x, a, b) = ab ⊗ x`
(`x` the generator) is a homomorphism here. No reduced complex is defined here, since `A` has no
augmentation.

* **The differential of morphisms** (`TauCeti.TypeDAStructure.morphismDifferential`) of a family
  `φ` of coefficient matrices is, in length `n`,
  `∑_{i + j = n} (δᵢ * φⱼ + φᵢ * δ'ⱼ) + dB φₙ + ∑_l φₙ(…, dA aₗ, …) + ∑_l φₙ₋₁(…, aₗ aₗ₊₁, …)`,
  the matrix form of `∂f¹ = (μ₂ ⊗ 1)(1 ⊗ f¹)δ¹ + (μ₂ ⊗ 1)(1 ⊗ δ'¹)f¹ + (μ₁ ⊗ 1)f¹ + f¹(1 ⊗ d)`
  `+ f¹(1 ⊗ μ₂)` with no signs in characteristic two. A **homomorphism**
  (`TauCeti.TypeDAHom`) is a family whose differential vanishes, and a **homotopy** between
  homomorphisms `f` and `g` (`TauCeti.TypeDAHom.Homotopy`) is a family `h` with `∂h = f + g`.
  Homomorphisms add (`TauCeti.TypeDAHom.add_coeff`), and homotopy is an equivalence relation
  (`TauCeti.TypeDAHom.Homotopy.refl`, `TauCeti.TypeDAHom.Homotopy.symm`,
  `TauCeti.TypeDAHom.Homotopy.trans`). When the idempotents `ιB s` of `B` are idempotent
  cycles each bimodule has an identity homomorphism (`TauCeti.TypeDAHom.id`), the diagonal matrix
  of the idempotents in length zero.
* **Mapping cones.** The coefficient matrices `fromBlocks δₙ fₙ 0 δ'ₙ` on `Y ⊕ Y'` satisfy the type
  `DA` relations exactly when `f` is a homomorphism: the diagonal blocks of the relations are those
  of `P` and `P'`, and the corner block is `∂f`. This is the mapping cone `TauCeti.TypeDAHom.cone`.
  A homotopy `H` between `f` and `g` is the same as the homomorphism `(id, h)` from `P` to the
  mapping cone of `f + g` (`TauCeti.TypeDAHom.Homotopy.toConeHom`), whose differential is `∂h`
  plus the composite of the identity with `f + g` in the second column. Conversely, the corner of
  any type `DA` bimodule on `Y ⊕ Y'` (up to a relabelling of its generators) with the coefficients
  of `P` and `P'` in its diagonal blocks is a homomorphism from `P` to `P'`
  (`TauCeti.TypeDAHom.ofCorner`), and the differential of morphisms into such a bimodule, or
  between two of them, is computed block by block
  (`TauCeti.TypeDAStructure.morphismDifferential_apply_inr`,
  `TauCeti.TypeDAStructure.morphismDifferential_apply_inl_inr`). These are the tools by which box
  tensor products of mapping cones produce homomorphisms and homotopies.
* **The induced morphisms.** A homomorphism `f` induces `f ⊠ N` from `P ⊠ N` to `P' ⊠ N`
  (`TauCeti.TypeDAHom.boxMorphism`), the box `TauCeti.boxMatrix` of its coefficient family with
  `N`: the coefficient from `(y, x)` to `(y', x')` is the sum over `k` of `f¹_{k+1}` evaluated on
  the iterate `δᵏ` of `N` from `x` to `x'`. The box tensor product of the mapping cone of `f` with
  `N` is, block by block, the mapping cone of `f ⊠ N`
  (`TauCeti.TypeDAHom.boxCoeff_cone_inl_inr` and its siblings). Its structure equation
  (`TauCeti.TypeDAStructure.map_boxCoeff_add_boxCoeff_mul_boxCoeff`) therefore says, in the corner,
  that `f ⊠ N` is a homomorphism of type `D` structures
  (`TauCeti.TypeDAHom.morphismDifferential_boxMorphism_eq_zero`). Applied to `(id, h)`, the same
  statement says that `H ⊠ N` (`TauCeti.TypeDAHom.Homotopy.boxMorphism`) is a homotopy between
  `f ⊠ N` and `g ⊠ N` (`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxMorphism_eq_add`),
  since `id ⊠ N` is the identity morphism of `P ⊠ N` (`TauCeti.TypeDAHom.boxMorphism_id`) and
  `– ⊠ N` is additive (`TauCeti.TypeDAHom.boxMorphism_add`).
* **Over the idempotents.** For bimodules compatible with right idempotents `idemA` and `idemA'`
  (`TauCeti.TypeDAStructure.IsRightIdemCompatible`) and orthogonal idempotents of `A`, the box
  tensor product `P ⊠_I N` over the idempotents (`TauCeti.TypeDAStructure.boxTensorTypeD`) is the
  restriction of `P ⊠ N` to the generators `(y, x)` with `idemA y = idem x`. When the coefficients
  of `f` are compatible with right idempotents (`TauCeti.IsRightIdemCompatibleFamily`), `f ⊠ N`
  never leads from such a generator to one with mismatched idempotents
  (`TauCeti.boxMatrix_eq_zero_of_isRightIdemCompatibleFamily`). So `f ⊠ N` restricts to
  `f ⊠_I N` (`TauCeti.TypeDAHom.boxTensorMorphism`), restriction commutes with the differential of
  morphisms (`TauCeti.TypeDStructure.morphismDifferential_submatrix`), and compatible
  homomorphisms and homotopies induce homomorphisms and homotopies of box tensor products over the
  idempotents. The identity homomorphism is compatible
  (`TauCeti.TypeDAHom.isRightIdemCompatibleFamily_id`) and induces the identity.

As for `P ⊠ N`, these statements hold when `N` is bounded or the coefficients of the bimodules,
homomorphisms and homotopies involved vanish from some arity on. Composites of homomorphisms of
type `DA` bimodules, and with them the invariance of `P ⊠ N` under homotopy equivalences of `P`,
are the subject of `TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence`.

## Main definitions

* `TauCeti.TypeDAStructure.morphismDifferential`: the differential of morphisms of type `DA`
  bimodules.
* `TauCeti.TypeDAHom`: a homomorphism of type `DA` bimodules, and `TauCeti.TypeDAHom.id` the
  identity.
* `TauCeti.TypeDAHom.Homotopy`: a homotopy between homomorphisms, with `refl`, `symm`,
  `trans` and `cast`.
* `TauCeti.TypeDAHom.cone`: the mapping cone of a homomorphism.
* `TauCeti.TypeDAHom.Homotopy.toConeHom`: a homotopy as a homomorphism into a mapping cone.
* `TauCeti.TypeDAHom.ofCorner`: the corner of a bimodule with diagonal blocks `P` and `P'`, as a
  homomorphism.
* `TauCeti.TypeDAHom.boxMorphism` and `TauCeti.TypeDAHom.Homotopy.boxMorphism`: the morphisms
  `f ⊠ N` and `H ⊠ N` of box tensor products.
* `TauCeti.TypeDAHom.boxTensorMorphism` and `TauCeti.TypeDAHom.Homotopy.boxTensorMorphism`: the
  morphisms `f ⊠_I N` and `H ⊠_I N` of box tensor products over the idempotents.

## Main results

* `TauCeti.TypeDAStructure.morphismDifferential_apply_inr`: the differential of morphisms into a
  block bimodule, on its second block of columns.
* `TauCeti.TypeDAStructure.morphismDifferential_apply_inl_inr` and
  `TauCeti.TypeDAStructure.morphismDifferential_apply_inl_inr_of_corner_eq_zero`: the differential
  of morphisms between block bimodules, at any corner and at a vanishing corner.
* `TauCeti.TypeDAHom.morphismDifferential_boxMorphism_eq_zero`: `f ⊠ N` is a homomorphism of type
  `D` structures from `P ⊠ N` to `P' ⊠ N`.
* `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxMorphism_eq_add`:
  `∂(H ⊠ N) = f ⊠ N + g ⊠ N`.
* `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxMorphism_eq_of_zero`: `∂(K ⊠ N) = φ ⊠ N`
  for a null-homotopy `K` of `φ`.
* `TauCeti.TypeDAHom.boxMorphism_id`: `id ⊠ N` is the identity morphism of `P ⊠ N`.
* `TauCeti.TypeDAHom.boxMorphism_add`: `(f + g) ⊠ N = f ⊠ N + g ⊠ N`.
* `TauCeti.TypeDAHom.boxTensorMorphism_add`: `(f + g) ⊠_I N = f ⊠_I N + g ⊠_I N`.
* `TauCeti.TypeDAHom.morphismDifferential_boxTensorMorphism_eq_zero` and
  `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorMorphism_eq_add`: compatible
  homomorphisms and homotopies induce homomorphisms and homotopies over the idempotents.
* `TauCeti.TypeDAHom.isRightIdemCompatibleFamily_id` and `TauCeti.TypeDAHom.boxTensorMorphism_id`:
  the identity is compatible with right idempotents, and `id ⊠_I N = id`.
* `TauCeti.TypeDAHom.submatrix_boxMorphism_mul_boxMorphism`: the restriction of
  `(f ⊠ N) * (g ⊠ N)` to the idempotents is `(f ⊠_I N) * (g ⊠_I N)` for compatible `f`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (type `DA` bimodules, their morphisms and homotopies, and box tensor products).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (morphisms of type `D` structures and the functoriality of the box tensor product).
-/

public section

open Finset

namespace TauCeti

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y Y' : Type*} [Fintype Y]
  [Fintype Y']

namespace TypeDAStructure

/-! ### The differential of morphisms -/

section MorphismDifferential

variable (P : TypeDAStructure dA dB ιB Y) (P' : TypeDAStructure dA dB ιB Y')
  (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B))

/-- The **differential of morphisms** of type `DA` bimodules, of length `n`: for a family `φ` of
coefficient matrices `φₙ(a₁, …, aₙ)` from the generators of `P` to those of `P'`, standing for the
maps `f¹_{n+1} : P ⊗ A^{⊗ n} → B ⊗ P'`, it is

`∑_{i + j = n} (δᵢ(a₁, …, aᵢ) * φⱼ(aᵢ₊₁, …, aₙ) + φᵢ(a₁, …, aᵢ) * δ'ⱼ(aᵢ₊₁, …, aₙ)) + dB φₙ(a)`
`  + ∑_l φₙ(a₁, …, dA aₗ, …, aₙ) + ∑_l φₙ₋₁(a₁, …, aₗ aₗ₊₁, …, aₙ)`,

where `δ` and `δ'` are the coefficient matrices of `P` and `P'`. Over a ring of characteristic two
no signs appear. Its zeros are the homomorphisms of type `DA` bimodules
(`TauCeti.TypeDAHom`). -/
noncomputable def morphismDifferential (n : ℕ) (a : Fin n → A) : Matrix Y Y' B :=
  ∑ k : Fin (n + 1), (P.coeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
      φ (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) +
    φ k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
      P'.coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)) +
  (φ n a).map dB + ungradedStasheffDiff φ dA n a + ungradedStasheffMul φ n a

theorem morphismDifferential_def (n : ℕ) (a : Fin n → A) :
    P.morphismDifferential P' φ n a =
      ∑ k : Fin (n + 1), (P.coeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
          φ (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) +
        φ k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
          P'.coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)) +
      (φ n a).map dB + ungradedStasheffDiff φ dA n a + ungradedStasheffMul φ n a :=
  (rfl)

/-- The differential of morphisms (`TauCeti.TypeDAStructure.morphismDifferential`), as a
multilinear map in the algebra inputs
(`TauCeti.TypeDAStructure.morphismDifferentialMultilinear_apply`). -/
noncomputable def morphismDifferentialMultilinear (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B) :=
  ∑ k : Fin (n + 1), ((P.coeff k).mulSplit (φ (n - k)) (by omega) +
      (φ k).mulSplit (P'.coeff (n - k)) (by omega)) +
    dB.mapMatrix.compMultilinearMap (φ n) + ungradedStasheffDiffMultilinear φ dA n +
    ungradedStasheffMulMultilinear φ n

@[simp]
theorem morphismDifferentialMultilinear_apply (n : ℕ) (a : Fin n → A) :
    morphismDifferentialMultilinear P P' φ n a = P.morphismDifferential P' φ n a := by
  simp only [morphismDifferentialMultilinear, _root_.add_apply, _root_.sum_apply,
    MultilinearMap.mulSplit_apply, LinearMap.compMultilinearMap_apply, LinearMap.mapMatrix_apply,
    ungradedStasheffDiffMultilinear_apply, ungradedStasheffMulMultilinear_apply,
    morphismDifferential_def]

/-- The differential of morphisms is additive in the family. -/
theorem morphismDifferential_add
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ)
    (a : Fin n → A) :
    P.morphismDifferential P' (fun k => φ k + ψ k) n a =
      P.morphismDifferential P' φ n a + P.morphismDifferential P' ψ n a := by
  simp only [morphismDifferential_def, add_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.map_add _ (map_add dB), ungradedStasheffDiff_add, ungradedStasheffMul_add,
    sum_add_distrib]
  abel

/-- The differential of morphisms of the zero family vanishes. -/
@[simp]
theorem morphismDifferential_zero (n : ℕ) (a : Fin n → A) :
    P.morphismDifferential P' (fun _ => 0) n a = 0 := by
  have hmul : ungradedStasheffMul (fun k =>
      (0 : MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Y Y' B))) n a = 0 := by
    cases n with
    | zero => simp
    | succ n => simp [ungradedStasheffMul_succ]
  simp [morphismDifferential_def, ungradedStasheffDiff_def, hmul]

/-- **The differential of morphisms into a block bimodule, on its second block of columns.** Let
`U` be a type `DA` bimodule whose generators are identified with `Y' ⊕ Y''` by `e`, with the
coefficient matrices of `P''` on `Y''`. For a family `φ` from `P` to `U`, the column of `∂φ` at
`e (inr y'')` is the differential of morphisms from `P` to `P''` of the columns of `φ` on `Y''`,
plus the composites of the columns of `φ` on `Y'` with the coefficients of `U` from `Y'` to
`Y''`. -/
theorem morphismDifferential_apply_inr {Y'' I : Type*} [Fintype Y''] [Fintype I]
    (U : TypeDAStructure dA dB ιB I) (P'' : TypeDAStructure dA dB ιB Y'') (e : Y' ⊕ Y'' ≃ I)
    (h₂₂ : ∀ n a y'' y₁'', U.coeff n a (e (.inr y'')) (e (.inr y₁'')) = P''.coeff n a y'' y₁'')
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y I B)) (n : ℕ)
    (a : Fin n → A) (y : Y) (y'' : Y'') :
    P.morphismDifferential U φ n a y (e (.inr y'')) =
      P.morphismDifferential P''
          (fun k => (Matrix.submatrixLinearMap R id (e ∘ .inr)).compMultilinearMap (φ k)) n a y
          y'' +
        ∑ k : Fin (n + 1), ∑ y', φ k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) y (e (.inl y')) *
          U.coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) (e (.inl y'))
            (e (.inr y'')) := by
  have hsum (g : I → B) : ∑ i, g i = ∑ s, g (e s) := (e.sum_comp g).symm
  simp only [morphismDifferential_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, hsum,
    Fintype.sum_sum_type, h₂₂, ungradedStasheffMul_compMultilinearMap, Matrix.map_apply,
    ungradedStasheffDiff_def, LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
    Matrix.submatrix_apply, Function.comp_apply, id_eq, sum_add_distrib]
  abel

omit [Fintype Y] in
/-- **The differential of morphisms between block bimodules, at a vanishing corner.** Let `U₁` and
`U₂` be type `DA` bimodules whose generators are identified with `Y ⊕ Y'` and `Y'' ⊕ Y'''` by `e₁`
and `e₂`, and let `φ` be a family from `U₁` to `U₂` whose coefficients from `Y` to `Y'''` vanish.
Then the coefficient of `∂φ` from `e₁ (inl y)` to `e₂ (inr y''')` is the sum of the composites of
the coefficients of `U₁` from `Y` to `Y'` with those of `φ` from `Y'` to `Y'''`, and of the
coefficients of `φ` from `Y` to `Y''` with those of `U₂` from `Y''` to `Y'''`. -/
theorem morphismDifferential_apply_inl_inr_of_corner_eq_zero {Y'' Y''' I₁ I₂ : Type*}
    [Fintype Y''] [Fintype I₁] [Fintype I₂] (U₁ : TypeDAStructure dA dB ιB I₁)
    (U₂ : TypeDAStructure dA dB ιB I₂) (e₁ : Y ⊕ Y' ≃ I₁) (e₂ : Y'' ⊕ Y''' ≃ I₂)
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix I₁ I₂ B))
    (hφ : ∀ n a y y''', φ n a (e₁ (.inl y)) (e₂ (.inr y''')) = 0) (n : ℕ) (a : Fin n → A) (y : Y)
    (y''' : Y''') :
    U₁.morphismDifferential U₂ φ n a (e₁ (.inl y)) (e₂ (.inr y''')) =
      ∑ k : Fin (n + 1), ∑ y', U₁.coeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) (e₁ (.inl y))
          (e₁ (.inr y')) * φ (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)
            (e₁ (.inr y')) (e₂ (.inr y''')) +
        ∑ k : Fin (n + 1), ∑ y'', φ k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) (e₁ (.inl y))
          (e₂ (.inl y'')) * U₂.coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)
            (e₂ (.inl y'')) (e₂ (.inr y''')) := by
  -- The generators `Y` and `Y'''` are finite, as blocks of `I₁` and `I₂`.
  let : Fintype Y := @Fintype.ofFinite Y
    (Finite.of_injective _ (e₁.injective.comp Sum.inl_injective))
  let : Fintype Y''' := @Fintype.ofFinite Y'''
    (Finite.of_injective _ (e₂.injective.comp Sum.inr_injective))
  have hsum₁ (g : I₁ → B) : ∑ i, g i = ∑ s, g (e₁ s) := (e₁.sum_comp g).symm
  have hsum₂ (g : I₂ → B) : ∑ i, g i = ∑ s, g (e₂ s) := (e₂.sum_comp g).symm
  have hmul : ungradedStasheffMul φ n a (e₁ (.inl y)) (e₂ (.inr y''')) = 0 := by
    cases n with
    | zero => simp
    | succ n => simp [ungradedStasheffMul_succ, Matrix.sum_apply, hφ]
  simp only [morphismDifferential_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
    hsum₁, hsum₂, Fintype.sum_sum_type, hφ, mul_zero, zero_mul, sum_const_zero, zero_add,
    add_zero, hmul, Matrix.map_apply, map_zero, ungradedStasheffDiff_def, sum_add_distrib]

/-- **The differential of morphisms between block bimodules, at the corner.** Let `U₁` and `U₂` be
type `DA` bimodules whose generators are identified with `Y ⊕ Y'` and `Y'' ⊕ Y'''` by `e₁` and
`e₂`, with the coefficient matrices of `P` in the first diagonal block of `U₁` and those of `P'''`
in the second diagonal block of `U₂`. For a family `φ` from `U₁` to `U₂`, the coefficient of `∂φ`
from `e₁ (inl y)` to `e₂ (inr y''')` is the differential of morphisms from `P` to `P'''` of the
corner of `φ`, plus the composites of the corner of `U₁` with the second diagonal block of `φ`, and
of the first diagonal block of `φ` with the corner of `U₂`. When the corner of `φ` vanishes this is
`TauCeti.TypeDAStructure.morphismDifferential_apply_inl_inr_of_corner_eq_zero`. -/
theorem morphismDifferential_apply_inl_inr {Y'' Y''' I₁ I₂ : Type*} [Fintype Y'']
    [Fintype Y'''] [Fintype I₁] [Fintype I₂] (U₁ : TypeDAStructure dA dB ιB I₁)
    (U₂ : TypeDAStructure dA dB ιB I₂) (P''' : TypeDAStructure dA dB ιB Y''')
    (e₁ : Y ⊕ Y' ≃ I₁) (e₂ : Y'' ⊕ Y''' ≃ I₂)
    (h₁₁ : ∀ n a y y₁, U₁.coeff n a (e₁ (.inl y)) (e₁ (.inl y₁)) = P.coeff n a y y₁)
    (h₂₂ : ∀ n a y y₁, U₂.coeff n a (e₂ (.inr y)) (e₂ (.inr y₁)) = P'''.coeff n a y y₁)
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix I₁ I₂ B)) (n : ℕ)
    (a : Fin n → A) (y : Y) (y''' : Y''') :
    U₁.morphismDifferential U₂ φ n a (e₁ (.inl y)) (e₂ (.inr y''')) =
      P.morphismDifferential P'''
          (fun k => (Matrix.submatrixLinearMap R (e₁ ∘ .inl) (e₂ ∘ .inr)).compMultilinearMap
            (φ k)) n a y y''' +
        ∑ k : Fin (n + 1), ∑ y', U₁.coeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
          (e₁ (.inl y)) (e₁ (.inr y')) * φ (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)
            (e₁ (.inr y')) (e₂ (.inr y''')) +
        ∑ k : Fin (n + 1), ∑ y'', φ k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) (e₁ (.inl y))
          (e₂ (.inl y'')) * U₂.coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)
            (e₂ (.inl y'')) (e₂ (.inr y''')) := by
  have hsum₁ (g : I₁ → B) : ∑ i, g i = ∑ s, g (e₁ s) := (e₁.sum_comp g).symm
  have hsum₂ (g : I₂ → B) : ∑ i, g i = ∑ s, g (e₂ s) := (e₂.sum_comp g).symm
  have hmul : ungradedStasheffMul (fun k => (Matrix.submatrixLinearMap R (e₁ ∘ .inl)
      (e₂ ∘ .inr)).compMultilinearMap (φ k)) n a y y''' =
      ungradedStasheffMul φ n a (e₁ (.inl y)) (e₂ (.inr y''')) := by
    cases n with
    | zero => simp
    | succ n => simp [ungradedStasheffMul_succ, Matrix.sum_apply]
  simp only [morphismDifferential_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
    hsum₁, hsum₂, Fintype.sum_sum_type, h₁₁, h₂₂, hmul, Matrix.map_apply,
    ungradedStasheffDiff_def, LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
    Matrix.submatrix_apply, Function.comp_apply, sum_add_distrib]
  abel

end MorphismDifferential

end TypeDAStructure

/-! ### Homomorphisms -/

/-- A **homomorphism of type `DA` bimodules** `f : P → P'`, between type `DA` bimodules `^B P_A`
and `^B P'_A` with generators `Y` and `Y'`. Its coefficient matrices `coeff n a` describe the maps
`f¹_{n+1}(y, a₁, …, aₙ) = ∑ y', coeff n a y y' ⊗ y'`, multilinear in the inputs and compatible with
the idempotents of the generators, and its differential of morphisms
(`TauCeti.TypeDAStructure.morphismDifferential`) vanishes in every length. The inputs range over all
of `A`, not over an augmentation ideal, and no vanishing on the unit is required. -/
@[ext]
structure TypeDAHom (P : TypeDAStructure dA dB ιB Y) (P' : TypeDAStructure dA dB ιB Y') where
  /-- The coefficient matrices: `f¹_{n+1}(y, a₁, …, aₙ) = ∑ y', coeff n a y y' ⊗ y'`. -/
  coeff : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)
  /-- The coefficients from `y` lie in the summand of the idempotent of `y` on the left. -/
  idem_mul_coeff (n : ℕ) (a : Fin n → A) (y : Y) (y' : Y') :
    ιB (P.idem y) * coeff n a y y' = coeff n a y y'
  /-- The coefficients to `y'` lie in the summand of the idempotent of `y'` on the right. -/
  coeff_mul_idem (n : ℕ) (a : Fin n → A) (y : Y) (y' : Y') :
    coeff n a y y' * ιB (P'.idem y') = coeff n a y y'
  /-- The relation of length `n`: the differential of morphisms vanishes. -/
  morphismDifferential_eq_zero (n : ℕ) (a : Fin n → A) : P.morphismDifferential P' coeff n a = 0

namespace TypeDAHom

variable {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}

/-! ### The mapping cone -/

section Cone

variable (f : TypeDAHom P P')

/-- The coefficient matrices of the mapping cone: `fromBlocks δ f 0 δ'`. -/
private noncomputable def coneCoeff (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix (Y ⊕ Y') (Y ⊕ Y') B) where
  toFun a := Matrix.fromBlocks (P.coeff n a) (f.coeff n a) 0 (P'.coeff n a)
  map_update_add' a i x y := by
    simp only [MultilinearMap.map_update_add, Matrix.fromBlocks_add, add_zero]
  map_update_smul' a i c x := by
    simp only [MultilinearMap.map_update_smul, Matrix.fromBlocks_smul, smul_zero]

private theorem coneCoeff_apply (n : ℕ) (a : Fin n → A) :
    f.coneCoeff n a = Matrix.fromBlocks (P.coeff n a) (f.coeff n a) 0 (P'.coeff n a) :=
  (rfl)

/-- The relations of the mapping cone, block by block: those of `P` and `P'` on the diagonal, and
the differential of morphisms of `f` in the corner. -/
private theorem stasheff_coneCoeff (n : ℕ) (a : Fin n → A) :
    typeDAComp f.coneCoeff n a + (f.coneCoeff n a).map dB +
        ungradedStasheffDiff f.coneCoeff dA n a + ungradedStasheffMul f.coneCoeff n a =
      Matrix.fromBlocks
        (typeDAComp P.coeff n a + (P.coeff n a).map dB + ungradedStasheffDiff P.coeff dA n a +
          ungradedStasheffMul P.coeff n a)
        (P.morphismDifferential P' f.coeff n a) 0
        (typeDAComp P'.coeff n a + (P'.coeff n a).map dB + ungradedStasheffDiff P'.coeff dA n a +
          ungradedStasheffMul P'.coeff n a) := by
  have hmul : ungradedStasheffMul f.coneCoeff n a = Matrix.fromBlocks
      (ungradedStasheffMul P.coeff n a) (ungradedStasheffMul f.coeff n a) 0
      (ungradedStasheffMul P'.coeff n a) := by
    cases n with
    | zero => simp
    | succ n =>
      ext (i | i) (j | j) <;> simp [ungradedStasheffMul_succ, coneCoeff_apply, Matrix.sum_apply]
  rw [hmul]
  ext (i | i) (j | j) <;>
    simp [typeDAComp_def, TypeDAStructure.morphismDifferential_def, ungradedStasheffDiff_def,
      coneCoeff_apply, Matrix.sum_apply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_map]

/-- The **mapping cone** of a homomorphism `f : P → P'` of type `DA` bimodules: the type `DA`
bimodule on the generators `Y ⊕ Y'` with the idempotents of `P` and `P'` and the coefficient
matrices `fromBlocks δₙ(a) fₙ(a) 0 δ'ₙ(a)`. Its relations are those of `P` and `P'` on the
diagonal, and the vanishing of the differential of morphisms of `f` in the corner. -/
noncomputable def cone : TypeDAStructure dA dB ιB (Y ⊕ Y') where
  idem := Sum.elim P.idem P'.idem
  coeff := f.coneCoeff
  idem_mul_coeff n a i j := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [coneCoeff_apply, P.idem_mul_coeff, P'.idem_mul_coeff, f.idem_mul_coeff]
  coeff_mul_idem n a i j := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [coneCoeff_apply, P.coeff_mul_idem, P'.coeff_mul_idem, f.coeff_mul_idem]
  stasheff n a := by
    rw [stasheff_coneCoeff, P.stasheff, P'.stasheff, f.morphismDifferential_eq_zero,
      Matrix.fromBlocks_zero]

@[simp]
theorem cone_idem : f.cone.idem = Sum.elim P.idem P'.idem :=
  (rfl)

@[simp]
theorem cone_coeff_apply (n : ℕ) (a : Fin n → A) :
    f.cone.coeff n a = Matrix.fromBlocks (P.coeff n a) (f.coeff n a) 0 (P'.coeff n a) :=
  (rfl)

/-- The operations of the mapping cone vanish from some arity on when those of `P` and `P'` and the
coefficients of `f` do. -/
theorem exists_forall_ge_cone_coeff_eq_zero (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0 := by
  obtain ⟨K₁, h₁⟩ := hP
  obtain ⟨K₂, h₂⟩ := hP'
  obtain ⟨K₃, h₃⟩ := hf
  exact ⟨K₁ + K₂ + K₃, fun k hk => MultilinearMap.ext fun a => by
    simp [h₁ k (by omega), h₂ k (by omega), h₃ k (by omega)]⟩

/-- **One-sided boundedness passes to mapping cones.** The bimodules and the homomorphism enter a
box tensor product with a second factor when a condition `p` on that factor holds, such as its
boundedness, or their operations and coefficients vanish from some arity on. If this holds for `P`,
`P'` and `f`, it holds for the mapping cone of `f`. -/
theorem or_exists_forall_ge_cone_coeff_eq_zero {p : Prop}
    (hP : p ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hP' : p ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hf : p ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    p ∨ ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0 :=
  hP.elim .inl fun hP => hP'.elim .inl fun hP' =>
    hf.imp_right (f.exists_forall_ge_cone_coeff_eq_zero hP hP')

variable {f}

/-- The operations of `P` vanish from any arity on from which those of the mapping cone of `f`
vanish. -/
theorem source_coeff_eq_zero_of_cone_coeff_eq_zero {K : ℕ} (hK : ∀ k, K ≤ k → f.cone.coeff k = 0)
    (k : ℕ) (hk : K ≤ k) : P.coeff k = 0 :=
  MultilinearMap.ext fun a => by
    ext y y'
    simpa using congrFun (congrFun (congrArg (· a) (hK k hk)) (.inl y)) (.inl y')

/-- The operations of `P'` vanish from any arity on from which those of the mapping cone of `f`
vanish. -/
theorem target_coeff_eq_zero_of_cone_coeff_eq_zero {K : ℕ} (hK : ∀ k, K ≤ k → f.cone.coeff k = 0)
    (k : ℕ) (hk : K ≤ k) : P'.coeff k = 0 :=
  MultilinearMap.ext fun a => by
    ext y y'
    simpa using congrFun (congrFun (congrArg (· a) (hK k hk)) (.inr y)) (.inr y')

end Cone

/-! ### Corners of bimodules with diagonal blocks -/

section Corner

variable {I : Type*} [Fintype I] (U : TypeDAStructure dA dB ιB I) (e : Y ⊕ Y' ≃ I)

/-- **The corner of a type `DA` bimodule with diagonal blocks `P` and `P'` is a homomorphism.**
Let `U` be a type `DA` bimodule whose generators are identified with `Y ⊕ Y'` by `e`, with the
idempotents of `P` on `Y` and of `P'` on `Y'`, and the coefficient matrices of `P` and `P'` in the
diagonal blocks. Then the corner block of its coefficient matrices, from `Y` to `Y'`, is a
homomorphism from `P` to `P'`: the corner block of the structure relation of `U` is its differential
of morphisms, whatever the coefficients from `Y'` to `Y`. When these vanish, `U` is, up to `e`, the
mapping cone (`TauCeti.TypeDAHom.cone`) of this homomorphism. -/
noncomputable def ofCorner (hidem₁ : ∀ y, U.idem (e (.inl y)) = P.idem y)
    (hidem₂ : ∀ y', U.idem (e (.inr y')) = P'.idem y')
    (h₁₁ : ∀ n a y y₁, U.coeff n a (e (.inl y)) (e (.inl y₁)) = P.coeff n a y y₁)
    (h₂₂ : ∀ n a y' y₁', U.coeff n a (e (.inr y')) (e (.inr y₁')) = P'.coeff n a y' y₁') :
    TypeDAHom P P' where
  coeff n := (Matrix.submatrixLinearMap R (e ∘ .inl) (e ∘ .inr)).compMultilinearMap (U.coeff n)
  idem_mul_coeff n a y y' := by
    simpa [hidem₁] using U.idem_mul_coeff n a (e (.inl y)) (e (.inr y'))
  coeff_mul_idem n a y y' := by
    simpa [hidem₂] using U.coeff_mul_idem n a (e (.inl y)) (e (.inr y'))
  morphismDifferential_eq_zero n a := by
    ext y y'
    have h := congrFun (congrFun (U.stasheff n a) (e (.inl y))) (e (.inr y'))
    have hsum (g : I → B) : ∑ i, g i = ∑ s, g (e s) := (e.sum_comp g).symm
    simp only [typeDAComp_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, hsum,
      Fintype.sum_sum_type, h₁₁, h₂₂, Matrix.map_apply, ungradedStasheffDiff_def,
      Matrix.zero_apply] at h
    rw [Matrix.zero_apply, ← h, TypeDAStructure.morphismDifferential_def]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
      ungradedStasheffMul_compMultilinearMap, Matrix.map_apply, ungradedStasheffDiff_def,
      LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply, Matrix.submatrix_apply,
      Function.comp_apply]

@[simp]
theorem ofCorner_coeff_apply (hidem₁ : ∀ y, U.idem (e (.inl y)) = P.idem y)
    (hidem₂ : ∀ y', U.idem (e (.inr y')) = P'.idem y')
    (h₁₁ : ∀ n a y y₁, U.coeff n a (e (.inl y)) (e (.inl y₁)) = P.coeff n a y y₁)
    (h₂₂ : ∀ n a y' y₁', U.coeff n a (e (.inr y')) (e (.inr y₁')) = P'.coeff n a y' y₁')
    (n : ℕ) (a : Fin n → A) (y : Y) (y' : Y') :
    (ofCorner U e hidem₁ hidem₂ h₁₁ h₂₂).coeff n a y y' =
      U.coeff n a (e (.inl y)) (e (.inr y')) := by
  simp only [ofCorner, LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
    Matrix.submatrix_apply, Function.comp_apply]

end Corner

/-! ### The induced morphism of box tensor products -/

section Box

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (f : TypeDAHom P P') (N : TypeDStructure dA ιA X)

/-- The **morphism `f ⊠ N` induced on box tensor products** by a homomorphism `f : P → P'` of type
`DA` bimodules, from `P ⊠ N` to `P' ⊠ N` (`TauCeti.TypeDAStructure.boxTypeD`):
`(f ⊠ 1)(y ⊗ x) = ∑_k (f¹_{k+1} ⊗ 1)(y ⊗ δᵏ x)`, the box `TauCeti.boxMatrix` of the coefficient
family of `f` with `N`. Its coefficient from `(y, x)` to `(y', x')` is the sum over `k` of the
coefficient `y → y'` of `f¹_{k+1}` evaluated on the iterate `δᵏ` from `x` to `x'`. The sum is
finite when `N` is bounded or the coefficients of `f` vanish from some arity on; otherwise this
`finsum` is `0` by convention. -/
noncomputable def boxMorphism : Matrix (Y × X) (Y' × X) B :=
  boxMatrix f.coeff N

theorem boxMorphism_eq_boxMatrix : f.boxMorphism N = boxMatrix f.coeff N :=
  (rfl)

/-- The coefficient of `f ⊠ N` from `(y, x)` to `(y', x')`: the sum over `k` of the coefficient
`y → y'` of `f¹_{k+1}` evaluated on the iterate `δᵏ` from `x` to `x'`. -/
theorem boxMorphism_apply (p : Y × X) (q : Y' × X) :
    f.boxMorphism N p q =
      ∑ᶠ k, PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 := by
  rw [boxMorphism_eq_boxMatrix, boxMatrix_apply]

/-- The box tensor product of the mapping cone with `N`, on the generators `(inl y, x)` and
`(inr y', x')`: the coefficients of `P ⊠ N`, `f ⊠ N` and `P' ⊠ N`, block by block. -/
@[simp]
theorem boxCoeff_cone_inl_inl (y y' : Y) (x x' : X) :
    f.cone.boxCoeff N (Sum.inl y, x) (Sum.inl y', x') = P.boxCoeff N (y, x) (y', x') := by
  rw [TypeDAStructure.boxCoeff_eq_boxMatrix, TypeDAStructure.boxCoeff_eq_boxMatrix]
  exact boxMatrix_apply_congr f.cone.coeff N P.coeff Sum.inl Sum.inl
    (fun _ _ _ _ => by simp [cone_coeff_apply]) y y' x x'

@[simp]
theorem boxCoeff_cone_inl_inr (y : Y) (y' : Y') (x x' : X) :
    f.cone.boxCoeff N (Sum.inl y, x) (Sum.inr y', x') = f.boxMorphism N (y, x) (y', x') := by
  rw [TypeDAStructure.boxCoeff_eq_boxMatrix, boxMorphism_eq_boxMatrix]
  exact boxMatrix_apply_congr f.cone.coeff N f.coeff Sum.inl Sum.inr
    (fun _ _ _ _ => by simp [cone_coeff_apply]) y y' x x'

@[simp]
theorem boxCoeff_cone_inr_inl (y : Y') (y' : Y) (x x' : X) :
    f.cone.boxCoeff N (Sum.inr y, x) (Sum.inl y', x') = 0 := by
  rw [TypeDAStructure.boxCoeff_eq_boxMatrix,
    boxMatrix_apply_congr f.cone.coeff N (fun _ => 0) Sum.inr Sum.inl
      (fun _ _ _ _ => by simp [cone_coeff_apply]) y y' x x']
  simp [boxMatrix_apply]

@[simp]
theorem boxCoeff_cone_inr_inr (y y' : Y') (x x' : X) :
    f.cone.boxCoeff N (Sum.inr y, x) (Sum.inr y', x') = P'.boxCoeff N (y, x) (y', x') := by
  rw [TypeDAStructure.boxCoeff_eq_boxMatrix, TypeDAStructure.boxCoeff_eq_boxMatrix]
  exact boxMatrix_apply_congr f.cone.coeff N P'.coeff Sum.inr Sum.inr
    (fun _ _ _ _ => by simp [cone_coeff_apply]) y y' x x'

/-- The coefficients of `f ⊠ N` lie in the summand of the idempotent of their source on the
left. -/
theorem idem_mul_boxMorphism (p : Y × X) (q : Y' × X) :
    ιB (P.idem p.1) * f.boxMorphism N p q = f.boxMorphism N p q := by
  rw [boxMorphism_eq_boxMatrix]
  exact idem_mul_boxMatrix f.coeff N (ι := fun y => ιB (P.idem y)) f.idem_mul_coeff p q

/-- The coefficients of `f ⊠ N` lie in the summand of the idempotent of their target on the
right. -/
theorem boxMorphism_mul_idem (p : Y × X) (q : Y' × X) :
    f.boxMorphism N p q * ιB (P'.idem q.1) = f.boxMorphism N p q := by
  rw [boxMorphism_eq_boxMatrix]
  exact boxMatrix_mul_idem f.coeff N (ι' := fun y => ιB (P'.idem y)) f.coeff_mul_idem p q

variable [CharP R 2]

/-- **`f ⊠ N` is a morphism** from `P ⊠ N` to `P' ⊠ N`: its coefficients are compatible with the
idempotents. The hypotheses are those under which `TauCeti.TypeDAStructure.boxTypeD` defines the two
box tensor products. -/
theorem boxMorphism_mem_morphisms (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    f.boxMorphism N ∈ TypeDStructure.morphisms (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP') := by
  rw [boxMorphism_eq_boxMatrix]
  exact P.boxMatrix_mem_morphisms N P' f.coeff f.idem_mul_coeff f.coeff_mul_idem hdB hP hP'

/-- **A homomorphism of type `DA` bimodules induces a homomorphism of box tensor products.** If
`dB` is a differential, over a ring of characteristic two, and `N` is bounded or the coefficients
of `P`, `P'` and `f` vanish from some arity on, then `f ⊠ N` is a cycle of the differential of
morphisms from `P ⊠ N` to `P' ⊠ N`: `dB (f ⊠ N) + (f ⊠ N) * (P' ⊠ N) + (P ⊠ N) * (f ⊠ N) = 0`.
It is the corner block of the structure equation of the box tensor product of the mapping cone of
`f` with `N`. -/
theorem morphismDifferential_boxMorphism_eq_zero (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP')
      (f.boxMorphism N) = 0 := by
  have h := f.cone.map_boxCoeff_add_boxCoeff_mul_boxCoeff N hdB
    (f.or_exists_forall_ge_cone_coeff_eq_zero hP hP' hf)
  ext p q
  have hpq := congrFun (congrFun h (Sum.inl p.1, p.2)) (Sum.inr q.1, q.2)
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, boxCoeff_cone_inl_inl, boxCoeff_cone_inl_inr, boxCoeff_cone_inr_inr,
    Matrix.zero_apply] at hpq
  rw [TypeDStructure.morphismDifferential_apply, TypeDAStructure.boxTypeD_coeff,
    TypeDAStructure.boxTypeD_coeff]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.zero_apply]
  rw [← hpq]
  abel

end Box

/-! ### Sums of homomorphisms -/

section Add

/-- The sum of two homomorphisms of type `DA` bimodules, with the sums of their coefficient
matrices. -/
instance : Add (TypeDAHom P P') where
  add f g :=
    { coeff n := f.coeff n + g.coeff n
      idem_mul_coeff n a y y' := by
        simp only [add_apply, Matrix.add_apply, mul_add, f.idem_mul_coeff, g.idem_mul_coeff]
      coeff_mul_idem n a y y' := by
        simp only [add_apply, Matrix.add_apply, add_mul, f.coeff_mul_idem, g.coeff_mul_idem]
      morphismDifferential_eq_zero n a := by
        rw [TypeDAStructure.morphismDifferential_add, f.morphismDifferential_eq_zero,
          g.morphismDifferential_eq_zero, add_zero] }

@[simp]
theorem add_coeff (f g : TypeDAHom P P') (n : ℕ) : (f + g).coeff n = f.coeff n + g.coeff n :=
  (rfl)

/-- The zero homomorphism of type `DA` bimodules, with zero coefficient matrices. -/
instance : Zero (TypeDAHom P P') where
  zero :=
    { coeff _ := 0
      idem_mul_coeff _ _ _ _ := by simp
      coeff_mul_idem _ _ _ _ := by simp
      morphismDifferential_eq_zero n a := TypeDAStructure.morphismDifferential_zero P P' n a }

@[simp]
theorem zero_coeff (n : ℕ) : (0 : TypeDAHom P P').coeff n = 0 :=
  (rfl)

/-- The coefficients of a sum of homomorphisms vanish from some arity on when those of the summands
do. -/
theorem exists_forall_ge_add_coeff_eq_zero {f g : TypeDAHom P P'}
    (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    ∃ K, ∀ k, K ≤ k → (f + g).coeff k = 0 :=
  let ⟨Kf, hKf⟩ := hf
  let ⟨Kg, hKg⟩ := hg
  ⟨Kf + Kg, fun k hk => by rw [add_coeff, hKf k (by omega), hKg k (by omega), add_zero]⟩

/-- If a condition `p` holds or the coefficients of `f` and `g` vanish from some arity on, then `p`
holds or those of `f + g` do; as for mapping cones
(`TauCeti.TypeDAHom.or_exists_forall_ge_cone_coeff_eq_zero`), `p` is a boundedness condition on the
other factor of a box tensor product. -/
theorem or_exists_forall_ge_add_coeff_eq_zero {p : Prop} {f g : TypeDAHom P P'}
    (hf : p ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) (hg : p ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    p ∨ ∃ K, ∀ k, K ≤ k → (f + g).coeff k = 0 :=
  hf.elim .inl fun hf => hg.imp_right (exists_forall_ge_add_coeff_eq_zero hf)

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X)

/-- **`– ⊠ N` is additive**: `(f + g) ⊠ N = f ⊠ N + g ⊠ N`, when `N` is bounded or the
coefficients of `f` and `g` vanish from some arity on. -/
theorem boxMorphism_add (f g : TypeDAHom P P')
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    (f + g).boxMorphism N = f.boxMorphism N + g.boxMorphism N := by
  rw [boxMorphism_eq_boxMatrix, boxMorphism_eq_boxMatrix, boxMorphism_eq_boxMatrix]
  exact boxMatrix_add f.coeff N g.coeff hf hg

/-- `0 ⊠ N = 0`. -/
@[simp]
theorem boxMorphism_zero : (0 : TypeDAHom P P').boxMorphism N = 0 := by
  ext p q
  simp [boxMorphism_apply]

end Add

end TypeDAHom

/-! ### The identity -/

namespace TypeDAStructure

variable [DecidableEq Y] (P : TypeDAStructure dA dB ιB Y)

/-- The coefficient matrices of the identity morphism: the diagonal matrix of the idempotents of
the generators in length zero, and `0` in every positive length. -/
private noncomputable def idCoeff :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y B)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ (Matrix.diagonal fun y => ιB (P.idem y))
  | _ + 1 => 0

private theorem idCoeff_apply (n : ℕ) (a : Fin n → A) :
    P.idCoeff n a = if n = 0 then Matrix.diagonal fun y => ιB (P.idem y) else 0 := by
  cases n <;> rfl

/-- Composing with the identity on the left: only the length-zero coefficient of the identity
contributes, and it acts by the idempotents. -/
private theorem sum_idCoeff_mul {Y'' : Type*}
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y'' B))
    (hφ : ∀ n a y y'', ιB (P.idem y) * φ n a y y'' = φ n a y y'') (n : ℕ) (a : Fin n → A) :
    ∑ k : Fin (n + 1), P.idCoeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
      φ (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) = φ n a := by
  rw [sum_eq_single 0 (fun k _ hk => by
    simp [idCoeff_apply, Fin.val_ne_zero_iff.mpr hk]) (by simp),
    multilinearFamily_congr φ (n := n) (by simp) fun l =>
      congrArg a (Fin.ext (by rw [Fin.val_cast]; simp))]
  rw [idCoeff_apply]
  ext y y''
  simp [Matrix.diagonal_mul, hφ]

/-- Composing with the identity on the right. -/
private theorem sum_mul_idCoeff {Y'' : Type*}
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y B))
    (hφ : ∀ n a y'' y, φ n a y'' y * ιB (P.idem y) = φ n a y'' y) (n : ℕ) (a : Fin n → A) :
    ∑ k : Fin (n + 1), φ k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
      P.idCoeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) = φ n a := by
  rw [sum_eq_single (Fin.last n) (fun k _ hk => by
    simp [idCoeff_apply, show n - (k : ℕ) ≠ 0 by have := Fin.val_lt_last hk; omega]) (by simp),
    multilinearFamily_congr φ (n := n) (Fin.val_last n) fun l => congrArg a (Fin.ext (by simp))]
  rw [idCoeff_apply]
  ext y'' y
  simp [Matrix.mul_diagonal, hφ]

/-- The identity morphism is a cycle: its two composites with the coefficients of `P` cancel in
characteristic two, and the differential kills the idempotents. -/
private theorem morphismDifferential_idCoeff [CharP R 2] (hdι : ∀ s, dB (ιB s) = 0) (n : ℕ)
    (a : Fin n → A) : P.morphismDifferential P P.idCoeff n a = 0 := by
  have hmap : (P.idCoeff n a).map dB = 0 := by
    rw [idCoeff_apply]
    split_ifs
    · ext y y'
      simp [Matrix.diagonal_apply, apply_ite dB, hdι]
    · exact Matrix.map_zero dB (map_zero dB)
  have hdiff : ungradedStasheffDiff P.idCoeff dA n a = 0 := by
    cases n with
    | zero => simp [ungradedStasheffDiff_def]
    | succ n => simp [ungradedStasheffDiff_def, idCoeff_apply]
  have hmul : ungradedStasheffMul P.idCoeff n a = 0 := by
    rcases n with _ | _ | n
    · simp
    · simp [ungradedStasheffMul_succ]
    · simp [ungradedStasheffMul_succ, idCoeff_apply]
  rw [morphismDifferential_def, sum_add_distrib, P.sum_idCoeff_mul P.coeff P.idem_mul_coeff,
    P.sum_mul_idCoeff P.coeff P.coeff_mul_idem, hmap, hdiff, hmul,
    add_self_eq_zero_of_charTwo R, add_zero, add_zero, add_zero]

end TypeDAStructure

namespace TypeDAHom

variable {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}

section Identity

variable [DecidableEq Y] (P) [CharP R 2] (hι : ∀ s, IsIdempotentElem (ιB s))
  (hdι : ∀ s, dB (ιB s) = 0)

/-- The **identity homomorphism** of a type `DA` bimodule `P`, over a ring of characteristic two
and for idempotents `ιB s` that are cycles: `f¹₁(y) = ιB (idem y) ⊗ y`, and `f¹_{n+1} = 0` for
`n ≥ 1`. -/
noncomputable def id : TypeDAHom P P where
  coeff := P.idCoeff
  idem_mul_coeff n a y y' := by
    rw [TypeDAStructure.idCoeff_apply]
    split_ifs
    · simp only [Matrix.diagonal_apply]
      split_ifs <;> simp [(hι _).eq]
    · simp
  coeff_mul_idem n a y y' := by
    rw [TypeDAStructure.idCoeff_apply]
    split_ifs
    · simp only [Matrix.diagonal_apply]
      split_ifs with h <;> simp [h, (hι _).eq]
    · simp
  morphismDifferential_eq_zero := P.morphismDifferential_idCoeff hdι

/-- The coefficient matrices of the identity: the diagonal matrix of the idempotents in length
zero, and `0` in positive lengths. -/
theorem id_coeff_apply (n : ℕ) (a : Fin n → A) :
    (id P hι hdι).coeff n a = if n = 0 then Matrix.diagonal fun y => ιB (P.idem y) else 0 :=
  P.idCoeff_apply n a

theorem id_coeff_eq_zero {n : ℕ} (hn : n ≠ 0) : (id P hι hdι).coeff n = 0 :=
  MultilinearMap.ext fun a => by simp [id_coeff_apply, hn]

/-- The off-diagonal coefficients of the identity vanish. -/
theorem id_coeff_apply_eq_zero_of_ne (n : ℕ) (a : Fin n → A) {y y' : Y} (h : y ≠ y') :
    (id P hι hdι).coeff n a y y' = 0 := by
  rw [id_coeff_apply]
  split_ifs
  · exact Matrix.diagonal_apply_ne _ h
  · rfl

/-- The coefficients of the identity vanish from arity `1` on. -/
theorem exists_forall_ge_id_coeff_eq_zero : ∃ K, ∀ k, K ≤ k → (id P hι hdι).coeff k = 0 :=
  ⟨1, fun _ hk => id_coeff_eq_zero P hι hdι (by omega)⟩

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X)

/-- **The identity induces the identity**: the coefficient of `id ⊠ N` from `(y, x)` to
`(y', x')` is the idempotent of `y` when the two generators agree, and `0` otherwise. No
boundedness is needed, since only the length-zero term contributes. -/
theorem boxMorphism_id_apply (p q : Y × X) :
    (id P hι hdι).boxMorphism N p q = if p = q then ιB (P.idem p.1) else 0 := by
  rw [boxMorphism_apply, finsum_eq_single _ 0 fun k hk => by
    rw [id_coeff_eq_zero P hι hdι hk, map_zero, LinearMap.zero_apply, Matrix.zero_apply],
    TypeDStructure.iteratedCoeff_zero]
  obtain ⟨y, x⟩ := p
  obtain ⟨y', x'⟩ := q
  by_cases hx : x = x'
  · simp [hx, id_coeff_apply, Matrix.diagonal_apply]
  · simp [hx]

/-- `id ⊠ N` is the identity morphism of `P ⊠ N`, when `dB` is a differential and `N` is bounded or
the operations of `P` vanish from some arity on. -/
theorem boxMorphism_id (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (id P hι hdι).boxMorphism N = (P.boxTypeD N hdB hP).idMorphism := by
  ext p q
  rw [boxMorphism_id_apply, TypeDStructure.idMorphism_apply, TypeDAStructure.boxTypeD_idem]

/-- The coefficients of the identity are the identity family of `P`. -/
private theorem id_coeff : (id P hι hdι).coeff = P.idCoeff :=
  (rfl)

end Identity

/-! ### Homotopies -/

/-- A **homotopy** between homomorphisms `f` and `g` of type `DA` bimodules from `P` to `P'`: a
family of coefficient matrices `hₙ(a₁, …, aₙ)`, compatible with the idempotents, whose differential
of morphisms (`TauCeti.TypeDAStructure.morphismDifferential`) is `fₙ(a) + gₙ(a)` in every length.
Over a ring of characteristic two this is `∂h = f - g`. -/
@[ext]
structure Homotopy (f g : TypeDAHom P P') where
  /-- The coefficient matrices: `h¹_{n+1}(y, a₁, …, aₙ) = ∑ y', coeff n a y y' ⊗ y'`. -/
  coeff : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)
  /-- The coefficients from `y` lie in the summand of the idempotent of `y` on the left. -/
  idem_mul_coeff (n : ℕ) (a : Fin n → A) (y : Y) (y' : Y') :
    ιB (P.idem y) * coeff n a y y' = coeff n a y y'
  /-- The coefficients to `y'` lie in the summand of the idempotent of `y'` on the right. -/
  coeff_mul_idem (n : ℕ) (a : Fin n → A) (y : Y) (y' : Y') :
    coeff n a y y' * ιB (P'.idem y') = coeff n a y y'
  /-- The relation of length `n`: the differential of morphisms of `h` is `f + g`. -/
  morphismDifferential_eq (n : ℕ) (a : Fin n → A) :
    P.morphismDifferential P' coeff n a = f.coeff n a + g.coeff n a

namespace Homotopy

/-- The **zero homotopy** from a homomorphism to itself, over a ring of characteristic two, where
`∂0 = 0 = f + f`. -/
noncomputable def refl [CharP R 2] (f : TypeDAHom P P') : f.Homotopy f where
  coeff _ := 0
  idem_mul_coeff _ _ _ _ := by simp
  coeff_mul_idem _ _ _ _ := by simp
  morphismDifferential_eq n a := by
    rw [TypeDAStructure.morphismDifferential_zero, add_self_eq_zero_of_charTwo R]

@[simp]
theorem refl_coeff [CharP R 2] (f : TypeDAHom P P') (n : ℕ) : (refl f).coeff n = 0 :=
  (rfl)

/-- The **reverse** of a homotopy from `f` to `g`, a homotopy from `g` to `f` with the same
coefficients: `∂h = f + g = g + f`. -/
def symm {f g : TypeDAHom P P'} (H : f.Homotopy g) : g.Homotopy f where
  coeff := H.coeff
  idem_mul_coeff := H.idem_mul_coeff
  coeff_mul_idem := H.coeff_mul_idem
  morphismDifferential_eq n a := by rw [H.morphismDifferential_eq, add_comm]

@[simp]
theorem symm_coeff {f g : TypeDAHom P P'} (H : f.Homotopy g) : H.symm.coeff = H.coeff :=
  (rfl)

/-- The **composite** of a homotopy from `f` to `g` and one from `g` to `k`, a homotopy from `f` to
`k` with the sums of their coefficients, over a ring of characteristic two, where
`∂(h + h') = (f + g) + (g + k) = f + k`. -/
noncomputable def trans [CharP R 2] {f g k : TypeDAHom P P'} (H : f.Homotopy g)
    (H' : g.Homotopy k) : f.Homotopy k where
  coeff n := H.coeff n + H'.coeff n
  idem_mul_coeff n a y y' := by
    simp only [add_apply, Matrix.add_apply, mul_add, H.idem_mul_coeff, H'.idem_mul_coeff]
  coeff_mul_idem n a y y' := by
    simp only [add_apply, Matrix.add_apply, add_mul, H.coeff_mul_idem, H'.coeff_mul_idem]
  morphismDifferential_eq n a := by
    rw [TypeDAStructure.morphismDifferential_add, H.morphismDifferential_eq,
      H'.morphismDifferential_eq, add_assoc, ← add_assoc (g.coeff n a),
      add_self_eq_zero_of_charTwo R, zero_add]

@[simp]
theorem trans_coeff [CharP R 2] {f g k : TypeDAHom P P'} (H : f.Homotopy g) (H' : g.Homotopy k)
    (n : ℕ) : (H.trans H').coeff n = H.coeff n + H'.coeff n :=
  (rfl)

/-- A homotopy from `f` to `g` **moved along equalities** `f = f'` and `g = g'` of its endpoints,
a homotopy from `f'` to `g'` with the same coefficients, as for `ContinuousMap.Homotopy.cast`. -/
def cast {f g f' g' : TypeDAHom P P'} (H : f.Homotopy g) (hf : f = f') (hg : g = g') :
    f'.Homotopy g' where
  coeff := H.coeff
  idem_mul_coeff := H.idem_mul_coeff
  coeff_mul_idem := H.coeff_mul_idem
  morphismDifferential_eq n a := by rw [H.morphismDifferential_eq, hf, hg]

@[simp]
theorem cast_coeff {f g f' g' : TypeDAHom P P'} (H : f.Homotopy g) (hf : f = f') (hg : g = g') :
    (H.cast hf hg).coeff = H.coeff :=
  (rfl)

variable {f g : TypeDAHom P P'} (H : f.Homotopy g)

section Box

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X)

/-- The **morphism `H ⊠ N` induced on box tensor products** by a homotopy `H`, from `P ⊠ N` to
`P' ⊠ N`: the box `TauCeti.boxMatrix` of the coefficient family of `H` with `N`, with coefficient
from `(y, x)` to `(y', x')` the sum over `k` of the coefficient `y → y'` of `h¹_{k+1}` evaluated on
the iterate `δᵏ` from `x` to `x'`, as for `TauCeti.TypeDAHom.boxMorphism`. -/
noncomputable def boxMorphism : Matrix (Y × X) (Y' × X) B :=
  boxMatrix H.coeff N

theorem boxMorphism_eq_boxMatrix : H.boxMorphism N = boxMatrix H.coeff N :=
  (rfl)

/-- The coefficient of `H ⊠ N` from `(y, x)` to `(y', x')`: the sum over `k` of the coefficient
`y → y'` of `h¹_{k+1}` evaluated on the iterate `δᵏ` from `x` to `x'`. -/
theorem boxMorphism_apply (p : Y × X) (q : Y' × X) :
    H.boxMorphism N p q =
      ∑ᶠ k, PiTensorProduct.lift (H.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 := by
  rw [boxMorphism_eq_boxMatrix, boxMatrix_apply]

/-- Moving a homotopy along equalities of its endpoints does not change `H ⊠ N`. -/
@[simp]
theorem boxMorphism_cast {f' g' : TypeDAHom P P'} (hf : f = f') (hg : g = g') :
    (H.cast hf hg).boxMorphism N = H.boxMorphism N :=
  (rfl)

/-- The coefficients of `H ⊠ N` lie in the summand of the idempotent of their source on the
left. -/
theorem idem_mul_boxMorphism (p : Y × X) (q : Y' × X) :
    ιB (P.idem p.1) * H.boxMorphism N p q = H.boxMorphism N p q := by
  rw [boxMorphism_eq_boxMatrix]
  exact idem_mul_boxMatrix H.coeff N (ι := fun y => ιB (P.idem y)) H.idem_mul_coeff p q

/-- The coefficients of `H ⊠ N` lie in the summand of the idempotent of their target on the
right. -/
theorem boxMorphism_mul_idem (p : Y × X) (q : Y' × X) :
    H.boxMorphism N p q * ιB (P'.idem q.1) = H.boxMorphism N p q := by
  rw [boxMorphism_eq_boxMatrix]
  exact boxMatrix_mul_idem H.coeff N (ι' := fun y => ιB (P'.idem y)) H.coeff_mul_idem p q

/-- **`H ⊠ N` is a morphism** from `P ⊠ N` to `P' ⊠ N`: its coefficients are compatible with the
idempotents. The hypotheses are those under which `TauCeti.TypeDAStructure.boxTypeD` defines the two
box tensor products. -/
theorem boxMorphism_mem_morphisms [CharP R 2] (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    H.boxMorphism N ∈ TypeDStructure.morphisms (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP') := by
  rw [boxMorphism_eq_boxMatrix]
  exact P.boxMatrix_mem_morphisms N P' H.coeff H.idem_mul_coeff H.coeff_mul_idem hdB hP hP'

end Box

section ToCone

variable [DecidableEq Y] [CharP R 2] (hι : ∀ s, IsIdempotentElem (ιB s))
  (hdι : ∀ s, dB (ιB s) = 0)

/-- The coefficient matrices of the homomorphism `(id, h)` into the mapping cone of `f + g`. -/
private noncomputable def toConeCoeff (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y (Y ⊕ Y') B) where
  toFun a := Matrix.fromCols ((id P hι hdι).coeff n a) (H.coeff n a)
  map_update_add' a i x y := by
    ext y₀ (j | j) <;> simp [MultilinearMap.map_update_add]
  map_update_smul' a i c x := by
    ext y₀ (j | j) <;> simp [MultilinearMap.map_update_smul]

private theorem toConeCoeff_apply (n : ℕ) (a : Fin n → A) :
    H.toConeCoeff hι hdι n a = Matrix.fromCols ((id P hι hdι).coeff n a) (H.coeff n a) :=
  (rfl)

/-- The differential of morphisms of `(id, h)`, column by column: that of the identity, and that of
`h` plus the composite of the identity with `f + g`. -/
private theorem morphismDifferential_toConeCoeff (n : ℕ) (a : Fin n → A) :
    P.morphismDifferential (f + g).cone (H.toConeCoeff hι hdι) n a =
      Matrix.fromCols (P.morphismDifferential P (id P hι hdι).coeff n a)
        (P.morphismDifferential P' H.coeff n a +
          ∑ k : Fin (n + 1), (id P hι hdι).coeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
            (f + g).coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)) := by
  ext y (j | j)
  · have hmul : ungradedStasheffMul (H.toConeCoeff hι hdι) n a y (.inl j) =
        ungradedStasheffMul (id P hι hdι).coeff n a y j := by
      cases n with
      | zero => simp
      | succ n => simp [ungradedStasheffMul_succ, toConeCoeff_apply, Matrix.sum_apply]
    simp [TypeDAStructure.morphismDifferential_def, hmul, ungradedStasheffDiff_def,
      toConeCoeff_apply, cone_coeff_apply, Matrix.sum_apply, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_fromCols, Matrix.fromCols_map, sum_add_distrib]
  · -- The second column, by `TauCeti.TypeDAStructure.morphismDifferential_apply_inr`.
    have hcol : (fun k => (Matrix.submatrixLinearMap R _root_.id
        ((Equiv.refl (Y ⊕ Y')) ∘ .inr)).compMultilinearMap (H.toConeCoeff hι hdι k)) = H.coeff :=
      funext fun k => MultilinearMap.ext fun a => by ext; simp [toConeCoeff_apply]
    have h := P.morphismDifferential_apply_inr (f + g).cone P' (Equiv.refl _)
      (fun _ _ _ _ => rfl) (H.toConeCoeff hι hdι) n a y j
    rw [hcol] at h
    simp only [Equiv.refl_apply] at h
    rw [h]
    simp [toConeCoeff_apply, Matrix.sum_apply, Matrix.mul_apply]

/-- **A homotopy as a homomorphism into a mapping cone.** Over a ring of characteristic two, for
idempotents `ιB s` that are cycles, a homotopy `H` between `f` and `g` gives the homomorphism
`(id, h)` from `P` to the mapping cone of `f + g`, with coefficient matrices
`fromCols idₙ(a) hₙ(a)`: its relation is the relation of `H` in the second column. -/
noncomputable def toConeHom : TypeDAHom P (f + g).cone where
  coeff := H.toConeCoeff hι hdι
  idem_mul_coeff n a y j := by
    rcases j with j | j <;>
      simp [toConeCoeff_apply, (id P hι hdι).idem_mul_coeff, H.idem_mul_coeff]
  coeff_mul_idem n a y j := by
    rcases j with j | j <;>
      simp [toConeCoeff_apply, (id P hι hdι).coeff_mul_idem, H.coeff_mul_idem]
  morphismDifferential_eq_zero n a := by
    rw [morphismDifferential_toConeCoeff, (id P hι hdι).morphismDifferential_eq_zero,
      H.morphismDifferential_eq, id_coeff, P.sum_idCoeff_mul _ (f + g).idem_mul_coeff, add_coeff,
      add_apply, add_self_eq_zero_of_charTwo R, Matrix.fromCols_zero]

@[simp]
theorem toConeHom_coeff_apply (n : ℕ) (a : Fin n → A) :
    (H.toConeHom hι hdι).coeff n a = Matrix.fromCols ((id P hι hdι).coeff n a) (H.coeff n a) :=
  (rfl)

/-- The coefficients of `(id, h)` vanish from some arity on when those of `h` do. -/
theorem exists_forall_ge_toConeHom_coeff_eq_zero (hH : ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    ∃ K, ∀ k, K ≤ k → (H.toConeHom hι hdι).coeff k = 0 :=
  let ⟨K, hK⟩ := hH
  ⟨K + 1, fun k hk => MultilinearMap.ext fun a => by
    rw [toConeHom_coeff_apply, id_coeff_eq_zero P hι hdι (by omega), hK k (by omega)]
    simp⟩

section ToConeLevel

omit [Fintype Y] [Fintype Y'] [DecidableEq Y]

variable (Y Y') in
/-- The level of the generators of the mapping cone of `(id, h) : P → cone (f + g)`: `0` on those
of `P`, `1` on those of the copy of `P` in `cone (f + g)`, and `2` on those of `P'`. -/
def toConeLevel : Y ⊕ (Y ⊕ Y') → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

@[simp]
theorem toConeLevel_inl (y : Y) : toConeLevel Y Y' (.inl y) = 0 :=
  (rfl)

@[simp]
theorem toConeLevel_inr_inl (y : Y) : toConeLevel Y Y' (.inr (.inl y)) = 1 :=
  (rfl)

@[simp]
theorem toConeLevel_inr_inr (y' : Y') : toConeLevel Y Y' (.inr (.inr y')) = 2 :=
  (rfl)

end ToConeLevel

/-- **The mapping cone of `(id, h)` does not lower its level**
`TauCeti.TypeDAHom.Homotopy.toConeLevel`. -/
theorem toConeHom_cone_coeff_eq_zero_of_lt (n : ℕ) (a : Fin n → A) (v v' : Y ⊕ (Y ⊕ Y'))
    (h : toConeLevel Y Y' v' < toConeLevel Y Y' v) :
    (H.toConeHom hι hdι).cone.coeff n a v v' = 0 := by
  rcases v with v | v | v <;> rcases v' with v' | v' | v' <;> simp_all

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X)

/-- The box tensor product of `(id, h)` with `N`, on the generators `(inl y', x')`: the coefficients
of `id ⊠ N`. -/
@[simp]
theorem boxMorphism_toConeHom_inl (p : Y × X) (y' : Y) (x' : X) :
    (H.toConeHom hι hdι).boxMorphism N p (Sum.inl y', x') =
      (id P hι hdι).boxMorphism N p (y', x') := by
  rw [TypeDAHom.boxMorphism_eq_boxMatrix, TypeDAHom.boxMorphism_eq_boxMatrix]
  exact boxMatrix_apply_congr _ N (id P hι hdι).coeff _root_.id Sum.inl
    (fun _ _ _ _ => by simp [toConeHom_coeff_apply]) p.1 y' p.2 x'

/-- The box tensor product of `(id, h)` with `N`, on the generators `(inr y', x')`: the coefficients
of `H ⊠ N`. -/
@[simp]
theorem boxMorphism_toConeHom_inr (p : Y × X) (y' : Y') (x' : X) :
    (H.toConeHom hι hdι).boxMorphism N p (Sum.inr y', x') = H.boxMorphism N p (y', x') := by
  rw [TypeDAHom.boxMorphism_eq_boxMatrix, Homotopy.boxMorphism_eq_boxMatrix]
  exact boxMatrix_apply_congr _ N H.coeff _root_.id Sum.inr
    (fun _ _ _ _ => by simp [toConeHom_coeff_apply]) p.1 y' p.2 x'

omit [DecidableEq Y] in
/-- **A homotopy of type `DA` bimodules induces a homotopy of box tensor products.** If `dB` is a
differential, over a ring of characteristic two, with idempotents `ιB s` that are cycles, and `N`
is bounded or the coefficients of `P`, `P'`, `f`, `g` and `H` vanish from some arity on, then
`H ⊠ N` is a homotopy between `f ⊠ N` and `g ⊠ N`:
`∂(H ⊠ N) = f ⊠ N + g ⊠ N` for the differential of morphisms from `P ⊠ N` to `P' ⊠ N`. This is
the second column of the statement that `(id, h) ⊠ N` is a homomorphism into the box tensor
product of the mapping cone of `f + g`. -/
theorem morphismDifferential_boxMorphism_eq_add (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hH : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP')
      (H.boxMorphism N) = f.boxMorphism N + g.boxMorphism N := by
  classical
  have hfg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (f + g).coeff k = 0 :=
    or_exists_forall_ge_add_coeff_eq_zero hf hg
  have hΦ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (H.toConeHom hι hdι).coeff k = 0 :=
    hH.imp_right (exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι)
  have h := (H.toConeHom hι hdι).morphismDifferential_boxMorphism_eq_zero N hdB hP
    ((f + g).or_exists_forall_ge_cone_coeff_eq_zero hP hP' hfg) hΦ
  ext p q
  have hpq := congrFun (congrFun h p) (Sum.inr q.1, q.2)
  rw [TypeDStructure.morphismDifferential_apply, TypeDAStructure.boxTypeD_coeff,
    TypeDAStructure.boxTypeD_coeff] at hpq
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.zero_apply] at hpq
  rw [← (Equiv.sumProdDistrib Y Y' X).symm.sum_comp, Fintype.sum_sum_type] at hpq
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    boxMorphism_toConeHom_inl, boxMorphism_toConeHom_inr, boxCoeff_cone_inl_inr,
    boxCoeff_cone_inr_inr, boxMorphism_id_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true, Prod.mk.eta, TypeDAHom.idem_mul_boxMorphism] at hpq
  rw [boxMorphism_add N f g hf hg, Matrix.add_apply] at hpq
  rw [TypeDStructure.morphismDifferential_apply, TypeDAStructure.boxTypeD_coeff,
    TypeDAStructure.boxTypeD_coeff]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
  refine (add_eq_zero_iff_eq_of_charTwo R).mp ?_
  rw [← hpq]
  abel

omit [DecidableEq Y] in
/-- **A null-homotopy of a homomorphism of type `DA` bimodules induces one of box tensor
products.** For a homomorphism `φ` and a homotopy `K` between `φ` and `0`, that is a family with
`∂K = φ`, under the hypotheses of `morphismDifferential_boxMorphism_eq_add`,
`∂(K ⊠ N) = φ ⊠ N` for the differential of morphisms from `P ⊠ N` to `P' ⊠ N`. -/
theorem morphismDifferential_boxMorphism_eq_of_zero {φ : TypeDAHom P P'} (K : φ.Homotopy 0)
    (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0)
    (hdB : IsUngradedDGAlgebra dB) (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hφ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → φ.coeff k = 0)
    (hK : N.IsBounded ∨ ∃ k₀, ∀ k, k₀ ≤ k → K.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP')
      (K.boxMorphism N) = φ.boxMorphism N := by
  rw [K.morphismDifferential_boxMorphism_eq_add N hι hdι hdB hP hP' hφ
    (Or.inr ⟨0, fun _ _ => zero_coeff _⟩) hK, boxMorphism_zero, add_zero]

end ToCone

end Homotopy

/-! ### Box tensor products over the idempotents -/

section BoxTensor

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X) {idemA : Y → T} {idemA' : Y' → T}

variable (idemA idemA') in
/-- The **morphism `f ⊠_I N` of box tensor products over the idempotents** induced by a
homomorphism `f : P → P'` of type `DA` bimodules: the morphism `f ⊠ N`
(`TauCeti.TypeDAHom.boxMorphism`) restricted to the generators `(y, x)` of `P ⊠ N` with
`idemA y = idem x` and the generators `(y', x')` of `P' ⊠ N` with `idemA' y' = idem x'`, the
generators of `P ⊠_I N` and `P' ⊠_I N` (`TauCeti.TypeDAStructure.boxTensorTypeD`). -/
noncomputable def boxTensorMorphism (f : TypeDAHom P P') :
    Matrix {p : Y × X // idemA p.1 = N.idem p.2} {q : Y' × X // idemA' q.1 = N.idem q.2} B :=
  (f.boxMorphism N).submatrix Subtype.val Subtype.val

theorem boxTensorMorphism_eq_submatrix (f : TypeDAHom P P') :
    f.boxTensorMorphism N idemA idemA' = (f.boxMorphism N).submatrix Subtype.val Subtype.val :=
  (rfl)

@[simp]
theorem boxTensorMorphism_apply (f : TypeDAHom P P') (p : {p : Y × X // idemA p.1 = N.idem p.2})
    (q : {q : Y' × X // idemA' q.1 = N.idem q.2}) :
    f.boxTensorMorphism N idemA idemA' p q = f.boxMorphism N p q :=
  (rfl)

/-- **`– ⊠_I N` is additive**: `(f + g) ⊠_I N = f ⊠_I N + g ⊠_I N`, when `N` is bounded or the
coefficients of `f` and `g` vanish from some arity on. -/
theorem boxTensorMorphism_add (f g : TypeDAHom P P')
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    (f + g).boxTensorMorphism N idemA idemA' =
      f.boxTensorMorphism N idemA idemA' + g.boxTensorMorphism N idemA idemA' := by
  rw [boxTensorMorphism_eq_submatrix, boxMorphism_add N f g hf hg, Matrix.submatrix_add]
  rfl

/-- `0 ⊠_I N = 0`. -/
@[simp]
theorem boxTensorMorphism_zero : (0 : TypeDAHom P P').boxTensorMorphism N idemA idemA' = 0 := by
  rw [boxTensorMorphism_eq_submatrix, boxMorphism_zero, Matrix.submatrix_zero]
  rfl

/-- **`f ⊠ N` does not lead to generators with mismatched idempotents.** If the coefficients of
`f` are compatible with right idempotents `idemA` and `idemA'` and the idempotents of `A` are
orthogonal, the coefficient of `f ⊠ N` from a generator `(y, x)` with `idemA y = idem x` to a
generator `(y', x')` with `idemA' y' ≠ idem x'` vanishes. -/
theorem boxMorphism_eq_zero_of_isRightIdemCompatibleFamily (f : TypeDAHom P P')
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) {p : Y × X} {q : Y' × X}
    (hp : idemA p.1 = N.idem p.2) (hq : idemA' q.1 ≠ N.idem q.2) : f.boxMorphism N p q = 0 := by
  rw [boxMorphism_eq_boxMatrix]
  exact boxMatrix_eq_zero_of_isRightIdemCompatibleFamily f.coeff N hf hιA hp hq

namespace Homotopy

variable {f g : TypeDAHom P P'} (H : f.Homotopy g)

variable (idemA idemA') in
/-- The **morphism `H ⊠_I N` of box tensor products over the idempotents** induced by a homotopy
`H` between homomorphisms of type `DA` bimodules: the morphism `H ⊠ N`
(`TauCeti.TypeDAHom.Homotopy.boxMorphism`) restricted to the generators with matching
idempotents. -/
noncomputable def boxTensorMorphism :
    Matrix {p : Y × X // idemA p.1 = N.idem p.2} {q : Y' × X // idemA' q.1 = N.idem q.2} B :=
  (H.boxMorphism N).submatrix Subtype.val Subtype.val

theorem boxTensorMorphism_eq_submatrix :
    H.boxTensorMorphism N idemA idemA' = (H.boxMorphism N).submatrix Subtype.val Subtype.val :=
  (rfl)

@[simp]
theorem boxTensorMorphism_apply (p : {p : Y × X // idemA p.1 = N.idem p.2})
    (q : {q : Y' × X // idemA' q.1 = N.idem q.2}) :
    H.boxTensorMorphism N idemA idemA' p q = H.boxMorphism N p q :=
  (rfl)

/-- Moving a homotopy along equalities of its endpoints does not change `H ⊠_I N`. -/
@[simp]
theorem boxTensorMorphism_cast {f' g' : TypeDAHom P P'} (hf : f = f') (hg : g = g') :
    (H.cast hf hg).boxTensorMorphism N idemA idemA' = H.boxTensorMorphism N idemA idemA' :=
  (rfl)

/-- **`H ⊠ N` does not lead to generators with mismatched idempotents**, when the coefficients of
the homotopy `H` are compatible with right idempotents `idemA` and `idemA'` and the idempotents of
`A` are orthogonal. -/
theorem boxMorphism_eq_zero_of_isRightIdemCompatibleFamily
    (hH : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) {p : Y × X} {q : Y' × X}
    (hp : idemA p.1 = N.idem p.2) (hq : idemA' q.1 ≠ N.idem q.2) : H.boxMorphism N p q = 0 := by
  rw [boxMorphism_eq_boxMatrix]
  exact boxMatrix_eq_zero_of_isRightIdemCompatibleFamily H.coeff N hH hιA hp hq

end Homotopy

variable {Y'' : Type*} [Fintype Y''] {P'' : TypeDAStructure dA dB ιB Y''} {idemA'' : Y'' → T} in
/-- **Restricting a product to the idempotents.** If the coefficients of `f` are compatible with
right idempotents `idemA` and `idemA'` and the idempotents of `A` are orthogonal, the restriction of
`(f ⊠ N) * (g ⊠ N)` to the generators with matching idempotents is `(f ⊠_I N) * (g ⊠_I N)`: the
product only passes through generators of `P' ⊠ N` with matching idempotents, since `f ⊠ N` does
not lead to the others. -/
theorem submatrix_boxMorphism_mul_boxMorphism [DecidableEq T] (f : TypeDAHom P P')
    (g : TypeDAHom P' P'') (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) :
    (f.boxMorphism N * g.boxMorphism N).submatrix
        (Subtype.val : {p : Y × X // idemA p.1 = N.idem p.2} → Y × X)
        (Subtype.val : {q : Y'' × X // idemA'' q.1 = N.idem q.2} → Y'' × X) =
      f.boxTensorMorphism N idemA idemA' * g.boxTensorMorphism N idemA' idemA'' :=
  Matrix.submatrix_val_mul_of_forall (r := fun p : Y × X => idemA p.1 = N.idem p.2)
    (s := fun q : Y' × X => idemA' q.1 = N.idem q.2) (f.boxMorphism N) (g.boxMorphism N)
    Subtype.val fun _ _ hp hq => f.boxMorphism_eq_zero_of_isRightIdemCompatibleFamily N hf hιA hp hq

variable [CharP R 2]

/-- **The identity homomorphism is compatible with right idempotents**, from any `idemA` to
itself: its only nonzero coefficient matrix is the diagonal matrix of the idempotents of `B`, in
length zero. -/
theorem isRightIdemCompatibleFamily_id [DecidableEq Y] (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) (idemA : Y → T) :
    IsRightIdemCompatibleFamily (id P hι hdι).coeff ιA idemA idemA where
  coeff_zero_eq_zero a y y' h := by
    simp only [id_coeff_apply, ↓reduceIte]
    exact Matrix.diagonal_apply_ne _ fun hy => h (congrArg idemA hy)
  coeff_update_last_mul n a y y' := by
    simp [id_coeff_eq_zero P hι hdι n.succ_ne_zero]

variable [DecidableEq T]

/-- **`f ⊠_I N` is a morphism** from `P ⊠_I N` to `P' ⊠_I N`: its coefficients are compatible
with the idempotents. The hypotheses are those under which `TauCeti.TypeDAStructure.boxTensorTypeD`
defines the two box tensor products. -/
theorem boxTensorMorphism_mem_morphisms (f : TypeDAHom P P')
    (hP : P.IsRightIdemCompatible ιA idemA) (hP' : P'.IsRightIdemCompatible ιA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    f.boxTensorMorphism N idemA idemA' ∈
      TypeDStructure.morphisms (P.boxTensorTypeD N hP hιA hdB hNP)
        (P'.boxTensorTypeD N hP' hιA hdB hNP') := by
  rw [TypeDAStructure.boxTensorTypeD_eq_restrict, TypeDAStructure.boxTensorTypeD_eq_restrict,
    boxTensorMorphism]
  exact TypeDStructure.submatrix_mem_morphisms (f.boxMorphism_mem_morphisms N hdB hNP hNP')

/-- **A compatible homomorphism of type `DA` bimodules induces a homomorphism of box tensor
products over the idempotents.** If the coefficients of `f` are compatible with right idempotents
`idemA` and `idemA'`, under the hypotheses of
`TauCeti.TypeDAHom.morphismDifferential_boxMorphism_eq_zero` and with orthogonal idempotents of
`A`, `f ⊠_I N` is a cycle of the differential of morphisms
from `P ⊠_I N` to `P' ⊠_I N`. -/
theorem morphismDifferential_boxTensorMorphism_eq_zero (f : TypeDAHom P P')
    (hP : P.IsRightIdemCompatible ιA idemA) (hP' : P'.IsRightIdemCompatible ιA idemA')
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeD N hP hιA hdB hNP)
      (P'.boxTensorTypeD N hP' hιA hdB hNP') (f.boxTensorMorphism N idemA idemA') = 0 := by
  rw [TypeDAStructure.boxTensorTypeD_eq_restrict, TypeDAStructure.boxTensorTypeD_eq_restrict,
    boxTensorMorphism, TypeDStructure.morphismDifferential_submatrix _ (F := f.boxMorphism N)
      (hF := fun _ _ hp hq => f.boxMorphism_eq_zero_of_isRightIdemCompatibleFamily N hf hιA hp hq),
    f.morphismDifferential_boxMorphism_eq_zero N hdB hNP hNP' hNf]
  simp only [Matrix.submatrix_zero, Pi.zero_apply]

/-- **The identity induces the identity over the idempotents**: `id ⊠_I N` is the identity
morphism of `P ⊠_I N`, under the hypotheses with which `TauCeti.TypeDAStructure.boxTensorTypeD`
defines `P ⊠_I N`. -/
theorem boxTensorMorphism_id [DecidableEq Y] (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (id P hι hdι).boxTensorMorphism N idemA idemA =
      (P.boxTensorTypeD N hP hιA hdB hNP).idMorphism := by
  rw [TypeDAStructure.boxTensorTypeD_eq_restrict, boxTensorMorphism,
    boxMorphism_id P hι hdι N hdB hNP, TypeDStructure.submatrix_idMorphism]

namespace Homotopy

variable {f g : TypeDAHom P P'} (H : f.Homotopy g)

/-- **`H ⊠_I N` is a morphism** from `P ⊠_I N` to `P' ⊠_I N`. The hypotheses are those under which
`TauCeti.TypeDAStructure.boxTensorTypeD` defines the two box tensor products. -/
theorem boxTensorMorphism_mem_morphisms (hP : P.IsRightIdemCompatible ιA idemA)
    (hP' : P'.IsRightIdemCompatible ιA idemA') (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hdB : IsUngradedDGAlgebra dB) (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    H.boxTensorMorphism N idemA idemA' ∈
      TypeDStructure.morphisms (P.boxTensorTypeD N hP hιA hdB hNP)
        (P'.boxTensorTypeD N hP' hιA hdB hNP') := by
  rw [TypeDAStructure.boxTensorTypeD_eq_restrict, TypeDAStructure.boxTensorTypeD_eq_restrict,
    boxTensorMorphism]
  exact TypeDStructure.submatrix_mem_morphisms (H.boxMorphism_mem_morphisms N hdB hNP hNP')

/-- **A compatible homotopy of type `DA` bimodules induces a homotopy of box tensor products over
the idempotents.** If the coefficients of `H` are compatible with right idempotents `idemA` and
`idemA'`, under the hypotheses of
`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxMorphism_eq_add` and with orthogonal
idempotents of `A`,

`∂(H ⊠_I N) = f ⊠_I N + g ⊠_I N`

for the differential of morphisms from `P ⊠_I N` to `P' ⊠_I N`. -/
theorem morphismDifferential_boxTensorMorphism_eq_add (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) (hP : P.IsRightIdemCompatible ιA idemA)
    (hP' : P'.IsRightIdemCompatible ιA idemA')
    (hH : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hNg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hNH : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeD N hP hιA hdB hNP)
        (P'.boxTensorTypeD N hP' hιA hdB hNP') (H.boxTensorMorphism N idemA idemA') =
      f.boxTensorMorphism N idemA idemA' + g.boxTensorMorphism N idemA idemA' := by
  rw [TypeDAStructure.boxTensorTypeD_eq_restrict, TypeDAStructure.boxTensorTypeD_eq_restrict,
    boxTensorMorphism, TypeDStructure.morphismDifferential_submatrix _ (F := H.boxMorphism N)
      (hF := fun _ _ hp hq => H.boxMorphism_eq_zero_of_isRightIdemCompatibleFamily N hH hιA hp hq),
    H.morphismDifferential_boxMorphism_eq_add N hι hdι hdB hNP hNP' hNf hNg hNH]
  simp only [TypeDAHom.boxTensorMorphism, Matrix.submatrix_add, Pi.add_apply]

end Homotopy

end BoxTensor

end TypeDAHom

end TauCeti
