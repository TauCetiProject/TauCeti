/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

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

* **The differential of morphisms** (`TauCeti.TypeDAStructure.morphismDifferential`) of a family
  `φ` of coefficient matrices is, in length `n`,
  `∑_{i + j = n} (δᵢ * φⱼ + φᵢ * δ'ⱼ) + dB φₙ + ∑_l φₙ(…, dA aₗ, …) + ∑_l φₙ₋₁(…, aₗ aₗ₊₁, …)`,
  the matrix form of `∂f¹ = (μ₂ ⊗ 1)(1 ⊗ f¹)δ¹ + (μ₂ ⊗ 1)(1 ⊗ δ'¹)f¹ + (μ₁ ⊗ 1)f¹ + f¹(1 ⊗ d)`
  `+ f¹(1 ⊗ μ₂)` with no signs in characteristic two. A **homomorphism**
  (`TauCeti.TypeDAHom`) is a family whose differential vanishes, and a **homotopy** between
  homomorphisms `f` and `g` (`TauCeti.TypeDAHom.Homotopy`) is a family `h` with `∂h = f + g`.
  Homomorphisms add (`TauCeti.TypeDAHom.add_coeff`), every homomorphism is homotopic to itself
  (`TauCeti.TypeDAHom.Homotopy.refl`), and when the idempotents `ιB s` of `B` are idempotent
  cycles each bimodule has an identity homomorphism (`TauCeti.TypeDAHom.id`), the diagonal matrix
  of the idempotents in length zero.
* **Mapping cones.** The coefficient matrices `fromBlocks δₙ fₙ 0 δ'ₙ` on `Y ⊕ Y'` satisfy the type
  `DA` relations exactly when `f` is a homomorphism: the diagonal blocks of the relations are those
  of `P` and `P'`, and the corner block is `∂f`. This is the mapping cone `TauCeti.TypeDAHom.cone`.
  A homotopy `H` between `f` and `g` is the same as the homomorphism `(id, h)` from `P` to the
  mapping cone of `f + g` (`TauCeti.TypeDAHom.Homotopy.toConeHom`), whose differential is `∂h`
  plus the composite of the identity with `f + g` in the second column.
* **The induced morphisms.** A homomorphism `f` induces `f ⊠ N` from `P ⊠ N` to `P' ⊠ N`
  (`TauCeti.TypeDAHom.boxCoeff`), with coefficient from `(y, x)` to `(y', x')` the sum over `k` of
  `f¹_{k+1}` evaluated on the iterate `δᵏ` of `N` from `x` to `x'`. The box tensor product of the
  mapping cone of `f` with `N` is, block by block, the mapping cone of `f ⊠ N`
  (`TauCeti.TypeDAHom.boxCoeff_cone_inl_inr` and its siblings). Its structure equation
  (`TauCeti.TypeDAStructure.map_boxCoeff_add_boxCoeff_mul_boxCoeff`) therefore says, in the corner,
  that `f ⊠ N` is a homomorphism of type `D` structures
  (`TauCeti.TypeDAHom.morphismDifferential_boxCoeff`). Applied to `(id, h)`, the same statement
  says that `H ⊠ N` (`TauCeti.TypeDAHom.Homotopy.boxCoeff`) is a homotopy between `f ⊠ N` and
  `g ⊠ N` (`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxCoeff`), since `id ⊠ N` is the
  identity morphism of `P ⊠ N` (`TauCeti.TypeDAHom.boxCoeff_id`) and `– ⊠ N` is additive
  (`TauCeti.TypeDAHom.boxCoeff_add`).

As for `P ⊠ N`, these statements hold when `N` is bounded or the coefficients of the bimodules,
homomorphisms and homotopies involved vanish from some arity on. Composites of homomorphisms of
type `DA` bimodules, and with them the invariance of `P ⊠ N` under homotopy equivalences of `P`,
are not treated here.

## Main definitions

* `TauCeti.TypeDAStructure.morphismDifferential`: the differential of morphisms of type `DA`
  bimodules.
* `TauCeti.TypeDAHom`: a homomorphism of type `DA` bimodules, and `TauCeti.TypeDAHom.id` the
  identity.
* `TauCeti.TypeDAHom.Homotopy`: a homotopy between homomorphisms.
* `TauCeti.TypeDAHom.cone`: the mapping cone of a homomorphism.
* `TauCeti.TypeDAHom.Homotopy.toConeHom`: a homotopy as a homomorphism into a mapping cone.
* `TauCeti.TypeDAHom.boxCoeff` and `TauCeti.TypeDAHom.Homotopy.boxCoeff`: the morphisms
  `f ⊠ N` and `H ⊠ N` of box tensor products.

## Main results

* `TauCeti.TypeDAHom.morphismDifferential_boxCoeff`: `f ⊠ N` is a homomorphism of type `D`
  structures from `P ⊠ N` to `P' ⊠ N`.
* `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxCoeff`: `∂(H ⊠ N) = f ⊠ N + g ⊠ N`.
* `TauCeti.TypeDAHom.boxCoeff_id`: `id ⊠ N` is the identity morphism of `P ⊠ N`.
* `TauCeti.TypeDAHom.boxCoeff_add`: `(f + g) ⊠ N = f ⊠ N + g ⊠ N`.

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

/-- The differential of morphisms is additive in the family. -/
theorem morphismDifferential_add
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ)
    (a : Fin n → A) :
    P.morphismDifferential P' (fun k => φ k + ψ k) n a =
      P.morphismDifferential P' φ n a + P.morphismDifferential P' ψ n a := by
  have hmul : ungradedStasheffMul (fun k => φ k + ψ k) n a =
      ungradedStasheffMul φ n a + ungradedStasheffMul ψ n a := by
    cases n with
    | zero => simp
    | succ n => simp [ungradedStasheffMul_succ, sum_add_distrib]
  simp only [morphismDifferential_def, add_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.map_add _ (map_add dB), ungradedStasheffDiff_def, sum_add_distrib, hmul]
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

end MorphismDifferential

end TypeDAStructure

/-! ### Homomorphisms -/

/-- A **homomorphism of type `DA` bimodules** `f : P → P'`, between type `DA` bimodules `^B P_A`
and `^B P'_A` with generators `Y` and `Y'`. Its coefficient matrices `coeff n a` describe the maps
`f¹_{n+1}(y, a₁, …, aₙ) = ∑ y', coeff n a y y' ⊗ y'`, multilinear in the inputs and compatible with
the idempotents of the generators, and its differential of morphisms
(`TauCeti.TypeDAStructure.morphismDifferential`) vanishes in every length. -/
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

/-- Evaluated on a tensor, the coefficients of the mapping cone are those of `P`, `f` and `P'`,
block by block. -/
theorem lift_cone_coeff (k : ℕ) (t : PiTensorProduct R fun _ : Fin k => A) :
    PiTensorProduct.lift (f.cone.coeff k) t =
      Matrix.fromBlocks (PiTensorProduct.lift (P.coeff k) t) (PiTensorProduct.lift (f.coeff k) t)
        0 (PiTensorProduct.lift (P'.coeff k) t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    simp only [map_smul, PiTensorProduct.lift.tprod, cone_coeff_apply, Matrix.fromBlocks_smul,
      smul_zero]
  | add t t' ht ht' =>
    simp only [map_add, ht, ht', Matrix.fromBlocks_add, add_zero]

end Cone

/-! ### The induced morphism of box tensor products -/

section Box

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (f : TypeDAHom P P') (N : TypeDStructure dA ιA X)

/-- The **morphism `f ⊠ N` induced on box tensor products** by a homomorphism `f : P → P'` of type
`DA` bimodules, from `P ⊠ N` to `P' ⊠ N` (`TauCeti.TypeDAStructure.boxTypeD`):
`(f ⊠ 1)(y ⊗ x) = ∑_k (f¹_{k+1} ⊗ 1)(y ⊗ δᵏ x)`, so the coefficient from `(y, x)` to `(y', x')` is
the sum over `k` of the coefficient `y → y'` of `f¹_{k+1}` evaluated on the iterate `δᵏ` from `x`
to `x'`. The sum is finite when `N` is bounded or the coefficients of `f` vanish from some arity
on; otherwise this `finsum` is `0` by convention. -/
noncomputable def boxCoeff : Matrix (Y × X) (Y' × X) B :=
  fun p q => ∑ᶠ k, PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1

theorem boxCoeff_apply (p : Y × X) (q : Y' × X) :
    f.boxCoeff N p q = ∑ᶠ k, PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 :=
  (rfl)

/-- The box tensor product of a homomorphism with `N` only depends on its coefficients through
the finitely many lengths with a nonzero term, when `N` is bounded or the coefficients vanish from
some arity on. -/
private theorem finite_support_lift (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (p : Y × X) (q : Y' × X) :
    (Function.support fun k =>
      PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1).Finite := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ k, K ≤ k →
      PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 = 0 := by
    rcases hf with hN | ⟨K, hK⟩
    · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
      exact ⟨K, fun k hk => by rw [hK k hk, map_zero, Matrix.zero_apply]⟩
    · exact ⟨K, fun k hk => by rw [hK k hk, map_zero, LinearMap.zero_apply, Matrix.zero_apply]⟩
  refine (Set.finite_Iio K).subset fun k hk => ?_
  by_contra hlt
  exact hk (hK k (not_lt.mp hlt))

/-- The box tensor product of the mapping cone with `N`, on the generators `(inl y, x)` and
`(inr y', x')`: the coefficients of `P ⊠ N`, `f ⊠ N` and `P' ⊠ N`, block by block. -/
@[simp]
theorem boxCoeff_cone_inl_inl (y y' : Y) (x x' : X) :
    f.cone.boxCoeff N (Sum.inl y, x) (Sum.inl y', x') = P.boxCoeff N (y, x) (y', x') := by
  simp only [TypeDAStructure.boxCoeff_apply, lift_cone_coeff, Matrix.fromBlocks_apply₁₁]

@[simp]
theorem boxCoeff_cone_inl_inr (y : Y) (y' : Y') (x x' : X) :
    f.cone.boxCoeff N (Sum.inl y, x) (Sum.inr y', x') = f.boxCoeff N (y, x) (y', x') := by
  simp only [TypeDAStructure.boxCoeff_apply, boxCoeff_apply, lift_cone_coeff,
    Matrix.fromBlocks_apply₁₂]

@[simp]
theorem boxCoeff_cone_inr_inl (y : Y') (y' : Y) (x x' : X) :
    f.cone.boxCoeff N (Sum.inr y, x) (Sum.inl y', x') = 0 := by
  simp only [TypeDAStructure.boxCoeff_apply, lift_cone_coeff, Matrix.fromBlocks_apply₂₁,
    Matrix.zero_apply, finsum_zero]

@[simp]
theorem boxCoeff_cone_inr_inr (y y' : Y') (x x' : X) :
    f.cone.boxCoeff N (Sum.inr y, x) (Sum.inr y', x') = P'.boxCoeff N (y, x) (y', x') := by
  simp only [TypeDAStructure.boxCoeff_apply, lift_cone_coeff, Matrix.fromBlocks_apply₂₂]

/-- The coefficients of `f ⊠ N` lie in the summand of the idempotent of their source on the
left, as the corner of those of the mapping cone. -/
theorem idem_mul_boxCoeff (p : Y × X) (q : Y' × X) :
    ιB (P.idem p.1) * f.boxCoeff N p q = f.boxCoeff N p q := by
  simpa using f.cone.idem_mul_boxCoeff N (Sum.inl p.1, p.2) (Sum.inr q.1, q.2)

/-- The coefficients of `f ⊠ N` lie in the summand of the idempotent of their target on the
right. -/
theorem boxCoeff_mul_idem (p : Y × X) (q : Y' × X) :
    f.boxCoeff N p q * ιB (P'.idem q.1) = f.boxCoeff N p q := by
  simpa using f.cone.boxCoeff_mul_idem N (Sum.inl p.1, p.2) (Sum.inr q.1, q.2)

/-- The mapping cone is bounded in the sense of the box tensor product when `P`, `P'` and `f`
are. -/
private theorem cone_bound (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0 := by
  rcases hP with hN | ⟨K₁, h₁⟩
  · exact Or.inl hN
  rcases hP' with hN | ⟨K₂, h₂⟩
  · exact Or.inl hN
  rcases hf with hN | ⟨K₃, h₃⟩
  · exact Or.inl hN
  refine Or.inr ⟨max K₁ (max K₂ K₃), fun k hk => MultilinearMap.ext fun a => ?_⟩
  rw [cone_coeff_apply, h₁ k (by omega), h₂ k (by omega), h₃ k (by omega)]
  simp

variable [CharP R 2]

/-- **`f ⊠ N` is a morphism** from `P ⊠ N` to `P' ⊠ N`: its coefficients are compatible with the
idempotents. -/
theorem boxCoeff_mem_morphisms (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    f.boxCoeff N ∈ TypeDStructure.morphisms (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP') :=
  TypeDStructure.mem_morphisms_iff.mpr fun p q => by
    simpa only [TypeDAStructure.boxTypeD_idem] using
      (⟨f.idem_mul_boxCoeff N p q, f.boxCoeff_mul_idem N p q⟩ : _ ∧ _)

/-- **A homomorphism of type `DA` bimodules induces a homomorphism of box tensor products.** If
`dB` is a differential, over a ring of characteristic two, and `N` is bounded or the coefficients
of `P`, `P'` and `f` vanish from some arity on, then `f ⊠ N` is a cycle of the differential of
morphisms from `P ⊠ N` to `P' ⊠ N`: `dB (f ⊠ N) + (f ⊠ N) * (P' ⊠ N) + (P ⊠ N) * (f ⊠ N) = 0`.
It is the corner block of the structure equation of the box tensor product of the mapping cone of
`f` with `N`. -/
theorem morphismDifferential_boxCoeff (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP')
      (f.boxCoeff N) = 0 := by
  have h := f.cone.map_boxCoeff_add_boxCoeff_mul_boxCoeff N hdB (f.cone_bound N hP hP' hf)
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

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X)

/-- **`– ⊠ N` is additive**: `(f + g) ⊠ N = f ⊠ N + g ⊠ N`, when `N` is bounded or the
coefficients of `f` and `g` vanish from some arity on. -/
theorem boxCoeff_add (f g : TypeDAHom P P')
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    (f + g).boxCoeff N = f.boxCoeff N + g.boxCoeff N := by
  ext p q
  simp only [boxCoeff_apply, add_coeff, map_add, Matrix.add_apply]
  exact finsum_add_distrib (f.finite_support_lift N hf p q) (g.finite_support_lift N hg p q)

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

/-- A family of multilinear maps takes the same value on tuples of equal lengths with equal
entries. -/
private theorem family_congr {V : Type*} [AddCommGroup V] [Module R V]
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V) {m n : ℕ} (h : m = n)
    {b : Fin m → A} {a : Fin n → A} (hab : ∀ l, b l = a (Fin.cast h l)) : φ m b = φ n a := by
  subst h
  exact congrArg _ (funext hab)

/-- Composing with the identity on the left: only the length-zero coefficient of the identity
contributes, and it acts by the idempotents. -/
private theorem sum_idCoeff_mul {Y'' : Type*}
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y'' B))
    (hφ : ∀ n a y y'', ιB (P.idem y) * φ n a y y'' = φ n a y y'') (n : ℕ) (a : Fin n → A) :
    ∑ k : Fin (n + 1), P.idCoeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
      φ (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) = φ n a := by
  rw [sum_eq_single 0 (fun k _ hk => by
    simp [idCoeff_apply, Fin.val_ne_zero_iff.mpr hk]) (by simp),
    family_congr φ (n := n) (by simp) fun l => congrArg a (Fin.ext (by rw [Fin.val_cast]; simp))]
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
    family_congr φ (n := n) (Fin.val_last n) fun l => congrArg a (Fin.ext (by simp))]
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

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X)

/-- **The identity induces the identity**: the coefficient of `id ⊠ N` from `(y, x)` to
`(y', x')` is the idempotent of `y` when the two generators agree, and `0` otherwise. No
boundedness is needed, since only the length-zero term contributes. -/
theorem boxCoeff_id_apply (p q : Y × X) :
    (id P hι hdι).boxCoeff N p q = if p = q then ιB (P.idem p.1) else 0 := by
  rw [boxCoeff_apply, finsum_eq_single _ 0 fun k hk => by
    rw [id_coeff_eq_zero P hι hdι hk, map_zero, LinearMap.zero_apply, Matrix.zero_apply],
    TypeDStructure.iteratedCoeff_zero]
  obtain ⟨y, x⟩ := p
  obtain ⟨y', x'⟩ := q
  by_cases hx : x = x'
  · simp [hx, id_coeff_apply, Matrix.diagonal_apply]
  · simp [hx]

/-- `id ⊠ N` is the identity morphism of `P ⊠ N`. -/
theorem boxCoeff_id (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (id P hι hdι).boxCoeff N = (P.boxTypeD N hdB hP).idMorphism := by
  ext p q
  rw [boxCoeff_id_apply, TypeDStructure.idMorphism_apply, TypeDAStructure.boxTypeD_idem]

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

variable {f g : TypeDAHom P P'} (H : f.Homotopy g)

section Box

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X)

/-- The **morphism `H ⊠ N` induced on box tensor products** by a homotopy `H`, from `P ⊠ N` to
`P' ⊠ N`, with coefficient from `(y, x)` to `(y', x')` the sum over `k` of the coefficient
`y → y'` of `h¹_{k+1}` evaluated on the iterate `δᵏ` from `x` to `x'`, as for
`TauCeti.TypeDAHom.boxCoeff`. -/
noncomputable def boxCoeff : Matrix (Y × X) (Y' × X) B :=
  fun p q => ∑ᶠ k, PiTensorProduct.lift (H.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1

theorem boxCoeff_apply (p : Y × X) (q : Y' × X) :
    H.boxCoeff N p q = ∑ᶠ k, PiTensorProduct.lift (H.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 :=
  (rfl)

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
  have hmul : ungradedStasheffMul (H.toConeCoeff hι hdι) n a = Matrix.fromCols
      (ungradedStasheffMul (id P hι hdι).coeff n a) (ungradedStasheffMul H.coeff n a) := by
    cases n with
    | zero => simp
    | succ n =>
      ext y (j | j) <;> simp [ungradedStasheffMul_succ, toConeCoeff_apply, Matrix.sum_apply]
  rw [TypeDAStructure.morphismDifferential_def, hmul]
  ext y (j | j)
  · simp [TypeDAStructure.morphismDifferential_def, ungradedStasheffDiff_def, toConeCoeff_apply,
      cone_coeff_apply, Matrix.sum_apply, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols,
      Matrix.fromCols_map, sum_add_distrib]
  · simp [TypeDAStructure.morphismDifferential_def, ungradedStasheffDiff_def, toConeCoeff_apply,
      cone_coeff_apply, Matrix.sum_apply, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols,
      Matrix.fromCols_map, sum_add_distrib]
    abel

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

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X)

/-- Evaluated on a tensor, the coefficients of `(id, h)` are those of the identity and of `h`,
column by column. -/
theorem lift_toConeHom_coeff (k : ℕ) (t : PiTensorProduct R fun _ : Fin k => A) :
    PiTensorProduct.lift ((H.toConeHom hι hdι).coeff k) t =
      Matrix.fromCols (PiTensorProduct.lift ((id P hι hdι).coeff k) t)
        (PiTensorProduct.lift (H.coeff k) t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    ext y (j | j) <;> simp [toConeHom_coeff_apply]
  | add t t' ht ht' =>
    ext y (j | j) <;> simp [ht, ht']

@[simp]
theorem boxCoeff_toConeHom_inl (p : Y × X) (y' : Y) (x' : X) :
    (H.toConeHom hι hdι).boxCoeff N p (Sum.inl y', x') = (id P hι hdι).boxCoeff N p (y', x') := by
  simp only [TypeDAHom.boxCoeff_apply, lift_toConeHom_coeff, Matrix.fromCols_apply_inl]

@[simp]
theorem boxCoeff_toConeHom_inr (p : Y × X) (y' : Y') (x' : X) :
    (H.toConeHom hι hdι).boxCoeff N p (Sum.inr y', x') = H.boxCoeff N p (y', x') := by
  simp only [TypeDAHom.boxCoeff_apply, boxCoeff_apply, lift_toConeHom_coeff,
    Matrix.fromCols_apply_inr]

omit [DecidableEq Y] in
/-- **A homotopy of type `DA` bimodules induces a homotopy of box tensor products.** If `dB` is a
differential, over a ring of characteristic two, with idempotents `ιB s` that are cycles, and `N`
is bounded or the coefficients of `P`, `P'`, `f`, `g` and `H` vanish from some arity on, then
`H ⊠ N` is a homotopy between `f ⊠ N` and `g ⊠ N`:
`∂(H ⊠ N) = f ⊠ N + g ⊠ N` for the differential of morphisms from `P ⊠ N` to `P' ⊠ N`. This is
the second column of the statement that `(id, h) ⊠ N` is a homomorphism into the box tensor
product of the mapping cone of `f + g`. -/
theorem morphismDifferential_boxCoeff (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hH : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP')
      (H.boxCoeff N) = f.boxCoeff N + g.boxCoeff N := by
  classical
  have hfg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (f + g).coeff k = 0 := by
    rcases hf with hN | ⟨K₁, h₁⟩
    · exact Or.inl hN
    rcases hg with hN | ⟨K₂, h₂⟩
    · exact Or.inl hN
    exact Or.inr ⟨max K₁ K₂, fun k hk => by rw [add_coeff, h₁ k (by omega), h₂ k (by omega),
      add_zero]⟩
  have hΦ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (H.toConeHom hι hdι).coeff k = 0 := by
    rcases hH with hN | ⟨K, hK⟩
    · exact Or.inl hN
    refine Or.inr ⟨max K 1, fun k hk => MultilinearMap.ext fun a => ?_⟩
    rw [toConeHom_coeff_apply, id_coeff_eq_zero P hι hdι (by omega), hK k (by omega)]
    simp
  have h := (H.toConeHom hι hdι).morphismDifferential_boxCoeff N hdB hP
    ((f + g).cone_bound N hP hP' hfg) hΦ
  ext p q
  have hpq := congrFun (congrFun h p) (Sum.inr q.1, q.2)
  rw [TypeDStructure.morphismDifferential_apply, TypeDAStructure.boxTypeD_coeff,
    TypeDAStructure.boxTypeD_coeff] at hpq
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.zero_apply] at hpq
  rw [← (Equiv.sumProdDistrib Y Y' X).symm.sum_comp, Fintype.sum_sum_type] at hpq
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    boxCoeff_toConeHom_inl, boxCoeff_toConeHom_inr, boxCoeff_cone_inl_inr,
    boxCoeff_cone_inr_inr, boxCoeff_id_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true, Prod.mk.eta, idem_mul_boxCoeff] at hpq
  rw [boxCoeff_add N f g hf hg, Matrix.add_apply] at hpq
  rw [TypeDStructure.morphismDifferential_apply, TypeDAStructure.boxTypeD_coeff,
    TypeDAStructure.boxTypeD_coeff]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
  refine (add_eq_zero_iff_eq_of_charTwo R).mp ?_
  rw [← hpq]
  abel

end ToCone

end Homotopy

end TypeDAHom

end TauCeti
