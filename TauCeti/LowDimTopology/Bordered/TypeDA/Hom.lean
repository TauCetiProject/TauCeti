/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.Multilinear.FinCast

/-!
# Morphisms of type `DA` bimodules and their box tensor products with type `D` structures

For type `DA` bimodules `P = ^B P_A` and `P' = ^B P'_A` with generators `Y` and `Y'`
(`TauCeti.TypeDAStructure`), a **morphism** `f` from `P` to `P'` has components
`f¹_{n+1} : P ⊗ A^{⊗ n} → B ⊗ P'`, which we describe, as the operations of `P`, by coefficient
matrices `fₙ(a₁, …, aₙ)` multilinear in the inputs: `f¹_{n+1}(y, a) = ∑ y', fₙ(a) y y' ⊗ y'`
(`TauCeti.TypeDAStructure.morphisms`). Over a ring of characteristic two the **differential of
morphisms** (`TauCeti.TypeDAStructure.morphismDifferential`) is

`(∂f)ₙ(a) = ∑_{i + j = n} (δᵢ fⱼ + fᵢ δ'ⱼ) + dB fₙ(a) + ∑_l fₙ(…, dA aₗ, …)`
`  + ∑_l fₙ₋₁(…, aₗ aₗ₊₁, …)`,

with the composite terms `TauCeti.typeDAComp`. Its cycles are the **homomorphisms**, and a
**homotopy** between homomorphisms `f` and `g` is a morphism `H` with `∂H = f + g`. This file makes
these act on box tensor products `P ⊠ N` with a type `D` structure `N` over `A`
(`TauCeti.TypeDAStructure.boxTypeD`), the complement of the action of morphisms of `N` in
`TauCeti.LowDimTopology.Bordered.TypeDA.Morphism`.

* **Mapping cones.** For a homomorphism `f`, the block upper-triangular coefficients
  `fromBlocks δ f 0 δ'` on `Y ⊕ Y'` satisfy the structure relations, whose off-diagonal block is
  `∂f`; they define the mapping cone of `f` (`TauCeti.TypeDAStructure.cone`).
* **`f ⊠ N`.** A morphism `f` induces the matrix `f ⊠ N` from the generators `(y, x)` of `P ⊠ N`
  to the generators `(y', x')` of `P' ⊠ N`, `δ¹(y ⊗ x) ↦ ∑_k (f¹_{k+1} ⊗ 1)(y ⊗ δᵏ x)`
  (`TauCeti.typeDABoxMap`, of which the coefficient matrix of `P ⊠ N` is the case `f = δ`). It is a
  morphism of type `D` structures (`TauCeti.TypeDAStructure.typeDABoxMap_mem_morphisms`). The
  coefficients of `C ⊠ N`, for the mapping cone `C` of `f`, are block upper triangular with
  off-diagonal block `f ⊠ N` (`TauCeti.TypeDAStructure.boxCoeff_cone_inl_inr` and its companions),
  so the structure equation of `C ⊠ N` says that `f ⊠ N` is a homomorphism of type `D` structures
  (`TauCeti.TypeDAStructure.morphismDifferential_typeDABoxMap_eq_zero`).
* **The identity.** The identity morphism `id¹₁(y) = ιB (idem y) ⊗ y`
  (`TauCeti.TypeDAStructure.idMorphism`) is a homomorphism when the idempotents are cycles
  (`TauCeti.TypeDAStructure.morphismDifferential_idMorphism`), it is a unit for the composite terms
  (`TauCeti.TypeDAStructure.typeDAComp_idMorphism_left`,
  `TauCeti.TypeDAStructure.typeDAComp_idMorphism_right`), and `id ⊠ N` is the diagonal matrix of
  the idempotents (`TauCeti.TypeDAStructure.typeDABoxMap_idMorphism`), the identity morphism of the
  type `D` structure `P ⊠ N` (`TauCeti.TypeDAStructure.typeDABoxMap_idMorphism_eq_idMorphism`).
* **Homotopies.** A morphism `H` with `∂H = φ` for a homomorphism `φ` gives the homomorphism
  `(id, H)` (`TauCeti.TypeDAStructure.familyFromCols`,
  `TauCeti.TypeDAStructure.familyFromCols_mem_morphisms`) from `P` to the mapping cone of `φ`, and
  the block of `(id, H) ⊠ N` into `P' ⊠ N` gives `∂(H ⊠ N) = φ ⊠ N`
  (`TauCeti.TypeDAStructure.morphismDifferential_typeDABoxMap_of_morphismDifferential_eq`). For a
  homotopy `H` between `f` and `g`, `φ = f + g` gives `∂(H ⊠ N) = f ⊠ N + g ⊠ N`
  (`TauCeti.TypeDAStructure.morphismDifferential_typeDABoxMap_eq_add`).
  So homotopic homomorphisms of type `DA` bimodules induce homotopic homomorphisms of box tensor
  products.

All statements about `– ⊠ N` hold when `N` is bounded or the coefficients involved vanish from some
arity on, the two conditions under which the `finsum` defining `f ⊠ N` is a finite sum. The
composite of morphisms of type `DA` bimodules, and its action on box tensor products, are not
treated here; together with the results above they give the invariance of `P ⊠ N` under homotopy
equivalences of `P`.

## Main definitions

* `TauCeti.TypeDAStructure.morphismDifferential`: the differential of morphisms.
* `TauCeti.TypeDAStructure.cone`: the mapping cone of a homomorphism.
* `TauCeti.TypeDAStructure.idMorphism`: the identity morphism.
* `TauCeti.TypeDAStructure.familyFromCols`: the morphism `fromCols G K` into a mapping cone.

## Main results

* `TauCeti.TypeDAStructure.typeDABoxMap_mem_morphisms`: `f ⊠ N` is a morphism from `P ⊠ N` to
  `P' ⊠ N`.
* `TauCeti.TypeDAStructure.morphismDifferential_typeDABoxMap_eq_zero`: `f ⊠ N` is a homomorphism
  for a homomorphism `f`.
* `TauCeti.TypeDAStructure.typeDABoxMap_idMorphism`: `id ⊠ N` is the diagonal matrix of the
  idempotents.
* `TauCeti.TypeDAStructure.typeDABoxMap_idMorphism_eq_idMorphism`: `id ⊠ N` is the identity
  morphism of `P ⊠ N`.
* `TauCeti.TypeDAStructure.typeDABoxMap_add`: `– ⊠ N` is additive.
* `TauCeti.TypeDAStructure.morphismDifferential_typeDABoxMap_of_morphismDifferential_eq`:
  `∂(H ⊠ N) = φ ⊠ N` for a homomorphism `φ` and a morphism `H` with `∂H = φ`.
* `TauCeti.TypeDAStructure.morphismDifferential_typeDABoxMap_eq_add`: `∂(H ⊠ N) = f ⊠ N + g ⊠ N`
  for a homotopy `H` between homomorphisms `f` and `g`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (morphisms of type `DA` bimodules, their differential and homotopies, and the functoriality of
  the box tensor product).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (type `D` structures, their morphisms and box tensor products over `𝔽₂`).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B}
  {Y Y' Y'' : Type*} [Fintype Y] [Fintype Y'] [Fintype Y'']
  (P : TypeDAStructure dA dB ιB Y) (P' : TypeDAStructure dA dB ιB Y')
  (P'' : TypeDAStructure dA dB ιB Y'')

/-! ### The differential of morphisms -/

variable {P P'}

variable (P P') in
/-- The **differential of morphisms**: `(∂f)_n(a)` is the sum of the composite terms
`∑_{i + j = n} δᵢ(a₁, …, aᵢ) * fⱼ(aᵢ₊₁, …, aₙ) + fᵢ(a₁, …, aᵢ) * δ'ⱼ(aᵢ₊₁, …, aₙ)`, the entrywise
differential `dB (fₙ(a))`, the differential terms `∑_l fₙ(a₁, …, dA aₗ, …, aₙ)` and the product
terms `∑_l fₙ₋₁(a₁, …, aₗ aₗ₊₁, …, aₙ)`, where `δ` and `δ'` are the coefficients of `P` and `P'`.
Its cycles are the homomorphisms of type `DA` bimodules. -/
noncomputable def morphismDifferential :
    ((n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) →ₗ[R]
      ((n : ℕ) → (Fin n → A) → Matrix Y Y' B) where
  toFun f n a := typeDAComp P.coeff f n a + typeDAComp f P'.coeff n a + (f n a).map dB +
    ungradedStasheffDiff f dA n a + ungradedStasheffMul f n a
  map_add' f g := by
    funext n a
    cases n <;>
    simp only [typeDAComp_def, ungradedStasheffDiff_def, ungradedStasheffMul_zero,
      ungradedStasheffMul_succ, Pi.add_apply, _root_.add_apply, Matrix.mul_add,
      Matrix.add_mul, Matrix.map_add _ (map_add dB), sum_add_distrib, add_zero] <;>
    abel
  map_smul' r f := by
    funext n a
    cases n <;>
    simp only [typeDAComp_def, ungradedStasheffDiff_def, ungradedStasheffMul_zero,
      ungradedStasheffMul_succ, Pi.smul_apply, _root_.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.map_smul _ r (map_smul dB r), smul_sum, smul_add, RingHom.id_apply,
      smul_zero]

theorem morphismDifferential_apply
    (f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ)
    (a : Fin n → A) :
    morphismDifferential P P' f n a = typeDAComp P.coeff f n a + typeDAComp f P'.coeff n a +
      (f n a).map dB + ungradedStasheffDiff f dA n a + ungradedStasheffMul f n a :=
  (rfl)

/-! ### Mapping cones -/

variable (P P') in
/-- The coefficients of the mapping cone of `f`: the block upper-triangular matrices
`fromBlocks (δₙ(a)) (fₙ(a)) 0 (δ'ₙ(a))` on the generators `Y ⊕ Y'`. -/
private noncomputable def coneCoeff
    (f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix (Y ⊕ Y') (Y ⊕ Y') B) where
  toFun a := Matrix.fromBlocks (P.coeff n a) (f n a) 0 (P'.coeff n a)
  map_update_add' a i x y := by
    simp only [MultilinearMap.map_update_add, Matrix.fromBlocks_add, add_zero]
  map_update_smul' a i c x := by
    simp only [MultilinearMap.map_update_smul, Matrix.fromBlocks_smul, smul_zero]

private theorem coneCoeff_apply
    (f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ)
    (a : Fin n → A) :
    coneCoeff P P' f n a = Matrix.fromBlocks (P.coeff n a) (f n a) 0 (P'.coeff n a) :=
  (rfl)

/-- The curvature of the block upper-triangular family `fromBlocks δ f 0 δ'` on `Y ⊕ Y'` is the
differential `∂f` of `f`, in the off-diagonal block. -/
private theorem coneCoeff_stasheff
    (f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ)
    (a : Fin n → A) :
    typeDAComp (coneCoeff P P' f) (coneCoeff P P' f) n a + (coneCoeff P P' f n a).map dB +
        ungradedStasheffDiff (coneCoeff P P' f) dA n a +
        ungradedStasheffMul (coneCoeff P P' f) n a =
      Matrix.fromBlocks 0 (morphismDifferential P P' f n a) 0 0 := by
  have hP := P.stasheff n a
  have hP' := P'.stasheff n a
  rw [morphismDifferential_apply]
  ext (i | i) (j | j)
  · have := congrFun (congrFun hP i) j
    cases n <;>
    simpa [typeDAComp_def, ungradedStasheffDiff_def, ungradedStasheffMul_succ, coneCoeff_apply,
      Matrix.sum_apply, Matrix.mul_apply] using this
  · cases n <;>
    simp [typeDAComp_def, ungradedStasheffDiff_def, ungradedStasheffMul_succ, coneCoeff_apply,
      Matrix.sum_apply, Matrix.mul_apply, sum_add_distrib]
  · cases n <;>
    simp [typeDAComp_def, ungradedStasheffDiff_def, ungradedStasheffMul_succ, coneCoeff_apply,
      Matrix.sum_apply, Matrix.mul_apply]
  · have := congrFun (congrFun hP' i) j
    cases n <;>
    simpa [typeDAComp_def, ungradedStasheffDiff_def, ungradedStasheffMul_succ, coneCoeff_apply,
      Matrix.sum_apply, Matrix.mul_apply] using this

variable (P P') in
/-- The **mapping cone** of a homomorphism `f` from `P` to `P'`: the type `DA` bimodule on the
generators `Y ⊕ Y'` with the idempotents of `P` and of `P'` and the block upper-triangular
coefficients `fromBlocks δ f 0 δ'`. It satisfies the structure relations because `f` is a cycle of
the differential of morphisms. -/
noncomputable def cone
    (f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B))
    (hf : f ∈ morphisms P P') (hdf : morphismDifferential P P' f = 0) :
    TypeDAStructure dA dB ιB (Y ⊕ Y') where
  idem := Sum.elim P.idem P'.idem
  coeff := coneCoeff P P' f
  idem_mul_coeff n a u v := by
    rcases u with y | y <;> rcases v with y' | y'
    · exact P.idem_mul_coeff n a y y'
    · exact (mem_morphisms_iff.mp hf n a y y').1
    · simp [coneCoeff_apply]
    · exact P'.idem_mul_coeff n a y y'
  coeff_mul_idem n a u v := by
    rcases u with y | y <;> rcases v with y' | y'
    · exact P.coeff_mul_idem n a y y'
    · exact (mem_morphisms_iff.mp hf n a y y').2
    · simp [coneCoeff_apply]
    · exact P'.coeff_mul_idem n a y y'
  stasheff n a := by
    rw [coneCoeff_stasheff, hdf, Pi.zero_apply, Pi.zero_apply, Matrix.fromBlocks_zero]

section Cone

variable {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
  {hf : f ∈ morphisms P P'} {hdf : morphismDifferential P P' f = 0}

@[simp]
theorem cone_idem : (cone P P' f hf hdf).idem = Sum.elim P.idem P'.idem :=
  (rfl)

@[simp]
theorem cone_coeff_apply (n : ℕ) (a : Fin n → A) :
    (cone P P' f hf hdf).coeff n a = Matrix.fromBlocks (P.coeff n a) (f n a) 0 (P'.coeff n a) :=
  (rfl)

/-- The coefficients of the mapping cone vanish in arity `n` when those of `P`, of `P'` and of the
morphism do. -/
theorem cone_coeff_eq_zero {n : ℕ} (hP : P.coeff n = 0) (hP' : P'.coeff n = 0) (hfn : f n = 0) :
    (cone P P' f hf hdf).coeff n = 0 := by
  ext a u v
  simp [hP, hP', hfn]

end Cone

/-! ### The identity morphism -/

section Identity

variable [DecidableEq Y]

variable (P) in
/-- The **identity morphism** of `P`: `id¹₁(y) = ιB (idem y) ⊗ y`, with no higher components. -/
noncomputable def idMorphism :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y B)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 => A)
      (Matrix.diagonal fun y => ιB (P.idem y))
  | _ + 1 => 0

theorem idMorphism_apply_of_eq_zero {n : ℕ} (hn : n = 0) (a : Fin n → A) :
    P.idMorphism n a = Matrix.diagonal fun y => ιB (P.idem y) := by
  subst hn
  rfl

@[simp]
theorem idMorphism_zero_apply (a : Fin 0 → A) :
    P.idMorphism 0 a = Matrix.diagonal fun y => ιB (P.idem y) :=
  P.idMorphism_apply_of_eq_zero rfl a

theorem idMorphism_eq_zero {n : ℕ} (hn : n ≠ 0) : P.idMorphism n = 0 := by
  match n, hn with
  | _ + 1, _ => rfl

@[simp]
theorem idMorphism_succ (n : ℕ) : P.idMorphism (n + 1) = 0 :=
  P.idMorphism_eq_zero n.succ_ne_zero

variable (P) in
/-- When the `ιB s` are idempotents, the identity morphism is a morphism. -/
theorem idMorphism_mem_morphisms (hι : ∀ s, IsIdempotentElem (ιB s)) :
    P.idMorphism ∈ morphisms P P := by
  refine mem_morphisms_iff.mpr fun n a y y' => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · by_cases h : y = y' <;> simp [h, (hι _).eq]
  · simp [P.idMorphism_eq_zero hn]

/-- The identity morphism is a left unit for the composite terms: `∑_{i + j = n} idᵢ * fⱼ = fₙ`. -/
theorem typeDAComp_idMorphism_left
    {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    (hf : f ∈ morphisms P P') (n : ℕ) (a : Fin n → A) :
    typeDAComp P.idMorphism f n a = f n a := by
  rw [typeDAComp_def, sum_eq_single 0 fun k _ hk => by
    rw [P.idMorphism_eq_zero (Fin.val_ne_zero_iff.mpr hk), zero_apply,
      Matrix.zero_mul] (by simp)]
  ext y y'
  rw [P.idMorphism_apply_of_eq_zero (by simp), Matrix.diagonal_mul,
    multilinearFamily_apply_congr f (by simp) (a := a)
      fun l => congrArg a (Fin.ext (Nat.zero_add _))]
  exact (mem_morphisms_iff.mp hf n a y y').1

omit [DecidableEq Y] in
/-- The identity morphism is a right unit for the composite terms: `∑_{i + j = n} fᵢ * idⱼ = fₙ`. -/
theorem typeDAComp_idMorphism_right [DecidableEq Y']
    {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    (hf : f ∈ morphisms P P') (n : ℕ) (a : Fin n → A) :
    typeDAComp f P'.idMorphism n a = f n a := by
  rw [typeDAComp_def, sum_eq_single (Fin.last n) fun k _ hk => by
    rw [P'.idMorphism_eq_zero (by have := Fin.val_lt_last hk; omega), zero_apply,
      Matrix.mul_zero] (by simp)]
  ext y y'
  rw [P'.idMorphism_apply_of_eq_zero (by simp), Matrix.mul_diagonal,
    multilinearFamily_apply_congr f (by simp) (a := a) fun l => by congr 1]
  exact (mem_morphisms_iff.mp hf n a y y').2

variable (P) in
/-- When the `ιB s` are cycles, the identity morphism is a homomorphism, over a ring of
characteristic two. -/
theorem morphismDifferential_idMorphism [CharP R 2] (hι : ∀ s, dB (ιB s) = 0) :
    morphismDifferential P P P.idMorphism = 0 := by
  funext n a
  rw [morphismDifferential_apply, typeDAComp_idMorphism_left (coeff_mem_morphisms P),
    typeDAComp_idMorphism_right (coeff_mem_morphisms P), add_self_eq_zero_of_charTwo R]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ungradedStasheffDiff_def, Matrix.diagonal_map, hι]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    cases m <;> simp [ungradedStasheffDiff_def, ungradedStasheffMul_succ]

end Identity

/-! ### Box tensor products with type `D` structures -/

section Box

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X)

/-- **`f ⊠ N` is a morphism** from `P ⊠ N` to `P' ⊠ N` for a morphism `f` from `P` to `P'`. -/
theorem typeDABoxMap_mem_morphisms [CharP R 2] (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    (hf : f ∈ morphisms P P') :
    typeDABoxMap f N ∈ TypeDStructure.morphisms (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP') :=
  TypeDStructure.mem_morphisms_iff.mpr fun p q => by
    simp only [boxTypeD_idem]
    exact ⟨idem_mul_typeDABoxMap N hf p q, typeDABoxMap_mul_idem N hf p q⟩

section Cone

variable {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
  {hf : f ∈ morphisms P P'} {hdf : morphismDifferential P P' f = 0}

/-- The coefficients of `C ⊠ N` for the mapping cone `C` of `f`, from `Y` to `Y`, are those of
`P ⊠ N`. -/
@[simp]
theorem boxCoeff_cone_inl_inl (y y' : Y) (x x' : X) :
    (cone P P' f hf hdf).boxCoeff N (Sum.inl y, x) (Sum.inl y', x') =
      P.boxCoeff N (y, x) (y', x') := by
  rw [boxCoeff_apply, boxCoeff_apply]
  exact finsum_congr fun k => by simp [Matrix.sum_apply]

/-- The coefficients of `C ⊠ N` for the mapping cone `C` of `f`, from `Y` to `Y'`, are those of
`f ⊠ N`. -/
@[simp]
theorem boxCoeff_cone_inl_inr (y : Y) (y' : Y') (x x' : X) :
    (cone P P' f hf hdf).boxCoeff N (Sum.inl y, x) (Sum.inr y', x') =
      typeDABoxMap f N (y, x) (y', x') := by
  rw [boxCoeff_apply, typeDABoxMap_apply]
  exact finsum_congr fun k => by simp [Matrix.sum_apply]

/-- The coefficients of `C ⊠ N` for the mapping cone `C` of `f`, from `Y'` to `Y`, vanish. -/
@[simp]
theorem boxCoeff_cone_inr_inl (y : Y') (y' : Y) (x x' : X) :
    (cone P P' f hf hdf).boxCoeff N (Sum.inr y, x) (Sum.inl y', x') = 0 := by
  rw [boxCoeff_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun k => by simp [Matrix.sum_apply]

/-- The coefficients of `C ⊠ N` for the mapping cone `C` of `f`, from `Y'` to `Y'`, are those of
`P' ⊠ N`. -/
@[simp]
theorem boxCoeff_cone_inr_inr (y y' : Y') (x x' : X) :
    (cone P P' f hf hdf).boxCoeff N (Sum.inr y, x) (Sum.inr y', x') =
      P'.boxCoeff N (y, x) (y', x') := by
  rw [boxCoeff_apply, boxCoeff_apply]
  exact finsum_congr fun k => by simp [Matrix.sum_apply]

end Cone

/-- The box tensor product of the identity morphism of `P` with `N` is the diagonal matrix of the
idempotents `ιB (idem y)` on the generators `(y, x)`, the identity morphism of `P ⊠ N`
(`TauCeti.TypeDAStructure.typeDABoxMap_idMorphism_eq_idMorphism`). No boundedness is needed: only
`δ⁰`, the identity, contributes. -/
@[simp]
theorem typeDABoxMap_idMorphism [DecidableEq Y] :
    typeDABoxMap P.idMorphism N = Matrix.diagonal fun p : Y × X => ιB (P.idem p.1) := by
  ext ⟨y, x⟩ ⟨y', x'⟩
  rw [typeDABoxMap_apply, finsum_eq_single _ 0 fun k hk => by
    rw [P.idMorphism_eq_zero hk, map_zero, LinearMap.zero_apply, Matrix.zero_apply]]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]

/-- **`id ⊠ N` is the identity morphism** `TauCeti.TypeDStructure.idMorphism` of the type `D`
structure `P ⊠ N`. -/
theorem typeDABoxMap_idMorphism_eq_idMorphism [DecidableEq Y] [CharP R 2]
    (hdB : IsUngradedDGAlgebra dB) (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    typeDABoxMap P.idMorphism N = (P.boxTypeD N hdB hP).idMorphism := by
  rw [typeDABoxMap_idMorphism, TypeDStructure.idMorphism_def]
  simp only [boxTypeD_idem]

omit [Fintype Y] [Fintype Y'] in
/-- The terms of `f ⊠ N` vanish from some length on when `N` is bounded or the components of `f`
vanish from some arity on, so the `finsum` defining `f ⊠ N` has finite support. -/
private theorem finite_support_lift
    {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    (hfN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f k = 0) (p : Y × X) (q : Y' × X) :
    (Function.support fun k =>
      PiTensorProduct.lift (f k) (N.iteratedCoeff k p.2 q.2) p.1 q.1).Finite := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ k, K ≤ k →
      PiTensorProduct.lift (f k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 = 0 := by
    rcases hfN with hN | ⟨K, hK⟩
    · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
      exact ⟨K, fun k hk => by rw [hK k hk, map_zero, Matrix.zero_apply]⟩
    · exact ⟨K, fun k hk => by rw [hK k hk, map_zero, LinearMap.zero_apply, Matrix.zero_apply]⟩
  refine (Set.finite_Iio K).subset fun k hk => ?_
  by_contra h
  exact hk (hK k (not_lt.mp h))

omit [Fintype Y] [Fintype Y'] in
/-- **`– ⊠ N` is additive** on families whose box tensor products with `N` are finite sums. -/
theorem typeDABoxMap_add
    {f g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    (hfN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f k = 0)
    (hgN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g k = 0) :
    typeDABoxMap (f + g) N = typeDABoxMap f N + typeDABoxMap g N := by
  ext p q
  rw [Matrix.add_apply, typeDABoxMap_apply, typeDABoxMap_apply, typeDABoxMap_apply,
    ← finsum_add_distrib (finite_support_lift N hfN p q) (finite_support_lift N hgN p q)]
  exact finsum_congr fun k => by simp

/-- The family of matrices `fromCols (Gₙ(a)) (Kₙ(a))`, describing a morphism into a mapping cone
with components `G` and `K` (`TauCeti.TypeDAStructure.morphismDifferential_cone_familyFromCols`). -/
noncomputable def familyFromCols
    (G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y B))
    (K : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y' B))
    (n : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' (Y ⊕ Y') B) where
  toFun a := Matrix.fromCols (G n a) (K n a)
  map_update_add' a i x y := by
    ext u (v | v) <;> simp
  map_update_smul' a i c x := by
    ext u (v | v) <;> simp

omit [Fintype Y] [Fintype Y'] [Fintype Y''] in
@[simp]
theorem familyFromCols_apply
    (G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y B))
    (K : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y' B))
    (n : ℕ) (a : Fin n → A) :
    familyFromCols G K n a = Matrix.fromCols (G n a) (K n a) :=
  (rfl)

omit [Fintype Y] [Fintype Y'] [Fintype Y''] in
/-- The family `fromCols G K` vanishes in arity `n` when `G` and `K` do. -/
theorem familyFromCols_eq_zero
    {G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y B)}
    {K : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y' B)} {n : ℕ}
    (hG : G n = 0) (hK : K n = 0) : familyFromCols G K n = 0 := by
  ext a u (v | v) <;> simp [hG, hK]

variable {P''} in
/-- `fromCols G K` is a morphism from `P''` to the mapping cone of `f` when `G` is a morphism from
`P''` to `P` and `K` one from `P''` to `P'`. -/
theorem familyFromCols_mem_morphisms
    {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    {hf : f ∈ morphisms P P'} {hdf : morphismDifferential P P' f = 0}
    {G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y B)}
    {K : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y' B)}
    (hG : G ∈ morphisms P'' P) (hK : K ∈ morphisms P'' P') :
    familyFromCols G K ∈ morphisms P'' (cone P P' f hf hdf) := by
  refine mem_morphisms_iff.mpr fun n a y v => ?_
  rcases v with y' | y'
  · simpa [familyFromCols_apply] using mem_morphisms_iff.mp hG n a y y'
  · simpa [familyFromCols_apply] using mem_morphisms_iff.mp hK n a y y'

/-- The differential of a morphism `fromCols G K` from `P''` to the mapping cone of `f`, with
components `G` to `P` and `K` to `P'`: its components are `∂G` and `G * f + ∂K`, where `G * f`
stands for the composite terms of `(G, f)`. -/
theorem morphismDifferential_cone_familyFromCols
    {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    {hf : f ∈ morphisms P P'} {hdf : morphismDifferential P P' f = 0}
    (G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y B))
    (K : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y' B))
    (n : ℕ) (a : Fin n → A) :
    morphismDifferential P'' (cone P P' f hf hdf) (familyFromCols G K) n a =
      Matrix.fromCols (morphismDifferential P'' P G n a)
        (typeDAComp G f n a + morphismDifferential P'' P' K n a) := by
  simp only [morphismDifferential_apply]
  ext u (v | v) <;> cases n <;>
    simp [typeDAComp_def, ungradedStasheffDiff_def, ungradedStasheffMul_succ, familyFromCols_apply,
      Matrix.sum_apply, Matrix.mul_apply, sum_add_distrib] <;>
    abel

omit [Fintype Y] [Fintype Y'] [Fintype Y''] in
/-- The components of `fromCols G K ⊠ N` into the generators `Y` of the mapping cone are those of
`G ⊠ N`. -/
@[simp]
theorem typeDABoxMap_familyFromCols_inl
    (G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y B))
    (K : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y' B))
    (p : Y'' × X) (y : Y) (x : X) :
    typeDABoxMap (familyFromCols G K) N p (Sum.inl y, x) = typeDABoxMap G N p (y, x) := by
  rw [typeDABoxMap_apply, typeDABoxMap_apply]
  exact finsum_congr fun k => by simp [Matrix.sum_apply, familyFromCols_apply]

omit [Fintype Y] [Fintype Y'] [Fintype Y''] in
/-- The components of `fromCols G K ⊠ N` into the generators `Y'` of the mapping cone are those of
`K ⊠ N`. -/
@[simp]
theorem typeDABoxMap_familyFromCols_inr
    (G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y B))
    (K : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y' B))
    (p : Y'' × X) (y : Y') (x : X) :
    typeDABoxMap (familyFromCols G K) N p (Sum.inr y, x) = typeDABoxMap K N p (y, x) := by
  rw [typeDABoxMap_apply, typeDABoxMap_apply]
  exact finsum_congr fun k => by simp [Matrix.sum_apply, familyFromCols_apply]

/-- Two conditions of the form `N` bounded or a property holding from some arity on combine into
one for their conjunction. -/
private theorem isBounded_or_and {p q : ℕ → Prop} (hp : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → p k)
    (hq : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → q k) : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → p k ∧ q k := by
  rcases hp with hN | ⟨K₁, h₁⟩
  · exact Or.inl hN
  rcases hq with hN | ⟨K₂, h₂⟩
  · exact Or.inl hN
  exact Or.inr ⟨max K₁ K₂, fun k hk => ⟨h₁ k (by omega), h₂ k (by omega)⟩⟩

/-- The mapping cone of `f` satisfies the boundedness condition of box tensor products with `N`
when `P`, `P'` and `f` do. -/
private theorem isBounded_or_cone_coeff_eq_zero
    {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    {hf : f ∈ morphisms P P'} {hdf : morphismDifferential P P' f = 0}
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hfN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f k = 0) :
    N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (cone P P' f hf hdf).coeff k = 0 :=
  (isBounded_or_and N hP (isBounded_or_and N hP' hfN)).imp_right fun ⟨K, hK⟩ =>
    ⟨K, fun k hk => cone_coeff_eq_zero (hK k hk).1 (hK k hk).2.1 (hK k hk).2.2⟩

omit [Fintype Y] [Fintype Y'] in
/-- The sum of two families satisfies the boundedness condition of box tensor products with `N`
when both do. -/
private theorem isBounded_or_add_eq_zero
    {f g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    (hfN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f k = 0)
    (hgN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g k = 0) :
    N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (f + g) k = 0 :=
  (isBounded_or_and N hfN hgN).imp_right fun ⟨K, hK⟩ =>
    ⟨K, fun k hk => by rw [Pi.add_apply, (hK k hk).1, (hK k hk).2, add_zero]⟩

omit [Fintype Y] [Fintype Y'] [Fintype Y''] in
/-- The family `fromCols G K` satisfies the boundedness condition of box tensor products with `N`
when `G` and `K` do. -/
private theorem isBounded_or_familyFromCols_eq_zero
    {G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y B)}
    {K : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y'' Y' B)}
    (hGN : N.IsBounded ∨ ∃ k₀, ∀ k, k₀ ≤ k → G k = 0)
    (hKN : N.IsBounded ∨ ∃ k₀, ∀ k, k₀ ≤ k → K k = 0) :
    N.IsBounded ∨ ∃ k₀, ∀ k, k₀ ≤ k → familyFromCols G K k = 0 :=
  (isBounded_or_and N hGN hKN).imp_right fun ⟨k₀, h⟩ =>
    ⟨k₀, fun k hk => familyFromCols_eq_zero (h k hk).1 (h k hk).2⟩

/-- **Homomorphisms of type `DA` bimodules induce homomorphisms of box tensor products.** For a
homomorphism `f` from `P` to `P'`, over a ring of characteristic two, `f ⊠ N` is a cycle of the
differential of morphisms from `P ⊠ N` to `P' ⊠ N`, when `N` is bounded or the coefficients of
`P`, `P'` and `f` vanish from some arity on. -/
theorem morphismDifferential_typeDABoxMap_eq_zero [CharP R 2] (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    {f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    (hf : f ∈ morphisms P P') (hdf : morphismDifferential P P' f = 0)
    (hfN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f k = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP')
      (typeDABoxMap f N) = 0 := by
  -- The structure equation of the box tensor product of the mapping cone of `f` with `N`, in its
  -- block from `Y` to `Y'`.
  have H := (cone P P' f hf hdf).map_boxCoeff_add_boxCoeff_mul_boxCoeff N hdB
    (isBounded_or_cone_coeff_eq_zero N hP hP' hfN)
  ext ⟨y, x⟩ ⟨y', x'⟩
  have h := congrFun (congrFun H (Sum.inl y, x)) (Sum.inr y', x')
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.zero_apply,
    Fintype.sum_prod_type, Fintype.sum_sum_type, boxCoeff_cone_inl_inl, boxCoeff_cone_inl_inr,
    boxCoeff_cone_inr_inr] at h
  rw [TypeDStructure.morphismDifferential_apply]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.zero_apply,
    boxTypeD_coeff, Fintype.sum_prod_type]
  refine Eq.trans ?_ h
  abel

/-- **A null-homotopy of a homomorphism of type `DA` bimodules induces one of box tensor
products.** Let `φ` be a homomorphism from `P` to `P'` and `H` a morphism with `∂H = φ`, over a
ring of characteristic two whose idempotents `ιB s` are idempotent cycles. Then `∂(H ⊠ N) = φ ⊠ N`
for the differential of morphisms from `P ⊠ N` to `P' ⊠ N`, when `N` is bounded or the coefficients
of `P`, `P'`, `φ` and `H` vanish from some arity on. -/
theorem morphismDifferential_typeDABoxMap_of_morphismDifferential_eq [CharP R 2]
    (hdB : IsUngradedDGAlgebra dB) (hι : ∀ s, IsIdempotentElem (ιB s)) (hι' : ∀ s, dB (ιB s) = 0)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    {φ H : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    (hφ : φ ∈ morphisms P P') (hH : H ∈ morphisms P P') (hdφ : morphismDifferential P P' φ = 0)
    (hdH : morphismDifferential P P' H = fun n a => φ n a)
    (hφN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → φ k = 0)
    (hHN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H k = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP')
      (typeDABoxMap H N) = typeDABoxMap φ N := by
  classical
  -- `H` is the second component of the homomorphism `(id, H)` from `P` to the mapping cone `C` of
  -- `φ`, and `(id, H) ⊠ N` is a homomorphism into `C ⊠ N`.
  have hM : familyFromCols P.idMorphism H ∈ morphisms P (cone P P' φ hφ hdφ) :=
    familyFromCols_mem_morphisms (P.idMorphism_mem_morphisms hι) hH
  have hdM : morphismDifferential P (cone P P' φ hφ hdφ) (familyFromCols P.idMorphism H) = 0 := by
    funext n a
    rw [morphismDifferential_cone_familyFromCols, morphismDifferential_idMorphism P hι',
      typeDAComp_idMorphism_left hφ, hdH]
    simp [add_self_eq_zero_of_charTwo R]
  -- Boundedness of `(id, H)`: the identity morphism vanishes from arity one on.
  have hMN := isBounded_or_familyFromCols_eq_zero N
    (Or.inr ⟨1, fun k hk => P.idMorphism_eq_zero (by omega)⟩) hHN
  have h := morphismDifferential_typeDABoxMap_eq_zero N hdB hP
    (isBounded_or_cone_coeff_eq_zero N hP hP' hφN) hM hdM hMN
  -- Its block into `P' ⊠ N` is `∂(H ⊠ N) + id * (φ ⊠ N) = 0`.
  ext ⟨y, x⟩ ⟨y', x'⟩
  have h' := congrFun (congrFun h (y, x)) (Sum.inr y', x')
  simp only [TypeDStructure.morphismDifferential_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.mul_apply, boxTypeD_coeff, Matrix.zero_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, typeDABoxMap_familyFromCols_inl, typeDABoxMap_familyFromCols_inr,
    boxCoeff_cone_inl_inr, boxCoeff_cone_inr_inr] at h'
  -- `id ⊠ N` is the identity morphism of `P ⊠ N`, a left unit for `φ ⊠ N`.
  have hid := congrFun (congrFun (TypeDStructure.idMorphism_mul
    (typeDABoxMap_mem_morphisms N hdB hP hP' hφ)) (y, x)) (y', x')
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    ← typeDABoxMap_idMorphism_eq_idMorphism N hdB hP] at hid
  rw [hid] at h'
  rw [TypeDStructure.morphismDifferential_apply]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, boxTypeD_coeff,
    Fintype.sum_prod_type]
  refine (add_eq_zero_iff_eq_of_charTwo R).mp (Eq.trans ?_ h')
  abel

/-- **Homotopic homomorphisms of type `DA` bimodules induce homotopic homomorphisms of box tensor
products.** Let `f` and `g` be homomorphisms from `P` to `P'` and `H` a homotopy between them,
`∂H = f + g`, over a ring of characteristic two whose idempotents `ιB s` are idempotent cycles.
Then `∂(H ⊠ N) = f ⊠ N + g ⊠ N` for the differential of morphisms from `P ⊠ N` to `P' ⊠ N`, when
`N` is bounded or the coefficients of `P`, `P'`, `f`, `g` and `H` vanish from some arity on. -/
theorem morphismDifferential_typeDABoxMap_eq_add [CharP R 2]
    (hdB : IsUngradedDGAlgebra dB) (hι : ∀ s, IsIdempotentElem (ιB s)) (hι' : ∀ s, dB (ιB s) = 0)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    {f g H : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)}
    (hf : f ∈ morphisms P P') (hg : g ∈ morphisms P P') (hH : H ∈ morphisms P P')
    (hdf : morphismDifferential P P' f = 0) (hdg : morphismDifferential P P' g = 0)
    (hdH : morphismDifferential P P' H = fun n a => f n a + g n a)
    (hfN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f k = 0)
    (hgN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g k = 0)
    (hHN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H k = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP')
      (typeDABoxMap H N) = typeDABoxMap f N + typeDABoxMap g N := by
  rw [morphismDifferential_typeDABoxMap_of_morphismDifferential_eq N hdB hι hι' hP hP'
    (add_mem hf hg) hH (by rw [map_add, hdf, hdg, add_zero]) hdH
    (isBounded_or_add_eq_zero N hfN hgN) hHN, typeDABoxMap_add N hfN hgN]

end Box

end TypeDAStructure

end TauCeti
