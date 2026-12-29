/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Morphism
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Composites of morphisms on box tensor products with a type `DA` bimodule

For a type `DA` bimodule `P = ^B P_A` with generators `Y`, a matrix `F` from a type `D` structure
`N` to `N'` over `A` induces the morphism `P ⊠ F` from `P ⊠ N` to `P ⊠ N'`
(`TauCeti.TypeDAStructure.boxMorphism`). This file compares the composite
`(P ⊠ F) * (P ⊠ G)` with `P ⊠ (F * G)` for a second matrix `G` from `N'` to `N''`. They differ in
general, since `P ⊠ (F * G)` feeds `F` and `G` to `P` as one entry `F * G`, while the composite
feeds them in two separate operations.

Let `B` be a differential algebra over a ring of characteristic two. Suppose `F` and `G` are
cycles of the morphism differential. Then `(P ⊠ F) * (P ⊠ G)` and `P ⊠ (F * G)` are homotopic
if each of `N`, `N'` and `N''` is bounded or the operations of `P` vanish from some arity on.
There is no support condition on `F` or `G`.

The homotopy `P ⊠ (F, G)` (`TauCeti.TypeDAStructure.boxCompHomotopy`) has coefficient from
`(y, x)` to `(y', x'')` the sum, over the paths `x = x₀ → ⋯ → xᵢ` in `X`, `x'₀ → ⋯ → x'ⱼ` in `X'`
and `x''₀ → ⋯ → x''ₖ = x''` in `X''`, of the coefficient from `y` to `y'` of

`δ¹_{i+j+k+3}(y, δ x₀ x₁, …, F xᵢ x'₀, δ' x'₀ x'₁, …, G x'ⱼ x''₀, δ'' x''₀ x''₁, …)`,

where `δ`, `δ'` and `δ''` are the coefficient matrices of `N`, `N'` and `N''`. In the definition
the paths run in `X ⊕ (X' ⊕ X'')`: they follow the block matrix with diagonal blocks `δ` and
`fromBlocks δ' G 0 δ''`, with the block `fromCols F 0` inserted at one step. When `G` is a
morphism over the original idempotents and `∂G = 0`, the second diagonal block is the
coefficient matrix of its mapping cone. Then `P ⊠ (F, G)` is the `N''`-component of the
morphism `P ⊠ fromCols F 0` into the box tensor product of `P` with that cone
(`TauCeti.TypeDAStructure.boxCompHomotopy_eq_boxMorphism`).

**Composites up to homotopy.** Over a ring of characteristic two, if `F` and `G` are
cycles of the morphism differential, then

`∂(P ⊠ (F, G)) = (P ⊠ F) * (P ⊠ G) + P ⊠ (F * G)`

(`TauCeti.TypeDAStructure.morphismDifferential_boxCompHomotopy`), when each of `N`, `N'` and `N''`
is bounded or the operations of `P` vanish from some arity on. These are the conditions under which
the box tensor products of `P` with `N`, `N'` and `N''` are defined. The proof reads the
corresponding identity for the type `A` module `B ⊠ P`, `T_G ∘ T_F + T_{F G} = ∂'' ∘ K + K ∘ ∂`
(`TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero` and
`TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_isBounded`), on the
generators `1 ⊗ (y, x)`, through the associativity `(B ⊠ P) ⊠ F = B ⊠ (P ⊠ F)`
(`TauCeti.TypeDAStructure.typeABoxMap_boxModule_apply`) applied to `F`, `G`, `F * G` and to the
matrix `fromCols F 0` into an auxiliary cone of `G`. Assigning unit idempotents to the generators
(`TauCeti.TypeDStructure.withUnitIdem`) allows this cone for any cycle `G` and leaves both composite
homotopies unchanged.

Together with the action of `P ⊠ –` on homomorphisms and homotopies
(`TauCeti.TypeDAStructure.morphismDifferential_boxMorphism_eq_add`), this shows that `P ⊠ –`
respects composition of homomorphisms up to homotopy.

## Main definitions

* `TauCeti.TypeDAStructure.boxCompHomotopy`: the homotopy `P ⊠ (F, G)` from `P ⊠ N` to `P ⊠ N''`.

## Main results

* `TauCeti.TypeDAStructure.boxCompHomotopy_eq_boxMorphism`: for a homomorphism `G`, `P ⊠ (F, G)`
  is the `N''`-component of `P ⊠ fromCols F 0` into the box tensor product with the mapping cone
  of `G`.
* `TauCeti.TypeDAStructure.boxCompHomotopy_mem_morphisms`: `P ⊠ (F, G)` is compatible with the
  idempotents of `P ⊠ N` and `P ⊠ N''`.
* `TauCeti.TypeDAStructure.typeABoxCompHomotopy_boxModule_apply`: the composite homotopies of the
  type `A` module `M ⊠ P` are the actions of `P ⊠ (F, G)`.
* `TauCeti.TypeDAStructure.morphismDifferential_boxCompHomotopy`:
  `∂(P ⊠ (F, G)) = (P ⊠ F) * (P ⊠ G) + P ⊠ (F * G)` for cycles `F` and `G`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (morphisms of type `D` structures, their composition, and the functoriality of box
  tensor products up to homotopy).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (type `DA` bimodules and the maps they induce on morphisms of type `D` structures).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  {T : Type*} {ιA : T → A} {X X' X'' : Type*} [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X'] [Fintype X''] [DecidableEq X''] (P : TypeDAStructure dA dB ιB Y)
  (N : TypeDStructure dA ιA X) (N' : TypeDStructure dA ιA X') (N'' : TypeDStructure dA ιA X'')

/-- The **homotopy `P ⊠ (F, G)`** from `P ⊠ N` to `P ⊠ N''` between the composite
`(P ⊠ F) * (P ⊠ G)` and `P ⊠ (F * G)`, for matrices `F` from `N` to `N'` and `G` from `N'` to
`N''`: the coefficient from `(y, x)` to `(y', x'')` is the sum, over the lengths `n`, the steps
`l < n` and the paths `r` in `X ⊕ (X' ⊕ X'')` from `x` to `x''`, of the coefficient from `y` to
`y'` of `δ¹_{n+1}` evaluated on the entries along `r` of the block matrix with diagonal blocks `δ`
and `fromBlocks δ' G 0 δ''`, with the entry of the block `fromCols F 0` at step `l`. Such a path
stays in `X` up to step `l`, then steps through `F` into `X'` and later through `G` into `X''`.
As for `TauCeti.TypeDAStructure.boxMorphism`, the sum over `n` is finite when the operations of
`P` vanish from some arity on or `N`, `N'` and `N''` are bounded; this `finsum` is `0` by convention
when infinitely many of its terms are nonzero. -/
noncomputable def boxCompHomotopy (F : Matrix X X' A) (G : Matrix X' X'' A) :
    Matrix (Y × X) (Y × X'') B :=
  fun p q => ∑ᶠ n, ∑ l : Fin n, ∑ r : Fin (n + 1) → X ⊕ (X' ⊕ X''),
    if r 0 = Sum.inl p.2 ∧ r (Fin.last n) = Sum.inr (Sum.inr q.2) then
      P.coeff n (fun t => Function.update
        (fun _ => Matrix.fromBlocks N.coeff 0 0 (Matrix.fromBlocks N'.coeff G 0 N''.coeff)) l
        (Matrix.fromBlocks 0 (Matrix.fromCols F 0) 0 0) t (r t.castSucc) (r t.succ)) p.1 q.1
    else 0

/-- Unfolding `P ⊠ (F, G)` as a sum over lengths, steps and paths. -/
theorem boxCompHomotopy_apply (F : Matrix X X' A) (G : Matrix X' X'' A) (p : Y × X)
    (q : Y × X'') :
    P.boxCompHomotopy N N' N'' F G p q = ∑ᶠ n, ∑ l : Fin n, ∑ r : Fin (n + 1) → X ⊕ (X' ⊕ X''),
      if r 0 = Sum.inl p.2 ∧ r (Fin.last n) = Sum.inr (Sum.inr q.2) then
        P.coeff n (fun t => Function.update
          (fun _ => Matrix.fromBlocks N.coeff 0 0 (Matrix.fromBlocks N'.coeff G 0 N''.coeff)) l
          (Matrix.fromBlocks 0 (Matrix.fromCols F 0) 0 0) t (r t.castSucc) (r t.succ)) p.1 q.1
      else 0 :=
  (rfl)

/-- Assigning unit idempotents to the type `D` generators preserves the composite homotopy. -/
@[simp]
theorem boxCompHomotopy_withUnitIdem (F : Matrix X X' A) (G : Matrix X' X'' A) :
    P.boxCompHomotopy N.withUnitIdem N'.withUnitIdem N''.withUnitIdem F G =
      P.boxCompHomotopy N N' N'' F G := by
  ext p q
  simp only [boxCompHomotopy_apply, TypeDStructure.withUnitIdem_coeff]

variable {N' N''} in
/-- **`P ⊠ (F, G)` through the mapping cone.** For a homomorphism `G` from `N'` to `N''`, the
homotopy `P ⊠ (F, G)` is the `N''`-component of the morphism `P ⊠ fromCols F 0` from `P ⊠ N` to
the box tensor product of `P` with the mapping cone of `G`. -/
theorem boxCompHomotopy_eq_boxMorphism (F : Matrix X X' A) {G : Matrix X' X'' A}
    (hG : G ∈ TypeDStructure.morphisms N' N'')
    (hG' : TypeDStructure.morphismDifferential N' N'' G = 0) (p : Y × X) (q : Y × X'') :
    P.boxCompHomotopy N N' N'' F G p q =
      P.boxMorphism N (TypeDStructure.cone N' N'' G hG hG') (Matrix.fromCols F 0) p
        (q.1, Sum.inr q.2) := by
  rw [boxCompHomotopy_apply, boxMorphism_apply, TypeDStructure.cone_coeff]

/-- The coefficients of `P ⊠ (F, G)` from `(y, x)` lie in the summand of the idempotent of `y` on
the left. -/
theorem idem_mul_boxCompHomotopy (F : Matrix X X' A) (G : Matrix X' X'' A) (p : Y × X)
    (q : Y × X'') :
    ιB (P.idem p.1) * P.boxCompHomotopy N N' N'' F G p q = P.boxCompHomotopy N N' N'' F G p q :=
  mul_finsum_of_forall fun n => by
    simp only [Finset.mul_sum, mul_ite, mul_zero, P.idem_mul_coeff]

/-- The coefficients of `P ⊠ (F, G)` to `(y', x'')` lie in the summand of the idempotent of `y'`
on the right. -/
theorem boxCompHomotopy_mul_idem (F : Matrix X X' A) (G : Matrix X' X'' A) (p : Y × X)
    (q : Y × X'') :
    P.boxCompHomotopy N N' N'' F G p q * ιB (P.idem q.1) = P.boxCompHomotopy N N' N'' F G p q :=
  finsum_mul_of_forall fun n => by
    simp only [Finset.sum_mul, ite_mul, zero_mul, P.coeff_mul_idem]

/-- **`P ⊠ (F, G)` is a morphism** from `P ⊠ N` to `P ⊠ N''`: its coefficients are compatible
with the idempotents of the generators of `P`. -/
theorem boxCompHomotopy_mem_morphisms [CharP R 2] (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN'' : N''.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (F : Matrix X X' A)
    (G : Matrix X' X'' A) :
    P.boxCompHomotopy N N' N'' F G ∈
      TypeDStructure.morphisms (P.boxTypeD N hdB hN) (P.boxTypeD N'' hdB hN'') :=
  TypeDStructure.mem_morphisms_iff.mpr fun p q => by
    simp only [boxTypeD_idem]
    exact ⟨P.idem_mul_boxCompHomotopy N N' N'' F G p q,
      P.boxCompHomotopy_mul_idem N N' N'' F G p q⟩

/-! ### Composites up to homotopy -/

section Composite

variable [CharP R 2]

/-- **Associativity of the box tensor product with the composite homotopy.** Let each of `N`, `N'`
and `N''` be bounded or the operations of `P` vanish from some arity on, and let `G` from `N'` to
`N''` be a cycle of the morphism differential. The homotopy of the type `A` module `M ⊠ P` between
the composite of the maps induced by `F` and `G` and the map induced by `F * G` is the action of
`P ⊠ (F, G)`, under the identification of the row vectors `X → Y → M` with the row vectors
`Y × X → M`. -/
theorem typeABoxCompHomotopy_boxModule_apply {M : Type*} [AddCommGroup M] [Module R M]
    [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule dB dM)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN'' : N''.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (F : Matrix X X' A) {G : Matrix X' X'' A}
    (hG : TypeDStructure.morphismDifferential N' N'' G = 0) (φ : X → Y → M) (z : X'') (y' : Y) :
    TypeDStructure.typeABoxCompHomotopy N N' N'' (P.boxModule hM) F G φ z y' =
      continuationMap R M (P.boxCompHomotopy N N' N'' F G) (fun p => φ p.2 p.1) (y', z) := by
  -- With unit idempotents we can use the cone of any cycle, keeping both homotopies unchanged.
  have hmem := TypeDStructure.mem_morphisms_withUnitIdem N' N'' G
  rw [← TypeDStructure.morphismDifferential_withUnitIdem] at hG
  have hC : (TypeDStructure.cone _ _ G hmem hG).IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0 :=
    (and_or_right.mpr ⟨hN', hN''⟩).imp_left fun h =>
      TypeDStructure.isBounded_cone_withUnitIdem h.1 h.2 hG
  rw [← TypeDStructure.typeABoxCompHomotopy_withUnitIdem, ← P.boxCompHomotopy_withUnitIdem,
    TypeDStructure.typeABoxCompHomotopy_apply_eq_typeABoxMap _ _ F hmem hG,
    P.typeABoxMap_boxModule_apply _ _ hM (by rwa [TypeDStructure.isBounded_withUnitIdem_iff]) hC]
  rw [continuationMap_apply (R := R) (M := M)
    (P.boxMorphism N.withUnitIdem (TypeDStructure.cone _ _ G hmem hG) (Matrix.fromCols F 0)),
    continuationMap_apply (R := R) (M := M) (P.boxCompHomotopy _ _ _ F G)]
  simp only [P.boxCompHomotopy_eq_boxMorphism _ F hmem hG]

/-- **`P ⊠ –` respects composites of cycles up to homotopy.** Over a ring of characteristic two, let
each of `N`, `N'` and `N''` be bounded or the operations of `P` vanish from some arity on, and let
`F` from `N` to `N'` and `G` from `N'` to `N''` be cycles of the morphism differential. Then the
composite `(P ⊠ F) * (P ⊠ G)` and `P ⊠ (F * G)` are homotopic, with homotopy `P ⊠ (F, G)`:
`∂(P ⊠ (F, G)) = (P ⊠ F) * (P ⊠ G) + P ⊠ (F * G)`. This is the identity
`T_G ∘ T_F + T_{F G} = ∂'' ∘ K + K ∘ ∂` for the type `A` module `B ⊠ P`, read on the generators
`1 ⊗ p` through associativity for `F`, `G`, `F * G` and `fromCols F 0`. -/
theorem morphismDifferential_boxCompHomotopy (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN'' : N''.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    {F : Matrix X X' A} {G : Matrix X' X'' A} (hF : TypeDStructure.morphismDifferential N N' F = 0)
    (hG : TypeDStructure.morphismDifferential N' N'' G = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hN) (P.boxTypeD N'' hdB hN'')
        (P.boxCompHomotopy N N' N'' F G) =
      P.boxMorphism N N' F * P.boxMorphism N' N'' G + P.boxMorphism N N'' (F * G) := by
  classical
  have hB := hdB.isUngradedDGRightModule
  have htypeA (φ : X → Y → B) :
      TypeDStructure.typeABoxMap N' N'' (P.boxModule hB) G
          (TypeDStructure.typeABoxMap N N' (P.boxModule hB) F φ) +
        TypeDStructure.typeABoxMap N N'' (P.boxModule hB) (F * G) φ =
      N''.typeABoxDifferential (P.boxModule hB)
          (TypeDStructure.typeABoxCompHomotopy N N' N'' (P.boxModule hB) F G φ) +
        TypeDStructure.typeABoxCompHomotopy N N' N'' (P.boxModule hB) F G
          (N.typeABoxDifferential (P.boxModule hB) φ) := by
    rcases and_or_right.mpr ⟨hN, and_or_right.mpr ⟨hN', hN''⟩⟩ with ⟨hN, hN', hN''⟩ | hP
    · exact TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_isBounded _ hN hN' hN''
        hF hG φ
    · obtain ⟨K, hK⟩ := P.exists_forall_ge_boxModule_act_eq_zero hB hP
      exact TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero N N' N'' _ hK
        hF hG φ
  ext p q
  -- The generator `1 ⊗ p` of `B ⊠ (P ⊠ N)`, as a row vector of `B ⊠ P` over `N`.
  set e : X → Y → B := fun x y => Pi.single (M := fun _ : Y × X => B) p 1 (y, x)
  -- The maps induced by `F` and `F * G` send `e` to the rows of `P ⊠ F` and `P ⊠ (F * G)` at `p`.
  have hmapF : TypeDStructure.typeABoxMap N N' (P.boxModule hB) F e =
      fun z y' => P.boxMorphism N N' F p (y', z) :=
    P.typeABoxMap_boxModule_single N N' hdB hN hN' F p
  have hmapFG : TypeDStructure.typeABoxMap N N'' (P.boxModule hB) (F * G) e =
      fun z y' => P.boxMorphism N N'' (F * G) p (y', z) :=
    P.typeABoxMap_boxModule_single N N'' hdB hN hN'' (F * G) p
  have hKe : TypeDStructure.typeABoxCompHomotopy N N' N'' (P.boxModule hB) F G e =
      fun z y' => P.boxCompHomotopy N N' N'' F G p (y', z) := by
    funext z y'
    rw [P.typeABoxCompHomotopy_boxModule_apply N N' N'' hB hN hN' hN'' F hG]
    simp only [e, Prod.mk.eta]
    rw [continuationMap_single_apply (R := R) (M := B) (P.boxCompHomotopy N N' N'' F G),
      op_smul_eq_mul, one_mul]
  -- The box tensor differential sends `e` to the row of `P ⊠ N` at `p`.
  have hrow : N.typeABoxDifferential (P.boxModule hB) e = fun x y => P.boxCoeff N p (y, x) :=
    P.typeABoxDifferential_boxModule_single N hdB hN p
  have h₀ := congrFun (congrFun (htypeA e) q.2) q.1
  rw [hmapF, hmapFG, hKe, hrow, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    P.typeABoxMap_boxModule_apply N' N'' hB hN' hN'',
    P.typeABoxDifferential_boxModule_apply N'' hB hN'',
    P.typeABoxCompHomotopy_boxModule_apply N N' N'' hB hN hN' hN'' F hG,
    continuationMap_apply (R := R) (M := B) (P.boxCompHomotopy N N' N'' F G),
    continuationMap_apply (R := R) (M := B) (P.boxMorphism N' N'' G),
    continuationMap_apply (R := R) (M := B) (P.boxCoeff N'')] at h₀
  simp only [Prod.mk.eta, op_smul_eq_mul] at h₀
  rw [TypeDStructure.morphismDifferential_apply, boxTypeD_coeff, boxTypeD_coeff]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
  rw [h₀]

end Composite

end TypeDAStructure

end TauCeti
