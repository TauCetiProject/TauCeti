/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Hom
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Matrix.Mul
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LinearAlgebra.Multilinear.CompSplit
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# Composites of homomorphisms of type `DA` bimodules and homotopy invariance of `P ⊠ N` in `P`

For type `DA` bimodules `P = ^B P_A`, `P'` and `P''` (`TauCeti.TypeDAStructure`) with generators
`Y`, `Y'` and `Y''`, a homomorphism `f : P → P'` (`TauCeti.TypeDAHom`) has coefficient matrices
`fₙ(a₁, …, aₙ)` from `Y` to `Y'`, standing for the maps `f¹_{n+1} : P ⊗ A^{⊗ n} → B ⊗ P'`. This file
composes such homomorphisms, shows that the box tensor product with a type `D` structure `N` over
`A` (`f ↦ f ⊠ N`, `TauCeti.TypeDAHom.boxMorphism`) sends composites to products on the nose, and
deduces that `P ⊠ N` (`TauCeti.TypeDAStructure.boxTypeD`), and its restriction `P ⊠_I N` over the
idempotents (`TauCeti.TypeDAStructure.boxTensorTypeD`), are invariant under homotopy equivalences
of `P`. Over a ring of characteristic two no signs appear.

* **The morphism `M ⊠ f` of type `A` modules.** For a differential right `B`-module `(M, dM)`, a
  homomorphism `f` induces the morphism of `A∞` modules `M ⊠ f` from `M ⊠ P` to `M ⊠ P'`
  (`TauCeti.TypeDAHom.boxModuleHom`, between the modules `TauCeti.TypeDAStructure.boxModule`), with
  components `(M ⊠ f)_{n+1}(ψ, a) = ψ ⬝ fₙ(a)` on row vectors `ψ : Y → M`. Its relation of length
  `n` is the differential of morphisms of `f` multiplied on the left by `ψ`: the two terms
  `dM ψ ⬝ fₙ(a)`, from `m₁` acting before and after `f`, cancel, and the Leibniz rule turns
  `dM (ψ ⬝ fₙ(a))` into `ψ ⬝ dB fₙ(a)`.
* **Composites.** The composite `g ∘ f` (`TauCeti.TypeDAHom.comp`) has coefficient matrices
  `(g ∘ f)ₙ(a₁, …, aₙ) = ∑_{i + j = n} fᵢ(a₁, …, aᵢ) * gⱼ(aᵢ₊₁, …, aₙ)`, the matrix form of
  `(g ∘ f)¹ = (μ₂ ⊗ 1) ∘ (1 ⊗ g¹) ∘ (f¹ ⊗ 1) ∘ (1 ⊗ Δ)`, where `Δ` splits the algebra inputs. Its
  relations are not expanded by hand. Instead `M ⊠ (g ∘ f)` has the components of the composite
  `(M ⊠ g) ∘ (M ⊠ f)` of morphisms of `A∞` modules (`TauCeti.TypeDAHom.boxModuleHom_comp`, with
  `TauCeti.UngradedAInfinityRightModuleHom.comp`), whose relations hold. For `M = B`, the value of
  `B ⊠ φ` on the unit row `1 ⊗ y` is the row of `φₙ(a)` at `y`, so the relations of
  `(B ⊠ g) ∘ (B ⊠ f)` on the unit rows are those of `g ∘ f`. For the same reason a homomorphism
  is determined by `B ⊠ f`, and composition is associative (`TauCeti.TypeDAHom.comp_assoc`)
  because composition of morphisms of `A∞` modules is. The identity homomorphisms are units
  (`TauCeti.TypeDAHom.comp_id`, `TauCeti.TypeDAHom.id_comp`), since only their length-zero
  coefficients, the idempotents, contribute.
* **Associativity.** The map of box tensor products with `N` induced by `M ⊠ f`
  (`TauCeti.TypeDStructure.typeABoxMapOfHom`) is the action of `f ⊠ N` on the box tensor products
  of `M` with `P ⊠ N` and `P' ⊠ N`: `(M ⊠ f) ⊠ N = M ⊠ (f ⊠ N)` on row vectors
  (`TauCeti.TypeDAHom.typeABoxMapOfHom_boxModuleHom_apply`), the counterpart for homomorphisms of
  `TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_apply`.
* **Composites on box tensor products.** `(g ∘ f) ⊠ N = (f ⊠ N) * (g ⊠ N)`
  (`TauCeti.TypeDAHom.boxMorphism_comp`). In the matrix convention of morphisms of type `D`
  structures this product is `f ⊠ N` followed by `g ⊠ N`. A path of length `i + j` along `N` is a
  path of length `i`, seen by `fᵢ`, followed by one of length `j`, seen by `gⱼ`, so the term of
  length `n` of `(g ∘ f) ⊠ N` is the sum over `i + j = n` of the products of the terms of lengths
  `i` and `j`. Unlike composites in the type `D` argument
  (`TauCeti.LowDimTopology.Bordered.TypeDA.Composition`), no homotopy is needed, and only `f` and
  `g`, not the bimodules, need to be bounded.
* **Homotopy invariance.** If `H` is a homotopy between `g ∘ f` and the identity of `P`, then
  `H ⊠ N` is a homotopy between `(f ⊠ N) * (g ⊠ N)` and the identity of `P ⊠ N`
  (`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxMorphism_eq_mul_add_idMorphism`),
  by the action of `– ⊠ N` on homotopies (`TauCeti.TypeDAHom.Homotopy.boxMorphism`) and on the
  identity (`TauCeti.TypeDAHom.boxMorphism_id`). Applied with `P` and `P'` in both orders, a
  homotopy equivalence from `P` to `P'` induces one from `P ⊠ N` to `P' ⊠ N`.
* **Over the idempotents.** The box tensor product `P ⊠_I N` over the idempotents
  (`TauCeti.TypeDAStructure.boxTensorTypeD`) is the restriction of `P ⊠ N` to the generators
  `(y, x)` with `idemA y = idem x`, for a bimodule compatible with right idempotents `idemA`. When
  the coefficients of a homomorphism `f` are compatible with right idempotents
  (`TauCeti.IsRightIdemCompatibleFamily`), `f ⊠ N` never leads from such a generator to one with
  mismatched idempotents (`TauCeti.boxMatrix_eq_zero_of_isRightIdemCompatibleFamily`). So `f ⊠ N`
  restricts to a homomorphism `f ⊠_I N` from `P ⊠_I N` to `P' ⊠_I N`
  (`TauCeti.TypeDAHom.boxTensorMorphism`), restriction commutes with the differential of morphisms
  (`TauCeti.TypeDStructure.morphismDifferential_submatrix`), composites still go to products
  (`TauCeti.TypeDAHom.boxTensorMorphism_comp`), and the identity goes to the identity. For a
  compatible homotopy `H` between `g ∘ f` and the identity, restricting
  `∂(H ⊠ N) = (f ⊠ N) * (g ⊠ N) + id` gives `∂(H ⊠_I N) = (f ⊠_I N) * (g ⊠_I N) + id`
  (`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorMorphism_eq_mul_add_idMorphism`): a
  homotopy equivalence from `P` to `P'` whose maps and homotopies are compatible with right
  idempotents induces one from `P ⊠_I N` to `P' ⊠_I N`. The identity homomorphism is compatible
  (`TauCeti.TypeDAHom.isRightIdemCompatibleFamily_id`), and so are composites of compatible
  homomorphisms (`TauCeti.TypeDAHom.isRightIdemCompatibleFamily_comp`), so such equivalences
  compose.

As for `P ⊠ N`, the statements about box tensor products hold when `N` is bounded or the
coefficients of the bimodules and homomorphisms involved vanish from some arity on.

## Main definitions

* `TauCeti.TypeDAHom.boxModuleHom`: the morphism `M ⊠ f` of type `A` modules.
* `TauCeti.TypeDAHom.comp`: the composite of homomorphisms of type `DA` bimodules.
* `TauCeti.TypeDAHom.boxTensorMorphism` and `TauCeti.TypeDAHom.Homotopy.boxTensorMorphism`: the
  morphisms `f ⊠_I N` and `H ⊠_I N` of box tensor products over the idempotents.

## Main results

* `TauCeti.TypeDAHom.boxModuleHom_comp`: `M ⊠ (g ∘ f) = (M ⊠ g) ∘ (M ⊠ f)`.
* `TauCeti.TypeDAHom.comp_assoc`, `TauCeti.TypeDAHom.comp_id` and `TauCeti.TypeDAHom.id_comp`:
  composition is associative and unital.
* `TauCeti.TypeDAHom.add_comp`, `TauCeti.TypeDAHom.comp_add`, `TauCeti.TypeDAHom.zero_comp` and
  `TauCeti.TypeDAHom.comp_zero`: composition is additive in each argument.
* `TauCeti.TypeDAHom.typeABoxMapOfHom_boxModuleHom_apply`: `(M ⊠ f) ⊠ N = M ⊠ (f ⊠ N)`.
* `TauCeti.TypeDAHom.boxMorphism_comp`: `(g ∘ f) ⊠ N = (f ⊠ N) * (g ⊠ N)`.
* `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxMorphism_eq_mul_add_idMorphism`:
  `∂(H ⊠ N) = (f ⊠ N) * (g ⊠ N) + id` for a homotopy `H` between `g ∘ f` and the identity.
* `TauCeti.TypeDAHom.morphismDifferential_boxTensorMorphism_eq_zero` and
  `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorMorphism_eq_add`: compatible
  homomorphisms and homotopies induce homomorphisms and homotopies over the idempotents.
* `TauCeti.TypeDAHom.isRightIdemCompatibleFamily_id` and
  `TauCeti.TypeDAHom.isRightIdemCompatibleFamily_comp`: the identity and composites of compatible
  homomorphisms are compatible with right idempotents.
* `TauCeti.TypeDAHom.boxTensorMorphism_comp` and `TauCeti.TypeDAHom.boxTensorMorphism_id`:
  `(g ∘ f) ⊠_I N = (f ⊠_I N) * (g ⊠_I N)` and `id ⊠_I N = id`.
* `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorMorphism_eq_mul_add_idMorphism`:
  `∂(H ⊠_I N) = (f ⊠_I N) * (g ⊠_I N) + id`, homotopy invariance of `P ⊠_I N` in `P`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (type `DA` bimodules, their morphisms and composition, and box tensor products).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y Y' Y'' : Type*} [Fintype Y]
  [Fintype Y'] [Fintype Y'']

namespace TypeDAStructure

/-! ### The morphism of type `A` modules of a family of coefficient matrices -/

section BoxModule

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M]

/-- The components on row vectors `ψ ↦ ψ ⬝ φₙ(a)` of a family `φ` of coefficient matrices. -/
private noncomputable def rowFamily
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y' → M) :=
  (continuationMapₗ R M Y Y').compMultilinearMap (φ n)

omit [Fintype Y'] in
private theorem rowFamily_apply
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ)
    (a : Fin n → A) (ψ : Y → M) :
    rowFamily (M := M) φ n a ψ = continuationMap R M (φ n a) ψ := by
  rw [rowFamily, LinearMap.compMultilinearMap_apply, continuationMapₗ_apply]

variable [CharP R 2] (P : TypeDAStructure dA dB ιB Y) (P' : TypeDAStructure dA dB ιB Y')

/-- **The relation of the row-vector components of a family.** For a family `φ` of coefficient
matrices from `P` to `P'`, the terms of the relation of a morphism of `A∞` modules from `M ⊠ P` to
`M ⊠ P'` with components `ψ ↦ ψ ⬝ φₙ(a)` sum to `ψ ⬝ ∂φₙ(a)`, for the differential of morphisms
`∂φ` of type `DA` bimodules. The two terms `dM ψ ⬝ φₙ(a)`, from `m₁` acting before and after
`φ`, cancel in characteristic two, and the Leibniz rule turns `dM (ψ ⬝ φₙ(a))` into the term
`ψ ⬝ dB φₙ(a)`. -/
private theorem stasheff_rowFamily {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule dB dM)
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ)
    (a : Fin n → A) (ψ : Y → M) :
    ∑ k : Fin (n + 1), rowFamily φ (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        ((P.boxModule hM).act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) ψ) +
      ∑ k : Fin (n + 1), (P'.boxModule hM).act (n - k)
        (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (rowFamily φ k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) ψ) +
      ungradedStasheffDiff (rowFamily (M := M) φ) dA n a ψ +
        ungradedStasheffMul (rowFamily (M := M) φ) n a ψ =
    continuationMap R M (P.morphismDifferential P' φ n a) ψ := by
  -- The composite of an operation of `M ⊠ P` followed by `φ`, split into its two parts.
  have h₁ (k : ℕ) (b : Fin k → A) (c : Fin (n - k) → A) :
      rowFamily φ (n - k) c ((P.boxModule hM).act k b ψ) =
        continuationMap R M (φ (n - k) c) (if k = 0 then fun y => dM (ψ y) else 0) +
          continuationMap R M (P.coeff k b * φ (n - k) c) ψ := by
    rw [rowFamily_apply, boxModule_act_apply, map_add, continuationMap_matMul,
      LinearMap.comp_apply]
  -- The composite of `φ` followed by an operation of `M ⊠ P'`, split into its two parts.
  have h₂ (k : ℕ) (b : Fin k → A) (c : Fin (n - k) → A) :
      (P'.boxModule hM).act (n - k) c (rowFamily φ k b ψ) =
        (if n - k = 0 then fun y => dM (continuationMap R M (φ k b) ψ y) else 0) +
          continuationMap R M (φ k b * P'.coeff (n - k) c) ψ := by
    rw [boxModule_act_apply, rowFamily_apply, continuationMap_matMul, LinearMap.comp_apply]
  -- Only the first composite has `m₁` inside.
  have hfirst : ∑ k : Fin (n + 1),
      continuationMap R M (φ (n - k) fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (if (k : ℕ) = 0 then fun y => dM (ψ y) else 0) =
      continuationMap R M (φ n a) (fun y => dM (ψ y)) := by
    rw [sum_eq_single 0 (fun k _ hk => by
      rw [ite_eq_right (Fin.val_ne_zero_iff.mpr hk), map_zero]) (by simp),
      ite_eq_left (Fin.val_zero _), multilinearFamily_congr φ (n := n) (by simp)]
    exact fun l => congrArg a (Fin.ext (by rw [Fin.val_cast]; simp))
  -- Only the last composite has `m₁` outside, where the Leibniz rule applies.
  have hlast : ∑ k : Fin (n + 1), (if n - (k : ℕ) = 0 then fun y => dM (continuationMap R M
        (φ k fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) ψ y) else 0) =
      continuationMap R M (φ n a) (fun y => dM (ψ y)) +
        continuationMap R M ((φ n a).map dB) ψ := by
    rw [sum_eq_single (Fin.last n) (fun k _ hk => ite_eq_right (by
      have := Fin.val_lt_last hk; omega)) (by simp), ite_eq_left (by simp)]
    have hφ : φ (Fin.last n : ℕ) (fun l => a ⟨l, by have := l.isLt; omega⟩) = φ n a :=
      multilinearFamily_congr φ (Fin.val_last n) fun l => congrArg a (Fin.ext (by simp))
    funext y
    rw [hφ, hM.map_continuationMap, Pi.add_apply]
  have hdiff : ungradedStasheffDiff (rowFamily (M := M) φ) dA n a ψ =
      continuationMap R M (ungradedStasheffDiff φ dA n a : Matrix Y Y' B) ψ := by
    rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_def, continuationMap_sum,
      LinearMap.sum_apply]
    simp only [rowFamily_apply]
  have hmul : ungradedStasheffMul (rowFamily (M := M) φ) n a ψ =
      continuationMap R M (ungradedStasheffMul φ n a : Matrix Y Y' B) ψ := by
    cases n with
    | zero => simp
    | succ n =>
      rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ, continuationMap_sum,
        LinearMap.sum_apply]
      simp only [rowFamily_apply]
  simp only [h₁, h₂, sum_add_distrib]
  rw [hfirst, hlast, hdiff, hmul, morphismDifferential_def]
  simp only [continuationMap_add, continuationMap_sum, LinearMap.add_apply, LinearMap.sum_apply,
    sum_add_distrib]
  linear_combination (norm := abel)
    add_self_eq_zero_of_charTwo R (continuationMap R M (φ n a) (fun y => dM (ψ y)))

end BoxModule

end TypeDAStructure

namespace TypeDAHom

variable {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}
  {P'' : TypeDAStructure dA dB ιB Y''}

/-! ### The morphism `M ⊠ f` of type `A` modules -/

section BoxModuleHom

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M] [CharP R 2] {dM : M →ₗ[R] M}

/-- The **morphism `M ⊠ f` of type `A` modules induced by a homomorphism `f : P → P'` of type `DA`
bimodules**, for a differential right `B`-module `(M, dM)`: the morphism of `A∞` modules from
`M ⊠ P` to `M ⊠ P'` (`TauCeti.TypeDAStructure.boxModule`) with components
`(M ⊠ f)_{n+1}(ψ, a₁, …, aₙ) = ψ ⬝ fₙ(a₁, …, aₙ)` on row vectors `ψ : Y → M`. Its relations are
those of `f` multiplied on the left by `ψ`. -/
noncomputable def boxModuleHom (f : TypeDAHom P P') (hM : IsUngradedDGRightModule dB dM) :
    UngradedAInfinityRightModuleHom (P.boxModule hM) (P'.boxModule hM) where
  map := TypeDAStructure.rowFamily f.coeff
  stasheff n a ψ := by
    rw [P.stasheff_rowFamily P' hM, f.morphismDifferential_eq_zero, continuationMap_zero,
      LinearMap.zero_apply]

/-- The components of `M ⊠ f`: `(M ⊠ f)_{n+1}(ψ, a) = ψ ⬝ fₙ(a)`. -/
@[simp]
theorem boxModuleHom_map_apply (f : TypeDAHom P P') (hM : IsUngradedDGRightModule dB dM) (n : ℕ)
    (a : Fin n → A) (ψ : Y → M) :
    (f.boxModuleHom hM).map n a ψ = continuationMap R M (f.coeff n a) ψ :=
  TypeDAStructure.rowFamily_apply f.coeff n a ψ

/-- The component `(M ⊠ f)_{n+1}` vanishes when the coefficients `fₙ` do. -/
theorem boxModuleHom_map_eq_zero (f : TypeDAHom P P') (hM : IsUngradedDGRightModule dB dM)
    {n : ℕ} (hf : f.coeff n = 0) : (f.boxModuleHom hM).map n = 0 :=
  MultilinearMap.ext fun a => LinearMap.ext fun ψ => by simp [hf]

/-- `M ⊠ –` is additive: `M ⊠ (f + g) = M ⊠ f + M ⊠ g`. -/
@[simp]
theorem boxModuleHom_add (f g : TypeDAHom P P') (hM : IsUngradedDGRightModule dB dM) :
    (f + g).boxModuleHom hM = f.boxModuleHom hM + g.boxModuleHom hM := by
  ext n a ψ
  simp [continuationMap_add]

/-- The components of `M ⊠ 0` vanish. -/
@[simp]
theorem boxModuleHom_zero_map (hM : IsUngradedDGRightModule dB dM) (n : ℕ) :
    ((0 : TypeDAHom P P').boxModuleHom hM).map n = 0 :=
  boxModuleHom_map_eq_zero 0 hM (zero_coeff n)

end BoxModuleHom

/-! ### Composites -/

section Comp

/-- The coefficient matrices of a composite: `∑_{i + j = n} fᵢ(a₁, …, aᵢ) * gⱼ(aᵢ₊₁, …, aₙ)`. -/
private noncomputable def compCoeff
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y' Y'' B))
    (f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y'' B) :=
  ∑ k : Fin (n + 1), (f k).mulSplit (g (n - k)) (by omega)

omit [Fintype Y] [Fintype Y''] in
private theorem compCoeff_apply
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y' Y'' B))
    (f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ)
    (a : Fin n → A) :
    compCoeff g f n a = ∑ k : Fin (n + 1), f k (fun l => a ⟨l, by have := l.isLt; omega⟩) *
      g (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩) := by
  simp only [compCoeff, sum_apply, MultilinearMap.mulSplit_apply]

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M] [CharP R 2] {dM : M →ₗ[R] M}

/-- The components of the composite `(M ⊠ g) ∘ (M ⊠ f)` are the row-vector components of the
composite coefficient family. -/
private theorem comp_boxModuleHom_map (g : TypeDAHom P' P'') (f : TypeDAHom P P')
    (hM : IsUngradedDGRightModule dB dM) :
    ((g.boxModuleHom hM).comp (f.boxModuleHom hM)).map =
      TypeDAStructure.rowFamily (compCoeff g.coeff f.coeff) := by
  funext n
  refine MultilinearMap.ext fun a => LinearMap.ext fun ψ => ?_
  rw [UngradedAInfinityRightModuleHom.comp_map_apply, TypeDAStructure.rowFamily_apply,
    compCoeff_apply, continuationMap_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [boxModuleHom_map_apply, boxModuleHom_map_apply, continuationMap_matMul, LinearMap.comp_apply]

/-- The differential of morphisms of the composite coefficient family vanishes: it is the relation
of the composite `(B ⊠ g) ∘ (B ⊠ f)` of morphisms of `A∞` modules, read on the unit rows. -/
private theorem morphismDifferential_compCoeff (hdB : IsUngradedDGAlgebra dB)
    (g : TypeDAHom P' P'') (f : TypeDAHom P P') (n : ℕ) (a : Fin n → A) :
    P.morphismDifferential P'' (compCoeff g.coeff f.coeff) n a = 0 := by
  classical
  have hB := hdB.isUngradedDGRightModule
  ext y y''
  have h := ((g.boxModuleHom hB).comp (f.boxModuleHom hB)).stasheff n a (Pi.single y 1)
  rw [comp_boxModuleHom_map, P.stasheff_rowFamily P'' hB] at h
  -- The entry of `ψ ⬝ ∂φ` at the unit row `ψ = 1 ⊗ y` is the entry of `∂φ` from `y`.
  have hy : op (P.morphismDifferential P'' (compCoeff g.coeff f.coeff) n a y y'') • (1 : B) = 0 :=
    (continuationMap_single_apply (R := R) (M := B) _ y 1 y'').symm.trans (congrFun h y'')
  rwa [op_smul_eq_mul, one_mul] at hy

/-- The **composite** `g ∘ f` of homomorphisms `f : P → P'` and `g : P' → P''` of type `DA`
bimodules, when `dB` is a differential, over a ring of characteristic two. Its coefficient
matrices are `(g ∘ f)ₙ(a₁, …, aₙ) = ∑_{i + j = n} fᵢ(a₁, …, aᵢ) * gⱼ(aᵢ₊₁, …, aₙ)`
(`TauCeti.TypeDAHom.comp_coeff_apply`), the matrix form of
`(g ∘ f)¹ = (μ₂ ⊗ 1) ∘ (1 ⊗ g¹) ∘ (f¹ ⊗ 1) ∘ (1 ⊗ Δ)`, where `Δ` splits the algebra inputs. For
every differential right `B`-module `M`, `M ⊠ (g ∘ f)` is the composite `(M ⊠ g) ∘ (M ⊠ f)` of
morphisms of type `A` modules (`TauCeti.TypeDAHom.boxModuleHom_comp`). -/
noncomputable def comp (g : TypeDAHom P' P'') (f : TypeDAHom P P')
    (hdB : IsUngradedDGAlgebra dB) : TypeDAHom P P'' where
  coeff := compCoeff g.coeff f.coeff
  idem_mul_coeff n a y y'' := by
    simp only [compCoeff_apply, Matrix.sum_apply, Matrix.mul_apply, mul_sum, ← mul_assoc,
      f.idem_mul_coeff]
  coeff_mul_idem n a y y'' := by
    simp only [compCoeff_apply, Matrix.sum_apply, Matrix.mul_apply, sum_mul, mul_assoc,
      g.coeff_mul_idem]
  morphismDifferential_eq_zero := morphismDifferential_compCoeff hdB g f

private theorem comp_coeff (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'')
    (f : TypeDAHom P P') : (g.comp f hdB).coeff = compCoeff g.coeff f.coeff :=
  (rfl)

/-- The coefficient matrices of a composite:
`(g ∘ f)ₙ(a₁, …, aₙ) = ∑_{i + j = n} fᵢ(a₁, …, aᵢ) * gⱼ(aᵢ₊₁, …, aₙ)`. -/
theorem comp_coeff_apply (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'')
    (f : TypeDAHom P P') (n : ℕ) (a : Fin n → A) :
    (g.comp f hdB).coeff n a = ∑ k : Fin (n + 1),
      f.coeff k (fun l => a ⟨l, by have := l.isLt; omega⟩) *
        g.coeff (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩) := by
  rw [comp_coeff, compCoeff_apply]

/-- If the coefficients of `f` vanish from arity `K` on and those of `g` from arity `K'` on, the
coefficients of `g ∘ f` vanish from arity `K + K'` on. -/
theorem comp_coeff_eq_zero (hdB : IsUngradedDGAlgebra dB) {g : TypeDAHom P' P''}
    {f : TypeDAHom P P'} {K K' : ℕ} (hf : ∀ n, K ≤ n → f.coeff n = 0)
    (hg : ∀ n, K' ≤ n → g.coeff n = 0) {n : ℕ} (hn : K + K' ≤ n) : (g.comp f hdB).coeff n = 0 := by
  refine MultilinearMap.ext fun a => ?_
  rw [comp_coeff_apply, zero_apply]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : K ≤ (k : ℕ)
  · rw [hf k hk, zero_apply, Matrix.zero_mul]
  · rw [hg (n - k) (by omega), zero_apply, Matrix.mul_zero]

/-- **`M ⊠ –` respects composites**: `M ⊠ (g ∘ f) = (M ⊠ g) ∘ (M ⊠ f)` as morphisms of `A∞`
modules from `M ⊠ P` to `M ⊠ P''`. -/
theorem boxModuleHom_comp (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'')
    (f : TypeDAHom P P') (hM : IsUngradedDGRightModule dB dM) :
    (g.comp f hdB).boxModuleHom hM = (g.boxModuleHom hM).comp (f.boxModuleHom hM) :=
  UngradedAInfinityRightModuleHom.ext (comp_boxModuleHom_map g f hM).symm

/-- A homomorphism of type `DA` bimodules is determined by its morphism `B ⊠ f` of type `A`
modules: the coefficients of `f` from `y` are the values of `B ⊠ f` on the unit row at `y`. -/
private theorem eq_of_boxModuleHom_eq (hdB : IsUngradedDGAlgebra dB) {f₁ f₂ : TypeDAHom P P'}
    (h : f₁.boxModuleHom hdB.isUngradedDGRightModule =
      f₂.boxModuleHom hdB.isUngradedDGRightModule) : f₁ = f₂ := by
  classical
  ext n a y y'
  have hy := congrFun (congrArg (fun F => F.map n a (Pi.single y 1)) h) y'
  simp only [boxModuleHom_map_apply] at hy
  have h₁ := continuationMap_single_apply (R := R) (M := B) (f₁.coeff n a) y 1 y'
  have h₂ := continuationMap_single_apply (R := R) (M := B) (f₂.coeff n a) y 1 y'
  rw [op_smul_eq_mul, one_mul] at h₁ h₂
  exact h₁.symm.trans (hy.trans h₂)

/-- **Composition of homomorphisms of type `DA` bimodules is associative.** -/
@[simp]
theorem comp_assoc (hdB : IsUngradedDGAlgebra dB) {Y''' : Type*} [Fintype Y''']
    {P''' : TypeDAStructure dA dB ιB Y'''} (h : TypeDAHom P'' P''') (g : TypeDAHom P' P'')
    (f : TypeDAHom P P') : (h.comp g hdB).comp f hdB = h.comp (g.comp f hdB) hdB :=
  eq_of_boxModuleHom_eq hdB (by
    simp only [boxModuleHom_comp, UngradedAInfinityRightModuleHom.comp_assoc])

/-- Composition distributes over the sum of the homomorphisms composed after. -/
@[simp]
theorem add_comp (hdB : IsUngradedDGAlgebra dB) (g₁ g₂ : TypeDAHom P' P'') (f : TypeDAHom P P') :
    (g₁ + g₂).comp f hdB = g₁.comp f hdB + g₂.comp f hdB :=
  eq_of_boxModuleHom_eq hdB (by
    simp only [boxModuleHom_comp, boxModuleHom_add, UngradedAInfinityRightModuleHom.add_comp])

/-- Composition distributes over the sum of the homomorphisms composed first. -/
@[simp]
theorem comp_add (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'') (f₁ f₂ : TypeDAHom P P') :
    g.comp (f₁ + f₂) hdB = g.comp f₁ hdB + g.comp f₂ hdB :=
  eq_of_boxModuleHom_eq hdB (by
    simp only [boxModuleHom_comp, boxModuleHom_add, UngradedAInfinityRightModuleHom.comp_add])

/-- Composing after the zero homomorphism gives zero. -/
@[simp]
theorem zero_comp (hdB : IsUngradedDGAlgebra dB) (f : TypeDAHom P P') :
    (0 : TypeDAHom P' P'').comp f hdB = 0 := by
  ext n a y y''
  simp [comp_coeff_apply]

/-- Composing before the zero homomorphism gives zero. -/
@[simp]
theorem comp_zero (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'') :
    g.comp (0 : TypeDAHom P P') hdB = 0 := by
  ext n a y y''
  simp [comp_coeff_apply]

section Identity

variable (hι : ∀ s, IsIdempotentElem (ιB s))
  (hdι : ∀ s, dB (ιB s) = 0)

/-- **The identity is a unit on the right**: `f ∘ id = f`. Only the length-zero coefficient of the
identity contributes, and it acts by the idempotents of the generators of `P`. -/
@[simp]
theorem comp_id [DecidableEq Y] (hdB : IsUngradedDGAlgebra dB) (f : TypeDAHom P P') :
    f.comp (id P hι hdι) hdB = f := by
  ext n a y y'
  rw [comp_coeff_apply, sum_eq_single 0 (fun k _ hk => by
    rw [id_coeff_eq_zero P hι hdι (Fin.val_ne_zero_iff.mpr hk), zero_apply, Matrix.zero_mul])
    (by simp)]
  have hf : f.coeff (n - ((0 : Fin (n + 1)) : ℕ))
      (fun l => a ⟨((0 : Fin (n + 1)) : ℕ) + l, by have := l.isLt; omega⟩) = f.coeff n a :=
    multilinearFamily_congr f.coeff (by simp) fun l =>
      congrArg a (Fin.ext (by rw [Fin.val_cast]; simp))
  rw [hf, id_coeff_apply]
  simp [Matrix.diagonal_mul, f.idem_mul_coeff]

/-- **The identity is a unit on the left**: `id ∘ f = f`. Only the length-zero coefficient of the
identity contributes, and it acts by the idempotents of the generators of `P'`. -/
@[simp]
theorem id_comp [DecidableEq Y'] (hdB : IsUngradedDGAlgebra dB) (f : TypeDAHom P P') :
    (id P' hι hdι).comp f hdB = f := by
  ext n a y y'
  rw [comp_coeff_apply, sum_eq_single (Fin.last n) (fun k _ hk => by
    rw [id_coeff_eq_zero P' hι hdι (by have := Fin.val_lt_last hk; omega), zero_apply,
      Matrix.mul_zero]) (by simp)]
  have hf : f.coeff (Fin.last n : ℕ) (fun l => a ⟨l, by have := l.isLt; omega⟩) = f.coeff n a :=
    multilinearFamily_congr f.coeff (Fin.val_last n) fun l => congrArg a (Fin.ext (by simp))
  rw [hf, id_coeff_apply]
  simp [Matrix.mul_diagonal, f.coeff_mul_idem]

end Identity

end Comp

/-! ### Composites on box tensor products -/

section Box

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X) [CharP R 2]

/-- Under either boundedness hypothesis, a single length `K` bounds the nonzero operations of the
matrix module of the mapping cone of `M ⊠ f` along the coefficients of `N` and the nonzero terms of
the coefficients of `f ⊠ N`. -/
private theorem exists_bound {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M]
    [SMulCommClass R Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule dB dM) (f : TypeDAHom P P')
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    ∃ K, (∀ n, K ≤ n → ((f.boxModuleHom hM).cone.matrixAct X n fun _ => N.coeff) = 0) ∧
      ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k x x') = 0 := by
  have hN : N.IsBounded → ∃ K,
      (∀ n, K ≤ n → ((f.boxModuleHom hM).cone.matrixAct X n fun _ => N.coeff) = 0) ∧
        ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k x x') = 0 :=
    fun hN => by
      obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
      exact ⟨K, fun n hn => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn)
        fun _ => Or.inl rfl, fun k hk x x' => by rw [hK k hk, map_zero]⟩
  rcases hP with hP | ⟨K₁, h₁⟩
  · exact hN hP
  rcases hP' with hP' | ⟨K₂, h₂⟩
  · exact hN hP'
  rcases hf with hf | ⟨K₃, h₃⟩
  · exact hN hf
  refine ⟨K₁ + K₂ + K₃ + 1, fun n hn => ?_, fun k hk x x' => by
    rw [h₃ k (by omega), map_zero, LinearMap.zero_apply]⟩
  exact N.cone_matrixAct_eq_zero_of_act_eq_zero (K := K₁ + K₂ + K₃ + 1)
    (fun n hn => P.boxModule_act_eq_zero_of_le hM h₁ n (by omega))
    (fun n hn => P'.boxModule_act_eq_zero_of_le hM h₂ n (by omega))
    (fun n hn => f.boxModuleHom_map_eq_zero hM (h₃ n (by omega))) n hn

/-- **Associativity for homomorphisms of type `DA` bimodules, on row vectors.** The map of box
tensor products with `N` induced by the morphism `M ⊠ f` of type `A` modules is the action of
`f ⊠ N` on the box tensor products of `M` with `P ⊠ N` and `P' ⊠ N`: `(M ⊠ f) ⊠ N = M ⊠ (f ⊠ N)`
on a row vector `φ`, standing for `∑ m ⊗ y ⊗ x` with coefficients `φ x y`. -/
theorem typeABoxMapOfHom_boxModuleHom_apply {M : Type*} [AddCommGroup M] [Module R M]
    [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule dB dM) (f : TypeDAHom P P')
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) (φ : X → Y → M) (z : X) (y' : Y') :
    N.typeABoxMapOfHom (f.boxModuleHom hM) φ z y' =
      continuationMap R M (f.boxMorphism N) (fun p => φ p.2 p.1) (y', z) := by
  obtain ⟨K, hK, hKl⟩ := exists_bound N hM f hP hP' hf
  -- The `y'`-component of `ψ ↦ ψ ⬝ F`, as a linear map in the matrix `F`.
  let L (x : X) : Matrix Y Y' B →ₗ[R] M :=
    LinearMap.proj y' ∘ₗ LinearMap.applyₗ (φ x) ∘ₗ continuationMapₗ R M Y Y'
  have hL (x : X) (k : ℕ) (t : PiTensorProduct R fun _ : Fin k => A) :
      PiTensorProduct.lift ((L x).compMultilinearMap (f.coeff k)) t =
        ∑ y, op (PiTensorProduct.lift (f.coeff k) t y y') • φ x y := by
    have hcomp : PiTensorProduct.lift ((L x).compMultilinearMap (f.coeff k)) =
        L x ∘ₗ PiTensorProduct.lift (f.coeff k) :=
      PiTensorProduct.ext (MultilinearMap.ext fun a => by simp)
    simp only [hcomp, L, LinearMap.coe_comp, Function.comp_apply, continuationMapₗ_apply,
      LinearMap.applyₗ_apply_apply, LinearMap.coe_proj, Function.eval]
    exact continuationMap_apply (R := R) (M := M) (PiTensorProduct.lift (f.coeff k) t) _ _
  -- The paths of length `n` ending at `z`, summed by their starting generators.
  have hn (n : ℕ) : (∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
      (f.boxModuleHom hM).map n (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0) y' =
      ∑ x, ∑ y, op (PiTensorProduct.lift (f.coeff n) (N.iteratedCoeff n x z) y y') • φ x y := by
    simp only [← hL]
    rw [N.sum_lift_iteratedCoeff n (fun x => (L x).compMultilinearMap (f.coeff n)) z,
      Finset.sum_apply, sum_filter]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> simp [L]
  rw [N.typeABoxMapOfHom_apply_eq_sum _ hK, Finset.sum_apply, sum_congr rfl fun n _ => hn n,
    continuationMap_apply (R := R) (M := M) (f.boxMorphism N), Fintype.sum_prod_type]
  have hbox (y : Y) (x : X) : f.boxMorphism N (y, x) (y', z) =
      ∑ k ∈ range K, PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k x z) y y' := by
    rw [boxMorphism_eq_boxMatrix, boxMatrix_eq_sum f.coeff N hKl]
  simp only [hbox, op_sum, sum_smul]
  -- Reorder `∑ k, ∑ x, ∑ y` into `∑ y, ∑ x, ∑ k`.
  exact (sum_comm.trans (sum_congr rfl fun x _ => sum_comm)).trans sum_comm

omit [Fintype Y] [Fintype Y''] [CharP R 2] in
/-- **Splitting the iterates of `N`.** Evaluating the product `F(a₁, …, aᵢ) * G(aᵢ₊₁, …, aₙ)` on
the iterate `δⁿ` of `N` from `x` to `x''` sums, over the generators `x'`, the products of `F` on
`δⁱ` from `x` to `x'` and `G` on `δʲ` from `x'` to `x''`: a path of length `n = i + j` is a path of
length `i` followed by one of length `j`. -/
private theorem lift_mulSplit_iteratedCoeff {i j n : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin i => A) (Matrix Y Y' B))
    (G : MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (Matrix Y' Y'' B)) (h : i + j = n)
    (x x'' : X) :
    PiTensorProduct.lift (F.mulSplit G h) (N.iteratedCoeff n x x'') =
      ∑ x', PiTensorProduct.lift F (N.iteratedCoeff i x x') *
        PiTensorProduct.lift G (N.iteratedCoeff j x' x'') := by
  -- Both sides are sums over pairs of paths `r₁` of length `i` and `r₂` of length `j` with
  -- `r₁` ending where `r₂` starts.
  set g : (Fin (i + 1) → X) → (Fin (j + 1) → X) → Matrix Y Y'' B := fun r₁ r₂ =>
    if r₁ 0 = x ∧ r₂ (Fin.last j) = x'' then
      F (fun t => N.coeff (r₁ t.castSucc) (r₁ t.succ)) *
        G (fun t => N.coeff (r₂ t.castSucc) (r₂ t.succ))
    else 0 with hg
  have hL : PiTensorProduct.lift (F.mulSplit G h) (N.iteratedCoeff n x x'') =
      ∑ w : Fin (n + 1) → X, g (fun t => w ⟨t, by have := t.isLt; omega⟩)
        (fun t => w ⟨i + t, by have := t.isLt; omega⟩) := by
    rw [TypeDStructure.lift_iteratedCoeff, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    have h0 : w ⟨((0 : Fin (i + 1)) : ℕ), by omega⟩ = w 0 := congrArg w (Fin.ext rfl)
    have hl : w ⟨i + (Fin.last j : ℕ), by omega⟩ = w (Fin.last n) :=
      congrArg w (Fin.ext (by simp [h]))
    simp only [hg, h0, hl, MultilinearMap.mulSplit_apply]
    -- The coefficients along the two halves of `w` are those along the restricted paths, up to
    -- the values of the indices in `Fin`.
    split_ifs
    · congr 2
    · rfl
  have hR : ∑ x', PiTensorProduct.lift F (N.iteratedCoeff i x x') *
        PiTensorProduct.lift G (N.iteratedCoeff j x' x'') =
      ∑ r₁ : Fin (i + 1) → X, ∑ r₂ : Fin (j + 1) → X,
        if r₁ (Fin.last i) = r₂ 0 then g r₁ r₂ else 0 := by
    simp only [TypeDStructure.lift_iteratedCoeff, sum_filter, Matrix.sum_mul, Matrix.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun r₂ _ => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun r₁ _ => ?_)
    rw [sum_eq_single (r₁ (Fin.last i)) (fun x' _ hx' => by simp [Ne.symm hx']) (by simp)]
    simp only [hg]
    split_ifs <;> simp_all
  rw [hL, hR, Fin.sum_sum_ite_apply_last_eq_apply_zero h]

/-- The term of length `n` of `(g ∘ f) ⊠ N` splits into the terms of lengths `k` and `n - k` of
`f ⊠ N` and `g ⊠ N`, summed over the generators `x'` in between. -/
private theorem lift_comp_coeff_iteratedCoeff (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'')
    (f : TypeDAHom P P') (n : ℕ) (x x'' : X) :
    PiTensorProduct.lift ((g.comp f hdB).coeff n) (N.iteratedCoeff n x x'') =
      ∑ k ∈ range (n + 1), ∑ x', PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k x x') *
        PiTensorProduct.lift (g.coeff (n - k)) (N.iteratedCoeff (n - k) x' x'') := by
  rw [comp_coeff, compCoeff, map_sum, LinearMap.sum_apply, ← Fin.sum_univ_eq_sum_range (fun k =>
    ∑ x', PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k x x') *
      PiTensorProduct.lift (g.coeff (n - k)) (N.iteratedCoeff (n - k) x' x''))]
  exact sum_congr rfl fun k _ => lift_mulSplit_iteratedCoeff N _ _ _ x x''

/-- **The box tensor product of a composite is the product of the box tensor products**:
`(g ∘ f) ⊠ N = (f ⊠ N) * (g ⊠ N)` for homomorphisms `f : P → P'` and `g : P' → P''` of type `DA`
bimodules, when `dB` is a differential, over a ring of characteristic two, and `N` is bounded or
the coefficients of `f` and `g` vanish from some arity on. In the matrix convention of morphisms of
type `D` structures, the product `(f ⊠ N) * (g ⊠ N)` is the composite of `f ⊠ N` followed by
`g ⊠ N`. Unlike the composites of morphisms in the type `D` argument
(`TauCeti.TypeDAStructure.morphismDifferential_boxCompHomotopy_of_coeff_eq_zero`), this holds on
the nose: a path along `N` of length `i + j` is a path of length `i`, seen by `fᵢ`, followed by one
of length `j`, seen by `gⱼ`. -/
theorem boxMorphism_comp (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'')
    (f : TypeDAHom P P') (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    (g.comp f hdB).boxMorphism N = f.boxMorphism N * g.boxMorphism N := by
  -- A single `K` bounds the nonzero terms of `f ⊠ N` and of `g ⊠ N`, and `K + K` those of
  -- `(g ∘ f) ⊠ N`.
  obtain ⟨Kf, hKf'⟩ := exists_forall_lift_iteratedCoeff_eq_zero f.coeff N hf
  obtain ⟨Kg, hKg'⟩ := exists_forall_lift_iteratedCoeff_eq_zero g.coeff N hg
  set K := Kf + Kg
  have hKf (k : ℕ) (hk : K ≤ k) := hKf' k (by omega)
  have hKg (k : ℕ) (hk : K ≤ k) := hKg' k (by omega)
  have hKgf (n : ℕ) (hn : K + K ≤ n) (x x'' : X) :
      PiTensorProduct.lift ((g.comp f hdB).coeff n) (N.iteratedCoeff n x x'') = 0 := by
    rw [lift_comp_coeff_iteratedCoeff]
    refine sum_eq_zero fun k _ => sum_eq_zero fun x' _ => ?_
    by_cases hk : K ≤ k
    · rw [hKf k hk, Matrix.zero_mul]
    · rw [hKg (n - k) (by omega), Matrix.mul_zero]
  -- The pieces of length `k` of `f ⊠ N` and `g ⊠ N`, and the sums over `k < K` they form.
  let Mf (k : ℕ) : Matrix (Y × X) (Y' × X) B := fun p q =>
    PiTensorProduct.lift (f.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1
  let Mg (k : ℕ) : Matrix (Y' × X) (Y'' × X) B := fun p q =>
    PiTensorProduct.lift (g.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1
  have hf' : f.boxMorphism N = ∑ i ∈ range K, Mf i := by
    ext p q
    rw [boxMorphism_eq_boxMatrix, boxMatrix_eq_sum _ N hKf, Matrix.sum_apply]
  have hg' : g.boxMorphism N = ∑ j ∈ range K, Mg j := by
    ext p q
    rw [boxMorphism_eq_boxMatrix, boxMatrix_eq_sum _ N hKg, Matrix.sum_apply]
  ext p q
  -- The entry of the product of the pieces of lengths `i` and `j`, which vanishes unless both
  -- lengths are below `K`.
  let F : ℕ × ℕ → B := fun ij => (Mf ij.1 * Mg ij.2) p q
  have hF0 (i j : ℕ) (h : K ≤ i ∨ K ≤ j) : F (i, j) = 0 := by
    rcases h with hi | hj
    · have : Mf i = 0 := by
        ext p q
        exact congrFun (congrFun (hKf i hi p.2 q.2) p.1) q.1
      simp only [F, this, Matrix.zero_mul, Matrix.zero_apply]
    · have : Mg j = 0 := by
        ext p q
        exact congrFun (congrFun (hKg j hj p.2 q.2) p.1) q.1
      simp only [F, this, Matrix.mul_zero, Matrix.zero_apply]
  -- The term of length `n` of `(g ∘ f) ⊠ N` is the sum of the `F (i, j)` with `i + j = n`.
  have hterm (n : ℕ) :
      PiTensorProduct.lift ((g.comp f hdB).coeff n) (N.iteratedCoeff n p.2 q.2) p.1 q.1 =
        ∑ ij ∈ antidiagonal n, F ij := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, lift_comp_coeff_iteratedCoeff,
      Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [F]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    simp only [Mf, Mg, Matrix.mul_apply]
    exact Finset.sum_comm
  rw [boxMorphism_eq_boxMatrix, boxMatrix_eq_sum _ N (K := K + K) (fun n hn => hKgf n hn),
    sum_congr rfl fun n _ => hterm n, sum_range_add_antidiagonal_of_support K K F hF0, hf', hg',
    Matrix.sum_mul, Matrix.sum_apply]
  simp only [Matrix.mul_sum, Matrix.sum_apply, F]

/-! ### Homotopy invariance in the type `DA` bimodule -/

/-- **Homotopy invariance of the box tensor product in the type `DA` bimodule.** Let `f : P → P'`
and `g : P' → P` be homomorphisms of type `DA` bimodules and `H` a homotopy between `g ∘ f` and
the identity of `P`. If `dB` is a differential, over a ring of characteristic two, with
idempotents `ιB s` that are cycles, and `N` is bounded or the coefficients of `P`, `f`, `g` and
`H` vanish from some arity on, then `H ⊠ N` is a homotopy between the composite
`(f ⊠ N) * (g ⊠ N)` and the identity of `P ⊠ N`:

`∂(H ⊠ N) = (f ⊠ N) * (g ⊠ N) + id`

for the differential of morphisms of `P ⊠ N`. Applied also with the roles of `P` and `P'`
exchanged, a homotopy equivalence from `P` to `P'` induces a homotopy equivalence from `P ⊠ N` to
`P' ⊠ N`. -/
theorem Homotopy.morphismDifferential_boxMorphism_eq_mul_add_idMorphism
    [DecidableEq Y] (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0)
    (hdB : IsUngradedDGAlgebra dB) {f : TypeDAHom P P'} {g : TypeDAHom P' P}
    (H : (g.comp f hdB).Homotopy (id P hι hdι))
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hH : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hP) (P.boxTypeD N hdB hP)
      (H.boxMorphism N) = f.boxMorphism N * g.boxMorphism N + (P.boxTypeD N hdB hP).idMorphism := by
  have hgf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (g.comp f hdB).coeff k = 0 := by
    rcases hf with hN | ⟨K, hK⟩
    · exact Or.inl hN
    rcases hg with hN | ⟨K', hK'⟩
    · exact Or.inl hN
    exact Or.inr ⟨K + K', fun k hk => comp_coeff_eq_zero hdB hK hK' hk⟩
  rw [H.morphismDifferential_boxMorphism_eq_add N hι hdι hdB hP hP hgf
    (Or.inr ⟨1, fun k hk => id_coeff_eq_zero P hι hdι (by omega)⟩) hH,
    boxMorphism_comp N hdB g f hf hg, boxMorphism_id P hι hdι N hdB hP]

end Box

/-! ### Box tensor products over the idempotents -/

section BoxTensor

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dA ιA X) {idemA : Y → T} {idemA' : Y' → T} {idemA'' : Y'' → T}

variable (idemA idemA') in
/-- The **morphism `f ⊠_I N` of box tensor products over the idempotents** induced by a
homomorphism `f : P → P'` of type `DA` bimodules: the morphism `f ⊠ N`
(`TauCeti.TypeDAHom.boxMorphism`) restricted to the generators `(y, x)` of `P ⊠ N` with
`idemA y = idem x` and the generators `(y', x')` of `P' ⊠ N` with `idemA' y' = idem x'`, the
generators of `P ⊠_I N` and `P' ⊠_I N` (`TauCeti.TypeDAStructure.boxTensorTypeD`). -/
noncomputable def boxTensorMorphism (f : TypeDAHom P P') :
    Matrix {p : Y × X // idemA p.1 = N.idem p.2} {q : Y' × X // idemA' q.1 = N.idem q.2} B :=
  (f.boxMorphism N).submatrix Subtype.val Subtype.val

@[simp]
theorem boxTensorMorphism_apply (f : TypeDAHom P P') (p : {p : Y × X // idemA p.1 = N.idem p.2})
    (q : {q : Y' × X // idemA' q.1 = N.idem q.2}) :
    f.boxTensorMorphism N idemA idemA' p q = f.boxMorphism N p q :=
  (rfl)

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

/-- The first condition of `TauCeti.IsRightIdemCompatibleFamily`, for a length that is `0`
only propositionally. -/
private theorem _root_.TauCeti.IsRightIdemCompatibleFamily.coeff_eq_zero_of_eq_zero {Z Z' : Type*}
    {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Z Z' B)}
    {idemZ : Z → T} {idemZ' : Z' → T} (hφ : IsRightIdemCompatibleFamily φ ιA idemZ idemZ')
    {j : ℕ} (hj : j = 0) (b : Fin j → A) {z : Z} {z' : Z'} (h : idemZ z ≠ idemZ' z') :
    φ j b z z' = 0 := by
  subst hj
  exact hφ.coeff_zero_eq_zero b h

/-- The second condition of `TauCeti.IsRightIdemCompatibleFamily`, for a positive length `j` and
the input at the index `j - 1`. -/
private theorem _root_.TauCeti.IsRightIdemCompatibleFamily.coeff_update_mul_of_eq {Z Z' : Type*}
    {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Z Z' B)}
    {idemZ : Z → T} {idemZ' : Z' → T} (hφ : IsRightIdemCompatibleFamily φ ιA idemZ idemZ')
    {j : ℕ} (b : Fin j → A) (i : Fin j) (hi : (i : ℕ) + 1 = j) (z : Z) (z' : Z') :
    φ j (Function.update b i (b i * ιA (idemZ' z'))) z z' = φ j b z z' := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨i, hi.symm⟩
  obtain rfl : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
  exact hφ.coeff_update_last_mul m b z z'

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

@[simp]
theorem boxTensorMorphism_apply (p : {p : Y × X // idemA p.1 = N.idem p.2})
    (q : {q : Y' × X // idemA' q.1 = N.idem q.2}) :
    H.boxTensorMorphism N idemA idemA' p q = H.boxMorphism N p q :=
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

/-- The second condition of `TauCeti.IsRightIdemCompatibleFamily` for a composite. In each term
`fᵢ(a₁, …, aᵢ) * gⱼ(aᵢ₊₁, …, aₙ₊₁)` the last input goes to `g`, except in the term with `j = 0`,
where it goes to `f`. -/
private theorem comp_coeff_update_last_mul (hdB : IsUngradedDGAlgebra dB) {g : TypeDAHom P' P''}
    {f : TypeDAHom P P'} (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hg : IsRightIdemCompatibleFamily g.coeff ιA idemA' idemA'') (n : ℕ) (a : Fin (n + 1) → A)
    (y : Y) (y'' : Y'') :
    (g.comp f hdB).coeff (n + 1)
        (Function.update a (Fin.last n) (a (Fin.last n) * ιA (idemA'' y''))) y y'' =
      (g.comp f hdB).coeff (n + 1) a y y'' := by
  rw [comp_coeff_apply, comp_coeff_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun y' _ => ?_
  rcases (Fin.le_last k).lt_or_eq with hk | rfl
  · -- The last input goes to `g`, which only sees its summand `aₙ * ιA (idemA'' y'')`.
    have hk' : (k : ℕ) ≤ n := by
      have := Fin.lt_def.mp hk
      rw [Fin.val_last] at this
      omega
    have hf' : f.coeff k (fun l => Function.update a (Fin.last n)
        (a (Fin.last n) * ιA (idemA'' y'')) ⟨l, by have := l.isLt; omega⟩) =
          f.coeff k (fun l => a ⟨l, by have := l.isLt; omega⟩) :=
      congrArg _ (funext fun l => Function.update_of_ne
        (Fin.ne_of_val_ne (by simp only [Fin.val_last]; omega)) _ _)
    have hg' : (fun l : Fin (n + 1 - k) => Function.update a (Fin.last n)
        (a (Fin.last n) * ιA (idemA'' y'')) ⟨k + l, by have := l.isLt; omega⟩) =
          Function.update (fun l : Fin (n + 1 - k) => a ⟨k + l, by have := l.isLt; omega⟩)
            ⟨n - k, by omega⟩ (a ⟨k + (n - k), by omega⟩ * ιA (idemA'' y'')) := by
      funext l
      simp only [Function.update_apply, Fin.ext_iff, Fin.val_last]
      split_ifs with h₁ h₂ h₂
      · exact congrArg (· * _) (congrArg a (Fin.ext (by simp only [Fin.val_last]; omega)))
      · omega
      · omega
      · rfl
    rw [hf', hg', hg.coeff_update_mul_of_eq _ _ (by simp only; omega)]
  · -- The last input goes to `f`, and `g` acts in length zero.
    have h0 : n + 1 - ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = 0 := by simp
    -- `g` has no inputs here.
    have hg0 (u v : Fin (n + 1 - ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) → A) : u = v :=
      funext fun l => absurd l.isLt (by omega)
    by_cases hy : idemA' y' = idemA'' y''
    · have hf' : (fun l : Fin (Fin.last (n + 1) : ℕ) => Function.update a (Fin.last n)
          (a (Fin.last n) * ιA (idemA'' y'')) ⟨l, by have := l.isLt; omega⟩) =
            Function.update (fun l : Fin (Fin.last (n + 1) : ℕ) => a ⟨l, by omega⟩)
              ⟨n, by simp⟩ (a ⟨n, by omega⟩ * ιA (idemA' y')) := by
        funext l
        simp only [Function.update_apply, Fin.ext_iff, Fin.val_last, hy]
        split_ifs <;> rfl
      rw [hf', hf.coeff_update_mul_of_eq _ _ (by simp)]
      congr 1
      exact congrArg (fun u => g.coeff _ u y' y'') (hg0 _ _)
    · rw [hg.coeff_eq_zero_of_eq_zero h0 _ hy, hg.coeff_eq_zero_of_eq_zero h0 _ hy, mul_zero,
        mul_zero]

/-- **Composites of compatible homomorphisms are compatible.** If the coefficients of `f` are
compatible with right idempotents from `idemA` to `idemA'` and those of `g` from `idemA'` to
`idemA''`, then those of `g ∘ f` are compatible from `idemA` to `idemA''`. -/
theorem isRightIdemCompatibleFamily_comp (hdB : IsUngradedDGAlgebra dB) {g : TypeDAHom P' P''}
    {f : TypeDAHom P P'} (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hg : IsRightIdemCompatibleFamily g.coeff ιA idemA' idemA'') :
    IsRightIdemCompatibleFamily (g.comp f hdB).coeff ιA idemA idemA'' where
  coeff_zero_eq_zero a y y'' h := by
    rw [comp_coeff_apply, Fin.sum_univ_one, Matrix.mul_apply]
    refine sum_eq_zero fun y' _ => ?_
    by_cases hy : idemA y = idemA' y'
    · rw [hg.coeff_eq_zero_of_eq_zero (by simp) _ (hy ▸ h), mul_zero]
    · rw [hf.coeff_eq_zero_of_eq_zero (by simp) _ hy, zero_mul]
  coeff_update_last_mul := comp_coeff_update_last_mul hdB hf hg

variable [DecidableEq T]

/-- **`(g ∘ f) ⊠_I N` is a product.** If the coefficients of `f` are compatible with right
idempotents `idemA` and `idemA'`, the idempotents of `A` are orthogonal, and `N` is bounded or the
coefficients of `f` and `g` vanish from some arity on, then
`(g ∘ f) ⊠_I N = (f ⊠_I N) * (g ⊠_I N)`: the product only passes through generators of `P' ⊠ N`
with matching idempotents, since `f ⊠ N` does not lead to the others. -/
theorem boxTensorMorphism_comp (hdB : IsUngradedDGAlgebra dB)
    (g : TypeDAHom P' P'') (f : TypeDAHom P P')
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hNg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    (g.comp f hdB).boxTensorMorphism N idemA idemA'' =
      f.boxTensorMorphism N idemA idemA' * g.boxTensorMorphism N idemA' idemA'' := by
  rw [boxTensorMorphism, boxTensorMorphism, boxTensorMorphism, boxMorphism_comp N hdB g f hNf hNg]
  exact Matrix.submatrix_val_mul_of_forall (r := fun p : Y × X => idemA p.1 = N.idem p.2)
    (s := fun q : Y' × X => idemA' q.1 = N.idem q.2) (f.boxMorphism N) (g.boxMorphism N)
    Subtype.val fun _ _ hp hq => f.boxMorphism_eq_zero_of_isRightIdemCompatibleFamily N hf hιA hp hq

/-- **`f ⊠_I N` is a morphism** from `P ⊠_I N` to `P' ⊠_I N`: its coefficients are compatible
with the idempotents. -/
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
morphism of `P ⊠_I N`. -/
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

/-- **`H ⊠_I N` is a morphism** from `P ⊠_I N` to `P' ⊠_I N`. -/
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

/-- **Homotopy invariance of the box tensor product over the idempotents, in the type `DA`
bimodule.** Let `f : P → P'` and `g : P' → P` be homomorphisms of type `DA` bimodules and `H` a
homotopy between `g ∘ f` and the identity of `P`, over a ring of characteristic two, with `dB` a
differential whose idempotents `ιB s` are cycles and orthogonal idempotents of `A`. Suppose that
`P` is compatible with right idempotents `idemA`, that the coefficients of `f` and of `H` are
compatible with right idempotents (from `idemA` to `idemA'`, and from `idemA` to itself), and that
`N` is bounded or the coefficients of `P`, `f`, `g` and `H` vanish from some arity on. Then

`∂(H ⊠_I N) = (f ⊠_I N) * (g ⊠_I N) + id`

for the differential of morphisms of `P ⊠_I N`. Applied also with the roles of `P` and `P'`
exchanged, a homotopy equivalence from `P` to `P'` whose maps and homotopies are compatible with
right idempotents induces a homotopy equivalence from `P ⊠_I N` to `P' ⊠_I N`
(`TauCeti.TypeDAHom.morphismDifferential_boxTensorMorphism_eq_zero`). -/
theorem morphismDifferential_boxTensorMorphism_eq_mul_add_idMorphism [DecidableEq Y]
    (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0)
    (hdB : IsUngradedDGAlgebra dB) {f : TypeDAHom P P'} {g : TypeDAHom P' P}
    (H : (g.comp f hdB).Homotopy (id P hι hdι)) (hP : P.IsRightIdemCompatible ιA idemA)
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hH : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hNg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hNH : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeD N hP hιA hdB hNP)
        (P.boxTensorTypeD N hP hιA hdB hNP) (H.boxTensorMorphism N idemA idemA) =
      f.boxTensorMorphism N idemA idemA' * g.boxTensorMorphism N idemA' idemA +
        (P.boxTensorTypeD N hP hιA hdB hNP).idMorphism := by
  rw [TypeDAStructure.boxTensorTypeD_eq_restrict, boxTensorMorphism,
    TypeDStructure.morphismDifferential_submatrix _ (F := H.boxMorphism N)
      (hF := fun _ _ hp hq => H.boxMorphism_eq_zero_of_isRightIdemCompatibleFamily N hH hιA hp hq),
    morphismDifferential_boxMorphism_eq_mul_add_idMorphism N hι hdι hdB H hNP hNf hNg hNH]
  simp only [Matrix.submatrix_add, Pi.add_apply, TypeDAHom.boxTensorMorphism]
  rw [Matrix.submatrix_val_mul_of_forall (r := fun p : Y × X => idemA p.1 = N.idem p.2)
    (s := fun q : Y' × X => idemA' q.1 = N.idem q.2) (f.boxMorphism N) (g.boxMorphism N)
    Subtype.val fun _ _ hp hq =>
      f.boxMorphism_eq_zero_of_isRightIdemCompatibleFamily N hf hιA hp hq,
    TypeDStructure.submatrix_idMorphism]

end Homotopy

end BoxTensor

end TypeDAHom

end TauCeti
