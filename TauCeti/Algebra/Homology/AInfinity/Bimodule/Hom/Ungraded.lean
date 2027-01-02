/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Homology.AInfinity.Module.Right.Block
import TauCeti.LinearAlgebra.Multilinear.Comp.Split

/-!
# Morphisms of ungraded `A∞` bimodules

Let `M` and `M'` be ungraded `A∞` bimodules (`TauCeti.UngradedAInfinityBimodule`), left over an
algebra `B` with a linear map `dB` and right over an algebra `A` with a linear map `dA`, with
operations `m_{i,1,j}` and `m'_{i,1,j}`. A **morphism** `f : M → M'` is a family of maps
`f_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M'`, here `map i j`, satisfying for all `b₁, …, bᵢ`, `m` and
`a₁, …, aⱼ` the relation

`∑ f_{p,1,j-q}(b₁, …, b_p, m_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)`
`  + ∑ m'_{p,1,j-q}(b₁, …, b_p, f_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)`
`  + ∑_l f_{i,1,j}(…, dB b_l, …) + ∑_l f_{i-1,1,j}(…, b_l b_{l+1}, …)`
`  + ∑_l f_{i,1,j}(…, dA a_l, …) + ∑_l f_{i,1,j-1}(…, a_l a_{l+1}, …) = 0`

(`TauCeti.UngradedAInfinityBimoduleHom`), the first two sums running over `p ≤ i` and `q ≤ j`.
Over a ring of characteristic two these are the relations of an `A∞` bimodule morphism, every
Koszul sign being `1`: they are the morphisms of type `AA` bimodules of bordered Heegaard Floer
homology (Lipshitz, Ozsváth and Thurston, *Bimodules in bordered Heegaard Floer homology*, §2.2).
Their relation with no algebra inputs says that `f_{0,1,0}` is a chain map for `m_{0,1,0}` and
`m'_{0,1,0}`. The composite terms are `TauCeti.ungradedBimoduleComp`, and the differential and
product terms are those of `TauCeti.ungradedStasheffDiff` and `TauCeti.ungradedStasheffMul` for
the family in the left inputs (`TauCeti.ungradedBimoduleLeftFamily`) and in the right inputs, as
for the bimodules themselves. Over DG algebras in characteristic two, morphisms of Tau Ceti's
`ℤ`-graded `A∞` bimodules forget to morphisms of this kind
(`TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom`).

* **Strict morphisms.** Over a ring of characteristic two, a linear map `L` commuting with all the
  operations is a morphism with `f_{0,1,0} = L` and all other components zero
  (`TauCeti.UngradedAInfinityBimoduleHom.ofLinearMap`). This gives the identity morphism
  (`TauCeti.UngradedAInfinityBimoduleHom.id`).
* **Forgetting the left action.** The components with no left input, `f_{0,1,j}`, form a morphism
  of the underlying right modules (`TauCeti.UngradedAInfinityBimodule.toRightModule`), the relations
  with no left input being those of a morphism of right modules
  (`TauCeti.UngradedAInfinityBimoduleHom.toRightModuleHom`). It sends strict morphisms to strict
  morphisms and the identity to the identity. Through it, the morphisms of type `A` modules and
  the maps they induce on box tensor products (`TauCeti.LowDimTopology.Bordered.TypeA.Hom`) apply
  to bimodule morphisms with their left actions forgotten.
* **Homotopies.** A homotopy between morphisms `f` and `g` is a family `h_{i,1,j}` whose morphism
  relations sum to `f_{i,1,j} + g_{i,1,j}` instead of `0`
  (`TauCeti.UngradedAInfinityBimoduleHom.Homotopy`): in characteristic two, the relation
  `f - g = ∂h` of a homotopy of `A∞` bimodule morphisms. Homotopy is symmetric, and over a ring of
  characteristic two also reflexive and transitive. The components with no left input form a
  homotopy of the morphisms of the underlying right modules
  (`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.toRightModuleHomotopy`).
  Over DG algebras in characteristic two, homotopies of Tau Ceti's `ℤ`-graded `A∞` bimodule
  morphisms forget to homotopies of this kind
  (`TauCeti.AInfinityBimoduleHom.Homotopy.toUngradedHomotopy`).
* **Matrices.** For a finite type `X`, the path sums `TauCeti.ungradedMatrixAct` of the components
  of `f` form a morphism of the matrix bimodules of row vectors `X → M` and `X → M'` over `B` and
  `Matrix X X A` (`TauCeti.UngradedAInfinityBimoduleHom.matrix`), its relations being those of `f`
  along each path; the identity goes to the identity, and homotopies go to homotopies
  (`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.matrix`, with components
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.matrix_map_apply`). Twisted by the coefficient
  matrix of a type `D` structure, these give the morphisms of box tensor products of type `AA`
  bimodules with type `D` structures.
* **Composition.** Over a ring of characteristic two, the composite `g ∘ f` has components
  `(g ∘ f)_{i,1,j}(b₁, …, bᵢ, m, a₁, …, aⱼ) = ∑ g_{p,1,j-q}(b₁, …, b_p,`
  `f_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)`, the composite terms of `g` after
  `f` (`TauCeti.UngradedAInfinityBimoduleHom.comp`). Its relation with `N` left and `T` right
  inputs is the sum of the relations of `f` with `N - u` left and `v` right inputs followed by
  `g`, and of the relations of `g` with `u` left and `T - v` right inputs following `f`: the terms
  with an operation of `M'` between `f` and `g` occur in both and cancel. Composition is
  associative and unital, sends strict morphisms to the strict morphism of the composite linear
  map, and commutes with forgetting the left action. The relations are checked on inputs written as
  blocks of two sequences (`TauCeti.seqBlock`), as for right modules.
* **Composites of homotopies with morphisms.** Over a ring of characteristic two, a homotopy `H`
  between `f` and `g` gives a homotopy between `l ∘ f` and `l ∘ g`
  (`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.compRight`) and one between `f ∘ l` and `g ∘ l`
  (`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.compLeft`), whose components are the composite
  terms of `l` after `H` and of `H` after `l`. Both rest on one identity for arbitrary families of
  components: the relation of the composite terms of `φ` after `ψ` is the sum of the relations of
  `ψ` followed by `φ` and of those of `φ` following `ψ`. For a composite of morphisms both vanish;
  for a composite of a homotopy with a morphism, the defects `f + g` of `H` give the components of
  the two composites. These operations commute with reversal and concatenation of homotopies and
  send the zero homotopy to the zero homotopy.

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom`: a morphism of ungraded `A∞` bimodules.
* `TauCeti.UngradedAInfinityBimoduleHom.ofLinearMap`: the strict morphism of a linear map
  commuting with the operations.
* `TauCeti.UngradedAInfinityBimoduleHom.id`: the identity morphism.
* `TauCeti.UngradedAInfinityBimoduleHom.toRightModuleHom`: the morphism of the underlying right
  modules.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy`: a homotopy between morphisms, with
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.refl`, `symm` and `trans`.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.toRightModuleHomotopy`: the homotopy of the
  underlying right modules.
* `TauCeti.UngradedAInfinityBimoduleHom.matrix` and
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.matrix`: the morphism and the homotopy of matrix
  bimodules.
* `TauCeti.UngradedAInfinityBimoduleHom.comp`: the composite of two morphisms.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.compRight`,
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.compLeft`: a homotopy postcomposed and
  precomposed with a morphism.

## Main results

* `TauCeti.UngradedAInfinityBimoduleHom.relationLHS_zero_left`: the relations with no left input
  are the relations of the right-module components.
* `TauCeti.UngradedAInfinityBimoduleHom.relationLHS_zero_right`: the relations with no right input
  are the relations of a morphism of left modules for the components with no right input.
* `TauCeti.UngradedAInfinityBimoduleHom.relationLHS_apply_of_semiconj`: naturality of the relations
  for linear maps commuting strictly with the operations.
* `TauCeti.UngradedAInfinityBimoduleHom.stasheff_left`: the components with no right input of a
  morphism satisfy the relations of a morphism of left modules.
* `TauCeti.UngradedAInfinityBimoduleHom.comp_map_apply`: the components of a composite, with
  `TauCeti.UngradedAInfinityBimoduleHom.comp_map_zero_right` and
  `TauCeti.UngradedAInfinityBimoduleHom.comp_map_eq_sum_compMap` for those with no right input and
  as right-module composites. By
  `TauCeti.UngradedAInfinityBimoduleHom.comp_map_add_one_right`, composites of morphisms with no
  components with a right input have none either.
* `TauCeti.UngradedAInfinityBimoduleHom.comp_map_apply_eq_zero`: a composite of morphisms
  vanishing from some numbers of right inputs on, on the tuples of elements of a set, vanishes from
  the sum of these numbers on. `TauCeti.UngradedAInfinityBimoduleHom.exists_comp_map_apply_eq_zero`
  and `TauCeti.UngradedAInfinityBimoduleHom.exists_comp_map_eq_zero` give the resulting bounds for
  each number of left inputs.
* `TauCeti.UngradedAInfinityBimoduleHom.comp_id`, `TauCeti.UngradedAInfinityBimoduleHom.id_comp`
  and `TauCeti.UngradedAInfinityBimoduleHom.comp_assoc`: composition is unital and associative.
* `TauCeti.UngradedAInfinityBimoduleHom.toRightModuleHom_comp` and
  `TauCeti.UngradedAInfinityBimoduleHom.matrix_comp`: forgetting the left action and passing to
  matrix bimodules preserve composition.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.compRight_map_apply`,
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.compLeft_map_apply`: the components of composites
  of homotopies with morphisms.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.trans_compRight`,
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.trans_compLeft`: these composites commute with
  concatenation of homotopies.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules over `𝔽₂` and
  their morphisms).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Section 4 (morphisms of `A∞` modules).
-/

public section

open Finset

namespace TauCeti

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dB : B →ₗ[R] B}
  {dA : A →ₗ[R] A}

/-- The composite terms of two families of bimodule components are the sums, over the ways of
distributing the left inputs, of the composite terms of right-module components. -/
theorem ungradedBimoduleComp_eq_sum_compMap {N : Type*} [AddCommGroup N] [Module R N]
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] N)))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp φ ψ i j b a m =
      ∑ p : Fin (i + 1), UngradedAInfinityRightModuleHom.compMap
        (fun n => φ p n fun l => b ⟨l, by omega⟩)
        (fun n => ψ (i - p) n fun l => b ⟨p + l, by omega⟩) j a m := by
  simp only [ungradedBimoduleComp_def, UngradedAInfinityRightModuleHom.compMap_apply]

/-- A **morphism of ungraded `A∞` bimodules** from `M` to `M'`, both left over `B` and right over
`A`: a morphism of type `AA` bimodules. The component `map i j` is
`f_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M'`, and the components satisfy the relation with `i` left and
`j` right inputs: the composite terms `TauCeti.ungradedBimoduleComp` of `f` after the operations of
`M` and of the operations of `M'` after `f`, the differential and product terms of `f` in the left
inputs, and those in the right inputs sum to zero. As for `TauCeti.UngradedAInfinityBimodule`, no
sign appears: over a ring of characteristic two these are the relations of an `A∞` morphism. -/
@[ext]
structure UngradedAInfinityBimoduleHom (Mm : UngradedAInfinityBimodule dB dA M)
    (Mm' : UngradedAInfinityBimodule dB dA M') where
  /-- The component `f_{i,1,j}`, with `i` left and `j` right inputs. -/
  map : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))
  /-- The relation with `i` left and `j` right inputs. -/
  stasheff (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp map Mm.act i j b a m + ungradedBimoduleComp Mm'.act map i j b a m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily map j a) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily map j a) i b m +
        ungradedStasheffDiff (fun n => map i n b) dA j a m +
        ungradedStasheffMul (fun n => map i n b) j a m = 0

namespace UngradedAInfinityBimoduleHom

variable {Mm : UngradedAInfinityBimodule dB dA M} {Mm' : UngradedAInfinityBimodule dB dA M'}

/-- Two morphisms whose components with a right input vanish are equal when their components with no
right input are. -/
theorem ext_of_map_add_one_right {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (hf : ∀ i j, f.map i (j + 1) = 0) (hg : ∀ i j, g.map i (j + 1) = 0)
    (h : ∀ (i : ℕ) (b : Fin i → B) (m : M), f.map i 0 b Fin.elim0 m = g.map i 0 b Fin.elim0 m) :
    f = g := by
  refine UngradedAInfinityBimoduleHom.ext (funext fun i => funext fun j => ?_)
  cases j with
  | zero =>
    refine MultilinearMap.ext fun b => MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
    rw [Subsingleton.elim a Fin.elim0, h]
  | succ j => rw [hf, hg]

/-! ### Strict morphisms -/

/-- The components of a strict morphism: `f_{0,1,0} = L` and all other components zero. -/
private noncomputable def strictMap (L : M →ₗ[R] M') :
    (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))
  | 0, 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _
      (MultilinearMap.constOfIsEmpty (RingHom.id R) _ L)
  | 0, _ + 1 => 0
  | _ + 1, _ => 0

private theorem strictMap_apply_of_eq_zero (L : M →ₗ[R] M') {i j : ℕ} (hi : i = 0) (hj : j = 0)
    (b : Fin i → B) (a : Fin j → A) (m : M) : strictMap L i j b a m = L m := by
  subst hi hj
  rfl

private theorem strictMap_eq_zero (L : M →ₗ[R] M') {i j : ℕ} (h : i + j ≠ 0) :
    strictMap (B := B) (A := A) L i j = 0 := by
  match i, j, h with
  | 0, _ + 1, _ => rfl
  | _ + 1, _, _ => rfl

private theorem strictMap_apply_eq_zero (L : M →ₗ[R] M') {i j : ℕ} (h : i + j ≠ 0)
    (b : Fin i → B) (a : Fin j → A) (m : M) : strictMap L i j b a m = 0 := by
  rw [strictMap_eq_zero L h, zero_apply, zero_apply, LinearMap.zero_apply]

/-- Composing a family of maps after a strict morphism leaves only the map with all the inputs,
applied after `L`. -/
private theorem ungradedBimoduleComp_strictMap_right {N : Type*} [AddCommGroup N] [Module R N]
    (L : M →ₗ[R] M')
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] N)))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp φ (strictMap L) i j b a m = φ i j b a (L m) := by
  rw [ungradedBimoduleComp_def, Fintype.sum_eq_single (Fin.last i) fun p hp => sum_eq_zero
    fun q _ => by
      rw [strictMap_apply_eq_zero L (by have := Fin.val_lt_last hp; omega), map_zero],
    Fintype.sum_eq_single 0 fun q hq => by
      rw [strictMap_apply_eq_zero L (by have := Fin.val_ne_zero_iff.mpr hq; omega), map_zero],
    strictMap_apply_of_eq_zero L (by simp) (by simp)]
  simp only [Fin.val_last, Fin.val_zero, zero_add, Fin.eta]
  -- The arities `i` and `j - 0` are `i` and `j` by definition.
  rfl

/-- Composing a strict morphism after a family of maps leaves only the map with all the inputs,
followed by `L`. -/
private theorem ungradedBimoduleComp_strictMap_left {N : Type*} [AddCommGroup N] [Module R N]
    (L : M' →ₗ[R] N)
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp (strictMap L) ψ i j b a m = L (ψ i j b a m) := by
  rw [ungradedBimoduleComp_def, Fintype.sum_eq_single 0 fun p hp => sum_eq_zero fun q _ =>
      strictMap_apply_eq_zero L (by have := Fin.val_ne_zero_iff.mpr hp; omega) _ _ _,
    Fintype.sum_eq_single (Fin.last j) fun q hq =>
      strictMap_apply_eq_zero L (by have := Fin.val_lt_last hq; omega) _ _ _,
    strictMap_apply_of_eq_zero L (by simp) (by simp)]
  simp only [Fin.val_last, Fin.val_zero, zero_add, Fin.eta]
  -- The arity `i - 0` is `i` by definition.
  rfl

/-- The differential and product terms of a strict morphism vanish: each is a sum of components
with at least one algebra input, or an empty sum. -/
private theorem strictMap_diff_mul (L : M →ₗ[R] M') (i j : ℕ) (b : Fin i → B) (a : Fin j → A)
    (m : M) :
    ungradedStasheffDiff (ungradedBimoduleLeftFamily (strictMap L) j a) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily (strictMap L) j a) i b m +
        ungradedStasheffDiff (fun n => strictMap L i n b) dA j a m +
        ungradedStasheffMul (fun n => strictMap L i n b) j a m = 0 := by
  rw [add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero (fun n => strictMap L i n b)
    fun k hk _ _ => strictMap_apply_eq_zero L (by omega) _ _ _]
  simpa only [zero_add] using add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero
    (ungradedBimoduleLeftFamily (strictMap L) j a) (fun k hk _ _ => by
      rw [ungradedBimoduleLeftFamily_apply]
      exact strictMap_apply_eq_zero L (by omega) _ _ _) dB b 0

variable (Mm Mm') in
/-- A **strict morphism**: over a ring of characteristic two, a linear map `L` commuting with all
the operations, `L (m_{i,1,j}(b…, m, a…)) = m'_{i,1,j}(b…, L m, a…)`, is a morphism with
`f_{0,1,0} = L` and all other components zero. -/
noncomputable def ofLinearMap [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ i j b a m, L (Mm.act i j b a m) = Mm'.act i j b a (L m)) :
    UngradedAInfinityBimoduleHom Mm Mm' where
  map := strictMap L
  stasheff i j b a m := by
    rw [ungradedBimoduleComp_strictMap_left, ungradedBimoduleComp_strictMap_right, hL,
      add_self_eq_zero_of_charTwo R, zero_add]
    exact strictMap_diff_mul L i j b a m

/-- The component `f_{0,1,0}` of a strict morphism is the linear map. -/
@[simp]
theorem ofLinearMap_map_zero_zero [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ i j b a m, L (Mm.act i j b a m) = Mm'.act i j b a (L m)) (b : Fin 0 → B)
    (a : Fin 0 → A) (m : M) : (ofLinearMap Mm Mm' L hL).map 0 0 b a m = L m :=
  (rfl)

/-- The components of a strict morphism with a left input vanish. -/
@[simp]
theorem ofLinearMap_map_add_one [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ i j b a m, L (Mm.act i j b a m) = Mm'.act i j b a (L m)) (i j : ℕ) :
    (ofLinearMap Mm Mm' L hL).map (i + 1) j = 0 :=
  (rfl)

/-- The components of a strict morphism with no left input and a right input vanish. -/
@[simp]
theorem ofLinearMap_map_zero_add_one [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ i j b a m, L (Mm.act i j b a m) = Mm'.act i j b a (L m)) (j : ℕ) :
    (ofLinearMap Mm Mm' L hL).map 0 (j + 1) = 0 :=
  (rfl)

/-- The components of a strict morphism with at least one algebra input vanish. -/
theorem ofLinearMap_map_eq_zero [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ i j b a m, L (Mm.act i j b a m) = Mm'.act i j b a (L m)) {i j : ℕ} (h : i + j ≠ 0) :
    (ofLinearMap Mm Mm' L hL).map i j = 0 :=
  strictMap_eq_zero L h

variable (Mm) in
/-- The **identity morphism** of an `A∞` bimodule, over a ring of characteristic two:
`f_{0,1,0} = id` and all other components zero. -/
noncomputable def id [CharP R 2] : UngradedAInfinityBimoduleHom Mm Mm :=
  ofLinearMap Mm Mm LinearMap.id fun _ _ _ _ _ => rfl

/-- The identity morphism is the strict morphism of the identity map. -/
theorem id_eq_ofLinearMap [CharP R 2] :
    id Mm = ofLinearMap Mm Mm LinearMap.id fun _ _ _ _ _ => rfl :=
  (rfl)

@[simp]
theorem id_map_zero_zero [CharP R 2] (b : Fin 0 → B) (a : Fin 0 → A) (m : M) :
    (id Mm).map 0 0 b a m = m :=
  (rfl)

/-- The components of the identity morphism with a left input vanish. -/
@[simp]
theorem id_map_add_one [CharP R 2] (i j : ℕ) : (id Mm).map (i + 1) j = 0 :=
  (rfl)

/-- The components of the identity morphism with no left input and a right input vanish. -/
@[simp]
theorem id_map_zero_add_one [CharP R 2] (j : ℕ) : (id Mm).map 0 (j + 1) = 0 :=
  (rfl)

/-- The components of the identity morphism with at least one algebra input vanish. -/
theorem id_map_eq_zero [CharP R 2] {i j : ℕ} (h : i + j ≠ 0) : (id Mm).map i j = 0 :=
  ofLinearMap_map_eq_zero _ _ h

/-! ### The relations -/

variable (Mm Mm') in
/-- The left-hand side of the relation with `i` left and `j` right inputs for a family of
components `F`, as in the field `TauCeti.UngradedAInfinityBimoduleHom.stasheff`. -/
noncomputable def relationLHS
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) : M' :=
  ungradedBimoduleComp F Mm.act i j b a m + ungradedBimoduleComp Mm'.act F i j b a m +
    ungradedStasheffDiff (ungradedBimoduleLeftFamily F j a) dB i b m +
    ungradedStasheffMul (ungradedBimoduleLeftFamily F j a) i b m +
    ungradedStasheffDiff (fun n => F i n b) dA j a m +
    ungradedStasheffMul (fun n => F i n b) j a m

/-- The definition of `relationLHS`, for unfolding it outside this file. -/
theorem relationLHS_def
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    relationLHS Mm Mm' F i j b a m =
      ungradedBimoduleComp F Mm.act i j b a m + ungradedBimoduleComp Mm'.act F i j b a m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily F j a) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F j a) i b m +
        ungradedStasheffDiff (fun n => F i n b) dA j a m +
        ungradedStasheffMul (fun n => F i n b) j a m :=
  (rfl)

/-- The relation of a morphism, through `relationLHS`, which is by definition the left-hand side of
the field `TauCeti.UngradedAInfinityBimoduleHom.stasheff`. -/
theorem relationLHS_eq_zero (f : UngradedAInfinityBimoduleHom Mm Mm') (i j : ℕ)
    (b : Fin i → B) (a : Fin j → A) (m : M) : relationLHS Mm Mm' f.map i j b a m = 0 :=
  f.stasheff i j b a m

variable (Mm Mm') in
/-- With no left input, the relation of a family of bimodule components is the relation of its
right-module components. -/
theorem relationLHS_zero_left
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (j : ℕ) (b : Fin 0 → B) (a : Fin j → A) (m : M) :
    relationLHS Mm Mm' F 0 j b a m =
      UngradedAInfinityRightModuleHom.relation Mm.toRightModule Mm'.toRightModule
        (fun n => F 0 n b) j a m := by
  rw [relationLHS_def, UngradedAInfinityRightModuleHom.relation_apply,
    ungradedBimoduleComp_zero_left, ungradedBimoduleComp_zero_left,
    ungradedStasheffDiff_apply (ungradedBimoduleLeftFamily F j a), Fin.sum_univ_zero,
    ungradedStasheffMul_zero_apply, add_zero, add_zero, Subsingleton.elim b Fin.elim0]
  simp only [UngradedAInfinityBimodule.toRightModule_act]

variable (Mm Mm') in
/-- With no right input, the relation of a family of bimodule components is the relation of a
morphism of left modules for its components with no right input. -/
theorem relationLHS_zero_right
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i : ℕ) (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    relationLHS Mm Mm' F i 0 b a m =
      ∑ p : Fin (i + 1), F p 0 (fun l => b ⟨l, by omega⟩) a
          (Mm.act (i - p) 0 (fun l => b ⟨p + l, by omega⟩) a m) +
        ∑ p : Fin (i + 1), Mm'.act p 0 (fun l => b ⟨l, by omega⟩) a
          (F (i - p) 0 (fun l => b ⟨p + l, by omega⟩) a m) +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily F 0 a) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F 0 a) i b m := by
  rw [relationLHS_def, ungradedBimoduleComp_zero_right, ungradedBimoduleComp_zero_right,
    ungradedStasheffDiff_apply (fun n => F i n b), Fin.sum_univ_zero,
    ungradedStasheffMul_zero_apply, add_zero, add_zero]

/-- The components with no right input of a morphism of bimodules satisfy the relations of a
morphism of left `A∞` modules over `B`. -/
theorem stasheff_left (f : UngradedAInfinityBimoduleHom Mm Mm') (i : ℕ) (b : Fin i → B)
    (a : Fin 0 → A) (m : M) :
    ∑ p : Fin (i + 1), f.map p 0 (fun l => b ⟨l, by omega⟩) a
        (Mm.act (i - p) 0 (fun l => b ⟨p + l, by omega⟩) a m) +
      ∑ p : Fin (i + 1), Mm'.act p 0 (fun l => b ⟨l, by omega⟩) a
        (f.map (i - p) 0 (fun l => b ⟨p + l, by omega⟩) a m) +
      ungradedStasheffDiff (ungradedBimoduleLeftFamily f.map 0 a) dB i b m +
      ungradedStasheffMul (ungradedBimoduleLeftFamily f.map 0 a) i b m = 0 := by
  rw [← relationLHS_zero_right]
  exact f.relationLHS_eq_zero i 0 b a m

/-- **Naturality of the bimodule relations.** Let `p` and `q` be linear maps which commute strictly
with the operations of the sources and of the targets of two families `F` and `G`, with
`G ∘ p = q ∘ F` componentwise. Then their relations correspond in the same way. -/
theorem relationLHS_apply_of_semiconj {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] {Nm : UngradedAInfinityBimodule dB dA N}
    {Nm' : UngradedAInfinityBimodule dB dA N'}
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (G : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (N →ₗ[R] N')))
    (p : M →ₗ[R] N) (q : M' →ₗ[R] N')
    (hp : ∀ i j (b : Fin i → B) (a : Fin j → A) m, Nm.act i j b a (p m) = p (Mm.act i j b a m))
    (hq : ∀ i j (b : Fin i → B) (a : Fin j → A) m, Nm'.act i j b a (q m) = q (Mm'.act i j b a m))
    (hG : ∀ i j (b : Fin i → B) (a : Fin j → A) m, G i j b a (p m) = q (F i j b a m))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    relationLHS Nm Nm' G i j b a (p m) = q (relationLHS Mm Mm' F i j b a m) := by
  have hB (k : ℕ) (_ : k ≠ 0) (b' : Fin k → B) :
      ungradedBimoduleLeftFamily G j a k b' (p m) =
        q (ungradedBimoduleLeftFamily F j a k b' m) := by
    rw [ungradedBimoduleLeftFamily_apply, ungradedBimoduleLeftFamily_apply, hG]
  have hA (k : ℕ) (_ : k ≠ 0) (a' : Fin k → A) : G i k b a' (p m) = q (F i k b a' m) := hG ..
  rw [relationLHS_def, relationLHS_def,
    ungradedStasheffDiff_apply_eq_map_of_apply_eq_map _ (ungradedBimoduleLeftFamily G j a) q hB,
    ungradedStasheffMul_apply_eq_map_of_apply_eq_map _ (ungradedBimoduleLeftFamily G j a) q hB,
    ungradedStasheffDiff_apply_eq_map_of_apply_eq_map _ (fun n => G i n b) q hA,
    ungradedStasheffMul_apply_eq_map_of_apply_eq_map _ (fun n => G i n b) q hA]
  simp only [ungradedBimoduleComp_def, map_add, map_sum, hp, hq, hG]

/-! ### Forgetting the left action -/

/-- The **morphism of the underlying right modules**: the components `f_{0,1,j}` with no left input
form a morphism from the right module of `M` to that of `M'`
(`TauCeti.UngradedAInfinityBimodule.toRightModule`). The relations with no left input are those of
a morphism of right modules, the terms in the left inputs being empty sums. -/
noncomputable def toRightModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm') :
    UngradedAInfinityRightModuleHom Mm.toRightModule Mm'.toRightModule where
  map n := f.map 0 n Fin.elim0
  stasheff n a m := (UngradedAInfinityRightModuleHom.relation_apply _ _ _ n a m).symm.trans <|
    (relationLHS_zero_left Mm Mm' f.map n Fin.elim0 a m).symm.trans (f.stasheff 0 n Fin.elim0 a m)

/-- The components of the morphism of right modules are the components with no left input. -/
@[simp]
theorem toRightModuleHom_map (f : UngradedAInfinityBimoduleHom Mm Mm') (n : ℕ) :
    f.toRightModuleHom.map n = f.map 0 n Fin.elim0 :=
  (rfl)

/-- The morphism of right modules of a strict morphism is the strict morphism of the same linear
map. -/
@[simp]
theorem toRightModuleHom_ofLinearMap [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ i j b a m, L (Mm.act i j b a m) = Mm'.act i j b a (L m)) :
    (ofLinearMap Mm Mm' L hL).toRightModuleHom =
      UngradedAInfinityRightModuleHom.ofLinearMap Mm.toRightModule Mm'.toRightModule L
        (fun n a m => by
          simpa only [UngradedAInfinityBimodule.toRightModule_act] using hL 0 n Fin.elim0 a m) := by
  ext n a m
  cases n with
  | zero =>
    rw [toRightModuleHom_map, ofLinearMap_map_zero_zero,
      UngradedAInfinityRightModuleHom.ofLinearMap_map_zero]
  | succ n =>
    rw [toRightModuleHom_map, ofLinearMap_map_zero_add_one,
      UngradedAInfinityRightModuleHom.ofLinearMap_map_add_one]
    simp only [zero_apply, LinearMap.zero_apply]

/-- The morphism of right modules of the identity is the identity. -/
@[simp]
theorem toRightModuleHom_id [CharP R 2] :
    (id Mm).toRightModuleHom = UngradedAInfinityRightModuleHom.id Mm.toRightModule := by
  rw [id_eq_ofLinearMap, toRightModuleHom_ofLinearMap,
    UngradedAInfinityRightModuleHom.id_eq_ofLinearMap]

/-! ### Homotopies -/

/-- Every term of the relations is additive in the components, so the left-hand side of a
relation for `F + G` is the sum of those for `F` and `G`. -/
private theorem relationLHS_add
    (F G : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    relationLHS Mm Mm' (fun i j => F i j + G i j) i j b a m =
      relationLHS Mm Mm' F i j b a m + relationLHS Mm Mm' G i j b a m := by
  have hB : ungradedBimoduleLeftFamily (fun i j => F i j + G i j) j a =
      fun n => ungradedBimoduleLeftFamily F j a n + ungradedBimoduleLeftFamily G j a n := by
    funext n
    ext b' m'
    simp only [ungradedBimoduleLeftFamily_apply, _root_.add_apply, LinearMap.add_apply]
  simp only [relationLHS, hB, ungradedStasheffDiff_add, ungradedStasheffMul_add,
    ungradedBimoduleComp_def, _root_.add_apply, LinearMap.add_apply, map_add, sum_add_distrib]
  abel

/-- A **homotopy** between morphisms `f` and `g` of ungraded `A∞` bimodules from `M` to `M'`: a
family of maps `h_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M'`, here `map i j`, whose morphism relation
with `i` left and `j` right inputs sums to `f_{i,1,j} + g_{i,1,j}` instead of `0`:

`∑ h_{p,1,j-q}(b₁, …, b_p, m_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)`
`  + ∑ m'_{p,1,j-q}(b₁, …, b_p, h_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)`
`  + ∑_l h_{i,1,j}(…, dB b_l, …) + ∑_l h_{i-1,1,j}(…, b_l b_{l+1}, …)`
`  + ∑_l h_{i,1,j}(…, dA a_l, …) + ∑_l h_{i,1,j-1}(…, a_l a_{l+1}, …)`
`  = f_{i,1,j}(b…, m, a…) + g_{i,1,j}(b…, m, a…)`.

Over a ring of characteristic two this is the relation `f - g = ∂h` of a homotopy of `A∞`
bimodule morphisms, every sign being `1`. Its relation with no algebra inputs says that `h_{0,1,0}`
is a chain homotopy between `f_{0,1,0}` and `g_{0,1,0}`. -/
@[ext]
structure Homotopy (f g : UngradedAInfinityBimoduleHom Mm Mm') where
  /-- The component `h_{i,1,j}`, with `i` left and `j` right inputs. -/
  map : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))
  /-- The homotopy relation with `i` left and `j` right inputs. -/
  stasheff (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp map Mm.act i j b a m + ungradedBimoduleComp Mm'.act map i j b a m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily map j a) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily map j a) i b m +
        ungradedStasheffDiff (fun n => map i n b) dA j a m +
        ungradedStasheffMul (fun n => map i n b) j a m =
      f.map i j b a m + g.map i j b a m

namespace Homotopy

variable {f g k : UngradedAInfinityBimoduleHom Mm Mm'}

/-- The homotopy relation, through `relationLHS`, which is by definition the left-hand side of the
field `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.stasheff`. -/
theorem relationLHS_eq (H : Homotopy f g) (i j : ℕ) (b : Fin i → B) (a : Fin j → A)
    (m : M) : relationLHS Mm Mm' H.map i j b a m = f.map i j b a m + g.map i j b a m :=
  H.stasheff i j b a m

/-- The zero homotopy from a morphism to itself, over a ring of characteristic two. -/
def refl [CharP R 2] (f : UngradedAInfinityBimoduleHom Mm Mm') : Homotopy f f where
  map _ _ := 0
  stasheff i j b a m := by
    have h0 : ungradedBimoduleLeftFamily (fun _ _ => 0 : (i j : ℕ) → MultilinearMap (RingHom.id R)
        (fun _ : Fin i => B) (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
        j a = fun _ => 0 := by
      funext n
      ext b' m'
      simp only [ungradedBimoduleLeftFamily_apply, _root_.zero_apply, LinearMap.zero_apply]
    rw [h0, add_self_eq_zero_of_charTwo R]
    cases i <;> cases j <;>
      simp [ungradedBimoduleComp_def, ungradedStasheffDiff_apply, ungradedStasheffMul_succ_apply]

@[simp]
theorem refl_map [CharP R 2] (i j : ℕ) : (refl f).map i j = 0 :=
  (rfl)

/-- A homotopy between `f` and `g` is a homotopy between `g` and `f`, since its defect
`f_{i,1,j} + g_{i,1,j}` is symmetric. -/
def symm (H : Homotopy f g) : Homotopy g f where
  map := H.map
  stasheff i j b a m := by rw [H.stasheff, add_comm]

@[simp]
theorem symm_map (H : Homotopy f g) : H.symm.map = H.map :=
  (rfl)

/-- The sum of homotopies between `f` and `g` and between `g` and `k` is a homotopy between `f`
and `k`, over a ring of characteristic two: its defect is `(f + g) + (g + k) = f + k`. -/
def trans [CharP R 2] (H : Homotopy f g) (H' : Homotopy g k) : Homotopy f k where
  map i j := H.map i j + H'.map i j
  -- The field `stasheff` of the sum is by definition `relationLHS` of its components.
  stasheff i j b a m := (relationLHS_add H.map H'.map i j b a m).trans <| by
    rw [H.relationLHS_eq, H'.relationLHS_eq, add_assoc, ← add_assoc (g.map i j b a m),
      add_self_eq_zero_of_charTwo R, zero_add]

@[simp]
theorem trans_map [CharP R 2] (H : Homotopy f g) (H' : Homotopy g k) (i j : ℕ) :
    (H.trans H').map i j = H.map i j + H'.map i j :=
  (rfl)

/-- The **homotopy of the underlying right modules**: the components `h_{0,1,j}` with no left
input form a homotopy between the morphisms of right modules of `f` and `g`
(`TauCeti.UngradedAInfinityBimoduleHom.toRightModuleHom`). The relations with no left input are
those of a homotopy of morphisms of right modules, the terms in the left inputs being empty sums. -/
noncomputable def toRightModuleHomotopy (H : Homotopy f g) :
    UngradedAInfinityRightModuleHom.Homotopy f.toRightModuleHom g.toRightModuleHom where
  map n := H.map 0 n Fin.elim0
  stasheff n a m := (UngradedAInfinityRightModuleHom.relation_apply _ _ _ n a m).symm.trans <|
    (relationLHS_zero_left Mm Mm' H.map n Fin.elim0 a m).symm.trans (H.stasheff 0 n Fin.elim0 a m)

/-- The components of the homotopy of right modules are the components with no left input. -/
@[simp]
theorem toRightModuleHomotopy_map (H : Homotopy f g) (n : ℕ) :
    H.toRightModuleHomotopy.map n = H.map 0 n Fin.elim0 :=
  (rfl)

/-- Forgetting the left action sends the zero homotopy to the zero homotopy. -/
@[simp]
theorem toRightModuleHomotopy_refl [CharP R 2] :
    (refl f).toRightModuleHomotopy =
      UngradedAInfinityRightModuleHom.Homotopy.refl f.toRightModuleHom := by
  ext n a m
  simp

/-- Forgetting the left action commutes with reversal of homotopies. -/
@[simp]
theorem toRightModuleHomotopy_symm (H : Homotopy f g) :
    H.symm.toRightModuleHomotopy = H.toRightModuleHomotopy.symm := by
  ext n a m
  simp

/-- Forgetting the left action commutes with concatenation of homotopies. -/
@[simp]
theorem toRightModuleHomotopy_trans [CharP R 2] (H : Homotopy f g) (H' : Homotopy g k) :
    (H.trans H').toRightModuleHomotopy =
      H.toRightModuleHomotopy.trans H'.toRightModuleHomotopy := by
  ext n a m
  simp

end Homotopy

/-! ### Morphisms of matrix bimodules -/

section Matrix

variable (X : Type*) [Fintype X] [DecidableEq X]

/-- The left-hand side of the relations of the path sums of a family of components is the sum,
over the paths `x₀ → ⋯ → xⱼ = z`, of the left-hand sides of the relations of the family. -/
private theorem relationLHS_ungradedMatrixAct
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (G : Fin j → Matrix X X A) (χ : X → M) (z : X) :
    relationLHS (Mm.matrix X) (Mm'.matrix X)
        (fun i j => (ungradedMatrixAct X j).compMultilinearMap (F i j)) i j b G χ z =
      ∑ x : Fin (j + 1) → X, if x (Fin.last j) = z then
        relationLHS Mm Mm' F i j b (fun l => G l (x l.castSucc) (x l.succ)) (χ (x 0))
      else 0 := by
  have hR : (fun n => (ungradedMatrixAct X n).compMultilinearMap (F i n) b) =
      fun n => ungradedMatrixAct X n (F i n b) :=
    funext fun n => LinearMap.compMultilinearMap_apply _ _ b
  simp only [relationLHS, Pi.add_apply, UngradedAInfinityBimodule.matrix_act,
    UngradedAInfinityBimodule.matrixAct_def]
  rw [ungradedBimoduleComp_ungradedMatrixAct, ungradedBimoduleComp_ungradedMatrixAct,
    ungradedStasheffDiff_left_ungradedMatrixAct, ungradedStasheffMul_left_ungradedMatrixAct, hR,
    ungradedStasheffDiff_ungradedMatrixAct, ungradedStasheffMul_ungradedMatrixAct]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The **morphism of matrix bimodules** of a morphism `f` of `A∞` bimodules from `M` to `M'`: on
the row vectors `X → M`, the component `f_{i,1,j}(b, φ, G₁, …, Gⱼ)` has `z`-component the sum,
over the paths `x₀ → ⋯ → xⱼ = z` in `X`, of `f_{i,1,j}(b, φ x₀, G₁ x₀ x₁, …, Gⱼ xⱼ₋₁ xⱼ)`
(`TauCeti.UngradedAInfinityBimoduleHom.matrix_map_apply`). It is a morphism between the matrix
bimodules over `B` and `Matrix X X A` (`TauCeti.UngradedAInfinityBimodule.matrix`), its relations
being those of `f` along each path. -/
noncomputable def matrix (f : UngradedAInfinityBimoduleHom Mm Mm') :
    UngradedAInfinityBimoduleHom (Mm.matrix X) (Mm'.matrix X) where
  map i j := (ungradedMatrixAct X j).compMultilinearMap (f.map i j)
  -- The field `stasheff` is by definition `relationLHS` of the components.
  stasheff i j b G χ := funext fun z => (relationLHS_ungradedMatrixAct X f.map i j b G χ z).trans
    (sum_eq_zero fun x _ => by split_ifs; exacts [f.stasheff i j b _ _, rfl])

@[simp]
theorem matrix_map (f : UngradedAInfinityBimoduleHom Mm Mm') (i j : ℕ) :
    (f.matrix X).map i j = (ungradedMatrixAct X j).compMultilinearMap (f.map i j) :=
  (rfl)

/-- The `z`-component of `f_{i,1,j}(b, φ, G₁, …, Gⱼ)` in the morphism of matrix bimodules is the
sum over the paths `x₀ → ⋯ → xⱼ = z` of `f_{i,1,j}(b, φ x₀, G₁ x₀ x₁, …, Gⱼ xⱼ₋₁ xⱼ)`. -/
theorem matrix_map_apply (f : UngradedAInfinityBimoduleHom Mm Mm') (i j : ℕ) (b : Fin i → B)
    (G : Fin j → Matrix X X A) (φ : X → M) (z : X) :
    (f.matrix X).map i j b G φ z = ∑ x : Fin (j + 1) → X,
      if x (Fin.last j) = z then f.map i j b (fun l => G l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [matrix_map, LinearMap.compMultilinearMap_apply, ungradedMatrixAct_apply]

/-- If the component `f_{i,1,j}` of `f` vanishes, so does that of the morphism of matrix
bimodules. -/
theorem matrix_map_eq_zero_of_map_eq_zero (f : UngradedAInfinityBimoduleHom Mm Mm') {i j : ℕ}
    (h : f.map i j = 0) : (f.matrix X).map i j = 0 := by
  rw [matrix_map, h, LinearMap.compMultilinearMap_zero]

/-- The morphism of matrix bimodules of the identity is the identity. -/
@[simp]
theorem matrix_id [CharP R 2] : (id Mm).matrix X = id (Mm.matrix X) := by
  refine UngradedAInfinityBimoduleHom.ext (funext fun i => funext fun j => MultilinearMap.ext
    fun b => MultilinearMap.ext fun G => LinearMap.ext fun φ => funext fun z => ?_)
  rw [matrix_map_apply]
  rcases i with _ | i
  · rcases j with _ | j
    · rw [Fintype.sum_eq_single (fun _ => z) fun x hx => ite_eq_right fun h =>
        hx (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact h), ite_eq_left rfl,
        id_map_zero_zero, id_map_zero_zero]
    · simp
  · simp

/-- The **homotopy of matrix bimodules** of a homotopy `H` between morphisms `f` and `g`: its
components are the path sums of those of `H`, and it is a homotopy between the morphisms of
matrix bimodules of `f` and `g`. -/
noncomputable def Homotopy.matrix {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : Homotopy f g) :
    Homotopy (f.matrix X) (g.matrix X) where
  map i j := (ungradedMatrixAct X j).compMultilinearMap (H.map i j)
  -- The field `stasheff` is by definition `relationLHS` of the components.
  stasheff i j b G χ := funext fun z =>
    (relationLHS_ungradedMatrixAct X H.map i j b G χ z).trans <| by
    rw [Pi.add_apply, matrix_map_apply, matrix_map_apply, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · exact H.stasheff i j b _ _
    · rw [add_zero]

@[simp]
theorem Homotopy.matrix_map {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : Homotopy f g)
    (i j : ℕ) : (H.matrix X).map i j = (ungradedMatrixAct X j).compMultilinearMap (H.map i j) :=
  (rfl)

/-- The `z`-component of `h_{i,1,j}(b, φ, G₁, …, Gⱼ)` in the homotopy of matrix bimodules is the
sum over the paths `x₀ → ⋯ → xⱼ = z` of `h_{i,1,j}(b, φ x₀, G₁ x₀ x₁, …, Gⱼ xⱼ₋₁ xⱼ)`. -/
theorem Homotopy.matrix_map_apply {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : Homotopy f g)
    (i j : ℕ) (b : Fin i → B) (G : Fin j → Matrix X X A) (φ : X → M) (z : X) :
    (H.matrix X).map i j b G φ z = ∑ x : Fin (j + 1) → X,
      if x (Fin.last j) = z then H.map i j b (fun l => G l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [Homotopy.matrix_map, LinearMap.compMultilinearMap_apply, ungradedMatrixAct_apply]

/-- If the component `h_{i,1,j}` of `H` vanishes, so does that of the homotopy of matrix
bimodules. -/
theorem Homotopy.matrix_map_eq_zero_of_map_eq_zero {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : Homotopy f g) {i j : ℕ} (h : H.map i j = 0) : (H.matrix X).map i j = 0 := by
  rw [Homotopy.matrix_map, h, LinearMap.compMultilinearMap_zero]

end Matrix

/-! ### Composition -/

section Comp

/-! The relations of a composite are checked on inputs written as blocks `bᵢ, …, bᵢ₊ₛ₋₁` and
`aₖ, …, aₖ₊ₜ₋₁` of two sequences `b : ℕ → B` and `a : ℕ → A` (`TauCeti.seqBlock`). Splitting the
inputs on either side then only moves the endpoints of blocks, and the arities of the components
become natural numbers on which no tuple depends. -/

variable {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The component `φ_{s,1,t}` of a family on the block of length `s` of `b` starting at `bᵢ` and the
block of length `t` of `a` starting at `aₖ`. -/
private def blockOp
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N)))
    (b : ℕ → B) (i s : ℕ) (a : ℕ → A) (k t : ℕ) : M →ₗ[R] N :=
  φ s t (seqBlock b i s) (seqBlock a k t)

/-- The composite terms of a relation on blocks. -/
private theorem ungradedBimoduleComp_seqBlock
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (N →ₗ[R] P)))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N)))
    (b : ℕ → B) (i s : ℕ) (a : ℕ → A) (k t : ℕ) (m : M) :
    ungradedBimoduleComp φ ψ s t (seqBlock b i s) (seqBlock a k t) m =
      ∑ p ∈ range (s + 1), ∑ q ∈ range (t + 1),
        blockOp φ b i p a (k + q) (t - q) (blockOp ψ b (i + p) (s - p) a k q m) := by
  rw [ungradedBimoduleComp_def, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun p _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun q _ => ?_
  have h₁ : (fun l : Fin p => seqBlock b i s ⟨l, by have := l.isLt; have := p.isLt; omega⟩) =
      seqBlock b i p := funext fun l => by simp
  have h₂ : (fun l : Fin (t - q) => seqBlock a k t ⟨q + l, by have := l.isLt; omega⟩) =
      seqBlock a (k + q) (t - q) := funext fun l => by simp [add_assoc]
  have h₃ : (fun l : Fin (s - p) => seqBlock b i s ⟨p + l, by have := l.isLt; omega⟩) =
      seqBlock b (i + p) (s - p) := funext fun l => by simp [add_assoc]
  have h₄ : (fun l : Fin q => seqBlock a k t ⟨l, by have := l.isLt; have := q.isLt; omega⟩) =
      seqBlock a k q := funext fun l => by simp
  rw [h₁, h₂, h₃, h₄, blockOp, blockOp]

/-- **Regrouping three nested components.** The sum over the ways of applying `χ`, then `ψ` and
then `φ` to blocks, written by first splitting the inputs of `χ` from those of `φ ∘ ψ`, equals the
same sum written by first splitting the inputs of `ψ ∘ χ` from those of `φ`. This is the
reindexing behind associativity and the relation of a composite. -/
private theorem sum_blockOp_blockOp_blockOp_comm {Q : Type*} [AddCommGroup Q] [Module R Q]
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (P →ₗ[R] Q)))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (N →ₗ[R] P)))
    (χ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N)))
    (b : ℕ → B) (a : ℕ → A) (n t : ℕ) (m : M) :
    ∑ s ∈ range (n + 1), ∑ q ∈ range (t + 1), ∑ k ∈ range (s + 1), ∑ r ∈ range (t - q + 1),
        blockOp φ b 0 k a (q + r) (t - q - r)
          (blockOp ψ b k (s - k) a q r (blockOp χ b s (n - s) a 0 q m)) =
      ∑ k ∈ range (n + 1), ∑ v ∈ range (t + 1), ∑ j ∈ range (n - k + 1), ∑ q ∈ range (v + 1),
        blockOp φ b 0 k a v (t - v)
          (blockOp ψ b k j a q (v - q) (blockOp χ b (k + j) (n - k - j) a 0 q m)) := by
  rw [sum_range_succ_sum_range_succ_sum_range_succ_sum_range_succ_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun v _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun q hq => ?_
  simp only [Nat.sub_sub, Nat.add_sub_cancel' (mem_range_succ_iff.mp hq), Nat.add_sub_cancel_left]

variable {M'' : Type*} [AddCommGroup M''] [Module R M''] {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'} {Mm'' : UngradedAInfinityBimodule dB dA M''}

/-- The left-hand side of a relation on blocks, with the arities and positions of all its
terms. -/
private theorem relationLHS_seqBlock
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (b : ℕ → B) (i s : ℕ) (a : ℕ → A) (k t : ℕ) (m : M) :
    relationLHS Mm Mm' F s t (seqBlock b i s) (seqBlock a k t) m =
      ∑ p ∈ range (s + 1), ∑ q ∈ range (t + 1),
          blockOp F b i p a (k + q) (t - q) (blockOp Mm.act b (i + p) (s - p) a k q m) +
        ∑ p ∈ range (s + 1), ∑ q ∈ range (t + 1),
          blockOp Mm'.act b i p a (k + q) (t - q) (blockOp F b (i + p) (s - p) a k q m) +
        ∑ l ∈ range s, blockOp F (Function.update b (i + l) (dB (b (i + l)))) i s a k t m +
        ∑ l ∈ range (s - 1), blockOp F (seqContract b (i + l)) i (s - 1) a k t m +
        ∑ l ∈ range t, blockOp F b i s (Function.update a (k + l) (dA (a (k + l)))) k t m +
        ∑ l ∈ range (t - 1), blockOp F b i s (seqContract a (k + l)) k (t - 1) m := by
  rw [relationLHS, ungradedBimoduleComp_seqBlock, ungradedBimoduleComp_seqBlock,
    ungradedStasheffDiff_seqBlock, ungradedStasheffMul_seqBlock, ungradedStasheffDiff_seqBlock,
    ungradedStasheffMul_seqBlock]
  simp only [LinearMap.sum_apply, ungradedBimoduleLeftFamily_apply, ← blockOp.eq_1]

/-- The composite terms of two families `φ` after `ψ`: the component with `i` left and `j` right
inputs is the sum over the splits of the left inputs after the `p`-th and of the right inputs after
the `q`-th of `φ_{p,1,j-q}(b₁, …, b_p, ψ_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)`.
These are the components of composites of morphisms and of composites of homotopies with
morphisms. -/
private noncomputable def compMap
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] M'')))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))) (i j : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'')) :=
  ∑ p : Fin (i + 1), ∑ q : Fin (j + 1),
    ((TensorProduct.lift (MultilinearMap.compSplitₗ (by omega : (q : ℕ) + (j - q) = j)))
      |>.compMultilinearMap ((φ p (j - q)).domCoprod (ψ (i - p) q))).domDomCongr
      (finSumFinEquiv.trans (finCongr (by omega : (p : ℕ) + (i - p) = i)))

private theorem compMap_apply
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] M'')))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    compMap φ ψ i j b a m = ungradedBimoduleComp φ ψ i j b a m := by
  simp only [compMap, _root_.sum_apply, LinearMap.sum_apply, MultilinearMap.domDomCongr_apply,
    LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply, TensorProduct.lift.tmul,
    MultilinearMap.compSplitₗ_apply, MultilinearMap.compSplit_apply, ungradedBimoduleComp_def,
    Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply]
  -- `Fin.cast _ (Fin.castAdd _ l)` and `Fin.cast _ (Fin.natAdd _ l)` are `⟨l, _⟩` and `⟨p + l, _⟩`
  -- by definition.
  rfl

private theorem blockOp_compMap
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] M'')))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (b : ℕ → B) (i s : ℕ) (a : ℕ → A) (k t : ℕ) (m : M) :
    blockOp (compMap φ ψ) b i s a k t m =
      ∑ p ∈ range (s + 1), ∑ q ∈ range (t + 1),
        blockOp φ b i p a (k + q) (t - q) (blockOp ψ b (i + p) (s - p) a k q m) := by
  rw [blockOp, compMap_apply, ungradedBimoduleComp_seqBlock]

variable (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] M'')))
  (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
  (b : ℕ → B) (a : ℕ → A) (N T : ℕ) (m : M)

/-- The terms of the relation of a composite in which an operation of `M` is followed by the
composite are those of the relations of `ψ` followed by `φ`. -/
private theorem sum_blockOp_compMap_act :
    ∑ p ∈ range (N + 1), ∑ q ∈ range (T + 1),
        blockOp (compMap φ ψ) b 0 p a q (T - q) (blockOp Mm.act b p (N - p) a 0 q m) =
      ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), blockOp φ b 0 u a v (T - v)
        (∑ p ∈ range (N - u + 1), ∑ q ∈ range (v + 1),
          blockOp ψ b u p a q (v - q) (blockOp Mm.act b (u + p) (N - u - p) a 0 q m)) := by
  simp only [blockOp_compMap, zero_add, map_sum]
  exact sum_blockOp_blockOp_blockOp_comm φ ψ Mm.act b a N T m

/-- The terms of the relation of a composite in which the composite is followed by an operation
of `M''` are those of the relations of `φ` following `ψ`. -/
private theorem sum_act_blockOp_compMap :
    ∑ p ∈ range (N + 1), ∑ q ∈ range (T + 1),
        blockOp Mm''.act b 0 p a q (T - q) (blockOp (compMap φ ψ) b p (N - p) a 0 q m) =
      ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), ∑ p ∈ range (u + 1), ∑ q ∈ range (T - v + 1),
        blockOp Mm''.act b 0 p a (v + q) (T - v - q)
          (blockOp φ b p (u - p) a v q (blockOp ψ b u (N - u) a 0 v m)) := by
  simp only [blockOp_compMap, zero_add, map_sum]
  exact (sum_blockOp_blockOp_blockOp_comm Mm''.act φ ψ b a N T m).symm

/-- The terms with an operation of `M'` between `ψ` and `φ`, which occur both in the relations of
`ψ` followed by `φ` and in those of `φ` following `ψ`. -/
private theorem sum_blockOp_act_blockOp :
    ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), blockOp φ b 0 u a v (T - v)
        (∑ p ∈ range (N - u + 1), ∑ q ∈ range (v + 1),
          blockOp Mm'.act b u p a q (v - q) (blockOp ψ b (u + p) (N - u - p) a 0 q m)) =
      ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), ∑ p ∈ range (u + 1), ∑ q ∈ range (T - v + 1),
        blockOp φ b 0 p a (v + q) (T - v - q)
          (blockOp Mm'.act b p (u - p) a v q (blockOp ψ b u (N - u) a 0 v m)) := by
  simp only [map_sum]
  exact (sum_blockOp_blockOp_blockOp_comm φ Mm'.act ψ b a N T m).symm

/-- The differential terms of a composite in the left inputs split into those of `ψ` and those of
`φ`. -/
private theorem sum_blockOp_compMap_update_left :
    ∑ l ∈ range N, blockOp (compMap φ ψ) (Function.update b l (dB (b l))) 0 N a 0 T m =
      ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), blockOp φ b 0 u a v (T - v)
          (∑ l ∈ range (N - u),
            blockOp ψ (Function.update b (u + l) (dB (b (u + l)))) u (N - u) a 0 v m) +
        ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), ∑ l ∈ range u,
          blockOp φ (Function.update b l (dB (b l))) 0 u a v (T - v)
            (blockOp ψ b u (N - u) a 0 v m) := by
  simp only [blockOp_compMap, zero_add]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [map_sum, ← sum_range_add_sum_Ico _ (mem_range_succ_iff.mp hu), sum_Ico_eq_sum_range,
    add_comm]
  congr 1
  · refine sum_congr rfl fun l _ => ?_
    simp only [blockOp, seqBlock_update_of_le _ (by omega : 0 + u ≤ u + l)]
  · refine sum_congr rfl fun l hl => ?_
    simp only [blockOp, seqBlock_update_of_lt (N - u) _ (mem_range.mp hl)]

/-- The product terms of a composite in the left inputs split into those of `ψ` and those of
`φ`. -/
private theorem sum_blockOp_compMap_contract_left :
    ∑ l ∈ range (N - 1), blockOp (compMap φ ψ) (seqContract b l) 0 (N - 1) a 0 T m =
      ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), blockOp φ b 0 u a v (T - v)
          (∑ l ∈ range (N - u - 1), blockOp ψ (seqContract b (u + l)) u (N - u - 1) a 0 v m) +
        ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), ∑ l ∈ range (u - 1),
          blockOp φ (seqContract b l) 0 (u - 1) a v (T - v)
            (blockOp ψ b u (N - u) a 0 v m) := by
  cases N with
  | zero => simp
  | succ n =>
    rw [sum_range_succ _ (n + 1), sum_range_succ' _ (n + 1)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.zero_sub, range_zero, sum_empty, map_zero,
      sum_const_zero, add_zero, Nat.add_sub_add_right, blockOp_compMap, zero_add,
      show ∀ k, n + 1 - k - 1 = n - k by omega]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [map_sum, ← sum_range_add_sum_Ico _ (mem_range_succ_iff.mp hu), sum_Ico_eq_sum_range,
      add_comm]
    congr 1
    · refine sum_congr rfl fun l _ => ?_
      simp only [blockOp, seqBlock_seqContract_of_le (by omega : 0 + u ≤ u + l)]
    · refine sum_congr rfl fun l hl => ?_
      simp only [blockOp, seqBlock_seqContract_of_lt (n - u) (mem_range.mp hl)]

/-- The differential terms of a composite in the right inputs split into those of `ψ` and those
of `φ`. -/
private theorem sum_blockOp_compMap_update_right :
    ∑ l ∈ range T, blockOp (compMap φ ψ) b 0 N (Function.update a l (dA (a l))) 0 T m =
      ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), blockOp φ b 0 u a v (T - v)
          (∑ l ∈ range v, blockOp ψ b u (N - u) (Function.update a l (dA (a l))) 0 v m) +
        ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), ∑ l ∈ range (T - v),
          blockOp φ b 0 u (Function.update a (v + l) (dA (a (v + l)))) v (T - v)
            (blockOp ψ b u (N - u) a 0 v m) := by
  simp only [blockOp_compMap, zero_add]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [map_sum, ← sum_range_add_sum_Ico _ (mem_range_succ_iff.mp hv), sum_Ico_eq_sum_range]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    simp only [blockOp, seqBlock_update_of_lt (T - v) _ (mem_range.mp hl)]
  · refine sum_congr rfl fun l _ => ?_
    simp only [blockOp, seqBlock_update_of_le _ (by omega : 0 + v ≤ v + l)]

/-- The product terms of a composite in the right inputs split into those of `ψ` and those of
`φ`. -/
private theorem sum_blockOp_compMap_contract_right :
    ∑ l ∈ range (T - 1), blockOp (compMap φ ψ) b 0 N (seqContract a l) 0 (T - 1) m =
      ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), blockOp φ b 0 u a v (T - v)
          (∑ l ∈ range (v - 1), blockOp ψ b u (N - u) (seqContract a l) 0 (v - 1) m) +
        ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), ∑ l ∈ range (T - v - 1),
          blockOp φ b 0 u (seqContract a (v + l)) v (T - v - 1)
            (blockOp ψ b u (N - u) a 0 v m) := by
  simp only [blockOp_compMap, zero_add]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  cases T with
  | zero => simp
  | succ t =>
    rw [sum_range_succ' _ (t + 1), sum_range_succ _ (t + 1)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.zero_sub, range_zero, sum_empty, map_zero,
      add_zero, Nat.add_sub_add_right, show ∀ k, t + 1 - k - 1 = t - k by omega]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rw [map_sum, ← sum_range_add_sum_Ico _ (mem_range_succ_iff.mp hq), sum_Ico_eq_sum_range]
    congr 1
    · refine sum_congr rfl fun l hl => ?_
      simp only [blockOp, seqBlock_seqContract_of_lt (t - q) (mem_range.mp hl)]
    · refine sum_congr rfl fun l _ => ?_
      simp only [blockOp, seqBlock_seqContract_of_le (by omega : 0 + q ≤ q + l)]

/-- **The relation of a composite family.** On blocks, the left-hand side of the relation of
`φ ∘ ψ` with `N` left and `T` right inputs is the sum of the left-hand sides of the relations of
`ψ` with `N - u` left and `v` right inputs followed by `φ`, and of those of `φ` with `u` left and
`T - v` right inputs following `ψ`, for `u ≤ N` and `v ≤ T`. The terms with an operation of `M'`
between `ψ` and `φ` occur in both and cancel in characteristic two. -/
private theorem relationLHS_compMap_seqBlock [CharP R 2] :
    relationLHS Mm Mm'' (compMap φ ψ) N T (seqBlock b 0 N) (seqBlock a 0 T) m =
      ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), blockOp φ b 0 u a v (T - v)
          (relationLHS Mm Mm' ψ (N - u) v (seqBlock b u (N - u)) (seqBlock a 0 v) m) +
        ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), relationLHS Mm' Mm'' φ u (T - v)
          (seqBlock b 0 u) (seqBlock a v (T - v)) (blockOp ψ b u (N - u) a 0 v m) := by
  simp only [relationLHS_seqBlock, zero_add]
  -- Regroup each family of terms as terms of the relations of `ψ` and of `φ`.
  rw [sum_blockOp_compMap_act, sum_act_blockOp_compMap, sum_blockOp_compMap_update_left,
    sum_blockOp_compMap_contract_left, sum_blockOp_compMap_update_right,
    sum_blockOp_compMap_contract_right]
  simp only [map_add, sum_add_distrib]
  rw [sum_blockOp_act_blockOp]
  -- The terms common to both families of relations cancel.
  generalize ∑ u ∈ range (N + 1), ∑ v ∈ range (T + 1), ∑ p ∈ range (u + 1),
    ∑ q ∈ range (T - v + 1), blockOp φ b 0 p a (v + q) (T - v - q)
      (blockOp Mm'.act b p (u - p) a v q (blockOp ψ b u (N - u) a 0 v m)) = c
  linear_combination (norm := abel) -add_self_eq_zero_of_charTwo R c

variable (g : UngradedAInfinityBimoduleHom Mm' Mm'') (f : UngradedAInfinityBimoduleHom Mm Mm')

/-- The relations of a composite: on blocks, the relation of `g ∘ f` with `N` left and `T` right
inputs is the sum of the relations of `f` followed by `g` and of the relations of `g` following
`f` (`relationLHS_compMap_seqBlock`), all of which vanish. -/
private theorem compMap_stasheff [CharP R 2] (N T : ℕ) (b : Fin N → B) (a : Fin T → A) (m : M) :
    relationLHS Mm Mm'' (compMap g.map f.map) N T b a m = 0 := by
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock b
  obtain ⟨a, rfl⟩ := exists_eq_seqBlock a
  rw [relationLHS_compMap_seqBlock, sum_eq_zero fun u _ => sum_eq_zero fun v _ => by
      rw [relationLHS_eq_zero f, map_zero],
    sum_eq_zero fun u _ => sum_eq_zero fun v _ => relationLHS_eq_zero g _ _ _ _ _, add_zero]

/-- The **composite** `g ∘ f` of morphisms of ungraded `A∞` bimodules, over a ring of
characteristic two. Its component `(g ∘ f)_{i,1,j}(b₁, …, bᵢ, m, a₁, …, aⱼ)` is the sum over
`p ≤ i` and `q ≤ j` of
`g_{p,1,j-q}(b₁, …, b_p, f_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)`, the composite
terms `TauCeti.ungradedBimoduleComp` of `g` after `f`
(`TauCeti.UngradedAInfinityBimoduleHom.comp_map_apply`). -/
noncomputable def comp [CharP R 2] (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm') : UngradedAInfinityBimoduleHom Mm Mm'' where
  map := compMap g.map f.map
  -- The field `stasheff` is by definition `relationLHS` of the components.
  stasheff := compMap_stasheff g f

/-- The components of a composite are the composite terms of `g` after `f`. -/
theorem comp_map_apply [CharP R 2] (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    (g.comp f).map i j b a m = ungradedBimoduleComp g.map f.map i j b a m :=
  compMap_apply g.map f.map i j b a m

/-- The component of a composite with no algebra inputs is the composite of the components with
no algebra inputs. -/
@[simp]
theorem comp_map_zero_zero [CharP R 2] (b : Fin 0 → B) (a : Fin 0 → A) (m : M) :
    (g.comp f).map 0 0 b a m = g.map 0 0 b a (f.map 0 0 b a m) := by
  rw [comp_map_apply, ungradedBimoduleComp_zero_left, Fin.sum_univ_one]
  -- The empty tuples of inputs are identified by `congr!` as elements of subsingletons.
  congr!

/-- The components with no right input of a composite are the composite terms, in the left inputs,
of the components with no right input. -/
theorem comp_map_zero_right [CharP R 2] (i : ℕ) (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    (g.comp f).map i 0 b a m =
      ∑ p : Fin (i + 1), g.map p 0 (fun l => b ⟨l, by omega⟩) a
        (f.map (i - p) 0 (fun l => b ⟨p + l, by omega⟩) a m) := by
  rw [comp_map_apply, ungradedBimoduleComp_zero_right]

/-- The components of a composite with `i` left inputs, as a family of right-module components: the
sum, over the ways of distributing the left inputs, of the right-module composites of the
components of `g` and `f`. -/
theorem comp_map_eq_sum_compMap [CharP R 2] (i : ℕ) (b : Fin i → B) :
    (fun n => (g.comp f).map i n b) = fun n => ∑ p : Fin (i + 1),
      UngradedAInfinityRightModuleHom.compMap (fun n => g.map p n fun l => b ⟨l, by omega⟩)
        (fun n => f.map (i - p) n fun l => b ⟨p + l, by omega⟩) n := by
  refine funext fun n => MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
  rw [comp_map_apply, ungradedBimoduleComp_eq_sum_compMap, _root_.sum_apply, LinearMap.sum_apply]

variable {g f} in
/-- If the components with a right input of two morphisms vanish, then so do those of their
composite. -/
theorem comp_map_add_one_right [CharP R 2] (hg : ∀ i j, g.map i (j + 1) = 0)
    (hf : ∀ i j, f.map i (j + 1) = 0) (i j : ℕ) : (g.comp f).map i (j + 1) = 0 := by
  have hg0 {i j : ℕ} (hj : j ≠ 0) : g.map i j = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact hg i j
  have hf0 {i j : ℕ} (hj : j ≠ 0) : f.map i j = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact hf i j
  ext b a m
  rw [comp_map_apply, ungradedBimoduleComp_def]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  rcases eq_or_ne (q : ℕ) 0 with hq | hq
  · rw [hg0 (by omega)]
    rfl
  · rw [hf0 hq]
    exact map_zero _

/-- If, for at most `i` left inputs, the components of `f` vanish from `K` right inputs on and those
of `g` from `K'` right inputs on, in both cases on every tuple of elements of a set `U`, then the
component of the composite with `i` left inputs vanishes from `K + K'` right inputs on, on every
tuple of elements of `U`: in each composite term, `f` or `g` gets enough right inputs. -/
theorem comp_map_apply_eq_zero [CharP R 2] {U : Set A} {i K K' : ℕ}
    (hf : ∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map p n b u = 0)
    (hg : ∀ p ≤ i, ∀ n, K' ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      g.map p n b u = 0)
    {n : ℕ} (hn : K + K' ≤ n) (b : Fin i → B) (u : Fin n → A) (hu : ∀ l, u l ∈ U) :
    (g.comp f).map i n b u = 0 := by
  refine LinearMap.ext fun m => ?_
  rw [comp_map_apply, ungradedBimoduleComp_def, LinearMap.zero_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases hq : K ≤ (q : ℕ)
  · rw [hf _ (by omega) q hq _ _ fun _ => hu _, LinearMap.zero_apply, map_zero]
  · rw [hg p (by omega) (n - q) (by omega) _ _ fun _ => hu _, LinearMap.zero_apply]

/-- If, for each number of left inputs, the components of `f` and of `g` vanish from some number
of right inputs on, on every tuple of elements of a set `U`, then so do those of the composite. -/
theorem exists_comp_map_apply_eq_zero [CharP R 2] {U : Set A}
    (hf : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map i n b u = 0)
    (hg : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      g.map i n b u = 0)
    (i : ℕ) : ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      (g.comp f).map i n b u = 0 := by
  -- One bound serves all numbers `p ≤ i` of left inputs, for `f` and for `g`.
  obtain ⟨K, hK⟩ := exists_forall_le_forall_ge_act_apply_eq_zero f.map hf i
  obtain ⟨K', hK'⟩ := exists_forall_le_forall_ge_act_apply_eq_zero g.map hg i
  exact ⟨K + K', fun n hn => comp_map_apply_eq_zero g f hK hK' hn⟩

/-- If, for each number of left inputs, the components of `f` and of `g` vanish from some number
of right inputs on, then so do those of the composite. -/
theorem exists_comp_map_eq_zero [CharP R 2] (hf : ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0) (i : ℕ) :
    ∃ K, ∀ n, K ≤ n → (g.comp f).map i n = 0 := by
  obtain ⟨K, hK⟩ := exists_comp_map_apply_eq_zero g f (U := Set.univ)
    (fun i => (hf i).imp fun K hK n hn b u _ => by rw [hK n hn, zero_apply, zero_apply])
    (fun i => (hg i).imp fun K hK n hn b u _ => by rw [hK n hn, zero_apply, zero_apply]) i
  exact ⟨K, fun n hn => MultilinearMap.ext fun b => MultilinearMap.ext fun u =>
    hK n hn b u fun _ => Set.mem_univ _⟩

/-- The composite with the identity on the source is the morphism itself. -/
@[simp]
theorem comp_id [CharP R 2] : f.comp (id Mm) = f := by
  ext i j b a m
  exact (comp_map_apply f (id Mm) i j b a m).trans
    (ungradedBimoduleComp_strictMap_right LinearMap.id f.map i j b a m)

/-- The composite with the identity on the target is the morphism itself. -/
@[simp]
theorem id_comp [CharP R 2] : (id Mm'').comp g = g := by
  ext i j b a m
  exact (comp_map_apply (id Mm'') g i j b a m).trans
    (ungradedBimoduleComp_strictMap_left LinearMap.id g.map i j b a m)

/-- The composite of strict morphisms is the strict morphism of the composite linear map. -/
@[simp]
theorem ofLinearMap_comp_ofLinearMap [CharP R 2] (L : M →ₗ[R] M') (L' : M' →ₗ[R] M'')
    (hL : ∀ i j b a m, L (Mm.act i j b a m) = Mm'.act i j b a (L m))
    (hL' : ∀ i j b a m, L' (Mm'.act i j b a m) = Mm''.act i j b a (L' m)) :
    (ofLinearMap Mm' Mm'' L' hL').comp (ofLinearMap Mm Mm' L hL) =
      ofLinearMap Mm Mm'' (L' ∘ₗ L) fun i j b a m => by
        simp only [LinearMap.comp_apply, hL, hL'] := by
  ext i j b a m
  rw [comp_map_apply]
  refine (ungradedBimoduleComp_strictMap_right L _ i j b a m).trans ?_
  by_cases h : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp only [ofLinearMap_map_zero_zero, LinearMap.comp_apply]
  · rw [ofLinearMap_map_eq_zero L' hL' h, ofLinearMap_map_eq_zero _ _ h]
    simp only [zero_apply, LinearMap.zero_apply]

private theorem blockOp_comp [CharP R 2] {Q Q' : Type*} [AddCommGroup Q] [Module R Q]
    [AddCommGroup Q'] [Module R Q'] {Mq : UngradedAInfinityBimodule dB dA Q}
    {Mq' : UngradedAInfinityBimodule dB dA Q'} (g : UngradedAInfinityBimoduleHom Mq Mq')
    (f : UngradedAInfinityBimoduleHom Mm Mq) (b : ℕ → B)
    (i s : ℕ) (a : ℕ → A) (k t : ℕ) (m : M) :
    blockOp (g.comp f).map b i s a k t m =
      ∑ p ∈ range (s + 1), ∑ q ∈ range (t + 1),
        blockOp g.map b i p a (k + q) (t - q) (blockOp f.map b (i + p) (s - p) a k q m) :=
  blockOp_compMap g.map f.map b i s a k t m

/-- Composition of morphisms is associative. -/
@[simp]
theorem comp_assoc [CharP R 2] {Q : Type*} [AddCommGroup Q] [Module R Q]
    {Mq : UngradedAInfinityBimodule dB dA Q} (h : UngradedAInfinityBimoduleHom Mm'' Mq) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext N T b a m
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock b
  obtain ⟨a, rfl⟩ := exists_eq_seqBlock a
  rw [comp_map_apply, comp_map_apply, ungradedBimoduleComp_seqBlock,
    ungradedBimoduleComp_seqBlock]
  simp only [blockOp_comp, zero_add, map_sum]
  exact sum_blockOp_blockOp_blockOp_comm h.map g.map f.map b a N T m

/-- The morphism of right modules of a composite is the composite of the morphisms of right
modules: the components with no left input of `g ∘ f` only involve those of `g` and `f`. -/
@[simp]
theorem toRightModuleHom_comp [CharP R 2] :
    (g.comp f).toRightModuleHom = g.toRightModuleHom.comp f.toRightModuleHom := by
  ext n a m
  rw [toRightModuleHom_map, comp_map_apply, ungradedBimoduleComp_zero_left,
    UngradedAInfinityRightModuleHom.comp_map_apply]
  simp only [toRightModuleHom_map]

/-- The morphism of matrix bimodules of a composite is the composite of the morphisms of matrix
bimodules: along each path, the composite terms of `g` after `f` are those of their path sums. -/
@[simp]
theorem matrix_comp [CharP R 2] (X : Type*) [Fintype X] [DecidableEq X] :
    (g.comp f).matrix X = (g.matrix X).comp (f.matrix X) := by
  refine UngradedAInfinityBimoduleHom.ext (funext fun i => funext fun j => MultilinearMap.ext
    fun b => MultilinearMap.ext fun G => LinearMap.ext fun φ => funext fun z => ?_)
  rw [matrix_map_apply, comp_map_apply, funext₂ (g.matrix_map X), funext₂ (f.matrix_map X),
    ungradedBimoduleComp_ungradedMatrixAct]
  simp only [comp_map_apply]

end Comp

/-! ### Composites of homotopies with morphisms -/

section HomotopyComp

variable {L M'' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup M''] [Module R M'']
  {Ml : UngradedAInfinityBimodule dB dA L} {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'} {Mm'' : UngradedAInfinityBimodule dB dA M''}

namespace Homotopy

variable {f g k : UngradedAInfinityBimoduleHom Mm Mm'}

/-- **Postcomposing a homotopy with a morphism**, over a ring of characteristic two. A homotopy `H`
between `f` and `g` gives a homotopy between `l ∘ f` and `l ∘ g`, with the composite terms
`TauCeti.ungradedBimoduleComp` of `l` after `H` as components
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.compRight_map_apply`). -/
noncomputable def compRight [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityBimoduleHom Mm' Mm'') : Homotopy (l.comp f) (l.comp g) where
  map := compMap l.map H.map
  stasheff N T b a m := by
    obtain ⟨b, rfl⟩ := exists_eq_seqBlock b
    obtain ⟨a, rfl⟩ := exists_eq_seqBlock a
    -- The field `stasheff` is by definition `relationLHS` of the components.
    change relationLHS Mm Mm'' (compMap l.map H.map) N T _ _ m = _
    -- On blocks, the relation is the sum of the relations of `H` followed by `l`, whose defects
    -- give the components of `l ∘ f` and `l ∘ g`, and of the relations of `l` following `H`,
    -- which vanish.
    rw [relationLHS_compMap_seqBlock,
      sum_eq_zero fun u _ => sum_eq_zero fun v _ => relationLHS_eq_zero l _ _ _ _ _, add_zero,
      comp_map_apply, comp_map_apply, ungradedBimoduleComp_seqBlock, ungradedBimoduleComp_seqBlock]
    simp only [H.relationLHS_eq, map_add, sum_add_distrib, zero_add, blockOp]

/-- The components of a postcomposed homotopy are the composite terms of the morphism after the
homotopy. -/
theorem compRight_map_apply [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityBimoduleHom Mm' Mm'') (i j : ℕ) (b : Fin i → B) (a : Fin j → A)
    (m : M) : (H.compRight l).map i j b a m = ungradedBimoduleComp l.map H.map i j b a m :=
  compMap_apply l.map H.map i j b a m

/-- **Precomposing a homotopy with a morphism**, over a ring of characteristic two. A homotopy `H`
between `f` and `g` gives a homotopy between `f ∘ l` and `g ∘ l`, with the composite terms
`TauCeti.ungradedBimoduleComp` of `H` after `l` as components
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.compLeft_map_apply`). -/
noncomputable def compLeft [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityBimoduleHom Ml Mm) : Homotopy (f.comp l) (g.comp l) where
  map := compMap H.map l.map
  stasheff N T b a m := by
    obtain ⟨b, rfl⟩ := exists_eq_seqBlock b
    obtain ⟨a, rfl⟩ := exists_eq_seqBlock a
    -- The field `stasheff` is by definition `relationLHS` of the components.
    change relationLHS Ml Mm' (compMap H.map l.map) N T _ _ m = _
    -- On blocks, the relation is the sum of the relations of `l` followed by `H`, which vanish,
    -- and of the relations of `H` following `l`, whose defects give the components of `f ∘ l` and
    -- `g ∘ l`.
    rw [relationLHS_compMap_seqBlock, sum_eq_zero fun u _ => sum_eq_zero fun v _ => by
        rw [relationLHS_eq_zero l, map_zero],
      zero_add, comp_map_apply, comp_map_apply, ungradedBimoduleComp_seqBlock,
      ungradedBimoduleComp_seqBlock]
    simp only [H.relationLHS_eq, sum_add_distrib, zero_add, blockOp]

/-- The components of a precomposed homotopy are the composite terms of the homotopy after the
morphism. -/
theorem compLeft_map_apply [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityBimoduleHom Ml Mm) (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : L) :
    (H.compLeft l).map i j b a m = ungradedBimoduleComp H.map l.map i j b a m :=
  compMap_apply H.map l.map i j b a m

/-- Postcomposing the zero homotopy gives the zero homotopy. -/
@[simp]
theorem refl_compRight [CharP R 2] (l : UngradedAInfinityBimoduleHom Mm' Mm'') :
    (refl f).compRight l = refl (l.comp f) := by
  ext i j b a m
  simp [compRight_map_apply, ungradedBimoduleComp_def]

/-- Precomposing the zero homotopy gives the zero homotopy. -/
@[simp]
theorem refl_compLeft [CharP R 2] (l : UngradedAInfinityBimoduleHom Ml Mm) :
    (refl f).compLeft l = refl (f.comp l) := by
  ext i j b a m
  simp [compLeft_map_apply, ungradedBimoduleComp_def]

/-- Postcomposition commutes with reversal of homotopies. -/
@[simp]
theorem symm_compRight [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityBimoduleHom Mm' Mm'') : H.symm.compRight l = (H.compRight l).symm :=
  (rfl)

/-- Precomposition commutes with reversal of homotopies. -/
@[simp]
theorem symm_compLeft [CharP R 2] (H : Homotopy f g) (l : UngradedAInfinityBimoduleHom Ml Mm) :
    H.symm.compLeft l = (H.compLeft l).symm :=
  (rfl)

/-- Postcomposition commutes with concatenation of homotopies. -/
@[simp]
theorem trans_compRight [CharP R 2] (H : Homotopy f g) (H' : Homotopy g k)
    (l : UngradedAInfinityBimoduleHom Mm' Mm'') :
    (H.trans H').compRight l = (H.compRight l).trans (H'.compRight l) := by
  ext i j b a m
  simp [compRight_map_apply, ungradedBimoduleComp_def, sum_add_distrib]

/-- Precomposition commutes with concatenation of homotopies. -/
@[simp]
theorem trans_compLeft [CharP R 2] (H : Homotopy f g) (H' : Homotopy g k)
    (l : UngradedAInfinityBimoduleHom Ml Mm) :
    (H.trans H').compLeft l = (H.compLeft l).trans (H'.compLeft l) := by
  ext i j b a m
  simp [compLeft_map_apply, ungradedBimoduleComp_def, sum_add_distrib]

end Homotopy

end HomotopyComp

end UngradedAInfinityBimoduleHom

end TauCeti
