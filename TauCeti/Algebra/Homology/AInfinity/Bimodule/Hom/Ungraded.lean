/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded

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
  have hdB : ungradedStasheffDiff (ungradedBimoduleLeftFamily (strictMap L) j a) dB i b m = 0 := by
    simp only [ungradedStasheffDiff_apply, ungradedBimoduleLeftFamily_apply]
    exact sum_eq_zero fun l _ => strictMap_apply_eq_zero L (by have := l.isLt; omega : i + j ≠ 0)
      _ _ _
  have hdA : ungradedStasheffDiff (fun n => strictMap L i n b) dA j a m = 0 := by
    rw [ungradedStasheffDiff_apply]
    exact sum_eq_zero fun l _ => strictMap_apply_eq_zero L (by have := l.isLt; omega : i + j ≠ 0)
      _ _ _
  have hmB : ungradedStasheffMul (ungradedBimoduleLeftFamily (strictMap L) j a) i b m = 0 := by
    cases i with
    | zero => exact ungradedStasheffMul_zero_apply _ _ _
    | succ k =>
      simp only [ungradedStasheffMul_succ_apply, ungradedBimoduleLeftFamily_apply]
      exact sum_eq_zero fun l _ => strictMap_apply_eq_zero L
        (by have := l.isLt; omega : k + j ≠ 0) _ _ _
  have hmA : ungradedStasheffMul (fun n => strictMap L i n b) j a m = 0 := by
    cases j with
    | zero => exact ungradedStasheffMul_zero_apply _ _ _
    | succ k =>
      rw [ungradedStasheffMul_succ_apply]
      exact sum_eq_zero fun l _ => strictMap_apply_eq_zero L
        (by have := l.isLt; omega : i + k ≠ 0) _ _ _
  rw [hdB, hdA, hmB, hmA, add_zero, add_zero, add_zero]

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

/-! ### Forgetting the left action -/

/-- The **morphism of the underlying right modules**: the components `f_{0,1,j}` with no left input
form a morphism from the right module of `M` to that of `M'`
(`TauCeti.UngradedAInfinityBimodule.toRightModule`). The relations with no left input are those of
a morphism of right modules, the terms in the left inputs being empty sums. -/
noncomputable def toRightModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm') :
    UngradedAInfinityRightModuleHom Mm.toRightModule Mm'.toRightModule where
  map n := f.map 0 n Fin.elim0
  stasheff n a m := by
    have h := f.stasheff 0 n Fin.elim0 a m
    rw [ungradedBimoduleComp_zero_left, ungradedBimoduleComp_zero_left, ungradedStasheffDiff_apply,
      Fin.sum_univ_zero, ungradedStasheffMul_zero_apply, add_zero, add_zero] at h
    simpa only [UngradedAInfinityBimodule.toRightModule_act] using h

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

variable (Mm Mm') in
/-- The left-hand side of the relation with `i` left and `j` right inputs for a family of
components `F`, as in the field `TauCeti.UngradedAInfinityBimoduleHom.stasheff`. -/
private noncomputable def relationLHS
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) : M' :=
  ungradedBimoduleComp F Mm.act i j b a m + ungradedBimoduleComp Mm'.act F i j b a m +
    ungradedStasheffDiff (ungradedBimoduleLeftFamily F j a) dB i b m +
    ungradedStasheffMul (ungradedBimoduleLeftFamily F j a) i b m +
    ungradedStasheffDiff (fun n => F i n b) dA j a m +
    ungradedStasheffMul (fun n => F i n b) j a m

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
private theorem relationLHS_eq (H : Homotopy f g) (i j : ℕ) (b : Fin i → B) (a : Fin j → A)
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
  stasheff n a m := by
    have h := H.stasheff 0 n Fin.elim0 a m
    rw [ungradedBimoduleComp_zero_left, ungradedBimoduleComp_zero_left, ungradedStasheffDiff_apply,
      Fin.sum_univ_zero, ungradedStasheffMul_zero_apply, add_zero, add_zero] at h
    simpa only [UngradedAInfinityBimodule.toRightModule_act, toRightModuleHom_map] using h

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

end UngradedAInfinityBimoduleHom

end TauCeti
