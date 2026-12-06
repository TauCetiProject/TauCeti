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

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom`: a morphism of ungraded `A∞` bimodules.
* `TauCeti.UngradedAInfinityBimoduleHom.ofLinearMap`: the strict morphism of a linear map
  commuting with the operations.
* `TauCeti.UngradedAInfinityBimoduleHom.id`: the identity morphism.
* `TauCeti.UngradedAInfinityBimoduleHom.toRightModuleHom`: the morphism of the underlying right
  modules.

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

end UngradedAInfinityBimoduleHom

end TauCeti
