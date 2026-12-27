/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.Algebra.DirectSum.Internal
import Mathlib.RingTheory.Ideal.Operations

/-!
# Direct sums of submodules: suprema, ideals, spans and transport

Let `N i` be an `R`-submodule of `M i` for every `i`. Their direct sum `DirectSum.piSubmodule N`
consists of the elements of `⨁ i, M i` all of whose components lie in the `N i`. This file describes
it as a supremum, and shows that it is compatible with multiplication by an ideal and with the span
over a second semiring `S` that acts on the `M i`.

It also transports a decomposition of a submodule as a direct sum of submodules along a linear
equivalence of the ambient modules.

## Main results

* `TauCeti.DirectSum.piSubmodule_eq_iSup_map_lof`: it is the supremum of the images of the `N i`.
* `TauCeti.DirectSum.lof_mem_piSubmodule_iff`: which elements of one summand it contains.
* `TauCeti.DirectSum.smul_piSubmodule`: `I • piSubmodule N` is the direct sum of the `I • N i`.
* `TauCeti.DirectSum.span_piSubmodule`: its `S`-span is the direct sum of the `S`-spans of the
  `N i`.
* `TauCeti.DirectSum.linearMap_apply_eq_sum_support`: a linear map out of a direct sum is the sum of
  its values on the components.
* `TauCeti.DirectSum.congrSubmodules`: if a linear equivalence of `V` with `V'` carries `N` to `N'`
  and `S i` to `S' i`, an isomorphism `N ≃ ⨁ i, S i` gives an isomorphism `N' ≃ ⨁ i, S' i`.
-/

public section

open scoped DirectSum

namespace TauCeti

namespace DirectSum

variable {R ι : Type*} {M : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

section DecidableEq

variable [DecidableEq ι]

/-- The inclusions of a summand that are linear over two semirings are the same map. -/
theorem lof_eq_lof (R S : Type*) [Semiring R] [Semiring S] [∀ i, Module R (M i)]
    [∀ i, Module S (M i)] (i : ι) (v : M i) :
    DirectSum.lof R ι M i v = DirectSum.lof S ι M i v := by
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of]

/-- The direct sum of submodules `N i` is the supremum of their images. -/
theorem piSubmodule_eq_iSup_map_lof (N : ∀ i, Submodule R (M i)) :
    piSubmodule N = ⨆ i, (N i).map (DirectSum.lof R ι M i) := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun i ↦ Submodule.map_le_iff_le_comap.mpr fun v hv ↦
    lof_mem_piSubmodule N i ⟨v, hv⟩)
  rw [← DirectSum.sum_support_of x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
  rw [← DirectSum.lof_eq_of R]
  exact Submodule.mem_map_of_mem ((mem_piSubmodule_iff N x).mp hx i)

/-- An element `v` of the summand `M i` lies in the direct sum of submodules `N j` if and only if it
lies in `N i`. The priority is high so that `simp` uses this lemma before `mem_piSubmodule_iff`. -/
@[simp high]
theorem lof_mem_piSubmodule_iff {N : ∀ i, Submodule R (M i)} {i : ι} {v : M i} :
    DirectSum.lof R ι M i v ∈ piSubmodule N ↔ v ∈ N i :=
  ⟨fun h ↦ by simpa only [DirectSum.lof_apply] using (mem_piSubmodule_iff N _).mp h i,
    fun h ↦ lof_mem_piSubmodule N i ⟨v, h⟩⟩

end DecidableEq

/-- The multiple by an ideal `I` of the direct sum of submodules `N i` is the direct sum of the
`I • N i`. -/
theorem smul_piSubmodule (I : Ideal R) (N : ∀ i, Submodule R (M i)) :
    I • piSubmodule N = piSubmodule fun i ↦ I • N i := by
  classical
  simp only [piSubmodule_eq_iSup_map_lof, Submodule.smul_iSup, Submodule.map_smul'']

variable {S : Type*} [Semiring S] [∀ i, Module S (M i)]

/-- An element `v` of the summand `M i` lies in `I • piSubmodule N` if and only if it lies in
`I • N i`. The inclusion of the summand can be the linear one over any semiring `S`. -/
theorem lof_mem_smul_piSubmodule_iff [DecidableEq ι] {I : Ideal R} {N : ∀ i, Submodule R (M i)}
    {i : ι} {v : M i} : DirectSum.lof S ι M i v ∈ I • piSubmodule N ↔ v ∈ I • N i := by
  rw [lof_eq_lof S R, smul_piSubmodule, lof_mem_piSubmodule_iff]

variable (S) in
/-- The span over a second semiring `S` of the direct sum of `R`-submodules `N i` is the direct sum
of the `S`-spans of the `N i`. -/
theorem span_piSubmodule (N : ∀ i, Submodule R (M i)) :
    Submodule.span S (piSubmodule N : Set (⨁ i, M i)) =
      piSubmodule fun i ↦ Submodule.span S (N i : Set (M i)) := by
  classical
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ (mem_piSubmodule_iff _ x).mpr fun i ↦
    Submodule.subset_span ((mem_piSubmodule_iff N x).mp hx i)) ?_
  rw [piSubmodule_eq_iSup_map_lof fun i ↦ Submodule.span S (N i : Set (M i))]
  refine iSup_le fun i ↦ (Submodule.map_span_le _ _ _).mpr fun v hv ↦ ?_
  rw [lof_eq_lof S R]
  exact Submodule.subset_span (lof_mem_piSubmodule_iff.mpr hv)

/-- The value of a linear map `f` on an element `x` of a direct sum is the sum of the values of `f`
on the components of `x`. -/
theorem linearMap_apply_eq_sum_support [DecidableEq ι] [∀ (i : ι) (m : M i), Decidable (m ≠ 0)]
    {P : Type*} [AddCommMonoid P] [Module R P] (f : (⨁ i, M i) →ₗ[R] P) (x : ⨁ i, M i) :
    f x = ∑ i ∈ DFinsupp.support x, f (DirectSum.lof R ι M i (x i)) := by
  conv_lhs => rw [← DirectSum.sum_support_of x, map_sum]
  simp only [DirectSum.lof_eq_of]

section Congr

variable {V V' : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V']
  (φ : V ≃ₗ[R] V') {N : Submodule R V} {N' : Submodule R V'} {S : ι → Submodule R V}
  {S' : ι → Submodule R V'}

/-- If `φ` carries `N` to `N'` and `S i` to `S' i` for every `i`, an isomorphism `N ≃ ⨁ i, S i`
gives an isomorphism `N' ≃ ⨁ i, S' i`. -/
def congrSubmodules (hN : N.map (φ : V →ₗ[R] V') = N')
    (hS : ∀ i, (S i).map (φ : V →ₗ[R] V') = S' i) (e : N ≃ₗ[R] ⨁ i, S i) : N' ≃ₗ[R] ⨁ i, S' i :=
  (φ.ofSubmodules N N' hN).symm.trans <| e.trans <|
    _root_.DirectSum.congrLinearEquiv fun i ↦ φ.ofSubmodules (S i) (S' i) (hS i)

/-- The components of the transported isomorphism are the images under `φ` of those of `e`. -/
@[simp]
theorem coe_congrSubmodules_apply (hN : N.map (φ : V →ₗ[R] V') = N')
    (hS : ∀ i, (S i).map (φ : V →ₗ[R] V') = S' i) (e : N ≃ₗ[R] ⨁ i, S i) (x : N') (i : ι) :
    (congrSubmodules φ hN hS e x i : V') = φ (e ((φ.ofSubmodules N N' hN).symm x) i) := by
  rw [congrSubmodules, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    _root_.DirectSum.coe_congrLinearEquiv, _root_.DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofSubmodules_apply]

/-- The inverse of the transported isomorphism on the summand `S' i`. -/
@[simp]
theorem coe_congrSubmodules_symm_lof [DecidableEq ι] (hN : N.map (φ : V →ₗ[R] V') = N')
    (hS : ∀ i, (S i).map (φ : V →ₗ[R] V') = S' i) (e : N ≃ₗ[R] ⨁ i, S i) (i : ι) (s : S' i) :
    ((congrSubmodules φ hN hS e).symm (DirectSum.lof R ι (fun i ↦ S' i) i s) : V') =
      φ (e.symm (DirectSum.lof R ι (fun i ↦ S i) i ((φ.ofSubmodules _ _ (hS i)).symm s))) := by
  have h : (_root_.DirectSum.congrLinearEquiv fun i ↦ φ.ofSubmodules (S i) (S' i) (hS i)).symm
      (DirectSum.lof R ι (fun i ↦ S' i) i s) =
        DirectSum.lof R ι (fun i ↦ S i) i ((φ.ofSubmodules _ _ (hS i)).symm s) := by
    rw [LinearEquiv.symm_apply_eq, _root_.DirectSum.coe_congrLinearEquiv, _root_.DirectSum.lmap_lof,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [congrSubmodules, LinearEquiv.trans_symm, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, h, LinearEquiv.symm_symm, LinearEquiv.ofSubmodules_apply]

end Congr

end DirectSum

end TauCeti
