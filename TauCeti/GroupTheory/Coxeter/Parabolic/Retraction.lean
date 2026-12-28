/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Basic

/-!
# Killing the nodes outside a standard parabolic subgroup with even edges

Let `cs : CoxeterSystem N W` be a Coxeter system on `B'`, `cs' : CoxeterSystem M W'` one on `B`, and
`f : B → B'` a map with `M i j = N (f i) (f j)`, so that `cs'.parabolicHom cs hf : W' →* W` maps
`W'` onto the standard parabolic subgroup of the nodes in the range of `f`. Suppose that every edge
from a node outside the range of `f` to a node in it is even or infinite,
`Even (N j (f i))` for `j ∉ Set.range f` (the exponent `0` encodes an infinite edge). Then sending
the generator at `f i` to the simple reflection `sᵢ` of `cs'` and the generators outside the range
of `f` to `1` respects the relations of `N`, so it defines a homomorphism
`CoxeterSystem.parabolicRetraction : W →* W'`. It is a left inverse of `cs'.parabolicHom cs hf`,
and its kernel is the normal closure of the generators outside the range of `f`. So `W` is the
semidirect product of that normal closure by `W'`.

The map `f` is injective, since `M i j = 1` only for `i = j`.

## Main definitions

* `CoxeterSystem.parabolicRetraction`: the retraction killing the generators outside the range of
  `f`.

## Main results

* `CoxeterSystem.parabolicRetraction_parabolicHom`: it is a left inverse of the inclusion.
* `CoxeterSystem.ker_parabolicRetraction`: its kernel is the normal closure of the generators
  outside the range of `f`.
-/

public section

namespace CoxeterSystem

variable {B B' W W' : Type*} [Group W] [Group W'] {M : CoxeterMatrix B} {N : CoxeterMatrix B'}
  (cs : CoxeterSystem N W) (cs' : CoxeterSystem M W') {f : B → B'}
  (hf : ∀ i j, M i j = N (f i) (f j)) (heven : ∀ i, ∀ j ∉ Set.range f, Even (N j (f i)))

include hf in
/-- A map of index types along which the Coxeter matrices agree is injective. -/
private theorem injective_of_forall_eq : Function.Injective f := by
  intro i j h
  by_contra hne
  exact M.off_diagonal i j hne (by rw [hf, h, N.diagonal])

/-- The images of the simple reflections under the retraction: `sᵢ` at `f i`, and `1` outside the
range of `f`. -/
private noncomputable def retractionFun (f : B → B') : B' → W' :=
  Function.extend f cs'.simple 1

include hf in
private theorem retractionFun_apply (i : B) : retractionFun cs' f (f i) = cs'.simple i :=
  (injective_of_forall_eq hf).extend_apply _ _ i

private theorem retractionFun_of_notMem {j : B'} (hj : j ∉ Set.range f) :
    retractionFun cs' f j = 1 :=
  Function.extend_apply' _ _ _ hj

include hf heven in
/-- Sending the generator at `f i` to `sᵢ` and the generators outside the range of `f` to `1`
respects the Coxeter relations of `N`, when every edge from a node outside the range of `f` to a
node in it is even or infinite. -/
private theorem isLiftable_retractionFun : N.IsLiftable (retractionFun cs' f) := by
  have hpow (i : B) {j : B'} (hj : j ∉ Set.range f) : cs'.simple i ^ N j (f i) = 1 := by
    obtain ⟨k, hk⟩ := heven i j hj
    rw [hk, ← two_mul, pow_mul, cs'.simple_sq, one_pow]
  intro j j'
  by_cases hj : j ∈ Set.range f <;> by_cases hj' : j' ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    obtain ⟨i', rfl⟩ := hj'
    simp [retractionFun_apply cs' hf, ← hf]
  · obtain ⟨i, rfl⟩ := hj
    simpa [retractionFun_apply cs' hf, retractionFun_of_notMem cs' hj', N.symmetric] using
      hpow i hj'
  · obtain ⟨i', rfl⟩ := hj'
    simpa [retractionFun_apply cs' hf, retractionFun_of_notMem cs' hj] using hpow i' hj
  · simp [retractionFun_of_notMem cs' hj, retractionFun_of_notMem cs' hj']

/-- **The retraction killing the nodes outside the range of `f`**: the homomorphism `W →* W'`
sending the generator at `f i` to `sᵢ` and the generators outside the range of `f` to `1`, when
every edge from a node outside the range of `f` to a node in it is even or infinite. It is a left
inverse of the inclusion `cs'.parabolicHom cs hf`
(`CoxeterSystem.parabolicRetraction_parabolicHom`), and its kernel is the normal closure of the
generators outside the range of `f` (`CoxeterSystem.ker_parabolicRetraction`). -/
noncomputable def parabolicRetraction : W →* W' :=
  cs.lift ⟨_, isLiftable_retractionFun cs' hf heven⟩

/-- The retraction sends the generator at `f i` to `sᵢ`. -/
@[simp]
theorem parabolicRetraction_simple (i : B) :
    cs.parabolicRetraction cs' hf heven (cs.simple (f i)) = cs'.simple i := by
  rw [parabolicRetraction, lift_apply_simple, retractionFun_apply cs' hf]

/-- The retraction kills the generators outside the range of `f`. -/
theorem parabolicRetraction_simple_of_notMem {j : B'} (hj : j ∉ Set.range f) :
    cs.parabolicRetraction cs' hf heven (cs.simple j) = 1 := by
  rw [parabolicRetraction, lift_apply_simple, retractionFun_of_notMem cs' hj]

/-- **The retraction is a left inverse of the inclusion** of `W'` onto the standard parabolic
subgroup of the range of `f`. -/
@[simp]
theorem parabolicRetraction_parabolicHom (w : W') :
    cs.parabolicRetraction cs' hf heven (cs'.parabolicHom cs hf w) = w := by
  have h : (cs.parabolicRetraction cs' hf heven).comp (cs'.parabolicHom cs hf) = MonoidHom.id _ :=
    cs'.ext_simple fun i ↦ by simp [parabolicHom_simple]
  exact DFunLike.congr_fun h w

/-- **The kernel of the retraction is the normal closure of the generators outside the range of
`f`.** Together with `CoxeterSystem.parabolicRetraction_parabolicHom`, this exhibits `W` as the
semidirect product of that normal closure by `W'`. -/
theorem ker_parabolicRetraction :
    (cs.parabolicRetraction cs' hf heven).ker =
      Subgroup.normalClosure (cs.simple '' (Set.range f)ᶜ) := by
  set K := Subgroup.normalClosure (cs.simple '' (Set.range f)ᶜ)
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.normalClosure_le_normal ?_)
  · -- the quotient map by `K` factors through the retraction
    have h : ((QuotientGroup.mk' K).comp (cs'.parabolicHom cs hf)).comp
        (cs.parabolicRetraction cs' hf heven) = QuotientGroup.mk' K := by
      refine cs.ext_simple fun j ↦ ?_
      by_cases hj : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hj
        simp [parabolicHom_simple]
      · simp only [MonoidHom.comp_apply, parabolicRetraction_simple_of_notMem _ _ _ _ hj, map_one]
        exact ((QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure (Set.mem_image_of_mem _ hj))).symm
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, ← h]
    simp [MonoidHom.mem_ker.1 hg]
  · rintro _ ⟨j, hj, rfl⟩
    exact parabolicRetraction_simple_of_notMem _ _ _ _ hj

end CoxeterSystem
