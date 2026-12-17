/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.DirectSum
public import TauCeti.Algebra.Lie.Basic

/-!
# External direct sums of Lie modules

This file supplements `Mathlib/Algebra/Lie/DirectSum.lean`, which puts a Lie module structure on an
external direct sum `⨁ i, Pᵢ` and provides the inclusion `DirectSum.lieModuleOf` and the projection
`DirectSum.lieModuleComponent` as morphisms of Lie modules. Those two come with no application
lemmas; the ones saying they are the underlying `DirectSum.of` and evaluation are recorded here, so
that no consumer has to unfold either definition.

They are what makes the **morphism space additive over a direct sum in its target**: a morphism
from a Lie module `S` into a finite external direct sum is the family of its components, and a
finite family of components reassembles to the element it came from. That is
`TauCeti.LieModule.lieModuleHomDirectSumEquiv`. In its *source* the morphism space is additive over
any external direct sum: by the universal property `DirectSum.toModule`, a morphism out of `⨁ i, Pᵢ`
is the family of its restrictions to the summands (`TauCeti.LieModule.directSumLieModuleHomEquiv`).

The file also refines the two ways an external direct sum is transported to Mathlib's Lie module
structure: along a family of morphisms of the summands (`DirectSum.lieModuleMap`, refining
`DirectSum.lmap`, and `DirectSum.lieModuleEquivCongrRight`, refining
`DirectSum.congrLinearEquiv`) and along an equivalence of the index type
(`DirectSum.lieModuleEquivCongrLeft`, refining `DirectSum.lequivCongrLeft`). The bracket acts
summand by summand, so in each case the only thing to check is that Mathlib's underlying linear map
is equivariant; the `_toLinearMap` and `_toLinearEquiv` lemmas record which map that is, so that
Mathlib's API for it stays reachable.

## Main definitions

* `TauCeti.LieModule.lieModuleHomDirectSumEquiv`: **the morphism space is additive over a direct
  sum in its target**, `(S →ₗ⁅R,L⁆ ⨁ i, Pᵢ) ≃ₗ[R] Π i, (S →ₗ⁅R,L⁆ Pᵢ)`.
* `TauCeti.LieModule.directSumLieModuleHomEquiv`: **the morphism space is additive over a direct
  sum in its source**, `((⨁ i, Pᵢ) →ₗ⁅R,L⁆ S) ≃ₗ[R] Π i, (Pᵢ →ₗ⁅R,L⁆ S)`.
* `DirectSum.lieModuleMap` and `DirectSum.lieModuleEquivCongrRight`: a family of morphisms,
  respectively of equivalences, of the summands acts on the external direct sum.
* `DirectSum.lieModuleEquivCongrLeft`: **reindexing an external direct sum of Lie modules** along
  an equivalence of index types.

## Main results

* `DirectSum.lieModuleOf_apply` and `DirectSum.lieModuleComponent_apply`: the inclusion and the
  projection of an external direct sum of Lie modules are `DirectSum.of` and evaluation.
* `DirectSum.lof_lie`: the linear inclusion `DirectSum.lof` of a summand commutes with the Lie
  action.
* `DirectSum.isNilpotent_toEnd_iff`: an element acts nilpotently on a finite external direct sum
  exactly when it acts nilpotently on every summand.

## Applications

Additivity of the morphism space is the ingredient that `TauCeti/Algebra/Lie/Schur.lean` names as
missing from its dimension form of Schur's lemma, and with which
`TauCeti/Algebra/Lie/Multiplicity.lean` reads a multiplicity off `dim_K (S →ₗ⁅K,L⁆ M)`. The
transport definitions are what regroup a decomposition of a module into irreducibles by isomorphism
type, in `TauCeti/Algebra/Lie/Submodule/DirectSum.lean`.
-/

public section

open scoped DirectSum

universe u v w w₁ w₂ w₃ w₄

namespace DirectSum

/-- The ranges of the linear summand inclusions span the external direct sum. -/
theorem iSup_range_lof (R : Type u) (ι : Type w₂) (P : ι → Type w₁)
    [Semiring R] [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)] [DecidableEq ι] :
    (⨆ i, LinearMap.range (lof R ι P i)) = ⊤ := by
  simpa only [lof] using (DFinsupp.iSup_range_lsingle (R := R) (M := P))

section LieModules

variable (R : Type u) (ι : Type w₂) (L : Type v) (P : ι → Type w₁)
variable [CommRing R] [LieRing L]
variable [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable [∀ i, LieRingModule L (P i)]

/-- The inclusion of a summand into an external direct sum of Lie modules is `DirectSum.of`. -/
@[simp]
theorem lieModuleOf_apply [DecidableEq ι] (i : ι) (x : P i) :
    lieModuleOf R ι L P i x = of P i x :=
  (rfl)

/-- The underlying linear map of a Lie module inclusion is the linear direct-sum inclusion. -/
@[simp]
theorem lieModuleOf_toLinearMap [DecidableEq ι] (i : ι) :
    (lieModuleOf R ι L P i : P i →ₗ[R] ⨁ i, P i) = lof R ι P i := by
  ext x
  rw [LieModuleHom.coe_toLinearMap, lieModuleOf_apply, lof_eq_of]

/-- **The inclusion of a summand commutes with the Lie action**: `DirectSum.lof` is the underlying
linear map of the Lie module morphism `DirectSum.lieModuleOf`. -/
@[simp]
theorem lof_lie [DecidableEq ι] (i : ι) (x : L) (m : P i) :
    lof R ι P i ⁅x, m⁆ = ⁅x, lof R ι P i m⁆ :=
  (lieModuleOf R ι L P i).map_lie x m

/-- The ranges of the Lie module summand inclusions span the external direct sum. -/
theorem iSup_range_lieModuleOf_eq_top [DecidableEq ι] :
    (⨆ i, LinearMap.range (lieModuleOf R ι L P i : P i →ₗ[R] ⨁ i, P i)) = ⊤ := by
  simp only [lieModuleOf_toLinearMap]
  exact iSup_range_lof R ι P

/-- The projection of an external direct sum of Lie modules onto a summand is evaluation. -/
@[simp]
theorem lieModuleComponent_apply (i : ι) (x : ⨁ i, P i) :
    lieModuleComponent R ι L P i x = x i :=
  (rfl)

end LieModules

section Nilpotent

variable {R : Type u} {L : Type v} {ι : Type w₂} [CommRing R] [LieRing L] [LieAlgebra R L]
variable {P : ι → Type w₁} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  [∀ i, LieRingModule L (P i)] [∀ i, LieModule R L (P i)]

open LieModule in
/-- **An element acts nilpotently on a finite external direct sum of Lie modules exactly when it
acts nilpotently on every summand.** The action is summand by summand, so a power of it vanishes on
the sum exactly when it vanishes on each summand, and finitely many summands have a common
vanishing power. -/
theorem isNilpotent_toEnd_iff [Finite ι] {x : L} :
    IsNilpotent (toEnd R L (⨁ i, P i) x) ↔ ∀ i, IsNilpotent (toEnd R L (P i) x) := by
  classical
  refine ⟨fun ⟨n, hn⟩ i => ⟨n, LinearMap.ext fun m => of_injective (β := P) i ?_⟩, fun h => ?_⟩
  · rw [← lieModuleOf_apply R ι L P i, ← toEnd_pow_apply_map, hn]
    simp
  · choose n hn using h
    have := Fintype.ofFinite ι
    refine ⟨∑ i, n i, LinearMap.ext fun m => DFinsupp.ext fun i => ?_⟩
    have h' := toEnd_pow_apply_map (lieModuleComponent R ι L P i) (∑ i, n i) x m
    rw [lieModuleComponent_apply, lieModuleComponent_apply,
      pow_eq_zero_of_le (Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i))
        (hn i)] at h'
    simpa using h'.symm

end Nilpotent

section Transport

variable {R : Type u} {L : Type v} {ι : Type w₂} {κ : Type w₃}
variable [CommRing R] [LieRing L]
variable {P : ι → Type w₁} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  [∀ i, LieRingModule L (P i)]
variable {Q : ι → Type w₄} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
  [∀ i, LieRingModule L (Q i)]

/-- **A family of morphisms of the summands, as a morphism of the external direct sums.** Its
underlying linear map is Mathlib's `DirectSum.lmap`, so it acts componentwise; the bracket does
too, which is all that equivariance needs. -/
def lieModuleMap (f : ∀ i, P i →ₗ⁅R,L⁆ Q i) : (⨁ i, P i) →ₗ⁅R,L⁆ ⨁ i, Q i :=
  { lmap fun i ↦ (f i : P i →ₗ[R] Q i) with
    map_lie' := by
      intro x m
      ext i
      simp [lie_module_bracket_apply] }

/-- The underlying linear map of a family of morphisms of the summands is Mathlib's
`DirectSum.lmap`, which is how its API is reached. -/
@[simp]
theorem lieModuleMap_toLinearMap (f : ∀ i, P i →ₗ⁅R,L⁆ Q i) :
    (lieModuleMap f : (⨁ i, P i) →ₗ[R] ⨁ i, Q i) = lmap fun i ↦ (f i : P i →ₗ[R] Q i) :=
  (rfl)

@[simp]
theorem lieModuleMap_apply (f : ∀ i, P i →ₗ⁅R,L⁆ Q i) (x : ⨁ i, P i) (i : ι) :
    lieModuleMap f x i = f i (x i) :=
  (rfl)

/-- **A family of equivalences of the summands, as an equivalence of the external direct sums.**
Its underlying linear equivalence is Mathlib's `DirectSum.congrLinearEquiv`, whose inverse is
already the family of inverses; equivariance is that of the underlying `DirectSum.lieModuleMap`. -/
def lieModuleEquivCongrRight (e : ∀ i, P i ≃ₗ⁅R,L⁆ Q i) : (⨁ i, P i) ≃ₗ⁅R,L⁆ ⨁ i, Q i :=
  { congrLinearEquiv fun i ↦ (e i : P i ≃ₗ[R] Q i) with
    map_lie' := (lieModuleMap fun i ↦ (e i : P i →ₗ⁅R,L⁆ Q i)).map_lie' }

/-- The underlying linear equivalence of a family of equivalences of the summands is Mathlib's
`DirectSum.congrLinearEquiv`, which is how its API is reached. -/
@[simp]
theorem lieModuleEquivCongrRight_toLinearEquiv (e : ∀ i, P i ≃ₗ⁅R,L⁆ Q i) :
    (lieModuleEquivCongrRight e : (⨁ i, P i) ≃ₗ[R] ⨁ i, Q i)
      = congrLinearEquiv fun i ↦ (e i : P i ≃ₗ[R] Q i) :=
  (rfl)

@[simp]
theorem lieModuleEquivCongrRight_apply (e : ∀ i, P i ≃ₗ⁅R,L⁆ Q i) (x : ⨁ i, P i) (i : ι) :
    lieModuleEquivCongrRight e x i = e i (x i) :=
  (rfl)

/-- The inverse of a family of equivalences of the summands is the family of inverses. -/
@[simp]
theorem lieModuleEquivCongrRight_symm (e : ∀ i, P i ≃ₗ⁅R,L⁆ Q i) :
    (lieModuleEquivCongrRight e).symm = lieModuleEquivCongrRight fun i ↦ (e i).symm :=
  (rfl)

variable (R L) in
/-- **Reindexing an external direct sum of Lie modules** along an equivalence of index types. Its
underlying linear equivalence is Mathlib's `DirectSum.lequivCongrLeft`. -/
def lieModuleEquivCongrLeft (h : ι ≃ κ) : (⨁ i, P i) ≃ₗ⁅R,L⁆ ⨁ k, P (h.symm k) :=
  { lequivCongrLeft R h with
    map_lie' := by
      intro x m
      ext k
      simp [lequivCongrLeft_apply, lie_module_bracket_apply] }

variable (R L) in
/-- The underlying linear equivalence of a reindexing is Mathlib's `DirectSum.lequivCongrLeft`,
which is how its API is reached. -/
@[simp]
theorem lieModuleEquivCongrLeft_toLinearEquiv (h : ι ≃ κ) :
    (lieModuleEquivCongrLeft R L (P := P) h : (⨁ i, P i) ≃ₗ[R] ⨁ k, P (h.symm k))
      = lequivCongrLeft R h :=
  (rfl)

variable (R L) in
@[simp]
theorem lieModuleEquivCongrLeft_apply (h : ι ≃ κ) (x : ⨁ i, P i) (k : κ) :
    lieModuleEquivCongrLeft R L (P := P) h x k = x (h.symm k) :=
  lequivCongrLeft_apply R h x k

end Transport

end DirectSum

namespace TauCeti.LieModule

section Additivity

variable {R : Type u} {L : Type v} {ι : Type w₂} [DecidableEq ι] [Fintype ι]
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable (R L)
variable (S : Type w) [AddCommGroup S] [Module R S] [LieRingModule L S] [_root_.LieModule R L S]
variable (P : ι → Type w₁) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  [∀ i, LieRingModule L (P i)] [∀ i, _root_.LieModule R L (P i)]

/-- **The morphism space is additive over a direct sum in its target.** A morphism from `S` into a
finite external direct sum of Lie modules is the family of its components, and conversely a family
of morphisms assembles to one; this is an isomorphism of `R`-modules. -/
def lieModuleHomDirectSumEquiv :
    (S →ₗ⁅R,L⁆ ⨁ i, P i) ≃ₗ[R] Π i, (S →ₗ⁅R,L⁆ P i) where
  toFun f i := (DirectSum.lieModuleComponent R ι L P i).comp f
  map_add' _ _ := by ext i s; simp
  map_smul' _ _ := by ext i s; simp
  invFun g := ∑ i, (DirectSum.lieModuleOf R ι L P i).comp (g i)
  left_inv f := by
    refine LieModuleHom.ext fun s ↦ ?_
    rw [_root_.sum_apply]
    simp only [_root_.LieModuleHom.comp_apply, DirectSum.lieModuleOf_apply,
      DirectSum.lieModuleComponent_apply]
    exact _root_.DirectSum.sum_univ_of (f s)
  right_inv g := by
    refine funext fun j ↦ LieModuleHom.ext fun s ↦ ?_
    rw [_root_.LieModuleHom.comp_apply, _root_.sum_apply]
    simp only [_root_.LieModuleHom.comp_apply, DirectSum.lieModuleOf_apply,
      DirectSum.lieModuleComponent_apply]
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · exact fun b _ hb ↦ _root_.DirectSum.of_eq_of_ne _ _ _ (Ne.symm hb)
    · simp

omit [_root_.LieModule R L S] in
@[simp]
theorem lieModuleHomDirectSumEquiv_apply (f : S →ₗ⁅R,L⁆ ⨁ i, P i) (i : ι) (s : S) :
    lieModuleHomDirectSumEquiv R L S P f i s = f s i :=
  (rfl)

omit [_root_.LieModule R L S] in
@[simp]
theorem lieModuleHomDirectSumEquiv_symm_apply (g : Π i, (S →ₗ⁅R,L⁆ P i)) (s : S) :
    (lieModuleHomDirectSumEquiv R L S P).symm g s
      = ∑ i, _root_.DirectSum.of P i (g i s) := by
  simp [lieModuleHomDirectSumEquiv]

end Additivity

section SourceAdditivity

variable {R : Type u} {L : Type v} {ι : Type w₂} [DecidableEq ι]
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable (R L)
variable (P : ι → Type w₁) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  [∀ i, LieRingModule L (P i)]
variable (S : Type w) [AddCommGroup S] [Module R S] [LieRingModule L S] [_root_.LieModule R L S]

/-- **The morphism space is additive over a direct sum in its source.** A morphism out of an
external direct sum of Lie modules is the family of its restrictions to the summands; this is an
isomorphism of `R`-modules. -/
def directSumLieModuleHomEquiv :
    ((⨁ i, P i) →ₗ⁅R,L⁆ S) ≃ₗ[R] Π i, (P i →ₗ⁅R,L⁆ S) where
  toFun f i := f.comp (DirectSum.lieModuleOf R ι L P i)
  map_add' _ _ := by ext i p; simp
  map_smul' _ _ := by ext i p; simp
  invFun g :=
    { toLinearMap := DirectSum.toModule R ι S fun i ↦ (g i : P i →ₗ[R] S)
      map_lie' := fun {x m} ↦ by
        induction m using DirectSum.induction_on with
        | zero => simp
        | of i p =>
          simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
          rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_lie, DirectSum.toModule_lof,
            DirectSum.toModule_lof]
          exact (g i).map_lie x p
        | add m n hm hn =>
          simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom] at hm hn ⊢
          rw [lie_add, map_add, map_add, hm, hn, lie_add] }
  left_inv f := by
    refine LieModuleHom.ext fun x ↦ ?_
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i p => simp [← DirectSum.lof_eq_of R]
    | add m n hm hn => rw [map_add, hm, hn, map_add]
  right_inv g := by
    ext j p
    simp [← DirectSum.lof_eq_of R]

@[simp]
theorem directSumLieModuleHomEquiv_apply (f : (⨁ i, P i) →ₗ⁅R,L⁆ S) (i : ι) (p : P i) :
    directSumLieModuleHomEquiv R L P S f i p = f (DirectSum.of P i p) :=
  (rfl)

@[simp]
theorem directSumLieModuleHomEquiv_symm_apply_of (g : Π i, (P i →ₗ⁅R,L⁆ S)) (i : ι) (p : P i) :
    (directSumLieModuleHomEquiv R L P S).symm g (DirectSum.of P i p) = g i p := by
  simp [directSumLieModuleHomEquiv, ← DirectSum.lof_eq_of R]

end SourceAdditivity

end TauCeti.LieModule
