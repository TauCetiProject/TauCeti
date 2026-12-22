/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence
import TauCeti.Data.Matrix.Mul

/-!
# Restricting homomorphisms and homotopies of type `DA` bimodules

A type `DA` bimodule `P` restricts to the generators satisfying a predicate `p` when no operation
leads from a generator satisfying `p` to one that does not (`TauCeti.TypeDAStructure.restrict`).
This file restricts homomorphisms and homotopies along with their source and target. Let `P` and
`P'` restrict along `p` and `p'`.

* **The differential of morphisms.** For a family `φ` of coefficient matrices from `P` to `P'` that
  does not lead from a generator satisfying `p` to one not satisfying `p'`, the differential of
  morphisms of the restricted family between the restricted bimodules is the restriction of the
  differential of morphisms of `φ`
  (`TauCeti.TypeDAStructure.morphismDifferential_restrict`). The composite terms only pass through
  generators satisfying `p` or `p'`: those through the others vanish by the closure of `P`, or by
  that of `φ`.
* **Homomorphisms and homotopies.** Hence a homomorphism `f : P → P'` with this closure property
  restricts to a homomorphism between the restrictions (`TauCeti.TypeDAHom.restrict`), and so does
  a homotopy (`TauCeti.TypeDAHom.Homotopy.restrict`).
* **Composites and identities.** Composites of homomorphisms with this closure property have it
  too (`TauCeti.TypeDAHom.comp_coeff_eq_zero_of_forall`), and so does the identity, whose
  off-diagonal coefficients vanish. Restricting commutes with composites, whose terms through
  generators not satisfying `p'` vanish (`TauCeti.TypeDAHom.restrict_comp`), and the restriction of
  the identity is the identity (`TauCeti.TypeDAHom.restrict_id`).

This is how the homomorphisms and homotopies induced on box tensor products pass to the box tensor
products over the idempotents, which are restrictions to the generators with matching idempotents
(`TauCeti.TypeDAStructure.boxTensorTypeDA`).

## Main definitions

* `TauCeti.TypeDAHom.restrict`: the restriction of a homomorphism of type `DA` bimodules.
* `TauCeti.TypeDAHom.Homotopy.restrict`: the restriction of a homotopy.

## Main results

* `TauCeti.TypeDAStructure.morphismDifferential_restrict`: the differential of morphisms of a
  restricted family.
* `TauCeti.TypeDAHom.restrict_comp`: restriction commutes with composites.
* `TauCeti.TypeDAHom.restrict_id`: the restriction of the identity is the identity.
-/

public section

open Finset

namespace TauCeti

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y Y' Y'' : Type*} [Fintype Y]
  [Fintype Y'] [Fintype Y''] {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}
  {P'' : TypeDAStructure dA dB ιB Y''} {p : Y → Prop} [DecidablePred p] {p' : Y' → Prop}
  [DecidablePred p'] {p'' : Y'' → Prop} [DecidablePred p'']
  {hp : ∀ n a y y₁, p y → ¬p y₁ → P.coeff n a y y₁ = 0}
  {hp' : ∀ n a y' y₁', p' y' → ¬p' y₁' → P'.coeff n a y' y₁' = 0}
  {hp'' : ∀ n a y'' y₁'', p'' y'' → ¬p'' y₁'' → P''.coeff n a y'' y₁'' = 0}

namespace TypeDAStructure

/-- **The differential of morphisms of a restricted family.** Let `P` and `P'` restrict to the
generators satisfying `p` and `p'`, and let `φ` be a family of coefficient matrices from `P` to
`P'` whose coefficients from a generator satisfying `p` to one not satisfying `p'` vanish. Then
the differential of morphisms of the restriction of `φ`, between the restrictions of `P` and
`P'`, is the restriction of the differential of morphisms of `φ`. -/
theorem morphismDifferential_restrict
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B))
    (hφ : ∀ n a y y', p y → ¬p' y' → φ n a y y' = 0) (n : ℕ) (a : Fin n → A)
    (y : {y // p y}) (y' : {y' // p' y'}) :
    (P.restrict p hp).morphismDifferential (P'.restrict p' hp')
        (fun k => (Matrix.submatrixLinearMap R Subtype.val Subtype.val).compMultilinearMap (φ k))
        n a y y' =
      P.morphismDifferential P' φ n a y y' := by
  -- The composite terms through generators not satisfying `p` or `p'` vanish.
  have hP (k : ℕ) (b : Fin k → A) (k' : ℕ) (b' : Fin k' → A) :
      (P.restrict p hp).coeff k b *
          (φ k' b').submatrix Subtype.val (Subtype.val : {y' // p' y'} → Y') =
        (P.coeff k b * φ k' b').submatrix Subtype.val Subtype.val := by
    rw [restrict_coeff_eq_submatrix,
      Matrix.submatrix_val_mul_of_forall (P.coeff k b) _ _ fun i j hi hj => hp _ _ i j hi hj]
  have hφ' (k : ℕ) (b : Fin k → A) (k' : ℕ) (b' : Fin k' → A) :
      (φ k b).submatrix (Subtype.val : {y // p y} → Y) Subtype.val *
          (P'.restrict p' hp').coeff k' b' =
        (φ k b * P'.coeff k' b').submatrix Subtype.val Subtype.val := by
    rw [restrict_coeff_eq_submatrix,
      Matrix.submatrix_val_mul_of_forall (φ k b) _ _ fun i j hi hj => hφ _ _ i j hi hj]
  simp only [morphismDifferential_def, LinearMap.compMultilinearMap_apply,
    Matrix.submatrixLinearMap_apply, hP, hφ', ungradedStasheffMul_compMultilinearMap,
    ungradedStasheffDiff_def, Matrix.add_apply, Matrix.sum_apply, Matrix.map_apply,
    Matrix.submatrix_apply]

end TypeDAStructure

namespace TypeDAHom

variable {U : TypeDAStructure dA dB ιB {y // p y}} {U' : TypeDAStructure dA dB ιB {y' // p' y'}}
  {U'' : TypeDAStructure dA dB ιB {y'' // p'' y''}}

/-! ### Composites do not leave the restricted generators -/

omit [DecidablePred p] [DecidablePred p'] [DecidablePred p''] in
/-- **Composites do not leave the restricted generators.** If no coefficient of `f : P → P'` leads
from a generator satisfying `p` to one not satisfying `p'`, and no coefficient of `g : P' → P''`
from a generator satisfying `p'` to one not satisfying `p''`, then no coefficient of `g ∘ f` leads
from a generator satisfying `p` to one not satisfying `p''`. -/
theorem comp_coeff_eq_zero_of_forall [CharP R 2] (hdB : IsUngradedDGAlgebra dB)
    {f : TypeDAHom P P'} {g : TypeDAHom P' P''}
    (hf : ∀ n a y y', p y → ¬p' y' → f.coeff n a y y' = 0)
    (hg : ∀ n a y' y'', p' y' → ¬p'' y'' → g.coeff n a y' y'' = 0) (n : ℕ) (a : Fin n → A)
    (y : Y) (y'' : Y'') (hy : p y) (hy'' : ¬p'' y'') : (g.comp f hdB).coeff n a y y'' = 0 := by
  rw [comp_coeff_apply, Matrix.sum_apply]
  refine sum_eq_zero fun k _ => Matrix.mul_apply.trans (sum_eq_zero fun y' _ => ?_)
  by_cases hy' : p' y'
  · rw [hg _ _ y' y'' hy' hy'', mul_zero]
  · rw [hf _ _ y y' hy hy', zero_mul]

/-! ### Restricting homomorphisms -/

section Restrict

variable (f : TypeDAHom P P')

/-- The **restriction of a homomorphism** `f : P → P'` of type `DA` bimodules to the restrictions
`U` and `U'` of `P` and `P'` to the generators satisfying `p` and `p'`
(`TauCeti.TypeDAStructure.restrict`), when no coefficient of `f` leads from a generator satisfying
`p` to one not satisfying `p'`: the coefficients of `f` between the generators satisfying `p` and
`p'`. The restrictions are given up to equalities `hU` and `hU'`, so that bimodules defined as
restrictions, such as the box tensor products over the idempotents, can be used directly. -/
def restrict (hU : P.restrict p hp = U) (hU' : P'.restrict p' hp' = U')
    (hf : ∀ n a y y', p y → ¬p' y' → f.coeff n a y y' = 0) : TypeDAHom U U' where
  coeff n := (Matrix.submatrixLinearMap R Subtype.val Subtype.val).compMultilinearMap (f.coeff n)
  idem_mul_coeff n a y y' := by
    subst hU
    simpa only [LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
      Matrix.submatrix_apply, TypeDAStructure.restrict_idem] using f.idem_mul_coeff n a y y'
  coeff_mul_idem n a y y' := by
    subst hU'
    simpa only [LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
      Matrix.submatrix_apply, TypeDAStructure.restrict_idem] using f.coeff_mul_idem n a y y'
  morphismDifferential_eq_zero n a := by
    subst hU hU'
    ext y y'
    rw [TypeDAStructure.morphismDifferential_restrict f.coeff hf, f.morphismDifferential_eq_zero,
      Matrix.zero_apply, Matrix.zero_apply]

variable {f} {hU : P.restrict p hp = U} {hU' : P'.restrict p' hp' = U'}
  {hU'' : P''.restrict p'' hp'' = U''} {hf : ∀ n a y y', p y → ¬p' y' → f.coeff n a y y' = 0}

@[simp]
theorem restrict_coeff (n : ℕ) (a : Fin n → A) (y : {y // p y}) (y' : {y' // p' y'}) :
    (f.restrict hU hU' hf).coeff n a y y' = f.coeff n a y y' := by
  simp only [restrict, LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
    Matrix.submatrix_apply]

/-- The coefficient matrices of a restricted homomorphism are submatrices of those of the
homomorphism. -/
theorem restrict_coeff_eq_submatrix (n : ℕ) (a : Fin n → A) :
    (f.restrict hU hU' hf).coeff n a = (f.coeff n a).submatrix Subtype.val Subtype.val := by
  ext y y'
  rw [restrict_coeff, Matrix.submatrix_apply]

/-- **Restriction commutes with composites.** For homomorphisms `f : P → P'` and `g : P' → P''`
restricting along `p`, `p'` and `p''`, the composite of the restrictions is the restriction of the
composite: its terms through generators of `P'` not satisfying `p'` vanish, since `f` does not
reach them from a generator satisfying `p`. -/
theorem restrict_comp [CharP R 2] (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'')
    (hg : ∀ n a y' y'', p' y' → ¬p'' y'' → g.coeff n a y' y'' = 0) :
    (g.restrict hU' hU'' hg).comp (f.restrict hU hU' hf) hdB =
      (g.comp f hdB).restrict hU hU'' (comp_coeff_eq_zero_of_forall hdB hf hg) := by
  ext n a y y''
  rw [comp_coeff_apply, restrict_coeff, comp_coeff_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [restrict_coeff_eq_submatrix, restrict_coeff_eq_submatrix,
    ← Matrix.submatrix_val_mul_of_forall _ _ _ fun i j hi hj => hf _ _ i j hi hj,
    Matrix.submatrix_apply]

/-- **The restriction of the identity is the identity.** -/
@[simp]
theorem restrict_id [DecidableEq Y] [CharP R 2] (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) :
    (id P hι hdι).restrict hU hU
        (fun _ _ _ _ hy hy' => id_coeff_apply_eq_zero_of_ne P hι hdι _ _ fun h => hy' (h ▸ hy)) =
      id U hι hdι := by
  subst hU
  ext n a y y'
  simp only [restrict_coeff, id_coeff_apply, TypeDAStructure.restrict_idem]
  split_ifs
  · simp [Matrix.diagonal_apply, Subtype.ext_iff]
  · rfl

end Restrict

/-! ### Restricting homotopies -/

namespace Homotopy

variable {f g : TypeDAHom P P'} {hU : P.restrict p hp = U} {hU' : P'.restrict p' hp' = U'}
  {hf : ∀ n a y y', p y → ¬p' y' → f.coeff n a y y' = 0}
  {hg : ∀ n a y y', p y → ¬p' y' → g.coeff n a y y' = 0} (H : f.Homotopy g)

/-- The **restriction of a homotopy** `H` between homomorphisms `f` and `g` from `P` to `P'`, when
no coefficient of `H` leads from a generator satisfying `p` to one not satisfying `p'`: a homotopy
between the restrictions of `f` and `g` (`TauCeti.TypeDAHom.restrict`), with the coefficients of `H`
between the generators satisfying `p` and `p'`. -/
def restrict (hH : ∀ n a y y', p y → ¬p' y' → H.coeff n a y y' = 0) :
    (f.restrict hU hU' hf).Homotopy (g.restrict hU hU' hg) where
  coeff n := (Matrix.submatrixLinearMap R Subtype.val Subtype.val).compMultilinearMap (H.coeff n)
  idem_mul_coeff n a y y' := by
    subst hU
    simpa only [LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
      Matrix.submatrix_apply, TypeDAStructure.restrict_idem] using H.idem_mul_coeff n a y y'
  coeff_mul_idem n a y y' := by
    subst hU'
    simpa only [LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
      Matrix.submatrix_apply, TypeDAStructure.restrict_idem] using H.coeff_mul_idem n a y y'
  morphismDifferential_eq n a := by
    ext y y'
    have h := TypeDAStructure.morphismDifferential_restrict (hp := hp) (hp' := hp') H.coeff hH n a
      y y'
    subst hU hU'
    rw [h, H.morphismDifferential_eq, Matrix.add_apply, Matrix.add_apply, TypeDAHom.restrict_coeff,
      TypeDAHom.restrict_coeff]

@[simp]
theorem restrict_coeff {hH : ∀ n a y y', p y → ¬p' y' → H.coeff n a y y' = 0} (n : ℕ)
    (a : Fin n → A) (y : {y // p y}) (y' : {y' // p' y'}) :
    (H.restrict (hU := hU) (hU' := hU') (hf := hf) (hg := hg) hH).coeff n a y y' =
      H.coeff n a y y' := by
  simp only [restrict, LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
    Matrix.submatrix_apply]

end Homotopy

end TypeDAHom

end TauCeti
