/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.Determinant.Line
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange

/-!
# Extension of scalars of determinant lines

For a commutative `R`-algebra `S` and a free `R`-module `V`, extension of scalars of the
determinant line `det V = ⋀ⁿ V`, `n = dim V` (`TauCeti.detLine`), is the determinant line of the
extension of scalars:
`S ⊗[R] det V ≃ det (S ⊗[R] V)`, `s ⊗ (v₁ ∧ ⋯ ∧ vₙ) ↦ s • (1 ⊗ v₁) ∧ ⋯ ∧ (1 ⊗ vₙ)`
(`TauCeti.detLineBaseChangeEquiv`), naturally in `V` for the maps of determinant lines
`LinearMap.detLineMap` induced by linear maps between modules of the same rank. In rank zero it is
compatible with the identifications of both lines with the scalars, so it carries the empty
generator `1 ⊗ 1` to the empty generator
(`TauCeti.detLineEquivOfFinrankEqZero_detLineBaseChangeEquiv_tmul`).

This is the operation through which a rational determinant line, for instance that of a space of
indecomposable cohomology classes, is compared with real and complex ones: a rational line
realifies and complexifies to the line of the scalar-extended space.

## Main definitions

* `TauCeti.detLineBaseChangeEquiv S V`: the isomorphism `S ⊗[R] det V ≃ det (S ⊗[R] V)`.
* `LinearEquiv.detLineBaseChange e`: for an identification `e : S ⊗[R] V ≃ U`, the isomorphism
  `S ⊗[R] det V ≃ det U`, the form in which the base change of a specific space (cotangent
  spaces, indecomposables) is usually met.

## Main results

* `TauCeti.detLineBaseChangeEquiv_tmul_ιMulti`: its value on exterior products.
* `TauCeti.detLineBaseChangeEquiv_baseChange_detLineMap`: naturality of the base-change
  isomorphism.
* `TauCeti.detLineEquivOfFinrankEqZero_detLineBaseChangeEquiv_tmul`: in rank zero it preserves the
  empty generator.
* `LinearEquiv.detLineBaseChange_tmul_ιMulti`,
  `LinearEquiv.coe_detLineBaseChange_tmul_of_coe_eq_ιMulti`,
  `LinearEquiv.detLineEquivOfFinrankEqZero_detLineBaseChange_tmul`: the value of
  `LinearEquiv.detLineBaseChange e` on exterior products of generators, in the exterior algebra on
  an exterior product indexed by any `Fin n`, and on the empty generator in rank zero.
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S] [StrongRankCondition R]
  [StrongRankCondition S] (V : Type*) [AddCommGroup V] [Module R V] [Module.Free R V]
  {W : Type*} [AddCommGroup W] [Module R W] [Module.Free R W]

/-- **Determinant lines commute with extension of scalars**: for a free `R`-module `V` and a
commutative `R`-algebra `S`, the isomorphism `S ⊗[R] det V ≃ det (S ⊗[R] V)` sending
`s ⊗ (v₁ ∧ ⋯ ∧ vₙ)` to `s • (1 ⊗ v₁) ∧ ⋯ ∧ (1 ⊗ vₙ)` (`TauCeti.detLineBaseChangeEquiv_tmul_ιMulti`).
-/
def detLineBaseChangeEquiv : S ⊗[R] detLine R V ≃ₗ[S] detLine S (S ⊗[R] V) :=
  (exteriorPower.baseChangeEquiv R V S _).trans
    (LinearEquiv.ofEq _ _ (congrArg (⋀[S]^· (S ⊗[R] V)) (finrank_baseChange (R := S)).symm))

variable {S V}

/-- In the exterior algebra, `TauCeti.detLineBaseChangeEquiv` is the extension of scalars of
exterior algebras `ExteriorAlgebra.baseChangeEquiv`. -/
@[simp]
theorem coe_detLineBaseChangeEquiv_tmul (s : S) (x : detLine R V) :
    (detLineBaseChangeEquiv S V (s ⊗ₜ[R] x) : ExteriorAlgebra S (S ⊗[R] V)) =
      ExteriorAlgebra.baseChangeEquiv R V S (s ⊗ₜ[R] (x : ExteriorAlgebra R V)) := by
  rw [detLineBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact exteriorPower.coe_baseChangeEquiv_tmul S _ s x

/-- `TauCeti.detLineBaseChangeEquiv` sends `s ⊗ (v₁ ∧ ⋯ ∧ vₙ)` to `s • (1 ⊗ v₁) ∧ ⋯ ∧ (1 ⊗ vₙ)`,
for an element of the determinant line given in the exterior algebra as an exterior product
indexed by any `Fin n`. -/
theorem coe_detLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti (s : S) {x : detLine R V} {n : ℕ}
    {v : Fin n → V} (hx : (x : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R n v) :
    (detLineBaseChangeEquiv S V (s ⊗ₜ[R] x) : ExteriorAlgebra S (S ⊗[R] V)) =
      s • ExteriorAlgebra.ιMulti S n fun i => (1 : S) ⊗ₜ[R] v i := by
  rw [coe_detLineBaseChangeEquiv_tmul, hx, ← AlgEquiv.eq_symm_apply, map_smul,
    ExteriorAlgebra.baseChangeEquiv_symm_ιMulti_tmul R V S (fun _ => (1 : S)),
    Finset.prod_const_one, smul_tmul', smul_eq_mul, mul_one]

/-- `TauCeti.detLineBaseChangeEquiv` sends `s ⊗ (v₁ ∧ ⋯ ∧ vₙ)` to `s • (1 ⊗ v₁) ∧ ⋯ ∧ (1 ⊗ vₙ)`,
with the family reindexed along `dim_S (S ⊗ V) = dim_R V`. -/
@[simp]
theorem detLineBaseChangeEquiv_tmul_ιMulti (s : S) (v : Fin (finrank R V) → V) :
    detLineBaseChangeEquiv S V (s ⊗ₜ[R] exteriorPower.ιMulti R _ v) =
      s • exteriorPower.ιMulti S _
        ((fun i => (1 : S) ⊗ₜ[R] v i) ∘ Fin.cast (finrank_baseChange (R := S))) := by
  rw [detLineBaseChangeEquiv, LinearEquiv.trans_apply, exteriorPower.baseChangeEquiv_tmul_ιMulti,
    map_smul, exteriorPower.ofEq_ιMulti (finrank_baseChange (R := S)).symm]

/-- **Naturality of `TauCeti.detLineBaseChangeEquiv`**: extending scalars of the map of determinant
lines induced by `f` gives the map induced by the extension of scalars of `f`. -/
theorem detLineBaseChangeEquiv_baseChange_detLineMap (f : V →ₗ[R] W)
    (h : finrank R V = finrank R W) (h' : finrank S (S ⊗[R] V) = finrank S (S ⊗[R] W)) :
    (detLineBaseChangeEquiv S W).toLinearMap ∘ₗ (f.detLineMap h).baseChange S =
      (f.baseChange S).detLineMap h' ∘ₗ (detLineBaseChangeEquiv S V).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun s x => Subtype.ext ?_
  simp [ExteriorAlgebra.map_baseChange_baseChangeEquiv]

/-- **Extension of scalars preserves the empty generator**: in rank zero, where both determinant
lines are identified with the scalars by `TauCeti.detLineEquivOfFinrankEqZero`,
`TauCeti.detLineBaseChangeEquiv` is `s ⊗ r ↦ s * r`; in particular it sends `1 ⊗ 1` to `1`. -/
theorem detLineEquivOfFinrankEqZero_detLineBaseChangeEquiv_tmul (h : finrank R V = 0)
    (h' : finrank S (S ⊗[R] V) = 0) (s : S) (x : detLine R V) :
    detLineEquivOfFinrankEqZero h' (detLineBaseChangeEquiv S V (s ⊗ₜ[R] x)) =
      s * algebraMap R S (detLineEquivOfFinrankEqZero h x) := by
  obtain ⟨v⟩ : Nonempty (Fin (finrank R V) → V) := ⟨fun i => (Fin.cast h i).elim0⟩
  conv_lhs => rw [← detLineEquivOfFinrankEqZero_smul_ιMulti h x v, ← TensorProduct.smul_tmul,
    detLineBaseChangeEquiv_tmul_ιMulti, map_smul, detLineEquivOfFinrankEqZero_ιMulti]
  rw [smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]

end TauCeti

namespace LinearEquiv

open TauCeti

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S] [StrongRankCondition R]
  [StrongRankCondition S] {V : Type*} [AddCommGroup V] [Module R V] [Module.Free R V]
  {U : Type*} [AddCommGroup U] [Module S U]

/-- **Determinant lines commute with extension of scalars, up to an identification**: an
`S`-linear isomorphism `e : S ⊗[R] V ≃ U` from the extension of scalars of a free `R`-module `V`,
for `R` and `S` with the strong rank condition (for instance nontrivial commutative rings),
induces the isomorphism `S ⊗[R] det V ≃ det U` sending `s ⊗ (v₁ ∧ ⋯ ∧ vₙ)` to
`s • e (1 ⊗ v₁) ∧ ⋯ ∧ e (1 ⊗ vₙ)` (`LinearEquiv.coe_detLineBaseChange_tmul_of_coe_eq_ιMulti`). It is
`TauCeti.detLineBaseChangeEquiv` followed by the map of determinant lines induced by `e`. -/
def detLineBaseChange (e : S ⊗[R] V ≃ₗ[S] U) : S ⊗[R] detLine R V ≃ₗ[S] detLine S U :=
  (detLineBaseChangeEquiv S V).trans e.detLineCongr

/-- `LinearEquiv.detLineBaseChange e` sends `s ⊗ (v₁ ∧ ⋯ ∧ vₙ)` to
`s • e (1 ⊗ v₁) ∧ ⋯ ∧ e (1 ⊗ vₙ)`, with the family reindexed along `dim_S U = dim_R V`. -/
@[simp]
theorem detLineBaseChange_tmul_ιMulti (e : S ⊗[R] V ≃ₗ[S] U) (s : S)
    (v : Fin (finrank R V) → V) :
    e.detLineBaseChange (s ⊗ₜ[R] exteriorPower.ιMulti R _ v) =
      s • exteriorPower.ιMulti S _
        ((fun i => e ((1 : S) ⊗ₜ[R] v i)) ∘
          Fin.cast (e.finrank_eq.symm.trans finrank_baseChange)) := by
  rw [detLineBaseChange, LinearEquiv.trans_apply, detLineBaseChangeEquiv_tmul_ιMulti,
    _root_.map_smul, detLineCongr_ιMulti]
  simp only [Function.comp_def, Fin.cast_cast]

/-- `LinearEquiv.detLineBaseChange e` sends `s ⊗ (v₁ ∧ ⋯ ∧ vₙ)` to
`s • e (1 ⊗ v₁) ∧ ⋯ ∧ e (1 ⊗ vₙ)`, for an element of the determinant line given in the exterior
algebra as an exterior product indexed by any `Fin n`. -/
theorem coe_detLineBaseChange_tmul_of_coe_eq_ιMulti (e : S ⊗[R] V ≃ₗ[S] U) (s : S)
    {x : detLine R V} {n : ℕ} {v : Fin n → V}
    (hx : (x : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R n v) :
    (e.detLineBaseChange (s ⊗ₜ[R] x) : ExteriorAlgebra S U) =
      s • ExteriorAlgebra.ιMulti S n fun i => e ((1 : S) ⊗ₜ[R] v i) := by
  rw [detLineBaseChange, LinearEquiv.trans_apply, coe_detLineCongr,
    coe_detLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti s hx, _root_.map_smul,
    ExteriorAlgebra.map_apply_ιMulti, LinearEquiv.coe_toLinearMap, Function.comp_def]

/-- **Extension of scalars preserves the empty generator**: in rank zero, where both determinant
lines are identified with the scalars by `TauCeti.detLineEquivOfFinrankEqZero`,
`LinearEquiv.detLineBaseChange e` is `s ⊗ r ↦ s * r`; in particular it sends `1 ⊗ 1` to `1`. -/
theorem detLineEquivOfFinrankEqZero_detLineBaseChange_tmul (e : S ⊗[R] V ≃ₗ[S] U)
    (h : finrank R V = 0) (h' : finrank S U = 0) (s : S) (x : detLine R V) :
    detLineEquivOfFinrankEqZero h' (e.detLineBaseChange (s ⊗ₜ[R] x)) =
      s * algebraMap R S (detLineEquivOfFinrankEqZero h x) := by
  have hS : finrank S (S ⊗[R] V) = 0 := finrank_baseChange.trans h
  rw [detLineBaseChange, LinearEquiv.trans_apply, coe_detLineCongr_eq_detLineMap,
    LinearMap.detLineEquivOfFinrankEqZero_detLineMap _ _ hS h',
    detLineEquivOfFinrankEqZero_detLineBaseChangeEquiv_tmul h hS]

end LinearEquiv
