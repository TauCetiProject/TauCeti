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
# Maps of determinant lines and their extension of scalars

The determinant line `det V = ⋀ⁿ V`, `n = dim V` (`TauCeti.detLine`), is functorial for linear
maps between modules of the same rank: a linear map `f : V → W` with `dim V = dim W` induces
`det f : det V → det W`, `v₁ ∧ ⋯ ∧ vₙ ↦ f v₁ ∧ ⋯ ∧ f vₙ` (`LinearMap.detLineMap`). This is the
exterior-power functor applied to `f` itself, so no scalar is chosen: in bases `b` of `V` and `b'`
of `W` it multiplies the exterior product of `b` by the determinant of the matrix of `f`, times
the exterior product of `b'` (`LinearMap.detLineMap_eq_det_toMatrix_smul`), and over a field it is
bijective exactly when `f` is (`LinearMap.detLineMap_bijective_iff`). The map need not be
bijective, which is why it is defined for every linear map and not only for isomorphisms
(`LinearEquiv.detLineCongr`).

For a commutative `R`-algebra `S` and a free `R`-module `V`, extension of scalars of the
determinant line is the determinant line of the extension of scalars:
`S ⊗[R] det V ≃ det (S ⊗[R] V)`, `s ⊗ (v₁ ∧ ⋯ ∧ vₙ) ↦ s • (1 ⊗ v₁) ∧ ⋯ ∧ (1 ⊗ vₙ)`
(`TauCeti.detLineBaseChangeEquiv`), naturally in `V`. In rank zero it is compatible with the
identifications of both lines with the scalars, so it carries the empty generator `1 ⊗ 1` to the
empty generator (`TauCeti.detLineEquivOfFinrankEqZero_detLineBaseChangeEquiv_tmul`).

These are the operations through which a rational determinant line, for instance that of a space
of indecomposable cohomology classes, is compared with real and complex ones: a rational line
realifies and complexifies to the line of the scalar-extended space, and a comparison map acts on
determinant lines through the exterior-power functor.

## Main definitions

* `LinearMap.detLineMap f h`: the map `det V → det W` induced by `f : V → W` when
  `h : dim V = dim W`.
* `TauCeti.detLineBaseChangeEquiv S V`: the isomorphism `S ⊗[R] det V ≃ det (S ⊗[R] V)`.

## Main results

* `LinearMap.detLineMap_id`, `LinearMap.detLineMap_comp`: functoriality.
* `LinearEquiv.toLinearMap_detLineMap`: for an isomorphism it is `LinearEquiv.detLineCongr`.
* `LinearMap.detLineMap_eq_det_toMatrix_smul`: the determinant of the matrix of `f` is the scalar
  by which `det f` relates exterior products of bases.
* `LinearMap.detLineMap_bijective_iff`: over a field, `det f` is bijective iff `f` is.
* `TauCeti.detLineBaseChangeEquiv_baseChange_detLineMap`: naturality of the base-change
  isomorphism.
-/

public section

noncomputable section

open Module TensorProduct

namespace LinearMap

open TauCeti

variable {R : Type*} [CommRing R] {V W U : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- The map of determinant lines `det V → det W` induced by a linear map `f : V → W` between
modules of the same rank: the exterior-power functor applied to `f`, sending `v₁ ∧ ⋯ ∧ vₙ` to
`f v₁ ∧ ⋯ ∧ f vₙ` (`LinearMap.detLineMap_ιMulti`). For an isomorphism it is
`LinearEquiv.detLineCongr` (`LinearEquiv.toLinearMap_detLineMap`). -/
def detLineMap (f : V →ₗ[R] W) (h : finrank R V = finrank R W) :
    TauCeti.detLine R V →ₗ[R] TauCeti.detLine R W :=
  (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· W) h)).toLinearMap ∘ₗ exteriorPower.map _ f

/-- Under the inclusion of determinant lines into exterior algebras, `LinearMap.detLineMap` is the
algebra map induced by `f`. -/
@[simp]
theorem coe_detLineMap (f : V →ₗ[R] W) (h : finrank R V = finrank R W) (x : TauCeti.detLine R V) :
    (f.detLineMap h x : ExteriorAlgebra R W) = ExteriorAlgebra.map f x := by
  rw [detLineMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofEq_apply]
  exact exteriorPower.coe_map _ x

@[simp]
theorem detLineMap_ιMulti (f : V →ₗ[R] W) (h : finrank R V = finrank R W)
    (v : Fin (finrank R V) → V) :
    f.detLineMap h (exteriorPower.ιMulti R _ v) =
      exteriorPower.ιMulti R _ (f ∘ v ∘ Fin.cast h.symm) := by
  rw [detLineMap, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    LinearEquiv.coe_toLinearMap, exteriorPower.ofEq_ιMulti h, Function.comp_assoc]

/-- `LinearMap.detLineMap` sends an element of the determinant line given in the exterior algebra
as the exterior product of a family `v` to the exterior product of the image of `v`. Unlike
`LinearMap.detLineMap_ιMulti`, `v` may be indexed by any `Fin n` with `n = dim V`. -/
theorem coe_detLineMap_of_coe_eq_ιMulti (f : V →ₗ[R] W) (h : finrank R V = finrank R W)
    {x : TauCeti.detLine R V} {n : ℕ} {v : Fin n → V}
    (hx : (x : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R n v) :
    (f.detLineMap h x : ExteriorAlgebra R W) = ExteriorAlgebra.ιMulti R n (f ∘ v) := by
  rw [coe_detLineMap, hx, ExteriorAlgebra.map_apply_ιMulti]

@[simp]
theorem detLineMap_id : (LinearMap.id : V →ₗ[R] V).detLineMap rfl = LinearMap.id := by
  ext x
  simp

theorem detLineMap_comp (g : W →ₗ[R] U) (f : V →ₗ[R] W) (hg : finrank R W = finrank R U)
    (hf : finrank R V = finrank R W) :
    (g ∘ₗ f).detLineMap (hf.trans hg) = g.detLineMap hg ∘ₗ f.detLineMap hf := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.comp_apply, coe_detLineMap, coe_detLineMap, coe_detLineMap,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

/-- **The determinant of a map relates the exterior products of bases**: `det f` sends the
exterior product of a basis `b` of `V` to the determinant of the matrix of `f` in the bases `b`
and `b'`, times the exterior product of the basis `b'` of `W`. -/
theorem detLineMap_eq_det_toMatrix_smul {n : ℕ} (f : V →ₗ[R] W) (h : finrank R V = finrank R W)
    (b : Basis (Fin n) R V) (b' : Basis (Fin n) R W) {x : TauCeti.detLine R V}
    (hx : (x : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R n b) {y : TauCeti.detLine R W}
    (hy : (y : ExteriorAlgebra R W) = ExteriorAlgebra.ιMulti R n b') :
    f.detLineMap h x = (LinearMap.toMatrix b b' f).det • y := by
  refine Subtype.ext ?_
  have h' := congrArg Subtype.val (b'.exteriorPower_ιMulti_eq_det_smul (f ∘ b))
  simp only [Submodule.coe_smul, exteriorPower.ιMulti_apply_coe] at h'
  rw [coe_detLineMap_of_coe_eq_ιMulti f h hx, Submodule.coe_smul, hy, h']
  congr 1
  rw [Basis.det_apply]
  congr 1
  ext i j
  rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply, Function.comp_apply]

/-- In rank zero, where both determinant lines are identified with `R` by
`TauCeti.detLineEquivOfFinrankEqZero`, the map induced by any `f` is the identity: it preserves the
empty generator. -/
theorem detLineEquivOfFinrankEqZero_detLineMap (f : V →ₗ[R] W) (h : finrank R V = finrank R W)
    (hV : finrank R V = 0) (hW : finrank R W = 0) (x : TauCeti.detLine R V) :
    detLineEquivOfFinrankEqZero hW (f.detLineMap h x) = detLineEquivOfFinrankEqZero hV x := by
  obtain ⟨v⟩ : Nonempty (Fin (finrank R V) → V) := ⟨fun i => (Fin.cast hV i).elim0⟩
  conv_lhs => rw [← detLineEquivOfFinrankEqZero_smul_ιMulti hV x v, map_smul, map_smul,
    detLineMap_ιMulti, detLineEquivOfFinrankEqZero_ιMulti]
  rw [smul_eq_mul, mul_one]

section Field

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- Over a field, the map of determinant lines induced by `f` is bijective exactly when `f` is. -/
theorem detLineMap_bijective_iff (f : V →ₗ[K] W) (h : finrank K V = finrank K W) :
    Function.Bijective (f.detLineMap h) ↔ Function.Bijective f := by
  let b := Module.finBasis K V
  have hV : finrank K (TauCeti.detLine K V) = 1 := TauCeti.finrank_detLine K V
  have hW : finrank K (TauCeti.detLine K W) = 1 := TauCeti.finrank_detLine K W
  have : FiniteDimensional K (TauCeti.detLine K V) := Module.finite_of_finrank_eq_succ hV
  have : FiniteDimensional K (TauCeti.detLine K W) := Module.finite_of_finrank_eq_succ hW
  have hf := LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := f)
  -- Between lines, `det f` is bijective iff it does not kill the generator `b₁ ∧ ⋯ ∧ bₙ`, whose
  -- image is the exterior product of the `f bᵢ`.
  have key : Function.Bijective (f.detLineMap h) ↔
      LinearIndependent K (f ∘ b ∘ Fin.cast h.symm) := by
    rw [← exteriorPower.ιMulti_ne_zero_iff, ← detLineMap_ιMulti f h]
    refine ⟨fun hd h0 => ?_, fun hne => ?_⟩
    · exact (exteriorPower.ιMulti_ne_zero_iff _).2 b.linearIndependent
        (hd.1 (h0.trans (map_zero _).symm))
    · have hs : Function.Surjective (f.detLineMap h) :=
        surjective_of_ne_zero_of_finrank_eq_one hW fun h0 => hne (by rw [h0, LinearMap.zero_apply])
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hV.trans hW.symm)).2 hs,
        hs⟩
  rw [key]
  refine ⟨fun hl => ?_, fun hb => ?_⟩
  · have hsurj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, eq_top_iff,
        ← hl.span_eq_top_of_card_eq_finrank' (by simp), Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    exact ⟨hf.2 hsurj, hsurj⟩
  · exact (b.linearIndependent.map' f (LinearMap.ker_eq_bot.2 hb.1)).comp _
      (Fin.cast_injective _)

end Field

end LinearMap

namespace LinearEquiv

open TauCeti

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- For an isomorphism, the induced map of determinant lines is `LinearEquiv.detLineCongr`. -/
@[simp]
theorem toLinearMap_detLineMap (e : V ≃ₗ[R] W) (h : finrank R V = finrank R W) :
    e.toLinearMap.detLineMap h = (detLineCongr e).toLinearMap := by
  ext x
  simp

end LinearEquiv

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
