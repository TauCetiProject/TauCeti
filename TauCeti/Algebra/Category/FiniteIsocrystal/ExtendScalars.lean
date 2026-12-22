/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.Category.FiniteIsocrystal.Basic
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.Isocrystal.DecentBasis.BaseChange

/-!
# Extension of the coefficient field of finite isocrystals

Let `L'/L` be a field extension and let `σ'` be an automorphism of `L'` that restricts to the
automorphism `σ` of `L`. A finite isocrystal `(D, Φ)` over `(L, σ)` gives the finite isocrystal
`(L' ⊗[L] D, σ' ⊗ Φ)` over `(L', σ')`. This file defines this functor and computes its effect on
ranks, Newton slopes and standard blocks.

The motivating case is a finite separable extension `E'/E` of nonarchimedean local fields, with
residue degree `f` and ramification index `e`. Let `L` and `L'` be the completions of the maximal
unramified extensions of `E` and `E'`. The Frobenius of `L'` restricts to the `f`-th power of the
Frobenius of `L`. So the coefficient extension of isocrystals from `E` to `E'` is the functor
`TauCeti.FiniteIsocrystal.pull`, which replaces `Φ` by `Φ ^ f`, followed by the functor of this
file. This second step keeps the slopes with respect to a uniformizer `π` of `E`. With respect to
a uniformizer `ϖ` of `E'` it multiplies them by `e`, since `π` is a unit times `ϖ ^ e`. The unit
matters: `TauCeti.FiniteIsocrystal.hasNewtonSlopes_extendScalars_of_eq_mul_pow` states the
condition under which it does not change the slopes.

## Main definitions

* `TauCeti.FiniteIsocrystal.extendScalars`: the functor `(D, Φ) ↦ (L' ⊗[L] D, σ' ⊗ Φ)`.
* `TauCeti.FiniteIsocrystal.extendScalarsId`: extension of scalars along the identity is isomorphic
  to the identity functor.
* `TauCeti.FiniteIsocrystal.extendScalarsStandardBlockIso`: the extension of scalars of `D(s, r)`
  is `D(s, r)` for the image of `π`.

## Main results

* `TauCeti.FiniteIsocrystal.finrank_extendScalars`: extension of scalars preserves the rank.
* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_extendScalars`: it preserves the Newton slopes with
  respect to `π`.
* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_extendScalars_of_eq_mul_pow` and
  `TauCeti.FiniteIsocrystal.hasNewtonSlopes_extendScalars_of_eq_pow`: it multiplies the slopes by
  `e` when they are taken with respect to `ϖ` with `π = u * ϖ ^ e`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, after Proposition 8.2.8.
-/

public section

open CategoryTheory Function TensorProduct

universe u v w

namespace TauCeti.FiniteIsocrystal

section Functor

variable {E E' L : Type*} {L' : Type v} [CommRing E] [CommRing E'] [Field L] [Field L']
  [Algebra E L] [Algebra E' L'] [Algebra L L'] {σ : L ≃ₐ[E] L} {σ' : L' ≃ₐ[E'] L'}
  (hσ : ∀ a, σ' (algebraMap L L' a) = algebraMap L L' (σ a))

/-! ### The functor -/

/-- The Frobenius `σ' ⊗ Φ` of the extension of scalars `L' ⊗[L] D`. -/
noncomputable def extendScalarsFrobenius (D : FiniteIsocrystal.{w} σ) :
    L' ⊗[L] D →ₛₗ[(σ' : L' →+* L')] L' ⊗[L] D :=
  (LinearEquiv.baseChangeₛₗ (τ := (σ' : L' →+* L')) D.frobeniusEquiv hσ).toLinearMap

@[simp]
theorem extendScalarsFrobenius_tmul (D : FiniteIsocrystal.{w} σ) (a : L') (x : D) :
    extendScalarsFrobenius hσ D (a ⊗ₜ x) = σ' a ⊗ₜ D.frobenius x :=
  (LinearEquiv.baseChangeₛₗ_tmul (τ := (σ' : L' →+* L')) D.frobeniusEquiv hσ a x).trans
    (congrArg (fun y : D => σ' a ⊗ₜ[L] y) (D.frobeniusEquiv_apply x))

theorem extendScalarsFrobenius_bijective (D : FiniteIsocrystal.{w} σ) :
    Bijective (extendScalarsFrobenius hσ D) :=
  (LinearEquiv.baseChangeₛₗ (τ := (σ' : L' →+* L')) D.frobeniusEquiv hσ).bijective

/-- The base change of a morphism of finite isocrystals intertwines the extended Frobenii. -/
theorem baseChange_hom_extendScalarsFrobenius {D₁ D₂ : FiniteIsocrystal.{w} σ} (φ : D₁ ⟶ D₂)
    (x : L' ⊗[L] D₁) :
    φ.hom.baseChange L' (extendScalarsFrobenius hσ D₁ x) =
      extendScalarsFrobenius hσ D₂ (φ.hom.baseChange L' x) := by
  induction x with
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Extension of scalars of finite isocrystals** along a field extension `L'/L` and an
automorphism `σ'` of `L'` that restricts to `σ`: it sends `(D, Φ)` to `(L' ⊗[L] D, σ' ⊗ Φ)`. -/
noncomputable abbrev extendScalars :
    FiniteIsocrystal.{w} σ ⥤ FiniteIsocrystal.{max v w} σ' where
  obj D := of σ' (L' ⊗[L] D) (extendScalarsFrobenius hσ D) (extendScalarsFrobenius_bijective hσ D)
  map φ := ofHom (φ.hom.baseChange L') (baseChange_hom_extendScalarsFrobenius hσ φ)
  map_id _ := hom_ext LinearMap.baseChange_id
  map_comp _ _ := hom_ext (LinearMap.baseChange_comp _ _)

/-- The Frobenius of the extension of scalars sends `a ⊗ x` to `σ' a ⊗ Φ x`. -/
theorem extendScalars_obj_frobenius_tmul (D : FiniteIsocrystal.{w} σ) (a : L') (x : D) :
    ((extendScalars hσ).obj D).frobenius (a ⊗ₜ[L] x) = σ' a ⊗ₜ[L] D.frobenius x :=
  extendScalarsFrobenius_tmul hσ D a x

/-- The `n`-th power of the Frobenius of the extension of scalars sends `a ⊗ x` to
`σ' ^ n a ⊗ Φ ^ n x`. -/
theorem extendScalars_obj_frobenius_iterate_tmul (D : FiniteIsocrystal.{w} σ) (n : ℕ) (a : L')
    (x : D) :
    ((extendScalars hσ).obj D).frobenius^[n] (a ⊗ₜ[L] x) = σ'^[n] a ⊗ₜ[L] D.frobenius^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, extendScalars_obj_frobenius_tmul, iterate_succ_apply',
      iterate_succ_apply']

/-- The extension of scalars of a morphism is the base change of its linear map. -/
@[simp]
theorem extendScalars_map_hom {D₁ D₂ : FiniteIsocrystal.{w} σ} (φ : D₁ ⟶ D₂) :
    ((extendScalars hσ).map φ).hom = φ.hom.baseChange L' := (rfl)

instance :
    (extendScalars hσ : FiniteIsocrystal.{w} σ ⥤ FiniteIsocrystal.{max v w} σ').Additive where
  map_add := hom_ext (LinearMap.baseChange_add _ _)

/-- **Extension of scalars preserves the rank.** -/
theorem finrank_extendScalars (D : FiniteIsocrystal.{w} σ) :
    Module.finrank L' ((extendScalars hσ).obj D) = Module.finrank L D :=
  Module.finrank_baseChange (R := L') (S := L) (M' := D)

/-! ### Newton slopes -/

variable {D : FiniteIsocrystal.{w} σ} {ι : Type*} {π : L} {s : ι → ℚ}

/-- **Extension of scalars preserves Newton slopes** with respect to the same parameter `π`. -/
theorem hasNewtonSlopes_extendScalars (h : D.frobenius.HasNewtonSlopes π s) :
    ((extendScalars hσ).obj D).frobenius.HasNewtonSlopes (algebraMap L L' π) s :=
  h.baseChange (Ψ := extendScalarsFrobenius hσ D) fun x => by
    rw [extendScalarsFrobenius_tmul, map_one]

/-- **Extension of scalars multiplies Newton slopes by the ramification index** when the parameter
changes from `π` to `ϖ` with `π = u * ϖ ^ e`. The hypothesis `hu` says that the factor `u` can be
removed by rescaling a basis: for every `n > 0`, some nonzero `z` satisfies `σ' ^ n z = u * z`.
Without a hypothesis of this kind the statement is false, see
`TauCeti.RingTheory.Isocrystal.DecentBasis.BaseChange`. -/
theorem hasNewtonSlopes_extendScalars_of_eq_mul_pow (h : D.frobenius.HasNewtonSlopes π s)
    {u ϖ : L'} {e : ℕ} (hπ : algebraMap L L' π = u * ϖ ^ e)
    (hu : ∀ n : ℕ, 0 < n → ∃ z : L', z ≠ 0 ∧ σ'^[n] z = u * z) :
    ((extendScalars hσ).obj D).frobenius.HasNewtonSlopes ϖ fun i => e * s i := by
  have h' := (hasNewtonSlopes_extendScalars hσ h).of_eq_mul_zpow (e := e)
    (by rwa [zpow_natCast]) hu
  simpa only [Int.cast_natCast] using h'

/-- If `π = ϖ ^ e` in `L'`, extension of scalars multiplies Newton slopes by `e` when the parameter
changes from `π` to `ϖ`. -/
theorem hasNewtonSlopes_extendScalars_of_eq_pow (h : D.frobenius.HasNewtonSlopes π s)
    {ϖ : L'} {e : ℕ} (hπ : algebraMap L L' π = ϖ ^ e) :
    ((extendScalars hσ).obj D).frobenius.HasNewtonSlopes ϖ fun i => e * s i := by
  have h' := (hasNewtonSlopes_extendScalars hσ h).of_eq_zpow (e := e) (by rwa [zpow_natCast])
  simpa only [Int.cast_natCast] using h'

end Functor

/-! ### Extension of scalars along the identity -/

section Id

variable {E : Type*} {L : Type v} [CommRing E] [Field L] [Algebra E L] (σ : L ≃ₐ[E] L)

private theorem lid_extendScalarsFrobenius (D : FiniteIsocrystal.{w} σ) (x : L ⊗[L] D) :
    TensorProduct.lid L D (extendScalarsFrobenius (σ' := σ) (fun _ => rfl) D x) =
      D.frobenius (TensorProduct.lid L D x) := by
  induction x with
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Extension of scalars along the identity is isomorphic to the identity functor, through
`a ⊗ x ↦ a • x`. -/
noncomputable def extendScalarsId :
    (extendScalars (σ' := σ) (fun _ => rfl) :
      FiniteIsocrystal.{max v w} σ ⥤ FiniteIsocrystal.{max v w} σ) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun D => isoMk (TensorProduct.lid L D) (lid_extendScalarsFrobenius σ D))
    fun φ => hom_ext (TensorProduct.AlgebraTensorModule.ext fun a x => by simp)

@[simp]
theorem extendScalarsId_hom_app_hom (D : FiniteIsocrystal.{max v w} σ) :
    ((extendScalarsId.{v, w} σ).hom.app D).hom = (TensorProduct.lid L D).toLinearMap := by
  simp [extendScalarsId]

@[simp]
theorem extendScalarsId_inv_app_hom (D : FiniteIsocrystal.{max v w} σ) :
    ((extendScalarsId.{v, w} σ).inv.app D).hom = (TensorProduct.lid L D).symm.toLinearMap := by
  simp [extendScalarsId]

end Id

section StandardBlock

variable {E E' : Type*} {L L' : Type u} [CommRing E] [CommRing E'] [Field L] [Field L']
  [Algebra E L] [Algebra E' L'] [Algebra L L'] {σ : L ≃ₐ[E] L} {σ' : L' ≃ₐ[E'] L'}
  (hσ : ∀ a, σ' (algebraMap L L' a) = algebraMap L L' (σ a))

/-! ### Standard blocks -/

private theorem piScalarRight_extendScalarsFrobenius {π : L} (hπ : π ≠ 0) (s : ℤ) (r : ℕ)
    (x : L' ⊗[L] (Fin r → L)) :
    piScalarRight L L' L' (Fin r) (extendScalarsFrobenius hσ (standardBlock σ hπ s r) x) =
      standardBlockFrobenius σ'.toRingEquiv (algebraMap L L' π) s r
        (piScalarRight L L' L' (Fin r) x) := by
  induction x with
  | tmul a f =>
    have h : extendScalarsFrobenius hσ (standardBlock σ hπ s r) (a ⊗ₜ f) =
        σ' a ⊗ₜ[L] standardBlockFrobenius σ.toRingEquiv π s r f :=
      extendScalarsFrobenius_tmul hσ (standardBlock σ hπ s r) a f
    refine (congrArg (piScalarRight L L' L' (Fin r)) h).trans (funext fun i => ?_)
    have hi : σ'.toRingEquiv (f ((finRotate r).symm i) • a) =
        algebraMap L L' (σ.toRingEquiv (f ((finRotate r).symm i))) * σ' a := by
      rw [Algebra.smul_def, map_mul]
      exact congrArg (· * σ' a) (hσ _)
    simp only [piScalarRight_apply, piScalarRightHom_tmul, standardBlockFrobenius_apply]
    rw [hi, Algebra.smul_def, map_mul (algebraMap L L'), mul_assoc]
    congr 1
    split_ifs <;> simp
  | add x y hx hy =>
    exact (congrArg (piScalarRight L L' L' (Fin r))
      (map_add (extendScalarsFrobenius hσ (standardBlock σ hπ s r)) x y)).trans <|
        (map_add (piScalarRight L L' L' (Fin r)) _ _).trans <|
          (congrArg₂ (· + ·) hx hy).trans (by rw [map_add, map_add])

/-- **The extension of scalars of the standard block `D(s, r)`** is the standard block `D(s, r)`
for the image of `π`, through `a ⊗ x ↦ (x i • a)_i`. -/
noncomputable def extendScalarsStandardBlockIso {π : L} (hπ : π ≠ 0) (s : ℤ) (r : ℕ) :
    (extendScalars hσ).obj (standardBlock σ hπ s r) ≅
      standardBlock σ' ((map_ne_zero (algebraMap L L')).2 hπ) s r :=
  isoMk (piScalarRight L L' L' (Fin r)) (piScalarRight_extendScalarsFrobenius hσ hπ s r)

@[simp]
theorem extendScalarsStandardBlockIso_hom_hom {π : L} (hπ : π ≠ 0) (s : ℤ) (r : ℕ) :
    (extendScalarsStandardBlockIso hσ hπ s r).hom.hom =
      (piScalarRight L L' L' (Fin r)).toLinearMap := by
  unfold extendScalarsStandardBlockIso
  exact isoMk_hom_hom _ _

@[simp]
theorem extendScalarsStandardBlockIso_inv_hom {π : L} (hπ : π ≠ 0) (s : ℤ) (r : ℕ) :
    (extendScalarsStandardBlockIso hσ hπ s r).inv.hom =
      (piScalarRight L L' L' (Fin r)).symm.toLinearMap := by
  unfold extendScalarsStandardBlockIso
  exact isoMk_inv_hom _ _

end StandardBlock

end TauCeti.FiniteIsocrystal
