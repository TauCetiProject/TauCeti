/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.LinearAlgebra.ExteriorPower.Localization
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Logic.Function.Basic
import TauCeti.LinearAlgebra.Alternating.RestrictScalars
import TauCeti.LinearAlgebra.BilinearForm.Squares
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Exterior powers of the dual of a projective module

Mathlib's pairing `exteriorPower.pairingDual R M n : ⋀ⁿ (M^*) →ₗ[R] (⋀ⁿ M)^*` sends
`φ₁ ∧ ⋯ ∧ φₙ` to the form `v₁ ∧ ⋯ ∧ vₙ ↦ det (φⱼ vᵢ)`, and Mathlib proves it bijective for finite
free modules (`exteriorPower.bijective_pairingDual`). This file shows that it is bijective for every
finite projective module, that is, for every finite locally free module, which need not be free.

The pairing is natural: for `f : M →ₗ[R] N`, pulling back along `⋀ⁿ f` after pairing is pairing
after `⋀ⁿ (f^*)` (`exteriorPower.pairingDual_comp_map_dualMap`). A finite projective module `M` is
a retract of a finite free module `F` (`Module.Finite.exists_comp_eq_id_of_projective`), and by
naturality the pairing of `M` is then a retract of the pairing of `F`, which is bijective.

In top degree `n = r` for a module of constant rank `r` this is the identification
`det (M^*) ≃ (det M)^*` of the determinant of the dual with the dual of the determinant.

If `f : M → N` exhibits `N` as an extension of scalars to an `R`-algebra `S`, linear maps
`⋀ⁿ M → S` over `R` are forms on `⋀ⁿ N` over `S`, so for `N` finite projective they are identified
with `⋀ⁿ (N^*)` (`IsBaseChange.exteriorPowerDualEquiv`).

Without finiteness, for any projective `M` and any module `P`, the pairings with wedges
`f₁ ∧ ⋯ ∧ fₙ` of linear forms on `M` still detect zero in `P ⊗ ⋀ⁿ M`
(`exteriorPower.tensor_eq_zero_of_forall_tensorComponent_pairingDual_ιMulti`). The proof passes
to a free module `F` having `M` as a retract, where the coordinates of `⋀ⁿ F` in the basis of
wedges of basis vectors are such pairings.

## Main declarations

* `exteriorPower.pairingDual_comp_map_dualMap`: naturality of the pairing.
* `exteriorPower.evalDet`: the evaluation of `⋀ⁿ M` on `n` linear maps with values in an algebra.
* `exteriorPower.toDualBilin`: the alternating form on the dual induced by an exterior two-form.
* `exteriorPower.bijective_pairingDual_of_projective`: the pairing is bijective for finite
  projective modules.
* `exteriorPower.pairingDualEquiv`: the resulting isomorphism `⋀ⁿ (M^*) ≃ₗ[R] (⋀ⁿ M)^*`.
* `IsBaseChange.exteriorPowerDualEquiv`: the isomorphism `⋀ⁿ (N^*) ≃ₗ[S] (⋀ⁿ M →ₗ[R] S)` for an
  extension of scalars `N` of `M` to `S`.
* `exteriorPower.toDualAlternatingEquiv`: `⋀ⁿ M` is equivalent to the alternating forms of degree
  `n` on the dual of a finite projective module `M`, naturally in `M`
  (`exteriorPower.toDualAlternatingEquiv_map`).
* `exteriorPower.pairingDual_zero`, `exteriorPower.pairingDual_one`: the pairing in degrees zero
  and one.
* `exteriorPower.tensor_eq_zero_of_forall_tensorComponent_pairingDual_ιMulti`: for projective
  `M`, the pairings with wedges of linear forms detect zero in `P ⊗ ⋀ⁿ M`.
* `exteriorPower.subsingleton_linearMap_of_span_eq_top_of_card_lt`: linear maps out of, and in
  particular the dual of, an exterior power of degree above the size of a finite spanning family
  vanish.

## References

* N. Bourbaki, *Algebra I*, Chapter III, §11 (duality in the exterior algebra of
  finite projective modules).
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section Algebra

variable {S : Type*} [CommRing S] [Algebra R S] {n : ℕ}

/-- The evaluation of elements of `⋀ⁿ M` on `n` linear maps `δⱼ : M → S` with values in an
`R`-algebra `S`. It sends `v₁ ∧ ⋯ ∧ vₙ` to `det (δⱼ vᵢ)`. For `S = R` it is the pairing with
`δ₁ ∧ ⋯ ∧ δₙ` (`exteriorPower.evalDet_eq_pairingDual`). -/
def evalDet (δ : Fin n → M →ₗ[R] S) : ⋀[R]^n M →ₗ[R] S :=
  alternatingMapLinearEquiv
    ((Matrix.detRowAlternating.restrictScalars R).compLinearMap (LinearMap.pi δ))

/-- The evaluation of `v₁ ∧ ⋯ ∧ vₙ` on `δ₁, …, δₙ` is the determinant of the values. -/
@[simp]
theorem evalDet_ιMulti (δ : Fin n → M →ₗ[R] S) (v : Fin n → M) :
    evalDet δ (ιMulti R n v) = Matrix.det (.of fun i j ↦ δ j (v i)) := by
  rw [evalDet, alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply,
    AlternatingMap.restrictScalars_apply, Matrix.detRowAlternating_apply]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  rw [Matrix.of_apply, Matrix.of_apply, LinearMap.pi_apply]

/-- Evaluation on linear forms is the pairing with their exterior product. -/
theorem evalDet_eq_pairingDual (δ : Fin n → Dual R M) :
    evalDet δ = pairingDual R M n (ιMulti R n δ) :=
  LinearMap.ext_on_range (v := ιMulti R n) (ιMulti_span R n M) fun v ↦ by simp

/-- Evaluation is compatible with linear maps `f : M → N`. -/
@[simp]
theorem evalDet_map (δ : Fin n → N →ₗ[R] S) (f : M →ₗ[R] N) (x : ⋀[R]^n M) :
    evalDet δ (map n f x) = evalDet (fun j ↦ δ j ∘ₗ f) x := by
  refine congr($(LinearMap.ext_on_range (v := ιMulti R n) (ιMulti_span R n M)
    (f := evalDet δ ∘ₗ map n f) (g := evalDet fun j ↦ δ j ∘ₗ f) fun v ↦ ?_) x)
  simp

end Algebra

/-- **Naturality of the exterior power pairing.** For `f : M →ₗ[R] N`, pairing `⋀ⁿ (f^*) ω` with
`⋀ⁿ M` is pairing `ω` with `⋀ⁿ N` after `⋀ⁿ f`. -/
theorem pairingDual_comp_map_dualMap (n : ℕ) (f : M →ₗ[R] N) :
    pairingDual R M n ∘ₗ map n f.dualMap = (map n f).dualMap ∘ₗ pairingDual R N n := by
  refine linearMap_ext (AlternatingMap.ext fun φ ↦ linearMap_ext (AlternatingMap.ext fun v ↦ ?_))
  simp [Function.comp_def]

/-- The alternating bilinear form on `Module.Dual R M` induced by an exterior two-form
`ω : ⋀[R]^2 M` via the canonical pairing `pairingDual R M 2`: the form
`TauCeti.BilinForm.ofExteriorSquareDual` of `ω` read as a functional on `⋀[R]^2 (Dual R M)`. -/
def toDualBilin : ⋀[R]^2 M →ₗ[R] LinearMap.BilinForm R (Module.Dual R M) :=
  TauCeti.BilinForm.ofExteriorSquareDual ∘ₗ (pairingDual R M 2).flip

/-- Evaluation of the induced bilinear form by pairing with a wedge of dual vectors. -/
theorem toDualBilin_apply (ω : ⋀[R]^2 M) (φ ψ : Module.Dual R M) :
    toDualBilin ω φ ψ = pairingDual R M 2 (ιMulti R 2 ![φ, ψ]) ω := by
  simp [toDualBilin]

/-- Evaluating `toDualBilin` on a pure bivector `u ∧ v`. -/
@[simp] theorem toDualBilin_ιMulti_two (u v : M) (φ ψ : Module.Dual R M) :
    toDualBilin (ιMulti R 2 ![u, v]) φ ψ = φ u * ψ v - ψ u * φ v := by
  simp [toDualBilin_apply, pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, mul_comm]

/-- `toDualBilin ω` is alternating (`IsAlt`). -/
theorem isAlt_toDualBilin (ω : ⋀[R]^2 M) : (toDualBilin ω).IsAlt :=
  TauCeti.BilinForm.isAlt_ofExteriorSquareDual _

/-- `toDualBilin ω` vanishes on the diagonal. -/
@[simp] theorem toDualBilin_self (ω : ⋀[R]^2 M) (φ : Module.Dual R M) :
    toDualBilin ω φ φ = 0 := isAlt_toDualBilin ω φ

/-- `toDualBilin ω` is skew-symmetric. -/
theorem toDualBilin_swap (ω : ⋀[R]^2 M) (φ ψ : Module.Dual R M) :
    toDualBilin ω ψ φ = -toDualBilin ω φ ψ :=
  ((isAlt_toDualBilin ω).neg_eq φ ψ).symm

/-- Naturality of `toDualBilin` under `exteriorPower.map 2 f`. -/
theorem toDualBilin_map (f : M →ₗ[R] N) (ω : ⋀[R]^2 M) :
    toDualBilin (map 2 f ω) = (toDualBilin ω).comp f.dualMap f.dualMap := by
  ext φ ψ
  have h := LinearMap.congr_fun₂ (pairingDual_comp_map_dualMap 2 f) (ιMulti R 2 ![φ, ψ]) ω
  have hcomp : f.dualMap ∘ ![φ, ψ] = ![f.dualMap φ, f.dualMap ψ] := (FinVec.map_eq _ _).symm
  simpa only [LinearMap.comp_apply, LinearMap.dualMap_apply, toDualBilin_apply,
    LinearMap.BilinForm.comp_apply, map_apply_ιMulti, hcomp] using h.symm

/-- **The exterior power pairing of a finite projective module is perfect**: `⋀ⁿ (M^*)` is the
dual of `⋀ⁿ M` through `φ₁ ∧ ⋯ ∧ φₙ ↦ (v₁ ∧ ⋯ ∧ vₙ ↦ det (φⱼ vᵢ))`. This extends Mathlib's
`exteriorPower.bijective_pairingDual` from finite free to finite projective modules. -/
theorem bijective_pairingDual_of_projective [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    Function.Bijective (pairingDual R M n) := by
  -- `M` is a retract `p ∘ₗ s = id` of `F = Fin k → R`, and so is the pairing of `M` of that of
  -- `F` by naturality.
  obtain ⟨k, p, s, -, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine Function.bijective_of_retract (a := map n p.dualMap) (b := (map n p).dualMap)
    (c := map n s.dualMap) (d := (map n s).dualMap) (bijective_pairingDual R (Fin k → R) n)
    (LinearMap.congr_fun (pairingDual_comp_map_dualMap n p))
    (LinearMap.congr_fun (pairingDual_comp_map_dualMap n s)) (fun x ↦ ?_) (fun φ ↦ ?_) <;>
  simp [← LinearMap.comp_apply, ← map_comp, LinearMap.dualMap_comp_dualMap, hps]

variable (R M) in
/-- **The exterior power of the dual of a finite projective module is the dual of its exterior
power**: `⋀ⁿ (M^*) ≃ (⋀ⁿ M)^*`, sending `φ₁ ∧ ⋯ ∧ φₙ` to `v₁ ∧ ⋯ ∧ vₙ ↦ det (φⱼ vᵢ)`
(`exteriorPower.pairingDualEquiv_ιMulti_ιMulti`). In top degree this is `det (M^*) ≃ (det M)^*`. -/
def pairingDualEquiv [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    ⋀[R]^n (Dual R M) ≃ₗ[R] Dual R (⋀[R]^n M) :=
  .ofBijective _ (bijective_pairingDual_of_projective n)

/-- The isomorphism `exteriorPower.pairingDualEquiv` is the pairing `exteriorPower.pairingDual`. -/
@[simp]
theorem coe_pairingDualEquiv [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    ⇑(pairingDualEquiv R M n) = pairingDual R M n :=
  (rfl)

/-- The linear map underlying `exteriorPower.pairingDualEquiv` is the pairing
`exteriorPower.pairingDual`. -/
@[simp]
theorem toLinearMap_pairingDualEquiv [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    (pairingDualEquiv R M n).toLinearMap = pairingDual R M n :=
  (rfl)

/-- The `n`-th exterior power of a finite projective module is equivalent to the module of
alternating forms of degree `n` on its dual: `ω` corresponds to
`(φ₁, …, φₙ) ↦ ⟨φ₁ ∧ ⋯ ∧ φₙ, ω⟩`, so `v₁ ∧ ⋯ ∧ vₙ` corresponds to
`(φ₁, …, φₙ) ↦ det (φⱼ vᵢ)`. -/
def toDualAlternatingEquiv [Module.Finite R M] [Module.Projective R M] {n : ℕ} :
    (⋀[R]^n M) ≃ₗ[R] (Module.Dual R M) [⋀^Fin n]→ₗ[R] R :=
  (Module.evalEquiv R (⋀[R]^n M)).trans
    ((pairingDualEquiv R M n).dualMap.trans alternatingMapLinearEquiv.symm)

/-- The value on `n` dual vectors of the alternating form corresponding to an element of the
`n`-th exterior power is the pairing with the wedge product of these dual vectors. -/
theorem toDualAlternatingEquiv_apply [Module.Finite R M] [Module.Projective R M]
    {n : ℕ} (ω : ⋀[R]^n M) (φ : Fin n → Module.Dual R M) :
    toDualAlternatingEquiv ω φ = pairingDual R M n (ιMulti R n φ) ω := by
  simp [toDualAlternatingEquiv, LinearEquiv.dualMap_apply, pairingDualEquiv]

/-- The alternating form corresponding to `v₁ ∧ ⋯ ∧ vₙ` is `(φ₁, …, φₙ) ↦ det (φⱼ vᵢ)`. -/
@[simp]
theorem toDualAlternatingEquiv_ιMulti_apply [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (v : Fin n → M) (φ : Fin n → Module.Dual R M) :
    toDualAlternatingEquiv (ιMulti R n v) φ = (Matrix.of fun i j ↦ φ j (v i)).det := by
  rw [toDualAlternatingEquiv_apply, pairingDual_ιMulti_ιMulti]

/-- **Naturality of `toDualAlternatingEquiv`**: for `f : M →ₗ[R] N`, the alternating form
corresponding to `⋀ⁿ f ω` is the composite of the form corresponding to `ω` with the dual map of
`f`. -/
theorem toDualAlternatingEquiv_map [Module.Finite R M] [Module.Projective R M] [Module.Finite R N]
    [Module.Projective R N] {n : ℕ} (f : M →ₗ[R] N) (ω : ⋀[R]^n M) :
    toDualAlternatingEquiv (map n f ω) =
      (toDualAlternatingEquiv ω).compLinearMap f.dualMap := by
  ext φ
  have h := LinearMap.congr_fun₂ (pairingDual_comp_map_dualMap n f) (ιMulti R n φ) ω
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.dualMap_apply, map_apply_ιMulti] at h
  rw [AlternatingMap.compLinearMap_apply, toDualAlternatingEquiv_apply,
    toDualAlternatingEquiv_apply, ← h, Function.comp_def]

/-- Evaluating the alternating form corresponding to a bivector on two dual vectors. -/
-- Not `@[simp]`: on `ιMulti R 2 v` it would compete with `toDualAlternatingEquiv_ιMulti_apply`.
theorem toDualAlternatingEquiv_apply_eq_toDualBilin [Module.Finite R M] [Module.Projective R M]
    (ω : ⋀[R]^2 M) (v : Fin 2 → Module.Dual R M) :
    toDualAlternatingEquiv ω v = toDualBilin ω (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [toDualAlternatingEquiv_apply, toDualBilin_apply, ← hv]

/-- The inverse equivalence recovers the bilinear pairing on the two given covectors. -/
@[simp] theorem toDualBilin_toDualAlternatingEquiv_symm [Module.Finite R M] [Module.Projective R M]
    (A : (Module.Dual R M) [⋀^Fin 2]→ₗ[R] R) (φ ψ : Module.Dual R M) :
    toDualBilin (toDualAlternatingEquiv.symm A) φ ψ = A ![φ, ψ] := by
  simpa only [toDualAlternatingEquiv_apply_eq_toDualBilin, Matrix.cons_val_zero,
    Matrix.cons_val_one] using
    congrArg (fun f ↦ f ![φ, ψ]) (toDualAlternatingEquiv.apply_symm_apply A)

/-- `exteriorPower.pairingDualEquiv` pairs `φ₁ ∧ ⋯ ∧ φₙ` with `v₁ ∧ ⋯ ∧ vₙ` to `det (φⱼ vᵢ)`. -/
theorem pairingDualEquiv_ιMulti_ιMulti [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (φ : Fin n → Dual R M) (v : Fin n → M) :
    pairingDualEquiv R M n (ιMulti R n φ) (ιMulti R n v) = (Matrix.of fun i j ↦ φ j (v i)).det := by
  rw [coe_pairingDualEquiv, pairingDual_ιMulti_ιMulti]

/-- In degree one, the exterior power pairing is evaluation under `exteriorPower.oneEquiv`. -/
@[simp]
theorem pairingDual_one (φ : ⋀[R]^1 (Dual R M)) (v : ⋀[R]^1 M) :
    pairingDual R M 1 φ v = oneEquiv R (Dual R M) φ (oneEquiv R M v) := by
  obtain ⟨φ, rfl⟩ := (oneEquiv R (Dual R M)).symm.surjective φ
  obtain ⟨v, rfl⟩ := (oneEquiv R M).symm.surjective v
  simp [oneEquiv_symm_apply, pairingDual_ιMulti_ιMulti]

/-- In degree zero, the exterior power pairing is multiplication under `exteriorPower.zeroEquiv`. -/
@[simp]
theorem pairingDual_zero (φ : ⋀[R]^0 (Dual R M)) (v : ⋀[R]^0 M) :
    pairingDual R M 0 φ v = zeroEquiv R (Dual R M) φ * zeroEquiv R M v := by
  obtain ⟨a, rfl⟩ := (zeroEquiv R (Dual R M)).symm.surjective φ
  obtain ⟨b, rfl⟩ := (zeroEquiv R M).symm.surjective v
  simp [zeroEquiv_symm_apply, pairingDual_ιMulti_ιMulti, mul_comm]

/-- **Pairings with wedges of linear forms detect zero tensors.** For a projective module `M` and
any module `P`, an element `y` of `P ⊗ ⋀ⁿ M` is zero as soon as its contraction against the pairing
with every wedge `f₁ ∧ ⋯ ∧ fₙ` of linear forms on `M` is zero. No finiteness of `M` is needed. -/
theorem tensor_eq_zero_of_forall_tensorComponent_pairingDual_ιMulti {P : Type*} [AddCommGroup P]
    [Module R P] [Module.Projective R M] {n : ℕ} {y : P ⊗[R] ⋀[R]^n M}
    (h : ∀ f : Fin n → Dual R M,
      LinearMap.tensorComponent (pairingDual R M n (ιMulti R n f)) y = 0) :
    y = 0 := by
  classical
  -- `M` is a retract `p ∘ₗ s = id` of the free module `F = M →₀ R`, so it suffices that the image
  -- of `y` in `P ⊗ ⋀ⁿ F` vanishes.
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R M)
  suffices hy : (map n s).lTensor P y = 0 by
    simpa [← LinearMap.lTensor_comp_apply, ← map_comp, hs] using
      congrArg ((map n (Finsupp.linearCombination R id)).lTensor P) hy
  -- The coordinates of `⋀ⁿ F` in the basis of wedges of basis vectors are pairings with wedges of
  -- coordinate forms (`exteriorPower.basis_coord`), which pull back along `⋀ⁿ s` to pairings with
  -- wedges of linear forms on `M`.
  let b := Finsupp.basisSingleOne (R := R) (ι := M)
  let : LinearOrder M := linearOrderOfSTO WellOrderingRel
  apply (TensorProduct.equivFinsuppOfBasisRight (b.exteriorPower n)).injective
  ext t
  have hcoord : (b.exteriorPower n).coord t ∘ₗ map n s = pairingDual R M n
      (ιMulti R n (s.dualMap ∘ b.coord ∘ Set.powersetCard.ofFinEmbEquiv.symm t)) := by
    refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp [basis_coord, ιMultiDual, ιMulti_family, Function.comp_def]
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_eq_tensorComponent,
    LinearMap.tensorComponent_lTensor, hcoord, map_zero, zero_apply]
  exact h _

/-- **Linear maps out of a high exterior power vanish.** If `M` is spanned by a finite family `g`,
then every linear map `⋀ⁿ M →ₗ[R] P` is zero once `n` exceeds the size of `g`; taking `P = R`, so
is the dual of `⋀ⁿ M`. -/
theorem subsingleton_linearMap_of_span_eq_top_of_card_lt {P : Type*} [AddCommMonoid P]
    [Module R P] {ι : Type*} [Finite ι] (g : ι → M) (hg : Submodule.span R (Set.range g) = ⊤)
    {n : ℕ} (hn : Nat.card ι < n) :
    Subsingleton (⋀[R]^n M →ₗ[R] P) :=
  have := subsingleton_of_span_eq_top_of_card_lt g hg n hn
  inferInstance

end exteriorPower

namespace IsBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] [Module.Finite S N]
  [Module.Projective S N] {f : M →ₗ[R] N}

/-- If `f : M → N` exhibits the finite projective `S`-module `N` as an extension of scalars of the
`R`-module `M`, then `Hom_R(⋀ⁿ M, S)` is `⋀ⁿ (N^*)`: a wedge of functionals on `N` acts by the
determinant pairing after extending scalars. -/
def exteriorPowerDualEquiv (h : IsBaseChange S f) (n : ℕ) :
    ⋀[S]^n (Dual S N) ≃ₗ[S] (⋀[R]^n M →ₗ[R] S) :=
  exteriorPower.pairingDualEquiv S N n ≪≫ₗ (h.exteriorPowerEquiv n).dualMap ≪≫ₗ
    (LinearMap.liftBaseChangeEquiv S).symm

/-- `IsBaseChange.exteriorPowerDualEquiv` pairs `φ₁ ∧ ⋯ ∧ φₙ` with `v₁ ∧ ⋯ ∧ vₙ` to
`det (φⱼ (f vᵢ))`. -/
@[simp]
theorem exteriorPowerDualEquiv_ιMulti_ιMulti (h : IsBaseChange S f) {n : ℕ}
    (φ : Fin n → Dual S N) (v : Fin n → M) :
    h.exteriorPowerDualEquiv n (exteriorPower.ιMulti S n φ) (exteriorPower.ιMulti R n v) =
      (Matrix.of fun i j ↦ φ j (f (v i))).det := by
  rw [exteriorPowerDualEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearMap.liftBaseChangeEquiv_symm_apply, LinearEquiv.dualMap_apply,
    exteriorPowerEquiv_tmul_ιMulti, one_smul, exteriorPower.pairingDualEquiv_ιMulti_ιMulti]

end IsBaseChange
