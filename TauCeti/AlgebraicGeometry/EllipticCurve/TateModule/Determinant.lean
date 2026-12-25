/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Endomorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.WeilPairing
public import Mathlib.LinearAlgebra.Determinant
-- Proof-only: an isogeny scales the Weil pairing by its degree.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Determinants on the Tate module of an elliptic curve

For an elliptic curve over a field `F`, a separably closed extension `K`, and a prime `ℓ`
invertible in `K`, the determinant of the action of `Gal(K/F)` on `T_ℓ E` is the `ℓ`-adic
cyclotomic character. The statement uses `LinearMap.det` and is independent of a basis of the
Tate module or a generator of `ℤ_ℓ(1)`. For an endomorphism of an elliptic curve `E` over a
separably closed field in which `ℓ` is invertible, the determinant of its action on `T_ℓ E` is its
degree.

The alternating Weil pairing identifies the determinant with the scalar by which an operator
multiplies the pairing (`WeierstrassCurve.det_eq_of_tateModuleWeilPairing_eq_smul`). This uses the
rank-two determinant transformation law `LinearMap.det_eq_of_compl₁₂_self_eq_smul` from
`TauCeti.LinearAlgebra.Determinant.Basic`, together with nondegeneracy of
`WeierstrassCurve.tateModuleWeilPairing`. Cancellation is justified by the rank-one freeness of the
Tate twist, so it does not require a perfect-pairing theorem.

## Main results

* `WeierstrassCurve.det_eq_of_tateModuleWeilPairing_eq_smul`: an operator on `T_ℓ E` scaling the
  Weil pairing by `d` has determinant `d`.
* `TauCeti.det_tateModuleGaloisRepresentation`: the determinant is the cyclotomic character.
* `TauCeti.Isogeny.Hom.det_tateModuleMap`: the determinant of an endomorphism is its degree.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.7–8.
-/

public section

noncomputable section

open scoped WeierstrassCurve

namespace WeierstrassCurve

open TauCeti

open scoped Classical in
/-- **An operator scaling the ℓ-adic Weil pairing has the scalar as its determinant**: if
`e(f x, f y) = d • e(x, y)` for all `x` and `y` in `T_ℓ E`, then `det f = d`. -/
theorem det_eq_of_tateModuleWeilPairing_eq_smul {K : Type*} [Field K] [IsSepClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0)
    {f : TateModule ℓ W.toAffine.Point →ₗ[ℤ_[ℓ]] TateModule ℓ W.toAffine.Point} {d : ℤ_[ℓ]}
    (hf : ∀ x y, W.tateModuleWeilPairing hℓ (f x) (f y) = d • W.tateModuleWeilPairing hℓ x y) :
    LinearMap.det f = d := by
  let : NeZero (ℓ : K) := ⟨hℓ⟩
  let b := (Pi.basisFun ℤ_[ℓ] (Fin 2)).map (W.nonempty_linearEquiv_tateModule hℓ).some.symm
  have hω : W.tateModuleWeilPairing hℓ ≠ 0 := fun h ↦
    b.ne_zero 0 (W.tateModuleWeilPairing_nondegenerate hℓ fun y ↦ by simp [h])
  refine LinearMap.det_eq_of_compl₁₂_self_eq_smul b (W.tateModuleWeilPairing_self hℓ) hω
    (LinearMap.ext₂ fun x y ↦ ?_)
  simpa only [LinearMap.compl₁₂_apply, LinearMap.smul_apply] using hf x y

end WeierstrassCurve

namespace TauCeti

section Galois

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [IsSepClosed K] [Algebra F K]
  {W : WeierstrassCurve F} [W.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **The determinant of the elliptic `ℓ`-adic Galois representation is the cyclotomic
character.** The extension is allowed to be any separably closed extension of the ground
field, and the equality is independent of all choices of bases. -/
@[simp]
theorem det_tateModuleGaloisRepresentation (hℓ : (ℓ : K) ≠ 0) (σ : K ≃ₐ[F] K) :
    LinearMap.det (W.tateModuleGaloisRepresentation ℓ σ) =
      ((cyclotomicCharacter K ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
  -- The Weil pairing API is stated with classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let : NeZero (ℓ : K) := ⟨hℓ⟩
  exact (W⁄K).det_eq_of_tateModuleWeilPairing_eq_smul hℓ fun x y ↦
    (WeierstrassCurve.tateModuleWeilPairing_galoisRepresentation hℓ W σ x y).trans
      (PadicTateTwist.galoisRepresentation_apply_eq_smul σ _)

end Galois

/-- **The determinant of an endomorphism on the Tate module is its degree**, over a separably closed
field in which `ℓ` is invertible (Silverman III.8.6). -/
@[simp]
theorem Isogeny.Hom.det_tateModuleMap {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0)
    (f : Hom W.toAffine W.toAffine) : LinearMap.det (f.tateModuleMap ℓ) = f.degree := by
  -- The Weil pairing API is stated with classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  refine W.det_eq_of_tateModuleWeilPairing_eq_smul hℓ fun x y ↦ ?_
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  refine PadicTateTwist.ext fun n ↦ ?_
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  rw [Nat.cast_smul_eq_nsmul, _root_.map_nsmul, WeierstrassCurve.proj_tateModuleWeilPairing,
    WeierstrassCurve.proj_tateModuleWeilPairing, degree_ofIsogeny]
  exact φ.weilPairing_eq_degree_nsmul_weilPairing (ℓ ^ n) _ (coe_proj_tateModuleMap ℓ _ x n).symm
    (coe_proj_tateModuleMap ℓ _ y n).symm

end TauCeti

end
