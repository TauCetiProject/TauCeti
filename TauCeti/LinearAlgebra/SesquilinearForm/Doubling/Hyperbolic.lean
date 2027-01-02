/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Hyperbolic

/-!
# The hyperbolic model of a doubled hermitian space

Let `K` be a commutative ring with an involution `σ` in which `2` is invertible, and `(V, h)` a
signed hermitian space over `K` with a finite basis `b` indexed by `ι` which has a dual family `d`,
`h bᵢ dⱼ = δᵢⱼ`. The vectors `(bᵢ, bᵢ)` of the diagonal and `(dᵢ, -dᵢ) / 2` of the antidiagonal form
a hyperbolic frame of the doubled space `V ⊕ (-V)`, which therefore is isometric to the hyperbolic
space `H^ι`. A dual family exists for instance over a commutative ring whose non-zero-divisors are
units (`TauCeti.SignedHermitianSpace.exists_form_basis_apply_eq_ite`).

## Main definitions

* `TauCeti.SignedHermitianSpace.IsometryEquiv.hyperbolicDoubled`: the isometry from `H^ι` to the
  doubled space given by a basis of `V` and a dual family.

## Main results

* `TauCeti.SignedHermitianSpace.isHyperbolicFrame_doubled`: dual families of `V` give a hyperbolic
  frame of the doubled space.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace

variable {K V : Type*} [CommRing K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {σ : K →+* K} {ε : ℤˣ} {H : SignedHermitianSpace K V σ ε} {ι : Type*} [DecidableEq ι]

/-- Dual families `b`, `d` of `V` give the hyperbolic frame `(bᵢ, bᵢ)`, `(dᵢ, -dᵢ) / 2` of the
doubled space. -/
theorem isHyperbolicFrame_doubled {b d : ι → V}
    (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) :
    H.doubled.IsHyperbolicFrame (fun i ↦ (b i, b i)) (fun i ↦ (⅟2 : K) • (d i, -d i)) where
  form_left i j := by simp
  form_right i j := by
    rw [doubled_form, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, LinearMap.doubled_apply]
    simp
  form_left_right i j := by
    rw [doubled_form, map_smul, LinearMap.doubled_apply_diag_antidiag, hbd, two_nsmul, ← two_mul,
      smul_eq_mul, invOf_mul_cancel_left]

variable [RingHomInvPair σ σ] [Fintype ι]

/-- **The hyperbolic model of the doubled space.** A basis `b` of `V` with a dual family `d` gives
an isometry from the hyperbolic space `H^ι` to the doubled space `V ⊕ (-V)`. It carries the first
coordinate subspace to the diagonal and the second one to the antidiagonal. -/
noncomputable def IsometryEquiv.hyperbolicDoubled (b : Basis ι K V) {d : ι → V}
    (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) :
    IsometryEquiv (hyperbolic K σ ε ι) H.doubled :=
  .ofSurjective _ (isHyperbolicFrame_doubled hbd).form_hyperbolicFrameMap
    ((isHyperbolicFrame_doubled hbd).surjective_hyperbolicFrameMap
      (b.equivFun.symm.prodCongr b.equivFun.symm).surjective)

/-- The isometry `H^ι ≃ V ⊕ (-V)` is the linear map of the hyperbolic frame `(bᵢ, bᵢ)`,
`(dᵢ, -dᵢ) / 2`. -/
theorem IsometryEquiv.hyperbolicDoubled_apply (b : Basis ι K V) {d : ι → V}
    (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) (z : (ι → K) × (ι → K)) :
    hyperbolicDoubled b hbd z =
      hyperbolicFrameMap K (fun i ↦ (b i, b i)) (fun i ↦ (⅟2 : K) • (d i, -d i)) z :=
  congrFun (coe_ofSurjective _ (isHyperbolicFrame_doubled hbd).form_hyperbolicFrameMap _) z

/-- The underlying linear map of the isometry `H^ι ≃ V ⊕ (-V)` is that of the hyperbolic frame
`(bᵢ, bᵢ)`, `(dᵢ, -dᵢ) / 2`. -/
theorem IsometryEquiv.toLinearMap_hyperbolicDoubled (b : Basis ι K V) {d : ι → V}
    (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) :
    (hyperbolicDoubled b hbd).toLinearEquiv.toLinearMap =
      hyperbolicFrameMap K (fun i ↦ (b i, b i)) (fun i ↦ (⅟2 : K) • (d i, -d i)) :=
  LinearMap.ext (hyperbolicDoubled_apply b hbd)

end TauCeti.SignedHermitianSpace
