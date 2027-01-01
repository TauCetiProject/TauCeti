/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.TensorAlong
public import TauCeti.RingTheory.TensorProduct.Along
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.Hom.Convolution

/-!
# Base change of a bialgebra along a ring homomorphism

For a ring homomorphism `f : A →+* B` and a bialgebra `H` over `A`, the extension of scalars
`TauCeti.TensorAlong f H = B ⊗[A, f] H` is a bialgebra over `B`, and a Hopf algebra when `H` is one.
The type synonym allows `B = A` with `f` an endomorphism of `A` other than the identity, for which
the structure `f.toAlgebra` cannot be installed as an instance. The case of interest is the
Frobenius of a ring of characteristic `p`: for commutative `H`, `Spec (A ⊗[A, f] H)` is then the
Frobenius twist of the affine monoid scheme `Spec H`.

The underlying coalgebra is constructed in `TauCeti.Algebra.Coalgebra.TensorAlong`.

## Main definitions

* `TauCeti.TensorAlong.instBialgebra`, `TauCeti.TensorAlong.instHopfAlgebra`: the structure over
  `B`.
* `RingHom.tensorAlongMapBialgHom`: functoriality in bialgebra homomorphisms.
* `RingHom.tensorAlongTowerBialgEquiv`: base change along `f` and then along `g` is base change
  along `g.comp f`.
* `TauCeti.TensorAlong.congrBialgEquiv`: base changes along equal ring homomorphisms agree.
* `TauCeti.TensorAlong.idBialgEquiv`: base change along the identity changes nothing.
* `RingHom.tensorAlongPowZeroBialgEquiv`, `RingHom.tensorAlongPowSuccBialgEquiv`: base change along
  the powers of an endomorphism `σ`, in terms of base change along `σ`.
* `TauCeti.TensorAlong.squareBialgEquiv`: base change along the two composites of a commutative
  square of ring homomorphisms gives the same bialgebra.

## Main results

* `TauCeti.TensorAlong.antipode_tmul`: the antipode.
* `RingHom.tensorAlongMapBialgHom_convPow`: functoriality is compatible with convolution powers.
-/

public section

noncomputable section

open Coalgebra WithConv
open scoped TensorProduct

namespace TauCeti.TensorAlong

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)

section Structure

variable (H : Type*) [Semiring H]

/-- The base change `B ⊗[A, f] H` of an `A`-bialgebra is a `B`-bialgebra. -/
instance instBialgebra [Bialgebra A H] : Bialgebra B (TensorAlong f H) :=
  letI := f.toAlgebra
  (inferInstance : Bialgebra B (B ⊗[A] H))

/-- The base change `B ⊗[A, f] H` of a Hopf algebra over `A` is a Hopf algebra over `B`. -/
instance instHopfAlgebra [HopfAlgebra A H] : HopfAlgebra B (TensorAlong f H) :=
  letI := f.toAlgebra
  (inferInstance : HopfAlgebra B (B ⊗[A] H))

variable {f H}

/-- The antipode of `B ⊗[A, f] H` is the base change of that of `H`. -/
@[simp]
theorem antipode_tmul [HopfAlgebra A H] (b : B) (h : H) :
    HopfAlgebra.antipode B (tmul b h : TensorAlong f H) = tmul b (HopfAlgebra.antipode A h) := by
  let := f.toAlgebra
  have key : HopfAlgebra.antipode B (A := B ⊗[A] H) (b ⊗ₜ[A] h) =
      b ⊗ₜ[A] HopfAlgebra.antipode A h := by simp
  simpa only [tmul_def] using key

end Structure

variable {f}

/-- Bialgebra homomorphisms out of `B ⊗[A, f] H` agree once they agree on the tensors `1 ⊗ h`. -/
@[ext high]
theorem bialgHom_ext {H C : Type*} [Semiring H] [Algebra A H] [CoalgebraStruct A H]
    [Semiring C] [Algebra B C] [CoalgebraStruct B C] {φ ψ : TensorAlong f H →ₐc[B] C}
    (h : ∀ x : H, φ (tmul 1 x) = ψ (tmul 1 x)) : φ = ψ :=
  BialgHom.coe_linearMap_injective (TensorAlong.ext h)

variable {H K L : Type*} [Semiring H] [Semiring K] [Semiring L]
  [Bialgebra A H] [Bialgebra A K] [Bialgebra A L]

section Map

variable (f)

/-- Base change along `f` is functorial: a homomorphism `g : H →ₐc[A] K` of bialgebras induces
`B ⊗[A, f] H →ₐc[B] B ⊗[A, f] K`, sending `b ⊗ h` to `b ⊗ g h`. -/
def _root_.RingHom.tensorAlongMapBialgHom (g : H →ₐc[A] K) :
    TensorAlong f H →ₐc[B] TensorAlong f K :=
  letI := f.toAlgebra
  Bialgebra.TensorProduct.map (BialgHom.id B B) g

/-- `f.tensorAlongMapBialgHom g` is Mathlib's base change of `g` for `f.toAlgebra`. -/
theorem _root_.RingHom.tensorAlongMapBialgHom_def (g : H →ₐc[A] K) :
    f.tensorAlongMapBialgHom g =
      (letI := f.toAlgebra; Bialgebra.TensorProduct.map (BialgHom.id B B) g) :=
  (rfl)

@[simp]
theorem _root_.RingHom.tensorAlongMapBialgHom_tmul (g : H →ₐc[A] K) (b : B) (h : H) :
    f.tensorAlongMapBialgHom g (tmul b h) = tmul b (g h) := by
  simp only [tmul_def]
  exact letI := f.toAlgebra; Bialgebra.TensorProduct.map_tmul (BialgHom.id B B) g b h

/-- The linear map underlying the base change of a bialgebra homomorphism is the base change of the
underlying linear map. -/
@[simp]
theorem _root_.RingHom.coe_tensorAlongMapBialgHom (g : H →ₐc[A] K) :
    (f.tensorAlongMapBialgHom g : TensorAlong f H →ₗ[B] TensorAlong f K) =
      TensorAlong.map f (g : H →ₗ[A] K) :=
  TensorAlong.ext fun h ↦ by simp

@[simp]
theorem _root_.RingHom.tensorAlongMapBialgHom_id :
    f.tensorAlongMapBialgHom (BialgHom.id A H) = BialgHom.id B (TensorAlong f H) := by
  ext; simp

theorem _root_.RingHom.tensorAlongMapBialgHom_comp (g' : K →ₐc[A] L) (g : H →ₐc[A] K) :
    f.tensorAlongMapBialgHom (g'.comp g) =
      (f.tensorAlongMapBialgHom g').comp (f.tensorAlongMapBialgHom g) := by
  ext; simp

/-- Base change along `f` commutes with convolution powers of bialgebra homomorphisms. -/
theorem _root_.RingHom.tensorAlongMapBialgHom_convPow {K : Type*} [CommSemiring K] [Bialgebra A K]
    [IsCocomm A H] (g : WithConv (H →ₐc[A] K)) (n : ℕ) :
    toConv (f.tensorAlongMapBialgHom (g ^ n).ofConv) =
      toConv (f.tensorAlongMapBialgHom g.ofConv) ^ n := by
  let := f.toAlgebra
  have h := map_pow (BialgHom.convBaseChange K H B) g n
  rw [BialgHom.convBaseChange_apply, BialgHom.convBaseChange_apply] at h
  exact h

end Map

section Tower

variable {D : Type*} [CommSemiring D]

variable (f) in
/-- **Base change composes in stages**: base change along `f` and then along `g` is base change
along `g.comp f`, by `d ⊗ (b ⊗ h) ↦ (g b * d) ⊗ h`. -/
def _root_.RingHom.tensorAlongTowerBialgEquiv (g : B →+* D) (H : Type*) [Semiring H]
    [Bialgebra A H] : TensorAlong g (TensorAlong f H) ≃ₐc[D] TensorAlong (g.comp f) H :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  haveI : IsScalarTower A B D := .of_algebraMap_eq' rfl
  Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A B H D

variable (f) (g : B →+* D)

@[simp]
theorem _root_.RingHom.tensorAlongTowerBialgEquiv_tmul_tmul (d : D) (b : B) (h : H) :
    f.tensorAlongTowerBialgEquiv g H (tmul d (tmul b h)) = tmul (g b * d) h := by
  simp only [tmul_def]
  exact letI := f.toAlgebra
    letI := g.toAlgebra
    letI := (g.comp f).toAlgebra
    haveI : IsScalarTower A B D := .of_algebraMap_eq' rfl
    Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul A B H D d b h

@[simp]
theorem _root_.RingHom.tensorAlongTowerBialgEquiv_symm_tmul (d : D) (h : H) :
    (f.tensorAlongTowerBialgEquiv g H).symm (tmul d h) = tmul d (tmul 1 h) := by
  apply (f.tensorAlongTowerBialgEquiv g H).injective
  simp

end Tower

section Congr

variable (H) in
/-- **Base changes along equal ring homomorphisms agree**, by `b ⊗ h ↦ b ⊗ h`. -/
def congrBialgEquiv {f₁ f₂ : A →+* B} (hf : f₁ = f₂) :
    TensorAlong f₁ H ≃ₐc[B] TensorAlong f₂ H :=
  hf ▸ BialgEquiv.refl B _

@[simp]
theorem congrBialgEquiv_rfl : congrBialgEquiv H (rfl : f = f) = BialgEquiv.refl B _ :=
  (rfl)

@[simp]
theorem congrBialgEquiv_tmul {f₁ f₂ : A →+* B} (hf : f₁ = f₂) (b : B)
    (h : H) : congrBialgEquiv H hf (tmul b h) = tmul b h := by
  subst hf; simp

@[simp]
theorem congrBialgEquiv_symm {f₁ f₂ : A →+* B} (hf : f₁ = f₂) :
    (congrBialgEquiv H hf).symm =
      congrBialgEquiv H hf.symm := by
  ext x
  apply EquivLike.injective (congrBialgEquiv H hf)
  rw [BialgEquiv.apply_symm_apply]
  subst hf
  simp

/-- Successive transports along equalities of ring homomorphisms compose. -/
@[simp]
theorem congrBialgEquiv_trans {f₁ f₂ f₃ : A →+* B} (hf : f₁ = f₂) (hg : f₂ = f₃) :
    (congrBialgEquiv H hf).trans (congrBialgEquiv H hg) = congrBialgEquiv H (hf.trans hg) := by
  subst hf hg
  ext x
  simp

/-- Successive transports along equalities of ring homomorphisms compose, on elements. With
`congrBialgEquiv_symm` and `congrBialgEquiv_rfl`, this cancels a transport and its inverse. -/
@[simp]
theorem congrBialgEquiv_congrBialgEquiv {f₁ f₂ f₃ : A →+* B} (hf : f₁ = f₂) (hg : f₂ = f₃)
    (x : TensorAlong f₁ H) :
    congrBialgEquiv H hg (congrBialgEquiv H hf x) = congrBialgEquiv H (hf.trans hg) x := by
  rw [← congrBialgEquiv_trans hf hg, BialgEquiv.trans_apply]

/-- Successive transports along equalities of ring homomorphisms compose, as morphisms. -/
@[simp]
theorem congrBialgEquiv_toBialgHom_comp {f₁ f₂ f₃ : A →+* B} (hf : f₁ = f₂) (hg : f₂ = f₃) :
    (congrBialgEquiv H hg).toBialgHom.comp (congrBialgEquiv H hf).toBialgHom =
      (congrBialgEquiv H (hf.trans hg)).toBialgHom := by
  rw [← congrBialgEquiv_trans hf hg, BialgEquiv.trans_toBialgHom]

end Congr

section Id

variable (A H) in
/-- **Base change along the identity changes nothing**, by `a ⊗ h ↦ a • h`. -/
def idBialgEquiv : TensorAlong (RingHom.id A) H ≃ₐc[A] H :=
  letI := (RingHom.id A).toAlgebra
  -- By definition, `(RingHom.id A).toAlgebra` is `Algebra.id A`, the structure used by `lid`.
  Bialgebra.TensorProduct.lid A H

@[simp]
theorem idBialgEquiv_tmul (a : A) (h : H) : idBialgEquiv A H (tmul a h) = a • h := by
  rw [tmul_def]
  -- By definition, `(RingHom.id A).toAlgebra` is `Algebra.id A`, the structure used by `lid_tmul`.
  exact Bialgebra.TensorProduct.lid_tmul a h

@[simp]
theorem idBialgEquiv_symm_apply (h : H) : (idBialgEquiv A H).symm h = tmul 1 h := by
  apply EquivLike.injective (idBialgEquiv A H)
  simp

end Id

section Pow

variable (σ : A →+* A)

/-- Base change along the zeroth power of an endomorphism `σ` of `A` changes nothing, by
`a ⊗ h ↦ a • h`. -/
def _root_.RingHom.tensorAlongPowZeroBialgEquiv (H : Type*) [Semiring H] [Bialgebra A H] :
    TensorAlong (σ ^ 0) H ≃ₐc[A] H :=
  (congrBialgEquiv H ((pow_zero σ).trans RingHom.one_def)).trans (idBialgEquiv A H)

@[simp]
theorem _root_.RingHom.tensorAlongPowZeroBialgEquiv_tmul (a : A) (h : H) :
    σ.tensorAlongPowZeroBialgEquiv H (tmul a h) = a • h := by
  simp [RingHom.tensorAlongPowZeroBialgEquiv]

@[simp]
theorem _root_.RingHom.tensorAlongPowZeroBialgEquiv_symm_apply (h : H) :
    (σ.tensorAlongPowZeroBialgEquiv H).symm h = tmul 1 h := by
  apply EquivLike.injective (σ.tensorAlongPowZeroBialgEquiv H)
  simp

/-- **Base change along the powers of an endomorphism `σ` of `A`**: base change along `σ` and then
along `σ ^ n` is base change along `σ ^ (n + 1)`, by `a ⊗ (b ⊗ h) ↦ ((σ ^ n) b * a) ⊗ h`. -/
def _root_.RingHom.tensorAlongPowSuccBialgEquiv (n : ℕ) (H : Type*) [Semiring H] [Bialgebra A H] :
    TensorAlong (σ ^ n) (TensorAlong σ H) ≃ₐc[A] TensorAlong (σ ^ (n + 1)) H :=
  (σ.tensorAlongTowerBialgEquiv (σ ^ n) H).trans <|
    congrBialgEquiv H ((pow_succ σ n).trans (RingHom.mul_def _ _)).symm

@[simp]
theorem _root_.RingHom.tensorAlongPowSuccBialgEquiv_tmul_tmul (n : ℕ) (a b : A) (h : H) :
    σ.tensorAlongPowSuccBialgEquiv n H (tmul a (tmul b h)) = tmul ((σ ^ n) b * a) h := by
  simp [RingHom.tensorAlongPowSuccBialgEquiv]

@[simp]
theorem _root_.RingHom.tensorAlongPowSuccBialgEquiv_symm_tmul (n : ℕ) (a : A) (h : H) :
    (σ.tensorAlongPowSuccBialgEquiv n H).symm (tmul a h) = tmul a (tmul 1 h) := by
  apply EquivLike.injective (σ.tensorAlongPowSuccBialgEquiv n H)
  simp

end Pow

section Square

variable {C D : Type*} [CommSemiring C] [CommSemiring D] {g : B →+* D} {f' : A →+* C} {g' : C →+* D}

variable (H) in
/-- **Base change along a commutative square.** For ring homomorphisms with
`g.comp f = g'.comp f'`, the base change of `H` along `f` and then `g` is its base change along `f'`
and then `g'`, by `d ⊗ (1 ⊗ h) ↦ d ⊗ (1 ⊗ h)`. -/
def squareBialgEquiv (hsq : g.comp f = g'.comp f') :
    TensorAlong g (TensorAlong f H) ≃ₐc[D] TensorAlong g' (TensorAlong f' H) :=
  (f.tensorAlongTowerBialgEquiv g H).trans <|
    (congrBialgEquiv H hsq).trans (f'.tensorAlongTowerBialgEquiv g' H).symm

@[simp]
theorem squareBialgEquiv_tmul_tmul (hsq : g.comp f = g'.comp f') (d : D) (b : B) (h : H) :
    squareBialgEquiv H hsq (tmul d (tmul b h)) = tmul (g b * d) (tmul 1 h) := by
  simp [squareBialgEquiv]

@[simp]
theorem squareBialgEquiv_symm_tmul_tmul (hsq : g.comp f = g'.comp f') (d : D) (c : C) (h : H) :
    (squareBialgEquiv H hsq).symm (tmul d (tmul c h)) = tmul (g' c * d) (tmul 1 h) := by
  apply (squareBialgEquiv H hsq).injective
  simp [tmul_tmul d c]

end Square

end TauCeti.TensorAlong
