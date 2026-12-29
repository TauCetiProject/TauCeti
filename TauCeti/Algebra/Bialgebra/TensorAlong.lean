/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.RingTheory.TensorProduct.Along
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.Hom.Convolution

/-!
# Base change of a bialgebra along a ring homomorphism

For a ring homomorphism `f : A →+* B` and a commutative bialgebra `H` over `A`, the extension of
scalars `TauCeti.TensorAlong f H = B ⊗[A, f] H` is a bialgebra over `B`, and a Hopf algebra when `H`
is one. The type synonym allows `B = A` with `f` an endomorphism of `A` other than the identity, for
which the structure `f.toAlgebra` cannot be installed as an instance. The case of interest is the
Frobenius of a ring of characteristic `p`, where `Spec (A ⊗[A, f] H)` is the Frobenius twist of the
affine monoid scheme `Spec H`.

## Main definitions

* `TauCeti.TensorAlong.instCoalgebra`, `TauCeti.TensorAlong.instBialgebra`,
  `TauCeti.TensorAlong.instHopfAlgebra`: the structure over `B`.
* `TauCeti.TensorAlong.mapBialgHom`: functoriality in bialgebra homomorphisms.
* `TauCeti.TensorAlong.squareBialgEquiv`: base change along the two composites of a commutative
  square of ring homomorphisms gives the same bialgebra.

## Main results

* `TauCeti.TensorAlong.counit_tmul`, `TauCeti.TensorAlong.comul_one_tmul`: the counit and the
  comultiplication.
* `TauCeti.TensorAlong.mapBialgHom_convPow`: functoriality is compatible with convolution powers.
-/

public section

noncomputable section

open Coalgebra WithConv
open scoped TensorProduct

namespace TauCeti.TensorAlong

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)

section Coalgebra

variable (C : Type*) [AddCommMonoid C] [Module A C] [Coalgebra A C]

/-- The base change `B ⊗[A, f] C` of an `A`-coalgebra is a `B`-coalgebra. -/
instance instCoalgebra : Coalgebra B (TensorAlong f C) :=
  letI := f.toAlgebra
  (inferInstance : Coalgebra B (B ⊗[A] C))

/-- The base change of a cocommutative coalgebra is cocommutative. -/
instance instIsCocomm [IsCocomm A C] : IsCocomm B (TensorAlong f C) :=
  letI := f.toAlgebra
  (inferInstance : IsCocomm B (B ⊗[A] C))

variable {f C}

@[simp]
theorem counit_tmul (b : B) (c : C) :
    counit (R := B) (tmul b c : TensorAlong f C) = b * f (counit (R := A) c) := by
  rw [mul_comm, tmul_def]
  exact letI := f.toAlgebra; TensorProduct.counit_tmul b c

/-- The comultiplication of `B ⊗[A, f] C` on `1 ⊗ c` is the image of the comultiplication of `c`
under the two tautological maps. -/
theorem comul_one_tmul (c : C) :
    comul (R := B) (tmul 1 c : TensorAlong f C) =
      TensorProduct.map (includeRight f C) (includeRight f C) (comul (R := A) c) := by
  let := f.toAlgebra
  have key (z : C ⊗[A] C) : TensorProduct.AlgebraTensorModule.tensorTensorTensorComm A B A B B B C C
      ((1 ⊗ₜ[B] 1) ⊗ₜ[A] z) = TensorProduct.map (includeRight f C) (includeRight f C) z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [tmul_def]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  rw [← key, tmul_def]
  exact TensorProduct.comul_tmul (1 : B) c

end Coalgebra

section Structure

variable (H : Type*) [CommSemiring H]

/-- The base change `B ⊗[A, f] H` of a commutative `A`-bialgebra is a `B`-bialgebra. -/
instance instBialgebra [Bialgebra A H] : Bialgebra B (TensorAlong f H) :=
  letI := f.toAlgebra
  (inferInstance : Bialgebra B (B ⊗[A] H))

/-- The base change `B ⊗[A, f] H` of a commutative Hopf algebra over `A` is a Hopf algebra over
`B`. -/
instance instHopfAlgebra [HopfAlgebra A H] : HopfAlgebra B (TensorAlong f H) :=
  letI := f.toAlgebra
  (inferInstance : HopfAlgebra B (B ⊗[A] H))

end Structure

variable {f} {H K L : Type*} [CommSemiring H] [CommSemiring K] [CommSemiring L]
  [Bialgebra A H] [Bialgebra A K] [Bialgebra A L]

/-- Bialgebra homomorphisms out of `B ⊗[A, f] H` agree once they agree on the tensors `1 ⊗ h`. -/
@[ext high]
theorem bialgHom_ext {C : Type*} [Semiring C] [Bialgebra B C] {φ ψ : TensorAlong f H →ₐc[B] C}
    (h : ∀ x : H, φ (tmul 1 x) = ψ (tmul 1 x)) : φ = ψ :=
  BialgHom.coe_linearMap_injective (TensorAlong.ext h)

section Map

variable (f)

/-- Base change along `f` is functorial: a homomorphism `g : H →ₐc[A] K` of bialgebras induces
`B ⊗[A, f] H →ₐc[B] B ⊗[A, f] K`, sending `b ⊗ h` to `b ⊗ g h`. -/
def mapBialgHom (g : H →ₐc[A] K) : TensorAlong f H →ₐc[B] TensorAlong f K :=
  letI := f.toAlgebra
  Bialgebra.TensorProduct.map (BialgHom.id B B) g

@[simp]
theorem mapBialgHom_tmul (g : H →ₐc[A] K) (b : B) (h : H) :
    mapBialgHom f g (tmul b h) = tmul b (g h) := by
  simp only [tmul_def]
  exact letI := f.toAlgebra; Bialgebra.TensorProduct.map_tmul (BialgHom.id B B) g b h

@[simp]
theorem mapBialgHom_id : mapBialgHom f (BialgHom.id A H) = BialgHom.id B (TensorAlong f H) := by
  ext; simp

theorem mapBialgHom_comp (g' : K →ₐc[A] L) (g : H →ₐc[A] K) :
    mapBialgHom f (g'.comp g) = (mapBialgHom f g').comp (mapBialgHom f g) := by
  ext; simp

/-- Base change along `f` commutes with convolution powers of bialgebra homomorphisms. -/
theorem mapBialgHom_convPow [IsCocomm A H] (g : WithConv (H →ₐc[A] K)) (n : ℕ) :
    toConv (mapBialgHom f (g ^ n).ofConv) = toConv (mapBialgHom f g.ofConv) ^ n := by
  let := f.toAlgebra
  have h := map_pow (BialgHom.convBaseChange K H B) g n
  rw [BialgHom.convBaseChange_apply, BialgHom.convBaseChange_apply] at h
  exact h

end Map

section Square

variable {C D : Type*} [CommSemiring C] [CommSemiring D] {g : B →+* D} {f' : A →+* C} {g' : C →+* D}

/-- Base change along `f` and then along `g` is base change along `g.comp f`. -/
private def towerBialgEquiv (f : A →+* B) (g : B →+* D) (H : Type*) [CommSemiring H]
    [Bialgebra A H] : TensorAlong g (TensorAlong f H) ≃ₐc[D] TensorAlong (g.comp f) H :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  haveI : IsScalarTower A B D := .of_algebraMap_eq' rfl
  Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A B H D

private theorem towerBialgEquiv_symm_tmul (d : D) (h : H) :
    (towerBialgEquiv f g H).symm (tmul d h) = tmul d (tmul 1 h) := by
  simp only [tmul_def]
  exact letI := f.toAlgebra
    letI := g.toAlgebra
    letI := (g.comp f).toAlgebra
    haveI : IsScalarTower A B D := .of_algebraMap_eq' rfl
    Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul A B H D d h

variable (H) in
/-- **Base change along a commutative square.** For ring homomorphisms with
`g.comp f = g'.comp f'`, the base change of `H` along `f` and then `g` is its base change along `f'`
and then `g'`, by `d ⊗ (1 ⊗ h) ↦ d ⊗ (1 ⊗ h)`. -/
def squareBialgEquiv (hsq : g.comp f = g'.comp f') :
    TensorAlong g (TensorAlong f H) ≃ₐc[D] TensorAlong g' (TensorAlong f' H) :=
  (towerBialgEquiv f g H).trans <|
    (hsq ▸ BialgEquiv.refl D _ : TensorAlong (g.comp f) H ≃ₐc[D] TensorAlong (g'.comp f') H).trans
      (towerBialgEquiv f' g' H).symm

@[simp]
theorem squareBialgEquiv_tmul_tmul (hsq : g.comp f = g'.comp f') (d : D) (b : B) (h : H) :
    squareBialgEquiv H hsq (tmul d (tmul b h)) = tmul (g b * d) (tmul 1 h) := by
  have key (k : A →+* D) (hk : g.comp f = k) :
      (hk ▸ BialgEquiv.refl D _ : TensorAlong (g.comp f) H ≃ₐc[D] TensorAlong k H)
        (tmul (g b * d) h) = tmul (g b * d) h := by
    subst hk; rfl
  have hb : (tmul d (tmul b h) : TensorAlong g (TensorAlong f H)) = tmul (g b * d) (tmul 1 h) := by
    rw [← tmul_smul, smul_tmul', smul_eq_mul, mul_one]
  rw [squareBialgEquiv, hb, ← towerBialgEquiv_symm_tmul, BialgEquiv.trans_apply,
    BialgEquiv.trans_apply, BialgEquiv.apply_symm_apply, key, towerBialgEquiv_symm_tmul]

@[simp]
theorem squareBialgEquiv_symm_tmul_tmul (hsq : g.comp f = g'.comp f') (d : D) (c : C) (h : H) :
    (squareBialgEquiv H hsq).symm (tmul d (tmul c h)) = tmul (g' c * d) (tmul 1 h) := by
  have hc : (tmul d (tmul c h) : TensorAlong g' (TensorAlong f' H)) =
      squareBialgEquiv H hsq (tmul (g' c * d) (tmul 1 h)) := by
    rw [squareBialgEquiv_tmul_tmul, map_one, one_mul, ← tmul_smul, smul_tmul', smul_eq_mul, mul_one]
  rw [hc, BialgEquiv.symm_apply_apply]

end Square

end TauCeti.TensorAlong
