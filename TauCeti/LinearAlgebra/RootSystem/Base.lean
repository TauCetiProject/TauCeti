/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.Algebra.Group.Submonoid.Closure

/-!
# Bases of root pairings

This file records basic properties of `RootPairing.Base` that depend only on the definition of a
base in Mathlib and `RootPairing.corootKer`, together with pulling back a base along injective
linear maps (`RootPairing.Base.comapOfInjective`).

## Main definitions

* `RootPairing.Base.comapOfInjective`: pullback of a base along injective `R`-linear maps
  compatible with roots and coroots over a faithful `R`-algebra `S`.

## Main results

* `RootPairing.Base.ext`: a base is determined by its support, the indices of its simple roots.
* `RootPairing.Base.support_comapOfInjective`: `Base.comapOfInjective` leaves `support` unchanged.
* `RootPairing.coroot'_eq_zero_of_forall_mem_support`: a weight killed by the simple coroots is
  killed by every coroot.
* `RootPairing.Base.iInf_ker_coroot'_support_eq_corootKer`: the common kernel of the simple coroot
  functionals equals `P.corootKer`.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **A base is determined by its simple roots.** The other fields of a base are propositions about
its support. -/
@[ext]
theorem Base.ext {P : RootPairing ι R M N} {b b' : P.Base} (h : b.support = b'.support) :
    b = b' := by
  cases b
  cases b'
  subst h
  rfl

section BaseComap

open Function Set

variable {S M₀ N₀ : Type*} [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup N₀] [Module R N₀]
  [Module S M] [IsScalarTower R S M] [Module S N] [IsScalarTower R S N]
  {P₀ : RootPairing ι R M₀ N₀} {P : RootPairing ι S M N} (b : P.Base)
  (fM : M₀ →ₗ[R] M) (fN : N₀ →ₗ[R] N) (hfM : Injective fM) (hfN : Injective fN)
  (hroot : ∀ i, fM (P₀.root i) = P.root i) (hcoroot : ∀ i, fN (P₀.coroot i) = P.coroot i)

/-- **Pullback of a base `b : P.Base`** along injective `R`-linear maps `fM : M₀ →ₗ[R] M` and
`fN : N₀ →ₗ[R] N` over a faithful `R`-algebra `S` compatible with roots and coroots. -/
noncomputable def Base.comapOfInjective : P₀.Base where
  support := b.support
  linearIndepOn_root :=
    (((funext hroot : fM ∘ P₀.root = P.root).symm ▸ b.linearIndepOn_root).restrict_scalars'
      R).of_comp fM
  linearIndepOn_coroot :=
    (((funext hcoroot : fN ∘ P₀.coroot = P.coroot).symm ▸ b.linearIndepOn_coroot).restrict_scalars'
      R).of_comp fN
  root_mem_or_neg_mem i := (fM.toAddMonoidHom.mem_closure_image_or_neg_mem_iff hfM).mp <| by
    simpa only [← image_comp, Function.comp_def, LinearMap.toAddMonoidHom_coe, hroot] using
      b.root_mem_or_neg_mem i
  coroot_mem_or_neg_mem i := (fN.toAddMonoidHom.mem_closure_image_or_neg_mem_iff hfN).mp <| by
    simpa only [← image_comp, Function.comp_def, LinearMap.toAddMonoidHom_coe, hcoroot] using
      b.coroot_mem_or_neg_mem i

/-- `Base.comapOfInjective` leaves `support` unchanged. -/
@[simp] theorem Base.support_comapOfInjective :
    (b.comapOfInjective fM fN hfM hfN hroot hcoroot).support = b.support := (rfl)

end BaseComap

/-- **A weight killed by the simple coroots is killed by every coroot**, since every coroot is an
integer combination of the simple coroots. -/
theorem coroot'_eq_zero_of_forall_mem_support (P : RootPairing ι R M N) (b : P.Base) {x : M}
    (hx : ∀ i ∈ b.support, P.coroot' i x = 0) (j : ι) : P.coroot' j x = 0 :=
  LinearMap.eqOn_span (R := ℤ) (f := (P.toLinearMap x).toAddMonoidHom.toIntLinearMap) (g := 0)
    (by rintro _ ⟨i, hi, rfl⟩; exact hx i hi) (b.coroot_mem_span_int j)

/-- For any base `b`, the common kernel of the *simple* coroot functionals equals `P.corootKer`. -/
theorem Base.iInf_ker_coroot'_support_eq_corootKer {P : RootPairing ι R M N} (b : P.Base) :
    (⨅ i ∈ b.support, LinearMap.ker (P.coroot' i)) = P.corootKer := by
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, RootPairing.mem_corootKer]
  exact ⟨fun hx ↦ P.coroot'_eq_zero_of_forall_mem_support b hx, fun hx i _ ↦ hx i⟩

end RootPairing
