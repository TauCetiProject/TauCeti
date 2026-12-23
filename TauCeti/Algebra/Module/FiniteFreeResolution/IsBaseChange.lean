/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.FiniteFreeResolution.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change of finite free resolutions of modules flat over the base

Let `A` be an algebra over a commutative ring `R`, flat as an `R`-module, and `M` an `A`-module
that is flat over `R`. Let `φ : A → B` exhibit `B` as the base change `S ⊗[R] A` to a commutative
`R`-algebra `S`, and `N` a `B`-module identified with `S ⊗[R] M` compatibly with `φ`. A finite free
resolution `0 → Fₙ → ⋯ → F₀ → M → 0` over `A` has kernels that are flat over `R`, so tensoring
with `S` keeps it exact, and gives a finite free resolution of `N` over `B` of the same length. No
flatness of `S` over `R` is needed; compare `TauCeti.Module.HasFiniteFreeResolutionLE.baseChange`,
which instead asks `S` to be flat over a commutative `R` and makes no flatness assumption on `M`.

## Main results

* `TauCeti.Module.HasFiniteFreeResolutionLE.of_isBaseChange`: `N` has a finite free resolution of
  length at most `n` over `B` when `M` has one over `A`.
* `TauCeti.Module.HasFiniteFreeResolution.of_isBaseChange`: `N` has a finite free resolution over
  `B` when `M` has one over `A`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter VIII, §5.
-/

public section

open LinearMap TensorProduct

namespace TauCeti.Module

universe u v

variable {R S : Type*} {A M : Type u} {B N : Type v} [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module B N] [Module S N] [IsScalarTower S B N]

/-- **Base change of finite free resolutions for modules flat over the base.** Let `A` be a flat
`R`-algebra and `M` an `A`-module that is flat over `R`. Let `φ : A → B` exhibit `B` as the base
change `S ⊗[R] A` to a commutative `R`-algebra `S`, and `e : S ⊗[R] M ≃ N` identify the `B`-module
`N` with the base change of `M`, compatibly with `φ`. If `M` has a finite free resolution of length
at most `n` over `A`, then `N` has one of length at most `n` over `B`. -/
theorem HasFiniteFreeResolutionLE.of_isBaseChange [Module.Flat R A] [Module.Flat R M] {n : ℕ}
    (h : HasFiniteFreeResolutionLE A n M) (φ : A →ₐ[R] B) (hφ : IsBaseChange S φ.toLinearMap)
    (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x)) :
    HasFiniteFreeResolutionLE B n N := by
  induction n generalizing M N with
  | zero =>
    obtain ⟨_, _⟩ := hasFiniteFreeResolutionLE_zero_iff.mp h
    -- A basis `Aʳ ≃ M` has the base change `Bʳ ≃ N`.
    let b : (Fin _ → A) ≃ₗ[A] M :=
      ((Module.Free.chooseBasis A M).reindex (Fintype.equivFin _)).equivFun.symm
    obtain ⟨b', hb'⟩ := hφ.exists_restrictScalars_eq_baseChange he b.toLinearMap
    have hb : Function.Bijective b' := by
      rw [← coe_restrictScalars S b', hb', coe_comp, coe_comp, baseChange_eq_lTensor]
      exact e.bijective.comp ((LinearEquiv.lTensor S (b.restrictScalars R)).bijective.comp
        (hφ.finitePow _).equiv.symm.bijective)
    have : Module.Free B N := .of_equiv (LinearEquiv.ofBijective b' hb)
    have : Module.Finite B N := .equiv (LinearEquiv.ofBijective b' hb)
    exact hasFiniteFreeResolutionLE_zero
  | succ n ih =>
    obtain ⟨k, f, hf, hK⟩ := hasFiniteFreeResolutionLE_succ_iff.mp h
    obtain ⟨f', eK, -, hf', heK⟩ := hφ.exists_surjective_ker_equiv he hf
    have : Module.Flat R (ker f) := Function.Exact.flat_left_of_injective_of_surjective
      (f := (ker f).subtype.restrictScalars R) (g := f.restrictScalars R)
      (by simpa only [coe_restrictScalars] using exact_subtype_ker_map f) (ker f).injective_subtype
      (by rwa [coe_restrictScalars])
    exact hasFiniteFreeResolutionLE_succ_iff.mpr ⟨k, f', hf', ih hK eK heK⟩

/-- **Base change of finite free resolutions for modules flat over the base.** In the setting of
`TauCeti.Module.HasFiniteFreeResolutionLE.of_isBaseChange`, if `M` has a finite free resolution
over `A`, then `N` has one over `B`. -/
theorem HasFiniteFreeResolution.of_isBaseChange [Module.Flat R A] [Module.Flat R M]
    (h : HasFiniteFreeResolution A M) (φ : A →ₐ[R] B) (hφ : IsBaseChange S φ.toLinearMap)
    (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x)) :
    HasFiniteFreeResolution B N :=
  have ⟨n, h⟩ := hasFiniteFreeResolution_iff.mp h
  hasFiniteFreeResolution_iff.mpr ⟨n, h.of_isBaseChange φ hφ e he⟩

end TauCeti.Module
