/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.Flat.Pi

/-!
# Base change of resolutions of modules flat over the base

Let `A` be an algebra over a commutative ring `R`, flat as an `R`-module, and `M` an `A`-module
that is flat over `R`. Let `B` be the base change of `A` to a commutative `R`-algebra `S`, through
an `R`-algebra map `φ : A → B` exhibiting `B` as `S ⊗[R] A`, and `N` a `B`-module identified with
`S ⊗[R] M` compatibly with `φ`. A resolution of `M` by finite free `A`-modules consists of flat
`R`-modules, and so do its kernels; so it stays exact after tensoring with `S`, and becomes a
resolution of `N` by finite free `B`-modules. No flatness of `S` over `R` is needed.

For a group `G`, this is how the finiteness types of `G` change with the coefficient ring:
`A = R[G]`, `B = S[G]`, and `M = R` the trivial module, which is free over `R`.

## Main results

* `TauCeti.Huber.IsPseudoCoherentOver.of_isBaseChange`: `N` is `m`-pseudocoherent over `B` when
  `M` is over `A`.
* `TauCeti.Module.IsFPD.of_isBaseChange`: `N` has a finite projective resolution of length at
  most `m` over `B` when `M` has one over `A`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter VIII, §5.
-/

public section

open LinearMap TensorProduct

namespace TauCeti.Huber.IsPseudoCoherentOver

variable {R S A B M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module B N] [Module S N] [IsScalarTower S B N]

/-- In a resolution `⋯ → F₁ → F₀ → M → 0` by finite free `A`-modules, with `A` and `M` flat over
`R`, the cokernel of `d i : Fᵢ₊₁ → Fᵢ` is flat over `R` as long as the resolution is exact at
`M, F₀, …, Fᵢ`: it is `M` for `i = 0`, and the image of `d (i - 1)` otherwise. -/
private theorem flat_quotient_range [Module.Flat R A] [Module.Flat R M] {n : ℕ → ℕ}
    {d : ∀ i, (Fin (n (i + 1)) → A) →ₗ[A] (Fin (n i) → A)} {ε : (Fin (n 0) → A) →ₗ[A] M}
    (hε : Function.Surjective ε) (h₀ : Function.Exact (d 0) ε) :
    ∀ i, (∀ j < i, Function.Exact (d (j + 1)) (d j)) →
      Module.Flat R ((Fin (n i) → A) ⧸ range ((d i).restrictScalars R))
  | 0, _ =>
    have h : Function.Exact ((d 0).restrictScalars R) (ε.restrictScalars R) := by
      simpa only [coe_restrictScalars] using h₀
    .of_linearEquiv (h.linearEquivOfSurjective (by rwa [coe_restrictScalars]))
  | j + 1, hd =>
    have := flat_quotient_range hε h₀ j fun k hk ↦ hd k (by omega)
    have := Submodule.flat_of_flat_quotient (range ((d j).restrictScalars R))
    have h : Function.Exact ((d (j + 1)).restrictScalars R) ((d j).restrictScalars R) := by
      simpa only [coe_restrictScalars] using hd j (by omega)
    .of_linearEquiv (h.rangeRestrict.linearEquivOfSurjective (surjective_rangeRestrict _))

/-- **Base change of pseudocoherence for modules flat over the base.** Let `A` be a flat
`R`-algebra and `M` an `A`-module that is flat over `R`. Let `φ : A → B` exhibit `B` as the base
change `S ⊗[R] A` to a commutative `R`-algebra `S`, and `e : S ⊗[R] M ≃ N` identify the `B`-module
`N` with the base change of `M`, compatibly with `φ`. If `M` is `m`-pseudocoherent over `A`, then
`N` is `m`-pseudocoherent over `B`. The algebra `S` need not be flat over `R`. -/
theorem of_isBaseChange [Module.Flat R A] [Module.Flat R M] {m : ℕ∞}
    (h : IsPseudoCoherentOver A M m) (φ : A →ₐ[R] B) (hφ : IsBaseChange S φ.toLinearMap)
    (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x)) :
    IsPseudoCoherentOver B N m := by
  obtain ⟨n, d, ε, hε, h₀, hd⟩ := (isPseudoCoherentOver_iff A M m).mp h
  -- Over `S`, the base changes `d'` and `ε'` of the resolution are `S ⊗[R] d` and `S ⊗[R] ε`,
  -- read through the identifications `S ⊗[R] Aᵏ ≃ Bᵏ`.
  choose d' hd' using fun i ↦ hφ.exists_restrictScalars_eq_baseChange
    (hφ.finitePow_equiv_one_tmul_smul (Fin (n i))) (d i)
  obtain ⟨ε', -, hε', hε'surj, -⟩ := hφ.exists_surjective_ker_equiv he hε
  refine (isPseudoCoherentOver_iff B N m).mpr ⟨n, d', ε', hε'surj, fun hm ↦ ?_, fun i hi ↦ ?_⟩
  · rw [← coe_restrictScalars S (d' 0), ← coe_restrictScalars S ε', hd', hε', comp_assoc,
      LinearEquiv.conj_exact_iff_exact, LinearEquiv.precomp_exact_iff_exact,
      LinearEquiv.postcomp_exact_iff_exact]
    exact lTensor_exact S (by simpa only [coe_restrictScalars] using h₀ hm)
      (by rwa [coe_restrictScalars])
  · rw [← coe_restrictScalars S (d' (i + 1)), ← coe_restrictScalars S (d' i), hd', hd',
      comp_assoc, LinearEquiv.conj_exact_iff_exact, LinearEquiv.precomp_exact_iff_exact,
      LinearEquiv.postcomp_exact_iff_exact]
    -- Exactness at `Fᵢ₊₁` survives tensoring, since `Fᵢ ⧸ range (d i)` is flat over `R`.
    have hle (j : ℕ) (hj : j ≤ i) : ((j + 2 : ℕ) : ℕ∞) ≤ m := le_trans (by gcongr) hi
    have := flat_quotient_range (R := R) hε (h₀ (le_trans (by simp) (hle 0 i.zero_le))) i
      fun j hj ↦ hd j (hle j hj.le)
    exact exact_lTensor_of_flat_quotient_range S
      (by simpa only [coe_restrictScalars] using hd i hi)

end TauCeti.Huber.IsPseudoCoherentOver

namespace TauCeti.Module.IsFPD

universe u v

variable {R S : Type*} {A M : Type u} {B N : Type v} [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module B N] [Module S N] [IsScalarTower S B N]

/-- In the setting of `TauCeti.Module.IsFPD.of_isBaseChange`, a finitely generated projective
`A`-module `M` has a finitely generated projective base change `N`: the base change of a retraction
`Aʳ → M` with section `s` is a retraction `Bʳ → N`, whose section is the base change of `s`. -/
private theorem projective_finite_of_isBaseChange [Module.Projective A M] [Module.Finite A M]
    {φ : A →ₐ[R] B} (hφ : IsBaseChange S φ.toLinearMap) {e : S ⊗[R] M ≃ₗ[S] N}
    (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x)) :
    Module.Projective B N ∧ Module.Finite B N := by
  obtain ⟨r, π, s, -, -, hπs⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let c := (hφ.finitePow (Fin r)).equiv
  obtain ⟨π', hπ'⟩ := hφ.exists_restrictScalars_eq_baseChange he π
  obtain ⟨p', hp'⟩ :=
    hφ.exists_restrictScalars_eq_baseChange (hφ.finitePow_equiv_one_tmul_smul (Fin r)) (s ∘ₗ π)
  -- The base change of `s` is a section of `π'`; it is `B`-linear, as it composes with the
  -- surjection `π'` to the `B`-linear base change `p'` of `s ∘ π`.
  let s'' : N →ₗ[S] (Fin r → B) :=
    c.toLinearMap ∘ₗ (s.restrictScalars R).baseChange S ∘ₗ e.symm.toLinearMap
  have hs'' (y : Fin r → B) : s'' (π' y) = p' y := by
    have h₁ := LinearMap.congr_fun hπ' y
    have h₂ := LinearMap.congr_fun hp' y
    simp only [coe_restrictScalars] at h₁ h₂
    simp [s'', h₁, h₂, c, baseChange_comp]
  have hid : (π.restrictScalars R).baseChange S ∘ₗ (s.restrictScalars R).baseChange S = .id := by
    rw [← baseChange_comp, ← restrictScalars_comp, hπs]
    ext
    simp
  have hπs' (z : N) : π' (s'' z) = z := by
    have h₁ := LinearMap.congr_fun hπ' (s'' z)
    simp only [coe_restrictScalars] at h₁
    rw [h₁]
    simpa [s'', c] using congr_arg e (LinearMap.congr_fun hid (e.symm z))
  have hπ'surj : Function.Surjective π' := Function.RightInverse.surjective hπs'
  let s' : N →ₗ[B] (Fin r → B) :=
    { toFun := s''
      map_add' := map_add s''
      map_smul' := fun b z ↦ by
        obtain ⟨y, rfl⟩ := hπ'surj z
        rw [← map_smul, hs'', hs'', map_smul, RingHom.id_apply] }
  exact ⟨.of_split s' π' (LinearMap.ext hπs'), .of_surjective π' hπ'surj⟩

/-- **Base change of finite projective dimension for modules flat over the base.** In the setting
of `TauCeti.Huber.IsPseudoCoherentOver.of_isBaseChange`, if `M` has a resolution of length at most
`m` by finitely generated projective `A`-modules, then `N` has one of length at most `m` by
finitely generated projective `B`-modules. -/
theorem of_isBaseChange [Module.Flat R A] [Module.Flat R M] {m : ℕ} (h : IsFPD A M m)
    (φ : A →ₐ[R] B) (hφ : IsBaseChange S φ.toLinearMap)
    (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x)) :
    IsFPD B N m := by
  induction m generalizing M N with
  | zero =>
    obtain ⟨_, _⟩ := zero_iff.mp h
    obtain ⟨_, _⟩ := projective_finite_of_isBaseChange hφ he
    exact .of_projective
  | succ m ih =>
    have := h.isPseudoCoherentOver.finite
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' A M
    obtain ⟨f', eK, -, hf', heK⟩ := hφ.exists_surjective_ker_equiv he hf
    have : Module.Flat R (ker f) :=
      (exact_subtype_ker_map (f.restrictScalars R)).flat_left_of_injective_of_surjective
        (ker f).injective_subtype hf
    exact (succ_iff_ker hf').mpr (ih ((succ_iff_ker hf).mp h) eK heK)

end TauCeti.Module.IsFPD
