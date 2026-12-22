/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.RingTheory.Flat.Extensions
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
* `TauCeti.Module.exists_restrictScalars_eq_baseChange`: a map `Aᵏ → M` has a `B`-linear base
  change `Bᵏ → N`.
* `TauCeti.Module.exists_surjective_ker_equiv`: the base change of a surjection `Aᵏ → M` is a
  surjection `Bᵏ → N` whose kernel is the base change of the original kernel.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter VIII, §5.
-/

public section

open LinearMap TensorProduct

namespace TauCeti.Module

variable {R S A B M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module B N] [Module S N] [IsScalarTower S B N]

/-- **Base change of a map from a finite free module.** Let `φ : A → B` exhibit `B` as the base
change `S ⊗[R] A`, and `e : S ⊗[R] M ≃ N` identify the `B`-module `N` with the base change of the
`A`-module `M`, compatibly with `φ`. Then every `A`-linear `f : Aᵏ → M` has a `B`-linear base
change `f' : Bᵏ → N`, which over `S` is `S ⊗[R] f` read through `S ⊗[R] Aᵏ ≃ Bᵏ` and `e`. -/
theorem exists_restrictScalars_eq_baseChange {φ : A →ₐ[R] B}
    (hφ : IsBaseChange S φ.toLinearMap) {e : S ⊗[R] M ≃ₗ[S] N}
    (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x)) {k : ℕ}
    (f : (Fin k → A) →ₗ[A] M) :
    ∃ f' : (Fin k → B) →ₗ[B] N, f'.restrictScalars S =
      (e.toLinearMap ∘ₗ (f.restrictScalars R).baseChange S) ∘ₗ
        (hφ.finitePow (Fin k)).equiv.symm.toLinearMap := by
  -- Send the basis vectors of `Bᵏ` to the images under `e` of the values of `f` on those of `Aᵏ`.
  refine ⟨Fintype.linearCombination B fun j ↦ e (1 ⊗ₜ f fun i ↦ if j = i then 1 else 0),
    (LinearEquiv.eq_comp_toLinearMap_symm _ _).mpr (LinearMap.ext fun t ↦ ?_)⟩
  induction t using TensorProduct.inductionOn with
  | tmul s x =>
    simp only [coe_comp, Function.comp_apply, IsBaseChange.equiv_tmul, baseChange_tmul,
      coe_restrictScalars, LinearEquiv.coe_toLinearMap]
    rw [pi_apply_eq_sum_univ f x, map_smul_of_tower, ← mul_one s, ← smul_eq_mul, ← smul_tmul',
      map_smul, tmul_sum, map_sum]
    simp [Fintype.linearCombination_apply, he]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- **Kernels of free presentations under base change.** In the setting of
`TauCeti.Module.exists_restrictScalars_eq_baseChange`, let `f : Aᵏ → M` be surjective and `M` flat
over `R`. Then the base change `f' : Bᵏ → N` of `f` is surjective, and its kernel is the base
change of `ker f`, compatibly with `φ`. -/
theorem exists_surjective_ker_equiv [Module.Flat R M] {φ : A →ₐ[R] B}
    (hφ : IsBaseChange S φ.toLinearMap) {e : S ⊗[R] M ≃ₗ[S] N}
    (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x)) {k : ℕ}
    {f : (Fin k → A) →ₗ[A] M} (hf : Function.Surjective f) :
    ∃ (f' : (Fin k → B) →ₗ[B] N) (eK : S ⊗[R] ker f ≃ₗ[S] ker f'), Function.Surjective f' ∧
      ∀ (a : A) (x : ker f), eK (1 ⊗ₜ (a • x)) = φ a • eK (1 ⊗ₜ x) := by
  obtain ⟨f', hf'⟩ := exists_restrictScalars_eq_baseChange hφ he f
  let c := (hφ.finitePow (Fin k)).equiv
  let ι := (ker f).subtype.restrictScalars R
  -- Tensoring `0 → ker f → Aᵏ → M → 0` with `S` keeps it exact, as `M` is flat over `R`.
  have hex : Function.Exact (ι.lTensor S) ((f.restrictScalars R).lTensor S) :=
    lTensor_exact S (exact_subtype_ker_map (f.restrictScalars R)) hf
  have hinj : Function.Injective (ι.lTensor S) :=
    lTensor_injective_of_exact_of_flat (f.restrictScalars R) hf ι (ker f).injective_subtype
      (exact_subtype_ker_map (f.restrictScalars R)) S
  let g : S ⊗[R] ker f →ₗ[S] (Fin k → B) := c.toLinearMap ∘ₗ ι.baseChange S
  have hg : Function.Injective g := c.injective.comp hinj
  -- The image of `g` is `ker f'`, by exactness of the tensored sequence.
  have hker (y : Fin k → B) : y ∈ ker f' ↔ ∃ t, g t = y := by
    have := LinearMap.congr_fun hf' y
    simp only [coe_restrictScalars] at this
    simp only [mem_ker, this, coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.map_eq_zero_iff, g]
    rw [baseChange_eq_lTensor]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := (hex _).mp h
      exact ⟨t, by rw [baseChange_eq_lTensor, ht]; simp [c]⟩
    · rintro ⟨t, rfl⟩
      simpa [c, baseChange_eq_lTensor] using hex.apply_apply_eq_zero t
  let g' : S ⊗[R] ker f →ₗ[S] ker f' :=
    { toFun t := ⟨g t, (hker _).mpr ⟨t, rfl⟩⟩
      map_add' t₁ t₂ := Subtype.ext (map_add g t₁ t₂)
      map_smul' s t := Subtype.ext (map_smul g s t) }
  have hg' : Function.Bijective g' := by
    refine ⟨fun t₁ t₂ h ↦ hg ?_, fun y ↦ ?_⟩
    · simpa [g'] using congr_arg Subtype.val h
    · obtain ⟨t, ht⟩ := (hker y).mp y.property
      exact ⟨t, Subtype.ext (by simpa [g'] using ht)⟩
  refine ⟨f', LinearEquiv.ofBijective g' hg', ?_, fun a x ↦ ?_⟩
  · rw [← coe_restrictScalars S f', hf']
    simpa [baseChange_eq_lTensor] using
      e.surjective.comp ((lTensor_surjective S hf).comp c.symm.surjective)
  · ext i
    simp [g', g, ι, c, IsBaseChange.equiv_tmul]

end TauCeti.Module

namespace TauCeti.Huber.IsPseudoCoherentOver

open TauCeti.Module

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
    have h : Function.Exact ((d 0).restrictScalars R) (ε.restrictScalars R) := h₀
    .of_linearEquiv (h.linearEquivOfSurjective hε)
  | j + 1, hd =>
    have := flat_quotient_range hε h₀ j fun k hk ↦ hd k (by omega)
    have := Submodule.flat_of_flat_quotient (range ((d j).restrictScalars R))
    have h : Function.Exact ((d (j + 1)).restrictScalars R) ((d j).restrictScalars R) :=
      hd j (by omega)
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
  -- read through the identifications `c k : S ⊗[R] Aᵏ ≃ Bᵏ`.
  let c (k : ℕ) : S ⊗[R] (Fin k → A) ≃ₗ[S] (Fin k → B) := (hφ.finitePow (Fin k)).equiv
  have hc (k : ℕ) (a : A) (x : Fin k → A) : c k (1 ⊗ₜ (a • x)) = φ a • c k (1 ⊗ₜ x) := by
    ext
    simp [c, IsBaseChange.equiv_tmul]
  choose d' hd' using fun i ↦ exists_restrictScalars_eq_baseChange hφ (hc (n i)) (d i)
  obtain ⟨ε', hε'⟩ := exists_restrictScalars_eq_baseChange hφ he ε
  refine (isPseudoCoherentOver_iff B N m).mpr ⟨n, d', ε', ?_, fun hm ↦ ?_, fun i hi ↦ ?_⟩
  · rw [← coe_restrictScalars S ε', hε']
    simpa [baseChange_eq_lTensor] using
      e.surjective.comp ((lTensor_surjective S hε).comp (c (n 0)).symm.surjective)
  · rw [← coe_restrictScalars S (d' 0), ← coe_restrictScalars S ε', hd', hε', comp_assoc,
      LinearEquiv.conj_exact_iff_exact, LinearEquiv.precomp_exact_iff_exact,
      LinearEquiv.postcomp_exact_iff_exact]
    exact lTensor_exact S (h₀ hm) hε
  · rw [← coe_restrictScalars S (d' (i + 1)), ← coe_restrictScalars S (d' i), hd', hd',
      comp_assoc, LinearEquiv.conj_exact_iff_exact, LinearEquiv.precomp_exact_iff_exact,
      LinearEquiv.postcomp_exact_iff_exact]
    -- Exactness at `Fᵢ₊₁` survives tensoring, since `Fᵢ ⧸ range (d i)` is flat over `R`.
    have hle (j : ℕ) (hj : j ≤ i) : ((j + 2 : ℕ) : ℕ∞) ≤ m := le_trans (by gcongr) hi
    have := flat_quotient_range (R := R) hε (h₀ (le_trans (by simp) (hle 0 i.zero_le))) i
      fun j hj ↦ hd j (hle j hj.le)
    exact exact_lTensor_of_flat_quotient_range S (hd i hi)

end TauCeti.Huber.IsPseudoCoherentOver

namespace TauCeti.Module.IsFPD

universe u v

variable {R S : Type*} {A M : Type u} {B N : Type v} [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module B N] [Module S N] [IsScalarTower S B N]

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
    obtain ⟨r, π, s, -, -, hπs⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
    let c := (hφ.finitePow (Fin r)).equiv
    obtain ⟨π', hπ'⟩ := exists_restrictScalars_eq_baseChange hφ he π
    have hc (a : A) (x : Fin r → A) : c (1 ⊗ₜ (a • x)) = φ a • c (1 ⊗ₜ x) := by
      ext
      simp [c, IsBaseChange.equiv_tmul]
    obtain ⟨p', hp'⟩ := exists_restrictScalars_eq_baseChange hφ hc (s ∘ₗ π)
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
    have : Module.Projective B N := .of_split s' π' (LinearMap.ext hπs')
    have : Module.Finite B N := .of_surjective π' hπ'surj
    exact .of_projective
  | succ m ih =>
    have := h.isPseudoCoherentOver.finite
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' A M
    obtain ⟨f', eK, hf', heK⟩ := exists_surjective_ker_equiv hφ he hf
    have : Module.Flat R (ker f) :=
      (exact_subtype_ker_map (f.restrictScalars R)).flat_left_of_injective_of_surjective
        (ker f).injective_subtype hf
    exact (succ_iff_ker hf').mpr (ih ((succ_iff_ker hf).mp h) eK heK)

end TauCeti.Module.IsFPD
