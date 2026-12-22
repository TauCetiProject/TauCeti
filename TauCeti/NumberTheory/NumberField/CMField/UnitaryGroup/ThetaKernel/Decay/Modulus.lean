/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Decay.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
import TauCeti.Data.Matrix.Basic

/-!
# Rapid decay of theta kernels of a pair for data modulo an ideal

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, `S`, `T` hermitian spaces with adelic frames of signs `s` on `n`
and `s′` on `n′`, `a`, `b` automorphic characters of `U(1)` and `θ_{a,b}` the theta kernel
(`TauCeti.WeilData.pairTheta`) of a bounded form `θ` invariant under the rational vectors of
`Hom(S, T)`, for instance a theta functional of `Hom(S, T)`.

Let `𝔪 ≠ 𝒪_E` be a conjugation-free modulus, `R_𝔪 = Ô / 𝔪 Ô` its residues and `Ψ` a function on
`n′ × n` matrices over `R_𝔪`. If `Ψ` is supported on matrices with a left inverse, the theta kernel
of the datum `v ⊗ (lift Ψ · vac)` modulo `𝔪` (`TauCeti.WeilData.modDatum`) decays rapidly in `g`:
`|θ_{a,b}(v ⊗ (lift Ψ · vac); g, h)| ht(g)^N ≤ C M_M(v) ht(h)^B`. If `Ψ` is supported on
matrices whose transpose has a left inverse, it decays rapidly in `h` instead.

At a place `w` dividing `𝔪`, the components at `w` of a matrix `y` at which the lift of `Ψ` does
not vanish have a left inverse over `E_w`
(`TauCeti.exists_mul_map_proj_eq_one_of_integralBoxResidueLift_ne_zero`). So the decay of theta
kernels under support conditions applies to the evaluation `𝔸_f → E_w`.

## Main results

* `TauCeti.WeilData.exists_norm_pairTheta_modDatum_mul_height_pow_le`: rapid decay in `g` for `Ψ`
  supported on left invertible matrices.
* `TauCeti.WeilData.exists_norm_pairTheta_modDatum_mul_height_pow_le_of_transpose`: rapid decay in
  `h` for `Ψ` supported on matrices whose transpose is left invertible.
* `TauCeti.WeilData.hasRapidDecay_modKernel`: for `Ψ` supported on left invertible matrices and
  polynomial archimedean data, the kernel decays rapidly as a function of `g`.
* `TauCeti.WeilData.isTargetBounded_modDatum_of_transpose`,
  `TauCeti.WeilData.isTargetBounded_swap_modDatum`: a datum modulo `𝔪` is target-bounded, for the
  kernel of the pair if `Ψ` is supported on matrices whose transpose has a left inverse, and for the
  kernel with the groups exchanged if `Ψ` is supported on matrices with a left inverse.

## Attribution

Ported from `New.pairTheta_modDatum_decay` and `New.pairTheta_modDatum_decay_of_rightInv` in
`src/Lib/Weil/DualPair/KernelDecay.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the residues are taken in `𝒪_E / 𝔪`
and `θ` is the theta functional of `Hom(S, T)`; here the residues are taken in `Ô / 𝔪 Ô` and `θ`
is any bounded form invariant under the rational vectors. The target bounds are ported from
`New.Exchange.integrable_downIntegrand` in `src/New/Determinant/Exchange/OneSquare.lean` of the same
repository, where `Ψ` is a point mass.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {𝔪 : Modulus E}

/-- **Rapid decay in `g` for data modulo `𝔪` on left invertible matrices.** Let `θ` be a bounded
form invariant under the rational vectors of `Hom(S, T)`, `𝔪 ≠ 𝒪_E` a conjugation-free modulus and
`Ψ` a function on `n′ × n` matrices over `R_𝔪 = Ô / 𝔪 Ô` such that `Ψ(y) ≠ 0` only if `y` has a left
inverse. For every `N` there are `B`, `M`, `C` with
`|θ_{a,b}(v ⊗ (lift Ψ · vac); g, h)| ht_S(g)^N ≤ C M_M(v) ht_T(h)^B` for all `g`, `h` and all
Fock vectors `v` of finite moment `M_M(v)`. -/
theorem exists_norm_pairTheta_modDatum_mul_height_pow_le
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry y) = 1) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s'), Fock.moment M v ≠ ⊤ →
      ‖W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ v) (g, h)‖ * S.height g ^ N ≤
        C * (Fock.moment M v).toReal * T.height h ^ B := by
  -- Evaluate at a place `w` of `𝔪`: the lift of `Ψ` is supported on vectors whose components at
  -- `w` have a left inverse.
  obtain ⟨w, hw⟩ := h𝔪_ne
  obtain ⟨B, M, C, h_decay⟩ := W.exists_norm_pairTheta_mul_height_pow_le_of_injective h₄ h₇ a b
    hθ (proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
    h𝔪.indicatorOne_support_mul_star_eq_zero
    (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ)
    (fun _ ↦ exists_mul_map_proj_eq_one_of_integralBoxResidueLift_ne_zero (Finset.mem_coe.2 hw)
      (Ideal.dvd_iff_le.1 ((Modulus.mem_support_iff 𝔪 w).1 hw)) hΨ)
    (W.dataVacuum_mem_finitePart _) N
  refine ⟨B, M, C, fun v g h hv ↦ ?_⟩
  rw [modDatum_eq_realIntegrated]
  exact h_decay v g h hv

/-- **Rapid decay in `h` for data modulo `𝔪` on matrices with left invertible transpose.** Let `θ`
be a bounded form invariant under the rational vectors of `Hom(S, T)`, `𝔪 ≠ 𝒪_E` a conjugation-free
modulus and `Ψ` a function on `n′ × n` matrices over `R_𝔪 = Ô / 𝔪 Ô` such that `Ψ(y) ≠ 0` only if
`yᵀ` has a left inverse. For every `N` there are `B`, `M`, `C` with
`|θ_{a,b}(v ⊗ (lift Ψ · vac); g, h)| ht_T(h)^N ≤ C M_M(v) ht_S(g)^B` for all `g`, `h` and all
Fock vectors `v` of finite moment `M_M(v)`. -/
theorem exists_norm_pairTheta_modDatum_mul_height_pow_le_of_transpose
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * (of (Function.curry y))ᵀ = 1) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s'), Fock.moment M v ≠ ⊤ →
      ‖W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ v) (g, h)‖ * T.height h ^ N ≤
        C * (Fock.moment M v).toReal * S.height g ^ B := by
  -- As for left invertible matrices, applied to `r ↦ Ψ(r ∘ swap)` at the transpose `y ∘ swap`.
  obtain ⟨w, hw⟩ := h𝔪_ne
  have hΨ_swap (r : n × n' → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)
      (hr : Ψ (r ∘ Prod.swap) ≠ 0) :
      ∃ L : Matrix n' n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
        L * of (Function.curry r) = 1 := by
    obtain ⟨L, hL⟩ := hΨ _ hr
    exact ⟨L, by rwa [transpose_of_curry_comp_swap] at hL⟩
  have h_onto : ∀ y : n' × n → 𝔸ᶠ[E],
      integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ y ≠ 0 →
        ∃ L : Matrix n' n (w.adicCompletion E),
          L * ((of (Function.curry y)).map (proj E w))ᵀ = 1 := fun y hy ↦ by
    rw [← integralBoxResidueLift_comp_equiv (Equiv.prodComm n n')] at hy
    simp only [Equiv.prodComm_symm, Equiv.coe_prodComm] at hy
    obtain ⟨L, hL⟩ := exists_mul_map_proj_eq_one_of_integralBoxResidueLift_ne_zero
      (Finset.mem_coe.2 hw) (Ideal.dvd_iff_le.1 ((Modulus.mem_support_iff 𝔪 w).1 hw)) hΨ_swap hy
    exact ⟨L, by rwa [← transpose_map, ← transpose_of_curry_comp_swap y, transpose_transpose]⟩
  obtain ⟨B, M, C, h_decay⟩ := W.exists_norm_pairTheta_mul_height_pow_le_of_onto h₄ h₇ a b
    hθ (proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
    h𝔪.indicatorOne_support_mul_star_eq_zero
    (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ) h_onto
    (W.dataVacuum_mem_finitePart _) N
  refine ⟨B, M, C, fun v g h hv ↦ ?_⟩
  rw [modDatum_eq_realIntegrated]
  exact h_decay v g h hv

/-- **Kernels modulo `𝔪` decay rapidly in the first variable.** Let `θ` be a bounded form invariant
under the rational vectors of `Hom(S, T)`, `𝔪 ≠ 𝒪_E` a conjugation-free modulus and `Ψ` a function
supported on left invertible `n′ × n` matrices over `Ô / 𝔪 Ô`. Then `g ↦ θ_{a,b}[Ψ, P](g, h)` decays
rapidly for every polynomial `P` and every `h`. -/
theorem hasRapidDecay_modKernel
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry y) = 1)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (h : adelicUnitaryGroup E s') :
    S.HasRapidDecay fun g ↦ W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) := by
  refine (FramedHermitianSpace.hasRapidDecay_iff S).2 fun N ↦ ?_
  obtain ⟨B, M, C, hC⟩ :=
    W.exists_norm_pairTheta_modDatum_mul_height_pow_le h₄ h₇ a b hθ h𝔪 h𝔪_ne hΨ N
  have h_bound g := hC _ g h ((Fock.hasFiniteMoments_polyVector P).moment_ne_top M)
  simp only [← modKernel_apply] at h_bound
  exact ⟨_, h_bound⟩

/-- For `𝔪 ≠ 𝒪_E`, a function `Ψ` supported on matrices whose transpose has a left inverse and a
Fock vector `v` with finite moments, the datum `v ⊗ (lift Ψ · vac)` is target-bounded: the theta
kernel at `(g, h)` is bounded, uniformly in `h`, by a function of `g` of moderate growth. -/
theorem isTargetBounded_modDatum_of_transpose
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * (of (Function.curry y))ᵀ = 1)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) :
    (W.pairThetaKernel a b h₄ h₇ hθ).IsTargetBounded (W.modDatum h𝔪 Ψ v) := by
  obtain ⟨B, M, C, hC⟩ :=
    W.exists_norm_pairTheta_modDatum_mul_height_pow_le_of_transpose h₄ h₇ a b hθ h𝔪 h𝔪_ne hΨ 0
  refine .of_norm_le_mul_height_pow (c := C * (Fock.moment M v).toReal) (B := B) fun g h ↦ ?_
  simpa only [pairThetaKernel_omega, pairThetaKernel_theta, pairTheta_apply, pow_zero, mul_one]
    using hC v g h (hv.moment_ne_top M)

/-- For `𝔪 ≠ 𝒪_E`, a function `Ψ` supported on matrices with a left inverse and a Fock vector `v`
with finite moments, the datum `v ⊗ (lift Ψ · vac)` is target-bounded for the kernel with the groups
exchanged: the theta kernel at `(g, h)` is bounded, uniformly in `g`, by a function of `h` of
moderate growth. -/
theorem isTargetBounded_swap_modDatum
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry y) = 1)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) :
    (W.pairThetaKernel a b h₄ h₇ hθ).swap.IsTargetBounded (W.modDatum h𝔪 Ψ v) := by
  obtain ⟨B, M, C, hC⟩ :=
    W.exists_norm_pairTheta_modDatum_mul_height_pow_le h₄ h₇ a b hθ h𝔪 h𝔪_ne hΨ 0
  refine .of_norm_le_mul_height_pow (c := C * (Fock.moment M v).toReal) (B := B) fun h g ↦ ?_
  simpa only [FramedHermitianSpace.ThetaKernel.swap_omega_apply,
    FramedHermitianSpace.ThetaKernel.swap_theta, pairThetaKernel_omega, pairThetaKernel_theta,
    pairTheta_apply, pow_zero, mul_one] using hC v g h (hv.moment_ne_top M)

end WeilData

end TauCeti
