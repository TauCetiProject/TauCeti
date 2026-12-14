/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Decay
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
import TauCeti.LinearAlgebra.Matrix.MapLeftInverse
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Rapid decay of theta kernels of a pair for data modulo an ideal

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, `S`, `T` hermitian spaces with adelic frames of signs `s` on `n`
and `s′` on `n′`, `a`, `b` automorphic characters of `U(1)` and `θ_{a,b}` the theta kernel of a
form `θ` on the space of data of `Hom(S, T)` (`TauCeti.WeilData.pairTheta`), with the invariances
of `TauCeti.WeilData.exists_norm_pairTheta_mul_height_pow_le_of_onto`.

Let `𝔪 ≠ 𝒪_E` be a conjugation-free modulus, `R_𝔪 = Ô / 𝔪 Ô` its residues and `Ψ` a function on
`n′ × n` matrices over `R_𝔪`. If `Ψ` is supported on matrices with a left inverse, the theta kernel
of the datum `v ⊗ (lift Ψ · vac)` modulo `𝔪` (`TauCeti.WeilData.modDatum`) decays rapidly in `g`:
`|θ_{a,b}(v ⊗ (lift Ψ · vac); g, h)| ht(g)^N ≤ C M_M(v) ht(h)^B`. If `Ψ` is supported on
matrices whose transpose has a left inverse, it decays rapidly in `h` instead.

At a place `w` dividing `𝔪`, a matrix `y` of integral finite adeles whose residue modulo `𝔪` has a
left inverse has a left inverse over `𝒪_w`: the residue at `w` has one over the residue field, and
left inverses lift along the residue map of the local ring `𝒪_w`
(`Matrix.exists_mul_eq_one_of_map`). So the decay of theta kernels under support conditions
applies to the evaluation `𝔸_f → E_w`.

## Main results

* `TauCeti.WeilData.exists_norm_pairTheta_modDatum_mul_height_pow_le`: rapid decay in `g` for `Ψ`
  supported on left invertible matrices.
* `TauCeti.WeilData.exists_norm_pairTheta_modDatum_mul_height_pow_le_of_transpose`: rapid decay in
  `h` for `Ψ` supported on matrices whose transpose is left invertible.

## Attribution

Ported from `New.pairTheta_modDatum_decay` and `New.pairTheta_modDatum_decay_of_rightInv`, with
`New.Rows.isPrimitiveMatrix_of_liftFn_ne_zero` and `New.Rows.modulusResidue`, in
`src/Lib/Weil/DualPair/KernelDecay.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the residues are taken in `𝒪_E / 𝔪` and
the left inverse is lifted through primitive matrices over `𝒪_w`; here the residues are
`Ô / 𝔪 Ô`, and the left inverse is lifted along the residue map of `𝒪_w`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

section Residue

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Left inverses at a place of the box.** Let `w ∈ S` be a place with `N ⊆ w`, and `Ψ` a function
on `m × k` matrices over `Ô / N Ô` such that `Ψ(r) ≠ 0` only if `r` has a left inverse. If the lift
of `Ψ` does not vanish at a finite adelic `m × k` matrix `y`, then the matrix of the components of
`y` at `w` has a left inverse over `K_w`. -/
theorem exists_mul_map_proj_eq_one_of_integralBoxResidueLift_ne_zero
    {S : Set (HeightOneSpectrum R)} {N : Ideal R} {w : HeightOneSpectrum R} (hw : w ∈ S)
    (hN : N ≤ w.asIdeal) {m k : Type*} [Fintype m] [Finite k] [DecidableEq k]
    {Ψ : (m × k → integralAdeles R K ⧸ completedIdeal K N) → ℂ}
    (hΨ : ∀ r, Ψ r ≠ 0 → ∃ L : Matrix k m (integralAdeles R K ⧸ completedIdeal K N),
      L * of (Function.curry r) = 1)
    {y : m × k → FiniteAdeleRing R K} (hy : integralBoxResidueLift S N Ψ y ≠ 0) :
    ∃ L : Matrix k m (w.adicCompletion K), L * (of (Function.curry y)).map (proj K w) = 1 := by
  have hy_box : y ∈ integralBox S := by
    by_contra h_box
    exact hy (integralBoxResidueLift_of_notMem _ _ _ h_box)
  rw [integralBoxResidueLift_of_mem _ _ _ hy_box] at hy
  -- The residue map `Ô / N Ô → 𝒪_w / 𝔪_w`, defined as `N Ô` has valuation `≤ exp (-1)` at `w`.
  let ρ : integralAdeles R K ⧸ completedIdeal K N →+*
      IsLocalRing.ResidueField (w.adicCompletionIntegers K) :=
    Ideal.Quotient.lift _ ((IsLocalRing.residue _).comp (integralProj K w)) fun x hx ↦ by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
        ← pow_one (IsLocalRing.maximalIdeal _), mem_maximalIdeal_pow_iff, coe_integralProj_apply]
      exact valued_le_of_mem_completedIdeal (by rwa [pow_one]) hx
  -- The matrix `Y` over `𝒪_w` of the components of `y` at `w`.
  let Y : Matrix m k (w.adicCompletionIntegers K) := of fun i j ↦ integralProj K w
    ⟨projectPlaces S y (i, j), (mem_integralBox_iff S y).1 hy_box (i, j)⟩
  have hY : Y.map (IsLocalRing.residue _) =
      (of (Function.curry (integralBoxResidue S N ⟨y, hy_box⟩))).map ρ := by
    ext i j
    simp only [Y, ρ, map_apply, of_apply, Function.curry_apply, integralBoxResidue_apply,
      Ideal.Quotient.lift_mk, RingHom.comp_apply]
  obtain ⟨L, hL⟩ := hΨ _ hy
  obtain ⟨L', hL'⟩ := Matrix.exists_mul_eq_one_of_map (IsLocalRing.residue _)
    IsLocalRing.residue_surjective ⟨L.map ρ, by
      rw [hY, ← Matrix.map_mul, hL, Matrix.map_one _ (map_zero ρ) (map_one ρ)]⟩
  -- `Y` is the matrix of the components at `w`, as `w ∈ S`.
  have hYw : Y.map (w.adicCompletionIntegers K).subtype =
      (of (Function.curry y)).map (proj K w) := by
    ext i j
    simp [Y, projectPlaces_apply, hw, proj_apply]
  refine ⟨L'.map (w.adicCompletionIntegers K).subtype, ?_⟩
  rw [← hYw, ← Matrix.map_mul, hL', Matrix.map_one _ (map_zero _) (map_one _)]

end Residue

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) {𝔪 : Modulus E}

/-- **Rapid decay in `g` for data modulo `𝔪` on left invertible matrices.** Let `θ` be invariant
under the rational Heisenberg operators of `Hom(S, T)` with kernel `θ_{a,b}` invariant under the
rational points of `G(s) × G(s′)`, `𝔪 ≠ 𝒪_E` a conjugation-free modulus and `Ψ` a function on
`n′ × n` matrices over `R_𝔪 = Ô / 𝔪 Ô` such that `Ψ(y) ≠ 0` only if `y` has a left inverse. For
every `N` there are `B`, `M`, `C` with
`|θ_{a,b}(v ⊗ (lift Ψ · vac); g, h)| ht_S(g)^N ≤ C M_M(v) ht_T(h)^B` for all `g`, `h` and all
Fock vectors `v` of finite moment `M_M(v)`. -/
theorem exists_norm_pairTheta_modDatum_mul_height_pow_le
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (hθ' : ∀ γ ∈ S.rationalPoints, ∀ γ' ∈ T.rationalPoints, ∀ g h f,
      W.pairTheta a b h₄ h₇ θ f (γ * g, γ' * h) = W.pairTheta a b h₄ h₇ θ f (g, h))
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
    S T θ hθ hθ' (proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
    h𝔪.indicatorOne_support_mul_star_eq_zero
    (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ)
    (fun _ ↦ exists_mul_map_proj_eq_one_of_integralBoxResidueLift_ne_zero (Finset.mem_coe.2 hw)
      (Ideal.dvd_iff_le.1 ((Modulus.mem_support_iff 𝔪 w).1 hw)) hΨ) N
  refine ⟨B, M, C, fun v g h hv ↦ ?_⟩
  rw [modDatum_eq_realIntegrated]
  exact h_decay v g h hv

/-- **Rapid decay in `h` for data modulo `𝔪` on matrices with left invertible transpose.** Let `θ`
be invariant under the rational Heisenberg operators of `Hom(S, T)` with kernel `θ_{a,b}` invariant
under the rational points of `G(s) × G(s′)`, `𝔪 ≠ 𝒪_E` a conjugation-free modulus and `Ψ` a
function on `n′ × n` matrices over `R_𝔪 = Ô / 𝔪 Ô` such that `Ψ(y) ≠ 0` only if `yᵀ` has a left
inverse. For every `N` there are `B`, `M`, `C` with
`|θ_{a,b}(v ⊗ (lift Ψ · vac); g, h)| ht_T(h)^N ≤ C M_M(v) ht_S(g)^B` for all `g`, `h` and all
Fock vectors `v` of finite moment `M_M(v)`. -/
theorem exists_norm_pairTheta_modDatum_mul_height_pow_le_of_transpose
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (hθ' : ∀ γ ∈ S.rationalPoints, ∀ γ' ∈ T.rationalPoints, ∀ g h f,
      W.pairTheta a b h₄ h₇ θ f (γ * g, γ' * h) = W.pairTheta a b h₄ h₇ θ f (g, h))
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
    -- Transposing the matrix of `r ∘ swap` gives that of `r`, entrywise by definition.
    exact ⟨L, by rwa [show (of (Function.curry (r ∘ Prod.swap)))ᵀ = of (Function.curry r) from
      Matrix.ext fun _ _ ↦ rfl] at hL⟩
  have h_onto : ∀ y : n' × n → 𝔸ᶠ[E],
      integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ y ≠ 0 →
        ∃ L : Matrix n' n (w.adicCompletion E),
          L * ((of (Function.curry y)).map (proj E w))ᵀ = 1 := fun y hy ↦ by
    rw [← integralBoxResidueLift_comp_swap] at hy
    obtain ⟨L, hL⟩ := exists_mul_map_proj_eq_one_of_integralBoxResidueLift_ne_zero
      (Finset.mem_coe.2 hw) (Ideal.dvd_iff_le.1 ((Modulus.mem_support_iff 𝔪 w).1 hw)) hΨ_swap hy
    -- The transpose of the matrix of `y` is that of `y ∘ swap`, entrywise by definition.
    exact ⟨L, by rwa [show ((of (Function.curry y)).map (proj E w))ᵀ =
      (of (Function.curry (y ∘ Prod.swap))).map (proj E w) from Matrix.ext fun _ _ ↦ rfl]⟩
  obtain ⟨B, M, C, h_decay⟩ := W.exists_norm_pairTheta_mul_height_pow_le_of_onto h₄ h₇ a b
    S T θ hθ hθ' (proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
    h𝔪.indicatorOne_support_mul_star_eq_zero
    (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ) h_onto N
  refine ⟨B, M, C, fun v g h hv ↦ ?_⟩
  rw [modDatum_eq_realIntegrated]
  exact h_decay v g h hv

end WeilData

end TauCeti
