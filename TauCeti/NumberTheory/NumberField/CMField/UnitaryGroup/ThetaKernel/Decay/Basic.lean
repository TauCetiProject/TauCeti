/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.ShortPair
public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
import TauCeti.LinearAlgebra.Matrix.MapLeftInverse
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic

/-!
# Rapid decay of theta kernels of a pair under support conditions

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, `S`, `T` hermitian spaces with adelic frames of signs `s` on `n`
and `s′` on `n′`, `a`, `b` automorphic characters of `U(1)`, `ω_{a,b}` the Weil representation of
`G(s) × G(s′)` on the space of data of `Hom(S, T)` and `θ_{a,b}(f; g, h) = θ(ω_{a,b}(g, h) f)` its
theta kernel (`TauCeti.WeilData.pairTheta`). The form `θ` is a parameter; the results assume that
it is invariant under the rational Heisenberg operators of `Hom(S, T)` and that the kernel is
invariant under the rational points of `G(s) × G(s′)`, which a theta functional of `Hom(S, T)`
satisfies.

Let `φ : 𝔸_f → R` be a ring homomorphism to a nonzero commutative ring, `P` a set of finite places
disjoint from its conjugate and `Ψ` Schwartz–Bruhat above `P` on finite adelic `n′ × n` maps. If
every `y` with `Ψ(y) ≠ 0` becomes onto after `φ` (`φ(y)ᵀ` has a left inverse), the theta kernel of
`v ⊗ Ψ·vac` decays rapidly in `h`: `|θ_{a,b}(v ⊗ Ψ·vac; g, h)| ht(h)^N ≤ C M_M(v) ht(g)^B`. If
every such `y` becomes injective after `φ`, it decays rapidly in `g` instead.

At a point `h` of height `> 2` the lattice of `T · h` has a short isotropic vector `d`
(`TauCeti.FramedHermitianSpace.exists_isotropic_vectorLength_eq_inv_height`), and the lattice of
`S · g` has a basis `c` of length `O(ht(g))`
(`TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_vectorLength_le_mul_height`); they form
a short pair (`TauCeti.WeilData.IsShortPair`), the support condition coming from the left inverse
(`Matrix.conjTranspose_mul_mul_ne_zero_of_transpose`, `Matrix.conjTranspose_mul_mul_ne_zero`). The
abstract decay estimate (`TauCeti.WeilData.exists_norm_apply_pairWeilRep_mul_pow_le`) against the
moderate growth of theta kernels
(`TauCeti.FramedHermitianSpace.ThetaKernel.exists_norm_theta_omega_le`) gives the decay.

## Main results

* `TauCeti.WeilData.exists_norm_pairTheta_mul_height_pow_le_of_onto`: rapid decay in `h` for data
  supported on maps that are onto after `φ`.
* `TauCeti.WeilData.exists_norm_pairTheta_mul_height_pow_le_of_injective`: rapid decay in `g` for
  data supported on maps that are injective after `φ`.

## Attribution

Ported from `New.pairTheta_decay_of_onto` and `New.pairTheta_decay_of_injective` in
`src/Lib/Weil/DualPair/KernelDecay.lean`, with the support steps `New.Space.coordMatrix_mul_ne_zero`
and `New.Space.mul_coordMatrix_ne_zero` of `src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`, of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `θ` is the theta functional of
`Hom(S, T)`, whose invariance under rational points is proved; here `θ` is a parameter and the two
invariances are hypotheses.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField NumberField.IsCMField Module
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {R : Type*} [CommRing R] [Nontrivial R]

/-! ### Rapid decay -/

variable [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  {P : Set (HeightOneSpectrum (𝓞 E))}

/-- The theta kernel of the pair as a theta kernel for `S` and `T`
(`TauCeti.FramedHermitianSpace.ThetaKernel`), for a form `θ` whose kernel is invariant under the
rational points of `G(s) × G(s′)`. -/
def pairThetaKernel (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
    (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
    (hθ : ∀ γ ∈ S.rationalPoints, ∀ γ' ∈ T.rationalPoints, ∀ g h f,
      W.pairTheta a b h₄ h₇ θ f (γ * g, γ' * h) = W.pairTheta a b h₄ h₇ θ f (g, h)) :
    FramedHermitianSpace.ThetaKernel S T (W.spaceOfData (pairSigns s' s)) where
  ω := W.pairWeilRep s s' a b h₄ h₇
  θ := θ
  theta_rationalPoints_mul γ hγ γ' hγ' g h f := by
    rw [← pairTheta_apply, ← pairTheta_apply, hθ γ hγ γ' hγ' g h f]

variable (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- **Rapid decay in `h` for data on maps onto after `φ`.** Let `θ` be invariant under the
rational Heisenberg operators of `Hom(S, T)` with kernel `θ_{a,b}` invariant under the rational
points of `G(s) × G(s′)`, `φ : 𝔸_f → R` a ring homomorphism to a nonzero commutative ring, `P`
disjoint from its conjugate and `Ψ` Schwartz–Bruhat above `P` on finite adelic `n′ × n` maps such
that `φ(y)ᵀ` has a left inverse whenever `Ψ(y) ≠ 0`. For every `N` there are `B`, `M`, `C` with
`|θ_{a,b}(v ⊗ Ψ·vac; g, h)| ht_T(h)^N ≤ C M_M(v) ht_S(g)^B` for all `g`, `h` and all Fock vectors
`v` of finite moment `M_M(v)`. -/
theorem exists_norm_pairTheta_mul_height_pow_le_of_onto
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (hθ' : ∀ γ ∈ S.rationalPoints, ∀ γ' ∈ T.rationalPoints, ∀ g h f,
      W.pairTheta a b h₄ h₇ θ f (γ * g, γ' * h) = W.pairTheta a b h₄ h₇ θ f (g, h))
    (φ : 𝔸ᶠ[E] →+* R) (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    (h_onto : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' n R, L * ((of (Function.curry y)).map φ)ᵀ = 1)
    (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s'), Fock.moment M v ≠ ⊤ →
      ‖W.pairTheta a b h₄ h₇ θ (W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
            (W.dataVacuum (pairSigns s' s)))) (g, h)‖ * T.height h ^ N ≤
        C * (Fock.moment M v).toReal * S.height g ^ B := by
  -- The abstract estimate for `ℓ = θ`, `ρ = ht(g)`, `H = ht(h)`, with a short isotropic vector of
  -- `T · h` and a short basis of `S · g`.
  obtain ⟨Y, A, h_growth⟩ := (W.pairThetaKernel h₄ h₇ a b S T θ hθ').exists_norm_theta_omega_le
  obtain ⟨K, -, h_basis⟩ := S.exists_basis_mem_lattice_vectorLength_le_mul_height
  obtain ⟨C, h_decay⟩ := W.exists_norm_apply_pairWeilRep_mul_pow_le h₄ h₇ a b hc hΨ
    (W.dataVacuum_mem_finitePart _) N A Y K Unit n
  refine ⟨N + 2 * A, N + A, C, fun v g h hv ↦ ?_⟩
  rw [pairTheta_apply]
  refine h_decay S T v g h θ (S.height g) (T.height h) hv (S.one_le_height g) (T.height_pos h)
    (h_growth g h) fun hH ↦ ?_
  obtain ⟨d, hd_mem, hd_ne, hd_iso, hd_len⟩ :=
    T.exists_isotropic_vectorLength_eq_inv_height (one_lt_two.trans hH)
  obtain ⟨c, hc_short⟩ := h_basis g
  refine ⟨fun _ ↦ d, c, 2 / T.height h, K * S.height g,
    { mem_lattice_target := fun _ ↦ hd_mem
      vectorLength_target_le := fun _ ↦ hd_len.trans_le ?_
      mem_lattice_source := fun j ↦ (hc_short j).1
      vectorLength_source_le := fun j ↦ (hc_short j).2
      mul_le := (mul_comm _ _).le
      isotropic := .inl fun _ _ ↦ by rwa [FramedHermitianSpace.gramForm_apply]
      invariant := fun z f ↦ by
        rw [dataHeisenbergRep_eq]
        exact isLatticeInvariant_iff.1 hθ _ f
      support_or_mean_eq_zero := .inl fun y hy ↦ ?_ }⟩
  · rw [inv_eq_one_div]
    gcongr
    exact one_le_two
  · -- `c′ = (x_S g)_f⁻¹ c` is invertible, as `c` is a basis.
    have hB : IsUnit (((Pi.basisFun E n).toMatrix c).map (algebraMap E 𝔸ᶠ[E])) :=
      (@isUnit_of_invertible _ _ _ ((Pi.basisFun E n).invertibleToMatrix c)).map
        (algebraMap E 𝔸ᶠ[E]).mapMatrix
    have h_supp := Matrix.conjTranspose_mul_mul_ne_zero_of_transpose φ
      (MulOpposite.op h • T).frame.2⁻¹ hd_ne ((MulOpposite.op g • S).frame.2⁻¹ * hB.unit)
      (h_onto y hy)
    convert h_supp using 3
    · refine Matrix.ext fun k i ↦ ?_
      simp only [conjTranspose_apply, of_apply, FramedHermitianSpace.rationalVectors_apply]
    · refine Matrix.ext fun l j ↦ ?_
      simp only [of_apply, FramedHermitianSpace.rationalVectors_apply,
        Units.val_mul, IsUnit.unit_spec, Matrix.mul_apply, mulVec, dotProduct, map_apply,
        Basis.toMatrix_apply, Pi.basisFun_repr, Function.comp_apply]

/-- **Rapid decay in `g` for data on maps injective after `φ`.** Let `θ` be invariant under the
rational Heisenberg operators of `Hom(S, T)` with kernel `θ_{a,b}` invariant under the rational
points of `G(s) × G(s′)`, `φ : 𝔸_f → R` a ring homomorphism to a nonzero commutative ring, `P`
disjoint from its conjugate and `Ψ` Schwartz–Bruhat above `P` on finite adelic `n′ × n` maps such
that `φ(y)` has a left inverse whenever `Ψ(y) ≠ 0`. For every `N` there are `B`, `M`, `C` with
`|θ_{a,b}(v ⊗ Ψ·vac; g, h)| ht_S(g)^N ≤ C M_M(v) ht_T(h)^B` for all `g`, `h` and all Fock vectors
`v` of finite moment `M_M(v)`. -/
theorem exists_norm_pairTheta_mul_height_pow_le_of_injective
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (hθ' : ∀ γ ∈ S.rationalPoints, ∀ γ' ∈ T.rationalPoints, ∀ g h f,
      W.pairTheta a b h₄ h₇ θ f (γ * g, γ' * h) = W.pairTheta a b h₄ h₇ θ f (g, h))
    (φ : 𝔸ᶠ[E] →+* R) (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    (h_inj : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n n' R, L * (of (Function.curry y)).map φ = 1)
    (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s'), Fock.moment M v ≠ ⊤ →
      ‖W.pairTheta a b h₄ h₇ θ (W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
            (W.dataVacuum (pairSigns s' s)))) (g, h)‖ * S.height g ^ N ≤
        C * (Fock.moment M v).toReal * T.height h ^ B := by
  -- The abstract estimate for `ℓ = θ`, `ρ = ht(h)`, `H = ht(g)`, with a short basis of `T · h`
  -- and a short isotropic vector of `S · g`.
  obtain ⟨Y, A, h_growth⟩ :=
    (W.pairThetaKernel h₄ h₇ a b S T θ hθ').swap.exists_norm_theta_omega_le
  obtain ⟨K, -, h_basis⟩ := T.exists_basis_mem_lattice_vectorLength_le_mul_height
  obtain ⟨C, h_decay⟩ := W.exists_norm_apply_pairWeilRep_mul_pow_le h₄ h₇ a b hc hΨ
    (W.dataVacuum_mem_finitePart _) N A Y K n' Unit
  refine ⟨N + 2 * A, N + A, C, fun v g h hv ↦ ?_⟩
  rw [pairTheta_apply]
  refine h_decay S T v g h θ (T.height h) (S.height g) hv (T.one_le_height h) (S.height_pos g)
    (fun f ↦ ?_) fun hH ↦ ?_
  · simpa [FramedHermitianSpace.ThetaKernel.swap_omega_apply,
      FramedHermitianSpace.ThetaKernel.swap_theta, pairThetaKernel] using h_growth h g f
  obtain ⟨d, hd_short⟩ := h_basis h
  obtain ⟨c, hc_mem, hc_ne, hc_iso, hc_len⟩ :=
    S.exists_isotropic_vectorLength_eq_inv_height (one_lt_two.trans hH)
  refine ⟨d, fun _ ↦ c, K * T.height h, 2 / S.height g,
    { mem_lattice_target := fun i ↦ (hd_short i).1
      vectorLength_target_le := fun i ↦ (hd_short i).2
      mem_lattice_source := fun _ ↦ hc_mem
      vectorLength_source_le := fun _ ↦ hc_len.trans_le ?_
      mul_le := le_rfl
      isotropic := .inr fun _ _ ↦ by rwa [FramedHermitianSpace.gramForm_apply]
      invariant := fun z f ↦ by
        rw [dataHeisenbergRep_eq]
        exact isLatticeInvariant_iff.1 hθ _ f
      support_or_mean_eq_zero := .inl fun y hy ↦ ?_ }⟩
  · rw [inv_eq_one_div]
    gcongr
    exact one_le_two
  · -- `d′ = (x_T h)_f⁻¹ d` is invertible, as `d` is a basis.
    have hB : IsUnit (((Pi.basisFun E n').toMatrix d).map (algebraMap E 𝔸ᶠ[E])) :=
      (@isUnit_of_invertible _ _ _ ((Pi.basisFun E n').invertibleToMatrix d)).map
        (algebraMap E 𝔸ᶠ[E]).mapMatrix
    have h_supp := Matrix.conjTranspose_mul_mul_ne_zero φ
      ((MulOpposite.op h • T).frame.2⁻¹ * hB.unit) (MulOpposite.op g • S).frame.2⁻¹ hc_ne
      (h_inj y hy)
    convert h_supp using 3
    · refine Matrix.ext fun k i ↦ ?_
      simp only [conjTranspose_apply, of_apply, FramedHermitianSpace.rationalVectors_apply,
        Units.val_mul, IsUnit.unit_spec, Matrix.mul_apply, mulVec, dotProduct, map_apply,
        Basis.toMatrix_apply, Pi.basisFun_repr, Function.comp_apply]
    · refine Matrix.ext fun l _ ↦ ?_
      simp only [FramedHermitianSpace.rationalVectors_apply]

end WeilData

end TauCeti
