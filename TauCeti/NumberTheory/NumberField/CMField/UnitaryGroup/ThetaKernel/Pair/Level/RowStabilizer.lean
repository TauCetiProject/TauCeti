/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Reduction
public import TauCeti.NumberTheory.ThetaLift.Emb.StabilizerDatum
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Class sums of kernels at the level of a row stabiliser

Let `E` be a CM field with Weil data, `S` and `T` hermitian spaces with adelic frames of signs `s`
and `s′` on `m`, `𝔪` a conjugation-free modulus with residue ring `R = Ô / 𝔪 Ô`, `χ` a
multiplicative character of `R`, and `θ_{a,b}[Ψ, P]` the kernel modulo `𝔪`
(`TauCeti.WeilData.modKernel`). If `a(det k) = χ(det [k])` for `k ∈ K₀(m)`, with `[k]` the
reduction of `k` modulo `𝔪 Ô`, then right translation of the kernel by `k` in the second variable
is the twisted translation `TauCeti.detTranslation χ [k]` of the datum. With the abstract class sum
identity `TauCeti.doubleCosetClassSum_embStabilizerDatum`, this computes the class sum of the
kernel of a product datum at the level of a row stabiliser.

## Main results

* `TauCeti.WeilData.modKernel_ofFinite_mul_eq_detTranslation`: right translation of the second
  point by `k ∈ K₀` is the twisted translation of the datum by `[k]`.
* `TauCeti.WeilData.doubleCosetClassSum_modKernel_embStabilizerDatum`: the class sum of the
  kernel of a product datum at the level of a row stabiliser is the class sum at full level of
  the kernel of the row block function.

## References

Adapted from `New.Rows.modKernelStdSpace_stdEmbFin_mul` and `New.Rows.stdClassSum_rowStabilizer_eq`
in `src/New/OneLift/ComparisonOperator/OneExchange.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the source space is the
standard space and the identity is proved through a tower of class sums; here the source space is
any space and the identity is deduced from `TauCeti.doubleCosetClassSum_embStabilizerDatum`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] {m : Type*} [Fintype m] [DecidableEq m] {s' : m → ℤˣ}
  {T : FramedHermitianSpace E s'} (a b : normOneAutomorphicCharacters E) {𝔪 : Modulus E}
  (h𝔪 : 𝔪.IsConjFree) {χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ}

/-- **Right translation of the kernel by `K₀` is the twisted translation of the datum.** If
`a(det k) = χ(det [k])` for an element `k ∈ K₀`, with `[k]` its reduction modulo `𝔪 Ô`, then for
a function `Ψ` of `m × n` matrices over `Ô / 𝔪 Ô` the kernel at `(g, k′ k)` is the kernel at
`(g, k′)` of `x ↦ χ(det [k]) Ψ([k]⁻¹ x)`. -/
theorem modKernel_ofFinite_mul_eq_detTranslation {n : Type*} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) {k : finiteAdelicUnitaryGroup E m}
    (hk : k ∈ integralAdelicUnitaryGroup E m)
    (ha : (a.val (det E s' (ofFinite E s' k)) : ℂ) =
      χ ((integralAdelicUnitaryReduction E m 𝔪.finitePart ⟨k, hk⟩ : GL m _) : Matrix m m _).det)
    (Ψ : Matrix m n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × m × n) ℂ) (g : adelicUnitaryGroup E s)
    (k' : finiteAdelicUnitaryGroup E m) :
    W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P (g, ofFinite E s' (k' * k)) =
      W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ detTranslation χ
        (integralAdelicUnitaryReduction E m 𝔪.finitePart ⟨k, hk⟩) Ψ (of (Function.curry r))) P
        (g, ofFinite E s' k') := by
  have h_point : ((g, ofFinite E s' (k' * k)) :
      adelicUnitaryGroup E s × adelicUnitaryGroup E s') =
        (g, ofFinite E s' k') * (1, ofFinite E s' k) := by
    rw [Prod.mk_mul_mk, mul_one, map_mul]
  rw [h_point, W.modKernel_mul_ofFinite_right a b h₄ h₇ h𝔪 θ hk, ha]
  congr 1
  ext r
  rw [Pi.smul_apply, smul_eq_mul, detTranslation_apply, of_curry_kronecker_one_mulVec]

/-- **Class sums of kernels at the level of a row stabiliser.** Let `H = embRowStabilizer φ w e`
in `GL_m(Ô / 𝔪 Ô)`, let `F` be invariant under left multiplication by `H`, let
`a(det k) = χ(det [k])` for `k ∈ K₀`, and let `Γ_T \ G_f / K₀` be finite. If the kernel of the
product datum `embStabilizerDatum χ φ w e F` at `(g, k′)` is left invariant in `k′` under the
rational points of `T`, its class sum at the level of the elements of `K₀` that reduce into `H` is
the class sum at level `K₀` of the kernel of `x ↦ χ(det x₂) F(x₂⁻¹ x₁)`. -/
theorem doubleCosetClassSum_modKernel_embStabilizerDatum {c : Type*} [Fintype c] [DecidableEq c]
    {s : c ⊕ m → ℤˣ} (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
    (ha : ∀ k (hk : k ∈ integralAdelicUnitaryGroup E m),
      (a.val (det E s' (ofFinite E s' k)) : ℂ) =
        χ ((integralAdelicUnitaryReduction E m 𝔪.finitePart ⟨k, hk⟩ : GL m _) : Matrix m m _).det)
    {l r S' : Type*} [Fintype r] [DecidableEq r] [Semiring S']
    (φ : integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart →+* S')
    (w : Matrix l m S') (e : r ↪ m)
    [Finite (DoubleCoset.Quotient (T.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E m))
      (integralAdelicUnitaryGroup E m))]
    {F : Matrix m c (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hF : ∀ A ∈ embRowStabilizer φ w e, ∀ y, F ((A : Matrix m m _) * y) = F y)
    (P : MvPolynomial (InfinitePlace E × m × (c ⊕ m)) ℂ) (g : adelicUnitaryGroup E s)
    (hΓ : ∀ γ ∈ T.finiteRationalPoints, ∀ k', W.modKernel a b h₄ h₇ θ h𝔪
      (fun r ↦ embStabilizerDatum χ φ w e F (of (Function.curry r))) P (g, ofFinite E s' (γ * k')) =
        W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ embStabilizerDatum χ φ w e F (of (Function.curry r))) P
          (g, ofFinite E s' k')) :
    doubleCosetClassSum T.finiteRationalPoints (((embRowStabilizer φ w e).comap
        (integralAdelicUnitaryReduction E m 𝔪.finitePart)).map
          (integralAdelicUnitaryGroup E m).subtype)
        (fun k' ↦ W.modKernel a b h₄ h₇ θ h𝔪
          (fun r ↦ embStabilizerDatum χ φ w e F (of (Function.curry r))) P (g, ofFinite E s' k')) =
      doubleCosetClassSum T.finiteRationalPoints (integralAdelicUnitaryGroup E m)
        (fun k' ↦ W.modKernel a b h₄ h₇ θ h𝔪
          (fun r ↦ blockRowFunction χ F (of (Function.curry r))) P (g, ofFinite E s' k')) := by
  -- The residue ring is finite, so the row stabiliser has finite index.
  have := finite_quotient_completedIdeal E 𝔪.finitePart_ne_bot
  -- The kernel at `(g, ·)` is additive in the datum.
  let Θ : (Matrix m (c ⊕ m) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) →+
      (finiteAdelicUnitaryGroup E m → ℂ) :=
    { toFun Ψ k' := W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P
        (g, ofFinite E s' k')
      map_zero' := funext fun k' ↦ W.modKernel_zero_left a b h₄ h₇ θ h𝔪 P _
      map_add' Ψ Ψ' := funext fun k' ↦ W.modKernel_add_left a b h₄ h₇ θ h𝔪
        (fun r ↦ Ψ (of (Function.curry r))) P (fun r ↦ Ψ' (of (Function.curry r))) _ }
  exact doubleCosetClassSum_embStabilizerDatum
    (integralAdelicUnitaryReduction_surjective (Modulus.isConjFree_iff.1 h𝔪)) Θ
    (fun k Ψ k' ↦ W.modKernel_ofFinite_mul_eq_detTranslation h₄ h₇ a b h𝔪 θ k.property
      (ha k k.property) Ψ P g k')
    hF hΓ

end TauCeti.WeilData
