/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Commutativity
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic

import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Reciprocal

/-!
# Roots of the Hecke polynomial at a character and at its dual

Let `R` be a discrete valuation ring with fraction field `K` and finite residue field, `π ∈ Kˣ`,
and `H` the Hecke ring of `(GL_n(K), GL_n(R))` over a commutative coefficient ring `S`, with the
operators `T^{(j)} = [K diag(π^{(j)}, 1^{(n - j)}) K]`. For `q ∈ ℕ` (in the application the size
of the residue field) the Hecke polynomial is

  `P(X) = ∑_{j=0}^n (-1)^j q^{j(j-1)/2} T^{(j)} X^{n-j} ∈ H[X]`

(`TauCeti.glnHeckePolynomial`). The ring `H` is commutative, so the involution
`ι = [K g K] ↦ [K g⁻¹ K]` is a ring automorphism
(`HeckeAntiInvolution.heckeRingEquivOfMulComm`), and every character `χ : H →+* k` to a field has a
dual character `χ ∘ ι`. For a maximal ideal `𝔪` of `H` with residue field `κ(𝔪)` and an embedding
`θ : κ(𝔪) → k`, the dual character of `θ ∘ (H → κ(𝔪))` is the reduction modulo the dual ideal
`𝔪^∨ = ι(𝔪)`, read in `κ(𝔪)` through `ι`.

Since `ι(T^{(j)}) = (T^{(n)})⁻¹ T^{(n - j)}`
(`HeckeRing.GLn.heckeLinearEquiv_inv_single_minusculeCoset`), the roots of the Hecke polynomial
are related by the root rule `λ ↦ q^{n-1} λ⁻¹`: when `q^{n-1}` does not vanish in `k`, the roots
of `P` under `χ ∘ ι` are the `q^{n-1} λ⁻¹` for the roots `λ` of `P` under `χ`, with multiplicity.
These `λ` are nonzero: `0` is a root of `P` under `χ` exactly when `q^{n-1} = 0` in `k`, that is
when `n ≥ 2` and the characteristic of `k` divides `q`. In that case the root rule has no meaning.

## Main results

* `HeckeRing.GLn.zero_mem_roots_map_glnHeckePolynomial_iff`: `0` is a root of `P` under `χ`
  exactly when `q^{n-1} = 0` in `k`.
* `HeckeRing.GLn.roots_map_comp_heckeRingEquivOfMulComm_glnHeckePolynomial`: if `q^{n-1} ≠ 0`
  in `k`, the roots of `P` under `χ ∘ ι` are the images of those under `χ` by `λ ↦ q^{n-1} λ⁻¹`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), §6.3, proof of Theorem 6.3.1.
-/

public section

open Polynomial HeckeCosetModule TauCeti
open scoped HeckeCosetModule

namespace HeckeRing.GLn

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {S : Type*} {n : ℕ}

/-- **The root `0` of the local Hecke polynomial.** In the local Hecke ring of `GL_n`, `0` is a
root of the Hecke polynomial `∑ (-1)^j q^{j(j-1)/2} T^{(j)} X^{n-j}` under a character `χ` to an
integral domain exactly when `q^{n-1}` vanishes there: the constant coefficient is
`(-1)^n q^{n(n-1)/2} T^{(n)}`, and `T^{(n)}` is a unit. This needs of `R` only that `K` is its
fraction field and that its quotients by nonzero ideals are finite. -/
theorem zero_mem_roots_map_glnHeckePolynomial_iff [Ring.HasFiniteQuotients R] [Ring S]
    {k : Type*} [CommRing k] [IsDomain k] (π : Kˣ) (q : ℕ)
    (χ : 𝕋 (⊤ : Submonoid (GL (Fin n) K)) (integralGL R K (Fin n)) S →+* k) :
    0 ∈ ((glnHeckePolynomial n (q : 𝕋 ⊤ (integralGL R K (Fin n)) S)
        fun j ↦ single S (minusculeCoset R π n j) 1).map χ).roots ↔ (q : k) ^ (n - 1) = 0 := by
  rw [map_glnHeckePolynomial, map_natCast,
    zero_mem_roots_glnHeckePolynomial_iff (by simp [← one_def]), Fin.val_last,
    ← val_scalarCosetUnit, or_iff_left ((scalarCosetUnit R S π n).isUnit.map χ).ne_zero]

/-- **The root rule for the dual character.** In the local Hecke ring of `GL_n`, let `ι` be the
involution `[K g K] ↦ [K g⁻¹ K]` and `χ` a character to a field in which `q^{n-1} ≠ 0`. The roots
of the Hecke polynomial `∑ (-1)^j q^{j(j-1)/2} T^{(j)} X^{n-j}` under the dual character `χ ∘ ι`
are the `q^{n-1} λ⁻¹` for its roots `λ` under `χ`, with multiplicity. -/
theorem roots_map_comp_heckeRingEquivOfMulComm_glnHeckePolynomial [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)] [CommRing S]
    {k : Type*} [Field k] (π : Kˣ) (q : ℕ)
    (χ : 𝕋 (⊤ : Submonoid (GL (Fin n) K)) (integralGL R K (Fin n)) S →+* k)
    (hq : (q : k) ^ (n - 1) ≠ 0) :
    ((glnHeckePolynomial n (q : 𝕋 ⊤ (integralGL R K (Fin n)) S)
        fun j ↦ single S (minusculeCoset R π n j) 1).map
          (χ.comp ((HeckeAntiInvolution.inv (integralGL R K (Fin n))).heckeRingEquivOfMulComm S
            (mul_comm_integralGLHeckeRing R K n S)).toRingHom)).roots =
      ((glnHeckePolynomial n (q : 𝕋 ⊤ (integralGL R K (Fin n)) S)
        fun j ↦ single S (minusculeCoset R π n j) 1).map χ).roots.map
          fun x ↦ (q : k) ^ (n - 1) * x⁻¹ := by
  rw [map_glnHeckePolynomial, map_glnHeckePolynomial, map_natCast, map_natCast]
  refine roots_glnHeckePolynomial_of_mul_eq_rev hq (by simp [← one_def]) fun j ↦ ?_
  -- `ι(T^{(j)}) T^{(n)} = (T^{(n)})⁻¹ T^{(n - j)} T^{(n)} = T^{(n - j)}`
  rw [RingHom.comp_apply, RingEquiv.coe_toRingHom,
    HeckeAntiInvolution.heckeRingEquivOfMulComm_apply,
    heckeLinearEquiv_inv_single_minusculeCoset S π j.is_le, ← map_mul, Fin.val_last,
    ← val_scalarCosetUnit, mul_comm_integralGLHeckeRing R K n S _ (scalarCosetUnit R S π n : _),
    Units.mul_inv_cancel_left, Fin.val_rev, Nat.add_sub_add_right]

end HeckeRing.GLn
