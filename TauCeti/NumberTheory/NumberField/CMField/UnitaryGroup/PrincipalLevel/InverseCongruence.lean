/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.ModEq

/-!
# Membership in a level from a congruence of `g⁻¹`

Let `H` be a subgroup of the finite adelic unitary group of a CM field `E` that contains the
integral elements trivial on a conjugation-stable set `T` of places and the principal level of a
nonzero integer `𝔑` of `E`. An integral `g` lies in `H` as soon as `𝔑⁻¹ e_T (g⁻¹ - 1)` is integral,
where `e_T` is the indicator idempotent of `T`
(`TauCeti.finiteAdelicUnitaryGroup.mem_of_mul_inv_sub_one_mem`): `g` is its cut along `T`, which
lies in the principal level, times its cut along the complement of `T`. Conversely, on the
principal level `𝔑⁻¹ e (g⁻¹ - 1)` is integral for every integral `e`
(`TauCeti.finiteAdelicUnitaryGroup.mul_inv_sub_one_mem_of_mem_principalUnitaryLevel`).

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.mem_of_mul_inv_sub_one_mem`: the criterion for `g ∈ H`.
* `TauCeti.finiteAdelicUnitaryGroup.mul_inv_sub_one_mem_of_mem_principalUnitaryLevel`: the
  converse on the principal level.

## Provenance

Adapted from `mem_inf_stabilizer_of_integral` in `src/Lib/GaloisRep/Main/ThetaLift.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean): the part of
that lemma that does not involve the Weil representation.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- Let `T` be a set of places stable under conjugation, let `H` contain the integral elements
trivial on `T` and the principal level of a nonzero integer `𝔑`, and let `z = 𝔑⁻¹ e_T`. If `g` is
integral and `z • (g⁻¹ - 1)` is integral, then `g ∈ H`. -/
theorem mem_of_mul_inv_sub_one_mem {T : Set (HeightOneSpectrum (𝓞 E))}
    (hT : conjPlace ⁻¹' T = T) {H : Subgroup (finiteAdelicUnitaryGroup E n)}
    (hH₁ : integralAdelicUnitaryGroup E n ⊓ supportedOn E n Tᶜ ≤ H) {𝔑 : 𝓞 E} (h0 : 𝔑 ≠ 0)
    (hH₂ : principalUnitaryLevel E n (Ideal.span {𝔑}) ≤ H) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ integralAdelicUnitaryGroup E n)
    (hzD : ∀ i j, algebraMap E 𝔸ᶠ[E] (𝔑 : E)⁻¹ * indicatorOne (K := E) T *
      ((((g⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) - 1) i j ∈
        integralAdeles (𝓞 E) E) :
    g ∈ H := by
  -- `g` is its cut along `T` times its cut along `Tᶜ`; the second is integral and trivial on `T`.
  rw [← cut_mul_cut_compl hT g]
  refine H.mul_mem ?_ (hH₁ ⟨cut_mem_integralAdelicUnitaryGroup _ hg, cut_mem_supportedOn _ g⟩)
  -- The inverse of the cut along `T` is `e_T • g⁻¹ + (1 - e_T)`, congruent to `1` mod `𝔑`.
  refine (H.inv_mem_iff).mp (hH₂ ?_)
  rw [← map_inv]
  have h𝔑 : algebraMap (𝓞 E) 𝔸ᶠ[E] 𝔑 * algebraMap E 𝔸ᶠ[E] (𝔑 : E)⁻¹ = 1 :=
    TauCeti.algebraMap_mul_algebraMap_inv (by simpa using h0)
  let G : Matrix n n 𝔸ᶠ[E] :=
    (((g⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])
  let e : 𝔸ᶠ[E] := indicatorOne (K := E) T
  have hD (i j : n) : algebraMap E 𝔸ᶠ[E] (𝔑 : E)⁻¹ * e * (G - 1) i j ∈
      integralAdeles (𝓞 E) E := hzD i j
  refine mem_principalUnitaryLevel_of_sub_eq (N := Ideal.span {𝔑})
    (M := fun i j ↦ algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) 𝔑 * ⟨_, hD i j⟩)
    (fun i j ↦ Ideal.mul_mem_right _ _
      (algebraMap_mem_completedIdeal (Ideal.mem_span_singleton_self 𝔑))) (fun i j ↦ ?_)
  have key : (e • G + (1 - e) • (1 : Matrix n n 𝔸ᶠ[E])) i j - (1 : Matrix n n 𝔸ᶠ[E]) i j =
      e * (G - 1) i j := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [val_cut, key, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subtype.coe_mk]
  -- Re-elaborate the scalar products in the finite adele ring to match `h𝔑`.
  change e * (G - 1) i j =
    algebraMap (𝓞 E) 𝔸ᶠ[E] 𝔑 * (algebraMap E 𝔸ᶠ[E] (𝔑 : E)⁻¹ * e * (G - 1) i j)
  rw [← mul_assoc, ← mul_assoc, h𝔑, one_mul]

/-- On the principal level of an integer `𝔑`, `𝔑⁻¹ e (g⁻¹ - 1)` is integral for every integral
`e`. -/
theorem mul_inv_sub_one_mem_of_mem_principalUnitaryLevel {𝔑 : 𝓞 E}
    {g : finiteAdelicUnitaryGroup E n} (hg : g ∈ principalUnitaryLevel E n (Ideal.span {𝔑}))
    {e : 𝔸ᶠ[E]} (he : e ∈ integralAdeles (𝓞 E) E) (i j : n) :
    algebraMap E 𝔸ᶠ[E] (𝔑 : E)⁻¹ * e *
      ((((g⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) - 1) i j ∈
        integralAdeles (𝓞 E) E := by
  rw [mul_right_comm]
  exact mul_mem (algebraMap_inv_mul_sub_one_mem_of_mem_principalLevel
    (coe_mem_principalLevel_iff_mem_principalUnitaryLevel.mpr (inv_mem hg)) i j) he

end TauCeti.finiteAdelicUnitaryGroup
