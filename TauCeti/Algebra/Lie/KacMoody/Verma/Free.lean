/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Verma.Induced
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Character
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Domain
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# The Verma module of a Kac–Moody algebra is free over `U(n⁻)`

Let `R` be a realization of an integer matrix `A` over a field `K`, with Cartan space `H`, and let
`𝔤 = TauCeti.KacMoody.PresentedLieAlgebra R` be the Lie algebra it presents, with triangular
decomposition `𝔤 = n⁻ ⊕ 𝔥 ⊕ n⁺` and positive Borel subalgebra `𝔟⁺ = 𝔥 ⊕ n⁺`. Assume that the weight
`λ` vanishes on the kernel of `H → 𝔤`, as every weight does for a generalized Cartan matrix
by `TauCeti.KacMoody.cartanElement_injective`. This file shows that the
Verma module `M(λ)` is a free `U(n⁻)`-module of rank one on its generator `v_λ`: the map
`U(n⁻) → M(λ)`, `y ↦ y · v_λ`, is a linear equivalence (Kac, §9.2).

Any basis of `U(n⁻)` can be transferred along the equivalence to a basis of `M(λ)`.
The equivalence also detects when an element of `U(n⁻)` kills the
generator and shows that every power of a nonzero lowering element acts nontrivially on it.

The argument is that of the finite-type `TauCeti.universalEnvelopingEquivVermaModule` in
`TauCeti.Algebra.Lie.HighestWeight.Verma`, with the Kac–Moody triangular decomposition in place of
the root-space decomposition of a semisimple Lie algebra.

## Main definitions

* `TauCeti.KacMoody.universalEnvelopingEquivVermaModule`: the linear equivalence
  `U(n⁻) ≃ M(λ)`, `y ↦ y · v_λ`.

## Main results

* `TauCeti.KacMoody.universalEnvelopingEquivVermaModule_apply` and
  `TauCeti.KacMoody.universalEnvelopingEquivVermaModule_mul`: the equivalence sends `y` to
  `y · v_λ` and is `U(n⁻)`-linear.
* `TauCeti.KacMoody.vermaGenerator_ne_zero_iff`: for any integer matrix, `v_λ ≠ 0` exactly when
  `λ` vanishes on the kernel of `TauCeti.KacMoody.cartanElement`, so the hypothesis of the
  equivalence is sharp.
* `TauCeti.KacMoody.map_incl_smul_vermaGenerator_eq_zero_iff`: `y · v_λ = 0` only for `y = 0`.
* `TauCeti.KacMoody.pow_toEnd_vermaGenerator_ne_zero`: `f^k · v_λ ≠ 0` for every nonzero `f ∈ n⁻`;
  in particular `fᵢ^k · v_λ ≠ 0` whenever `fᵢ ≠ 0`
  (`TauCeti.KacMoody.pow_toEnd_negativeGenerator_vermaGenerator_ne_zero`). For a generalized
  Cartan matrix every `fᵢ` is nonzero, by `TauCeti.KacMoody.negativeGenerator_ne_zero`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.2.
-/

public section

open LieAlgebra LieModule UniversalEnvelopingAlgebra

namespace TauCeti

namespace KacMoody

open TauCeti.UniversalEnvelopingAlgebra

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (lam : Module.Dual K H)

variable {R} (hker : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam)
include hker

/-- **The Verma module is a free `U(n⁻)`-module of rank one on its generator**: the map
`U(n⁻) → M(λ)`, `y ↦ y · v_λ`, is a linear equivalence, where `U(n⁻)` acts on `M(λ)` through the
map `U(n⁻) → U(𝔤)` induced by the inclusion of the negative subalgebra. Its value is
`TauCeti.KacMoody.universalEnvelopingEquivVermaModule_apply`, and it intertwines left
multiplication on `U(n⁻)` with the action on `M(λ)`
(`TauCeti.KacMoody.universalEnvelopingEquivVermaModule_mul`). -/
noncomputable def universalEnvelopingEquivVermaModule :
    _root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)
      ≃ₗ[_root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)] VermaModule R lam :=
  LieAlgebra.LieCharacter.cyclicEquivOfIsCompl (borelCharacter lam hker)
    (isCompl_negativeSubalgebra_borelSubalgebra R) _
    (vermaIdeal_eq_span_range_ι_sub_algebraMap lam hker)

/-- The equivalence `U(n⁻) ≃ M(λ)` sends `y` to `y · v_λ`. -/
@[simp]
theorem universalEnvelopingEquivVermaModule_apply
    (y : _root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)) :
    universalEnvelopingEquivVermaModule lam hker y =
      UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl y • vermaGenerator R lam := by
  rw [universalEnvelopingEquivVermaModule, LieAlgebra.LieCharacter.cyclicEquivOfIsCompl_apply]

/-- The equivalence `U(n⁻) ≃ M(λ)` sends `1` to the generator `v_λ`. -/
theorem universalEnvelopingEquivVermaModule_one :
    universalEnvelopingEquivVermaModule lam hker 1 = vermaGenerator R lam := by
  simp

variable {lam} in
omit hker in
/-- **Nonvanishing of Verma modules, for any integer matrix**: the canonical generator of `M(lam)`
is nonzero exactly when `lam` vanishes on the kernel of `TauCeti.KacMoody.cartanElement`. For a
generalized Cartan matrix that kernel is zero (`TauCeti.KacMoody.cartanElement_injective`), so
every Verma module is nonzero, as `TauCeti.KacMoody.vermaGenerator_ne_zero` also shows. -/
theorem vermaGenerator_ne_zero_iff :
    vermaGenerator R lam ≠ 0 ↔ LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam := by
  refine ⟨fun h x hx => LinearMap.mem_ker.mpr ?_, fun hlam => ?_⟩
  · have hx' := lie_cartanElement_vermaGenerator R lam x
    rw [LinearMap.mem_ker.mp hx, zero_lie] at hx'
    exact (smul_eq_zero.mp hx'.symm).resolve_right h
  · rw [← universalEnvelopingEquivVermaModule_one lam hlam, LinearEquiv.map_ne_zero_iff]
    -- `U(n⁻)` is nontrivial: its augmentation maps `1` to `1`.
    have := (UniversalEnvelopingAlgebra.lift K
      (0 : LieCharacter K (negativeSubalgebra R))).toRingHom.domain_nontrivial
    exact one_ne_zero

/-- **The equivalence `U(n⁻) ≃ M(λ)` is `U(n⁻)`-linear**: it carries left multiplication by `y` on
`U(n⁻)` to the action of `y` on `M(λ)`. -/
theorem universalEnvelopingEquivVermaModule_mul
    (y z : _root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)) :
    universalEnvelopingEquivVermaModule lam hker (y * z) =
      UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl y •
        universalEnvelopingEquivVermaModule lam hker z := by
  simp [mul_smul]

/-- **An element of `U(n⁻)` kills the generator only if it is zero**: `y · v_λ = 0` in `M(λ)`
exactly when `y = 0`. -/
theorem map_incl_smul_vermaGenerator_eq_zero_iff
    {y : _root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)} :
    UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl y • vermaGenerator R lam = 0 ↔
      y = 0 := by
  rw [← universalEnvelopingEquivVermaModule_apply lam hker, LinearEquiv.map_eq_zero_iff]

/-- **Lowering the generator never gives zero**: for a nonzero `f` in the negative subalgebra,
`f^k · v_λ ≠ 0` in `M(λ)` for every `k`. -/
theorem pow_toEnd_vermaGenerator_ne_zero {f : PresentedLieAlgebra R}
    (hf : f ∈ negativeSubalgebra R) (hf0 : f ≠ 0) (k : ℕ) :
    ((toEnd K (PresentedLieAlgebra R) (VermaModule R lam) f) ^ k) (vermaGenerator R lam) ≠ 0 :=
  (borelCharacter lam hker).pow_toEnd_cyclicGenerator_ne_zero_of_isCompl
    (isCompl_negativeSubalgebra_borelSubalgebra R) _
    (vermaIdeal_eq_span_range_ι_sub_algebraMap lam hker) hf hf0 k

/-- **Lowering the generator by `fᵢ` never gives zero**: `fᵢ^k · v_λ ≠ 0` in `M(λ)` for every `k`,
whenever `fᵢ` is nonzero and the weight vanishes on the kernel of the Cartan map. -/
theorem pow_toEnd_negativeGenerator_vermaGenerator_ne_zero (i : I)
    (hi : negativeGenerator R i ≠ 0) (k : ℕ) :
    ((toEnd K (PresentedLieAlgebra R) (VermaModule R lam) (negativeGenerator R i)) ^ k)
      (vermaGenerator R lam) ≠ 0 :=
  pow_toEnd_vermaGenerator_ne_zero lam hker (negativeGenerator_mem_negativeSubalgebra R i)
    hi k

end KacMoody

end TauCeti
