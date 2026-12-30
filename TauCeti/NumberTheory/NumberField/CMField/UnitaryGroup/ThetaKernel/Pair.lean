/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic

/-!
# The theta kernel of a pair of unitary groups, and kernels modulo an ideal

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, `s`, `s′` sign vectors on `n`, `n′`, `a`, `b` automorphic
characters of `U(1)`, and `ω_{a,b}` the Weil representation of `G(s) × G(s′)` on the space of data
of the signs `(i, j) ↦ s′_i s_j` (`TauCeti.WeilData.pairWeilRep`). For a linear form `θ` on the
space of data, the **theta kernel** is `θ_{a,b}(f; g, h) = θ(ω_{a,b}(g, h) f)`.

The linear form `θ` is a parameter. In use it is a theta functional of the space of maps
`Hom(S, T)` (`TauCeti.FramedHermitianSpace.hom`), that is, a form with
`TauCeti.ReproducingModel.IsThetaFunctional (S.hom T).rationalVectors ν θ`; that hypothesis
determines `θ` up to a scalar of modulus one, and none of the laws proved here depends on it. The
space of data and `ω` depend only on the signs, so `S` and `T` enter only through `θ`.

For a conjugation-free modulus `𝔪` (`TauCeti.GlobalNumberFields.Modulus.IsConjFree`), a function
`Ψ` of residues modulo `𝔪 Ô` on `n′ × n` and a polynomial `P` in the real coordinates, the
**kernel modulo `𝔪`** is `θ_{a,b}(v_P ⊗ (lift Ψ · vac); g, h)`, the theta kernel of the datum
modulo `𝔪` (`TauCeti.WeilData.modDatum`) of `Ψ` and the Fock vector `v_P` of `P`. The theta
kernel is complex linear in the datum, so the kernel modulo `𝔪` is complex bilinear in `(Ψ, P)`.

## Main definitions

* `TauCeti.WeilData.pairTheta`: the theta kernel `θ_{a,b}(f; g, h)`.
* `TauCeti.WeilData.modKernel`: the kernel modulo `𝔪` of the pair.

## Main results

* `TauCeti.WeilData.pairTheta_mul`, `TauCeti.WeilData.continuous_pairTheta`:
  `θ_{a,b}(f; p q) = θ_{a,b}(ω_{a,b}(q) f; p)`, and the kernel is jointly continuous in the datum
  and the point.
* `TauCeti.WeilData.pairTheta_zero`, `TauCeti.WeilData.pairTheta_add`,
  `TauCeti.WeilData.pairTheta_smul`: the theta kernel is complex linear in the datum.
* `TauCeti.WeilData.modKernel_mul`, `TauCeti.WeilData.continuous_modKernel`: the same laws for the
  kernel modulo `𝔪`.
* `TauCeti.WeilData.modKernel_zero_left`, `TauCeti.WeilData.modKernel_add_left`,
  `TauCeti.WeilData.modKernel_smul_left`, `TauCeti.WeilData.modKernel_zero_right`,
  `TauCeti.WeilData.modKernel_add_right`, `TauCeti.WeilData.modKernel_smul_right`: the kernel
  modulo `𝔪` is complex bilinear in `(Ψ, P)`; `TauCeti.WeilData.modKernel_sum_smul_left` and
  `TauCeti.WeilData.modKernel_sum_smul_right` for finite linear combinations.
* `TauCeti.WeilData.pairTheta_twist`, `TauCeti.WeilData.modKernel_twist`: twisting the characters
  `a`, `b` by `μ`, `μ′` multiplies the kernels by `μ(det h) μ′(det g)⁻¹`.

## Attribution

Ported from `New.pairTheta` and `New.modKernel` in `src/Lib/Weil/DualPair/Defs.lean`, and from
`New.pairTheta_mul` and `New.continuous_pairTheta` in `src/Lib/Weil/DualPair/WeilAction.lean`, of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `θ` is the theta functional of
`Hom(S, T)` fixed by the space; here it is a parameter. The datum modulo `𝔪` is ported in
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus`.
`pairTheta_twist` and `modKernel_twist` are adapted from `New.pairTheta_twist` and
`New.modKernel_twist` in
`grh/src/Lib/Weil/DualPair/KernelLaws.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **theta kernel** `θ_{a,b}(f; g, h) = θ(ω_{a,b}(g, h) f)` of a datum `f` and a linear form
`θ`. In use `θ` is a theta functional of the space of maps `Hom(S, T)` (see the module
docstring); its normalisation is not needed here. -/
def pairTheta (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') : ℂ :=
  θ (W.pairWeilRep s s' a b h₄ h₇ p f)

variable (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- The theta kernel is `θ` of the translated datum, `θ_{a,b}(f; p) = θ(ω_{a,b}(p) f)`, by
definition. -/
theorem pairTheta_apply (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ f p = θ (W.pairWeilRep s s' a b h₄ h₇ p f) :=
  (rfl)

/-- The theta kernel of the zero datum is zero. -/
@[simp]
theorem pairTheta_zero (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ 0 p = 0 := by
  rw [pairTheta_apply, map_zero, map_zero]

/-- The theta kernel is additive in the datum. -/
theorem pairTheta_add (f f' : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ (f + f') p =
      W.pairTheta a b h₄ h₇ θ f p + W.pairTheta a b h₄ h₇ θ f' p := by
  rw [pairTheta_apply, pairTheta_apply, pairTheta_apply, map_add, map_add]

/-- The theta kernel is homogeneous in the datum. -/
theorem pairTheta_smul (c : ℂ) (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ (c • f) p = c * W.pairTheta a b h₄ h₇ θ f p := by
  rw [pairTheta_apply, pairTheta_apply, map_smul, map_smul, smul_eq_mul]

/-- **Translation law of the theta kernel**: `θ_{a,b}(f; p q) = θ_{a,b}(ω_{a,b}(q) f; p)`. -/
theorem pairTheta_mul (f : W.spaceOfData (pairSigns s' s))
    (p q : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ f (p * q) =
      W.pairTheta a b h₄ h₇ θ (W.pairWeilRep s s' a b h₄ h₇ q f) p := by
  rw [pairTheta_apply, pairTheta_apply, map_mul, mul_apply_eq_comp]

/-- **Twisting the characters**:
`θ_{a μ, b μ′}(f; g, h) = μ(det h) μ′(det g)⁻¹ θ_{a,b}(f; g, h)` for
automorphic characters `μ`, `μ′` of `U(1)`. -/
theorem pairTheta_twist (μ μ' : normOneAutomorphicCharacters E)
    (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta (a * μ) (b * μ') h₄ h₇ θ f p =
      (pairCharacter s s' μ μ' p : ℂ) * W.pairTheta a b h₄ h₇ θ f p := by
  rw [pairTheta_apply, pairTheta_apply, pairWeilRep_twist, map_smul, smul_eq_mul]

/-- **The theta kernel is jointly continuous** in the datum and the point. -/
@[fun_prop]
theorem continuous_pairTheta :
    Continuous fun q : W.spaceOfData (pairSigns s' s) ×
        (adelicUnitaryGroup E s × adelicUnitaryGroup E s') ↦ W.pairTheta a b h₄ h₇ θ q.1 q.2 :=
  θ.continuous.comp ((W.pairWeilRep s s' a b h₄ h₇).continuous_action.comp continuous_swap)

variable [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- The **kernel modulo `𝔪`** `θ_{a,b}(v_P ⊗ (lift Ψ · vac); g, h)` of a function `Ψ` of
residues modulo `𝔪 Ô` and a polynomial `P` in the real coordinates, `v_P` being the Fock vector
of `P`. -/
def modKernel (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') : ℂ :=
  W.pairTheta a b h₄ h₇ θ (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (Fock.polyVector _ P)) p

variable (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
  (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)

/-- The kernel modulo `𝔪` is the theta kernel of the datum modulo `𝔪` of `Ψ` and `v_P`, by
definition. -/
theorem modKernel_apply (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p =
      W.pairTheta a b h₄ h₇ θ (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (Fock.polyVector _ P)) p :=
  (rfl)

/-- **Translation law of the kernel modulo `𝔪`**:
`θ_{a,b}(v_P ⊗ (lift Ψ · vac); p q) = θ_{a,b}(ω_{a,b}(q) (v_P ⊗ (lift Ψ · vac)); p)`. -/
theorem modKernel_mul (p q : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (p * q) =
      W.pairTheta a b h₄ h₇ θ
        (W.pairWeilRep s s' a b h₄ h₇ q
          (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (Fock.polyVector _ P))) p :=
  W.pairTheta_mul a b h₄ h₇ θ _ p q

/-- The kernel modulo `𝔪` is additive in the function of residues. -/
theorem modKernel_add_left
    (Ψ' : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 (Ψ + Ψ') P p =
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p + W.modKernel a b h₄ h₇ θ h𝔪 Ψ' P p := by
  rw [modKernel_apply, modKernel_apply, modKernel_apply, modDatum_add_left, pairTheta_add]

/-- The kernel modulo `𝔪` is homogeneous in the function of residues. -/
theorem modKernel_smul_left (c : ℂ) (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 (c • Ψ) P p = c * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p := by
  rw [modKernel_apply, modKernel_apply, modDatum_smul_left, pairTheta_smul]

/-- The kernel modulo `𝔪` is linear in the function of residues, for finite sums:
`θ^{a,b}[Σ_t c_t Ψ_t, P] = Σ_t c_t θ^{a,b}[Ψ_t, P]`. -/
theorem modKernel_sum_smul_left {ι : Type*} (A : Finset ι) (c : ι → ℂ)
    (Ψ : ι → (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 (∑ t ∈ A, c t • Ψ t) P p =
      ∑ t ∈ A, c t * W.modKernel a b h₄ h₇ θ h𝔪 (Ψ t) P p := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, modKernel_apply, modDatum_zero_left, pairTheta_zero]
  | insert t A ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht, modKernel_add_left, modKernel_smul_left, ih]

/-- The kernel modulo `𝔪` is additive in the polynomial. -/
theorem modKernel_add_right (P' : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ (P + P') p =
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p + W.modKernel a b h₄ h₇ θ h𝔪 Ψ P' p := by
  rw [modKernel_apply, modKernel_apply, modKernel_apply, map_add, modDatum_add_right,
    pairTheta_add]

/-- The kernel modulo `𝔪` is homogeneous in the polynomial. -/
theorem modKernel_smul_right (c : ℂ) (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ (c • P) p = c * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p := by
  rw [modKernel_apply, modKernel_apply, map_smul, modDatum_smul_right, pairTheta_smul]

/-- The kernel modulo `𝔪` of the zero function of residues is zero. -/
@[simp]
theorem modKernel_zero_left (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 0 P p = 0 := by
  rw [modKernel_apply, modDatum_zero_left, pairTheta_zero]

/-- The kernel modulo `𝔪` of the zero polynomial is zero. -/
@[simp]
theorem modKernel_zero_right (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ 0 p = 0 := by
  rw [modKernel_apply, map_zero, modDatum_zero_right, pairTheta_zero]

/-- The kernel modulo `𝔪` is linear in the polynomial, for finite sums:
`θ^{a,b}[Ψ, Σ_t c_t P_t] = Σ_t c_t θ^{a,b}[Ψ, P_t]`. -/
theorem modKernel_sum_smul_right {ι : Type*} (A : Finset ι) (c : ι → ℂ)
    (P : ι → MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ (∑ t ∈ A, c t • P t) p =
      ∑ t ∈ A, c t * W.modKernel a b h₄ h₇ θ h𝔪 Ψ (P t) p := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, modKernel_zero_right]
  | insert t A ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht, modKernel_add_right, modKernel_smul_right, ih]

/-- The kernel modulo `𝔪` is additive in the polynomial, for finite sums. -/
theorem modKernel_sum_right {ι : Type*} (A : Finset ι)
    (P : ι → MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ (∑ t ∈ A, P t) p =
      ∑ t ∈ A, W.modKernel a b h₄ h₇ θ h𝔪 Ψ (P t) p := by
  simpa using W.modKernel_sum_smul_right (A := A) (c := 1) (P := P) (p := p) ..

/-- **Twisting the characters of the kernel modulo `𝔪`**:
`θ^{𝔪}_{a μ, b μ′}[Ψ, P](g, h) = μ(det h) μ′(det g)⁻¹ θ^{𝔪}_{a,b}[Ψ, P](g, h)` for automorphic
characters `μ`, `μ′` of `U(1)`. -/
theorem modKernel_twist (μ μ' : normOneAutomorphicCharacters E)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel (a * μ) (b * μ') h₄ h₇ θ h𝔪 Ψ P p =
      (pairCharacter s s' μ μ' p : ℂ) * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p := by
  rw [modKernel_apply, modKernel_apply, pairTheta_twist]

/-- **The kernel modulo `𝔪` is continuous** on `G(s) × G(s′)`. -/
@[fun_prop]
theorem continuous_modKernel : Continuous (W.modKernel a b h₄ h₇ θ h𝔪 Ψ P) :=
  (W.continuous_pairTheta a b h₄ h₇ θ).comp (continuous_const.prodMk continuous_id)

end WeilData

end TauCeti
