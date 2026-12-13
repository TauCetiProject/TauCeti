/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations

/-!
# The Weil representation and theta kernel of a pair, and kernels modulo an ideal

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, `s`, `s′` sign vectors on `n`, `n′`, and `a`, `b` automorphic
characters of `U(1)` (`TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters`).
The pair `G(s) × G(s′)` acts on `n′ × n` matrices by `x ↦ h x g⁻¹`
(`TauCeti.adelicUnitaryGroup.onHom`), which preserves the form of signs `(i, j) ↦ s′_i s_j`. The
**Weil representation of the pair** on the space of data of these signs is

`ω_{a,b}(g, h) = a(det h) · b(det g)⁻¹ · ω(x ↦ h x g⁻¹)`,

with `ω` the adelic Weil representation (`TauCeti.WeilData.dataWeilRep`) and `det g` the norm-one
idele with components `det g_∞` and `det g_f` (`TauCeti.adelicUnitaryGroup.det`). The scalar
`a(det h) · b(det g)⁻¹` has modulus one, since automorphic characters of `U(1)` are unitary
(`TauCeti.GlobalNumberFields.HeckeCharacter.norm_val_apply_normOneAutomorphicCharacters`). For a
linear form `θ` on the space of data, the **theta kernel** is
`θ_{a,b}(f; g, h) = θ(ω_{a,b}(g, h) f)`.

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

* `TauCeti.WeilData.pairCharacter`: the continuous character `(g, h) ↦ a(det h) · b(det g)⁻¹`.
* `TauCeti.WeilData.pairWeilRep`: the Weil representation `ω_{a,b}` of the pair, as a jointly
  continuous representation: `ω` as a `TauCeti.ContinuousRep`
  (`TauCeti.ContinuousRep.ofContRepresentation`), restricted along `x ↦ h x g⁻¹`
  (`TauCeti.ContinuousRep.res`) and twisted by the character of the pair
  (`TauCeti.ContinuousRep.twist`).
* `TauCeti.WeilData.pairTheta`: the theta kernel `θ_{a,b}(f; g, h)`.
* `TauCeti.WeilData.modKernel`: the kernel modulo `𝔪` of the pair.

## Main results

* `TauCeti.WeilData.innerSL_pairWeilRep`: `ω_{a,b}` preserves the inner product.
* `TauCeti.WeilData.pairTheta_mul`, `TauCeti.WeilData.continuous_pairTheta`:
  `θ_{a,b}(f; p q) = θ_{a,b}(ω_{a,b}(q) f; p)`, and the kernel is jointly continuous in the datum
  and the point.
* `TauCeti.WeilData.pairTheta_add`, `TauCeti.WeilData.pairTheta_smul`: the theta kernel is
  complex linear in the datum.
* `TauCeti.WeilData.modKernel_mul`, `TauCeti.WeilData.continuous_modKernel`: the same laws for the
  kernel modulo `𝔪`.
* `TauCeti.WeilData.modKernel_add_left`, `TauCeti.WeilData.modKernel_smul_left`,
  `TauCeti.WeilData.modKernel_add_right`, `TauCeti.WeilData.modKernel_smul_right`: the kernel
  modulo `𝔪` is complex bilinear in `(Ψ, P)`.

## Attribution

Ported from `New.pairChar`, `New.pairWeil`, `New.pairTheta` and `New.modKernel` in
`src/Lib/Weil/DualPair/Defs.lean`, and from `New.pairChar_apply`, `New.pairWeil_apply`,
`New.continuous_pairWeil`, `New.dataInner_pairWeil`, `New.pairTheta_mul` and
`New.continuous_pairTheta` in
`src/Lib/Weil/DualPair/WeilAction.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `θ` is the theta functional of
`Hom(S, T)` fixed by the space; here it is a parameter. The datum modulo `𝔪` is ported in
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

open ReproducingModel

namespace WeilData

/-! ### The Weil representation and the theta kernel of a pair -/

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (s : n → ℤˣ) (s' : n' → ℤˣ) (a b : normOneAutomorphicCharacters E)

/-- The **character of the pair** `(g, h) ↦ a(det h) · b(det g)⁻¹` of `G(s) × G(s′)`, a continuous
character. -/
def pairCharacter : adelicUnitaryGroup E s × adelicUnitaryGroup E s' →ₜ* ℂˣ :=
  ((a.val.comp ⟨adelicUnitaryGroup.det E s', adelicUnitaryGroup.continuous_det⟩).coprod
      ((b.val⁻¹).comp ⟨adelicUnitaryGroup.det E s, adelicUnitaryGroup.continuous_det⟩)).comp
    (ContinuousMonoidHom.swap _ _)

variable {s s'} in
/-- The character of the pair at `(g, h)` is `a(det h) · b(det g)⁻¹`, by definition. -/
@[simp]
theorem pairCharacter_apply (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    pairCharacter s s' a b p =
      a.val (adelicUnitaryGroup.det E s' p.2) * (b.val (adelicUnitaryGroup.det E s p.1))⁻¹ :=
  (rfl)

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **Weil representation of the pair** `G(s) × G(s′)` on the space of data of the signs
`(i, j) ↦ s′_i s_j` on `n′ × n`: `ω_{a,b}(g, h) = a(det h) · b(det g)⁻¹ · ω(x ↦ h x g⁻¹)`, the
restriction of the adelic Weil representation `ω` along `x ↦ h x g⁻¹`, twisted by the character of
the pair. It is a jointly continuous representation. -/
def pairWeilRep : ContinuousRep (adelicUnitaryGroup E s × adelicUnitaryGroup E s') ℂ
    (W.spaceOfData (pairSigns s' s)) :=
  ((ContinuousRep.ofContRepresentation (.ofMonoidHom (W.dataWeilRep (pairSigns s' s) h₄ h₇))
      (W.continuous_dataWeilRep h₄ h₇)).res
    ⟨adelicUnitaryGroup.onHom E s s', adelicUnitaryGroup.continuous_onHom⟩).twist
    (pairCharacter s s' a b)

variable {s s'}

/-- `ω_{a,b}(g, h)` is `a(det h) · b(det g)⁻¹` times the Weil operator of `x ↦ h x g⁻¹`. -/
theorem pairWeilRep_apply (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ p f = (pairCharacter s s' a b p : ℂ) •
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' p) f := by
  rw [pairWeilRep, ContinuousRep.twist_apply, ContinuousRep.res_apply,
    ContinuousRep.ofContRepresentation_apply]
  rfl

/-- **`ω_{a,b}` preserves the inner product**: `⟨ω_{a,b}(p) f, ω_{a,b}(p) f'⟩ = ⟨f, f'⟩`. -/
@[simp]
theorem innerSL_pairWeilRep (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (f f' : W.spaceOfData (pairSigns s' s)) :
    innerSL (W.pairWeilRep s s' a b h₄ h₇ p f) (W.pairWeilRep s s' a b h₄ h₇ p f') =
      innerSL f f' := by
  -- `ω` preserves `⟨·, ·⟩`, and the scalar `a(det h) b(det g)⁻¹` has modulus one.
  have hc : (pairCharacter s s' a b p : ℂ) * starRingEnd ℂ (pairCharacter s s' a b p : ℂ) = 1 := by
    rw [RCLike.mul_conj, pairCharacter_apply, Units.val_mul, norm_mul,
      Units.val_inv_eq_inv_val, norm_inv, norm_val_apply_normOneAutomorphicCharacters,
      norm_val_apply_normOneAutomorphicCharacters]
    norm_num
  simp only [pairWeilRep_apply, map_smulₛₗ, _root_.smul_apply, W.innerSL_dataWeilRep,
    smul_smul, RingHom.id_apply, hc, one_smul]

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

/-- **The theta kernel is jointly continuous** in the datum and the point. -/
@[fun_prop]
theorem continuous_pairTheta :
    Continuous fun q : W.spaceOfData (pairSigns s' s) ×
        (adelicUnitaryGroup E s × adelicUnitaryGroup E s') ↦ W.pairTheta a b h₄ h₇ θ q.1 q.2 :=
  θ.continuous.comp ((W.pairWeilRep s s' a b h₄ h₇).continuous_action.comp continuous_swap)

/-! ### Kernels modulo an ideal -/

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

/-- **The kernel modulo `𝔪` is continuous** on `G(s) × G(s′)`. -/
@[fun_prop]
theorem continuous_modKernel : Continuous (W.modKernel a b h₄ h₇ θ h𝔪 Ψ P) :=
  (W.continuous_pairTheta a b h₄ h₇ θ).comp (continuous_const.prodMk continuous_id)

end WeilData

end TauCeti
