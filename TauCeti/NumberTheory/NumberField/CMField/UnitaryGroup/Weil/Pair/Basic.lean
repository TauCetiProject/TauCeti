/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations

/-!
# The Weil representation of a pair of unitary groups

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
(`TauCeti.GlobalNumberFields.HeckeCharacter.norm_val_apply_normOneAutomorphicCharacters`), so
`ω_{a,b}` preserves the inner product. The theta kernels of the pair are built from `ω_{a,b}` in
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair`.

## Main definitions

* `TauCeti.WeilData.pairCharacter`: the continuous character `(g, h) ↦ a(det h) · b(det g)⁻¹`.
* `TauCeti.WeilData.pairWeilRep`: the Weil representation `ω_{a,b}` of the pair, as a jointly
  continuous representation: `ω` as a `TauCeti.ContinuousRep`
  (`TauCeti.ContinuousRep.ofContRepresentation`), restricted along `x ↦ h x g⁻¹`
  (`TauCeti.ContinuousRep.res`) and twisted by the character of the pair
  (`TauCeti.ContinuousRep.twist`).

## Main results

* `TauCeti.WeilData.norm_pairCharacter`: the character of the pair has modulus one.
* `TauCeti.WeilData.coe_pairCharacter_inv_mul_pow`: the character of `(a⁻¹ χ₁^{|n|}, b⁻¹ χ₁^{|n′|})`
  is `(a(det h) b(det g)⁻¹)⁻¹ · χ(det(x ↦ h x g⁻¹))`.
* `TauCeti.WeilData.pairWeilRep_apply`: `ω_{a,b}(g, h)` is `a(det h) · b(det g)⁻¹` times the
  Weil operator of `x ↦ h x g⁻¹`.
* `TauCeti.WeilData.pairWeilRep_mk_one_eq`, `TauCeti.WeilData.pairWeilRep_one_mk_eq`: at `(g, 1)`,
  `ω_{a,b}(g, 1)` is independent of `a`, and at `(1, h)`, `ω_{a,b}(1, h)` is independent of `b`.
* `TauCeti.WeilData.pairWeilRep_of_isEmpty`: when one of the two spaces is zero, `ω_{a,b}(p) f` is
  the character of the pair times `f`.
* `TauCeti.WeilData.innerSL_pairWeilRep`: `ω_{a,b}` preserves the inner product.
* `TauCeti.WeilData.pairWeilRep_dataHeisenbergRep`,
  `TauCeti.WeilData.pairWeilRep_dataHeisenbergRep_adelicUncurry`: `ω_{a,b}(g, h)` moves the
  Heisenberg operator of `y` to that of `h y g⁻¹`.
* `TauCeti.WeilData.pairCharacter_mul`, `TauCeti.WeilData.pairWeilRep_mul_mul`,
  `TauCeti.WeilData.pairWeilRep_twist`: the character of the pair is multiplicative in `(a, b)`,
  so `ω_{a μ, b μ′}` is `ω_{a,b}` twisted by the character of `(μ, μ′)`:
  `ω_{a μ, b μ′}(g, h) = μ(det h) μ′(det g)⁻¹ ω_{a,b}(g, h)`.

## Attribution

Ported from `New.pairChar` and `New.pairWeil` in `src/Lib/Weil/DualPair/Defs.lean`, and from
`New.pairChar_apply`, `New.pairWeil_apply`, `New.continuous_pairWeil` and `New.dataInner_pairWeil`
in `src/Lib/Weil/DualPair/WeilAction.lean`, and from `New.Seesaw.pairWeil_homHeisenbergOp` in
`src/Lib/Weil/Periods/ConstantTerm.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). `pairWeilRep_of_isEmpty` is adapted from
`New.Exchange.pairTheta_of_isEmpty` in `src/New/Determinant/Exchange/VanishingDescends.lean` of the
same repository and commit. `pairWeilRep_twist` is adapted from
`New.pairWeil_twist` in
`grh/src/Lib/Weil/DualPair/KernelLaws.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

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

variable {s s'} in
/-- The character of a pair of unitary groups has modulus one at every point. -/
@[simp↓]
theorem norm_pairCharacter (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    ‖(pairCharacter s s' a b p : ℂ)‖ = 1 := by
  simp

variable {s s'} in
/-- The character of the pair is multiplicative in the characters `a`, `b`: the character of
`(a a', b b')` is the product of those of `(a, b)` and `(a', b')`. -/
theorem pairCharacter_mul (a' b' : normOneAutomorphicCharacters E) :
    pairCharacter s s' (a * a') (b * b') = pairCharacter s s' a b * pairCharacter s s' a' b' := by
  ext p : 1
  simp only [pairCharacter_apply, Subgroup.coe_mul, _root_.mul_apply, mul_inv]
  exact mul_mul_mul_comm _ _ _ _

variable {s s'} in
/-- **The pair character twisted by a Hecke character.** For a Hecke character `χ` with restriction
`χ₁` to the norm-one ideles, the character of `(a⁻¹ χ₁^{|n|}, b⁻¹ χ₁^{|n′|})` at `p = (g, h)` is
`(a(det h) b(det g)⁻¹)⁻¹ · χ(det(x ↦ h x g⁻¹))`, since
`det(x ↦ h x g⁻¹) = (det h)^{|n|} (det g)^{-|n′|}`. -/
theorem coe_pairCharacter_inv_mul_pow (χ : HeckeCharacter E)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (pairCharacter s s' (a⁻¹ * normOneAutomorphicRestriction χ ^ Fintype.card n)
        (b⁻¹ * normOneAutomorphicRestriction χ ^ Fintype.card n') p : ℂ) =
      (pairCharacter s s' a b p : ℂ)⁻¹ * (χ (adelicUnitaryGroup.det E (pairSigns s' s)
        (adelicUnitaryGroup.onHom E s s' p) : IdeleGroup (𝓞 E) E) : ℂ) := by
  simp only [pairCharacter_apply, adelicUnitaryGroup.det_onHom, Units.val_mul,
    Units.val_inv_eq_inv_val, map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
    SubgroupClass.coe_pow, _root_.mul_apply, _root_.inv_apply, _root_.pow_apply,
    normOneAutomorphicRestriction_apply, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
    QuotientGroup.mk_inv, map_pow, Units.val_pow_eq_pow_val]
  ring

/-- The character of the pair of the trivial characters is trivial. -/
@[simp]
theorem pairCharacter_one :
    pairCharacter s s' (1 : normOneAutomorphicCharacters E) 1 = 1 := by
  ext p : 1
  simp [pairCharacter_apply]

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
  -- Unfold the twisted restriction; `← toMonoidHom_apply` exposes the homomorphism `ω` stored in
  -- `ContRepresentation.ofMonoidHom ω`.
  simp [pairWeilRep, ContinuousRep.ofContRepresentation_apply,
    ← ContRepresentation.toMonoidHom_apply]

/-- At `(g, 1)`, the pair Weil representation `ω_{a,b}(g, 1)` does not depend on the target
character `a`: `ω_{a,b}(g, 1) = ω_{1,b}(g, 1)`. -/
theorem pairWeilRep_mk_one_eq (g : adelicUnitaryGroup E s) :
    W.pairWeilRep s s' a b h₄ h₇ (g, 1) = W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) := by
  ext f
  simp only [pairWeilRep_apply, pairCharacter_apply, map_one, OneMemClass.coe_one, one_mul]

/-- At `(1, h)`, the pair Weil representation `ω_{a,b}(1, h)` does not depend on the source
character `b`: `ω_{a,b}(1, h) = ω_{a,1}(1, h)`. -/
theorem pairWeilRep_one_mk_eq (h : adelicUnitaryGroup E s') :
    W.pairWeilRep s s' a b h₄ h₇ (1, h) = W.pairWeilRep s s' a 1 h₄ h₇ (1, h) := by
  ext f
  simp only [pairWeilRep_apply, pairCharacter_apply, map_one, inv_one, mul_one]

/-- When one of the two spaces is zero, the Weil representation of the pair acts through the
character of the pair: `ω_{a,b}(g, h) f = a(det h) b(det g)⁻¹ f`. -/
@[simp]
theorem pairWeilRep_of_isEmpty [IsEmpty (n' × n)]
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ p f = (pairCharacter s s' a b p : ℂ) • f := by
  rw [pairWeilRep_apply, Subsingleton.elim (adelicUnitaryGroup.onHom E s s' p) 1, map_one,
    one_apply_eq_self]

/-- **Twisting the characters of the pair**: `ω_{a μ, b μ′}` is `ω_{a,b}` twisted by the character
`(g, h) ↦ μ(det h) μ′(det g)⁻¹` of the pair, for automorphic characters `μ`, `μ′` of `U(1)`. -/
theorem pairWeilRep_mul_mul (μ μ' : normOneAutomorphicCharacters E) :
    W.pairWeilRep s s' (a * μ) (b * μ') h₄ h₇ =
      (W.pairWeilRep s s' a b h₄ h₇).twist (pairCharacter s s' μ μ') := by
  rw [pairWeilRep, pairWeilRep, ContinuousRep.twist_twist, pairCharacter_mul,
    mul_comm (pairCharacter s s' μ μ')]

/-- **Twisting the characters of the pair**, pointwise:
`ω_{a μ, b μ′}(g, h) = μ(det h) μ′(det g)⁻¹ ω_{a,b}(g, h)`. -/
theorem pairWeilRep_twist (μ μ' : normOneAutomorphicCharacters E)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' (a * μ) (b * μ') h₄ h₇ p f =
      (pairCharacter s s' μ μ' p : ℂ) • W.pairWeilRep s s' a b h₄ h₇ p f := by
  rw [pairWeilRep_mul_mul, ContinuousRep.twist_apply]

/-- **`ω_{a,b}` preserves the inner product**: `⟨ω_{a,b}(p) f, ω_{a,b}(p) f'⟩ = ⟨f, f'⟩`. -/
@[simp]
theorem innerSL_pairWeilRep (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (f f' : W.spaceOfData (pairSigns s' s)) :
    innerSL (W.pairWeilRep s s' a b h₄ h₇ p f) (W.pairWeilRep s s' a b h₄ h₇ p f') =
      innerSL f f' := by
  -- `ω` preserves `⟨·, ·⟩`, and the scalar `a(det h) b(det g)⁻¹` has modulus one.
  simp only [pairWeilRep_apply, map_smulₛₗ, _root_.smul_apply, W.innerSL_dataWeilRep,
    smul_smul, RingHom.id_apply, RCLike.mul_conj, norm_pairCharacter, RCLike.ofReal_one,
    one_pow, one_smul]

/-- **`ω_{a,b}` normalises the Heisenberg operators**: `ω_{a,b}(p) ϱ(y) f = ϱ(p y) ω_{a,b}(p) f`,
where `p = (g, h)` acts on `Hom` by `y ↦ h y g⁻¹`. -/
theorem pairWeilRep_dataHeisenbergRep (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (y : (n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ p (W.dataHeisenbergRep (pairSigns s' s) y f) =
      W.dataHeisenbergRep (pairSigns s' s) (adelicUnitaryGroup.onHom E s s' p • y)
        (W.pairWeilRep s s' a b h₄ h₇ p f) := by
  rw [pairWeilRep_apply, pairWeilRep_apply, dataWeilRep_dataHeisenbergRep, map_smul]

/-- **`ω_{a,b}` normalises the Heisenberg operators**, on the adelic vector of an adelic `n′ × n`
matrix `X`: `ω_{a,b}(g, h) ϱ(X) f = ϱ(h X g⁻¹) ω_{a,b}(g, h) f`, componentwise. -/
theorem pairWeilRep_dataHeisenbergRep_adelicUncurry
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (X : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ p
        (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n X) f) =
      W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n
          (((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * X.1 *
              (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _),
            ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * X.2 *
              (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)))
        (W.pairWeilRep s s' a b h₄ h₇ p f) := by
  rw [pairWeilRep_dataHeisenbergRep, adelicUnitaryGroup.onHom_smul_adelicUncurry]

end WeilData

end TauCeti
