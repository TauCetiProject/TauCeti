/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Character
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny

/-!
# The Eisenstein converse condition

Let `E` be an elliptic curve over `ℚ`, `p` a prime and `ι : E → E'` an isogeny over `ℚ` of degree
`p`. The absolute Galois group `G_ℚ` acts on the kernel `C` of `ι` on `E(ℚˢ)`, a group of order
`p`, through the **kernel character** `φ : G_ℚ → (ℤ/p)ˣ`, and on `E[p] ⧸ C` through the
**quotient character** `ψ`, with `φ ψ = ω` the mod-`p` cyclotomic character
(`TauCeti.Isogeny.kernelCharacter_mul_quotientCharacter`). The **Eisenstein converse condition**
for `(E, p, ι)` asks that

* `E` have good reduction at `p`, and
* the restriction of `φ` to a decomposition group `G_(ℚ_p)` at `p` be neither `1` nor `ω`.

It is the standing hypothesis under which Castella, Grossi, Lee and Skinner prove that a
`p^∞`-Selmer corank `0` or `1` forces analytic rank `0` or `1` at an Eisenstein prime `p`. It
imposes neither splitting of `E[p]` as a Galois module nor any parity condition at infinity, and it
allows `p = 3`. The prime `p` is automatically odd: for `p = 2` the group `(ℤ/2)ˣ` is trivial, so
`φ = 1` (`TauCeti.Isogeny.EisensteinConverseCondition.two_lt`).

The restriction of `φ` to `G_(ℚ_p)` is the kernel character of the base change `ι_(ℚ_p)` of `ι`
to `ℚ_p`, along every embedding of separable closures
(`TauCeti.Isogeny.kernelCharacter_baseChange`).
The condition is therefore stated with the characters of `ι_(ℚ_p)`, which involve no choice of
decomposition group. As `φ ψ = ω`, the restriction of `φ` differs from `ω` exactly when that of `ψ`
differs from `1`
(`TauCeti.Isogeny.quotientCharacter_eq_one_iff_kernelCharacter_eq_modularCyclotomicCharacter`),
so the local exclusion is recorded as the pair `φ|G_(ℚ_p) ≠ 1`, `ψ|G_(ℚ_p) ≠ 1`. The dual isogeny
exchanges `φ` and `ψ`, so it satisfies the condition too
(`TauCeti.Isogeny.EisensteinConverseCondition.dual`).

The condition is a proposition about the actual isogeny `ι`: its kernel character is the Galois
action on `ker ι`, not a freely chosen constituent of `E[p]`. It rejects every isogeny whose kernel
contains a nonzero rational point, for which `φ = 1`, together with its dual, for which `φ = ω`.

## Main definitions

* `TauCeti.Isogeny.EisensteinConverseCondition ι p`: `E` has good reduction at `p`, `ι` has degree
  `p`, and the kernel and quotient characters of `ι_(ℚ_p)` are nontrivial.

## Main results

* `TauCeti.Isogeny.EisensteinConverseCondition.of_exists_kernelCharacter_ne`: the condition holds
  when `E` has good reduction at `p`, `ι` has degree `p`, and the restriction of the kernel
  character of `ι` to a decomposition group at `p` is neither `1` nor `ω`; conversely
  `exists_kernelCharacter_ne_one` and `exists_kernelCharacter_ne_modularCyclotomicCharacter` give
  these exclusions back, for every decomposition group.
* `TauCeti.Isogeny.EisensteinConverseCondition.two_lt`: the prime `p` is odd.
* `TauCeti.Isogeny.EisensteinConverseCondition.hasGoodReductionAt_codomain`: `E'` has good
  reduction at `p` too.
* `TauCeti.Isogeny.EisensteinConverseCondition.dual`: the dual isogeny satisfies the condition.
* `TauCeti.Isogeny.not_eisensteinConverseCondition_of_pointMap_eq_zero` and
  `TauCeti.Isogeny.not_eisensteinConverseCondition_dual_of_pointMap_eq_zero`: an isogeny whose
  kernel has a nonzero rational point, and its dual, fail the condition.
* `TauCeti.Isogeny.DiagramIso.eisensteinConverseCondition` and
  `TauCeti.Isogeny.DiagramIso.eisensteinConverseCondition_iff`: isomorphic rational isogeny
  diagrams satisfy the condition equivalently, preserving the kernel and quotient characters
  (`TauCeti.Isogeny.DiagramIso.kernelCharacter_eq`,
  `TauCeti.Isogeny.DiagramIso.quotientCharacter_eq`). The companion equalities
  `TauCeti.Isogeny.DiagramIso.eisensteinConverseCondition_refl` and
  `TauCeti.Isogeny.DiagramIso.eisensteinConverseCondition_trans` hold by proof irrelevance.

## References

* F. Castella, G. Grossi, J. Lee and C. Skinner, *On the anticyclotomic Iwasawa theory of rational
  elliptic curves at Eisenstein primes*, Invent. Math. 227 (2022), 517–580, Introduction and
  Theorem 5.2.1.
-/

public section

open WeierstrassCurve

namespace TauCeti.Isogeny

variable {E E' : WeierstrassCurve ℚ} [E.IsElliptic] [E'.IsElliptic]

/-- **The Eisenstein converse condition** for an elliptic curve `E` over `ℚ`, a prime `p` and an
isogeny `ι : E → E'` over `ℚ`: `E` has good reduction at `p`, `ι` has degree `p`, and the kernel
and quotient characters of the base change of `ι` to `ℚ_p`, which are the restrictions of the
kernel character `φ` and the quotient character `ψ = ω φ⁻¹` of `ι` to a decomposition group at `p`
(`TauCeti.Isogeny.kernelCharacter_baseChange`), are both nontrivial. The last condition says that
`φ|G_(ℚ_p)` is neither `1` nor `ω`. -/
structure EisensteinConverseCondition (ι : Isogeny E.toAffine E'.toAffine) (p : Nat.Primes) :
    Prop where
  /-- `E` has good reduction at `p`. -/
  hasGoodReductionAt : E.HasGoodReductionAt p
  /-- `ι` has degree `p`. -/
  degree_eq : ι.degree = p
  /-- The restriction of the kernel character to a decomposition group at `p` is nontrivial. -/
  kernelCharacter_baseChange_ne_one :
    (ι.baseChange ℚ_[p]).kernelCharacter (ι.degree_baseChange.trans degree_eq)
      (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit ≠ 1
  /-- The restriction of the quotient character to a decomposition group at `p` is nontrivial;
  equivalently, the restriction of the kernel character is not the cyclotomic character. -/
  quotientCharacter_baseChange_ne_one :
    (ι.baseChange ℚ_[p]).quotientCharacter (ι.degree_baseChange.trans degree_eq)
      (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit ≠ 1

variable {ι : Isogeny E.toAffine E'.toAffine} {p : Nat.Primes}

namespace EisensteinConverseCondition

/-- **The Eisenstein converse condition from the global kernel character**: if `E` has good
reduction at `p`, `ι` has degree `p`, and the restriction of the kernel character `φ` of `ι` to the
decomposition group at `p` along some embedding `τ : ℚˢ → ℚ_pˢ` is neither `1` nor the mod-`p`
cyclotomic character `ω` of `ℚ_p`, that is, `φ(σ) ≠ 1` and `φ(σ') ≠ ω(σ')` for some
`σ, σ' ∈ G_(ℚ_p)`, then `(E, p, ι)` satisfies the Eisenstein converse condition. -/
theorem of_exists_kernelCharacter_ne (hgood : E.HasGoodReductionAt p) (hdeg : ι.degree = p)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    (hμ : Nat.card (rootsOfUnity p (SeparableClosure ℚ_[p])) = p)
    (h₁ : ∃ σ : AbsoluteGaloisGroup ℚ_[p],
      ι.kernelCharacter hdeg (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit
          (absoluteGaloisGroupMap τ σ) ≠ 1)
    (hω : ∃ σ : AbsoluteGaloisGroup ℚ_[p],
      ι.kernelCharacter hdeg (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit
          (absoluteGaloisGroupMap τ σ) ≠
        modularCyclotomicCharacter (SeparableClosure ℚ_[p]) hμ σ.toRingEquiv) :
    ι.EisensteinConverseCondition p where
  hasGoodReductionAt := hgood
  degree_eq := hdeg
  kernelCharacter_baseChange_ne_one h := by
    obtain ⟨σ, hσ⟩ := h₁
    refine hσ ?_
    rw [← kernelCharacter_baseChange _ hdeg _ τ (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit, h,
      one_apply]
  quotientCharacter_baseChange_ne_one h := by
    obtain ⟨σ, hσ⟩ := hω
    refine hσ ?_
    rw [← kernelCharacter_baseChange _ hdeg _ τ (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit,
      ← quotientCharacter_eq_one_iff_kernelCharacter_eq_modularCyclotomicCharacter _ _ _ hμ, h,
      one_apply]

variable (h : ι.EisensteinConverseCondition p)
include h

/-- **The restriction of the kernel character to a decomposition group at `p` is nontrivial**:
along every embedding `τ : ℚˢ → ℚ_pˢ`, some `σ ∈ G_(ℚ_p)` has `φ(σ) ≠ 1`. -/
theorem exists_kernelCharacter_ne_one (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p]) :
    ∃ σ : AbsoluteGaloisGroup ℚ_[p],
      ι.kernelCharacter h.degree_eq (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit
          (absoluteGaloisGroupMap τ σ) ≠ 1 := by
  by_contra! h₁
  refine h.kernelCharacter_baseChange_ne_one <| MonoidHom.ext fun σ ↦ ?_
  rw [kernelCharacter_baseChange _ h.degree_eq (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit τ, h₁ σ,
    one_apply]

/-- **The restriction of the kernel character to a decomposition group at `p` is not the
cyclotomic character**: along every embedding `τ : ℚˢ → ℚ_pˢ`, some `σ ∈ G_(ℚ_p)` has
`φ(σ) ≠ ω(σ)`, with `ω` the mod-`p` cyclotomic character of `ℚ_p`. -/
theorem exists_kernelCharacter_ne_modularCyclotomicCharacter
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    (hμ : Nat.card (rootsOfUnity p (SeparableClosure ℚ_[p])) = p) :
    ∃ σ : AbsoluteGaloisGroup ℚ_[p],
      ι.kernelCharacter h.degree_eq (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit
          (absoluteGaloisGroupMap τ σ) ≠
        modularCyclotomicCharacter (SeparableClosure ℚ_[p]) hμ σ.toRingEquiv := by
  by_contra! hω
  refine h.quotientCharacter_baseChange_ne_one <| MonoidHom.ext fun σ ↦ ?_
  rw [one_apply,
    quotientCharacter_eq_one_iff_kernelCharacter_eq_modularCyclotomicCharacter _ _ _ hμ,
    kernelCharacter_baseChange _ h.degree_eq (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit τ]
  exact hω σ

/-- **The prime of an Eisenstein converse condition is odd**: for `p = 2` the group `(ℤ/2)ˣ` is
trivial, so every character, in particular the kernel character, is trivial. -/
theorem two_lt : 2 < (p : ℕ) := by
  refine lt_of_le_of_ne p.prop.two_le fun h₂ ↦ h.kernelCharacter_baseChange_ne_one ?_
  have key {n : ℕ} (hn : 2 = n) (u : (ZMod n)ˣ) : u = 1 := by
    subst hn
    exact Subsingleton.elim _ _
  exact MonoidHom.ext fun σ ↦ key h₂ _

/-- **The codomain also has good reduction at `p`**, since isogenous curves over `ℚ` have good
reduction at the same primes. -/
theorem hasGoodReductionAt_codomain : E'.HasGoodReductionAt p :=
  ι.hasGoodReductionAt_iff.1 h.hasGoodReductionAt

/-- **The dual isogeny satisfies the Eisenstein converse condition**: its kernel and quotient
characters are the quotient and kernel characters of `ι`, so its kernel character restricted to a
decomposition group at `p` is again neither `1` nor `ω`. -/
theorem dual : ι.dual.EisensteinConverseCondition p where
  hasGoodReductionAt := h.hasGoodReductionAt_codomain
  degree_eq := ι.degree_dual.trans h.degree_eq
  kernelCharacter_baseChange_ne_one := by
    rw [kernelCharacter_baseChange_dual _ h.degree_eq]
    exact h.quotientCharacter_baseChange_ne_one
  quotientCharacter_baseChange_ne_one := by
    rw [quotientCharacter_baseChange_dual _ h.degree_eq]
    exact h.kernelCharacter_baseChange_ne_one

end EisensteinConverseCondition

/-- The restriction of the kernel character of `ι` to a decomposition group at `p` is trivial when
the kernel of `ι` contains a nonzero rational point. -/
private theorem kernelCharacter_baseChange_eq_one_of_pointMap_eq_zero (hdeg : ι.degree = p)
    {P : E.toAffine.Point} (hP0 : P ≠ 0) (hP : (Hom.ofIsogeny ι).pointMap P = 0) :
    (ι.baseChange ℚ_[p]).kernelCharacter (ι.degree_baseChange.trans hdeg)
      (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit = 1 := by
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p] := IsSepClosed.lift
  refine MonoidHom.ext fun σ ↦ ?_
  rw [kernelCharacter_baseChange _ hdeg (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit τ,
    (ι.kernelCharacter_eq_one_iff_exists_pointMap_eq_zero hdeg _).2 ⟨P, hP0, hP⟩, one_apply,
    one_apply]

/-- **A rational point in the kernel rules out the Eisenstein converse condition**: if the kernel of
`ι` contains a nonzero point of `E(ℚ)`, then the kernel character of `ι` is trivial, and so is its
restriction to a decomposition group at `p`. -/
theorem not_eisensteinConverseCondition_of_pointMap_eq_zero {P : E.toAffine.Point} (hP0 : P ≠ 0)
    (hP : (Hom.ofIsogeny ι).pointMap P = 0) : ¬ ι.EisensteinConverseCondition p := fun h ↦
  h.kernelCharacter_baseChange_ne_one
    (kernelCharacter_baseChange_eq_one_of_pointMap_eq_zero h.degree_eq hP0 hP)

/-- **The dual of an isogeny with a rational kernel point fails the Eisenstein converse
condition**: if the kernel of `ι` contains a nonzero point of `E(ℚ)`, the kernel character of the
dual isogeny `ι̂` is the cyclotomic character, so its quotient character is trivial, also after
restriction to a decomposition group at `p`. -/
theorem not_eisensteinConverseCondition_dual_of_pointMap_eq_zero {P : E.toAffine.Point}
    (hP0 : P ≠ 0) (hP : (Hom.ofIsogeny ι).pointMap P = 0) :
    ¬ ι.dual.EisensteinConverseCondition p := fun h ↦ by
  have hdeg : ι.degree = p := ι.degree_dual.symm.trans h.degree_eq
  refine h.quotientCharacter_baseChange_ne_one ?_
  rw [quotientCharacter_baseChange_dual _ hdeg]
  exact kernelCharacter_baseChange_eq_one_of_pointMap_eq_zero hdeg hP0 hP

/-! ### Transport along isomorphisms of rational isogeny diagrams -/

namespace DiagramIso

variable {E₁ E₂ E₁' E₂' E₁'' E₂'' : WeierstrassCurve ℚ}
  [E₁.IsElliptic] [E₂.IsElliptic] [E₁'.IsElliptic] [E₂'.IsElliptic]
  {ι₁ : Isogeny E₁.toAffine E₂.toAffine} {ι₂ : Isogeny E₁'.toAffine E₂'.toAffine}

/-- **Transport of the Eisenstein converse condition along an isomorphism of rational isogeny
diagrams**: a diagram isomorphism `e : ι₁ ≅ ι₂` over `ℚ` preserves good reduction at `p`, the
degree of the isogeny, and the local kernel and quotient characters
(`TauCeti.Isogeny.DiagramIso.kernelCharacter_eq`,
`TauCeti.Isogeny.DiagramIso.quotientCharacter_eq`). -/
theorem eisensteinConverseCondition (e : DiagramIso ι₁ ι₂)
    (h : ι₁.EisensteinConverseCondition p) : ι₂.EisensteinConverseCondition p where
  hasGoodReductionAt := e.domIsogeny.hasGoodReductionAt_iff.1 h.hasGoodReductionAt
  degree_eq := e.degree_eq.symm.trans h.degree_eq
  kernelCharacter_baseChange_ne_one := by
    rw [(e.baseChange ℚ_[p]).kernelCharacter_eq (ι₁.degree_baseChange.trans h.degree_eq)
      (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit]
    exact h.kernelCharacter_baseChange_ne_one
  quotientCharacter_baseChange_ne_one := by
    rw [(e.baseChange ℚ_[p]).quotientCharacter_eq (ι₁.degree_baseChange.trans h.degree_eq)
      (Nat.cast_ne_zero.2 p.prop.ne_zero).isUnit]
    exact h.quotientCharacter_baseChange_ne_one

/-- **An isomorphism of rational isogeny diagrams preserves the Eisenstein converse condition.** -/
theorem eisensteinConverseCondition_iff (e : DiagramIso ι₁ ι₂) :
    ι₁.EisensteinConverseCondition p ↔ ι₂.EisensteinConverseCondition p :=
  ⟨e.eisensteinConverseCondition, e.symm.eisensteinConverseCondition⟩

/-- **Transport along the identity isogeny diagram is the identity** on the proposition
`EisensteinConverseCondition`: this holds by proof irrelevance; for the substantive functoriality
on torsion kernels, see `TauCeti.Isogeny.DiagramIso.kerTorsionCoeffEquiv_refl`. -/
theorem eisensteinConverseCondition_refl :
    (DiagramIso.refl ι₁).eisensteinConverseCondition (p := p) = _root_.id :=
  (rfl)

/-- **Transport along a composite of diagram isomorphisms equals successive transport** on the
proposition `EisensteinConverseCondition`: this holds by proof irrelevance; for the substantive
functoriality on torsion kernels, see `TauCeti.Isogeny.DiagramIso.kerTorsionCoeffEquiv_trans`. -/
theorem eisensteinConverseCondition_trans [E₁''.IsElliptic] [E₂''.IsElliptic]
    {ι₃ : Isogeny E₁''.toAffine E₂''.toAffine}
    (e₁ : DiagramIso ι₁ ι₂) (e₂ : DiagramIso ι₂ ι₃) :
    (e₁.trans e₂).eisensteinConverseCondition (p := p) =
      e₂.eisensteinConverseCondition ∘ e₁.eisensteinConverseCondition :=
  (rfl)

end DiagramIso

end TauCeti.Isogeny
