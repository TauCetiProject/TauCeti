/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Rationals
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units

/-!
# Continuous characters of `ℚ_pˣ`

Every `x ∈ ℚ_pˣ` is uniquely `x = p ^ v(x) u` with `u ∈ ℤ_pˣ`, with unit part
`u = x |x| : ℚ_pˣ → ℤ_pˣ` (`TauCeti.padicUnitPart p`, defined in
`TauCeti.NumberTheory.Padics.UnitsDecomposition.Rationals`) and inclusion
`TauCeti.padicIntUnitsInclusion p : ℤ_pˣ → ℚ_pˣ` (defined in
`TauCeti.NumberTheory.LocalField.Padic`).

Consequently a continuous character `δ : ℚ_pˣ → G` with values in a commutative topological group
`G` is determined by `δ(p)` and by its restriction to `ℤ_pˣ`, and every such pair occurs:

```text
δ = μ_{δ(p)} · (δ|_{ℤ_pˣ} ∘ x|x|),     (ℚ_pˣ →ₜ* G) ≃* G × (ℤ_pˣ →ₜ* G),
```

where `μ_a` is the unramified character `x ↦ a ^ v(x)` (`TauCeti.unramifiedCharacter`). This is
Colmez's description of the character group `T̂(Λ)` of `ℚ_pˣ` with values in the units `G = Λˣ` of
a commutative topological ring `Λ`, where the second factor is the weight space
`TauCeti.WeightSpace p Λ`. Commutativity of `G` guarantees closure under pointwise products for
all characters; for an arbitrary target group, the pointwise product of two unramified characters
`μ_a` and `μ_b` is a homomorphism if and only if `a` and `b` commute
(`TauCeti.exists_monoidHom_mul_unramifiedCharacter_iff`).

## Main definitions

* `TauCeti.PadicUnitsCharacter p Λ`: the type `ℚ_[p]ˣ →ₜ* Λˣ` of continuous `Λ`-valued characters.
* `TauCeti.padicUnitsCharacterEquiv p G`: the splitting
  `(ℚ_[p]ˣ →ₜ* G) ≃* G × (ℤ_[p]ˣ →ₜ* G)`, `δ ↦ (δ(p), δ|_{ℤ_[p]ˣ})`.
* `TauCeti.padicAlgebraMapCharacter p R h`: the character `x ↦ algebraMap ℚ_[p] R x` into a
  topological `ℚ_[p]`-algebra `R` with continuous structure map.

## Main results

* `ContinuousMonoidHom.eq_unramifiedCharacter_mul_comp_padicUnitPart`:
  `δ = μ_{δ(p)} · (δ|_{ℤ_pˣ} ∘ x|x|)`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  Introduction §1.
* P. Colmez, *Représentations triangulines de dimension 2*, Astérisque 319 (2008), §0.1.
-/

public section

noncomputable section

namespace ContinuousMonoidHom

open TauCeti

variable {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G] [TopologicalSpace G] [ContinuousMul G]

/-- **Decomposition of a character of `ℚ_pˣ`.** A continuous character `δ` of `ℚ_pˣ` is the
product of the unramified character of `δ(p)` and its restriction to `ℤ_pˣ` composed with
`x|x|`: `δ(x) = δ(p) ^ v(x) · δ(x |x|)`. -/
theorem eq_unramifiedCharacter_mul_comp_padicUnitPart (δ : ℚ_[p]ˣ →ₜ* G) :
    δ = unramifiedCharacter ℚ_[p] (δ (padicPrimeUnit p)) *
      (δ.comp (padicIntUnitsInclusion p)).comp (padicUnitPart p) := by
  refine ContinuousMonoidHom.toMonoidHom_injective <| padicUnits_hom_ext ?_ fun u ↦ ?_
  · simp
  · simp

end ContinuousMonoidHom

namespace TauCeti

section CharacterGroup

variable (p : ℕ) [Fact p.Prime]

/-- The type `T̂(Λ)` of continuous characters `ℚ_[p]ˣ →ₜ* Λˣ` with values in a topological monoid
`Λ`. When `Λ` is commutative with continuous multiplication, Mathlib's `ContinuousMonoidHom`
instance makes `PadicUnitsCharacter p Λ` a commutative group under pointwise multiplication. -/
abbrev PadicUnitsCharacter (Λ : Type*) [Monoid Λ] [TopologicalSpace Λ] : Type _ :=
  ℚ_[p]ˣ →ₜ* Λˣ

/-- The canonical character `x ↦ algebraMap ℚ_[p] R x` into a topological `ℚ_[p]`-algebra `R`
whose structure map is continuous. -/
def padicAlgebraMapCharacter (R : Type*) [Semiring R] [TopologicalSpace R] [Algebra ℚ_[p] R]
    (h : Continuous (algebraMap ℚ_[p] R)) : PadicUnitsCharacter p R :=
  ContinuousMonoidHom.unitsMap ⟨(algebraMap ℚ_[p] R).toMonoidHom, h⟩

/-- The underlying value of `padicAlgebraMapCharacter p R h x` is `algebraMap ℚ_[p] R x`. -/
@[simp]
theorem coe_padicAlgebraMapCharacter_apply {R : Type*} [Semiring R] [TopologicalSpace R]
    [Algebra ℚ_[p] R] (h : Continuous (algebraMap ℚ_[p] R)) (x : ℚ_[p]ˣ) :
    (padicAlgebraMapCharacter p R h x : R) = algebraMap ℚ_[p] R (x : ℚ_[p]) :=
  ContinuousMonoidHom.coe_unitsMap_apply _ x

/-- `padicAlgebraMapCharacter p R h` sends `p` to `(p : R)`. -/
theorem coe_padicAlgebraMapCharacter_padicPrimeUnit {R : Type*} [Semiring R] [TopologicalSpace R]
    [Algebra ℚ_[p] R] (h : Continuous (algebraMap ℚ_[p] R)) :
    (padicAlgebraMapCharacter p R h (padicPrimeUnit p) : R) = (p : R) := by
  rw [coe_padicAlgebraMapCharacter_apply]
  simp

end CharacterGroup

variable {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G] [TopologicalSpace G] [ContinuousMul G]

variable (p G) in
/-- **Colmez's description of the characters of `ℚ_pˣ`.** A continuous character of `ℚ_pˣ` with
values in a commutative topological group `G` is the same as a pair of an element `δ(p) ∈ G` and a
continuous character `δ|_{ℤ_pˣ}` of `ℤ_pˣ`; the inverse sends `(a, κ)` to `μ_a · (κ ∘ x|x|)`. For
`G = Λˣ` the second factor is the weight space `TauCeti.WeightSpace p Λ`. -/
def padicUnitsCharacterEquiv : (ℚ_[p]ˣ →ₜ* G) ≃* G × (ℤ_[p]ˣ →ₜ* G) where
  toFun δ := (δ (padicPrimeUnit p), δ.comp (padicIntUnitsInclusion p))
  invFun aκ := unramifiedCharacter ℚ_[p] aκ.1 * aκ.2.comp (padicUnitPart p)
  left_inv δ := δ.eq_unramifiedCharacter_mul_comp_padicUnitPart.symm
  right_inv aκ := by
    refine Prod.ext (by simp) (ContinuousMonoidHom.ext fun u ↦ ?_)
    simp
  map_mul' δ δ' := Prod.ext rfl (ContinuousMonoidHom.ext fun _ ↦ rfl)

/-- The first component of `TauCeti.padicUnitsCharacterEquiv` is the value at `p`. -/
@[simp]
theorem padicUnitsCharacterEquiv_apply_fst (δ : ℚ_[p]ˣ →ₜ* G) :
    (padicUnitsCharacterEquiv p G δ).1 = δ (padicPrimeUnit p) :=
  (rfl)

/-- The second component of `TauCeti.padicUnitsCharacterEquiv` is the restriction to `ℤ_pˣ`. -/
@[simp]
theorem padicUnitsCharacterEquiv_apply_snd (δ : ℚ_[p]ˣ →ₜ* G) :
    (padicUnitsCharacterEquiv p G δ).2 = δ.comp (padicIntUnitsInclusion p) :=
  (rfl)

/-- The inverse of `TauCeti.padicUnitsCharacterEquiv` sends `(a, κ)` to `μ_a · (κ ∘ x|x|)`. -/
@[simp]
theorem padicUnitsCharacterEquiv_symm_apply (aκ : G × (ℤ_[p]ˣ →ₜ* G)) :
    (padicUnitsCharacterEquiv p G).symm aκ =
      unramifiedCharacter ℚ_[p] aκ.1 * aκ.2.comp (padicUnitPart p) :=
  (rfl)

end TauCeti
