/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.Module.Submodule.Union

/-!
# Characters, cocharacters, and their pairing for the diagonalizable group

`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic` computes the functor of points of the
diagonalizable group `D(M) = Spec R[M]`, and
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality` records its contravariant
functoriality `DiagonalizableGroup.pointsMap`. This file uses that functoriality to build the
**character lattice `X*(D(M))`, the cocharacter lattice `X_*(D(M))`, and their pairing**
into the endomorphism lattice of the multiplicative group, all realized on the functor of points.

Throughout, the multiplicative group is `𝔾ₘ = D(Multiplicative ℤ)` in its group-algebra
presentation, so its `A`-points are the units `Aˣ` (its character group `Multiplicative ℤ →* Aˣ`
being determined by the value on the generator, `Mathlib`'s `MonoidHom.apply_mint`). Its
Laurent-polynomial points-to-units equivalence is `TauCeti.laurentEvalEquiv` from
`TauCeti.Algebra.Polynomial.Laurent.Basic`, matched to this presentation by
`TauCeti.DiagonalizableGroup.charOfPoint_ofAdd_one`.

* A **character** of `D(M)` is an element `m : M`, giving the homomorphism of group functors
  `D(M) → 𝔾ₘ` whose action on points is evaluation of a character `χ : M →* Aˣ` at `m`.
* A **cocharacter** of `D(M)` is a homomorphism `ψ : M →* Multiplicative ℤ`, giving the
  homomorphism of group functors `𝔾ₘ → D(M)`; on points it sends a unit `u` to the character
  `m ↦ u ^ (ψ m).toAdd`.
* The **`n`-th power endomorphism** `powEnd n` of `𝔾ₘ` acts as `u ↦ u ^ n` on points; power
  endomorphisms compose by multiplication of exponents (`powEnd_comp`, `powEnd_one`), which
  is the ring `End(𝔾ₘ) ≅ ℤ` on the level of power maps.
* The **pairing** `⟨m, ψ⟩ = (ψ m).toAdd : ℤ` is realized as the composite endomorphism
  `character m ∘ cocharacter ψ = powEnd ⟨m, ψ⟩` of `𝔾ₘ` (`charPoints_comp_cocharPoints`). For
  `M = Multiplicative ℤ`, so `X*(𝔾ₘ) = X_*(𝔾ₘ) = ℤ`, the pairing is multiplication
  (`pairing_ofAdd`): the rank-`1` root datum input.

## Main declarations

* `TauCeti.DiagonalizableGroup.charPoints`: the character of `D(M)` at `m : M`, on points.
* `TauCeti.DiagonalizableGroup.cocharPoints`: the cocharacter of `D(M)` at `ψ`, on points.
* `TauCeti.DiagonalizableGroup.powEnd`: the `n`-th power endomorphism of `𝔾ₘ`, on points.
* `TauCeti.DiagonalizableGroup.pairing`: the character–cocharacter pairing `⟨m, ψ⟩ : ℤ`.
* `TauCeti.DiagonalizableGroup.exists_forall_pairing_ne_zero`: finitely many characters, each of
  which pairs to a nonzero integer with some cocharacter, do so with one common cocharacter.
* `TauCeti.DiagonalizableGroup.exists_pairing_ne_of_ne`: if only the trivial character is trivial on
  all cocharacters, then any two distinct characters are separated by some cocharacter.
* `TauCeti.DiagonalizableGroup.exists_injOn_of_finite`: if any two distinct members of a finite set
  of characters are separated by some cocharacter, then one cocharacter separates all of them.
* `TauCeti.DiagonalizableGroup.exists_forall_comp_eq_and_pairing_eq`: averaging a cocharacter `ψ`
  over a group `W` of automorphisms of `M` gives a `W`-invariant cocharacter, whose pairing with a
  `W`-invariant character `x` is `|W| ⟨x, ψ⟩`.
* `TauCeti.DiagonalizableGroup.charPoints_comp_cocharPoints`: the pairing is realized as the
  composite endomorphism `character m ∘ cocharacter ψ = powEnd ⟨m, ψ⟩`.
* `LinearMap.coweightCocharacter`: the cocharacter `m ↦ B m y` of `D(M)` given by an element `y : N`
  and a bilinear map `B : M × N → ℤ`, for instance by a coweight of a root datum.

## See also

* `TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality`: contravariant points
  functoriality `DiagonalizableGroup.pointsMap`.
* `Mathlib.Data.Int.Cast.Lemmas`: the one-generator universal property `zpowersHom` and
  `MonoidHom.apply_mint`.
-/

public section

open WithConv

namespace TauCeti

universe u v w

namespace DiagonalizableGroup

variable {R : Type u} {A : Type v} {M : Type w}
variable [CommSemiring R] [CommSemiring A] [Algebra R A] [CommGroup M]

/-- Composing the generator-`Multiplicative.ofAdd b` power homomorphism after the
generator-`Multiplicative.ofAdd a` one multiplies exponents. -/
private theorem zpowersHom_ofAdd_comp (a b : ℤ) :
    (zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd b)).comp
        (zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd a)) =
      zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd (a * b)) := by
  apply MonoidHom.ext_mint
  simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rw [← ofAdd_zsmul, smul_eq_mul]

/-! ### Characters -/

/-- **The character of `D(M)` attached to an element `m : M`, on points.** As a homomorphism of
group functors `D(M) → 𝔾ₘ`, it is induced (contravariantly) by the generator homomorphism
`zpowersHom M m : Multiplicative ℤ →* M`, `Multiplicative.ofAdd 1 ↦ m`. -/
noncomputable def charPoints (m : M) :
    WithConv (MonoidAlgebra R M →ₐ[R] A) →*
      WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) :=
  pointsMap (zpowersHom M m)

/-- **A character acts on points by evaluation.** Reading the resulting `𝔾ₘ`-point on the
generator gives the value of the original character `χ : M →* Aˣ` at `m`. -/
theorem pointsMulEquiv_charPoints (m : M) (f : WithConv (MonoidAlgebra R M →ₐ[R] A)) :
    pointsMulEquiv (charPoints (R := R) (A := A) m f) (Multiplicative.ofAdd 1) =
      pointsMulEquiv f m := by
  rw [charPoints, pointsMulEquiv_pointsMap, MonoidHom.comp_apply, zpowersHom_apply,
    toAdd_ofAdd, zpow_one]

/-! ### Cocharacters -/

/-- **The cocharacter of `D(M)` attached to a homomorphism `ψ : M →* Multiplicative ℤ`, on
points.** As a homomorphism of group functors `𝔾ₘ → D(M)`, it is induced (contravariantly) by
`ψ`. -/
noncomputable def cocharPoints (ψ : M →* Multiplicative ℤ) :
    WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) →*
      WithConv (MonoidAlgebra R M →ₐ[R] A) :=
  pointsMap ψ

/-- **A cocharacter acts on points by a power character.** The `𝔾ₘ`-point with generator value
`u` is sent to the character `m ↦ u ^ (ψ m).toAdd`. -/
theorem pointsMulEquiv_cocharPoints (ψ : M →* Multiplicative ℤ)
    (f : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) (m : M) :
    pointsMulEquiv (cocharPoints (R := R) (A := A) ψ f) m =
      pointsMulEquiv f (Multiplicative.ofAdd 1) ^ (ψ m).toAdd := by
  rw [cocharPoints, pointsMulEquiv_pointsMap, MonoidHom.comp_apply, MonoidHom.apply_mint]

/-- Restricting a cocharacter `ψ` along a homomorphism `w` of character groups gives `ψ ∘ w`. -/
theorem pointsMap_cocharPoints {M' : Type*} [CommGroup M'] (w : M' →* M)
    (ψ : M →* Multiplicative ℤ) (f : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
    pointsMap w (cocharPoints ψ f) = cocharPoints (ψ.comp w) f := by
  rw [cocharPoints, cocharPoints, pointsMap_comp, MonoidHom.comp_apply]

/-! ### Power endomorphisms of `𝔾ₘ` -/

/-- **Extensionality for `𝔾ₘ = D(Multiplicative ℤ)` points.** Two points are equal once they read
off the same unit on the group-algebra generator `Multiplicative.ofAdd 1`: a character of
`Multiplicative ℤ` is determined by its value at the generator (`MonoidHom.ext_mint`), and points
are equivalent to characters. -/
@[ext]
theorem pointsMulEquiv_ext {f g : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)}
    (h : pointsMulEquiv f (Multiplicative.ofAdd (1 : ℤ)) =
        pointsMulEquiv g (Multiplicative.ofAdd (1 : ℤ))) :
    f = g :=
  (pointsMulEquiv (R := R) (A := A) (G := Multiplicative ℤ)).injective (MonoidHom.ext_mint h)

/-- **The `n`-th power endomorphism of `𝔾ₘ`, on points.** Because `𝔾ₘ = D(Multiplicative ℤ)`,
this is exactly the character of `𝔾ₘ` at the generator power `Multiplicative.ofAdd n`
(`charPoints (Multiplicative.ofAdd n)`, recorded by `powEnd_eq_charPoints`); on points it acts as
`u ↦ u ^ n`. -/
noncomputable def powEnd (n : ℤ) :
    WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) →*
      WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) :=
  charPoints (Multiplicative.ofAdd n)

/-- The `n`-th power endomorphism of `𝔾ₘ` is the character of `𝔾ₘ` at `Multiplicative.ofAdd n`. -/
theorem powEnd_eq_charPoints (n : ℤ) :
    powEnd (R := R) (A := A) n = charPoints (Multiplicative.ofAdd n) := by
  rw [powEnd]

/-- **The power endomorphism acts as `u ↦ u ^ n` on points.** -/
theorem pointsMulEquiv_powEnd (n : ℤ)
    (f : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
    pointsMulEquiv (powEnd (R := R) (A := A) n f) (Multiplicative.ofAdd 1) =
      pointsMulEquiv f (Multiplicative.ofAdd 1) ^ n := by
  rw [powEnd_eq_charPoints, pointsMulEquiv_charPoints, MonoidHom.apply_mint, toAdd_ofAdd]

/-- The first power endomorphism is the identity. -/
@[simp]
theorem powEnd_one : powEnd (R := R) (A := A) 1 = MonoidHom.id _ := by
  unfold powEnd charPoints
  rw [show zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) = MonoidHom.id _ from
    MonoidHom.ext_mint (by simp), pointsMap_id]

/-- **Power endomorphisms compose by multiplying exponents:** `powEnd a ∘ powEnd b = powEnd (a*b)`.
This is the multiplication of the endomorphism ring `End(𝔾ₘ) ≅ ℤ` on power maps. -/
theorem powEnd_comp (a b : ℤ) :
    (powEnd (R := R) (A := A) a).comp (powEnd b) = powEnd (a * b) := by
  unfold powEnd charPoints
  rw [← pointsMap_comp, zpowersHom_ofAdd_comp]

/-! ### The character–cocharacter pairing -/

/-- **The character–cocharacter pairing `⟨m, ψ⟩ : ℤ`** of a character `m : M` of `D(M)` with a
cocharacter `ψ : M →* Multiplicative ℤ`. -/
def pairing (m : M) (ψ : M →* Multiplicative ℤ) : ℤ :=
  (ψ m).toAdd

/-- The pairing `⟨m, ψ⟩` is the integer `(ψ m).toAdd`. -/
theorem pairing_def (m : M) (ψ : M →* Multiplicative ℤ) : pairing m ψ = (ψ m).toAdd := by
  rw [pairing]

/-- The pairing is additive in the character: `⟨m * m', ψ⟩ = ⟨m, ψ⟩ + ⟨m', ψ⟩`. -/
@[simp]
theorem pairing_mul_left (m m' : M) (ψ : M →* Multiplicative ℤ) :
    pairing (m * m') ψ = pairing m ψ + pairing m' ψ := by
  simp only [pairing_def, map_mul, toAdd_mul]

/-- The pairing vanishes on the identity character: `⟨1, ψ⟩ = 0`. -/
@[simp]
theorem pairing_one_left (ψ : M →* Multiplicative ℤ) : pairing (1 : M) ψ = 0 := by
  simp only [pairing_def, map_one, toAdd_one]

/-- The pairing is `ℤ`-linear in the character: `⟨m ^ n, ψ⟩ = n * ⟨m, ψ⟩`. -/
@[simp]
theorem pairing_zpow_left (m : M) (n : ℤ) (ψ : M →* Multiplicative ℤ) :
    pairing (m ^ n) ψ = n * pairing m ψ := by
  simp only [pairing_def, map_zpow, toAdd_zpow, smul_eq_mul]

/-- The pairing negates under inverting the character: `⟨m⁻¹, ψ⟩ = -⟨m, ψ⟩`. -/
@[simp]
theorem pairing_inv_left (m : M) (ψ : M →* Multiplicative ℤ) :
    pairing m⁻¹ ψ = -pairing m ψ := by
  simp only [pairing_def, map_inv, toAdd_inv]

/-- The pairing with a quotient of characters: `⟨m / m', ψ⟩ = ⟨m, ψ⟩ - ⟨m', ψ⟩`. -/
@[simp]
theorem pairing_div_left (m m' : M) (ψ : M →* Multiplicative ℤ) :
    pairing (m / m') ψ = pairing m ψ - pairing m' ψ := by
  simp only [pairing_def, map_div, toAdd_div]

/-- The pairing with a finite product of characters is the sum of the pairings:
`⟨∏ i ∈ s, x i, ψ⟩ = ∑ i ∈ s, ⟨x i, ψ⟩`. -/
@[simp]
theorem pairing_prod_left {ι : Type*} (s : Finset ι) (x : ι → M) (ψ : M →* Multiplicative ℤ) :
    pairing (∏ i ∈ s, x i) ψ = ∑ i ∈ s, pairing (x i) ψ := by
  simp only [pairing_def, map_prod, toAdd_prod]

/-- The pairing is additive in the cocharacter: `⟨m, ψ * ψ'⟩ = ⟨m, ψ⟩ + ⟨m, ψ'⟩`. -/
@[simp]
theorem pairing_mul_right (m : M) (ψ ψ' : M →* Multiplicative ℤ) :
    pairing m (ψ * ψ') = pairing m ψ + pairing m ψ' := by
  simp only [pairing_def, mul_apply, toAdd_mul]

/-- The pairing negates under inverting the cocharacter: `⟨m, ψ⁻¹⟩ = -⟨m, ψ⟩`. -/
@[simp]
theorem pairing_inv_right (m : M) (ψ : M →* Multiplicative ℤ) :
    pairing m ψ⁻¹ = -pairing m ψ := by
  simp only [pairing_def, inv_apply, toAdd_inv]

/-- The pairing is `ℤ`-linear in the cocharacter: `⟨m, ψ ^ n⟩ = n * ⟨m, ψ⟩`. -/
@[simp]
theorem pairing_zpow_right (m : M) (ψ : M →* Multiplicative ℤ) (n : ℤ) :
    pairing m (ψ ^ n) = n * pairing m ψ := by
  simp only [pairing_def, pow_apply, toAdd_zpow, smul_eq_mul]

/-- The pairing vanishes on the identity cocharacter: `⟨m, 1⟩ = 0`. -/
@[simp]
theorem pairing_one_right (m : M) : pairing m (1 : M →* Multiplicative ℤ) = 0 := by
  simp only [pairing_def, one_apply, toAdd_one]

/-- The pairing with a product of cocharacters: `⟨m, ∏ i ∈ s, ψ i⟩ = ∑ i ∈ s, ⟨m, ψ i⟩`. -/
@[simp]
theorem pairing_prod_right {ι : Type*} (m : M) (s : Finset ι) (ψ : ι → M →* Multiplicative ℤ) :
    pairing m (∏ i ∈ s, ψ i) = ∑ i ∈ s, pairing m (ψ i) := by
  simp [pairing_def, toAdd_prod]

/-- **Regular cocharacters exist**: if each character in a finite set pairs to a nonzero integer
with some cocharacter, then a single cocharacter pairs to a nonzero integer with all of them. -/
theorem exists_forall_pairing_ne_zero {s : Set M} (hs : s.Finite)
    (h : ∀ m ∈ s, ∃ ψ : M →* Multiplicative ℤ, pairing m ψ ≠ 0) :
    ∃ ψ : M →* Multiplicative ℤ, ∀ m ∈ s, pairing m ψ ≠ 0 := by
  let := hs.to_subtype
  let f (m : s) : Additive (M →* Multiplicative ℤ) →+ ℤ := {
    toFun ψ := pairing (m : M) ψ.toMul
    map_zero' := pairing_one_right (m : M)
    map_add' ψ φ := pairing_mul_right (m : M) ψ.toMul φ.toMul }
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.exists_forall_apply_ne_zero f fun m hm ↦ by
    obtain ⟨φ, hφ⟩ := h m m.property
    exact hφ (DFunLike.congr_fun hm (Additive.ofMul φ))
  exact ⟨ψ.toMul, fun m hm ↦ hψ ⟨m, hm⟩⟩

/-- If `1` is the only character of `D(M)` on which all cocharacters are trivial, as for a torus,
then any two distinct characters are separated by some cocharacter. -/
theorem exists_pairing_ne_of_ne
    (hM : ∀ x : M, (∀ ψ : M →* Multiplicative ℤ, pairing x ψ = 0) → x = 1) {x y : M}
    (hxy : x ≠ y) : ∃ ψ : M →* Multiplicative ℤ, pairing x ψ ≠ pairing y ψ := by
  by_contra! h
  exact hxy (div_eq_one.mp (hM _ fun ψ ↦ by rw [pairing_div_left, h, sub_self]))

/-- **Regular cocharacters separate finitely many characters.** Let `s` be a finite set of
characters of `D(M)`, and suppose that for any two distinct members of `s` some cocharacter takes
distinct values at them. Then one cocharacter takes distinct values at all members of `s`. If `D(M)`
is a torus, then this applies to every finite set. -/
theorem exists_injOn_of_finite {s : Set M} (hs : s.Finite)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ ψ : M →* Multiplicative ℤ, pairing x ψ ≠ pairing y ψ) :
    ∃ ψ : M →* Multiplicative ℤ, Set.InjOn ψ s := by
  obtain ⟨ψ, hψ⟩ := exists_forall_pairing_ne_zero
    (hs.offDiag.image fun p ↦ p.1 / p.2) fun x hx ↦ by
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := hx
      obtain ⟨hx, hy, hxy⟩ := Set.mem_offDiag.mp hp
      exact (h x hx y hy hxy).imp fun ψ hψ ↦ by rwa [pairing_div_left, sub_ne_zero]
  refine ⟨ψ, fun x hx y hy hxy ↦ ?_⟩
  by_contra hne
  refine hψ (x / y) ⟨(x, y), Set.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩ ?_
  rw [pairing_div_left, pairing_def, pairing_def, hxy, sub_self]

/-- **Averaging a cocharacter over a group of automorphisms.** Let the character `x` of `D(M)` be
fixed by a subgroup `W` of the automorphisms of `M`. For every cocharacter `ψ` of `D(M)` there is a
`W`-invariant cocharacter `ψ'` with `⟨x, ψ'⟩ = |W| ⟨x, ψ⟩`, namely the product of the translates of
`ψ` if `W` is finite. If `W` is infinite, then `Nat.card W = 0` and `ψ' = 1` has this property. -/
theorem exists_forall_comp_eq_and_pairing_eq (W : Subgroup (MulAut M)) {x : M}
    (hx : ∀ w ∈ W, w x = x) (ψ : M →* Multiplicative ℤ) :
    ∃ ψ' : M →* Multiplicative ℤ, (∀ w ∈ W, ψ'.comp w.toMonoidHom = ψ') ∧
      pairing x ψ' = Nat.card W * pairing x ψ := by
  cases finite_or_infinite W
  swap
  · exact ⟨1, fun _ _ ↦ MonoidHom.one_comp _, by simp⟩
  have := Fintype.ofFinite W
  refine ⟨∏ w : W, ψ.comp (w : MulAut M).toMonoidHom, fun w hw ↦ ?_, ?_⟩
  · refine MonoidHom.ext fun y ↦ ?_
    simp only [MonoidHom.comp_apply, _root_.prod_apply]
    exact Fintype.prod_equiv (Equiv.mulRight (⟨w, hw⟩ : W)) _ _ fun _ ↦ by simp
  · have h (w : W) : ψ ((w : MulAut M) x) = ψ x := congrArg ψ (hx w w.property)
    simp [pairing_def, _root_.prod_apply, h]

/-- **The pairing is realized as a power endomorphism of `𝔾ₘ`.** Composing the character `m`
after the cocharacter `ψ` is the `⟨m, ψ⟩`-power endomorphism of `𝔾ₘ`, so on points it is
`u ↦ u ^ ⟨m, ψ⟩`. This realizes the character–cocharacter pairing
`X*(D(M)) × X_*(D(M)) → End(𝔾ₘ)`, valued in the power endomorphisms (the ring `End(𝔾ₘ) ≅ ℤ`
on the level of power maps). -/
theorem charPoints_comp_cocharPoints (m : M) (ψ : M →* Multiplicative ℤ) :
    (charPoints (R := R) (A := A) m).comp (cocharPoints ψ) = powEnd (pairing m ψ) := by
  unfold charPoints cocharPoints powEnd pairing
  rw [← pointsMap_comp]
  congr 1
  apply MonoidHom.ext_mint
  simp

/-- The pairing evaluated through `charPoints_comp_cocharPoints`: on points, the composite of
the cocharacter `ψ` and the character `m` raises a unit to the `⟨m, ψ⟩` power. -/
theorem pointsMulEquiv_charPoints_cocharPoints (m : M) (ψ : M →* Multiplicative ℤ)
    (f : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
    pointsMulEquiv (charPoints (R := R) (A := A) m (cocharPoints ψ f))
        (Multiplicative.ofAdd 1) =
      pointsMulEquiv f (Multiplicative.ofAdd 1) ^ pairing m ψ := by
  have := DFunLike.congr_fun (charPoints_comp_cocharPoints (R := R) (A := A) m ψ) f
  rw [MonoidHom.comp_apply] at this
  rw [this, pointsMulEquiv_powEnd]

/-- **The value of a cocharacter at a unit.** The character `m` takes the value `u ^ ⟨m, ψ⟩` at the
image of the unit `u` under the cocharacter `ψ`. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side.
theorem pointsMulEquiv_cocharPoints_symm_zpowersHom (ψ : M →* Multiplicative ℤ) (u : Aˣ) (m : M) :
    pointsMulEquiv (cocharPoints (R := R) ψ
      ((pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u))) m = u ^ pairing m ψ := by
  rw [pointsMulEquiv_cocharPoints, MulEquiv.apply_symm_apply, zpowersHom_apply, toAdd_ofAdd,
    zpow_one, pairing_def]

/-- **The rank-`1` pairing is multiplication.** For `𝔾ₘ = D(Multiplicative ℤ)`, with character
lattice `X*(𝔾ₘ) = ℤ` (via `Multiplicative.ofAdd`) and cocharacter lattice `X_*(𝔾ₘ) = ℤ` (via
`ψ ↦ (ψ (Multiplicative.ofAdd 1)).toAdd`), the pairing is the product of the two integers. -/
theorem pairing_ofAdd (a : ℤ) (ψ : Multiplicative ℤ →* Multiplicative ℤ) :
    pairing (Multiplicative.ofAdd a) ψ = a * (ψ (Multiplicative.ofAdd 1)).toAdd := by
  rw [pairing, MonoidHom.apply_mint, toAdd_ofAdd, toAdd_zpow, smul_eq_mul]

end DiagonalizableGroup

end TauCeti

namespace LinearMap

open TauCeti

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] (B : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)

/-- The cocharacter `m ↦ B m y` of the diagonalizable group `D(M)` given by an element `y : N` and a
bilinear map `B : M × N → ℤ`. If `B` is the pairing of a root datum, then `y` is a coweight. -/
def coweightCocharacter (y : N) : Multiplicative M →* Multiplicative ℤ :=
  (B.flip y).toAddMonoidHom.toMultiplicative

/-- The cocharacter of `y` sends `m` to `B m y`. -/
@[simp]
theorem coweightCocharacter_apply (y : N) (m : Multiplicative M) :
    B.coweightCocharacter y m = .ofAdd (B m.toAdd y) := by
  simp [coweightCocharacter]

/-- The pairing of a character `m` with the cocharacter of `y` is `B m y`. -/
@[simp]
theorem pairing_coweightCocharacter (m : Multiplicative M) (y : N) :
    DiagonalizableGroup.pairing m (B.coweightCocharacter y) = B m.toAdd y := by
  rw [DiagonalizableGroup.pairing_def, coweightCocharacter_apply, toAdd_ofAdd]

/-- The cocharacter of `0` is trivial. -/
@[simp]
theorem coweightCocharacter_zero : B.coweightCocharacter 0 = 1 :=
  MonoidHom.ext fun m ↦ by simp

/-- The cocharacter of a sum is the product of the cocharacters. -/
@[simp]
theorem coweightCocharacter_add (y y' : N) :
    B.coweightCocharacter (y + y') = B.coweightCocharacter y * B.coweightCocharacter y' :=
  MonoidHom.ext fun m ↦ by simp

/-- The cocharacter of `-y` is the inverse of the cocharacter of `y`. -/
@[simp]
theorem coweightCocharacter_neg (y : N) :
    B.coweightCocharacter (-y) = (B.coweightCocharacter y)⁻¹ :=
  MonoidHom.ext fun m ↦ by simp

/-- The cocharacter of an integer multiple `n • y` is the `n`-th power of the cocharacter of `y`. -/
@[simp]
theorem coweightCocharacter_zsmul (n : ℤ) (y : N) :
    B.coweightCocharacter (n • y) = B.coweightCocharacter y ^ n :=
  MonoidHom.ext fun m ↦ by simp [← ofAdd_zsmul]

/-- Distinct elements of `N` give distinct cocharacters exactly when they are distinguished by their
values under `B`. -/
theorem coweightCocharacter_injective_iff :
    Function.Injective B.coweightCocharacter ↔ Function.Injective B.flip := by
  refine ⟨fun h y y' hy ↦ h (MonoidHom.ext fun m ↦ ?_),
    fun h y y' hy ↦ h (LinearMap.ext fun m ↦ ?_)⟩
  · rw [coweightCocharacter_apply, coweightCocharacter_apply, ← flip_apply, hy, flip_apply]
  · simpa using DFunLike.congr_fun hy (.ofAdd m)

end LinearMap
