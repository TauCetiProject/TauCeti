/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Integral pairings of two lattices and their cokernels

A *lattice pairing* is an integral bilinear map `u : Y × X → ℤ` between two `ℤ`-modules, with no
symmetry assumed and with `X` and `Y` allowed to differ. It is recorded curried, as
`Y →ₗ[ℤ] X →ₗ[ℤ] ℤ`, so the pairing *is* its adjoint `u♯ : Y → Hom(X, ℤ)`, `y ↦ (x ↦ u y x)`;
the transposed pairing is Mathlib's `LinearMap.flip`. The cokernel `Hom(X, ℤ) / u♯(Y)` of the
adjoint is `componentGroup u`. The pairing is *nondegenerate* when its adjoint is injective with
finite cokernel.

The motivating example is the monodromy pairing `X_{A^∨} × X_A → ℤ` between the toric character
lattices of a semistable abelian variety `A` and of its dual over a henselian discrete valuation
ring. It is nondegenerate, and Grothendieck identifies its cokernel with the geometric component
group of the Néron model of `A`. For a Tate curve with parameter of valuation `n` the pairing is
`rankOne n`, `(y, x) ↦ n y x` on `ℤ × ℤ`. This file computes the cokernel of `rankOne n` as
`ℤ / n`. Every class there is a *rank-one class* `rankOneClass n r`, the class of `x ↦ r x`, and
the class vanishes exactly when `n ∣ r`; the same holds for the transposed pairing.

The cokernel is functorial for adjoint pairs. If `a : Y → Y'` and `b : X' → X` satisfy
`u' (a y) x' = u y (b x')`, then precomposition with `b` carries `u♯(Y)` into `u'♯(Y')` and so
induces `componentGroupMap : componentGroup u → componentGroup u'`. Neither pairing need be
symmetric and `a`, `b` need not be isomorphisms, so this applies to maps of character lattices
that come with an adjoint but are not self-adjoint. For `rankOne n` and `rankOne (m * n)`,
multiplication by `m` is adjoint to the identity and induces multiplication by `m` from `ℤ / n`
to `ℤ / m n`.

The finite `ℚ / ℤ`-valued pairing between the cokernels of a nondegenerate lattice pairing and
of its transpose is constructed in `TauCeti.LinearAlgebra.LatticePairing.Discriminant`.

## Main declarations

* `TauCeti.LatticePairing X Y`: integral pairings `Y × X → ℤ`, curried.
* `TauCeti.LatticePairing.componentGroup`: the cokernel of the adjoint.
* `TauCeti.LatticePairing.IsNondegenerate`: injective adjoint with finite cokernel.
* `TauCeti.LatticePairing.natCard_smul_mem_range`: the order of the cokernel times any
  functional lies in the image of the adjoint.
* `TauCeti.LatticePairing.IsNondegenerate.of_injective`: an injective adjoint between lattices
  of the same finite rank has finite cokernel.
* `TauCeti.LatticePairing.componentGroupEquiv`: isomorphic pairings have isomorphic cokernels.
* `TauCeti.LatticePairing.range_le_comap_dualMap`: the dual of a map with an adjoint carries
  the image of one adjoint into the image of the other.
* `TauCeti.LatticePairing.componentGroupMap`: the induced map of cokernels, with its identity
  and composition laws `componentGroupMap_id` and `componentGroupMap_comp`; commuting
  endomorphisms induce commuting maps (`commute_componentGroupMap`), and isomorphisms of
  pairings intertwine them (`componentGroupEquiv_comp_componentGroupMap`).
* `TauCeti.LatticePairing.rankOne`: the pairing `(y, x) ↦ n y x` on `ℤ × ℤ`.
* `TauCeti.LatticePairing.rankOneClass`, `TauCeti.LatticePairing.rankOneDualClass`: the classes
  of `x ↦ r x` in the cokernels of `rankOne n` and of its transpose.
* `TauCeti.LatticePairing.natCard_componentGroup_rankOne`: the cokernel of `rankOne n` has
  `|n|` elements, and it is infinite for `n = 0`.
* `TauCeti.LatticePairing.componentGroupMap_mul_rankOneClass`: multiplication by `m` induces
  multiplication by `m` from the cokernel of `rankOne n` to that of `rankOne (m * n)`.

## References

* A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, §§10–11.
-/

public section

namespace TauCeti

universe u v

/-- An integral pairing `Y × X → ℤ` of two `ℤ`-modules, written curried. A term
`u : LatticePairing X Y` is at once the pairing, `u y x`, and its adjoint
`u♯ : Y → Hom(X, ℤ)`; its transpose `X × Y → ℤ` is `u.flip`. -/
abbrev LatticePairing (X : Type u) (Y : Type v) [AddCommGroup X] [AddCommGroup Y] :
    Type (max u v) :=
  Y →ₗ[ℤ] X →ₗ[ℤ] ℤ

namespace LatticePairing

variable {X : Type u} {Y : Type v} [AddCommGroup X] [AddCommGroup Y]

/-- The cokernel `Hom(X, ℤ) / u♯(Y)` of the adjoint of a lattice pairing. For the monodromy
pairing of a semistable abelian variety this is the geometric component group of its Néron
model. -/
abbrev componentGroup (u : LatticePairing X Y) : Type u :=
  (X →ₗ[ℤ] ℤ) ⧸ LinearMap.range u

/-- A lattice pairing is nondegenerate when its adjoint `u♯ : Y → Hom(X, ℤ)` is injective with
finite cokernel. -/
class IsNondegenerate (u : LatticePairing X Y) : Prop where
  /-- The adjoint `u♯ : Y → Hom(X, ℤ)` is injective. -/
  injective : Function.Injective u
  /-- The cokernel of the adjoint is finite. -/
  finite_componentGroup : Finite u.componentGroup

attribute [instance] IsNondegenerate.finite_componentGroup

/-- The order of the cokernel of the adjoint kills it: that order times any functional on `X` is
the adjoint of a vector of `Y`. For an infinite cokernel this holds through the junk value
`Nat.card = 0`. -/
theorem natCard_smul_mem_range (u : LatticePairing X Y) (a : X →ₗ[ℤ] ℤ) :
    Nat.card u.componentGroup • a ∈ LinearMap.range u := by
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  exact card_nsmul_eq_zero'

/-- A lattice pairing with injective adjoint is nondegenerate as soon as `X` is free of finite
rank equal to that of `Y`: the image of the adjoint then has full rank in `Hom(X, ℤ)`. -/
theorem IsNondegenerate.of_injective [Module.Free ℤ X] [Module.Finite ℤ X]
    {u : LatticePairing X Y} (hu : Function.Injective u)
    (h : Module.finrank ℤ Y = Module.finrank ℤ X) : u.IsNondegenerate where
  injective := hu
  finite_componentGroup := Submodule.finiteQuotientOfFreeOfRankEq _ <| by
    rw [LinearMap.finrank_range_of_inj hu, Module.finrank_linearMap_self, h]

section Congr

variable {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']

/-- Two lattice pairings identified by isomorphisms `eX : X ≃ X'` and `eY : Y ≃ Y'` have
isomorphic cokernels: precomposition with `eX⁻¹` carries `Hom(X, ℤ)` onto `Hom(X', ℤ)` and the
image of the adjoint of `u` onto that of `u'`. -/
noncomputable def componentGroupEquiv {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    (eX : X ≃ₗ[ℤ] X') (eY : Y ≃ₗ[ℤ] Y') (h : ∀ y x, u' (eY y) (eX x) = u y x) :
    u.componentGroup ≃ₗ[ℤ] u'.componentGroup :=
  Submodule.Quotient.equiv _ _ (eX.arrowCongr (LinearEquiv.refl ℤ ℤ)) <| by
    have hu' : u' = (eX.arrowCongr (LinearEquiv.refl ℤ ℤ)).toLinearMap ∘ₗ u ∘ₗ
        eY.symm.toLinearMap := by
      ext y x
      simp [← h]
    rw [hu', LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearEquiv.range eY.symm)]

@[simp] theorem componentGroupEquiv_mk {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    (eX : X ≃ₗ[ℤ] X') (eY : Y ≃ₗ[ℤ] Y') (h : ∀ y x, u' (eY y) (eX x) = u y x)
    (a : X →ₗ[ℤ] ℤ) :
    componentGroupEquiv eX eY h (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (a ∘ₗ eX.symm.toLinearMap) :=
  (rfl)

end Congr

/-! ### Functoriality of the cokernel under adjoint pairs -/

section Map

variable {X' Y' X'' Y'' : Type*} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X'']
  [AddCommGroup Y'']

/-- Let `a : Y → Y'` and `b : X' → X` be adjoint for two lattice pairings,
`u' (a y) x' = u y (b x')`. Then the dual map `b^* : Hom(X, ℤ) → Hom(X', ℤ)`, precomposition
with `b`, carries the image of the adjoint of `u` into the image of the adjoint of `u'`: it sends
`u♯ y` to `u'♯ (a y)`. -/
theorem range_le_comap_dualMap {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    (a : Y →ₗ[ℤ] Y') (b : X' →ₗ[ℤ] X) (h : ∀ y x', u' (a y) x' = u y (b x')) :
    LinearMap.range u ≤ (LinearMap.range u').comap b.dualMap :=
  LinearMap.range_le_comap_range_of_comp_eq (f := a)
    (LinearMap.ext fun y => LinearMap.ext fun x' => (h y x').symm)

/-- The map of cokernels `Hom(X, ℤ) / u♯(Y) → Hom(X', ℤ) / u'♯(Y')` induced by precomposition
with `b : X' → X`, when the dual map of `b` carries the image of `u♯` into that of `u'♯`. By
`TauCeti.LatticePairing.range_le_comap_dualMap` this holds as soon as `b` has an adjoint
`a : Y → Y'`; no self-adjointness is assumed. -/
noncomputable def componentGroupMap {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    (b : X' →ₗ[ℤ] X) (h : LinearMap.range u ≤ (LinearMap.range u').comap b.dualMap) :
    u.componentGroup →ₗ[ℤ] u'.componentGroup :=
  Submodule.mapQ _ _ b.dualMap h

@[simp] theorem componentGroupMap_mk {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    (b : X' →ₗ[ℤ] X) (h : LinearMap.range u ≤ (LinearMap.range u').comap b.dualMap)
    (f : X →ₗ[ℤ] ℤ) :
    componentGroupMap b h (Submodule.Quotient.mk f) = Submodule.Quotient.mk (f ∘ₗ b) :=
  (rfl)

/-- The induced map of cokernels lifts precomposition with `b` along the quotient
projections. -/
theorem componentGroupMap_comp_mkQ {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    (b : X' →ₗ[ℤ] X) (h : LinearMap.range u ≤ (LinearMap.range u').comap b.dualMap) :
    componentGroupMap b h ∘ₗ (LinearMap.range u).mkQ =
      (LinearMap.range u').mkQ ∘ₗ b.dualMap :=
  Submodule.mapQ_mkQ _ _ _

/-- The identity of `X` induces the identity of the cokernel. -/
@[simp] theorem componentGroupMap_id (u : LatticePairing X Y)
    (h : LinearMap.range u ≤ (LinearMap.range u).comap (LinearMap.id : X →ₗ[ℤ] X).dualMap :=
      range_le_comap_dualMap LinearMap.id LinearMap.id fun _ _ => rfl) :
    componentGroupMap LinearMap.id h = LinearMap.id := by
  ext f
  simp

/-- The map induced by a composite is the composite of the induced maps, in the opposite
order. -/
theorem componentGroupMap_comp {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    {u'' : LatticePairing X'' Y''} (b : X' →ₗ[ℤ] X) (b' : X'' →ₗ[ℤ] X')
    (h : LinearMap.range u ≤ (LinearMap.range u').comap b.dualMap)
    (h' : LinearMap.range u' ≤ (LinearMap.range u'').comap b'.dualMap)
    (h'' : LinearMap.range u ≤ (LinearMap.range u'').comap (b ∘ₗ b').dualMap :=
      h.trans (Submodule.comap_mono h')) :
    componentGroupMap (b ∘ₗ b') h'' = componentGroupMap b' h' ∘ₗ componentGroupMap b h := by
  ext f
  simp [LinearMap.comp_assoc]

/-- The isomorphism of cokernels induced by isomorphisms `eX`, `eY` identifying two pairings is
the map induced by `eX⁻¹ : X' → X`, which is adjoint to `eY`. -/
theorem componentGroupEquiv_toLinearMap {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    (eX : X ≃ₗ[ℤ] X') (eY : Y ≃ₗ[ℤ] Y') (h : ∀ y x, u' (eY y) (eX x) = u y x)
    (h' : LinearMap.range u ≤ (LinearMap.range u').comap eX.symm.toLinearMap.dualMap :=
      range_le_comap_dualMap eY.toLinearMap eX.symm.toLinearMap fun y x' => by
        simpa using h y (eX.symm x')) :
    (componentGroupEquiv eX eY h).toLinearMap = componentGroupMap eX.symm.toLinearMap h' := by
  ext f
  simp

/-- Commuting endomorphisms of `X` that induce maps of the cokernel of `u` induce commuting
maps. -/
theorem commute_componentGroupMap {u : LatticePairing X Y} {b b' : Module.End ℤ X}
    (hb : LinearMap.range u ≤ (LinearMap.range u).comap b.dualMap)
    (hb' : LinearMap.range u ≤ (LinearMap.range u).comap b'.dualMap) (h : Commute b b') :
    Commute (componentGroupMap b hb) (componentGroupMap b' hb') := by
  rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← componentGroupMap_comp,
    ← componentGroupMap_comp]
  congr 1
  simpa only [Module.End.mul_eq_comp] using h.eq.symm

/-- An isomorphism `eX`, `eY` of lattice pairings `u` and `u'` intertwining endomorphisms `b` of
`X` and `b'` of `X'` intertwines the maps they induce on the cokernels. -/
theorem componentGroupEquiv_comp_componentGroupMap {u : LatticePairing X Y}
    {u' : LatticePairing X' Y'} (eX : X ≃ₗ[ℤ] X') (eY : Y ≃ₗ[ℤ] Y')
    (h : ∀ y x, u' (eY y) (eX x) = u y x) {b : Module.End ℤ X} {b' : Module.End ℤ X'}
    (hb : LinearMap.range u ≤ (LinearMap.range u).comap b.dualMap)
    (hb' : LinearMap.range u' ≤ (LinearMap.range u').comap b'.dualMap)
    (hbb' : eX.toLinearMap ∘ₗ b = b' ∘ₗ eX.toLinearMap) :
    (componentGroupEquiv eX eY h).toLinearMap ∘ₗ componentGroupMap b hb =
      componentGroupMap b' hb' ∘ₗ (componentGroupEquiv eX eY h).toLinearMap := by
  have : b ∘ₗ eX.symm.toLinearMap = eX.symm.toLinearMap ∘ₗ b' := by
    rw [LinearEquiv.eq_toLinearMap_symm_comp, ← LinearMap.comp_assoc, hbb',
      LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id]
  ext f
  simp [LinearMap.comp_assoc, this]

end Map

/-! ### The rank-one pairings -/

/-- The rank-one lattice pairing `(y, x) ↦ n y x` on `ℤ × ℤ`; `n` may vanish. Unlike the rank-one
integral lattice `TauCeti.IntegralLattice.rankOne`, which is a symmetric lattice in `ℚ` with a
`ℚ`-valued form, this is an integral pairing `ℤ × ℤ → ℤ` between two copies of `ℤ`. -/
def rankOne (n : ℤ) : LatticePairing ℤ ℤ :=
  n • LinearMap.mul ℤ ℤ

@[simp]
theorem rankOne_apply (n y x : ℤ) : rankOne n y x = n * y * x := by
  simp [rankOne, mul_assoc]

/-- The rank-one pairing is symmetric: it is its own transpose. -/
@[simp]
theorem flip_rankOne (n : ℤ) : (rankOne n).flip = rankOne n := by
  ext
  simp

/-- A functional `f : ℤ → ℤ` is in the image of the adjoint of `rankOne n` exactly when `n`
divides `f 1`. -/
theorem mem_range_rankOne_iff (n : ℤ) (f : ℤ →ₗ[ℤ] ℤ) :
    f ∈ LinearMap.range (rankOne n) ↔ n ∣ f 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, LinearMap.ext_ring ?_⟩
    simp [hy]

/-- The class in the cokernel of `rankOne n` of the functional `x ↦ r x`. -/
def rankOneClass (n : ℤ) : ℤ →ₗ[ℤ] (rankOne n).componentGroup :=
  (LinearMap.range (rankOne n)).mkQ ∘ₗ LinearMap.mul ℤ ℤ

/-- The class in the cokernel of the transpose of `rankOne n` of the functional `y ↦ s y`. -/
def rankOneDualClass (n : ℤ) : ℤ →ₗ[ℤ] componentGroup (rankOne n).flip :=
  (LinearMap.range (rankOne n).flip).mkQ ∘ₗ LinearMap.mul ℤ ℤ

theorem rankOneClass_apply (n r : ℤ) :
    rankOneClass n r = Submodule.Quotient.mk (LinearMap.mul ℤ ℤ r) :=
  (rfl)

theorem rankOneDualClass_apply (n s : ℤ) :
    rankOneDualClass n s = Submodule.Quotient.mk (LinearMap.mul ℤ ℤ s) :=
  (rfl)

private theorem mul_mem_range_rankOne_iff (n r : ℤ) :
    LinearMap.mul ℤ ℤ r ∈ LinearMap.range (rankOne n) ↔ n ∣ r := by
  rw [mem_range_rankOne_iff]
  simp

/-- The rank-one class of `r` vanishes exactly when `n` divides `r`. -/
@[simp]
theorem rankOneClass_eq_zero_iff (n r : ℤ) : rankOneClass n r = 0 ↔ n ∣ r := by
  rw [rankOneClass_apply, Submodule.Quotient.mk_eq_zero, mul_mem_range_rankOne_iff]

/-- The rank-one dual class of `s` vanishes exactly when `n` divides `s`. -/
@[simp]
theorem rankOneDualClass_eq_zero_iff (n s : ℤ) : rankOneDualClass n s = 0 ↔ n ∣ s := by
  rw [rankOneDualClass_apply, Submodule.Quotient.mk_eq_zero, flip_rankOne,
    mul_mem_range_rankOne_iff]

/-- Two rank-one classes agree exactly when their representatives are congruent modulo `n`. -/
theorem rankOneClass_eq_iff (n r r' : ℤ) : rankOneClass n r = rankOneClass n r' ↔ n ∣ r - r' := by
  rw [← sub_eq_zero, ← map_sub, rankOneClass_eq_zero_iff]

/-- Two rank-one dual classes agree exactly when their representatives are congruent modulo
`n`. -/
theorem rankOneDualClass_eq_iff (n s s' : ℤ) :
    rankOneDualClass n s = rankOneDualClass n s' ↔ n ∣ s - s' := by
  rw [← sub_eq_zero, ← map_sub, rankOneDualClass_eq_zero_iff]

/-- Every class in a quotient of `ℤ →ₗ[ℤ] ℤ` is the class of some `x ↦ r x`. -/
private theorem mkQ_comp_mul_surjective (p : Submodule ℤ (ℤ →ₗ[ℤ] ℤ)) :
    Function.Surjective (p.mkQ ∘ₗ LinearMap.mul ℤ ℤ) := by
  intro c
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine ⟨f 1, ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply]
  congr 1
  exact LinearMap.ext_ring (by simp)

/-- Every class in the cokernel of `rankOne n` is a rank-one class. -/
theorem rankOneClass_surjective (n : ℤ) : Function.Surjective (rankOneClass n) :=
  mkQ_comp_mul_surjective _

/-- Every class in the cokernel of the transpose of `rankOne n` is a rank-one dual class. -/
theorem rankOneDualClass_surjective (n : ℤ) : Function.Surjective (rankOneDualClass n) :=
  mkQ_comp_mul_surjective _

/-- The cokernel of `rankOne n` is `ℤ / n`, of order `|n|`; for `n = 0` it is `ℤ`, which is
infinite, so its `Nat.card` is `0`. -/
@[simp]
theorem natCard_componentGroup_rankOne (n : ℤ) :
    Nat.card (rankOne n).componentGroup = n.natAbs := by
  have hker : LinearMap.ker (rankOneClass n) = Ideal.span {n} := by
    ext r
    simp [Ideal.mem_span_singleton]
  rw [← Nat.card_congr ((rankOneClass n).quotKerEquivOfSurjective
      (rankOneClass_surjective n)).toEquiv, hker,
    Nat.card_congr (Int.quotientSpanEquivZMod n).toEquiv, Nat.card_zmod]

/-- The rank-one pairing with nonzero coefficient is nondegenerate. -/
instance (n : ℤ) [NeZero n] : (rankOne n).IsNondegenerate where
  injective y y' h := by
    simpa [NeZero.ne n] using LinearMap.congr_fun h 1
  finite_componentGroup := Nat.finite_of_card_ne_zero <| by
    rw [natCard_componentGroup_rankOne]
    exact Int.natAbs_ne_zero.mpr (NeZero.ne n)

/-- For the rank-one pairings `[n]` and `[m n]`, the identity `a = 1` of `ℤ` and multiplication
`b = m` form an adjoint pair, `m n y x = n y (m x)`, so multiplication by `m` induces a map of
cokernels `ℤ / n → ℤ / m n`. -/
theorem range_rankOne_le_comap_dualMap_mul (n m : ℤ) :
    LinearMap.range (rankOne n) ≤
      (LinearMap.range (rankOne (m * n))).comap (LinearMap.mul ℤ ℤ m).dualMap :=
  range_le_comap_dualMap LinearMap.id (LinearMap.mul ℤ ℤ m) fun y x => by
    simp only [LinearMap.id_apply, rankOne_apply, LinearMap.mul_apply']
    ring

/-- The map `ℤ / n → ℤ / m n` induced by multiplication by `m` on the rank-one pairings is
multiplication by `m` on rank-one classes. -/
theorem componentGroupMap_mul_rankOneClass (n m r : ℤ)
    (h : LinearMap.range (rankOne n) ≤
      (LinearMap.range (rankOne (m * n))).comap (LinearMap.mul ℤ ℤ m).dualMap :=
      range_rankOne_le_comap_dualMap_mul n m) :
    componentGroupMap (LinearMap.mul ℤ ℤ m) h (rankOneClass n r) =
      rankOneClass (m * n) (m * r) := by
  rw [rankOneClass_apply, rankOneClass_apply, componentGroupMap_mk]
  congr 1
  exact LinearMap.ext_ring (by simp [mul_comm])

end LatticePairing

end TauCeti
