/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.GroupTheory.QuotientGroup.Map
public import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
public import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The p-adic completion of a multiplicative group

For a prime `p` and a commutative monoid `L`, this file constructs the inverse limit

`A(L) = lim_m Lˣ / (Lˣ)^(p^m)`.

The carrier is the subgroup of the product of the power-class groups consisting of compatible
families.  Its `ℤ_p`-module structure is intrinsic: at level `m`, a `p`-adic integer acts
through its residue modulo `p^m`.  For a commutative semiring algebra, algebra automorphisms
preserve power subgroups and therefore act on the whole inverse limit.

For a finite extension `L` of `ℚ_p`, this completed multiplicative module is the one used in
local reciprocity and in the Galois-module theory of local units, where it is finitely generated
over `ℤ_p`. This file imposes no such hypothesis and proves no finiteness statement: it supplies
the carrier, its `ℤ_p`-module structure, its functoriality in monoid homomorphisms, and its
Galois action. Finite generation is proved in
`TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Finite`.

## Main declarations

* `padicCompletionUnits`: the inverse-limit carrier `A(L)`.
* `padicCompletionUnitsProdPow`: the completed product of units with exponents `p ^ i`.
* `padicCompletionUnitsPadicModule`: its intrinsic `ℤ_p`-module structure.
* `padicCompletionUnitsMap`: the map of completions induced by a monoid homomorphism.
* `padicCompletionUnitsAut`: the coordinatewise Galois action.
* `padicCompletionUnitsRepresentation`: the `ℤ_p`-linear Galois representation on `A(L)`.
* `padicCompletionUnitsCongr`: the isomorphism `A(L) ≃* A(L')` induced by `L ≃* L'`.
* `padicCompletionUnitsModule`: the integral `ℤ_p[Gal(L/K)]`-module structure on `A(L)`, namely
  Mathlib's `Representation.asModule` structure of `padicCompletionUnitsRepresentation`.
* `MonoidAlgebra.smul_padicCompletionUnitsOf`: a group-algebra element acts on the class of a unit
  through the classes of its conjugates.
* `MonoidAlgebra.smul_padicCompletionUnitsOf_of_forall_eq`: on the class of a unit fixed by every
  automorphism, the group algebra acts through the augmentation.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, §VII.4.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) (L : Type*)

section CommMonoid

variable [CommMonoid L]

/-- The transition map from `p^(m+1)`-power classes to `p^m`-power classes. -/
def padicCompletionTransition (m : ℕ) :
    (Lˣ ⧸ (powMonoidHom (p ^ (m + 1)) : Lˣ →* Lˣ).range) →*
      (Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) :=
  QuotientGroup.mapOfLE (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x ^ p, by rw [powMonoidHom_apply, powMonoidHom_apply, ← pow_mul, ← pow_succ']⟩)

/-- The transition map sends the class of a unit to its class at the previous level. -/
@[simp]
theorem padicCompletionTransition_mk (m : ℕ) (x : Lˣ) :
    padicCompletionTransition p L m
        (x : Lˣ ⧸ (powMonoidHom (p ^ (m + 1)) : Lˣ →* Lˣ).range) =
      (x : Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) :=
  QuotientGroup.mapOfLE_mk _ x

/-- `A(L) = lim_m Lˣ/(Lˣ)^(p^m)`, realized as the subgroup of compatible families in the
product of the power-class groups. -/
def padicCompletionUnits :
    Subgroup (∀ m : ℕ, Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) :=
  ⨅ m : ℕ, MonoidHom.eqLocus
    ((padicCompletionTransition p L m).comp (Pi.evalMonoidHom _ (m + 1)))
    (Pi.evalMonoidHom _ m)

-- Recorded directly: deriving this structure through the product of the power-class groups is
-- slow enough to defeat instance searches built on top of it, such as the one for the quotient
-- of `Additive A(L)` by a submodule.
/-- `A(L)` is a commutative group, with the pointwise group structure of compatible families of
power classes inherited from the product `∏ₘ Lˣ/(Lˣ)^(p^m)`. -/
instance : CommGroup ↑(padicCompletionUnits p L) := inferInstance

/-- A compatible family is characterized by the transition equation at every level. -/
@[simp]
theorem mem_padicCompletionUnits_iff
    (x : ∀ m : ℕ, Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) :
    x ∈ padicCompletionUnits p L ↔
      ∀ m, padicCompletionTransition p L m (x (m + 1)) = x m := by
  rw [padicCompletionUnits, Subgroup.mem_iInf]
  rfl

/-- The canonical homomorphism from `Lˣ` to its `p`-adic completion. -/
def padicCompletionUnitsOf : Lˣ →* ↑(padicCompletionUnits p L) :=
  MonoidHom.codRestrict (MonoidHom.pi fun _ ↦ QuotientGroup.mk' _) _ (by
    simp)

/-- The `m`-th coordinate of the canonical map is the power-class quotient map. -/
@[simp]
theorem padicCompletionUnitsOf_apply (x : Lˣ) (m : ℕ) :
    (padicCompletionUnitsOf p L x).val m =
      QuotientGroup.mk' _ x :=
  by simp [padicCompletionUnitsOf]

variable {L} in
/-- The product of `u i ^ (p ^ i)` in the multiplicative completion. At level `m` the
factors with `m ≤ i` are trivial. -/
def padicCompletionUnitsProdPow (u : ℕ → Lˣ) :
    padicCompletionUnits p L :=
  ⟨fun m ↦ QuotientGroup.mk (∏ i ∈ Finset.range m, u i ^ (p ^ i)), by
    rw [mem_padicCompletionUnits_iff]
    intro m
    simp [Finset.prod_range_succ, QuotientGroup.pow_eq_one_quotient_range_powMonoidHom]⟩

variable {L} in
/-- The power class of the product is represented by its partial product. -/
@[simp]
theorem padicCompletionUnitsProdPow_apply (u : ℕ → Lˣ) (m : ℕ) :
    (padicCompletionUnitsProdPow p u).val m =
      QuotientGroup.mk (∏ i ∈ Finset.range m, u i ^ (p ^ i)) :=
  (rfl)

/-- Compatible homomorphisms on the power-class coordinates induce a homomorphism
between the completed multiplicative groups. -/
def padicCompletionUnitsLift (K : Type*) [CommMonoid K]
    (f : ∀ m : ℕ, (Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) →*
      (Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range))
    (hf : ∀ m x, padicCompletionTransition p K m (f (m + 1) x) =
      f m (padicCompletionTransition p L m x)) :
    ↑(padicCompletionUnits p L) →* ↑(padicCompletionUnits p K) :=
  MonoidHom.codRestrict
    (MonoidHom.pi fun m ↦ (f m).comp
      ((Pi.evalMonoidHom _ m).comp (padicCompletionUnits p L).subtype)) _ (by
    intro x
    rw [mem_padicCompletionUnits_iff]
    intro m
    exact (hf m (x.val (m + 1))).trans
      (congrArg (f m) ((mem_padicCompletionUnits_iff p L x.val).mp x.property m)))

/-- The induced homomorphism is computed by the given homomorphism at every coordinate. -/
@[simp]
theorem padicCompletionUnitsLift_apply (K : Type*) [CommMonoid K]
    (f : ∀ m : ℕ, (Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) →*
      (Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range))
    (hf : ∀ m x, padicCompletionTransition p K m (f (m + 1) x) =
      f m (padicCompletionTransition p L m x))
    (x : ↑(padicCompletionUnits p L)) (m : ℕ) :
    (padicCompletionUnitsLift p L K f hf x).val m = f m (x.val m) :=
  by simp [padicCompletionUnitsLift]

section PadicModule

variable [Fact p.Prime]

/-- A `p`-adic integer acts on `A(L)` by truncated exponentiation: at level `m` it acts through
its residue modulo `p^m`. -/
instance padicCompletionUnitsSMul : SMul ℤ_[p] (Additive ↑(padicCompletionUnits p L)) where
  smul a x := Additive.ofMul ⟨fun m ↦ x.toMul.val m ^ a.appr m, by
      rw [mem_padicCompletionUnits_iff]
      intro m
      have hx := (mem_padicCompletionUnits_iff p L x.toMul.val).mp x.toMul.property m
      rw [map_pow, hx]
      exact PadicInt.pow_appr_eq_pow_appr a
        (QuotientGroup.pow_eq_one_quotient_range_powMonoidHom _ _) (Nat.le_succ m)⟩

/-- Scalar multiplication in the completion is truncated exponentiation in every coordinate. -/
@[simp]
theorem padicCompletionUnits_smul_apply (a : ℤ_[p])
    (x : Additive ↑(padicCompletionUnits p L)) (m : ℕ) :
    (a • x).toMul.val m = x.toMul.val m ^ a.appr m :=
  (rfl)

/-- The intrinsic `ℤ_p`-module structure on the completed multiplicative group. -/
instance padicCompletionUnitsPadicModule :
    Module ℤ_[p] (Additive ↑(padicCompletionUnits p L)) where
  one_smul x := by
    ext m
    simpa only [padicCompletionUnits_smul_apply, Nat.cast_one, pow_one] using
      pow_eq_pow_of_modEq (PadicInt.appr_natCast_modEq 1 m)
        (QuotientGroup.pow_eq_one_quotient_range_powMonoidHom _ (x.toMul.val m))
  mul_smul a b x := by
    ext m
    simp only [padicCompletionUnits_smul_apply]
    rw [← pow_mul, mul_comm (b.appr m)]
    exact pow_eq_pow_of_modEq (PadicInt.appr_mul_modEq a b m)
      (QuotientGroup.pow_eq_one_quotient_range_powMonoidHom _ _)
  smul_zero a := by
    ext m
    simp
  smul_add a x y := by
    ext m
    simp only [padicCompletionUnits_smul_apply, toMul_add, Subgroup.coe_mul, Pi.mul_apply]
    exact mul_pow (x.toMul.val m) (y.toMul.val m) (a.appr m)
  add_smul a b x := by
    ext m
    simp only [padicCompletionUnits_smul_apply, toMul_add, Subgroup.coe_mul, Pi.mul_apply]
    rw [← pow_add]
    exact pow_eq_pow_of_modEq (PadicInt.appr_add_modEq a b m)
      (QuotientGroup.pow_eq_one_quotient_range_powMonoidHom _ _)
  zero_smul x := by
    ext m
    simpa only [padicCompletionUnits_smul_apply, Nat.cast_zero, pow_zero, toMul_zero,
      OneMemClass.coe_one, Pi.one_apply] using
      pow_eq_pow_of_modEq (PadicInt.appr_natCast_modEq 0 m)
        (QuotientGroup.pow_eq_one_quotient_range_powMonoidHom _ (x.toMul.val m))

/-- The `ℤ_p`-action extends the intrinsic natural-number action on the completion. -/
@[simp]
theorem padicCompletionUnits_natCast_smul (n : ℕ)
    (x : Additive ↑(padicCompletionUnits p L)) :
    (n : ℤ_[p]) • x = n • x :=
  Nat.cast_smul_eq_nsmul ℤ_[p] n x

/-- Adding a `p ^ m`-multiple in `A(L)` does not change the level-`m` coordinate. -/
theorem padicCompletionUnits_add_pow_smul_apply (m : ℕ)
    (y z : Additive ↑(padicCompletionUnits p L)) :
    (y + (p : ℤ_[p]) ^ m • z).toMul.val m = y.toMul.val m := by
  simp

end PadicModule

end CommMonoid

end TauCeti

namespace AddMonoidHom

variable {p : ℕ} {L : Type*} [CommMonoid L]

/-- If `p` is invertible in the source semiring, its image in the multiplicative
`p`-adic completion vanishes. -/
@[simp]
theorem padicCompletionUnitsOf_eq_zero_of_isUnit {R : Type*} [Semiring R]
    (f : R →+ Additive Lˣ) (hp : IsUnit (p : R)) (b : R) :
    Additive.ofMul (TauCeti.padicCompletionUnitsOf p L (f b).toMul) = 0 := by
  apply Additive.toMul.injective
  ext m
  obtain ⟨c, hc⟩ : (p : R) ^ m ∣ b := (hp.pow m).dvd
  have hb : b = (p ^ m) • c := by simpa only [nsmul_eq_mul, Nat.cast_pow] using hc
  rw [hb, map_nsmul, toMul_nsmul, map_pow]
  simp

variable [Fact p.Prime]

/-- The completed image of an additive map from `ℤ_[p]` respects p-adic multiplication. -/
@[simp]
theorem padicCompletionUnitsOf_mul (f : ℤ_[p] →+ Additive Lˣ) (a b : ℤ_[p]) :
    Additive.ofMul (TauCeti.padicCompletionUnitsOf p L (f (a * b)).toMul) =
      a • Additive.ofMul (TauCeti.padicCompletionUnitsOf p L (f b).toMul) := by
  let g := (TauCeti.padicCompletionUnitsOf p L).toAdditive.comp f
  apply Additive.toMul.injective
  ext m
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec m a)
  have h : g (a * b) = a.appr m • g b + (p ^ m) • g (c * b) := by
    have hab : a * b = a.appr m • b + (p ^ m) • (c * b) := by
      simp only [nsmul_eq_mul, Nat.cast_pow]
      linear_combination hc * b
    rw [hab, map_add, map_nsmul, map_nsmul]
  have hm := congrArg (fun x : Additive (TauCeti.padicCompletionUnits p L) ↦ x.toMul.val m) h
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ m), Nat.cast_pow,
    TauCeti.padicCompletionUnits_add_pow_smul_apply] at hm
  simpa [g, TauCeti.padicCompletionUnits_smul_apply] using hm

end AddMonoidHom

namespace TauCeti

variable (p : ℕ) (L : Type*)

section Functoriality

variable {K L : Type*} [CommMonoid K] [CommMonoid L] (f : K →* L)

/-- The homomorphism on `p^m`-power classes of units induced by a monoid homomorphism
`K →* L`. -/
def padicCompletionPowerClassMap (m : ℕ) :
    (Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range) →*
      (Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) :=
  _root_.QuotientGroup.map _ _ (Units.map f) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨Units.map f a, by simp⟩)

/-- The induced homomorphism on power classes sends a unit class to its image class. -/
@[simp]
theorem padicCompletionPowerClassMap_mk (m : ℕ) (a : Kˣ) :
    padicCompletionPowerClassMap p f m (QuotientGroup.mk a) =
      QuotientGroup.mk (Units.map f a) :=
  (rfl)

/-- The homomorphism on completed multiplicative groups induced by a monoid homomorphism.
Its `m`-th coordinate is the map on `p^m`-power classes induced by `Kˣ → Lˣ`. -/
def padicCompletionUnitsMap :
    ↑(padicCompletionUnits p K) →* ↑(padicCompletionUnits p L) :=
  padicCompletionUnitsLift p K L
    (padicCompletionPowerClassMap p f)
    (fun m x ↦ by
      induction x using QuotientGroup.induction_on with
      | H a => simp)

/-- The induced map acts on every coordinate by the quotient map on power classes. -/
@[simp]
theorem padicCompletionUnitsMap_apply (x : ↑(padicCompletionUnits p K)) (m : ℕ) :
    (padicCompletionUnitsMap p f x).val m =
      padicCompletionPowerClassMap p f m (x.val m) := by
  simp [padicCompletionUnitsMap]

/-- The coordinate of a mapped completed class is the class of the mapped unit. -/
theorem padicCompletionUnitsMap_apply_of_eq {x : ↑(padicCompletionUnits p K)}
    {m : ℕ} {a : Kˣ} (ha : x.val m = a) :
    (padicCompletionUnitsMap p f x).val m =
      (Units.map f a :
        Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) := by
  simp [ha]

/-- A monoid homomorphism carries the canonical completed class of a unit to that of its image. -/
@[simp]
theorem padicCompletionUnitsMap_of (a : Kˣ) :
    padicCompletionUnitsMap p f (padicCompletionUnitsOf p K a) =
      padicCompletionUnitsOf p L (Units.map f a) := by
  ext m
  simpa only [padicCompletionUnitsOf_apply, QuotientGroup.mk'_apply] using
    padicCompletionUnitsMap_apply_of_eq p f
      (x := padicCompletionUnitsOf p K a) (a := a) (by simp)

/-- The identity homomorphism induces the identity on completed multiplicative groups. -/
@[simp]
theorem padicCompletionUnitsMap_id :
    padicCompletionUnitsMap p (MonoidHom.id K) = MonoidHom.id _ := by
  ext x m
  simp only [padicCompletionUnitsMap_apply, MonoidHom.id_apply]
  induction x.val m using QuotientGroup.induction_on with
  | H a => simp

/-- The map on completed multiplicative groups preserves composition. -/
@[simp]
theorem padicCompletionUnitsMap_comp {M : Type*} [CommMonoid M] (g : L →* M) :
    padicCompletionUnitsMap p (g.comp f) =
      (padicCompletionUnitsMap p g).comp (padicCompletionUnitsMap p f) := by
  ext x m
  simp only [padicCompletionUnitsMap_apply, MonoidHom.comp_apply]
  induction x.val m using QuotientGroup.induction_on with
  | H a => simp [Units.map_comp]

section Padic

variable [Fact p.Prime]

/-- The induced map on multiplicative completions is linear for the intrinsic p-adic actions. -/
theorem padicCompletionUnitsMap_smul (a : ℤ_[p])
    (x : Additive ↑(padicCompletionUnits p K)) :
    Additive.ofMul (padicCompletionUnitsMap p f (a • x).toMul) =
      a • Additive.ofMul (padicCompletionUnitsMap p f x.toMul) := by
  apply Additive.toMul.injective
  ext m
  simp [padicCompletionUnits_smul_apply, map_pow]

/-- The p-adic linear map of completed multiplicative groups induced by a monoid homomorphism. -/
def padicCompletionUnitsMapLinear :
    Additive ↑(padicCompletionUnits p K) →ₗ[ℤ_[p]]
      Additive ↑(padicCompletionUnits p L) where
  toFun x := Additive.ofMul (padicCompletionUnitsMap p f x.toMul)
  map_add' x y := map_mul (padicCompletionUnitsMap p f) x.toMul y.toMul
  map_smul' := padicCompletionUnitsMap_smul p f

/-- The induced linear map has the underlying multiplicative map. -/
@[simp]
theorem padicCompletionUnitsMapLinear_apply
    (x : Additive ↑(padicCompletionUnits p K)) :
    padicCompletionUnitsMapLinear p f x =
      Additive.ofMul (padicCompletionUnitsMap p f x.toMul) :=
  (rfl)

/-- The identity homomorphism induces the identity p-adic linear map. -/
@[simp]
theorem padicCompletionUnitsMapLinear_id :
    padicCompletionUnitsMapLinear p (MonoidHom.id K) = LinearMap.id := by
  ext x
  simp

/-- The p-adic linear map of completions preserves composition. -/
@[simp]
theorem padicCompletionUnitsMapLinear_comp {M : Type*} [CommMonoid M] (g : L →* M) :
    padicCompletionUnitsMapLinear p (g.comp f) =
      (padicCompletionUnitsMapLinear p g).comp (padicCompletionUnitsMapLinear p f) := by
  ext x
  simp

end Padic

end Functoriality

section GaloisAction

variable [CommSemiring L] (K : Type*) [CommSemiring K] [Algebra K L]

/-- The automorphism of a power-class group induced by an algebra automorphism. -/
def padicCompletionPowerClassAut (σ : L ≃ₐ[K] L) (m : ℕ) :
    (Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) ≃*
      (Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) :=
  QuotientGroup.congrRangePowMonoidHom (Units.mapEquiv σ.toRingEquiv.toMulEquiv) (p ^ m)

/-- An automorphism acts on a power class through its action on a representative. -/
@[simp]
theorem padicCompletionPowerClassAut_mk (σ : L ≃ₐ[K] L) (m : ℕ) (x : Lˣ) :
    padicCompletionPowerClassAut p L K σ m
        (x : Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) =
      (Units.map σ.toRingEquiv.toMonoidHom x : Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) :=
  QuotientGroup.congrRangePowMonoidHom_mk _ _ x

private theorem padicCompletionPowerClassAut_symm (σ : L ≃ₐ[K] L) (m : ℕ) :
    (padicCompletionPowerClassAut p L K σ m).symm =
      padicCompletionPowerClassAut p L K σ.symm m :=
  -- unfolds `padicCompletionPowerClassAut` to `congrRangePowMonoidHom`; the inverse of
  -- `Units.mapEquiv` of `σ` is `Units.mapEquiv` of `σ.symm` by definition
  QuotientGroup.congrRangePowMonoidHom_symm _ _

/-- An algebra automorphism acts coordinatewise on the completed multiplicative group. -/
private def padicCompletionUnitsAutMap (σ : L ≃ₐ[K] L) :
    ↑(padicCompletionUnits p L) →* ↑(padicCompletionUnits p L) :=
  padicCompletionUnitsMap p σ.toRingEquiv.toMonoidHom

@[simp]
private theorem padicCompletionUnitsAutMap_apply (σ : L ≃ₐ[K] L)
    (x : ↑(padicCompletionUnits p L)) (m : ℕ) :
    (padicCompletionUnitsAutMap p L K σ x).val m =
      padicCompletionPowerClassAut p L K σ m (x.val m) := by
  rw [padicCompletionUnitsAutMap, padicCompletionUnitsMap_apply]
  induction x.val m using QuotientGroup.induction_on with
  | H a => simp

/-- An algebra automorphism acts on the completed multiplicative group by a group automorphism. -/
private def padicCompletionUnitsMulEquiv (σ : L ≃ₐ[K] L) :
    ↑(padicCompletionUnits p L) ≃* ↑(padicCompletionUnits p L) :=
  { padicCompletionUnitsAutMap p L K σ with
    invFun := padicCompletionUnitsAutMap p L K σ.symm
    left_inv x := by
      ext m
      simp [← padicCompletionPowerClassAut_symm]
    right_inv x := by
      ext m
      simp [← padicCompletionPowerClassAut_symm] }

@[simp]
private theorem padicCompletionUnitsMulEquiv_apply (σ : L ≃ₐ[K] L)
    (x : ↑(padicCompletionUnits p L)) :
    padicCompletionUnitsMulEquiv p L K σ x = padicCompletionUnitsAutMap p L K σ x :=
  (rfl)

/-- The Galois action on the completed multiplicative group. -/
def padicCompletionUnitsAut :
    (L ≃ₐ[K] L) →* MulAut ↑(padicCompletionUnits p L) where
  toFun σ := padicCompletionUnitsMulEquiv p L K σ
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    have h : (1 : L ≃ₐ[K] L).toRingEquiv.toMonoidHom = MonoidHom.id L :=
      MonoidHom.ext (AlgEquiv.one_apply (R := K))
    -- Expose the forward hom stored by the private equivalence and automorphism map.
    change padicCompletionUnitsMap p (1 : L ≃ₐ[K] L).toRingEquiv.toMonoidHom =
      MonoidHom.id _
    rw [h]
    exact padicCompletionUnitsMap_id p
  map_mul' σ τ := by
    apply MulEquiv.toMonoidHom_injective
    have h : (σ * τ).toRingEquiv.toMonoidHom =
        σ.toRingEquiv.toMonoidHom.comp τ.toRingEquiv.toMonoidHom :=
      MonoidHom.ext (AlgEquiv.mul_apply σ τ)
    -- Expose the stored forward homs; multiplication of automorphisms composes them.
    change padicCompletionUnitsMap p (σ * τ).toRingEquiv.toMonoidHom =
      (padicCompletionUnitsMap p σ.toRingEquiv.toMonoidHom).comp
        (padicCompletionUnitsMap p τ.toRingEquiv.toMonoidHom)
    rw [h]
    exact padicCompletionUnitsMap_comp p τ.toRingEquiv.toMonoidHom σ.toRingEquiv.toMonoidHom

/-- The homomorphism underlying the Galois action is the induced monoid map. -/
@[simp]
theorem padicCompletionUnitsAut_toMonoidHom (σ : L ≃ₐ[K] L) :
    (padicCompletionUnitsAut p L K σ :
      ↑(padicCompletionUnits p L) →* ↑(padicCompletionUnits p L)) =
      padicCompletionUnitsMap p σ.toRingEquiv.toMonoidHom :=
  (rfl)

/-- The Galois action on `A(L)` is induced coordinatewise from the action on `Lˣ`. -/
@[simp]
theorem padicCompletionUnitsAut_apply (σ : L ≃ₐ[K] L)
    (x : ↑(padicCompletionUnits p L)) (m : ℕ) :
    (padicCompletionUnitsAut p L K σ x).val m =
      padicCompletionPowerClassAut p L K σ m (x.val m) := by
  simp [padicCompletionUnitsAut]

/-- The Galois action sends the canonical class of a unit to the class of its conjugate. -/
@[simp]
theorem padicCompletionUnitsAut_of (σ : L ≃ₐ[K] L) (x : Lˣ) :
    padicCompletionUnitsAut p L K σ (padicCompletionUnitsOf p L x) =
      padicCompletionUnitsOf p L (Units.map σ.toRingEquiv.toMonoidHom x) := by
  ext m
  simp

variable [Fact p.Prime]

/-- The Galois action regarded as a `ℤ_p`-linear endomorphism. -/
def padicCompletionUnitsLinearMap (σ : L ≃ₐ[K] L) :
    Additive ↑(padicCompletionUnits p L) →ₗ[ℤ_[p]]
      Additive ↑(padicCompletionUnits p L) :=
  padicCompletionUnitsMapLinear p σ.toRingEquiv.toMonoidHom

/-- The `ℤ_p`-linear Galois action is the multiplicative Galois action. -/
@[simp]
theorem padicCompletionUnitsLinearMap_apply (σ : L ≃ₐ[K] L)
    (x : Additive ↑(padicCompletionUnits p L)) :
    padicCompletionUnitsLinearMap p L K σ x =
      Additive.ofMul (padicCompletionUnitsAut p L K σ x.toMul) :=
  (rfl)

/-- The linear representation underlying the integral Galois module `A(L)`. -/
def padicCompletionUnitsRepresentation :
    Representation ℤ_[p] (L ≃ₐ[K] L) (Additive ↑(padicCompletionUnits p L)) where
  toFun σ := padicCompletionUnitsLinearMap p L K σ
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' σ τ := LinearMap.ext fun x ↦ by simp

/-- The representation acts on `A(L)` through the `ℤ_p`-linear Galois action. -/
@[simp]
theorem padicCompletionUnitsRepresentation_apply (σ : L ≃ₐ[K] L) :
    padicCompletionUnitsRepresentation p L K σ = padicCompletionUnitsLinearMap p L K σ :=
  (rfl)

/-- The integral `ℤ_p[Gal(L/K)]`-module structure on `A(L)`: the `Representation.asModule`
structure of the Galois representation, placed on `A(L)` itself. -/
instance padicCompletionUnitsModule :
    Module (MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L)) (Additive ↑(padicCompletionUnits p L)) :=
  inferInstanceAs (Module _ (padicCompletionUnitsRepresentation p L K).asModule)

/-- A group-algebra monomial acts through the corresponding algebra automorphism, scaled by its
coefficient. -/
@[simp]
theorem padicCompletionUnits_single_smul (σ : L ≃ₐ[K] L) (a : ℤ_[p])
    (x : ↑(padicCompletionUnits p L)) :
    (MonoidAlgebra.single σ a : MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L)) • Additive.ofMul x =
      a • Additive.ofMul (padicCompletionUnitsAut p L K σ x) :=
  (padicCompletionUnitsRepresentation p L K).single_smul a σ (Additive.ofMul x)

/-- Restriction of the group-algebra action recovers the intrinsic `ℤ_p`-action on `A(L)`. -/
instance padicCompletionUnits_isScalarTower :
    IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L))
      (Additive ↑(padicCompletionUnits p L)) :=
  inferInstanceAs (IsScalarTower ℤ_[p] _ (padicCompletionUnitsRepresentation p L K).asModule)

variable {L K} in
/-- For a finite automorphism group, an element `x = ∑ σ, x_σ σ` of the group algebra acts on the
class of a unit `u` as the combination `∑ σ, x_σ [σ u]` of the classes of its conjugates. -/
theorem _root_.MonoidAlgebra.smul_padicCompletionUnitsOf [Fintype (L ≃ₐ[K] L)]
    (x : MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L)) (u : Lˣ) :
    x • Additive.ofMul (padicCompletionUnitsOf p L u) =
      ∑ σ, x.coeff σ • Additive.ofMul
        (padicCompletionUnitsOf p L (Units.map σ.toRingEquiv.toMonoidHom u)) := by
  conv_lhs => rw [← x.sum_coeff_single]
  rw [Finsupp.sum_fintype _ _ fun σ ↦ by simp, Finset.sum_smul]
  simp [padicCompletionUnits_single_smul]

variable {L K} in
/-- The group algebra acts on the class of a unit fixed by every automorphism through the
augmentation. -/
theorem _root_.MonoidAlgebra.smul_padicCompletionUnitsOf_of_forall_eq
    (x : MonoidAlgebra ℤ_[p] (L ≃ₐ[K] L)) {u : Lˣ}
    (hu : ∀ σ : L ≃ₐ[K] L, Units.map σ.toRingEquiv.toMonoidHom u = u) :
    x • Additive.ofMul (padicCompletionUnitsOf p L u) =
      MonoidAlgebra.augmentation ℤ_[p] (L ≃ₐ[K] L) x •
        Additive.ofMul (padicCompletionUnitsOf p L u) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_smul, hx, hy]
  | single σ a =>
    simp only [padicCompletionUnits_single_smul, padicCompletionUnitsAut_of, hu,
      MonoidAlgebra.augmentation_single]

end GaloisAction

/-! ### Transport along a multiplicative equivalence -/

section Congr

variable {L} [CommMonoid L] {L' : Type*} [CommMonoid L']

/-- A multiplicative equivalence `L ≃* L'` induces
`A(L) ≃* A(L')`, coordinatewise on the power-class groups. -/
def padicCompletionUnitsCongr (e : L ≃* L') :
    ↑(padicCompletionUnits p L) ≃* ↑(padicCompletionUnits p L') where
  toFun := padicCompletionUnitsMap p e.toMonoidHom
  invFun := padicCompletionUnitsMap p e.symm.toMonoidHom
  left_inv x := by
    rw [← MonoidHom.comp_apply, ← padicCompletionUnitsMap_comp]
    simp
  right_inv x := by
    rw [← MonoidHom.comp_apply, ← padicCompletionUnitsMap_comp]
    simp
  map_mul' := map_mul _

/-- The forward homomorphism of the completed equivalence is the induced monoid map. -/
@[simp]
theorem padicCompletionUnitsCongr_toMonoidHom (e : L ≃* L') :
    (padicCompletionUnitsCongr p e :
      ↑(padicCompletionUnits p L) →* ↑(padicCompletionUnits p L')) =
      padicCompletionUnitsMap p e.toMonoidHom :=
  (rfl)

/-- `padicCompletionUnitsCongr` is computed coordinatewise. -/
@[simp]
theorem padicCompletionUnitsCongr_apply (e : L ≃* L') (x : ↑(padicCompletionUnits p L)) (m : ℕ) :
    (padicCompletionUnitsCongr p e x).val m =
      QuotientGroup.congrRangePowMonoidHom (Units.mapEquiv e) (p ^ m) (x.val m) := by
  rw [← MulEquiv.coe_toMonoidHom, MulEquiv.toMonoidHom_eq_coe,
    padicCompletionUnitsCongr_toMonoidHom,
    padicCompletionUnitsMap_apply]
  induction x.val m using QuotientGroup.induction_on with
  | H a =>
    simp only [padicCompletionPowerClassMap_mk, QuotientGroup.congrRangePowMonoidHom_mk]
    exact congrArg QuotientGroup.mk (Units.ext (by simp))

/-- `padicCompletionUnitsCongr` is `ℤ_p`-linear. -/
theorem padicCompletionUnitsCongr_smul [Fact p.Prime] (e : L ≃* L') (a : ℤ_[p])
    (x : Additive ↑(padicCompletionUnits p L)) :
    Additive.ofMul (padicCompletionUnitsCongr p e (a • x).toMul) =
      a • Additive.ofMul (padicCompletionUnitsCongr p e x.toMul) :=
  padicCompletionUnitsMap_smul p e.toMonoidHom a x

end Congr

section CongrAut

variable {L} [CommSemiring L] {L' : Type*} [CommSemiring L']
variable (K : Type*) [CommSemiring K] [Algebra K L]
variable {K' : Type*} [CommSemiring K'] [Algebra K' L']

/-- `padicCompletionUnitsCongr` intertwines the actions of automorphisms `σ` of `L` and `σ'` of
`L'` that correspond under the isomorphism. -/
theorem padicCompletionUnitsCongr_aut (e : L ≃* L') (σ : L ≃ₐ[K] L) (σ' : L' ≃ₐ[K'] L')
    (hσ : ∀ y, σ' (e y) = e (σ y)) (x : ↑(padicCompletionUnits p L)) :
    padicCompletionUnitsCongr p e (padicCompletionUnitsAut p L K σ x) =
      padicCompletionUnitsAut p L' K' σ' (padicCompletionUnitsCongr p e x) := by
  ext m
  rw [padicCompletionUnitsCongr_apply, padicCompletionUnitsAut_apply,
    padicCompletionUnitsAut_apply, padicCompletionUnitsCongr_apply]
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (x.val m)
  rw [← hy, padicCompletionPowerClassAut_mk, QuotientGroup.congrRangePowMonoidHom_mk,
    QuotientGroup.congrRangePowMonoidHom_mk, padicCompletionPowerClassAut_mk]
  exact congrArg _ (Units.ext (hσ y).symm)

end CongrAut

end TauCeti
