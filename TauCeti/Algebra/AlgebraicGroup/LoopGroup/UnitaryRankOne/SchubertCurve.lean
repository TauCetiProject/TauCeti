/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.UnitaryRankOne.Basic
public import TauCeti.CategoryTheory.CosetPresheaf
public import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Ring.Invertible

/-!
# Rank-one Schubert curves for the unitary group in three variables

Let `A` be a commutative algebra over a commutative ring `k`, with an involution `ρ`, and let `LG`
be the loop group `R ↦ SU₃(S⸨X⸩)`, `S = A ⊗[k] R`, of the rank-one unitary group for the involution
of `S⸨X⸩` that is `ρ` on `A` and sends `X` to `-X` (`TauCeti.UnitaryRankOne.loopGroup`). This file
constructs a morphism from the affine line to the presheaf `LG / P` in two cases:

* for the group `P` of isometries over `S⟦X⟧`, the *standard curve*
  `a ↦ !![1, 0, 0; 0, 1, 0; -X⁻¹ a, 0, 1] P`;
* for the stabilizer `P` of `S⟦X⟧ ⊕ S⟦X⟧ ⊕ X S⟦X⟧`, if `2` is invertible in `k`, the *nonstandard
  curve* `a ↦ !![1, 0, 0; a, 1, 0; a² / 2, a, 1] P`.

Both curves send `0` to the base point. If `A` is faithfully flat over `k`, for example a nonzero
algebra over a field, then the point with parameter `a ∈ R` lies in the `P(R)`-orbit of the
translation `diag(X, -1, -X⁻¹)` exactly when `a` is a unit: the preimage of this orbit is the
multiplicative group. In particular, over a field every nonzero parameter gives a point of the
orbit.

The curves are defined for all commutative `k`-algebras `R`, so they commute with every extension of
the coefficients. The formula for the nonstandard curve has the denominator `2`, and it is not
defined over a field of characteristic two.

The affine line is the forgetful functor of commutative `k`-algebras, and `LG / P` is the presheaf
of cosets, before sheafification.

## Main definitions

* `TauCeti.UnitaryRankOne.standardLoop`, `TauCeti.UnitaryRankOne.nonstandardLoop`: the two
  one-parameter families of isometries over the Laurent series over a ring with an involution.
* `TauCeti.UnitaryRankOne.translationLoop`: the translation `diag(X, -1, -X⁻¹)`.
* `TauCeti.UnitaryRankOne.standardCurve`, `TauCeti.UnitaryRankOne.nonstandardCurve`: the two curves
  in `LG / P`.

## Main results

* `TauCeti.UnitaryRankOne.standardLoop_mem_doubleCoset_iff`,
  `TauCeti.UnitaryRankOne.nonstandardLoop_mem_doubleCoset_iff`: the loops lie in the double coset of
  the translation exactly when the parameter is a unit.
* `TauCeti.UnitaryRankOne.standardCurve_app_zero`,
  `TauCeti.UnitaryRankOne.nonstandardCurve_app_zero`: the value at `0` is the base point.
* `TauCeti.UnitaryRankOne.standardCurve_app_mem_orbit_iff`,
  `TauCeti.UnitaryRankOne.nonstandardCurve_app_mem_orbit_iff`: a point of the curve lies in the
  orbit of the translation exactly when its parameter is a unit.

## References

* M. Kisin and R. Zhou, *Independence of `ℓ` for Frobenius conjugacy classes attached to abelian
  varieties*, proof of Proposition 5.2.3, Cases 2 and 3. There the form has matrix
  `!![0, 0, 1; 0, 1, 0; 1, 0, 0]`; conjugation by `diag(1, 1, -1)` takes it to `-Q` for the form
  `Q = !![0, 0, 1; 0, -1, 0; 1, 0, 0]` used here, and the curves there to the curves here. The forms
  `Q` and `-Q` have the same isometries. The source shows that the parameters `a ≠ 0` over a field
  give points of the orbit.
-/

public section

open CategoryTheory Matrix LaurentSeries TensorProduct
open TauCeti.CategoryTheory (cosetPresheaf)

universe u v w

namespace TauCeti.UnitaryRankOne

/-! ### The loops over a ring with involution -/

section Loops

variable {S T : Type*} [CommRing S] [CommRing T] {ρ : S →+* S} {τ : T →+* T}

/-- The translation loop `diag(X, -1, -X⁻¹)`. -/
noncomputable def translationLoop (hρ : Function.Involutive ρ) :
    UnitaryRankOne.Group S⸨X⸩ (loopTwist ρ) :=
  torusHom _ _ (loopTwist_involutive hρ) LaurentSeries.unitX

private theorem loopTwist_C_of_eq {a : S} (ha : ρ a = a) :
    loopTwist ρ (HahnSeries.C a) = HahnSeries.C a := by
  rw [loopTwist_C, ha]

/-- **The standard loop** with parameter `a`, for `ρ(a) = a`: the lower root element with parameters
`(0, -X⁻¹ a)`, with matrix `!![1, 0, 0; 0, 1, 0; -X⁻¹ a, 0, 1]`. -/
noncomputable def standardLoop (hρ : Function.Involutive ρ) (a : S) (ha : ρ a = a) :
    UnitaryRankOne.Group S⸨X⸩ (loopTwist ρ) :=
  lowerRootHom _ _ (HeisenbergGroup.unitaryMk _ (loopTwist_involutive hρ) 0
    (-(((LaurentSeries.unitX⁻¹ : S⸨X⸩ˣ) : S⸨X⸩) * HahnSeries.C a))
    (neg_inv_mul_add_map (loopTwist_unitX _) (loopTwist_C_of_eq ha)))

/-- **The nonstandard loop** with parameter `a`, for `ρ(a) = a`, over a ring in which `2` is
invertible: the lower root element with parameters `(-a, a² / 2)`, with matrix
`!![1, 0, 0; a, 1, 0; a² / 2, a, 1]`. -/
noncomputable def nonstandardLoop [Invertible (2 : S)] (hρ : Function.Involutive ρ) (a : S)
    (ha : ρ a = a) : UnitaryRankOne.Group S⸨X⸩ (loopTwist ρ) :=
  letI := invertibleTwoOfRingHom (HahnSeries.C : S →+* S⸨X⸩)
  lowerRootHom _ _ (HeisenbergGroup.unitaryMk _ (loopTwist_involutive hρ) (-HahnSeries.C a)
    (⅟2 * HahnSeries.C a ^ 2) (invOf_two_mul_sq_add_map (loopTwist_C_of_eq ha)))

/-- The matrix of the translation loop. -/
theorem coe_translationLoop (hρ : Function.Involutive ρ) :
    ((translationLoop hρ : SpecialLinearGroup (Fin 3) S⸨X⸩) : Matrix (Fin 3) (Fin 3) S⸨X⸩) =
      diagonal ![HahnSeries.single 1 1, -1, -HahnSeries.single (-1) 1] := by
  rw [translationLoop, coe_torusHom]
  congr 1
  ext i : 1
  fin_cases i <;> simp [loopTwist_single, HahnSeries.single_mul_single]

/-- The matrix of a standard loop. -/
theorem coe_standardLoop (hρ : Function.Involutive ρ) (a : S) (ha : ρ a = a) :
    ((standardLoop hρ a ha : SpecialLinearGroup (Fin 3) S⸨X⸩) : Matrix (Fin 3) (Fin 3) S⸨X⸩) =
      !![1, 0, 0; 0, 1, 0; -HahnSeries.single (-1) a, 0, 1] := by
  simp [standardLoop, coe_lowerRootHom]

/-- The matrix of a nonstandard loop. -/
theorem coe_nonstandardLoop [Invertible (2 : S)] (hρ : Function.Involutive ρ) (a : S)
    (ha : ρ a = a) :
    ((nonstandardLoop hρ a ha : SpecialLinearGroup (Fin 3) S⸨X⸩) : Matrix (Fin 3) (Fin 3) S⸨X⸩) =
      !![1, 0, 0; HahnSeries.C a, 1, 0; HahnSeries.C (⅟2 * a ^ 2), HahnSeries.C a, 1] := by
  rw [nonstandardLoop, coe_lowerRootHom, HeisenbergGroup.coe_unitaryMk, map_neg,
    loopTwist_C_of_eq ha, neg_neg, map_mul, map_pow, map_invOf_two]

/-- The standard loop with parameter `0` is the identity. -/
@[simp]
theorem standardLoop_zero (hρ : Function.Involutive ρ) :
    standardLoop hρ (0 : S) (map_zero ρ) = 1 :=
  specialIsometryGroup_ext <| by
    rw [coe_standardLoop, map_zero, neg_zero]
    exact Matrix.one_fin_three.symm

/-- The nonstandard loop with parameter `0` is the identity. -/
@[simp]
theorem nonstandardLoop_zero [Invertible (2 : S)] (hρ : Function.Involutive ρ) :
    nonstandardLoop hρ (0 : S) (map_zero ρ) = 1 :=
  specialIsometryGroup_ext <| by
    rw [coe_nonstandardLoop, zero_pow two_ne_zero, mul_zero, map_zero]
    exact Matrix.one_fin_three.symm

/-- A constant that is coprime to `X` in `S⟦X⟧` is a unit. -/
private theorem isUnit_of_isCoprime {a : S}
    (hX : ((LaurentSeries.unitX : S⸨X⸩ˣ) : S⸨X⸩) ∈ (HahnSeries.ofPowerSeries ℤ S).range)
    (ha : HahnSeries.C a ∈ (HahnSeries.ofPowerSeries ℤ S).range)
    (h : IsCoprime (⟨_, hX⟩ : (HahnSeries.ofPowerSeries ℤ S).range) ⟨_, ha⟩) : IsUnit a := by
  obtain ⟨⟨_, p, rfl⟩, ⟨_, q, rfl⟩, h⟩ := h
  have h' : p * PowerSeries.X + q * PowerSeries.C a = 1 :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
      simpa [HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C] using congrArg Subtype.val h
  exact .of_mul_eq_one_right (PowerSeries.constantCoeff q) <| by
    simpa using congrArg PowerSeries.constantCoeff h'

private theorem C_mem (a : S) : HahnSeries.C a ∈ (HahnSeries.ofPowerSeries ℤ S).range :=
  ⟨PowerSeries.C a, HahnSeries.ofPowerSeries_C a⟩

private theorem unitX_mem :
    ((LaurentSeries.unitX : S⸨X⸩ˣ) : S⸨X⸩) ∈ (HahnSeries.ofPowerSeries ℤ S).range :=
  ⟨PowerSeries.X, by simp [HahnSeries.ofPowerSeries_X]⟩

/-- **The standard loop with parameter `a` lies in the double coset of `diag(X, -1, -X⁻¹)` for the
isometries over `S⟦X⟧` exactly when `a` is a unit.** -/
theorem standardLoop_mem_doubleCoset_iff (hρ : Function.Involutive ρ) {a : S} (ha : ρ a = a) :
    standardLoop hρ a ha ∈ DoubleCoset.doubleCoset (translationLoop hρ)
      (positiveLoops ρ 0) (positiveLoops ρ 0) ↔ IsUnit a := by
  have hn : (fun i ↦ LaurentSeries.unitX ^ (0 : Fin 3 → ℤ) i : Fin 3 → S⸨X⸩ˣ) = 1 := by
    ext i; simp
  rw [positiveLoops_def, hn]
  refine ⟨fun h ↦ isUnit_of_isCoprime unitX_mem (C_mem a) <|
    isCoprime_of_neg_inv_mul_mem_doubleCoset _ unitX_mem (loopTwist_unitX ρ) (C_mem a)
      (loopTwist_C_of_eq ha) h, ?_⟩
  rintro ⟨a, rfl⟩
  exact lowerRootHom_neg_inv_mul_mem_doubleCoset (loopTwist_involutive hρ) unitX_mem
    (loopTwist_unitX ρ) (a := Units.map (HahnSeries.C : S →+* S⸨X⸩).toMonoidHom a) (C_mem _)
    (C_mem _) (loopTwist_C_of_eq ha)

/-- **The nonstandard loop with parameter `a` lies in the double coset of `diag(X, -1, -X⁻¹)` for
the stabilizer of `S⟦X⟧ ⊕ S⟦X⟧ ⊕ X S⟦X⟧` exactly when `a` is a unit.** -/
theorem nonstandardLoop_mem_doubleCoset_iff [Invertible (2 : S)] (hρ : Function.Involutive ρ)
    {a : S} (ha : ρ a = a) :
    nonstandardLoop hρ a ha ∈ DoubleCoset.doubleCoset (translationLoop hρ)
      (positiveLoops ρ ![0, 0, 1]) (positiveLoops ρ ![0, 0, 1]) ↔ IsUnit a := by
  have hn : (fun i ↦ LaurentSeries.unitX ^ (![0, 0, 1] : Fin 3 → ℤ) i : Fin 3 → S⸨X⸩ˣ) =
      ![1, 1, LaurentSeries.unitX] := by
    ext i : 1; fin_cases i <;> simp
  let := invertibleTwoOfRingHom (HahnSeries.C : S →+* S⸨X⸩)
  have h2 : ⅟(2 : S⸨X⸩) ∈ (HahnSeries.ofPowerSeries ℤ S).range := by
    rw [← map_invOf_two (HahnSeries.C : S →+* S⸨X⸩)]
    exact C_mem ⅟2
  rw [positiveLoops_def, hn]
  refine ⟨fun h ↦ isUnit_of_isCoprime unitX_mem (C_mem a) <|
    isCoprime_of_sq_mem_doubleCoset _ h2 unitX_mem (loopTwist_unitX ρ) (C_mem a)
      (loopTwist_C_of_eq ha) h, ?_⟩
  rintro ⟨a, rfl⟩
  exact lowerRootHom_sq_mem_doubleCoset (loopTwist_involutive hρ) h2 unitX_mem
    (loopTwist_unitX ρ) (a := Units.map (HahnSeries.C : S →+* S⸨X⸩).toMonoidHom a) (C_mem _)
    (C_mem _) (loopTwist_C_of_eq ha)

variable {φ : S →+* T} (h : ∀ a, φ (ρ a) = τ (φ a))

/-- A homomorphism of coefficient rings preserves the translation loop. -/
theorem mapHom_translationLoop (hρ : Function.Involutive ρ) (hτ : Function.Involutive τ) :
    mapHom (HahnSeries.mapRingHom φ) (mapRingHom_loopTwist h) (translationLoop hρ) =
      translationLoop hτ := by
  rw [translationLoop, mapHom_torusHom _ _ _ (loopTwist_involutive hτ), translationLoop]
  congr 1
  ext : 1
  simp

/-- A homomorphism of coefficient rings acts on a standard loop through its parameter. -/
theorem mapHom_standardLoop (hρ : Function.Involutive ρ) (hτ : Function.Involutive τ) {a : S}
    (ha : ρ a = a) :
    mapHom (HahnSeries.mapRingHom φ) (mapRingHom_loopTwist h) (standardLoop hρ a ha) =
      standardLoop hτ (φ a) (by rw [← h, ha]) :=
  specialIsometryGroup_ext <| by
    rw [coe_mapHom, coe_standardLoop, coe_standardLoop]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp

/-- A homomorphism of coefficient rings acts on a nonstandard loop through its parameter. -/
theorem mapHom_nonstandardLoop [Invertible (2 : S)] [Invertible (2 : T)]
    (hρ : Function.Involutive ρ) (hτ : Function.Involutive τ) {a : S} (ha : ρ a = a) :
    mapHom (HahnSeries.mapRingHom φ) (mapRingHom_loopTwist h) (nonstandardLoop hρ a ha) =
      nonstandardLoop hτ (φ a) (by rw [← h, ha]) :=
  specialIsometryGroup_ext <| by
    rw [coe_mapHom, coe_nonstandardLoop, coe_nonstandardLoop]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [map_invOf_two]

end Loops

/-! ### The curves in the coset presheaf -/

section Curves

variable {k : Type u} [CommRing k] {A : Type w} [CommRing A] [Algebra k A] {ρ : A →ₐ[k] A}

/-- The endomorphism `ρ ⊗ id` fixes the elements `1 ⊗ a`. -/
theorem coeffTwist_one_tmul {R : Type*} [CommRing R] [Algebra k R] (a : R) :
    coeffTwist ρ R (1 ⊗ₜ a) = 1 ⊗ₜ a := by simp

private theorem loopGroup_map_standardLoop (hρ : Function.Involutive ρ) {R R' : CommAlgCat.{w} k}
    (f : R ⟶ R') (a : R) :
    (loopGroup ρ).map f
        (standardLoop (coeffTwist_involutive hρ R) (1 ⊗ₜ a) (coeffTwist_one_tmul a)) =
      standardLoop (coeffTwist_involutive hρ R') (1 ⊗ₜ f a) (coeffTwist_one_tmul (f a)) :=
  (loopGroup_map_apply ρ f _).trans <| by
    rw [mapHom_standardLoop (coeffMap_coeffTwist ρ f) _ (coeffTwist_involutive hρ R')]
    simp only [coeffMap_tmul]
    with_reducible rfl

/-- **The standard curve**: the morphism from the affine line to the cosets of the loops over
`(A ⊗[k] R)⟦X⟧` that sends `a ∈ R` to the class of `!![1, 0, 0; 0, 1, 0; -X⁻¹ a, 0, 1]`. -/
noncomputable def standardCurve (hρ : Function.Involutive ρ) :
    forget (CommAlgCat.{w} k) ⟶ cosetPresheaf.{w} (positiveLoopToLoop.{u, w, w} ρ 0) where
  app R := ↾fun a ↦ cosetPresheaf.mk _ R
    (standardLoop (coeffTwist_involutive hρ R) (1 ⊗ₜ a) (coeffTwist_one_tmul a))
  naturality R R' f := by
    ext a
    exact ((cosetPresheaf.map_mk _ f _).trans
      (congrArg (cosetPresheaf.mk _ R') (loopGroup_map_standardLoop hρ f a))).symm

/-- The standard curve sends `a` to the class of the standard loop with parameter `1 ⊗ a`. -/
theorem standardCurve_app_apply (hρ : Function.Involutive ρ) (R : CommAlgCat.{w} k) (a : R) :
    (standardCurve hρ).app R a = cosetPresheaf.mk _ R
      (standardLoop (coeffTwist_involutive hρ R) (1 ⊗ₜ a) (coeffTwist_one_tmul a)) :=
  (rfl)

/-- **The standard curve sends `0` to the base point.** -/
theorem standardCurve_app_zero (hρ : Function.Involutive ρ) (R : CommAlgCat.{w} k) :
    (standardCurve hρ).app R (0 : R) = cosetPresheaf.mk _ R 1 :=
  (standardCurve_app_apply hρ R 0).trans <| congrArg (cosetPresheaf.mk _ R) <| by
    -- The two sides are the identities of the same group, of `(loopGroup ρ).obj R` on the right.
    simp only [tmul_zero, standardLoop_zero]
    rfl

/-- **The preimage under the standard curve of the orbit of the translation `diag(X, -1, -X⁻¹)` is
the multiplicative group**, if `A` is faithfully flat over `k`. Here the group of loops over
`(A ⊗[k] R)⟦X⟧` acts. -/
theorem standardCurve_app_mem_orbit_iff [Module.FaithfullyFlat k A] (hρ : Function.Involutive ρ)
    {R : CommAlgCat.{w} k} {a : R} :
    (standardCurve hρ).app R a ∈ MulAction.orbit ((positiveLoopToLoop ρ 0).app R).hom.range
      (cosetPresheaf.mk.{w} (positiveLoopToLoop ρ 0) R
        (translationLoop (coeffTwist_involutive hρ R))) ↔ IsUnit a := by
  rw [standardCurve_app_apply]
  refine (cosetPresheaf.mk_mem_orbit_iff _ _ _ _).trans ?_
  rw [range_positiveLoopToLoop_app]
  exact (standardLoop_mem_doubleCoset_iff _ _).trans Module.FaithfullyFlat.isUnit_one_tmul_iff

private theorem loopGroup_map_nonstandardLoop (hρ : Function.Involutive ρ) {R R' : CommAlgCat.{w} k}
    [Invertible (2 : A ⊗[k] R)] [Invertible (2 : A ⊗[k] R')] (f : R ⟶ R') (a : R) :
    (loopGroup ρ).map f
        (nonstandardLoop (coeffTwist_involutive hρ R) (1 ⊗ₜ a) (coeffTwist_one_tmul a)) =
      nonstandardLoop (coeffTwist_involutive hρ R') (1 ⊗ₜ f a) (coeffTwist_one_tmul (f a)) :=
  (loopGroup_map_apply ρ f _).trans <| by
    rw [mapHom_nonstandardLoop (coeffMap_coeffTwist ρ f) _ (coeffTwist_involutive hρ R')]
    simp only [coeffMap_tmul]
    with_reducible rfl

/-- **The nonstandard curve**, for `2` invertible in `k`: the morphism from the affine line to the
cosets of the stabilizer of the lattice `S⟦X⟧ ⊕ S⟦X⟧ ⊕ X S⟦X⟧`, `S = A ⊗[k] R`, that sends `a ∈ R`
to the class of `!![1, 0, 0; a, 1, 0; a² / 2, a, 1]`. -/
noncomputable def nonstandardCurve [Invertible (2 : k)] (hρ : Function.Involutive ρ) :
    forget (CommAlgCat.{w} k) ⟶ cosetPresheaf.{w} (positiveLoopToLoop.{u, w, w} ρ ![0, 0, 1]) where
  app R := ↾fun a ↦
    letI := invertibleTwoOfRingHom (algebraMap k (A ⊗[k] R))
    cosetPresheaf.mk _ R
      (nonstandardLoop (coeffTwist_involutive hρ R) (1 ⊗ₜ a) (coeffTwist_one_tmul a))
  naturality R R' f := by
    let := invertibleTwoOfRingHom (algebraMap k (A ⊗[k] R))
    let := invertibleTwoOfRingHom (algebraMap k (A ⊗[k] R'))
    ext a
    exact ((cosetPresheaf.map_mk _ f _).trans
      (congrArg (cosetPresheaf.mk _ R') (loopGroup_map_nonstandardLoop hρ f a))).symm

/-- The nonstandard curve sends `a` to the class of the nonstandard loop with parameter `1 ⊗ a`. -/
theorem nonstandardCurve_app_apply [Invertible (2 : k)] (hρ : Function.Involutive ρ)
    (R : CommAlgCat.{w} k) [h2 : Invertible (2 : A ⊗[k] R)] (a : R) :
    (nonstandardCurve hρ).app R a = cosetPresheaf.mk _ R
      (nonstandardLoop (coeffTwist_involutive hρ R) (1 ⊗ₜ a) (coeffTwist_one_tmul a)) := by
  rw [Subsingleton.elim h2 (invertibleTwoOfRingHom (algebraMap k (A ⊗[k] R)))]
  rfl

/-- **The nonstandard curve sends `0` to the base point.** -/
theorem nonstandardCurve_app_zero [Invertible (2 : k)] (hρ : Function.Involutive ρ)
    (R : CommAlgCat.{w} k) :
    (nonstandardCurve hρ).app R (0 : R) = cosetPresheaf.mk _ R 1 :=
  letI := invertibleTwoOfRingHom (algebraMap k (A ⊗[k] R))
  (nonstandardCurve_app_apply hρ R 0).trans <| congrArg (cosetPresheaf.mk _ R) <| by
    -- The two sides are the identities of the same group, of `(loopGroup ρ).obj R` on the right.
    simp only [tmul_zero, nonstandardLoop_zero]
    rfl

/-- **The preimage under the nonstandard curve of the orbit of the translation `diag(X, -1, -X⁻¹)`
is the multiplicative group**, if `A` is faithfully flat over `k`. Here the stabilizer of
`S⟦X⟧ ⊕ S⟦X⟧ ⊕ X S⟦X⟧`, `S = A ⊗[k] R`, acts. -/
theorem nonstandardCurve_app_mem_orbit_iff [Invertible (2 : k)] [Module.FaithfullyFlat k A]
    (hρ : Function.Involutive ρ) {R : CommAlgCat.{w} k} {a : R} :
    (nonstandardCurve hρ).app R a ∈
      MulAction.orbit ((positiveLoopToLoop ρ ![0, 0, 1]).app R).hom.range
        (cosetPresheaf.mk.{w} (positiveLoopToLoop ρ ![0, 0, 1]) R
          (translationLoop (coeffTwist_involutive hρ R))) ↔ IsUnit a := by
  let := invertibleTwoOfRingHom (algebraMap k (A ⊗[k] R))
  rw [nonstandardCurve_app_apply]
  refine (cosetPresheaf.mk_mem_orbit_iff _ _ _ _).trans ?_
  rw [range_positiveLoopToLoop_app]
  exact (nonstandardLoop_mem_doubleCoset_iff _ _).trans Module.FaithfullyFlat.isUnit_one_tmul_iff

end Curves

end TauCeti.UnitaryRankOne
