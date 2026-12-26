/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Power
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Central cocharacters and the positive split centre

A cocharacter factors through the centre if its universal Laurent polynomial
point is central after arbitrary changes of value algebra.

For a real reductive group the values of central cocharacters on positive
units generate the identity component of the real points of the maximal
central split torus. The discrete series condition uses square integrability
modulo this subgroup.

The sign of a cocharacter `a` is its value `a(-1)`. For a real reductive
group, signs of central cocharacters represent the components of the real
points of the connected centre. A character of these points is therefore
determined by its restriction to the identity component and its values on
the signs.
-/

public noncomputable section

open WithConv

namespace TauCeti.Cocharacter

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {a : H →ₐc[R] LaurentPolynomial R}

/-- A cocharacter with image in the scheme-theoretic centre. -/
def IsCentral (a : H →ₐc[R] LaurentPolynomial R) : Prop :=
  HopfAlgebra.IsCentralPoint (toConv a.toAlgHom)

theorem isCentral_iff : IsCentral a ↔ HopfAlgebra.IsCentralPoint (toConv a.toAlgHom) :=
  Iff.rfl

/-- Every cocharacter of a commutative group scheme is central. -/
theorem isCentral_of_isCocomm [Coalgebra.IsCocomm R H] : IsCentral a :=
  isCentral_iff.mpr (HopfAlgebra.isCentralPoint_of_isCocomm _)

private theorem commute_pointsHom_of_leviDefiningHopfIdeal_eq_bot
    (h : leviDefiningHopfIdeal a = ⊥) {A : Type*} [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) (u : Aˣ) : Commute g (pointsHom A a u) := by
  apply a.commute_pointsHom_of_mem_levi
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal a (.of R A), h,
    CommHopfAlgCat.quotientPointsSubgroup_bot]
  exact Subgroup.mem_top g

/-- A cocharacter is central exactly when its dynamic Levi is the whole group scheme. -/
theorem isCentral_iff_leviDefiningHopfIdeal_eq_bot :
    IsCentral a ↔ leviDefiningHopfIdeal a = ⊥ := by
  rw [isCentral_iff, ← a.genericPoint_self]
  constructor
  · intro ha
    -- The universal point of the group belongs to the Levi.
    have h := ha.commute_mapValue (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R H))
      (constPoint H (toConv (AlgHom.id R H)))
    rw [mapValue_genericPoint] at h
    have hmem : toConv (AlgHom.id R H) ∈ levi H a := by
      rw [mem_levi_iff, conjugate_apply, h.eq, mul_inv_cancel_right]
    rw [← quotientPointsSubgroup_leviDefiningHopfIdeal a (.of R H),
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hmem
    exact bot_unique fun x hx ↦ HopfIdeal.mem_bot.mpr (by simpa using hmem x hx)
  · intro h
    rw [HopfAlgebra.isCentralPoint_def]
    intro B _ _ φ g
    rw [genericPoint_eq_pointsHom, mapValue_pointsHom]
    exact (commute_pointsHom_of_leviDefiningHopfIdeal_eq_bot h g _).symm

@[simp]
theorem isCentral_oppositeCocharacter_iff :
    IsCentral a.oppositeCocharacter ↔ IsCentral a := by
  rw [isCentral_iff_leviDefiningHopfIdeal_eq_bot, leviDefiningHopfIdeal_oppositeCocharacter,
    isCentral_iff_leviDefiningHopfIdeal_eq_bot]

/-- Values of a central cocharacter stay central under every change of value algebra. -/
theorem IsCentral.isCentralPoint_pointsHom (ha : IsCentral a)
    {A : Type*} [CommRing A] [Algebra R A] (u : Aˣ) :
    HopfAlgebra.IsCentralPoint (pointsHom A a u) := by
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ g
  rw [mapValue_pointsHom]
  exact (commute_pointsHom_of_leviDefiningHopfIdeal_eq_bot
    (isCentral_iff_leviDefiningHopfIdeal_eq_bot.mp ha) g _).symm

/-- A central cocharacter takes central values over every value algebra. -/
theorem IsCentral.pointsHom_mem_center (ha : IsCentral a) {A : Type*} [CommRing A] [Algebra R A]
    (u : Aˣ) : pointsHom A a u ∈ Subgroup.center (WithConv (H →ₐ[R] A)) :=
  HopfAlgebra.center_le_center (HopfAlgebra.mem_center.mpr (ha.isCentralPoint_pointsHom u))

/-- Powers of a central cocharacter are central, including the zeroth power. -/
theorem IsCentral.powCocharacter (ha : IsCentral a) (n : ℤ) : IsCentral (a.powCocharacter n) := by
  rw [isCentral_iff, ← (a.powCocharacter n).genericPoint_self, genericPoint_eq_pointsHom,
    BialgHom.pointsHom_powCocharacter]
  exact ha.isCentralPoint_pointsHom _

@[simp]
theorem isCentral_powCocharacter_iff {n : ℤ} (hn : n ≠ 0) :
    IsCentral (a.powCocharacter n) ↔ IsCentral a := by
  rw [isCentral_iff_leviDefiningHopfIdeal_eq_bot, a.leviDefiningHopfIdeal_powCocharacter hn,
    isCentral_iff_leviDefiningHopfIdeal_eq_bot]

/-- The value of a central cocharacter at `-1` belongs to every maximal
compact subgroup, including those with more than one connected component. -/
theorem IsCentral.pointsHom_neg_one_mem_of_maximal_isCompact
    (ha : IsCentral a) {A : Type*} [CommRing A] [Algebra R A]
    [TopologicalSpace (WithConv (H →ₐ[R] A))] [ContinuousMul (WithConv (H →ₐ[R] A))]
    {K : Subgroup (WithConv (H →ₐ[R] A))}
    (hK : Maximal (fun U : Subgroup (WithConv (H →ₐ[R] A)) ↦
      IsCompact (U : Set (WithConv (H →ₐ[R] A)))) K) :
    pointsHom A a (-1) ∈ K := by
  let x := pointsHom A a (-1)
  have hx : IsOfFinOrder x :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by
      dsimp [x]
      rw [← map_pow, neg_one_sq, map_one]⟩
  have := hx.finite_zpowers
  have hle : Subgroup.zpowers x ≤ Subgroup.normalizer (K : Set (WithConv (H →ₐ[R] A))) :=
    (Subgroup.zpowers_le.mpr (ha.pointsHom_mem_center _)).trans (Subgroup.center_le_normalizer _)
  exact Subgroup.zpowers_le.mp (Subgroup.le_of_maximal_isCompact_of_le_normalizer hK
    (Set.toFinite (Subgroup.zpowers x : Set (WithConv (H →ₐ[R] A)))).isCompact hle)

section Ordered

variable (R H) [LT R]

/-- The subgroup generated by the positive values of central cocharacters.
For a real reductive group this is the identity component of the real
points of its maximal central split torus. -/
def positiveSplitCenter : Subgroup (WithConv (H →ₐ[R] R)) :=
  Subgroup.closure {g | ∃ a : H →ₐc[R] LaurentPolynomial R, IsCentral a ∧
    ∃ u : Rˣ, 0 < (u : R) ∧ pointsHom R a u = g}

theorem positiveSplitCenter_def :
    positiveSplitCenter R H =
      Subgroup.closure {g | ∃ a : H →ₐc[R] LaurentPolynomial R, IsCentral a ∧
        ∃ u : Rˣ, 0 < (u : R) ∧ pointsHom R a u = g} :=
  (rfl)

variable {R H}

theorem IsCentral.pointsHom_mem_positiveSplitCenter (ha : IsCentral a)
    {u : Rˣ} (hu : 0 < (u : R)) : pointsHom R a u ∈ positiveSplitCenter R H :=
  Subgroup.subset_closure ⟨a, ha, u, hu, rfl⟩

/-- A subgroup contains the positive split centre if and only if it contains
the values of all central cocharacters at positive units. -/
theorem positiveSplitCenter_le_iff {S : Subgroup (WithConv (H →ₐ[R] R))} :
    positiveSplitCenter R H ≤ S ↔ ∀ a : H →ₐc[R] LaurentPolynomial R, IsCentral a →
      ∀ u : Rˣ, 0 < (u : R) → pointsHom R a u ∈ S := by
  refine ⟨fun h _ ha _ hu ↦ h (ha.pointsHom_mem_positiveSplitCenter hu), fun h ↦ ?_⟩
  rw [positiveSplitCenter_def, Subgroup.closure_le]
  rintro _ ⟨a, ha, u, hu, rfl⟩
  exact h a ha u hu

/-- The entire positive split centre is scheme-theoretically central. -/
theorem positiveSplitCenter_le_center :
    positiveSplitCenter R H ≤ HopfAlgebra.center R H R :=
  positiveSplitCenter_le_iff.mpr fun _ ha u _ ↦
    HopfAlgebra.mem_center.mpr (ha.isCentralPoint_pointsHom u)

theorem positiveSplitCenter_le_subgroup_center :
    positiveSplitCenter R H ≤ Subgroup.center (WithConv (H →ₐ[R] R)) :=
  positiveSplitCenter_le_center.trans HopfAlgebra.center_le_center

instance : (positiveSplitCenter R H).Normal :=
  Subgroup.normal_of_le_center positiveSplitCenter_le_subgroup_center

end Ordered

/-- For a central cocharacter `a` and a negative unit `u`, the ratio of `a(u)` to
`a(-1)` belongs to the positive split centre. -/
theorem IsCentral.inv_pointsHom_neg_one_mul_pointsHom_mem_positiveSplitCenter
    [LT R] [AddLeftStrictMono R]
    (ha : IsCentral a) {u : Rˣ} (hu : (u : R) < 0) :
    (pointsHom R a (-1))⁻¹ * pointsHom R a u ∈ positiveSplitCenter R H := by
  rw [← map_inv, ← map_mul]
  apply ha.pointsHom_mem_positiveSplitCenter
  simpa using hu

end TauCeti.Cocharacter
