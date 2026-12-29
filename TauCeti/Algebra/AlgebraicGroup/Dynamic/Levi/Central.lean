/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Power
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer

/-!
# Central cocharacters

The universal Laurent polynomial point of a cocharacter is central if and only if its
dynamic Levi is the whole group. This criterion detects centrality from any nonzero
power. Evaluation at units and preservation of centrality by arbitrary powers already
hold for bialgebras.
-/

public noncomputable section

open WithConv

namespace TauCeti.Cocharacter

variable {R H : Type*} [CommRing R]

section Bialgebra

variable [Ring H] [_root_.Bialgebra R H] {a : H →ₐc[R] LaurentPolynomial R}

/-- Values of a central cocharacter stay central under every change of value algebra. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.pointsHom
    (ha : HopfAlgebra.IsCentralPoint (toConv a.toAlgHom))
    {A : Type*} [CommRing A] [Algebra R A] (u : Aˣ) :
    HopfAlgebra.IsCentralPoint (pointsHom A a u) := by
  rw [pointsHom_apply, BialgHom.mapDomain_toConv]
  exact ha.mapValue _

/-- Powers of a central cocharacter are central, including the zeroth power. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.powCocharacter
    (ha : HopfAlgebra.IsCentralPoint (toConv a.toAlgHom)) (n : ℤ) :
    HopfAlgebra.IsCentralPoint (toConv (a.powCocharacter n).toAlgHom) := by
  rw [← (a.powCocharacter n).genericPoint_self, genericPoint_eq_pointsHom,
    BialgHom.pointsHom_powCocharacter]
  exact ha.pointsHom _

end Bialgebra

section Hopf

variable [Ring H] [_root_.HopfAlgebra R H] {a : H →ₐc[R] LaurentPolynomial R}

/-- A central cocharacter takes central values over every value algebra. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.pointsHom_mem_center
    (ha : HopfAlgebra.IsCentralPoint (toConv a.toAlgHom)) {A : Type*} [CommRing A] [Algebra R A]
    (u : Aˣ) : pointsHom A a u ∈ Subgroup.center (WithConv (H →ₐ[R] A)) :=
  HopfAlgebra.center_le_center (HopfAlgebra.mem_center.mpr (ha.pointsHom u))

end Hopf

variable [CommRing H] [_root_.HopfAlgebra R H] {a : H →ₐc[R] LaurentPolynomial R}

/-- A cocharacter is central exactly when its dynamic Levi is the whole group scheme. -/
theorem isCentralPoint_iff_leviDefiningHopfIdeal_eq_bot :
    HopfAlgebra.IsCentralPoint (toConv a.toAlgHom) ↔ leviDefiningHopfIdeal a = ⊥ := by
  rw [a.leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
    BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint]
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  constructor
  · intro ha
    rw [← BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_toConv]
    exact ha.mapValue _
  · intro h
    have ha := h.mapValue e.symm.toBialgHom.toAlgHom
    rw [← BialgHom.mapDomain_toConv, BialgHom.mapDomain_toConv_toAlgHom, ← BialgHom.comp_assoc,
      BialgEquiv.symm_comp, BialgHom.id_comp] at ha
    exact ha

@[simp]
theorem isCentralPoint_powCocharacter_iff {n : ℤ} (hn : n ≠ 0) :
    HopfAlgebra.IsCentralPoint (toConv (a.powCocharacter n).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv a.toAlgHom) := by
  rw [isCentralPoint_iff_leviDefiningHopfIdeal_eq_bot, a.leviDefiningHopfIdeal_powCocharacter hn,
    isCentralPoint_iff_leviDefiningHopfIdeal_eq_bot]

@[simp]
theorem isCentralPoint_oppositeCocharacter_iff :
    HopfAlgebra.IsCentralPoint (toConv a.oppositeCocharacter.toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv a.toAlgHom) := by
  rw [← BialgHom.powCocharacter_neg_one, isCentralPoint_powCocharacter_iff (by decide)]

end TauCeti.Cocharacter
