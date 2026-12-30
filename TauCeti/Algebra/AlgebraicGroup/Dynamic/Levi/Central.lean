/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint

/-!
# The dynamic Levi of a central cocharacter

The universal Laurent polynomial point of a cocharacter is central if and only if
its dynamic Levi is the whole group.
-/

public noncomputable section

open WithConv

namespace TauCeti.Cocharacter

variable {R H : Type*} [CommRing R]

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

end TauCeti.Cocharacter
