/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# Transporting Weyl orbits along an equivalence of root pairings

An equivalence `e : P ≃ Q` of root pairings carries the Weyl group of `P` to that of `Q`
(`RootPairing.Equiv.weylGroupEquiv`), so it carries the Weyl orbits in the weight space of `P` to
those in the weight space of `Q`. For an automorphism `g` of `P` this is the action of the class of
`g` in `P.Aut ⧸ P.weylGroup` on Weyl orbits: an element of the Weyl group fixes every orbit.
Consequently the bijection on orbits depends on `e` only up to the Weyl group.

## Main definitions

* `RootPairing.Equiv.weylOrbitEquiv`: the bijection between the Weyl orbits in the weight spaces of
  `P` and `Q`, which sends the orbit of `x` to the orbit of `e x`.

## Main results

* `RootPairing.Equiv.weylOrbitEquiv_id`, `RootPairing.Equiv.weylOrbitEquiv_comp` and
  `RootPairing.Equiv.weylOrbitEquiv_symm`: the construction is functorial.
* `RootPairing.Equiv.weylOrbitEquiv_eq_smul`: for an automorphism, it is the action of the quotient
  of the automorphism group by the Weyl group.
* `RootPairing.Equiv.smul_weylOrbitEquiv_of_mul_inv_mem`: it intertwines automorphisms which
  correspond up to the Weyl group.
* `RootPairing.Equiv.weylOrbitEquiv_comp_of_mem_weylGroup`: it depends on the equivalence only up to
  the Weyl group.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

namespace RootPairing

variable {ι ι₂ ι₃ R M N M₂ N₂ M₃ N₃ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} {S : RootPairing ι₃ R M₃ N₃}

/-- **Weyl orbits of weights transported along an equivalence of root pairings**: `e` carries the
Weyl orbit of `x` to the Weyl orbit of `e x`. -/
noncomputable def Equiv.weylOrbitEquiv (e : P.Equiv Q) :
    MulAction.orbitRel.Quotient P.weylGroup M ≃ MulAction.orbitRel.Quotient Q.weylGroup M₂ :=
  TauCeti.MulAction.orbitRelQuotientCongr e.weylGroupEquiv e.weightEquiv.toEquiv
    fun w x ↦ (e.weylGroupEquiv_smul w x).symm

/-- The bijection of Weyl orbits sends the orbit of `x` to the orbit of `e x`. -/
@[simp]
theorem Equiv.weylOrbitEquiv_mk (e : P.Equiv Q) (x : M) :
    e.weylOrbitEquiv (Quotient.mk'' x) = Quotient.mk'' (e.weightEquiv x) :=
  TauCeti.MulAction.orbitRelQuotientCongr_mk _ _ _ _

/-- The inverse bijection of Weyl orbits sends the orbit of `y` to the orbit of `e⁻¹ y`. -/
@[simp]
theorem Equiv.weylOrbitEquiv_symm_mk (e : P.Equiv Q) (y : M₂) :
    e.weylOrbitEquiv.symm (Quotient.mk'' y) = Quotient.mk'' (e.weightEquiv.symm y) := by
  rw [Equiv.symm_apply_eq, e.weylOrbitEquiv_mk, LinearEquiv.apply_symm_apply]

/-- The bijection of Weyl orbits sends an orbit, as a set of weights, to its image under `e`. -/
theorem Equiv.orbit_weylOrbitEquiv (e : P.Equiv Q)
    (ω : MulAction.orbitRel.Quotient P.weylGroup M) :
    (e.weylOrbitEquiv ω).orbit = e.weightEquiv '' ω.orbit := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
  rw [e.weylOrbitEquiv_mk, MulAction.orbitRel.Quotient.orbit_mk,
    MulAction.orbitRel.Quotient.orbit_mk, MulAction.orbit, MulAction.orbit, ← Set.range_comp,
    ← e.weylGroupEquiv.surjective.range_comp]
  exact congrArg Set.range (funext fun w ↦ e.weylGroupEquiv_smul w x)

/-- The identity equivalence induces the identity on Weyl orbits. -/
@[simp]
theorem Equiv.weylOrbitEquiv_id : (Equiv.id P).weylOrbitEquiv = _root_.Equiv.refl _ := by
  refine _root_.Equiv.ext fun ω ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
  simp

/-- The bijection of Weyl orbits of a composite is the composite of the bijections. -/
@[simp]
theorem Equiv.weylOrbitEquiv_comp (e : P.Equiv Q) (f : Q.Equiv S) :
    (Equiv.comp f e).weylOrbitEquiv = e.weylOrbitEquiv.trans f.weylOrbitEquiv := by
  refine _root_.Equiv.ext fun ω ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
  rw [Equiv.trans_apply, e.weylOrbitEquiv_mk, f.weylOrbitEquiv_mk,
    Equiv.weylOrbitEquiv_mk, Equiv.weightEquiv_comp, LinearEquiv.trans_apply]

/-- The bijection of Weyl orbits of the inverse equivalence is the inverse bijection. -/
@[simp]
theorem Equiv.weylOrbitEquiv_symm (e : P.Equiv Q) :
    (Equiv.symm P Q e).weylOrbitEquiv = e.weylOrbitEquiv.symm := by
  refine _root_.Equiv.ext fun ω ↦ (Equiv.symm_apply_eq _).mpr ?_ |>.symm
  rw [← Equiv.trans_apply, ← Equiv.weylOrbitEquiv_comp, Equiv.self_comp_symm,
    Equiv.weylOrbitEquiv_id, Equiv.refl_apply]

/-- An automorphism `g` permutes the Weyl orbits through the action of its class in the quotient of
the automorphism group by the Weyl group. -/
theorem Equiv.weylOrbitEquiv_eq_smul (g : P.Aut)
    (ω : MulAction.orbitRel.Quotient P.weylGroup M) :
    Equiv.weylOrbitEquiv g ω = (g : P.Aut ⧸ P.weylGroup) • ω := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
  rw [MulAction.orbitRel.Quotient.mk_smul_mk, Equiv.weylOrbitEquiv_mk,
    ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply]

/-- **Transport of Weyl orbits intertwines automorphisms which correspond up to the Weyl group**: if
`g'` and the conjugate `e g e⁻¹` differ by the Weyl group of `Q`, then transport along `e` carries
the action of `g` on the Weyl orbits of `P` to that of `g'` on the Weyl orbits of `Q`. -/
theorem Equiv.smul_weylOrbitEquiv_of_mul_inv_mem (e : P.Equiv Q) {g : P.Aut} {g' : Q.Aut}
    (h : g' * (e.autCongr g)⁻¹ ∈ Q.weylGroup)
    (ω : MulAction.orbitRel.Quotient P.weylGroup M) :
    (g' : Q.Aut ⧸ Q.weylGroup) • e.weylOrbitEquiv ω =
      e.weylOrbitEquiv ((g : P.Aut ⧸ P.weylGroup) • ω) := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
  rw [QuotientGroup.eq_iff_div_mem.mpr ((div_eq_mul_inv g' _).symm ▸ h),
    MulAction.orbitRel.Quotient.mk_smul_mk, e.weylOrbitEquiv_mk, e.weylOrbitEquiv_mk,
    MulAction.orbitRel.Quotient.mk_smul_mk, e.autCongr_smul]

/-- **Transport of Weyl orbits depends on the equivalence only up to the Weyl group.** -/
theorem Equiv.weylOrbitEquiv_comp_of_mem_weylGroup (e : P.Equiv Q) {w : Q.Aut}
    (hw : w ∈ Q.weylGroup) : (Equiv.comp w e).weylOrbitEquiv = e.weylOrbitEquiv := by
  refine _root_.Equiv.ext fun ω ↦ ?_
  rw [Equiv.weylOrbitEquiv_comp, Equiv.trans_apply, Equiv.weylOrbitEquiv_eq_smul,
    (QuotientGroup.eq_one_iff w).mpr hw, one_smul]

end RootPairing
