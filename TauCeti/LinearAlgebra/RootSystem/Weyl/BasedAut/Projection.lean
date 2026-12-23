/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut

/-!
# The based part of an automorphism of a root pairing

Let `b` be a base of a finite reduced crystallographic root pairing `P` over a characteristic-zero
domain. The Weyl group is normal in `P.Aut` and complements the based automorphisms
(`RootPairing.Base.isComplement'_weylGroup_basedAut`), so each automorphism `g` agrees with exactly
one based automorphism up to the Weyl group, and sending `g` to it is a homomorphism
`RootPairing.Base.basedPart : P.Aut →* b.basedAut`.

This is how a Galois action on the root datum of a maximal torus, which need not preserve any base,
gives an action on the based root datum.

## Main definitions

* `RootPairing.Base.basedPart`: the based automorphism equal to a given one up to the Weyl group.

## Main results

* `RootPairing.Base.exists_weylGroup_mul_eq_basedPart`: the based part of `g` is `w g` for some
  Weyl-group element `w`.
* `RootPairing.Base.basedPart_eq_iff`: it is the only based automorphism of that form.
* `RootPairing.Base.ker_basedPart`: the automorphisms with trivial based part are the Weyl group.

## References

* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, Lemma 6.7.1
  and Proposition 6.7.2.
-/

public section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)

/-- **The based part** of an automorphism: the based automorphism which agrees with it up to the
Weyl group. -/
noncomputable def basedPart : P.Aut →* b.basedAut :=
  SemidirectProduct.rightHom.comp b.semidirectProductMulEquiv.symm.toMonoidHom

/-- The based part of `g` is `w g` for some element `w` of the Weyl group. -/
theorem exists_weylGroup_mul_eq_basedPart (g : P.Aut) :
    ∃ w ∈ P.weylGroup, w * g = b.basedPart g :=
  ⟨_, P.weylGroup.inv_mem (b.semidirectProductMulEquiv.symm g).left.property,
    (b.coe_semidirectProductMulEquiv_symm_right g).symm⟩

/-- **The based part of `g` is the only based automorphism of the form `w g`** with `w` in the Weyl
group. -/
theorem basedPart_eq_iff {g : P.Aut} {δ : b.basedAut} :
    b.basedPart g = δ ↔ ∃ w ∈ P.weylGroup, w * g = δ := by
  refine ⟨fun h ↦ h ▸ b.exists_weylGroup_mul_eq_basedPart g, fun ⟨w, hw, h⟩ ↦ ?_⟩
  have hg : g = ((⟨w, hw⟩⁻¹ : P.weylGroup) : P.Aut) * δ := by
    rw [← h, Subgroup.coe_inv, inv_mul_cancel_left]
  rw [hg]
  exact congrArg SemidirectProduct.right (semidirectProductMulEquiv_symm_mul _ δ)

/-- A based automorphism is its own based part. -/
@[simp]
theorem basedPart_coe (δ : b.basedAut) : b.basedPart δ = δ :=
  b.basedPart_eq_iff.mpr ⟨1, one_mem _, one_mul _⟩

/-- An automorphism has trivial based part exactly when it lies in the Weyl group. -/
@[simp]
theorem ker_basedPart : b.basedPart.ker = P.weylGroup := by
  ext g
  rw [MonoidHom.mem_ker, basedPart_eq_iff]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [Subgroup.coe_one] at h
    exact eq_inv_of_mul_eq_one_right h ▸ P.weylGroup.inv_mem hw
  · exact fun hg ↦ ⟨g⁻¹, P.weylGroup.inv_mem hg, by rw [inv_mul_cancel, Subgroup.coe_one]⟩

end RootPairing.Base
