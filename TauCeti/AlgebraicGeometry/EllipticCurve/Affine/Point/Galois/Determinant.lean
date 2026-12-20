/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import TauCeti.FieldTheory.Galois.FixedField

/-!
# The determinant of the Galois action on elliptic curve torsion

For an elliptic curve `W` over `F` and a separably closed extension `K` containing a primitive
`n`-th root of unity `ζ`, the determinant on `W(K)[n]` is the cyclotomic character modulo `n`.
The Galois image over `F(ζ)` therefore consists of exactly the determinant-one elements of the
image over `F`. In particular, a mod-three image containing `SL₂(𝔽₃)` restricts to precisely
`SL₂(𝔽₃)` over the field of cube roots of unity.

The determinant calculation combines `WeierstrassCurve.weilPairing_torsionGaloisAction` with
`TauCeti.Isogeny.det_eq_of_weilPairing_eq_smul`.

## References

* N. Freitas, B. V. Le Hung and S. Siksek, *Elliptic curves over real quadratic fields are
  modular*, Invent. Math. 201 (2015), Proposition 4.1.
-/

public section

open IntermediateField

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsSepClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} [NeZero n] {ζ : K}

/-- The determinant of the Galois representation on `W(K)[n]` is the exponent by which the
automorphism acts on a primitive `n`-th root of unity. -/
theorem det_torsionGaloisRepresentation (hζ : IsPrimitiveRoot ζ n) (σ : K ≃ₐ[F] K) :
    LinearMap.det (W.torsionGaloisRepresentation K n σ) = (hζ.autToPow F σ : ZMod n) := by
  refine TauCeti.Isogeny.det_eq_of_weilPairing_eq_smul hζ.neZero'.out fun P Q ↦ ?_
  rw [torsionGaloisRepresentation_apply, torsionGaloisRepresentation_apply,
    weilPairing_torsionGaloisAction, IsPrimitiveRoot.autToPow_eq_modularCyclotomicCharacter]
  -- On the additive copy of the roots of unity, scalar multiplication is exponentiation.
  rw [← ZMod.natCast_zmod_val (modularCyclotomicCharacter K hζ.card_rootsOfUnity
    σ.toRingEquiv : ZMod n), Nat.cast_smul_eq_nsmul]
  refine Additive.toMul.injective <| Subtype.val_injective <| Units.val_injective ?_
  rw [toMul_ofMul, toMul_nsmul, restrictRootsOfUnity_coe_apply,
    SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
  exact modularCyclotomicCharacter.spec K hζ.card_rootsOfUnity σ.toRingEquiv
    (TauCeti.Isogeny.weilPairing _ n hζ.neZero'.out P Q).toMul.property

/-- After adjoining a primitive `n`-th root of unity, the image on `W(K)[n]` is the original
image intersected with the determinant-one endomorphisms. -/
theorem image_torsionGaloisRepresentation_fixingSubgroup_adjoin (hζ : IsPrimitiveRoot ζ n) :
    W.torsionGaloisRepresentation K n '' (F⟮ζ⟯.fixingSubgroup : Set (K ≃ₐ[F] K)) =
      Set.range (W.torsionGaloisRepresentation K n) ∩ {g | LinearMap.det g = 1} := by
  rw [Set.inter_comm, ← Set.image_preimage_eq_inter_range]
  congr 1
  ext σ
  simp [W.det_torsionGaloisRepresentation hζ, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]

end WeierstrassCurve
