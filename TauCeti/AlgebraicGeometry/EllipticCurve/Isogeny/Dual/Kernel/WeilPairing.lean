/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Range
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The Weil pairing on the kernels of dual isogenies

For an isogeny `φ : W₁ → W₂` of degree `n` invertible in a separably closed field `F`,
there is a nondegenerate bilinear pairing

`ker φ × ker φ̂ → Additive (rootsOfUnity n F)`.

It is characterized by `e_φ(P, φ R) = e_n(P, R)` for `R ∈ W₁[n]`. Every point of
`ker φ̂` has such a lift. The value is independent of the lift because `ker φ` is
isotropic for `e_n`: lift its first argument through `φ̂` and use the adjointness of
`φ` and `φ̂`. This kernel pairing is the coefficient pairing used in the local duality
of isogeny descent, unlike the restriction of `e_n` to `ker φ × ker φ`, which is zero.

Pairing in the first argument identifies `ker φ` with the group of `μ_n`-valued characters
of `ker φ̂` (`kerWeilPairing_bijective`). The image of the character of `P` has cardinality
equal to the order of `P` (`card_range_kerWeilPairing`), so this character is bijective
exactly when `P` has order `n` (`kerWeilPairing_apply_bijective_iff`).

Exchanging `φ` and `φ̂` along with the two kernel points inverts the value of the pairing
(`TauCeti.Isogeny.kerWeilPairing_dual`).

The construction uses the native point maps, the existing Weil pairing and its adjointness
under dual isogenies. No choice of bases or cyclicity of either kernel is required.
The maps `kerToTorsion` and `torsionToDualKer` are the native-point counterparts of
`TauCeti.Isogeny.kerCoeffToTorsionCoeff` and `TauCeti.Isogeny.torsionCoeffToDualKerCoeff`;
`TauCeti.Isogeny.torsionShortExact` in
`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion` packages their
sequence as discrete Galois modules. The pairing is defined on geometric points;
no Galois action is considered.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.8, the isogeny Weil pairing.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
-/

public section

noncomputable section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] [DecidableEq F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂)

variable [IsSepClosed F] (hd : (φ.degree : F) ≠ 0)

/-- The kernel of an isogeny is isotropic for the Weil pairing at its degree. -/
theorem weilPairing_eq_zero_of_pointMap_eq_zero
    {P R : Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ)}
    (hP : (Hom.ofIsogeny φ).pointMap P = 0)
    (hR : (Hom.ofIsogeny φ).pointMap R = 0) :
    weilPairing W₁ φ.degree hd P R = 0 := by
  have := φ.isSeparable_dual_of_degree_ne_zero hd
  obtain ⟨S, hS⟩ := φ.exists_dual_pointMap_eq_of_mem_ker
    ((Hom.mem_ker_pointMapHom_iff _ _).mpr hP)
  have h := φ.weilPairing_eq_weilPairing_dual φ.degree hd
    (S := R) (T := S) (S' := 0) (T' := P) hR hS
  have hz : weilPairing W₁ φ.degree hd R P = 0 := by
    simpa only [map_zero, AddMonoidHom.zero_apply] using h.symm
  rw [← neg_weilPairing, hz, neg_zero]

/-- **The isogeny Weil pairing** on the kernels of `φ` and `φ̂`. It is characterized by
`e_φ(P, φ R) = e_n(P, R)` on degree torsion, where `n = deg φ`. -/
def kerWeilPairing : (Hom.ofIsogeny φ).pointMapHom.ker →+
    (Hom.ofIsogeny φ.dual).pointMapHom.ker →+ Additive (rootsOfUnity φ.degree F) := by
  have := (φ.isSeparable_dual_and_self_iff.mpr hd).2
  let pairing := (weilPairing W₁ φ.degree hd).comp φ.kerToTorsion
  let vanishing (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
      φ.torsionToDualKer.ker ≤ (pairing P).ker := fun R hR ↦
    φ.weilPairing_eq_zero_of_pointMap_eq_zero hd
      (φ.pointMap_kerToTorsion P)
      ((φ.torsionToDualKer_eq_zero_iff R).mp hR)
  let lift := φ.torsionToDualKer.liftOfSurjective
    (G₃ := Additive (rootsOfUnity φ.degree F)) φ.torsionToDualKer_surjective
  refine { toFun := fun P ↦ lift ⟨pairing P, vanishing P⟩
           map_zero' := ?_
           map_add' := ?_ }
  · ext Q
    obtain ⟨R, rfl⟩ := φ.torsionToDualKer_surjective Q
    simp only [lift, AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply,
      map_zero, AddMonoidHom.zero_apply]
  · intro P P'
    ext Q
    obtain ⟨R, rfl⟩ := φ.torsionToDualKer_surjective Q
    simp only [lift, AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply,
      map_add, AddMonoidHom.add_apply]

/-- The characteristic formula for the kernel pairing, without choosing a lift. -/
@[simp]
theorem kerWeilPairing_torsionToDualKer
    (P : (Hom.ofIsogeny φ).pointMapHom.ker)
    (R : Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ)) :
    φ.kerWeilPairing hd P (φ.torsionToDualKer R) =
      weilPairing W₁ φ.degree hd (φ.kerToTorsion P) R := by
  simp only [kerWeilPairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply,
    AddMonoidHom.comp_apply]

/-- The characteristic formula determines the bilinear kernel pairing uniquely. -/
theorem kerWeilPairing_unique
    (e : (Hom.ofIsogeny φ).pointMapHom.ker →+
      (Hom.ofIsogeny φ.dual).pointMapHom.ker →+ Additive (rootsOfUnity φ.degree F))
    (he : ∀ P R, e P (φ.torsionToDualKer R) =
      weilPairing W₁ φ.degree hd (φ.kerToTorsion P) R) :
    e = φ.kerWeilPairing hd := by
  have := (φ.isSeparable_dual_and_self_iff.mpr hd).2
  apply AddMonoidHom.ext
  intro P
  apply AddMonoidHom.ext
  intro Q
  obtain ⟨R, rfl⟩ := φ.torsionToDualKer_surjective Q
  exact (he P R).trans (φ.kerWeilPairing_torsionToDualKer hd P R).symm

/-- The isogeny Weil pairing is nondegenerate in its first argument. -/
theorem kerWeilPairing_nondegenerate_left
    {P : (Hom.ofIsogeny φ).pointMapHom.ker}
    (hP : ∀ Q, φ.kerWeilPairing hd P Q = 0) : P = 0 := by
  have h := weilPairing_nondegenerate W₁ φ.degree hd
    (fun R ↦ (φ.kerWeilPairing_torsionToDualKer hd P R).symm.trans
      (hP (φ.torsionToDualKer R)))
  exact φ.kerToTorsion_injective (h.trans (map_zero φ.kerToTorsion).symm)

/-- The isogeny Weil pairing is nondegenerate in its second argument. -/
theorem kerWeilPairing_nondegenerate_right
    {Q : (Hom.ofIsogeny φ.dual).pointMapHom.ker}
    (hQ : ∀ P, φ.kerWeilPairing hd P Q = 0) : Q = 0 := by
  have := (φ.isSeparable_dual_and_self_iff.mpr hd).2
  obtain ⟨R, rfl⟩ := φ.torsionToDualKer_surjective Q
  -- `AddSubgroup.torsionBy` is the underlying subgroup of `Submodule.torsionBy ℤ`,
  -- so the torsion action and the Weil pairing use the same subtype of points.
  let T := (Hom.ofIsogeny φ).torsionLinearMap φ.degree R
  have hT_coe : (T : W₂.Point) = (Hom.ofIsogeny φ).pointMap R :=
    Hom.torsionLinearMap_apply _ φ.degree R
  have hT : T = 0 := weilPairing_nondegenerate W₂ φ.degree hd fun S ↦ by
    let P : (Hom.ofIsogeny φ).pointMapHom.ker :=
      ⟨(Hom.ofIsogeny φ.dual).pointMap S, φ.dual_pointMap_mem_ker_pointMapHom S⟩
    have h := φ.weilPairing_eq_weilPairing_dual φ.degree hd
      (S := R) (T := S) (S' := T)
      (T' := φ.kerToTorsion P) hT_coe.symm (by
        -- The underlying point of `P` is the dual image by its local definition.
        rw [coe_kerToTorsion])
    have hz : weilPairing W₁ φ.degree hd (φ.kerToTorsion P) R = 0 :=
      (φ.kerWeilPairing_torsionToDualKer hd P R).symm.trans (hQ P)
    rw [← neg_weilPairing W₁, hz, neg_zero] at h
    exact h
  apply Subtype.ext
  simp only [coe_torsionToDualKer, ← hT_coe, hT, AddSubgroup.coe_zero]

/-! ### Characters of the dual kernel -/

/-- Pairing in the first argument identifies the kernel with all `μ_n`-valued characters
of the dual kernel, where `n = deg φ`. Neither kernel needs to be cyclic. -/
theorem kerWeilPairing_bijective : Function.Bijective (φ.kerWeilPairing hd) := by
  obtain ⟨_, _⟩ := φ.isSeparable_dual_and_self_iff.mpr hd
  have : NeZero (φ.degree : F) := ⟨hd⟩
  have hcard := φ.dual.card_ker_pointMapHom_ofIsogeny.trans φ.degree_dual
  let e : Additive (rootsOfUnity φ.degree F) ≃+ ZMod φ.degree :=
    addEquivOfAddCyclicCardEq (by
      rw [Nat.card_congr Additive.toMul, HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_zmod])
  have hchars := e.natCard_addMonoidHom_zmod
    (M := (Hom.ofIsogeny φ.dual).pointMapHom.ker)
    (fun Q ↦ hcard ▸ card_nsmul_eq_zero')
  have := Nat.finite_of_card_ne_zero ((hchars.trans hcard).trans_ne φ.degree_ne_zero)
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · exact (injective_iff_map_eq_zero _).2 fun P hP ↦
      φ.kerWeilPairing_nondegenerate_left hd fun Q ↦ by rw [hP, AddMonoidHom.zero_apply]
  · rw [hchars, hcard, φ.card_ker_pointMapHom_ofIsogeny]

/-- The character of the dual kernel defined by `P` has image of order `ord(P)`. -/
theorem card_range_kerWeilPairing (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    Nat.card (φ.kerWeilPairing hd P).range = addOrderOf P := by
  rw [AddMonoidHom.card_range_eq_addOrderOf,
    addOrderOf_injective _ (φ.kerWeilPairing_bijective hd).1 P]

/-- Pairing with `P` is an isomorphism precisely when the order of `P` equals `deg φ`. -/
theorem kerWeilPairing_apply_bijective_iff (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    Function.Bijective (φ.kerWeilPairing hd P) ↔ addOrderOf P = φ.degree := by
  have := φ.isSeparable_dual_of_degree_ne_zero hd
  have : NeZero (φ.degree : F) := ⟨hd⟩
  have hcard := φ.dual.card_ker_pointMapHom_ofIsogeny.trans φ.degree_dual
  have := Nat.finite_of_card_ne_zero (hcard.trans_ne φ.degree_ne_zero)
  simp only [Nat.bijective_iff_surjective_and_card, ← AddMonoidHom.range_eq_top,
    ← AddSubgroup.card_eq_iff_eq_top, φ.card_range_kerWeilPairing hd, hcard,
    Nat.card_congr Additive.toMul, HasEnoughRootsOfUnity.natCard_rootsOfUnity, eq_self, and_true]

/-! ### The sign under duality -/

-- State the lift formula at an equal degree, so we can use it for the dual without
-- transporting the pairing, torsion points and roots of unity separately.
private theorem coe_kerWeilPairing_of_lift {n : ℕ} (hn : φ.degree = n)
    (P : (Hom.ofIsogeny φ).pointMapHom.ker)
    (Q : (Hom.ofIsogeny φ.dual).pointMapHom.ker)
    (R S : Submodule.torsionBy ℤ W₁.Point (n : ℤ))
    (hR : (R : W₁.Point) = P) (hS : (Hom.ofIsogeny φ).pointMap S = Q) :
    letI : NeZero n := hn ▸ (inferInstance : NeZero φ.degree)
    (φ.kerWeilPairing hd P Q).toMul.val =
      (weilPairing W₁ n (by rwa [← hn]) R S).toMul.val := by
  subst n
  have h₁ : R = φ.kerToTorsion P := Subtype.ext (hR.trans (φ.coe_kerToTorsion P).symm)
  have h₂ : φ.torsionToDualKer S = Q := Subtype.ext ((φ.coe_torsionToDualKer S).trans hS)
  rw [h₁, ← h₂, kerWeilPairing_torsionToDualKer]

/-- Dualizing the isogeny and swapping the two kernel points inverts the pairing.
We compare values in `Fˣ` since the degrees agree by `degree_dual`. -/
theorem kerWeilPairing_dual (P : (Hom.ofIsogeny φ).pointMapHom.ker)
    (Q : (Hom.ofIsogeny φ.dual).pointMapHom.ker) :
    (φ.dual.kerWeilPairing (by rwa [degree_dual]) Q
      ⟨P.val, by rw [dual_dual]; exact P.property⟩).toMul.val =
        (φ.kerWeilPairing hd P Q).toMul.val⁻¹ := by
  obtain ⟨_, _⟩ := φ.isSeparable_dual_and_self_iff.mpr hd
  obtain ⟨R, rfl⟩ := φ.torsionToDualKer_surjective Q
  obtain ⟨S, hS⟩ := φ.exists_dual_pointMap_eq_of_mem_ker P.property
  -- `AddSubgroup.torsionBy` and `Submodule.torsionBy ℤ` have the same points here too.
  let T := (Hom.ofIsogeny φ).torsionLinearMap φ.degree R
  have hT : (T : W₂.Point) = (Hom.ofIsogeny φ).pointMap R :=
    Hom.torsionLinearMap_apply _ φ.degree R
  rw [φ.dual.coe_kerWeilPairing_of_lift (by rwa [degree_dual]) φ.degree_dual _ _ T S
        (hT.trans (φ.coe_torsionToDualKer R).symm) hS,
    φ.weilPairing_eq_weilPairing_dual φ.degree hd (S := R) (T' := φ.kerToTorsion P)
      hT.symm (hS.trans (φ.coe_kerToTorsion P).symm),
    kerWeilPairing_torsionToDualKer, ← neg_weilPairing W₁, toMul_neg, Subgroup.coe_inv]

end TauCeti.Isogeny
