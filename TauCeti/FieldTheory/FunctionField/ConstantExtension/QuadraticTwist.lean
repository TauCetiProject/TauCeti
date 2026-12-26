/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.RingTheory.TensorProduct.QuadraticTwist
import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.GaloisDescent
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Place
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.RingTheory.TensorProduct.FractionRing
import TauCeti.RingTheory.Valuation.Root.Monic

/-!
# Quadratic twists of function fields

Let `F / k` be an algebraic function field with exact constant field `k`, let `w` be an involution
of `F` over `k`, and let `δ` be a sign character of a finite Galois extension `M / k`. The
quadratic twist `F^δ` of `F` by `w` along `δ` (`AlgEquiv.quadraticTwist`) is then the function
field of a curve over `k`, the twist of the curve of `F` by the cocycle of `δ` with values in
`{1, w}`. The two function fields have the same constant field extension `F ⊗[k] M` to `M`, so
the twist again has exact constant field `k`, and it has the same genus as `F`. If `w` fixes a
rational place of `F`, then the twist has a rational place as well.

The twist is constructed as a subalgebra of `F ⊗[k] M`, which is a field by
`AlgEquiv.isField_quadraticTwist_of_isIntegrallyClosedIn`. The invariants are stated for a field
`E` with an isomorphism from `E` to the twist, so that they apply to every model of it.

## Main results

* `AlgEquiv.isField_quadraticTwist_of_isIntegrallyClosedIn`: the twist is a field.
* `TauCeti.IsFunctionField.of_algEquiv_quadraticTwist`: it is an algebraic function field.
* `IsIntegrallyClosedIn.of_algEquiv_quadraticTwist`: its field of constants is `k`.
* `TauCeti.genus_eq_of_algEquiv_quadraticTwist`: twisting preserves the genus.
* `AlgEquiv.exists_degree_eq_one_of_algEquiv_quadraticTwist`: a rational place `P` fixed by `w`
  gives a rational place of the twist, the only one lying over `P`.
* `AlgEquiv.ord_symm_eq_ord_of_algEquiv_quadraticTwist`: a `w`-invariant function has the same
  order at `P` as at a place of the twist lying over `P`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.6.
-/

public section

open TauCeti IntermediateField
open scoped TensorProduct

variable {k F M : Type*} [Field k] [Field F] [Algebra k F] [Field M] [Algebra k M]
  (w : F ≃ₐ[k] F) (hw : w * w = 1) (δ : (M ≃ₐ[k] M) →* ℤˣ)

/-- If `k` is the exact constant field of `F` and `M / k` is separable, every quadratic twist of
`F` along a character of `M / k` is a field. -/
theorem AlgEquiv.isField_quadraticTwist_of_isIntegrallyClosedIn [Algebra.IsSeparable k M]
    (hex : IsIntegrallyClosedIn k F) : IsField (w.quadraticTwist hw δ) := by
  exact w.isField_quadraticTwist hw δ (isField_tensorProduct_of_isIntegrallyClosedIn hex M)

variable {E : Type*} [Field E] [Algebra k E] (e : E ≃ₐ[k] w.quadraticTwist hw δ)

include e in
/-- **A quadratic twist of a function field is a function field**, as soon as it is a field. -/
theorem TauCeti.IsFunctionField.of_algEquiv_quadraticTwist [FiniteDimensional k M]
    (hF : IsFunctionField k F) : IsFunctionField k E := by
  -- A residue field `Q` of `F ⊗[k] M` is finite over `F` and algebraic over the twist.
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (F ⊗[k] M)
  let _ : Field (F ⊗[k] M ⧸ I) := Ideal.Quotient.field I
  have hQ : IsFunctionField k (F ⊗[k] M ⧸ I) := hF.finite_extension
  let i : E →ₐ[k] F ⊗[k] M ⧸ I :=
    (Ideal.Quotient.mkₐ k I).comp ((w.quadraticTwist hw δ).val.comp e.toAlgHom)
  let _ : Algebra E (F ⊗[k] M ⧸ I) := i.toRingHom.toAlgebra
  have : IsScalarTower k E (F ⊗[k] M ⧸ I) := .of_algebraMap_eq fun c ↦ (i.commutes c).symm
  have hi (x : E) :
      algebraMap E (F ⊗[k] M ⧸ I) x = Ideal.Quotient.mk I (e x : F ⊗[k] M) := by
    simp [i, RingHom.algebraMap_toAlgebra]
  have := w.isIntegral_quadraticTwist hw δ
  have : Algebra.IsIntegral E (F ⊗[k] M ⧸ I) := ⟨fun q ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine (Algebra.IsIntegral.isIntegral (R := w.quadraticTwist hw δ) z).map_of_comp_eq
      e.symm.toRingHom (Ideal.Quotient.mk I) (RingHom.ext fun x ↦ (hi (e.symm x)).trans ?_)
    rw [e.apply_symm_apply, RingHom.comp_apply, Subalgebra.algebraMap_apply]⟩
  exact hQ.of_isAlgebraic_top

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- A model of the twist is isomorphic to the fixed field of the twisted action. -/
private noncomputable def equivFixedField (h : IsField (F ⊗[k] M)) :
    letI := h.toField
    E ≃ₐ[k] fixedField (w.quadraticTwistAction hw δ).range :=
  letI := h.toField
  e.trans (Subalgebra.equivOfEq _ _ (w.toSubalgebra_fixedField_quadraticTwistAction hw δ h).symm)

/-- The identification with the fixed field is `e`, seen in `F ⊗[k] M`. -/
private theorem algebraMap_equivFixedField (h : IsField (F ⊗[k] M)) (x : E) :
    letI := h.toField
    algebraMap (fixedField (w.quadraticTwistAction hw δ).range) (F ⊗[k] M)
      (equivFixedField w hw δ e h x) = e x := by
  let _ := h.toField
  rw [equivFixedField, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    IntermediateField.algebraMap_apply]

include e in
/-- **A quadratic twist has the same exact constant field.** -/
theorem IsIntegrallyClosedIn.of_algEquiv_quadraticTwist [IsGalois k M]
    (hex : IsIntegrallyClosedIn k F) :
    IsIntegrallyClosedIn k E := by
  have h := isField_tensorProduct_of_isIntegrallyClosedIn hex M
  let _ : Field (F ⊗[k] M) := h.toField
  have hexM : IsIntegrallyClosedIn M (F ⊗[k] M) := hex.of_constantCompositum_eq_top
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k))
  exact (equivFixedField w hw δ e h).symm.isIntegrallyClosedIn.mp
    (GaloisDescent.isIntegrallyClosedIn_fixedField (w.quadraticTwistAction_algebraMap hw δ) hexM)

include e in
/-- **Quadratic twists preserve the genus.** -/
theorem TauCeti.genus_eq_of_algEquiv_quadraticTwist [IsGalois k M] [FiniteDimensional k M]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) : genus k E = genus k F := by
  have h := isField_tensorProduct_of_isIntegrallyClosedIn hex M
  let _ : Field (F ⊗[k] M) := h.toField
  let e' := equivFixedField w hw δ e h
  -- Both function fields have the genus of the common constant field extension `F ⊗[k] M`.
  have hE : genus k E = genus k (fixedField (w.quadraticTwistAction hw δ).range) :=
    genus_eq_of_ringEquiv (RingEquiv.refl k) e'.symm.toRingEquiv (by simp)
  rw [hE, ← genus_eq_genus_of_constantCompositum_eq_top (k' := M) (F' := F ⊗[k] M)
      (.of_algEquiv_quadraticTwist w hw δ (e'.symm.trans e) hF)
      (.of_algEquiv_quadraticTwist w hw δ (e'.symm.trans e) hex)
      (GaloisDescent.constantCompositum_fixedField_eq_top (w.quadraticTwistAction_algebraMap hw δ)),
    genus_eq_genus_of_constantCompositum_eq_top hF hex
      (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k))]

/-- An element `z` of the twist is regular at the place of `E` below a place `Q'` of `F ⊗[k] M`
exactly when it is regular at `Q'`. -/
private theorem valuation_map_restrict_le_one_iff (h : IsField (F ⊗[k] M))
    [Algebra.IsIntegral (letI := h.toField; fixedField (w.quadraticTwistAction hw δ).range)
      (F ⊗[k] M)] (Q' : letI := h.toField; Place M (F ⊗[k] M)) (z : w.quadraticTwist hw δ) :
    letI := h.toField
    ((Q'.restrict k _).map (equivFixedField w hw δ e h).symm).valuation (e.symm z) ≤ 1 ↔
      Q'.valuation (z : F ⊗[k] M) ≤ 1 := by
  let _ := h.toField
  rw [Place.valuation_map, AlgEquiv.symm_symm, ← Place.mem_integers_iff,
    Place.mem_integers_restrict_iff, algebraMap_equivFixedField, e.apply_symm_apply,
    Place.mem_integers_iff]

/-- Let `w` fix the place `P` of `F`. If a place `Q` of the twist is regular at the `w`-invariant
functions `x ⊗ 1` exactly when `P` is regular at `x`, then `Q` lies below a place of `F ⊗[k] M`
over `P`. -/
private theorem exists_integers_comap_eq_and_map_restrict_eq [FiniteDimensional k M]
    (hF : IsFunctionField k F) {P : Place k F} (hwP : w • P = P) (h : IsField (F ⊗[k] M))
    [Algebra.IsIntegral (letI := h.toField; fixedField (w.quadraticTwistAction hw δ).range)
      (F ⊗[k] M)] {Q : Place k E}
    (hQ : ∀ (z : w.quadraticTwist hw δ) (x : F), (z : F ⊗[k] M) = x ⊗ₜ[k] 1 →
      (Q.valuation (e.symm z) ≤ 1 ↔ P.valuation x ≤ 1)) :
    letI := h.toField
    ∃ Q' : Place M (F ⊗[k] M), Q'.integers.comap (algebraMap F (F ⊗[k] M)) = P.integers ∧
      (Q'.restrict k _).map (equivFixedField w hw δ e h).symm = Q := by
  let _ := h.toField
  have hA : IsFunctionField M (F ⊗[k] M) := hF.finite_extension.of_isAlgebraic
  obtain ⟨Q', hQ' : Q'.restrict k _ = _⟩ :=
    Place.restrict_surjective (k := k) hA (Q.map (equivFixedField w hw δ e h))
  have hres : (Q'.restrict k _).map (equivFixedField w hw δ e h).symm = Q := by
    rw [hQ', Place.map_symm_map]
  refine ⟨Q', ?_, hres⟩
  -- A `w`-invariant function regular at `P` is regular at `Q'`.
  have hinv {x : F} (hx : w x = x) (hxP : P.valuation x ≤ 1) :
      Q'.valuation (algebraMap F (F ⊗[k] M) x) ≤ 1 := by
    have hz := (hQ ⟨_, w.tmul_one_mem_quadraticTwist hw δ hx⟩ x rfl).mpr hxP
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    rwa [← hres, valuation_map_restrict_le_one_iff] at hz
  have hw' (x : F) : w (w x) = x := by rw [← AlgEquiv.mul_apply, hw, AlgEquiv.one_apply]
  suffices hP : Q'.restrict k F = P by rw [Place.integers_comap_restrict k F, hP]
  refine (Place.restrict_eq_iff_integers_le k F Q' P).mpr fun x hx ↦ ?_
  rw [Place.mem_integers_iff] at hx ⊢
  -- A function `x` regular at `P` is a root of `X ^ 2 - (x + w x) X + x (w x)`.
  have hwx : P.valuation (w x) ≤ 1 := by
    simpa only [hwP] using (Place.valuation_smul_apply w P x).trans_le hx
  have hadd := hinv (x := x + w x) (by rw [map_add, hw', add_comm]) (P.valuation.map_add_le hx hwx)
  have hmul := hinv (x := x * w x) (by rw [map_mul, hw', mul_comm])
    (by simpa using mul_le_one hx hwx)
  exact Q'.valuation.le_one_of_root_quadratic ((Q'.valuation.map_neg _).trans_le hadd) hmul
    (by rw [map_add, map_mul]; ring)

include e in
/-- **A twist by an involution fixing a rational place has a rational place.** Let `M / k` be a
finite Galois extension. If `w` fixes a place `P` of degree one of `F`, then every model `E` of the
quadratic twist of `F` by `w` along a sign character of `M / k` has a place `Q` of degree one lying
over `P`. It is the only place at which a `w`-invariant function `x` of `F`, viewed in the twist as
`x ⊗ 1`, is regular exactly when it is regular at `P`. -/
theorem AlgEquiv.exists_degree_eq_one_of_algEquiv_quadraticTwist [IsGalois k M]
    [FiniteDimensional k M] (hF : IsFunctionField k F) {P : Place k F} (hP : P.degree = 1)
    (hwP : w • P = P) :
    ∃ Q : Place k E, Q.degree = 1 ∧ ∀ Q₁ : Place k E, Q₁ = Q ↔
      ∀ (z : w.quadraticTwist hw δ) (x : F), (z : F ⊗[k] M) = x ⊗ₜ[k] 1 →
        (Q₁.valuation (e.symm z) ≤ 1 ↔ P.valuation x ≤ 1) := by
  have h := isField_tensorProduct_of_isIntegrallyClosedIn
    (P.isIntegrallyClosedIn_of_degree_eq_one hP) M
  let _ : Field (F ⊗[k] M) := h.toField
  have H := linearDisjoint_of_isFractionRing_tensorProduct (k := k) (F := F) (K := M)
    (Q := F ⊗[k] M)
  have hcomp := constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (F := F)
    (K := M) (Q := F ⊗[k] M)
  -- The place `Q'` of `F ⊗[k] M` over `P` restricts to a rational place of the fixed field.
  obtain ⟨Q', hQ', -⟩ := Place.existsUnique_integers_comap_eq_of_degree_eq_one hF H hcomp hP
  have hPw (a : F) : P.valuation (w a) = P.valuation a := by
    simpa only [hwP] using Place.valuation_smul_apply w P a
  -- The twisted action fixes `Q'`, the only place over `P`, because its `F`-part fixes `P`.
  have hinv (g : M ≃ₐ[k] M) (z : F ⊗[k] M) :
      Q'.valuation (w.quadraticTwistAction hw δ g z) = Q'.valuation z := by
    refine Place.valuation_apply_of_equivOfRingEquiv_eq_self (σ := g.toRingEquiv)
      (τ := (w.quadraticTwistAction hw δ g).toRingEquiv)
      (h := fun c ↦ w.quadraticTwistAction_algebraMap hw δ g c) ?_ z
    refine Place.equivOfRingEquiv_eq_self_of_degree_eq_one_of_integers_comap_eq H hcomp _
      (u := (if δ g = 1 then 1 else w : F ≃ₐ[k] F).toRingEquiv) (fun a ↦ ?_) (fun a ↦ ?_) hP hQ'
    · by_cases hg : δ g = 1 <;> simp [Algebra.TensorProduct.algebraMap_apply, hg]
    · split_ifs <;> simp [hPw]
  have hρ := w.quadraticTwistAction_algebraMap hw δ
  have : Algebra.IsAlgebraic (fixedField (w.quadraticTwistAction hw δ).range) (F ⊗[k] M) :=
    isAlgebraic_of_constantCompositum_eq_top (k := k)
      (GaloisDescent.constantCompositum_fixedField_eq_top hρ)
  refine ⟨(Q'.restrict k _).map (equivFixedField w hw δ e h).symm, ?_, fun Q₁ ↦
    ⟨?_, fun hQ₁ ↦ ?_⟩⟩
  · rw [Place.degree_map]
    exact GaloisDescent.degree_restrict_fixedField_eq_one hρ
      (Place.degree_eq_one_of_degree_eq_one_of_integers_comap_eq H hcomp hP hQ') hinv
  · rintro rfl z x hz
    have hx : algebraMap F (F ⊗[k] M) x = x ⊗ₜ[k] 1 := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    rw [valuation_map_restrict_le_one_iff, hz, ← hx, ← Place.mem_integers_iff,
      ← ValuationSubring.mem_comap, hQ', Place.mem_integers_iff]
  · obtain ⟨Q₁', hQ₁', rfl⟩ :=
      exists_integers_comap_eq_and_map_restrict_eq w hw δ e hF hwP h hQ₁
    rw [Place.eq_of_degree_eq_one_of_integers_comap_eq H hcomp hP hQ₁' hQ']

/-- **Twisting preserves the orders of invariant functions.** Let `w` fix the place `P` of `F`, and
let `Q` be a place of a model `E` of the quadratic twist lying over `P`: a `w`-invariant function
`x` of `F`, viewed in the twist as `x ⊗ 1`, is regular at `Q` exactly when it is regular at `P`.
Then `x` has the same order at `Q` as at `P`. -/
theorem AlgEquiv.ord_symm_eq_ord_of_algEquiv_quadraticTwist [IsGalois k M] [FiniteDimensional k M]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : Place k F} (hwP : w • P = P)
    {Q : Place k E} (hQ : ∀ (z : w.quadraticTwist hw δ) (x : F), (z : F ⊗[k] M) = x ⊗ₜ[k] 1 →
      (Q.valuation (e.symm z) ≤ 1 ↔ P.valuation x ≤ 1))
    {z : w.quadraticTwist hw δ} {x : F} (hz : (z : F ⊗[k] M) = x ⊗ₜ[k] 1) :
    Q.ord (e.symm z) = P.ord x := by
  have h := isField_tensorProduct_of_isIntegrallyClosedIn hex M
  let _ : Field (F ⊗[k] M) := h.toField
  have hcomp := GaloisDescent.constantCompositum_fixedField_eq_top
    (w.quadraticTwistAction_algebraMap hw δ)
  have : Algebra.IsAlgebraic (fixedField (w.quadraticTwistAction hw δ).range) (F ⊗[k] M) :=
    isAlgebraic_of_constantCompositum_eq_top (k := k) hcomp
  obtain ⟨Q', hQ', rfl⟩ := exists_integers_comap_eq_and_map_restrict_eq w hw δ e hF hwP h hQ
  -- Both `F` and the twist have the constant field extension `F ⊗[k] M`, which is unramified.
  have hP := (Place.ramificationIdx_pos_and_ord_algebraMap_eq_of_integers_comap_eq hQ').2 x
  have hE := Place.ord_algebraMap_restrict k (fixedField (w.quadraticTwistAction hw δ).range) Q'
    (equivFixedField w hw δ e h (e.symm z))
  rw [Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k)
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k)), Nat.cast_one, one_mul,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply] at hP
  rw [Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) hcomp, Nat.cast_one,
    one_mul, algebraMap_equivFixedField, e.apply_symm_apply, hz, hP] at hE
  rw [Place.ord_map, AlgEquiv.symm_symm, hE]
