/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.CyclicTwo
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.QuadraticGalois
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Tower
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Conjugation
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic

/-!
# Complex conjugation in the ring class tower

Let `O ⊆ O'` be orders in an imaginary quadratic field `K`, with ring class fields `H ⊇ H'`.
Arithmetic Artin reciprocity describes restriction over `K` by extension of Picard classes.
Here we compare restriction over `ℚ` with the same map, keeping track of complex conjugation.

* `ringClassDihedralEquivOfLift` and `restrictNormalHom_ringClassDihedralEquivOfLift`
  work over any quadratic field with compatible involutive lifts of its nontrivial automorphism.
  `restrictNormalHom_conj_of_ringClassField_of_exists_ne` needs only that each lift moves
  some element of the base field.
* `ringClassDihedralEquiv` identifies `Gal(H/ℚ)` with the generalized dihedral group of
  `Pic O`. Its two factors act by `ringClassArtinEquiv` and a supplied complex conjugation.
* `restrictNormalHom_ringClassDihedralEquiv` computes restriction on both coordinates.
  Along any `K`-embedding of `H'` into `H`, using the induced complex embedding on `H'`, it
  extends the ideal class and preserves the second coordinate. This applies in particular to
  orders of conductors `d` and `c` with `c ∣ d`.
* `restrictNormalHom_conj_of_ringClassField` compares the conjugation actions on
  `Gal(H/K)` and `Gal(H'/K)`. These actions agree under restriction even if the two complex
  embeddings are chosen independently, since both act by inversion.

The distinction matters for CM points. A choice of complex conjugation determines a reflection
in the dihedral group, whereas its action on the subgroup of Artin symbols is canonical.

## References

* B. H. Gross, *Heegner points on X₀(N)*, §I.4, (4.1)–(4.2).
* D. A. Cox, *Primes of the Form x² + ny²*, §9, Lemma 9.3.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open SemidirectProduct

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]
  {O O' : NumberFieldOrder K} (hK : Module.finrank ℚ K = 2)
  {τ : Gal(ringClassField O/ℚ)}
  (hm : ∃ x : K, τ (algebraMap K (ringClassField O) x) ≠ algebraMap K (ringClassField O) x)
  (hsq : τ ^ 2 = 1)

-- The lift and its two cases adapt the proof of rootsOfUnitySemidirectAut in
-- TauCeti/Algebra/Octonion/Centralizer.lean at 38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99.
-- Here the inversion relation comes from ring class reciprocity.
private def ringClassDihedralHom :
    Pic O ⋊[inversionAction (Pic O)] Multiplicative (ZMod 2) →* Gal(ringClassField O/ℚ) :=
  SemidirectProduct.lift
    ((AlgEquiv.restrictScalarsHom ℚ).comp (ringClassArtinEquiv O).toMonoidHom)
    ((zmodMonoidHomEquiv 2 _).symm
      ⟨τ, hsq⟩)
    fun s ↦ by
      refine MonoidHom.ext fun x ↦ ?_
      rcases s.eq_one_or_eq_ofAdd_one with rfl | rfl
      · simp
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, inversionAction_ofAdd_one,
          MulEquiv.inv_apply, map_inv, MulAut.conj_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one,
          AlgEquiv.restrictScalarsHom_apply]
        exact (mul_restrictScalars_mul_inv_eq_of_ringClassField hK hm _).symm

private theorem ringClassDihedralHom_apply
    (x : Pic O ⋊[inversionAction (Pic O)] Multiplicative (ZMod 2)) :
    ringClassDihedralHom hK hm hsq x =
      (ringClassArtinEquiv O x.left).restrictScalars ℚ * if x.right = 1 then 1 else τ := by
  obtain ⟨a, s⟩ := x
  rcases s.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
    simp [mk_eq_inl_mul_inr, ringClassDihedralHom, Ne.symm one_ne_ofAdd_one,
      -zmodMonoidHomEquiv_symm_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]

private theorem ringClassDihedralHom_bijective :
    Function.Bijective (ringClassDihedralHom hK hm hsq) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
    rw [ringClassDihedralHom_apply] at hx
    split at hx
    · rename_i hs
      rw [mul_one] at hx
      rw [← AlgEquiv.restrictScalarsHom_apply] at hx
      have ha := (map_eq_one_iff _ (AlgEquiv.restrictScalarsHom_injective ℚ)).mp hx
      exact SemidirectProduct.ext ((ringClassArtinEquiv O).map_eq_one_iff.mp ha) hs
    · obtain ⟨y, hy⟩ := hm
      have he := inv_eq_of_mul_eq_one_right hx
      rw [← he] at hy
      exact (hy (((ringClassArtinEquiv O x.left)⁻¹).commutes y)).elim
  · let := isGalois_ringClassField_of_finrank_eq_two O hK
    have htwo : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    rw [SemidirectProduct.card, htwo, IsGalois.card_aut_eq_finrank,
      ← Module.finrank_mul_finrank ℚ K, hK, finrank_ringClassField, Nat.mul_comm]

/-- The generalized dihedral description of the rational Galois group of a ring class field.
The cyclic factor of order two is split by the supplied involutive lift. -/
def ringClassDihedralEquivOfLift :
    Pic O ⋊[inversionAction (Pic O)] Multiplicative (ZMod 2) ≃* Gal(ringClassField O/ℚ) :=
  MulEquiv.ofBijective _ (ringClassDihedralHom_bijective hK hm hsq)

/-- In dihedral coordinates an automorphism is an Artin symbol, optionally followed on the
right by the chosen lift. -/
theorem ringClassDihedralEquivOfLift_apply
    (x : Pic O ⋊[inversionAction (Pic O)] Multiplicative (ZMod 2)) :
    ringClassDihedralEquivOfLift hK hm hsq x =
      (ringClassArtinEquiv O x.left).restrictScalars ℚ * if x.right = 1 then 1 else τ := by
  rw [ringClassDihedralEquivOfLift, MulEquiv.ofBijective_apply, ringClassDihedralHom_apply]

/-- The first factor acts by arithmetic Artin reciprocity. -/
@[simp]
theorem ringClassDihedralEquivOfLift_inl (x : Pic O) :
    ringClassDihedralEquivOfLift hK hm hsq (inl x) =
      (ringClassArtinEquiv O x).restrictScalars ℚ := by
  simp [ringClassDihedralEquivOfLift_apply]

/-- The generator of the second factor acts by the specified lift. -/
@[simp]
theorem ringClassDihedralEquivOfLift_inr_ofAdd_one :
    ringClassDihedralEquivOfLift hK hm hsq (inr (.ofAdd 1)) = τ := by
  simp [ringClassDihedralEquivOfLift_apply, Ne.symm one_ne_ofAdd_one,
    ← AlgEquiv.restrictScalarsHom_apply]

variable {τ' : Gal(ringClassField O'/ℚ)}

/-- **Restriction of dihedral coordinates.** For compatible lifts,
restriction over the rationals extends the Picard class and keeps the reflection coordinate. -/
theorem restrictNormalHom_ringClassDihedralEquivOfLift (h : O.toSubalgebra ≤ O'.toSubalgebra)
    (i : ringClassField O' →ₐ[K] ringClassField O)
    (hm' : ∃ x : K, τ' (algebraMap K (ringClassField O') x) ≠ algebraMap K (ringClassField O') x)
    (hsq' : τ' ^ 2 = 1)
    (hc : letI := isGalois_ringClassField_of_finrank_eq_two O' hK
          (i.restrictScalars ℚ).restrictNormalHom τ = τ')
    (x : Pic O ⋊[inversionAction (Pic O)] Multiplicative (ZMod 2)) :
    letI := isGalois_ringClassField_of_finrank_eq_two O' hK
    (i.restrictScalars ℚ).restrictNormalHom (ringClassDihedralEquivOfLift hK hm hsq x) =
      ringClassDihedralEquivOfLift hK hm' hsq' ⟨(Hom.ofLE h).mapPic x.left, x.right⟩ := by
  let := isGalois_ringClassField_of_finrank_eq_two O' hK
  have ha : (i.restrictScalars ℚ).restrictNormalHom
      ((ringClassArtinEquiv O x.left).restrictScalars ℚ) =
      (ringClassArtinEquiv O' ((Hom.ofLE h).mapPic x.left)).restrictScalars ℚ := by
    -- With this algebra structure, algebraMap on the two fields evaluates to i. This
    -- identifies the map in restrictNormal_commutes with the given embedding.
    let := i.toAlgebra
    have : IsScalarTower K (ringClassField O') (ringClassField O) :=
      IsScalarTower.of_algebraMap_eq fun y ↦ (i.commutes y).symm
    rw [← restrictNormalHom_ringClassArtinEquiv h,
      AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
    refine (AlgHom.restrictNormalHom_eq_iff _).mpr fun y ↦ ?_
    simp only [AlgEquiv.restrictScalars_apply, AlgHom.restrictScalars_apply]
    exact (AlgEquiv.restrictNormal_commutes _ (ringClassField O') y).symm
  rw [ringClassDihedralEquivOfLift_apply, ringClassDihedralEquivOfLift_apply, map_mul, ha]
  dsimp only
  split
  · rw [map_one]
  · rw [hc]

include hK hm in
/-- **Conjugation commutes with restriction in the ring class tower.** The two lifts
need neither agree under restriction nor be involutions, since both act by inversion. -/
theorem restrictNormalHom_conj_of_ringClassField_of_exists_ne
    (i : ringClassField O' →ₐ[K] ringClassField O)
    (hm' : ∃ x : K, τ' (algebraMap K (ringClassField O') x) ≠ algebraMap K (ringClassField O') x)
    (g : Gal(ringClassField O/K)) :
    letI := isGalois_ringClassField_of_finrank_eq_two O' hK
    (i.restrictScalars ℚ).restrictNormalHom (τ * g.restrictScalars ℚ * τ⁻¹) =
      τ' * (i.restrictNormalHom g).restrictScalars ℚ * τ'⁻¹ := by
  let := isGalois_ringClassField_of_finrank_eq_two O' hK
  rw [mul_restrictScalars_mul_inv_eq_of_ringClassField hK hm,
    mul_restrictScalars_mul_inv_eq_of_ringClassField hK hm', ← map_inv]
  refine (AlgHom.restrictNormalHom_eq_iff _).mpr fun y ↦ ?_
  simp only [AlgEquiv.restrictScalars_apply, AlgHom.restrictScalars_apply,
    AlgHom.restrictNormalHom_commutes]

variable [IsTotallyComplex K] {φ : ringClassField O →+* ℂ}
  (hτ : ComplexEmbedding.IsConj φ τ)

include hτ in
private theorem moves_base_of_isConj :
    ∃ x : K, τ (algebraMap K (ringClassField O) x) ≠ algebraMap K (ringClassField O) x := by
  by_contra! h
  exact hτ.notMem_range_restrictScalarsHom (K := K)
    ⟨AlgEquiv.ofCommutes τ.toRingEquiv h, rfl⟩

/-- The generalized dihedral description of the rational Galois group of a ring class field.
The cyclic factor of order two is split by the conjugation at the chosen embedding. -/
def ringClassDihedralEquiv :
    Pic O ⋊[inversionAction (Pic O)] Multiplicative (ZMod 2) ≃* Gal(ringClassField O/ℚ) :=
  ringClassDihedralEquivOfLift hK (moves_base_of_isConj hτ)
    (by rw [sq]; exact AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply hτ))

/-- In dihedral coordinates an automorphism is an Artin symbol, optionally followed on the
right by complex conjugation. -/
theorem ringClassDihedralEquiv_apply
    (x : Pic O ⋊[inversionAction (Pic O)] Multiplicative (ZMod 2)) :
    ringClassDihedralEquiv hK hτ x =
      (ringClassArtinEquiv O x.left).restrictScalars ℚ * if x.right = 1 then 1 else τ :=
  ringClassDihedralEquivOfLift_apply hK _ _ x

/-- The first factor acts by arithmetic Artin reciprocity. -/
@[simp]
theorem ringClassDihedralEquiv_inl (x : Pic O) :
    ringClassDihedralEquiv hK hτ (inl x) =
      (ringClassArtinEquiv O x).restrictScalars ℚ := by
  exact ringClassDihedralEquivOfLift_inl hK _ _ x

/-- The generator of the second factor acts by the specified complex conjugation. -/
@[simp]
theorem ringClassDihedralEquiv_inr_ofAdd_one :
    ringClassDihedralEquiv hK hτ (inr (.ofAdd 1)) = τ := by
  exact ringClassDihedralEquivOfLift_inr_ofAdd_one hK _ _

/-- **Restriction of dihedral coordinates.** For the induced embedding of the lower field,
restriction over the rationals extends the Picard class and keeps the reflection coordinate. -/
theorem restrictNormalHom_ringClassDihedralEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    (i : ringClassField O' →ₐ[K] ringClassField O)
    (hτ' : ComplexEmbedding.IsConj (φ.comp i.toRingHom) τ')
    (x : Pic O ⋊[inversionAction (Pic O)] Multiplicative (ZMod 2)) :
    letI := isGalois_ringClassField_of_finrank_eq_two O' hK
    (i.restrictScalars ℚ).restrictNormalHom (ringClassDihedralEquiv hK hτ x) =
      ringClassDihedralEquiv hK hτ' ⟨(Hom.ofLE h).mapPic x.left, x.right⟩ := by
  let := isGalois_ringClassField_of_finrank_eq_two O' hK
  have hres : (i.restrictScalars ℚ).restrictNormalHom τ = τ' := by
    refine (AlgHom.restrictNormalHom_eq_iff _).mpr fun y ↦ φ.injective ?_
    rw [hτ.eq]
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.restrictScalars_apply] using (hτ'.eq y).symm
  exact restrictNormalHom_ringClassDihedralEquivOfLift hK _ _ h i _ _ hres x

include hK hτ in
/-- **Conjugation commutes with restriction in the ring class tower.** The embeddings of the
two fields may be unrelated. Only the induced actions on automorphisms over `K` are compared. -/
theorem restrictNormalHom_conj_of_ringClassField
    (i : ringClassField O' →ₐ[K] ringClassField O)
    {φ' : ringClassField O' →+* ℂ} (hτ' : ComplexEmbedding.IsConj φ' τ')
    (g : Gal(ringClassField O/K)) :
    letI := isGalois_ringClassField_of_finrank_eq_two O' hK
    (i.restrictScalars ℚ).restrictNormalHom (τ * g.restrictScalars ℚ * τ⁻¹) =
      τ' * (i.restrictNormalHom g).restrictScalars ℚ * τ'⁻¹ := by
  exact restrictNormalHom_conj_of_ringClassField_of_exists_ne hK
    (moves_base_of_isConj hτ) i (moves_base_of_isConj hτ') g

end TauCeti.ClassFieldTheory
