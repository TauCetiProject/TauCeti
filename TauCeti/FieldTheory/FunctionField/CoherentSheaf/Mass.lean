/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.CoherentSheaf.LineBundle
public import TauCeti.FieldTheory.FunctionField.Zeta.Value
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Triangular
import TauCeti.CategoryTheory.Pi.Basic
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The mass of coherent sheaves on a curve over a finite field

Let `F / k` be an algebraic function field over a finite field with `q` elements, and let `X` be the
complete regular curve with function field `F`. The coherent sheaves on `X` of rank `r` and degree
`d` are represented by their stalks (`TauCeti.coherentSheafOfDegree`), and `vol` denotes their mass
`∑ 1 / |Aut E|` over isomorphism classes, in `ℝ≥0∞` (`TauCeti.groupoidEMass`). Sorting the coherent
sheaves by the degree `l` of their torsion gives

`vol(Coh_{r,d}) = ∑_{l ≥ 0} q ^ (-r l) * vol(Bun_{r,d-l}) * vol(Tor_l)`,

where `Bun_{r,d}` consists of the vector bundles (`TauCeti.vectorBundleOfDegree`) and `Tor_l` of the
torsion sheaves of degree `l`, as families of torsion modules (`TauCeti.torsionSheafOfDegree`).

Indeed a coherent sheaf is a sum `B ⊕ T` of a vector bundle and a torsion sheaf, both determined up
to isomorphism. Since `Hom(T, B) = 0`, its automorphisms are triangular, so their number is
`|Aut B| * |Aut T| * |Hom(B, T)|`, and `Hom(B, T)` has `q ^ (r l)` elements.

The formula is an identity in `ℝ≥0∞`. It is stated without finiteness hypotheses, since objects
with infinitely many automorphisms contribute `0`: a nonzero torsion module over `𝒪_P` has
infinitely many automorphisms unless the residue field at `P` is finite.

If `vol(Bun_{r,d-l})` does not depend on the degrees `l` of torsion sheaves, the sum over `l` is the
mass series of torsion sheaves at `q ^ (-r)`, a product of values of the zeta function, so

`vol(Coh_{r,d}) = vol(Bun_{r,d}) * ∏_{i > r} Z_F(q ^ (-i))`.

In rank one the hypothesis holds, and `vol(Bun_{1,d})` is `h / (q - 1)` if `k` is the exact constant
field and `d` is the degree of a divisor, with `h` the class number. Both sides are then finite.

## Main results

* `TauCeti.StalkFamily.natCard_hom_ofTorsion`: the number of morphisms from a vector bundle to a
  torsion sheaf.
* `TauCeti.groupoidEMass_coherentSheafOfDegree`: the mass of the coherent sheaves of rank `r` and
  degree `d` in terms of the masses of vector bundles and of torsion sheaves.
* `TauCeti.groupoidEMass_coherentSheafOfDegree_eq_mul_tprod`: this mass as a product of zeta values,
  if the masses of vector bundles do not depend on the degree.
* `TauCeti.groupoidEMass_coherentSheafOfDegree_one` and
  `TauCeti.groupoidEMass_coherentSheafOfDegree_one_eq_classNumber`: the case of rank one.
* `TauCeti.groupoidEMass_coherentSheafOfDegree_one_ne_top`: its finiteness.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, §4.2.
-/

public section

open CategoryTheory Limits Module Function
open scoped ENNReal

universe v u

namespace TauCeti

open AlgebraicGeometry

variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F]

namespace StalkFamily

variable {E : StalkFamily k F} {r l : ℕ} {d : ℤ}

/-- **There are `q ^ (r l)` morphisms from a vector bundle of rank `r` to a torsion sheaf of degree
`l`**, with `q` the number of elements of `k`. The residue fields at the support of the torsion
sheaf have to be finite over `k`, as they are for a function field. For infinite `k` both sides are
`0` unless `r l = 0`. -/
theorem natCard_hom_ofTorsion (hE : vectorBundleOfDegree k F r d E)
    {T : ∀ P : Place k F, ModuleCat.{u} P.integers} (hT : torsionSheafOfDegree k F l T)
    (hfin : ∀ P, Nontrivial (T P) → Module.Finite k P.ResidueField) :
    Nat.card (E ⟶ (ofTorsion k F).obj T) = Nat.card k ^ (r * l) := by
  classical
  obtain ⟨hinj, hdeg⟩ := vectorBundleOfDegree_iff.mp hE
  obtain ⟨b, c, -, hc, -⟩ := hasLatticeDegree_iff.mp hdeg
  obtain ⟨ν, hν, hl⟩ := torsionSheafOfDegree_iff.mp hT
  have hcard (P : Place k F) :
      Nat.card (E.left P →ₗ[P.integers] T P) = Nat.card k ^ (r * (ν P * P.degree)) := by
    cases subsingleton_or_nontrivial (T P) with
    | inl h =>
      have h0 : ν P = 0 := by exact_mod_cast (hν P).symm.trans (Module.length_eq_zero_iff.mpr h)
      rw [h0, zero_mul, mul_zero, pow_zero, Nat.card_eq_one_iff_unique]
      exact ⟨inferInstance, inferInstance⟩
    | inr h =>
      have := hfin P h
      let e : E.left P ≃ₗ[P.integers] (Fin r → P.integers) := .ofBijective (hc P).coord
        ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ hinj P <| by
          rw [(hc P).coord_eq_zero_iff.mp hx, map_zero], (hc P).coord_surjective⟩
      rw [← Nat.card_congr ((Basis.ofEquivFun e).constr ℕ).toEquiv, Nat.card_fun,
        natCard_eq_pow_of_length_eq (hν P), P.natCard_residueField,
        Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]
      ring
  rw [Nat.card_congr (homOfTorsionEquiv E T),
    Nat.card_congr (Equiv.piCongrRight fun P ↦ ModuleCat.homEquiv),
    Nat.card_pi_eq_prod_of_card_eq_one ν.support fun P hP ↦ by
      rw [hcard, Finsupp.notMem_support_iff.mp hP]; simp]
  simp_rw [hcard]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hl, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

end StalkFamily

/-- A torsion sheaf with finitely many automorphisms is supported at places with finite residue
field. -/
private theorem finite_residueField_of_finite_aut {T : ∀ P : Place k F, ModuleCat.{u} P.integers}
    [Finite (T ≅ T)] (P : Place k F) [Nontrivial (T P)] : Finite P.ResidueField := by
  have : Finite (∀ Q, Aut (T Q)) :=
    .of_equiv _ (Aut.isoEquiv.symm.trans (Pi.autMulEquiv T).toEquiv)
  have : Finite (Aut (T P)) := .of_surjective _ (surjective_eval (β := fun Q ↦ Aut (T Q)) P)
  have : Finite (T P ≃ₗ[P.integers] T P) :=
    .of_equiv _ (Aut.isoEquiv.trans linearEquivIsoModuleIso.toEquiv.symm)
  exact IsLocalRing.finite_residueField_of_finite_linearEquiv (T P)

/-- If `k` is infinite, a torsion sheaf of positive degree has infinitely many automorphisms. -/
private theorem finite_of_finite_aut {l : ℕ} (hl : l ≠ 0)
    {T : ∀ P : Place k F, ModuleCat.{u} P.integers} (hT : torsionSheafOfDegree k F l T)
    [Finite (T ≅ T)] : Finite k := by
  obtain ⟨ν, hν, rfl⟩ := torsionSheafOfDegree_iff.mp hT
  obtain ⟨P, hP⟩ : ∃ P, ν P ≠ 0 := not_forall.mp fun h ↦ hl (by
    rw [show ν = 0 from Finsupp.ext h, map_zero])
  have : Nontrivial (T P) := Module.length_pos_iff (R := P.integers).mp (by
    rw [hν]; exact_mod_cast Nat.pos_of_ne_zero hP)
  have := finite_residueField_of_finite_aut (T := T) P
  exact .of_injective (algebraMap k P.ResidueField) (algebraMap k P.ResidueField).injective

/-- The number of automorphisms of the sum of a vector bundle `B` and a torsion sheaf `T`, inverted:
if `T` has finitely many automorphisms, it is `|Aut B| * |Aut T| * q ^ (r l)`, and otherwise it is
infinite. -/
private theorem inv_card_aut_biprod_ofTorsion {r l : ℕ} {d : ℤ} {B : StalkFamily k F}
    {T : ∀ P : Place k F, ModuleCat.{u} P.integers} (hB : vectorBundleOfDegree k F r d B)
    (hT : torsionSheafOfDegree k F l T) :
    (ENat.card (Aut (B ⊞ (StalkFamily.ofTorsion k F).obj T)) : ℝ≥0∞)⁻¹ =
      ((Nat.card k : ℝ≥0∞) ^ (r * l))⁻¹ *
        ((ENat.card (Aut B) : ℝ≥0∞)⁻¹ * (ENat.card (Aut T) : ℝ≥0∞)⁻¹) := by
  simp only [ENat.card_congr Aut.isoEquiv]
  have hsub := StalkFamily.subsingleton_ofTorsion_hom (vectorBundleOfDegree_iff.mp hB).1 T
  have hB0 : (ENat.card (B ≅ B) : ℝ≥0∞) ≠ 0 := by simp
  rw [ENat.card_congr (biprod.isoEquivOfSubsingleton hsub hsub), ENat.card_prod, ENat.card_prod,
    ← ENat.card_congr ((StalkFamily.fullyFaithfulOfTorsion (k := k) (F := F)).isoEquiv (X := T)),
    ENat.toENNReal_mul, ENat.toENNReal_mul]
  cases finite_or_infinite (T ≅ T) with
  | inl h =>
    have hcard := StalkFamily.natCard_hom_ofTorsion hB hT fun P _ ↦
      have := finite_residueField_of_finite_aut (T := T) P
      inferInstance
    have hq : Nat.card k ^ (r * l) ≠ 0 := by
      rcases eq_or_ne l 0 with rfl | hl
      · simp
      · have := finite_of_finite_aut hl hT
        exact pow_ne_zero _ Nat.card_pos.ne'
    have : Finite (B ⟶ (StalkFamily.ofTorsion k F).obj T) :=
      Nat.finite_of_card_ne_zero (hcard ▸ hq)
    rw [ENat.card_eq_coe_natCard (_ ⟶ _), hcard, ENat.toENNReal_coe, Nat.cast_pow,
      ENNReal.mul_inv (.inl hB0) (.inr (mul_ne_zero (by simp) (by exact_mod_cast hq))),
      ENNReal.mul_inv (.inl (by simp)) (.inl (by simp [ENat.card_eq_coe_natCard]))]
    ring
  | inr h => simp [ENNReal.mul_top, ENNReal.top_mul]

/-- **The mass of coherent sheaves in terms of vector bundles and torsion sheaves**:
`vol(Coh_{r,d}) = ∑_{l ≥ 0} q ^ (-r l) * vol(Bun_{r,d-l}) * vol(Tor_l)`, where `Tor_l` consists of
the torsion sheaves of degree `l` (`TauCeti.torsionSheafOfDegree`). The degree of the
torsion is `l`, and `q ^ (r l)` is the number of morphisms from the vector bundle quotient to the
torsion. The case of interest is that of a function field over a finite field `k` with `q` elements.
In general an object with infinitely many automorphisms contributes `0`, and the formula still
holds. -/
theorem groupoidEMass_coherentSheafOfDegree (r : ℕ) (d : ℤ) :
    groupoidEMass (coherentSheafOfDegree k F r d).FullSubcategory =
      ∑' l : ℕ, ((Nat.card k : ℝ≥0∞) ^ (r * l))⁻¹ *
        (groupoidEMass (vectorBundleOfDegree k F r (d - l)).FullSubcategory *
          groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory) := by
  let s (l : ℕ) (B : (vectorBundleOfDegree k F r (d - l)).FullSubcategory)
      (T : (torsionSheafOfDegree k F l).FullSubcategory) :
      (coherentSheafOfDegree k F r d).FullSubcategory :=
    ⟨B.obj ⊞ (StalkFamily.ofTorsion k F).obj T.obj, coherentSheafOfDegree_iff_exists_iso.mpr
      ⟨l, B.obj, T.obj, B.property, T.property, ⟨Iso.refl _⟩⟩⟩
  have hsub {l l' : ℕ} (B : (vectorBundleOfDegree k F r (d - l)).FullSubcategory)
      (T : (torsionSheafOfDegree k F l').FullSubcategory) :=
    StalkFamily.subsingleton_ofTorsion_hom (vectorBundleOfDegree_iff.mp B.property).1 T.obj
  let hff : (StalkFamily.ofTorsion k F).FullyFaithful := StalkFamily.fullyFaithfulOfTorsion
  let hι := (coherentSheafOfDegree k F r d).fullyFaithfulι
  refine groupoidEMass_eq_tsum_mul s (fun z ↦ ?_) (fun l B T l' B' T' h ↦ ?_)
    (fun l B T B' T' ↦ ?_) _ fun l B T ↦ ?_
  · obtain ⟨l, B, T, hB, hT, ⟨e⟩⟩ := coherentSheafOfDegree_iff_exists_iso.mp z.property
    exact ⟨l, ⟨B, hB⟩, ⟨T, hT⟩, ⟨ObjectProperty.isoMk _ e⟩⟩
  · obtain ⟨e⟩ := hff.nonempty_iso_obj_iff.mp ((biprod.nonempty_iso_iff_of_subsingleton
      (hsub B' T) (hsub B T')).mp (hι.nonempty_iso_obj_iff.mpr h)).2
    exact torsionSheafOfDegree.unique T.property
      ((torsionSheafOfDegree k F l').prop_of_iso e.symm T'.property)
  · rw [← hι.nonempty_iso_obj_iff, ← (ObjectProperty.fullyFaithfulι _).nonempty_iso_obj_iff,
      ← (ObjectProperty.fullyFaithfulι _).nonempty_iso_obj_iff, ← hff.nonempty_iso_obj_iff]
    exact biprod.nonempty_iso_iff_of_subsingleton (hsub B' T) (hsub B T')
  · rw [← hι.enatCard_aut_obj, ← (ObjectProperty.fullyFaithfulι _).enatCard_aut_obj B,
      ← (ObjectProperty.fullyFaithfulι _).enatCard_aut_obj T]
    exact inv_card_aut_biprod_ofTorsion B.property T.property

/-! ### The product of zeta values -/

/-- **The mass of coherent sheaves as a product of zeta values.** If the vector bundles of rank `r`
and degree `d - l` have the same mass as those of degree `d`, for every `l` which is the degree of a
torsion sheaf, then `vol(Coh_{r,d}) = vol(Bun_{r,d}) * ∏_{i > r} Z_F(q ^ (-i))`. -/
theorem groupoidEMass_coherentSheafOfDegree_eq_mul_tprod [Finite k] (hF : IsFunctionField k F)
    {r : ℕ} {d : ℤ} (hd : ∀ l, Nonempty (torsionSheafOfDegree k F l).FullSubcategory →
      groupoidEMass (vectorBundleOfDegree k F r (d - l)).FullSubcategory =
        groupoidEMass (vectorBundleOfDegree k F r d).FullSubcategory) :
    groupoidEMass (coherentSheafOfDegree k F r d).FullSubcategory =
      groupoidEMass (vectorBundleOfDegree k F r d).FullSubcategory *
        ∏' i : ℕ, zetaValue k F ((Nat.card k : ℝ≥0∞)⁻¹ ^ (i + 1 + r)) := by
  rw [groupoidEMass_coherentSheafOfDegree,
    ← tsum_groupoidEMass_torsionSheafOfDegree_mul_inv_pow hF, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  cases isEmpty_or_nonempty (torsionSheafOfDegree k F l).FullSubcategory with
  | inl h => simp
  | inr h =>
    rw [hd l h, ← pow_mul, ENNReal.inv_pow]
    ring

/-- The mass of the coherent sheaves of rank one and degree `d` is
`vol(Bun_{1,d}) * ∏_{i ≥ 2} Z_F(q ^ (-i))`, for every integer `d`. -/
theorem groupoidEMass_coherentSheafOfDegree_one [Finite k] (hF : IsFunctionField k F) (d : ℤ) :
    groupoidEMass (coherentSheafOfDegree k F 1 d).FullSubcategory =
      groupoidEMass (vectorBundleOfDegree k F 1 d).FullSubcategory *
        ∏' i : ℕ, zetaValue k F ((Nat.card k : ℝ≥0∞)⁻¹ ^ (i + 2)) := by
  refine groupoidEMass_coherentSheafOfDegree_eq_mul_tprod hF fun l ⟨T⟩ ↦ ?_
  obtain ⟨ν, -, hl⟩ := torsionSheafOfDegree_iff.mp T.property
  have hν : Divisor.degree (k := k) (F := F) (WeilDivisor.ofFinsupp ν) = l := by
    rw [← hl, Divisor.degree_eq_sum_support, WeilDivisor.support_ofFinsupp, Finsupp.weight_apply,
      Finsupp.sum, Nat.cast_sum]
    simp [← WeilDivisor.coeff_eq_apply]
  -- Adding the class of `ν` maps the classes of degree `d - l` onto those of degree `d`.
  rw [groupoidEMass_vectorBundleOfDegree_one hF, groupoidEMass_vectorBundleOfDegree_one hF,
    Nat.card_congr ((Equiv.addRight ((Place.orderSystem hF).divisorClass
      (WeilDivisor.ofFinsupp ν))).subtypeEquiv fun c ↦ ?_)]
  simp [Divisor.degreeClass_divisorClass, hν, eq_sub_iff_add_eq]

/-- **The mass of coherent sheaves of rank one**: over a finite field `k` with `q` elements,
`vol(Coh_{1,d}) = h / (q' - 1) * ∏_{i ≥ 2} Z_F(q ^ (-i))`, with `h` the class number and `q'` the
number of elements of the field of constants of `F`, if some divisor has degree `d`. -/
theorem groupoidEMass_coherentSheafOfDegree_one_eq_classNumber [Finite k]
    (hF : IsFunctionField k F) {d : ℤ} (hd : ∃ D : Divisor k F, D.degree = d) :
    groupoidEMass (coherentSheafOfDegree k F 1 d).FullSubcategory =
      Divisor.classNumber hF / (Nat.card (algebraicClosure k F) - 1 : ℕ) *
        ∏' i : ℕ, zetaValue k F ((Nat.card k : ℝ≥0∞)⁻¹ ^ (i + 2)) := by
  rw [groupoidEMass_coherentSheafOfDegree_one hF,
    groupoidEMass_vectorBundleOfDegree_one_eq_classNumber hF hd]

/-- **The mass of coherent sheaves of rank one over an exact constant field** with `q` elements:
`vol(Coh_{1,d}) = h / (q - 1) * ∏_{i ≥ 2} Z_F(q ^ (-i))` in every degree attained by a divisor. -/
theorem groupoidEMass_coherentSheafOfDegree_one_of_isIntegrallyClosedIn [Finite k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {d : ℤ}
    (hd : ∃ D : Divisor k F, D.degree = d) :
    groupoidEMass (coherentSheafOfDegree k F 1 d).FullSubcategory =
      Divisor.classNumber hF / (Nat.card k - 1 : ℕ) *
        ∏' i : ℕ, zetaValue k F ((Nat.card k : ℝ≥0∞)⁻¹ ^ (i + 2)) := by
  rw [groupoidEMass_coherentSheafOfDegree_one hF,
    groupoidEMass_vectorBundleOfDegree_one_of_isIntegrallyClosedIn hF hex hd]

/-- The mass of the coherent sheaves of rank one and degree `d` is finite. -/
theorem groupoidEMass_coherentSheafOfDegree_one_ne_top [Finite k] (hF : IsFunctionField k F)
    (d : ℤ) : groupoidEMass (coherentSheafOfDegree k F 1 d).FullSubcategory ≠ ∞ := by
  rw [groupoidEMass_coherentSheafOfDegree_one hF]
  exact ENNReal.mul_ne_top (groupoidEMass_vectorBundleOfDegree_one_ne_top hF d)
    (tprod_zetaValue_inv_pow_ne_top hF one_ne_zero)

end TauCeti
