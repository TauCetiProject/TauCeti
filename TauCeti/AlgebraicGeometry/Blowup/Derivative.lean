/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
public import TauCeti.AlgebraicGeometry.IdealSheaf.Derivative
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.Scheme.Sections.Spec
import TauCeti.RingTheory.Ideal.AffineBlowup.Derivative

/-!
# Derivative ideals and controlled transforms

The chartwise comparison for a controlled transform descends to an inclusion of ideal
sheaves on the blowup. Over a field of characteristic zero, an everywhere stalk-order
bound by the mark passes to the controlled transform. At mark `n + 1`, maximal-contact
containment transfers to the strict transform when the marked ideal pulls back with an
`(n + 1)`st exceptional power and the contact ideal pulls back with one exceptional factor.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by
  blowing up the maximum strata of a local invariant*, Invent. Math. 128 (1997),
  Proposition 4.12 and Remarks 4.13.
* J. Kollár, *Lectures on Resolution of Singularities*, Annals of Math. Studies 166,
  §§3.8–3.9.
-/

public section

open CategoryTheory Opposite Function TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable (k : Type u) [CommRing k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
  (P : X.IdealSheafData)
  [P.blowup.Over (Spec (.of k))] [P.blowupToBase.IsOver (Spec (.of k))]
  [Smooth (P.blowup ↘ Spec (.of k))]

private theorem comap_iterate_derivativeIdeal_blowup_chart_le
    (I : X.IdealSheafData) (J : P.blowup.IdealSheafData) (n j : ℕ)
    (h : I.comap P.blowupToBase ≤ (P.comap P.blowupToBase) ^ (n + j) * J)
    (U : X.affineOpens) (a : P.ideal U) :
    let q := affineBlowupι (Localization.Away (a : Γ(X, U))) a.property ≫
      P.blowupChart U.property
    (((derivativeIdeal k)^[j] I).comap P.blowupToBase).comap q ≤
      ((P.comap P.blowupToBase) ^ n * (derivativeIdeal k)^[j] J).comap q := by
  let A := Γ(X, U)
  let S := Localization.Away (a : A)
  let B := (P.ideal U).affineBlowup (a : A) S
  let q : Spec (.of B) ⟶ P.blowup := affineBlowupι S a.property ≫ P.blowupChart U.property
  let : Algebra k A := X.algebraOfOver k U.val
  let : (Spec (.of B)).Over (Spec (.of k)) := ⟨q ≫ (P.blowup ↘ Spec (.of k))⟩
  have : q.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hU₀ : IsAffineOpen U.val := U.property
  have hι : IsOpenImmersion (affineBlowupι S a.property) := inferInstance
  have hc : IsOpenImmersion (P.blowupChart hU₀) := inferInstance
  have : IsOpenImmersion q := @IsOpenImmersion.comp _ _ _ _ _ hι hc
  have : Smooth (Spec (.of B) ↘ Spec (.of k)) := by
    -- The chart uses the structure map induced from the blowup.
    change Smooth (q ≫ (P.blowup ↘ Spec (.of k)))
    infer_instance
  have hq : q ≫ P.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ U.property.fromSpec := by
    -- Expose the chart map to apply the affine blowup chart identity.
    change (affineBlowupι S a.property ≫ P.blowupChart U.property) ≫ P.blowupToBase = _
    rw [Category.assoc, P.blowupChart_blowupToBase U.property, ← Category.assoc,
      affineBlowupι_toSpecCoeff]
  have hspec : (Spec (.of B) ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    -- Compare the structure maps using the morphism from the chart.
    change q ≫ (P.blowup ↘ Spec (.of k)) = _
    have hπ := (inferInstance : P.blowupToBase.IsOver (Spec (.of k))).comp_over
    rw [← hπ, ← Category.assoc, hq, Category.assoc,
      hU₀.fromSpec_comp_over_eq_specMap_algebraMap,
      ← Spec.map_comp]
    rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k A B]
  let : Algebra k Γ(Spec (.of B), ⊤) := (Spec (.of B)).algebraOfOver k ⊤
  let e := (Scheme.ΓSpecAlgEquiv k B hspec).symm
  let T : (Spec (.of B)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let J₀ := ((J.comap q).ideal T).map e.symm.toRingHom
  -- Identify the pullback on the affine chart with its ideal of global sections.
  have hJ : J.comap q = ofIdealTop (J₀.map e.toRingHom) := by
    apply ext_of_isAffine
    simp only [ofIdealTop_ideal, homOfLE_refl, op_id, (Spec (.of B)).presheaf.map_id,
      CommRingCat.hom_id, Ideal.map_id, J₀]
    exact (Ideal.map_of_equiv (I := (J.comap q).ideal T) e.symm.toRingEquiv).symm
  have hL (L : X.IdealSheafData) : (L.comap P.blowupToBase).comap q =
      ofIdealTop (((L.ideal U).map (algebraMap A B)).map e.toRingHom) := by
    simp only [e, Scheme.ΓSpecAlgEquiv_symm_toRingHom]
    exact comap_affineBlowupι_blowupChart U.property S a.property
  have hP : (P.comap P.blowupToBase).comap q =
      ofIdealTop ((Ideal.span {algebraMap A B a}).map e.toRingHom) := by
    rw [hL, Ideal.map_algebraMap_affineBlowup a.property]
  have hB : (I.ideal U).map (algebraMap A B) ≤
      Ideal.span {algebraMap A B a} ^ (n + j) * J₀ := by
    have H := comap_mono q h
    -- Expose the comap so that the product and power lemmas can rewrite it.
    change (I.comap P.blowupToBase).comap q ≤
      ((P.comap P.blowupToBase) ^ (n + j) * J).comap q at H
    rw [comap_mul, comap_pow, hL, hP, hJ, ← ofIdealTop_pow, ← ofIdealTop_mul,
      ← Ideal.map_pow, ← Ideal.map_mul] at H
    have H₀ := ideal_mono H T
    simp only [T, ofIdealTop_ideal, homOfLE_refl, op_id, (Spec (.of B)).presheaf.map_id,
      CommRingCat.hom_id, Ideal.map_id] at H₀
    have hmap (L : Ideal B) : (L.map e.toRingHom).map e.symm.toRingHom = L :=
      Ideal.map_of_equiv e.toRingEquiv
    simpa only [hmap] using Ideal.map_mono (f := e.symm.toRingHom) H₀
  -- Apply the affine comparison and interpret it again as an inclusion of ideal sheaves.
  change (((derivativeIdeal k)^[j] I).comap P.blowupToBase).comap q ≤
    ((P.comap P.blowupToBase) ^ n * (derivativeIdeal k)^[j] J).comap q
  rw [hL, comap_mul, comap_pow, hP, ← iterate_derivativeIdeal_comap k J q j, hJ,
    iterate_derivativeIdeal_ofIdealTop, ← e.map_iterate_derivativeIdeal,
    ideal_iterate_derivativeIdeal,
    ← ofIdealTop_pow, ← ofIdealTop_mul, ← Ideal.map_pow, ← Ideal.map_mul]
  exact ofIdealTop_mono (Ideal.map_mono
    ((P.ideal U).map_iterate_derivativeIdeal_le_affineBlowup (k := k) (a : A) (I.ideal U)
      (S := S) j n hB))

/-- If the pullback of I is contained in the mth exceptional power times J, the pullback of
the jth derivative ideal of I is contained in the (m - j)th exceptional power times the jth
derivative ideal of J, for j ≤ m and compatible smooth structure maps. -/
theorem comap_iterate_derivativeIdeal_blowupToBase_le
    (I : X.IdealSheafData) (J : P.blowup.IdealSheafData) (m j : ℕ) (hj : j ≤ m)
    (h : I.comap P.blowupToBase ≤ (P.comap P.blowupToBase) ^ m * J) :
    ((derivativeIdeal k)^[j] I).comap P.blowupToBase ≤
      (P.comap P.blowupToBase) ^ (m - j) * (derivativeIdeal k)^[j] J := by
  let ι := Σ U : X.affineOpens, P.ideal U
  let Z (t : ι) := Spec (.of ((P.ideal t.1).affineBlowup (t.2 : Γ(X, t.1))
    (Localization.Away (t.2 : Γ(X, t.1)))))
  let q (t : ι) : Z t ⟶ P.blowup :=
    affineBlowupι (Localization.Away (t.2 : Γ(X, t.1))) t.2.property ≫
      P.blowupChart t.1.property
  have : ∀ t, IsOpenImmersion (q t) := fun t ↦ by
    have hU : IsAffineOpen t.1.val := t.1.property
    have hι : IsOpenImmersion (affineBlowupι (Localization.Away (t.2 : Γ(X, t.1)))
        t.2.property) := inferInstance
    have hc : IsOpenImmersion (P.blowupChart hU) := inferInstance
    exact @IsOpenImmersion.comp _ _ _ _ _ hι hc
  have hcover : ⨆ t, (q t).opensRange = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨_, ⟨U, hU, rfl⟩, hz, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (P.blowupToBase z))
        isOpen_univ
    have hs : Ideal.span (Set.range (Subtype.val : P.ideal ⟨U, hU⟩ → Γ(X, U))) =
        P.ideal ⟨U, hU⟩ := by rw [Subtype.range_coe, Ideal.span_eq]
    obtain ⟨a, ha⟩ := P.exists_mem_range_affineBlowupι_blowupChart hU hs hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, a⟩, ha⟩
  rw [← sup_eq_right]
  refine ext_of_comap_iSup_opensRange_eq_top q hcover fun t ↦ ?_
  rw [comap_sup, sup_eq_right]
  exact comap_iterate_derivativeIdeal_blowup_chart_le k P I J (m - j) j
    (by simpa only [Nat.sub_add_cancel hj] using h) t.1 t.2

/-- Over a characteristic-zero field, if I has stalk order everywhere at most m and its
pullback is contained in the mth exceptional power times J, then J has stalk order everywhere
at most m. The ambient scheme and blowup are smooth with compatible structure maps -/
theorem stalkOrder_le_of_comap_le_exceptional_pow_mul {K : Type u} [Field K] [CharZero K]
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    [P.blowup.Over (Spec (.of K))] [P.blowupToBase.IsOver (Spec (.of K))]
    [Smooth (P.blowup ↘ Spec (.of K))]
    (I : X.IdealSheafData) (J : P.blowup.IdealSheafData) (m : ℕ)
    (h : I.comap P.blowupToBase ≤ (P.comap P.blowupToBase) ^ m * J)
    (hI : ∀ x, I.stalkOrder x ≤ m) : ∀ y, J.stalkOrder y ≤ m := by
  have hh := P.comap_iterate_derivativeIdeal_blowupToBase_le K I J m m le_rfl h
  rw [(I.iterate_derivativeIdeal_eq_top_iff (K := K) m).mpr hI, comap_top,
    Nat.sub_self, pow_zero, one_mul] at hh
  exact (J.iterate_derivativeIdeal_eq_top_iff (K := K) m).mp (top_le_iff.mp hh)

/-- Suppose the ambient scheme and its blowup are smooth over the same base with compatible
structure maps. If the pullback of `I` lies in `E ^ (n + 1) * J`
and the pullback of `H` contains `E * H'`,
where `E` is the exceptional ideal, then containment of `H` in the `n`-fold derivative
ideal of `I` implies containment of `H'` in the `n`-fold derivative ideal of `J`. -/
theorem le_iterate_derivativeIdeal_of_comap_le_exceptional_mul
    {K : Type u} [CommRing K]
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    [P.blowup.Over (Spec (.of K))] [P.blowupToBase.IsOver (Spec (.of K))]
    [Smooth (P.blowup ↘ Spec (.of K))]
    (I H : X.IdealSheafData) (J H' : P.blowup.IdealSheafData) (n : ℕ)
    (hI : I.comap P.blowupToBase ≤ (P.comap P.blowupToBase) ^ (n + 1) * J)
    (hH : P.comap P.blowupToBase * H' ≤ H.comap P.blowupToBase)
    (hle : H ≤ (derivativeIdeal K)^[n] I) :
    H' ≤ (derivativeIdeal K)^[n] J := by
  have hc := P.comap_iterate_derivativeIdeal_blowupToBase_le K I J (n + 1) n
    (Nat.le_succ n) hI
  have hcomp : H.comap P.blowupToBase ≤
      ((derivativeIdeal K)^[n] I).comap P.blowupToBase := comap_mono P.blowupToBase hle
  have hh := hH.trans (hcomp.trans hc)
  rw [show n + 1 - n = 1 by omega, pow_one] at hh
  rw [← sup_eq_right]
  apply P.isEffectiveCartier_comap_blowupToBase.mul_left_cancel
  have heq : P.comap P.blowupToBase * (H' ⊔ (derivativeIdeal K)^[n] J) =
      P.comap P.blowupToBase * H' ⊔ P.comap P.blowupToBase * (derivativeIdeal K)^[n] J := by
    ext U : 2
    simp only [ideal_mul, ideal_sup, Pi.mul_apply, Pi.sup_apply, Ideal.mul_sup]
  rw [heq, sup_eq_right.mpr hh]

end AlgebraicGeometry.Scheme.IdealSheafData
