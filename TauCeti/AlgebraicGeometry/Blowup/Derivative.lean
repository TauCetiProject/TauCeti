/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Colon
public import TauCeti.AlgebraicGeometry.IdealSheaf.Derivative
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.Scheme.Sections.Spec
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.Ideal.AffineBlowup.Derivative

/-!
# Derivative ideals and controlled transforms

The chartwise comparison for a controlled transform descends to an inclusion of ideal
sheaves on the blowup. In characteristic zero this implies preservation of the order bound.

See Bierstone and Milman, *Canonical desingularization in characteristic zero by blowing
up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Proposition 4.12.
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
    (h : I.comap P.blowupToBase = (P.comap P.blowupToBase) ^ (n + j) * J)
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
  have hU : hU₀.fromSpec ≫ (X ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [(X ↘ Spec (.of k)).fromSpec_toSpec hU₀]
    congr 1
    ext r
    rw [Scheme.Hom.algebraMap_sections, Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  have hspec : (Spec (.of B) ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    -- Compare the structure maps using the morphism from the chart.
    change q ≫ (P.blowup ↘ Spec (.of k)) = _
    have hπ := (inferInstance : P.blowupToBase.IsOver (Spec (.of k))).comp_over
    rw [← hπ, ← Category.assoc, hq, Category.assoc, hU,
      ← Spec.map_comp]
    congr 1
  let : Algebra k Γ(Spec (.of B), ⊤) := (Spec (.of B)).algebraOfOver k ⊤
  let e := (Scheme.ΓSpecAlgEquiv k B hspec).symm
  let T : (Spec (.of B)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let J₀ := ((J.comap q).ideal T).map e.symm.toRingHom
  -- Move the ideal through the global-sections equivalence and back.
  have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id Γ(Spec (.of B), ⊤) :=
    e.toRingEquiv.comp_symm
  have he' : e.symm.toRingHom.comp e.toRingHom = RingHom.id B :=
    e.toRingEquiv.symm_comp
  have hJ : J.comap q = ofIdealTop (J₀.map e.toRingHom) := by
    apply ext_of_isAffine
    simp only [ofIdealTop_ideal, homOfLE_refl, op_id, (Spec (.of B)).presheaf.map_id,
      CommRingCat.hom_id, Ideal.map_id, J₀, Ideal.map_map, he]
    -- The remaining affine open is the chosen top open.
    rfl
  have hL (L : X.IdealSheafData) : (L.comap P.blowupToBase).comap q =
      ofIdealTop (((L.ideal U).map (algebraMap A B)).map e.toRingHom) := by
    simp only [e, Scheme.ΓSpecAlgEquiv_symm_toRingHom]
    exact comap_affineBlowupι_blowupChart U.property S a.property
  have hP : (P.comap P.blowupToBase).comap q =
      ofIdealTop ((Ideal.span {algebraMap A B a}).map e.toRingHom) := by
    rw [hL, Ideal.map_algebraMap_affineBlowup a.property]
  have hB : (I.ideal U).map (algebraMap A B) =
      Ideal.span {algebraMap A B a} ^ (n + j) * J₀ := by
    have H := congrArg (fun L : P.blowup.IdealSheafData ↦ L.comap q) h
    rw [comap_mul, comap_pow, hL, hP, hJ, ← ofIdealTop_pow, ← ofIdealTop_mul,
      ← Ideal.map_pow, ← Ideal.map_mul] at H
    have H₀ := congrArg (fun L : (Spec (.of B)).IdealSheafData ↦ L.ideal T) H
    simp only [T, ofIdealTop_ideal, homOfLE_refl, op_id, (Spec (.of B)).presheaf.map_id,
      CommRingCat.hom_id, Ideal.map_id] at H₀
    have hinv (L : Ideal B) : (L.map e.toRingHom).map e.symm.toRingHom = L := by
      rw [Ideal.map_map, he', Ideal.map_id]
    exact (hinv _).symm.trans ((congrArg (Ideal.map e.symm.toRingHom) H₀).trans (hinv _))
  -- Expose the chart named in the statement before rewriting its ideal sheaves.
  -- Return from the affine chart comparison to the pulled-back ideal sheaves.
  change (((derivativeIdeal k)^[j] I).comap P.blowupToBase).comap q ≤
    ((P.comap P.blowupToBase) ^ n * (derivativeIdeal k)^[j] J).comap q
  rw [hL, comap_mul, comap_pow, hP, ← iterate_derivativeIdeal_comap k J q j, hJ,
    iterate_derivativeIdeal_ofIdealTop, ← e.map_iterate_derivativeIdeal,
    ideal_iterate_derivativeIdeal,
    ← ofIdealTop_pow, ← ofIdealTop_mul, ← Ideal.map_pow, ← Ideal.map_mul]
  exact ofIdealTop_mono (Ideal.map_mono
    ((P.ideal U).map_iterate_derivativeIdeal_le_affineBlowup (k := k) (a : A) (I.ideal U)
      (S := S) j n hB.le))

/-- Pulling an iterated derivative ideal to the blowup is contained in the derivative ideal
of the controlled transform times the remaining exceptional power. -/
theorem comap_iterate_derivativeIdeal_blowupToBase_le
    (I : X.IdealSheafData) (J : P.blowup.IdealSheafData) (m j : ℕ) (hj : j ≤ m)
    (h : I.comap P.blowupToBase = (P.comap P.blowupToBase) ^ m * J) :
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

/-- A controlled transform of an ideal of order everywhere at most `m` still has order
everywhere at most `m`, when the ambient blowup is smooth. -/
theorem stalkOrder_le_of_comap_eq_exceptional_pow_mul {K : Type u} [Field K] [CharZero K]
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    [P.blowup.Over (Spec (.of K))] [P.blowupToBase.IsOver (Spec (.of K))]
    [Smooth (P.blowup ↘ Spec (.of K))]
    (I : X.IdealSheafData) (J : P.blowup.IdealSheafData) (m : ℕ)
    (h : I.comap P.blowupToBase = (P.comap P.blowupToBase) ^ m * J)
    (hI : ∀ x, I.stalkOrder x ≤ m) : ∀ y, J.stalkOrder y ≤ m := by
  have hh := P.comap_iterate_derivativeIdeal_blowupToBase_le K I J m m le_rfl h
  rw [(I.iterate_derivativeIdeal_eq_top_iff (K := K) m).mpr hI, comap_top,
    Nat.sub_self, pow_zero, one_mul] at hh
  exact (J.iterate_derivativeIdeal_eq_top_iff (K := K) m).mp (top_le_iff.mp hh)

/-- An ideal contained in the maximal-contact derivative ideal vanishes scheme-theoretically
on a reduced center contained in the marked cosupport. -/
theorem le_center_of_cosupport_succ {K : Type u} [Field K] [CharZero K]
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    (I D : X.IdealSheafData) (n : ℕ) [IsReduced P.subscheme]
    (hD : D ≤ (derivativeIdeal K)^[n] I) (hP : (P.support : Set X) ⊆ I.cosupport (n + 1)) :
    D ≤ P := by
  have h : Set.range P.subschemeι ⊆ (D.support : Set X) := by
    rw [P.range_subschemeι]
    have hs : (I.cosupport (n + 1)) ⊆ D.support := by
      rw [I.cosupport_succ_eq_support_iterate_derivativeIdeal (K := K) n]
      exact support_antitone hD
    exact hP.trans hs
  rw [← P.ker_subschemeι, Scheme.Hom.ker, le_ofIdeals_iff]
  intro U r hr
  apply RingHom.mem_ker.mpr (eq_zero_of_basicOpen_eq_bot _ ?_)
  rw [← Scheme.preimage_basicOpen, eq_bot_iff]
  rintro y hy
  have hz := (mem_support_iff_of_mem (X.basicOpen_le r hy)).mp (h ⟨y, rfl⟩)
  exact (X.mem_zeroLocus_iff _ _).mp hz r hr hy

/-- Once the total transform of a contact equation factors as the exceptional ideal times
the strict-transform ideal, that ideal is contained in the transformed derivative ideal. -/
theorem le_iterate_derivativeIdeal_of_comap_eq_exceptional_mul
    {K : Type u} [CommRing K]
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    [P.blowup.Over (Spec (.of K))] [P.blowupToBase.IsOver (Spec (.of K))]
    [Smooth (P.blowup ↘ Spec (.of K))]
    (I H : X.IdealSheafData) (J H' : P.blowup.IdealSheafData) (n : ℕ)
    (hI : I.comap P.blowupToBase = (P.comap P.blowupToBase) ^ (n + 1) * J)
    (hH : H.comap P.blowupToBase = P.comap P.blowupToBase * H')
    (hle : H ≤ (derivativeIdeal K)^[n] I) :
    H' ≤ (derivativeIdeal K)^[n] J := by
  have hc := P.comap_iterate_derivativeIdeal_blowupToBase_le K I J (n + 1) n
    (Nat.le_succ n) hI
  have hcomp : H.comap P.blowupToBase ≤
      ((derivativeIdeal K)^[n] I).comap P.blowupToBase := comap_mono P.blowupToBase hle
  have hh := hcomp.trans hc
  rw [hH, show n + 1 - n = 1 by omega, pow_one] at hh
  rw [← sup_eq_right]
  apply P.isEffectiveCartier_comap_blowupToBase.mul_left_cancel
  have heq : P.comap P.blowupToBase * (H' ⊔ (derivativeIdeal K)^[n] J) =
      P.comap P.blowupToBase * H' ⊔ P.comap P.blowupToBase * (derivativeIdeal K)^[n] J := by
    ext U : 2
    simp only [ideal_mul, ideal_sup, Pi.mul_apply, Pi.sup_apply, Ideal.mul_sup]
  rw [heq, sup_eq_right.mpr hh]

end AlgebraicGeometry.Scheme.IdealSheafData
