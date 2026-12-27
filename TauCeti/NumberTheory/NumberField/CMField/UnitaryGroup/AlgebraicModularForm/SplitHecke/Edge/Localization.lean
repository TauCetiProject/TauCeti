/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Edge.Coordinates
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization

/-!
# Localized edge coordinates for split Hecke operators

Let `E` be a number field and `w` a finite place of `E`
(`IsDedekindDomain.HeightOneSpectrum (𝓞 E)`).
The edge-Hecke machinery in `TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.EdgeHecke` operates over
the localization `Localization.AtPrime w.asIdeal` rather than the completion
`w.adicCompletionIntegers E`, because the embeddings into integral scalars `𝒪 ⊆ ℂ` are defined on
the localization.

This file bridges the completion-based edge coordinates of `T_{w,j}` in
`SplitHecke.Edge.Coordinates` to the localization:
* `TauCeti.FramedHermitianSpace.parahoricCosetsEquiv`: the canonical bijection between the
  two-block parahoric cosets over `Localization.AtPrime w.asIdeal` and over
  `w.adicCompletionIntegers E`.
* `TauCeti.FramedHermitianSpace.exists_gl_localization_of_map_eq`: an invertible matrix over `E`
  whose image in `GL_n(E_w)` lies in `GL_n(𝒪_w)` descends to `GL_n(𝒪_{E,w})`.
* `TauCeti.FramedHermitianSpace.splitEdgeCoordinatesLoc`: the `EdgeCoordinates` of `T_{w,j}` on
  the standard definite space over `Localization.AtPrime w.asIdeal`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum HeckeRing.GLn IsLocalRing Matrix
  NumberField TauCeti.FrobeniusCycle TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti

namespace FramedHermitianSpace

section Localization

variable {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

private lemma isUnit_localizationToCompletionIntegers_iff
    (x : Localization.AtPrime w.asIdeal) :
    IsUnit (w.localizationToCompletionIntegers (K := E) x) ↔ IsUnit x := by
  rw [isUnit_iff_dvd_one, isUnit_iff_dvd_one,
    ← map_one (w.localizationToCompletionIntegers (K := E)),
    w.localizationToCompletionIntegers_dvd_iff]

private lemma map_localizationToCompletionIntegers_mem_parahoricSubgroup_iff {n j : ℕ}
    (g : GL (Fin n) (Localization.AtPrime w.asIdeal)) :
    GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := E)) g ∈
        parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers E)) ↔
      g ∈ parahoricSubgroup (twoBlockLabel j) (maximalIdeal (Localization.AtPrime w.asIdeal)) := by
  simp only [mem_parahoricSubgroup, GeneralLinearGroup.map_apply]
  refine forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ ?_
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_localizationToCompletionIntegers_iff]

private lemma exists_lift_gl_localization {n : ℕ} (u : GL (Fin n) (w.adicCompletionIntegers E)) :
    ∃ g : GL (Fin n) (Localization.AtPrime w.asIdeal),
      (GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := E)) g).val.map
        (residue (w.adicCompletionIntegers E)) =
        u.val.map (residue (w.adicCompletionIntegers E)) := by
  let ι := w.localizationToCompletionIntegers (K := E)
  have hlift (a b : Fin n) : ∃ m : 𝓞 E,
      residue (w.adicCompletionIntegers E) (algebraMap (𝓞 E) (w.adicCompletionIntegers E) m) =
        residue (w.adicCompletionIntegers E) (u.val a b) :=
    w.residue_algebraMap_adicCompletionIntegers_surjective (K := E) _
  choose m hm using hlift
  let M : Matrix (Fin n) (Fin n) (Localization.AtPrime w.asIdeal) :=
    Matrix.of fun a b ↦ algebraMap (𝓞 E) (Localization.AtPrime w.asIdeal) (m a b)
  have hres_entry (a b : Fin n) :
      residue (w.adicCompletionIntegers E) (ι (M a b)) =
        residue (w.adicCompletionIntegers E) (u.val a b) := by
    simpa [M, ι, w.localizationToCompletionIntegers_algebraMap] using hm a b
  have hres_det : residue (w.adicCompletionIntegers E) (ι M.det) =
      residue (w.adicCompletionIntegers E) u.val.det := by
    rw [RingHom.map_det ι, RingHom.map_det (residue _), RingHom.map_det (residue _)]
    congr 1; ext a b; exact hres_entry a b
  have hu_det : IsUnit (ι M.det) := by
    by_contra hnu
    have h0 : residue (w.adicCompletionIntegers E) (ι M.det) = 0 :=
      (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hnu)
    rw [hres_det, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff] at h0
    exact h0 ((Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit)
  have hM_unit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr
      ((isUnit_localizationToCompletionIntegers_iff w _).mp hu_det)
  exact ⟨hM_unit.unit, Matrix.ext fun a b ↦ hres_entry a b⟩

/-- The canonical bijection between the two-block parahoric cosets over
`Localization.AtPrime w.asIdeal` and over `w.adicCompletionIntegers E`. -/
def parahoricCosetsEquiv (n j : ℕ) :
    ParahoricCosets (Localization.AtPrime w.asIdeal) n j ≃
      ParahoricCosets (w.adicCompletionIntegers E) n j := by
  let ι := w.localizationToCompletionIntegers (K := E)
  let toFun : ParahoricCosets (Localization.AtPrime w.asIdeal) n j →
      ParahoricCosets (w.adicCompletionIntegers E) n j :=
    Quotient.lift (fun g ↦ QuotientGroup.mk (GeneralLinearGroup.map ι g)) fun g₁ g₂ h ↦ by
      have h' : g₁⁻¹ * g₂ ∈ parahoricSubgroup (twoBlockLabel j)
          (maximalIdeal (Localization.AtPrime w.asIdeal)) := QuotientGroup.leftRel_apply.mp h
      exact QuotientGroup.eq.mpr (by
        rw [← map_inv, ← map_mul]
        exact (map_localizationToCompletionIntegers_mem_parahoricSubgroup_iff w _).mpr h')
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ =>
    change QuotientGroup.mk (GeneralLinearGroup.map ι g₁) =
      QuotientGroup.mk (GeneralLinearGroup.map ι g₂) at hq
    rw [QuotientGroup.eq, ← map_inv, ← map_mul] at hq
    exact QuotientGroup.eq.mpr
      ((map_localizationToCompletionIntegers_mem_parahoricSubgroup_iff w _).mp hq)
  · intro q
    induction q using QuotientGroup.induction_on with | H u =>
    obtain ⟨g, hg⟩ := exists_lift_gl_localization w u
    refine ⟨QuotientGroup.mk g, ?_⟩
    change QuotientGroup.mk (GeneralLinearGroup.map ι g) = QuotientGroup.mk u
    rw [QuotientGroup.eq, mem_parahoricSubgroup]
    intro a b hab
    have hmul : (((GeneralLinearGroup.map ι g)⁻¹ * u :
        GL (Fin n) (w.adicCompletionIntegers E)).val.map (residue _)) = 1 := by
      rw [Units.val_mul, Matrix.map_mul, ← hg, ← Matrix.map_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have hne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab
    rw [← residue_eq_zero_iff]
    simpa [Matrix.one_apply_ne hne] using congrFun (congrFun hmul a) b

@[simp]
theorem parahoricCosetsEquiv_mk {n j : ℕ} (g : GL (Fin n) (Localization.AtPrime w.asIdeal)) :
    parahoricCosetsEquiv w n j (QuotientGroup.mk g) =
      QuotientGroup.mk (GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := E)) g) :=
  (rfl)

private lemma exists_matrix_localization_of_map_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) E)
    (B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E))
    (h : A.map (algebraMap E (w.adicCompletion E)) =
      B.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))) :
    ∃ M : Matrix (Fin n) (Fin n) (Localization.AtPrime w.asIdeal),
      M.map (algebraMap (Localization.AtPrime w.asIdeal) E) = A ∧
      M.map (w.localizationToCompletionIntegers (K := E)) = B := by
  have hentry (a b : Fin n) :
      algebraMap E (w.adicCompletion E) (A a b) =
        algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E) (B a b) :=
    congrFun (congrFun h a) b
  have hint (a b : Fin n) : IsLocalization.IsInteger (Localization.AtPrime w.asIdeal) (A a b) :=
    (w.isInteger_adicCompletionIntegers_algebraMap_iff (A a b)).mp ⟨B a b, (hentry a b).symm⟩
  choose M hM using hint
  refine ⟨Matrix.of M, Matrix.ext fun a b ↦ hM a b, Matrix.ext fun a b ↦ Subtype.ext ?_⟩
  have h1 := RingHom.congr_fun (w.algebraMap_comp_localizationToCompletionIntegers (K := E)) (M a b)
  simp only [RingHom.comp_apply, hM a b] at h1
  exact h1.trans (hentry a b)

/-- An invertible matrix over `E` whose image in `GL_n(E_w)` lies in `GL_n(𝒪_w)` comes from a
matrix in `GL_n(𝒪_{E,w})`. -/
theorem exists_gl_localization_of_map_eq {n : ℕ} (γ : GL (Fin n) E)
    (u : GL (Fin n) (w.adicCompletionIntegers E))
    (hu : GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) γ =
      GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) u) :
    ∃ g : GL (Fin n) (Localization.AtPrime w.asIdeal),
      GeneralLinearGroup.map (algebraMap (Localization.AtPrime w.asIdeal) E) g = γ ∧
      GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := E)) g = u := by
  have hu' : GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) γ⁻¹ =
      GeneralLinearGroup.map
        (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) u⁻¹ := by
    rw [map_inv, map_inv, hu]
  obtain ⟨M, hM, hMB⟩ := exists_matrix_localization_of_map_eq w γ.val u.val
    (congrArg Units.val hu)
  obtain ⟨N, hN, _⟩ := exists_matrix_localization_of_map_eq w γ⁻¹.val u⁻¹.val
    (congrArg Units.val hu')
  have hinj : Function.Injective (algebraMap (Localization.AtPrime w.asIdeal) E) :=
    IsFractionRing.injective (Localization.AtPrime w.asIdeal) E
  have hmul_one {X Y : Matrix (Fin n) (Fin n) (Localization.AtPrime w.asIdeal)}
      (h : (X * Y).map (algebraMap (Localization.AtPrime w.asIdeal) E) = 1) : X * Y = 1 := by
    refine Matrix.ext fun a b ↦ hinj ?_
    simpa [Matrix.one_apply, apply_ite] using congrFun (congrFun h a) b
  have hMN : M * N = 1 := hmul_one (by rw [Matrix.map_mul, hM, hN, ← Units.val_mul, mul_inv_cancel,
    Units.val_one])
  have hNM : N * M = 1 := hmul_one (by rw [Matrix.map_mul, hN, hM, ← Units.val_mul, inv_mul_cancel,
    Units.val_one])
  exact ⟨⟨M, N, hMN, hNM⟩, Units.ext hM, Units.ext hMB⟩

end Localization

section EdgeCoordinatesLoc

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  (J : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))

/-- On the standard definite space, the `v`-component of `finiteRationalEmbedding γ` is the image
of `γ` under `algebraMap E (v.adicCompletion E)`. -/
theorem proj_finiteRationalEmbedding_standard (v : HeightOneSpectrum (𝓞 E))
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram) :
    proj E (Fin n) v ((FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding γ) =
      GeneralLinearGroup.map (algebraMap E (v.adicCompletion E)) γ.val := by
  rw [(FramedHermitianSpace.standard E (Fin n)).proj_finiteRationalEmbedding,
    FramedHermitianSpace.frame_standard]
  simp

variable
  (c : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n))
  (hc : ∀ q,
    DoubleCoset.mk (FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints J (c q) = q)
  {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
  (hcv : ∀ q, c q ∈ integralOn E (Fin n) {v}) (hJv : J ≤ integralOn E (Fin n) {v})
  (hJ : sphericalSubgroup E (Fin n) v hv ≤ J)
  (hfree : ∀ q,
    mackeySubgroup (c q) J (FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints = ⊥)
  {ϖ : Localization.AtPrime v.asIdeal} (πE : Eˣ) (hϖ : Irreducible ϖ)
  (hπE : algebraMap (Localization.AtPrime v.asIdeal) E ϖ = πE) (j : ℕ)
  (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n j →
    GL (Fin n) (Localization.AtPrime v.asIdeal))
  (hg : ∀ b, QuotientGroup.mk (g b) = b)
  {R H : Type*} [CommRing R] [Fintype H] [DecidableEq H]
  (μ : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
      ParahoricCosets (Localization.AtPrime v.asIdeal) n j → GL H R)

/-- The coset system at `v` attached to localized parahoric representatives `g` and uniformizer
`πE`, for a class `x`. -/
def locEdgeCosetSystem
    (x : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j) : GL (Fin n) (v.adicCompletion E) :=
  (proj E (Fin n) v (c x))⁻¹ *
    (GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))
        (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) (g b)) *
      minusculeDiag (Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE) n j)

@[simp]
theorem locEdgeCosetSystem_def
    (x : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    locEdgeCosetSystem J c πE j g x b =
      (proj E (Fin n) v (c x))⁻¹ *
        (GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))
            (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) (g b)) *
          minusculeDiag (Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE) n j) :=
  (rfl)

/-- The change of basis at the origin of an edge `(x, b)` lifted to
`GL (Fin n) (Localization.AtPrime v.asIdeal)`. -/
private lemma exists_splitEdgeOriginChangeLoc
    (e : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    ∃ h : GL (Fin n) (Localization.AtPrime v.asIdeal),
      GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
        (((FramedHermitianSpace.standard E (Fin n)).splitEdgeRationalPart J c hc hv e.1
            (locEdgeCosetSystem J c πE j g e.1) e.2 :
              unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram).val)⁻¹ *
          GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) (g e.2) *
          minusculeDiag πE n j ∧
      GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) h =
        (FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv e.1
          (locEdgeCosetSystem J c πE j g e.1) e.2 (hcv _) hJv := by
  refine exists_gl_localization_of_map_eq v _ _ ?_
  rw [map_splitEdgeOriginChange, locEdgeCosetSystem, mul_inv_cancel_left]
  simp only [map_mul, map_inv, proj_finiteRationalEmbedding_standard, map_minusculeDiag, mul_assoc]
  have hcomp : GeneralLinearGroup.map (algebraMap E (v.adicCompletion E))
      (GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) (g e.2)) =
      GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))
        (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) (g e.2)) := by
    refine Units.ext (Matrix.ext fun a b ↦ ?_)
    have h := RingHom.congr_fun (v.algebraMap_comp_localizationToCompletionIntegers (K := E))
      ((g e.2).val a b)
    simpa [GeneralLinearGroup.val_map_apply] using h.symm
  rw [hcomp]
  rfl

include hcv hJv hJ hfree hϖ hπE hg in
/-- **Edge coordinates of `T_{v,j}` on the standard definite space over
`Localization.AtPrime v.asIdeal`.** The origin, change of basis at the origin, and target change of
basis live over `𝒪_{E,v}`, so this pairs directly with a
`FrobeniusCycle (Localization.AtPrime v.asIdeal) R N`. -/
def splitEdgeCoordinatesLoc :
    EdgeCoordinates (Localization.AtPrime v.asIdeal) R
      (DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
          Set (finiteAdelicUnitaryGroup E (Fin n)))
        (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) H n j where
  origin e := (FramedHermitianSpace.standard E (Fin n)).splitEdgeOrigin J c hv e.1
    (locEdgeCosetSystem J c πE j g e.1) e.2
  originChange e := (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g e).choose
  targetChange b := (g b)⁻¹
  mk_targetChange_inv b := by rw [inv_inv, hg]
  extra := μ
  origin_prodMk_inverseTranspose_injective := by
    let ϖc := v.localizationToCompletionIntegers (K := E) ϖ
    let πc := Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE
    have hϖc : Irreducible ϖc := v.irreducible_localizationToCompletionIntegers_iff.mpr hϖ
    have hπc : algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E) ϖc = πc := by
      have h := RingHom.congr_fun (v.algebraMap_comp_localizationToCompletionIntegers (K := E)) ϖ
      simp only [RingHom.comp_apply] at h
      exact h.trans (by rw [hπE]; rfl)
    rintro ⟨x, b⟩ ⟨x', b'⟩ heq
    obtain ⟨horigin, hchange⟩ := Prod.mk.inj heq
    have hch1 := (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g (x, b)).choose_spec.2
    have hch2 := (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g (x', b')).choose_spec.2
    have hchange' : (QuotientGroup.mk (GeneralLinearGroup.inverseTranspose
        ((FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv x
          (locEdgeCosetSystem J c πE j g x) b (hcv _) hJv)) :
          ParahoricCosets (v.adicCompletionIntegers E) n j) =
        QuotientGroup.mk (GeneralLinearGroup.inverseTranspose
          ((FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv x'
            (locEdgeCosetSystem J c πE j g x') b' (horigin ▸ hcv _) hJv)) := by
      have hmap := congrArg (parahoricCosetsEquiv v n j) hchange
      simp only [parahoricCosetsEquiv_mk, GeneralLinearGroup.map_inverseTranspose, hch1,
        hch2] at hmap
      exact hmap
    obtain ⟨rfl, hb⟩ :=
      (FramedHermitianSpace.standard E (Fin n)).eq_and_mk_eq_mk_of_splitEdgeOrigin_eq J c hc hv hJv
        hJ hϖc hπc (hcv x) (hcv x') (hcv _) (hfree x)
        (by rw [locEdgeCosetSystem, mul_inv_cancel_left])
        (by rw [locEdgeCosetSystem, mul_inv_cancel_left]) horigin hchange'
    have hb' : parahoricCosetsEquiv v n j b = parahoricCosetsEquiv v n j b' := by
      rw [← hg b, ← hg b', parahoricCosetsEquiv_mk, parahoricCosetsEquiv_mk]
      exact hb
    exact Prod.ext rfl ((parahoricCosetsEquiv v n j).injective hb')

@[simp]
theorem splitEdgeCoordinatesLoc_origin
    (e : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    (splitEdgeCoordinatesLoc J c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).origin e =
      (FramedHermitianSpace.standard E (Fin n)).splitEdgeOrigin J c hv e.1
        (locEdgeCosetSystem J c πE j g e.1) e.2 :=
  (rfl)

@[simp]
theorem splitEdgeCoordinatesLoc_targetChange
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    (splitEdgeCoordinatesLoc J c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).targetChange b =
      (g b)⁻¹ :=
  (rfl)

@[simp]
theorem splitEdgeCoordinatesLoc_extra :
    (splitEdgeCoordinatesLoc J c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).extra = μ :=
  (rfl)

include hcv hJv hJ hfree hϖ hπE hg in
theorem map_splitEdgeCoordinatesLoc_originChange
    (e : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E)
        ((splitEdgeCoordinatesLoc J c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).originChange e) =
      (((FramedHermitianSpace.standard E (Fin n)).splitEdgeRationalPart J c hc hv e.1
          (locEdgeCosetSystem J c πE j g e.1) e.2 :
            unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram).val)⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) (g e.2) *
        minusculeDiag πE n j :=
  (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g e).choose_spec.1

end EdgeCoordinatesLoc

end FramedHermitianSpace

end TauCeti
