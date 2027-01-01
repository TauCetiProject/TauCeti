/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Multiplicity
import TauCeti.AlgebraicGeometry.Blowup.Locality
import TauCeti.RingTheory.Regular.AssociatedGraded
public import TauCeti.AlgebraicGeometry.Blowup.Smooth.Center
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Regular.Stalk
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Total transforms along regular centers

The total-transform formula on an affine locally Noetherian integral scheme applies to a principal
equation of exact finite order along a weakly regular center with domain quotient. On a smooth
scheme over a field, the total transform of a smooth effective Cartier divisor containing a
smooth center is the exceptional ideal times the strict-transform ideal.
Over a perfect field, the strict transform of a smooth closed subscheme containing the smooth
center is smooth.
-/

public section

open CategoryTheory Ideal IsLocalRing TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

section Affine

variable [IsAffine X] [IsLocallyNoetherian X]
  [IsDomain Γ(X, (⊤ : X.Opens))]

/-- On an affine locally Noetherian integral scheme, a principal equation for an effective Cartier
divisor of exact finite order along a weakly regular center gives a total transform equal to
the corresponding exceptional power times the strict-transform ideal, provided the quotient
by the center is a domain. -/
theorem comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isWeaklyRegular
    (P D : X.IdealSheafData) {rs : List Γ(X, (⊤ : X.Opens))}
    (hreg : RingTheory.Sequence.IsWeaklyRegular Γ(X, (⊤ : X.Opens)) rs)
    (hspan : Ideal.ofList rs = P.ideal ⟨⊤, isAffineOpen_top X⟩)
    [IsDomain (Γ(X, (⊤ : X.Opens)) ⧸ P.ideal ⟨⊤, isAffineOpen_top X⟩)]
    {f : Γ(X, (⊤ : X.Opens))} (hD : D.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {f})
    {m : ℕ} (hf : f ∈ P.ideal ⟨⊤, isAffineOpen_top X⟩ ^ m)
    (hf' : f ∉ P.ideal ⟨⊤, isAffineOpen_top X⟩ ^ (m + 1)) :
    D.comap P.blowupToBase = (P.comap P.blowupToBase) ^ m * (P.blowupMap D.subschemeι).ker := by
  let U := isAffineOpen_top X
  let I := P.ideal ⟨⊤, U⟩
  let a : Fin rs.length → Γ(X, (⊤ : X.Opens)) := rs.get
  have ha : Ideal.span (Set.range a) = I := by
    have he : Set.range a = {x | x ∈ rs} := by
      ext x
      exact List.mem_iff_get.symm
    rw [he]
    exact hspan
  have ha₂ (i : Fin rs.length) : a i ∉ I ^ 2 := by
    intro hi
    have hx := hreg.associatedGradedEquiv_X hspan i
    have hz : hreg.associatedGradedEquiv hspan (MvPolynomial.X i) = 0 :=
      hx.trans ((Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr hi)
    exact MvPolynomial.X_ne_zero i ((hreg.associatedGradedEquiv hspan).injective
      (hz.trans (map_zero _).symm))
  have haReg (i : Fin rs.length) : IsLeftRegular (a i) :=
    (IsRegular.of_ne_zero (a := a i) fun h ↦ ha₂ i (h ▸ Ideal.zero_mem _)).left
  have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  have := hreg.isDomain_associatedGraded hspan
  have : IsIso (P.blowupChart U) := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (by rw [opensRange_blowupChart, Scheme.Hom.preimage_top])
  apply (comap_inj_of_isIso (P.blowupChart U)).mp
  rw [comap_mul, comap_pow]
  exact P.comap_blowupToBase_blowupChart_eq_pow_mul_ker_blowupMap D U a ha ha₂ haReg hD hf hf'

end Affine

section SmoothPair

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [Smooth f]

omit [Smooth f] in
private theorem notMem_stalkIdeal_pow_two_of_isEffectiveCartier
    (P D : X.IdealSheafData) [Smooth (D.subschemeι ≫ f)] (hD : D.IsEffectiveCartier)
    (hDP : D ≤ P) {x : X} (hx : x ∈ P.support) {h : X.presheaf.stalk x}
    (hh : D.stalkIdeal x = Ideal.span {h}) :
    h ∉ P.stalkIdeal x ^ 2 := by
  have hord : D.stalkOrder x = 1 := by
    have hxD : x ∈ D.support := support_antitone hDP hx
    obtain ⟨w, hw⟩ : x ∈ Set.range D.subschemeι := by rwa [D.range_subschemeι]
    have : IsRegularLocalRing (D.subscheme.presheaf.stalk w) :=
      isRegularLocalRing_stalk_of_smooth (D.subschemeι ≫ f) w
    exact hw ▸ hD.stalkOrder_subschemeι_eq_one_of_isRegularLocalRing w
  have hP : P.stalkIdeal x ≤ maximalIdeal (X.presheaf.stalk x) := by
    have hp : (1 : ℕ∞) ≤ P.stalkOrder x := (P.one_le_stalkOrder_iff x).mpr hx
    simpa only [pow_one] using (P.natCast_le_stalkOrder_iff x 1).mp (by simpa using hp)
  intro ht
  have hd : D.stalkIdeal x ≤ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
    rw [hh, Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_right_mono hP 2 ht
  have hd' := (D.natCast_le_stalkOrder_iff x 2).mpr hd
  rw [hord] at hd'
  norm_num at hd'

private theorem comap_blowupToBase_eq_mul_ker_blowupMap_at_smooth_center
    (P D : X.IdealSheafData) [Smooth (P.subschemeι ≫ f)] [Smooth (D.subschemeι ≫ f)]
    (hD : D.IsEffectiveCartier) (hDP : D ≤ P) {x : X} (hx : x ∈ P.support) :
    let ψ := X.fromSpecStalk x
    let P' := P.comap ψ
    let D' := D.comap ψ
    D'.comap P'.blowupToBase =
      (P'.comap P'.blowupToBase) * (P'.blowupMap D'.subschemeι).ker := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let R := X.presheaf.stalk x
  let Y := Spec R
  let ψ := X.fromSpecStalk x
  let P' := P.comap ψ
  let D' := D.comap ψ
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let V : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  have he (J : X.IdealSheafData) : (J.comap ψ).ideal V = (J.stalkIdeal x).map e.toRingHom := by
    rw [RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom, Iso.symm_hom]
    exact J.ideal_comap_fromSpecStalk_top x
  have : IsRegularLocalRing R := isRegularLocalRing_stalk_of_smooth f _
  have : IsRegularLocalRing Γ(Y, (⊤ : Y.Opens)) := IsRegularLocalRing.of_ringEquiv e
  have : IsDomain Γ(Y, (⊤ : Y.Opens)) := TauCeti.IsRegularLocalRing.isDomain
  -- Transfer regularity of the center quotient to the affine stalk spectrum.
  have hQR : IsRegularLocalRing (R ⧸ P.stalkIdeal x) :=
    P.isRegularLocalRing_quotient_stalkIdeal_of_smooth f hx
  have : IsRegularLocalRing (Γ(Y, (⊤ : Y.Opens)) ⧸ P'.ideal V) :=
    IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv _ _ e (he P))
  have : IsDomain (Γ(Y, (⊤ : Y.Opens)) ⧸ P'.ideal V) := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨rs, hrs, hr⟩ :=
    Ideal.exists_isRegular_ofList_eq_of_isRegularLocalRing_quotient (P.stalkIdeal x)
  have hspan : Ideal.ofList (rs.map e.toRingHom) = P'.ideal V := by
    rw [← Ideal.map_ofList, hrs, he P]
  -- A local equation of the divisor has order one and lies in the center ideal.
  obtain ⟨h, -, hh⟩ := hD.exists_stalkIdeal_eq_span_singleton x
  have hD' : D'.ideal V = Ideal.span {e h} := by
    rw [he D, hh, Ideal.map_span, Set.image_singleton]
    -- The ring-hom coercion agrees with the ring equivalence on the generator.
    rfl
  have hmem : h ∈ P.stalkIdeal x := stalkIdeal_mono hDP x (hh ▸ Ideal.subset_span (by simp))
  have hnot := notMem_stalkIdeal_pow_two_of_isEffectiveCartier f P D hD hDP hx hh
  have hf : e h ∈ P'.ideal V ^ 1 := by
    rw [pow_one, he P]
    exact Ideal.mem_map_of_mem e.toRingHom hmem
  have hf' : e h ∉ P'.ideal V ^ (1 + 1) := by
    rw [he P, ← Ideal.map_pow]
    intro hq
    have hq' : h ∈ (Ideal.map e.toRingHom (P.stalkIdeal x ^ 2)).comap e.toRingHom := hq
    rw [Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hq'
    exact hnot hq'
  simpa only [pow_one] using P'.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isWeaklyRegular D'
    (hr.map_of_bijective e.bijective).toIsWeaklyRegular hspan hD' hf hf'

/-- On a smooth scheme over a field, let a smooth effective Cartier divisor contain a smooth
center. The total transform of the divisor is the product of the exceptional ideal and the
strict-transform ideal. -/
theorem IsEffectiveCartier.comap_blowupToBase_eq_mul_ker_blowupMap_of_smooth
    (P D : X.IdealSheafData) [Smooth (P.subschemeι ≫ f)] [Smooth (D.subschemeι ≫ f)]
    (hD : D.IsEffectiveCartier) (hDP : D ≤ P) :
    D.comap P.blowupToBase = P.comap P.blowupToBase * (P.blowupMap D.subschemeι).ker := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine P.eq_of_comap_blowupMap_fromSpecStalk_of_comap_exceptionalCompl ?_ ?_
  · intro p hp
    rw [comap_mul, comap_comap_blowupMap, comap_comap_blowupMap,
      comap_ker_blowupMap_subschemeι_blowupMap_of_flat]
    exact comap_blowupToBase_eq_mul_ker_blowupMap_at_smooth_center f P D hD hDP hp
  · let W : P.blowup.Opens := (P.comap P.blowupToBase).support.compl
    have hW : (P.comap P.blowupToBase).comap W.ι = ⊤ :=
      (comap_eq_top_iff _ _).mpr (Scheme.Opens.ι_preimage_self W)
    dsimp only
    rw [comap_mul, hW, ← one_eq_top, one_mul,
      comap_ker_blowupMap_subschemeι_compl_support_eq_comap]

omit [Smooth f] in
/-- Over a perfect field, the strict transform of a smooth closed subscheme containing the smooth
center is smooth over the ground field. -/
theorem smooth_ker_blowupMap_of_smooth_subscheme [PerfectField k] (P D : X.IdealSheafData)
    [Smooth (P.subschemeι ≫ f)] [Smooth (D.subschemeι ≫ f)] (hDP : D ≤ P) :
    Smooth (((P.blowupMap D.subschemeι).ker).subschemeι ≫ P.blowupToBase ≫ f) := by
  let C := P.comap D.subschemeι
  have hker : P.subschemeι.ker = (C.subschemeι ≫ D.subschemeι).ker := by
    rw [P.ker_subschemeι, Scheme.Hom.ker_comp, C.ker_subschemeι,
      map_comap_of_isClosedImmersion, D.ker_subschemeι, sup_eq_left.mpr hDP]
  let g := C.subschemeι ≫ D.subschemeι
  let u := IsClosedImmersion.lift P.subschemeι g hker.le
  have : IsIso u := IsClosedImmersion.isIso_lift P.subschemeι g hker
  have hu : u ≫ P.subschemeι = g := IsClosedImmersion.lift_fac _ _ _
  have : Smooth (C.subschemeι ≫ D.subschemeι ≫ f) := by
    have hu' : u ≫ P.subschemeι = C.subschemeι ≫ D.subschemeι := hu
    rw [← Category.assoc, ← hu', Category.assoc]
    infer_instance
  have hC : Smooth (C.blowupToBase ≫ D.subschemeι ≫ f) :=
    C.smooth_blowupToBase_comp_of_smooth_subscheme (D.subschemeι ≫ f)
  let b := P.blowupMap D.subschemeι
  let L := b.ker
  have hL : L.subschemeι.ker = b.ker := L.ker_subschemeι
  let v := IsClosedImmersion.lift L.subschemeι b hL.le
  have : IsIso v := IsClosedImmersion.isIso_lift L.subschemeι b hL
  have hv : v ≫ L.subschemeι = b := IsClosedImmersion.lift_fac _ _ _
  -- Identify the inclusion of the strict transform with the blowup map via its lift.
  have hb : Smooth (b ≫ P.blowupToBase ≫ f) := by
    rw [← Category.assoc b, P.blowupMap_blowupToBase, Category.assoc]
    exact hC
  have he : L.subschemeι = inv v ≫ b := by rw [← hv, IsIso.inv_hom_id_assoc]
  have : Smooth (L.subschemeι ≫ P.blowupToBase ≫ f) := by
    rw [he, Category.assoc]
    infer_instance
  exact this

end SmoothPair

end AlgebraicGeometry.Scheme.IdealSheafData
