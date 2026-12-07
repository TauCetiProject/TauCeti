/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FromSections

/-!
# The cubic equation on the ratio charts of a weighted linear system
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

/-- The three weight-three sections giving the cubic map associated with a pole relation. -/
@[expose] noncomputable def weierstrassPoleCoordinates {X : Scheme.{u}} {L : X.Modules}
    {U : X.Opens} (u : Γ(X, U)) (z : Γ(L, U)) (x : Γ(tensorPow L 2, U))
    (y : Γ(tensorPow L 3, U)) : Fin 3 → Γ(tensorPow L 3, U) :=
  ![u • mulTensorPowSections x (tensorPowSection z 1), u • y, tensorPowSection z 3]

variable {X : Scheme.{u}} {U : X.Opens}

private theorem equation_of_locally_equation (W : WeierstrassCurve.Projective Γ(X, U))
    (P : Fin 3 → Γ(X, U))
    (h : ∀ p ∈ U, ∃ (V : X.Opens) (j : V ⟶ U), p ∈ V ∧
      (W.map (X.presheaf.map j.op).hom).Equation ((X.presheaf.map j.op).hom ∘ P)) :
    W.Equation P := by
  rw [WeierstrassCurve.Projective.equation_iff]
  apply TopCat.Presheaf.section_ext X.sheaf U
  intro p hp
  obtain ⟨V, j, hpV, hv⟩ := h p hp
  refine (X.sheaf.presheaf.germ_res_apply j p hpV _).symm.trans
    ((congrArg (X.sheaf.presheaf.germ V p hpV) ?_).trans
      (X.sheaf.presheaf.germ_res_apply j p hpV (0 : Γ(X, U))))
  change (X.presheaf.map j.op).hom _ = (X.presheaf.map j.op).hom 0
  rw [WeierstrassCurve.Projective.equation_iff] at hv
  simpa only [Function.comp_apply, map_add, map_mul, map_sub, map_pow, map_zero,
    WeierstrassCurve.Projective.map, WeierstrassCurve.map] using hv

private theorem map_poleCoordinates_of_frame (L : InvertibleSheaf X) (u : Γ(X, ⊤))
    (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤))
    {V : X.Opens} (e : Γ(L.obj, V)) (a b d : Γ(X, V))
    (ha : a • e = L.obj.presheaf.map V.leTop.op z)
    (hb : b • tensorPowSection e 2 = (tensorPow L.obj 2).presheaf.map V.leTop.op x)
    (hd : d • tensorPowSection e 3 = (tensorPow L.obj 3).presheaf.map V.leTop.op y)
    (i : Fin 3) :
    let u' := X.presheaf.map V.leTop.op u
    (tensorPow L.obj 3).presheaf.map V.leTop.op (weierstrassPoleCoordinates u z x y i) =
      ![u' * b * a, u' * d, a ^ 3] i • tensorPowSection e 3 := by
  fin_cases i
  · change (tensorPow L.obj 3).presheaf.map V.leTop.op
      (u • mulTensorPowSections x (tensorPowSection z 1)) = _
    rw [AlgebraicGeometry.Scheme.Modules.map_smul, map_mulTensorPowSections V.leTop x _,
      map_tensorPowSection V.leTop z 1, ← ha, ← hb, tensorPowSection_smul,
      mulTensorPowSections_smul_tensorPowSection e b (a ^ 1) 2 1, pow_one, smul_smul]
    simp [mul_assoc]
  · change (tensorPow L.obj 3).presheaf.map V.leTop.op (u • y) = _
    rw [AlgebraicGeometry.Scheme.Modules.map_smul, ← hd, smul_smul]
    rfl
  · exact (map_tensorPowSection V.leTop z 3).trans
      ((congrArg (fun v ↦ tensorPowSection v 3) ha.symm).trans (tensorPowSection_smul a e 3))

private theorem equation_sectionRatio_of_frame (M : InvertibleSheaf X) (s : Fin 3 → Γ(M.obj, ⊤))
    (i : Fin 3) {V : X.Opens} (hV : V ≤ M.obj.nonvanishingLocus (s i))
    (e : Γ(M.obj, V)) (P : Fin 3 → Γ(X, V))
    (hs : ∀ k, M.obj.presheaf.map V.leTop.op (s k) = P k • e)
    (W : WeierstrassCurve.Projective Γ(X, V)) (hP : W.Equation P) :
    W.Equation ((X.presheaf.map (homOfLE hV).op).hom ∘ M.sectionRatio s i) := by
  have he : V ≤ M.obj.nonvanishingLocus e := by
    have h := congrArg M.obj.nonvanishingLocus (hs i)
    rw [nonvanishingLocus_map, inf_eq_left.mpr hV, nonvanishingLocus_smul] at h
    exact h.le.trans inf_le_right
  let ψ := (X.presheaf.map (homOfLE hV).op).hom
  have hgen : V ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map V.leTop.op (s i)) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl hV
  have hinj := injective_smul_of_le_nonvanishingLocus he
  have hunit : IsUnit (P i) := by
    obtain ⟨v, hv⟩ := surjective_smul_of_le_nonvanishingLocus hgen e
    have h' : v * P i = 1 := by
      apply hinj
      dsimp only
      rw [mul_smul, ← hs i, one_smul]
      exact hv
    exact isUnit_of_dvd_one ⟨v, h'.symm.trans (mul_comm _ _)⟩
  have hcoeff (k : Fin 3) : ψ (M.sectionRatio s i k) * P i = P k := by
    apply hinj
    dsimp only
    rw [mul_smul, ← hs i, ← hs k]
    exact M.map_sectionRatio_smul s i k hV
  have hv : P = P i • (ψ ∘ M.sectionRatio s i) := funext fun k ↦
    (hcoeff k).symm.trans (mul_comm _ _)
  exact (W.equation_smul _ hunit).mp (hv ▸ hP)

variable {R : Type u} [CommRing R]

/-- Every weighted global pole relation implies the ordinary cubic equation in the ratios
on each chart of the weight-three coordinates. This holds on arbitrary schemes. -/
theorem sectionEquation_weierstrassPoleCoordinates (c : Fin 6 → R) (φ : R →+* Γ(X, ⊤))
    (L : InvertibleSheaf X) (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤))
    (y : Γ(tensorPow L.obj 3, ⊤))
    (h : mulTensorPowSections y y = ∑ i, φ (c i) • weierstrassPoleMonomials z x y i) :
    (weierstrassCurveOfPoleRelation c).SectionEquation (L.objTensorPow 3)
      (weierstrassPoleCoordinates (φ (c 5)) z x y) φ := by
  let W := weierstrassCurveOfPoleRelation c
  let M := L.objTensorPow 3
  let s := weierstrassPoleCoordinates (φ (c 5)) z x y
  intro i
  let U := M.obj.nonvanishingLocus (s i)
  let r := M.sectionRatio s i
  let φU := (X.presheaf.map U.leTop.op).hom.comp φ
  change (W.toProjective.map φU).Equation r
  apply equation_of_locally_equation
  intro p hp
  obtain ⟨V, e, a, b, d, hpV, hVU, _, hepow, ha, hb, hd⟩ :=
    exists_weierstrassPole_frame L hp z x y
  let j := homOfLE hVU
  refine ⟨V, j, hpV, ?_⟩
  let φV := (X.presheaf.map V.leTop.op).hom.comp φ
  let ψ := (X.presheaf.map j.op).hom
  have hφ : ψ.comp φU = φV := by
    ext t
    change X.presheaf.map j.op (X.presheaf.map U.leTop.op (φ t)) = X.presheaf.map V.leTop.op (φ t)
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  let P : Fin 3 → Γ(X, V) := ![φV (c 5) * b * a, φV (c 5) * d, a ^ 3]
  have hP : (W.toProjective.map φV).Equation P :=
    weierstrassCurveOfPoleRelation_equation c φV a b d
      (sq_eq_sum_weierstrassWeightedMonomials_of_frame L z x y c φ h e a b d
        (hepow 6 (by decide)) ha hb hd)
  have hs := map_poleCoordinates_of_frame L (φ (c 5)) z x y e a b d ha hb hd
  have hcurve : (W.toProjective.map φU).map ψ = W.toProjective.map φV :=
    (WeierstrassCurve.map_map _ _ _).trans (congrArg W.map hφ)
  rw [hcurve]
  exact equation_sectionRatio_of_frame M s i hVU _ P hs _ hP

end TauCeti.AlgebraicGeometry
