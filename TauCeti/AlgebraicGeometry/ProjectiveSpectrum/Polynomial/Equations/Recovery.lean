/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Restriction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-!
# Recovering homogeneous equations from projective quotients

A form restricts to zero as a section of the twist on a projective quotient exactly when a
power of each coordinate sends it into the defining ideal. This tests the scheme structure
on each standard chart, so the criterion also works over rings with nilpotents.
Vanishing of the first quotient's equations on the second gives a unique factorization
of the second quotient through the first. For a finitely generated ideal, it is enough to
check a single sufficiently large degree. It suffices for the restriction maps on the affine
base to factor in that degree. No saturation is required for the factorization.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial Scheme.Modules TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HomogeneousIdeal

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

section Vanishing

variable (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))

open HomogeneousLocalization

/-- A form vanishes on the projective quotient if and only if each coordinate power test
places it in the ideal. The exponent may depend on the coordinate. -/
theorem twistingSheafMap_app_top_eq_zero_iff {d : ℕ}
    (r : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) :
    (Proj.twistingSheafMap I.quotientGradingMk
      (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective) (d : ℤ)).app ⊤
        (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ r) = 0 ↔
      ∀ i : Fin (n + 1), ∃ N : ℕ,
        (MvPolynomial.X i ^ N * r.val : MvPolynomial (Fin (n + 1)) R) ∈ I.toIdeal := by
  rw [Proj.twistingSheafMap_app_toTwistingSheaf]
  let q : I.quotientGrading d := ⟨I.quotientGradingMk r, Graded.map_mem _ r.property⟩
  -- The inverse image of the top open is definitionally the top open of the quotient.
  change Proj.toTwistingSheaf I.quotientGrading (rfl : (d : ℤ) = d) ⊤ q = 0 ↔ _
  rw [Proj.twistingSheaf.toTwistingSheaf_top_eq_zero_iff
    (fun i : Fin (n + 1) ↦ Ideal.Quotient.mk I.toIdeal (X i))
    (fun i ↦ HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (I.mk_X_mem_quotientGrading i))
    I.iSup_basicOpen_eq_top]
  simp only [q, quotientGradingMk_apply, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]

private theorem projι_app_basicOpen_eq_zero_iff (i : Fin (n + 1)) (z : Away 𝒜 (X i)) :
    (I.projι.app (Proj.basicOpen 𝒜 (X i))).hom (Proj.awayToSection 𝒜 (X i) z) = 0 ↔
      Away.map I.quotientGradingMk (X i) z = 0 := by
  rw [I.projι_def]
  let U := Proj.basicOpen 𝒜 (X i)
  let f := Proj.map I.quotientGradingMk
    (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective)
  let W := Proj.basicOpen I.quotientGrading (I.quotientGradingMk (X i))
  have hev : f ⁻¹ᵁ U = W := Proj.map_preimage_basicOpen _ _ _
  let j : W ⟶ f ⁻¹ᵁ U := eqToHom hev.symm
  have hj : f.appLE U W hev.symm.le = f.app U ≫
      (Proj I.quotientGrading).presheaf.map j.op := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  have : IsIso j := by dsimp only [j]; infer_instance
  have hh := congrArg (fun a : CommRingCat.of (Away 𝒜 (X i)) ⟶ Γ(Proj I.quotientGrading, W) ↦
    a.hom z) (Proj.awayToSection_comp_appLE I.quotientGradingMk
    (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective)
    (X_mem_homogeneousSubmodule i))
  have hmap : (f.appLE U W hev.symm.le).hom (Proj.awayToSection 𝒜 (X i) z) =
      (Proj.awayToSection I.quotientGrading (I.quotientGradingMk (X i))).hom
        (Away.map I.quotientGradingMk (X i) z) := by
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using hh
  have hW := map_eq_zero_iff ((Proj I.quotientGrading).presheaf.map j.op).hom
    (ConcreteCategory.bijective_of_isIso ((Proj I.quotientGrading).presheaf.map j.op)).1
    (x := (f.app U).hom (Proj.awayToSection 𝒜 (X i) z))
  have hI := map_eq_zero_iff
    (Proj.awayToSection I.quotientGrading (I.quotientGradingMk (X i))).hom
    (ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway I.quotientGrading (I.quotientGradingMk (X i))
      (Graded.map_mem _ (X_mem_homogeneousSubmodule i)) one_pos).hom).1
    (x := Away.map I.quotientGradingMk (X i) z)
  rw [hj, CommRingCat.hom_comp, RingHom.comp_apply] at hmap
  exact hW.symm.trans ((Iff.of_eq (congrArg (· = 0) hmap)).trans hI)

private theorem projι_ker_le_of_coordinate_power
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (h : ∀ (i : Fin (n + 1)) (d : ℕ) (r : 𝒜 d), r.val ∈ I.toIdeal →
      ∃ k : ℕ, X i ^ k * r.val ∈ J.toIdeal) : I.projι.ker ≤ J.projι.ker := by
  let U (i : Fin (n + 1)) : (Proj 𝒜).affineOpens :=
    ⟨Proj.basicOpen 𝒜 (X i), Proj.isAffineOpen_basicOpen 𝒜 _
      (X_mem_homogeneousSubmodule i) one_pos⟩
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U
    (Proj.iSup_basicOpen_eq_top 𝒜 X (_root_.MvPolynomial.irrelevant_eq_span_X _ _).le)
  intro i
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  intro s hs
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway 𝒜 (X i) (X_mem_homogeneousSubmodule i) one_pos).hom).2 s
  have hz : z ∈ RingHom.ker (Away.map I.quotientGradingMk (X i)) :=
    (I.projι_app_basicOpen_eq_zero_iff i z).mp hs
  apply (J.projι_app_basicOpen_eq_zero_iff i z).mpr
  obtain ⟨d, _, r, hr, hI, rfl⟩ :=
    (Away.mem_ker_map_iff I.quotientGradingMk (X_mem_homogeneousSubmodule i)).mp hz
  rw [Away.map_mk, Away.mk_eq_zero_iff]
  simp only [← map_pow, ← map_mul, quotientGradingMk_apply, Ideal.Quotient.eq_zero_iff_mem]
  rw [nsmul_eq_mul, mul_one] at hr
  exact h i d ⟨r, hr⟩
    (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [quotientGradingMk_apply] using hI))

private theorem existsUnique_projι_factor_of_coordinate_power
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (h : ∀ (i : Fin (n + 1)) (d : ℕ) (r : 𝒜 d), r.val ∈ I.toIdeal →
      ∃ k : ℕ, X i ^ k * r.val ∈ J.toIdeal) :
    ∃! f : Proj J.quotientGrading ⟶ Proj I.quotientGrading, f ≫ I.projι = J.projι := by
  have hh := I.projι_ker_le_of_coordinate_power J h
  exact ⟨IsClosedImmersion.lift I.projι J.projι hh, IsClosedImmersion.lift_fac _ _ _,
    fun g hg ↦ (cancel_mono I.projι).mp (hg.trans (IsClosedImmersion.lift_fac _ _ _).symm)⟩

/-- The second projective quotient factors through the first one over projective space
if all homogeneous equations of the first quotient vanish on the second. -/
theorem existsUnique_comp_projι_eq_of_twistingSheafMap_app_top_eq_zero
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (h : ∀ (d : ℕ) (r : 𝒜 d),
      r.val ∈ I.toIdeal →
        (Proj.twistingSheafMap J.quotientGradingMk
          (irrelevant_le_map_of_surjective _ J.quotientGradingMk_surjective) (d : ℤ)).app ⊤
            (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ r) = 0) :
    ∃! f : Proj J.quotientGrading ⟶ Proj I.quotientGrading, f ≫ I.projι = J.projι :=
  I.existsUnique_projι_factor_of_coordinate_power J fun i d r hr ↦
    (J.twistingSheafMap_app_top_eq_zero_iff r).mp (h d r hr) i

private def coordinateLocalizationContraction (i : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin (n + 1)) R) :=
  let a := algebraMap (MvPolynomial (Fin (n + 1)) R)
    (Localization.Away (X i : MvPolynomial (Fin (n + 1)) R))
  (I.toIdeal.map a).comap a

private theorem mem_coordinateLocalizationContraction_iff (i : Fin (n + 1))
    (r : MvPolynomial (Fin (n + 1)) R) :
    r ∈ I.coordinateLocalizationContraction i ↔ ∃ k : ℕ, X i ^ k * r ∈ I.toIdeal := by
  simp only [coordinateLocalizationContraction, Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (X i : MvPolynomial (Fin (n + 1)) R)),
    Submonoid.mem_powers_iff, exists_exists_eq_and]

private theorem mem_coordinateLocalizationContraction_of_pow_mul (i : Fin (n + 1)) (k : ℕ)
    (r : MvPolynomial (Fin (n + 1)) R)
    (h : X i ^ k * r ∈ I.coordinateLocalizationContraction i) :
    r ∈ I.coordinateLocalizationContraction i := by
  obtain ⟨l, hl⟩ := (I.mem_coordinateLocalizationContraction_iff i _).mp h
  exact (I.mem_coordinateLocalizationContraction_iff i _).mpr
    ⟨l + k, by simpa only [pow_add, mul_assoc] using hl⟩

/-- If `I` is finitely generated, one sufficiently large degree of its equations suffices
for the factorization criterion. The same bound works for every target ideal. -/
theorem exists_forall_existsUnique_comp_projι_eq_of_twistingSheafMap_app_top_eq_zero
    (hI : I.toIdeal.FG) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∀ (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
      (∀ (r : 𝒜 d), r.val ∈ I.toIdeal →
        (Proj.twistingSheafMap J.quotientGradingMk
          (irrelevant_le_map_of_surjective _ J.quotientGradingMk_surjective) (d : ℤ)).app ⊤
            (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ r) = 0) →
      ∃! f : Proj J.quotientGrading ⟶ Proj I.quotientGrading, f ≫ I.projι = J.projι := by
  obtain ⟨D, hD⟩ := I.toIdeal.exists_forall_le_iff_homogeneous_mem_of_coordinate_power
    I.isHomogeneous hI
  refine ⟨D, fun d hd J h ↦ I.existsUnique_projι_factor_of_coordinate_power J ?_⟩
  intro i e r hr
  apply (J.mem_coordinateLocalizationContraction_iff i r.val).mp
  refine ((hD d hd i _ (J.mem_coordinateLocalizationContraction_of_pow_mul i)).mpr ?_) hr
  exact fun f hf hfd ↦ (J.mem_coordinateLocalizationContraction_iff i f).mpr
    ((J.twistingSheafMap_app_top_eq_zero_iff ⟨f, hfd⟩).mp (h ⟨f, hfd⟩ hf) i)

end Vanishing

local notation "p" => Proj.toSpecCoeff 𝒜

private theorem projRestriction_eq_zero_of_factors (I J : HomogeneousIdeal 𝒜) {d : ℕ}
    (r : 𝒜 d)
    (a : (pushforward p).obj ((pushforward I.projι).obj
      (Proj.twistingSheaf I.quotientGrading (d : ℤ))) ⟶
      (pushforward p).obj ((pushforward J.projι).obj
        (Proj.twistingSheaf J.quotientGrading (d : ℤ))))
    (ha : I.projRestriction d ≫ a = J.projRestriction d)
    (hr : r.val ∈ I.toIdeal) :
    (Proj.twistingSheafMap J.quotientGradingMk
      (irrelevant_le_map_of_surjective _ J.quotientGradingMk_surjective) (d : ℤ)).app ⊤
        (Proj.toTwistingSheaf _ (rfl : (d : ℤ) = d) ⊤ r) = 0 := by
  let U : (Proj 𝒜).Opens := p ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens)
  let s : Γ(Proj.twistingSheaf 𝒜 (d : ℤ), U) := Proj.toTwistingSheaf _ (rfl : (d : ℤ) = d) U r
  -- Global sections of the pushforward evaluate on `U` by definition.
  let t : Γ((pushforward p).obj (Proj.twistingSheaf 𝒜 (d : ℤ)), ⊤) := s
  let e (K : HomogeneousIdeal 𝒜) := (pushforwardCongr K.projι_def).inv.app
    (Proj.twistingSheaf K.quotientGrading (d : ℤ))
  let ρ (K : HomogeneousIdeal 𝒜) := Proj.twistingSheafMap K.quotientGradingMk
    (irrelevant_le_map_of_surjective _ K.quotientGradingMk_surjective) (d : ℤ)
  let vanishes (K : HomogeneousIdeal 𝒜) (W : (Proj 𝒜).Opens) : Prop :=
    (ρ K).app W (Proj.toTwistingSheaf _ (rfl : (d : ℤ) = d) W r) = 0
  -- Evaluate the component equality on the inverse-image open of the ambient projective space.
  have hEval (K : HomogeneousIdeal 𝒜) : (K.projRestriction d).app ⊤ t =
      (e K).app U ((ρ K).app U s) :=
    (congrArg (fun a : Γ(Proj.twistingSheaf 𝒜 (d : ℤ), U) ⟶
      Γ((pushforward K.projι).obj (Proj.twistingSheaf K.quotientGrading (d : ℤ)), U) ↦ a s)
      (K.projRestriction_app d ⊤)).trans (ConcreteCategory.comp_apply _ _ _)
  have hU : U = ⊤ := (Proj.toSpecCoeff 𝒜).preimage_top
  have hI₀ : vanishes I ⊤ := (I.twistingSheafMap_app_top_eq_zero_iff r).mpr
    (fun i ↦ ⟨0, by simpa using hr⟩)
  have hI : (I.projRestriction d).app ⊤ t = 0 := by
    have h : (ρ I).app U s = 0 := (congrArg (vanishes I) hU).mpr hI₀
    exact (hEval I).trans ((congrArg ((e I).app U) h).trans (map_zero _))
  have hJ : (J.projRestriction d).app ⊤ t = 0 := by
    rw [← ha, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hI, map_zero]
  have he : IsIso (e J) := by dsimp only [e]; infer_instance
  have : IsIso ((e J).app U) := Hom.isIso_iff_isIso_app.mp he U
  have hmap : (e J).app U 0 = 0 := by rw [map_zero]
  have hzero := (ConcreteCategory.bijective_of_isIso ((e J).app U)).injective
    ((hEval J).symm.trans (hJ.trans hmap.symm))
  exact (congrArg (vanishes J) hU).mp hzero

/-- For a finitely generated ideal `I`, a factorization of the restriction maps on the affine
base in large degree induces a unique factorization of `Proj J` through `Proj I` over the
ambient projective space. -/
theorem exists_forall_existsUnique_comp_projι_eq_of_projRestriction_factors
    (I : HomogeneousIdeal 𝒜)
    (hI : I.toIdeal.FG) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∀ (J : HomogeneousIdeal 𝒜) (a : (pushforward p).obj ((pushforward I.projι).obj
        (Proj.twistingSheaf I.quotientGrading (d : ℤ))) ⟶
        (pushforward p).obj ((pushforward J.projι).obj
          (Proj.twistingSheaf J.quotientGrading (d : ℤ)))),
      I.projRestriction d ≫ a = J.projRestriction d →
      ∃! f : Proj J.quotientGrading ⟶ Proj I.quotientGrading, f ≫ I.projι = J.projι := by
  obtain ⟨D, hD⟩ :=
    I.exists_forall_existsUnique_comp_projι_eq_of_twistingSheafMap_app_top_eq_zero hI
  exact ⟨D, fun d hd J a ha ↦
    hD d hd J fun r hr ↦ I.projRestriction_eq_zero_of_factors J r a ha hr⟩

end HomogeneousIdeal
