/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.BallFamily
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.NegReflection
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.FiniteClasses
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.LeftAction

/-!
# Finite covers by analytic theta families

For a CM type with at least two embeddings, a ball family covers the marked moduli points
with a given signed frame. At open levels contained in `GU⁺`, including nonzero principal
levels, finitely many such families cover the moduli points up to level isomorphism.

## Main results

* `TauCeti.ModuliPoint.exists_analyticFamily_with_frame`: one family covers all points
  with a given frame for any initial marking.
* `TauCeti.ModuliPoint.exists_finite_analyticFamily_isLevelIso`: finite coverage at an open level.
* `TauCeti.ModuliPoint.exists_finite_analyticFamily_isLevelIso_similitudePrincipalLevel`:
  finite coverage at a nonzero principal level.

## References

* The construction follows the finite signed-frame argument for
  `New.Variety.ModuliPoint.exists_finite_analyticFamily_isLevelIso` in
  `Lib/Shimura/IntegralModel/BallImmersion` of
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0).
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti.ModuliPoint

open PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} [Fintype Φ]
  [Nontrivial Φ] {φ₀ : Φ} {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] {ι : Type*}
  (D : PELData E Φ φ₀ n)

/-- For PEL data with a second CM embedding and `#n = #m + 1`, one analytic theta family
with the frame of `a` reaches every marked point of that frame with any initial marking `p`. -/
theorem exists_analyticFamily_with_frame (hcard : Fintype.card n = Fintype.card m + 1)
    (p : ι → Φ → n → ℂ) (a : ModuliPoint Φ φ₀ n ι) :
    ∃ f : AnalyticFamily D (m → ℂ) (Φ → n → ℂ), f.frame = a.frame ∧
      ∀ b : ModuliPoint Φ φ₀ n ι, b.frame = a.frame →
        ∃ q ∈ f.domain ×ˢ Set.univ, f.point p q = b := by
  obtain ⟨β, hβ, hβ₀, hpos⟩ := isSignedFrame_iff.1 a.isSignedFrame
  have hH := hβ.isHermitian.map (φ₀ : E →+* ℂ) (complexEmbedding_complexConj E φ₀)
  obtain ⟨u, hu, hJ⟩ := a.isNegReflection.exists_eq_neg_val_reflection hH hβ₀
  have hu' : 0 < RCLike.re (star u ⬝ᵥ β.map φ₀ *ᵥ u) := by
    rw [RCLike.re_eq_complex_re]
    exact (Complex.pos_iff.mp hu).1
  obtain ⟨e, he, horth, -⟩ := hH.exists_linearEquiv_starConvex_positiveBall hu' hcard
  have hneg (d : m → ℂ) (hd : d ≠ 0) :
      RCLike.re (e.symm (0, d) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (0, d))) < 0 := by
    let w := star (e.symm (0, d))
    have hw : w ≠ 0 := star_ne_zero.mpr <| e.symm.map_ne_zero_iff.mpr fun hz ↦
      hd (congrArg Prod.snd hz)
    have hwu : star w ⬝ᵥ β.map φ₀ *ᵥ u = 0 := by simp only [w, star_star, horth]
    have huw : star u ⬝ᵥ β.map φ₀ *ᵥ w = 0 := by
      rw [← hH.star_dotProduct_mulVec_comm, hwu, star_zero]
    have hJw : a.reflection *ᵥ w = -w := by
      rw [hJ, neg_mulVec, unitaryGroupOf.reflection_mulVec_of_dotProduct_eq_zero hH u huw]
    have h := hβ₀.dotProduct_mulVec_pos hw
    rw [← mulVec_mulVec, hJw, mulVec_neg, dotProduct_neg, neg_pos] at h
    rw [RCLike.re_eq_complex_re]
    simpa only [w, star_star] using (Complex.neg_iff.mp h).1
  have hball : ((β.map φ₀).positiveBall e).Nonempty :=
    ⟨0, (zero_mem_positiveBall_iff_of_apply_eq he).2 (by simpa only [star_star] using hu')⟩
  obtain ⟨f, hdom, hf, hY, href⟩ := exists_analyticFamily_positiveBall D hβ hpos hneg hball
  subst β
  refine ⟨f, hf, fun b hb ↦ ?_⟩
  obtain ⟨φ₁, hφ₁⟩ := exists_ne φ₀
  refine f.exists_point_eq_of_ne hφ₁ (fun d ↦ ?_) (by rw [hdom])
    (fun d hd ↦ (href d hd).1) p b (hb.trans hf.symm)
  rcases eq_or_ne d 0 with rfl | hd
  · simp [Prod.mk_zero_zero]
  · exact (hneg d hd).le

/-- For PEL data with a second CM embedding and `#n = #m + 1`, finitely many analytic theta
families cover all marked moduli points at the level `GU ∩ V` for `V` open in the adelic general
linear group and `GU ∩ V ⊆ GU⁺`. Use parameters in their domains and zero initial markings. -/
theorem exists_finite_analyticFamily_isLevelIso {V : Subgroup (GL n 𝔸ᶠ[E])}
    (hV : IsOpen (V : Set (GL n 𝔸ᶠ[E])))
    (hplus : (unitarySimilitudes E n ⊓ V).toSubmonoid ≤ unitarySimilitudesPlus E n)
    (hcard : Fintype.card n = Fintype.card m + 1) :
    ∃ F : Set (AnalyticFamily D (m → ℂ) (Φ → n → ℂ)), F.Finite ∧
      ∀ a : ModuliPoint Φ φ₀ n ι,
        ∃ f ∈ F, ∃ q ∈ f.domain ×ˢ Set.univ, ∃ z : GL n E,
          IsLevelIso (unitarySimilitudes E n ⊓ V) z a (f.point 0 q) := by
  let K := unitarySimilitudes E n ⊓ V
  let rational := GeneralLinearGroup.map (n := n) (algebraMap E 𝔸ᶠ[E])
  let classOf (a : ModuliPoint Φ φ₀ n ι) := DoubleCoset.mk rational.range K a.frame
  let classes := Set.range classOf
  have hfinite := finite_doubleCosetMk_image_setOf_isSignedFrame (Φ := Φ) (φ₀ := φ₀) hV
  have hclasses : classes.Finite := hfinite.subset fun _ ⟨a, ha⟩ ↦
    ⟨a.frame, ⟨a.reflection, a.isSignedFrame⟩, ha⟩
  have : Finite classes := hclasses.to_subtype
  have hreps (c : classes) : ∃ a : ModuliPoint Φ φ₀ n ι, classOf a = c.val := c.property
  choose reps hreps using hreps
  choose family hfamily using fun c : classes ↦ exists_analyticFamily_with_frame D hcard 0 (reps c)
  refine ⟨Set.range family, Set.finite_range family, fun a ↦ ?_⟩
  let c : classes := ⟨classOf a, Set.mem_range_self a⟩
  have hclass : classOf a = classOf (reps c) := by simpa only [c] using (hreps c).symm
  obtain ⟨_, ⟨z, rfl⟩, k, hk, hframe⟩ := DoubleCoset.eq.1 hclass
  dsimp only [rational] at hframe
  let b := (z • a).act ⟨k, hplus ((Subgroup.mem_toSubmonoid _ _).2 hk)⟩ 1
  have hb : b.frame = (reps c).frame := by
    simpa only [b, act_frame, smul_frame] using hframe.symm
  obtain ⟨q, hq, heq⟩ := (hfamily c).2 b hb
  refine ⟨family c, Set.mem_range_self c, q, hq, z, ?_⟩
  rw [heq]
  refine ⟨?_, by simp only [b, act_reflection, smul_reflection], fun i ↦ ?_⟩
  · have hmul : GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame =
        b.frame * k⁻¹ := by
      rw [hb, hframe, mul_inv_cancel_right]
    rw [mul_assoc, hmul, inv_mul_cancel_left]
    exact K.inv_mem hk
  · simp [b, CMType.matrixAction_one]

/-- At a nonzero principal level and for a CM type with a second embedding, finitely many
analytic theta families with `#m = #n - 1` ball coordinates supply representatives of every marked
moduli point from parameters in their domains with zero initial markings. -/
theorem exists_finite_analyticFamily_isLevelIso_similitudePrincipalLevel
    (𝔪 : Ideal (𝓞 E)) (h𝔪 : 𝔪 ≠ ⊥) (hcard : Fintype.card n = Fintype.card m + 1) :
    ∃ F : Set (AnalyticFamily D (m → ℂ) (Φ → n → ℂ)), F.Finite ∧
      ∀ a : ModuliPoint Φ φ₀ n ι,
        ∃ f ∈ F, ∃ q ∈ f.domain ×ˢ Set.univ, ∃ z : GL n E,
          IsLevelIso (similitudePrincipalLevel E n 𝔪) z a (f.point 0 q) := by
  have hplus : (unitarySimilitudes E n ⊓ (FiniteAdeleRing.principalLevel E n 𝔪)).toSubmonoid ≤
      unitarySimilitudesPlus E n := by
    rw [← similitudePrincipalLevel_def]
    exact similitudePrincipalLevel_le_unitarySimilitudesPlus 𝔪
  simpa only [← similitudePrincipalLevel_def] using
    (exists_finite_analyticFamily_isLevelIso (ι := ι) D
      (FiniteAdeleRing.isOpen_principalLevel E n h𝔪) hplus hcard)

end TauCeti.ModuliPoint
