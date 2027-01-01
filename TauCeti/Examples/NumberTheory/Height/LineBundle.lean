/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Presentation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.NumberTheory.Height.LineBundle.BaseLocus
public import TauCeti.NumberTheory.Height.LineBundle.ProjectiveSpace
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections.RegularPair
import TauCeti.NumberTheory.Height.Affine

/-!
# Tests of Weil heights of line bundles

* Over `ℚ`, twice the height `h_ℚ` on the projective line represents the Weil height of `𝒪(2)`, and
  its value at `[1 : 2]` is `2 log 2`.
* On points of projective space with coordinates in `K`, the height is the height of `K`.
* Over a field in which `2 ≠ 0`, scaling the sections of a line bundle by `2` does not change the
  height of a point, and for sections without common zero it adds `log |2|_w` to the logarithm of
  the largest value at an absolute value `w`.
* The line bundle `𝒪(-1)` on projective space has a presentation as a quotient of globally generated
  line bundles, and its Weil height is minus the class of the height.
* The base locus of `𝒪(1)` on projective space is empty, and the height is a nonnegative height
  function of `𝒪(1)`.
* If a line bundle has no nonzero section, its base locus is the whole scheme, so the lower bound
  for heights off the base locus says nothing. This happens for `𝒪(-1)` on the projective line, and
  over `ℚ` no height function of `𝒪(-1)` is bounded below.
* The structure sheaf has Weil height zero, and on `Spec K` every line bundle has.
* Replacing the sections `X`, `Y` of `𝒪(1)` on the projective line by `X`, `Y`, `X + Y` changes the
  largest value at an absolute value by a factor at most two, and not at all if the absolute value
  is nonarchimedean.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Height

universe u

namespace TauCeti.Examples.LineBundleHeight

attribute [local instance] MvPolynomial.gradedAlgebra

section ProjectiveSpace

variable (K : Type u) [Field K] [GeneralizedGlobalField K] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {ι : Type u} [Finite ι]

local notation "ℙ" => Proj (MvPolynomial.homogeneousSubmodule ι K)

/-- **Check.** On points with coordinates in `K`, the height is the logarithmic height of `K`. -/
theorem projectiveSpaceHeight_algebraMap (v : ι → K) (hv : algebraMap K Ω ∘ v ≠ 0) :
    projectiveSpaceHeight K Ω (projectiveSpacePoint K Ω (algebraMap K Ω ∘ v) hv) = logHeight v := by
  simp

/-- **Check.** The class of `𝒪(-1)` is a quotient of globally generated classes. -/
example : ∃ b c : LineBundleClass ℙ, b.IsGloballyGenerated ∧ c.IsGloballyGenerated ∧
    LineBundleClass.mk
      ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) (-1), inferInstance⟩ = b / c :=
  LineBundleClass.exists_isGloballyGenerated_eq_div K _

/-- **Check.** The Weil height of `𝒪(-1)` is minus the class of the height. -/
example : weilHeight K Ω (Additive.ofMul (LineBundleClass.mk
      ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) (-1), inferInstance⟩)) =
    -HeightClass.mk (projectiveSpaceHeight K Ω (ι := ι)) := by
  rw [weilHeight_twistingSheaf, neg_one_zsmul]

/-- **Check.** Over `ℚ`, the function `2 h_ℚ` on the points of the projective line represents the
Weil height of `𝒪(2)`, and its value at the point `[1 : 2]` is `2 log 2`. -/
example :
    HeightClass.mk ((2 : ℝ) • projectiveSpaceHeight ℚ (AlgebraicClosure ℚ)) =
        weilHeight ℚ (AlgebraicClosure ℚ) (Additive.ofMul (LineBundleClass.mk
          ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) 2, inferInstance⟩)) ∧
      ((2 : ℝ) • projectiveSpaceHeight ℚ (AlgebraicClosure ℚ))
        (projectiveSpacePoint ℚ (AlgebraicClosure ℚ) ![1, 2]
          fun h ↦ one_ne_zero (congrFun h 0)) = 2 * Real.log 2 := by
  constructor
  · rw [weilHeight_twistingSheaf, ← Int.cast_smul_eq_zsmul ℝ, ← Submodule.Quotient.mk_smul,
      Int.cast_ofNat]
  · have h : (![1, 2] : Fin 2 → AlgebraicClosure ℚ) =
        algebraMap ℚ (AlgebraicClosure ℚ) ∘ ((↑) : ℤ → ℚ) ∘ ![1, 2] := by
      ext i
      fin_cases i <;> simp
    have hmax : ⨆ i, |(![1, 2] : Fin 2 → ℤ) i| = 2 :=
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) (Finite.le_ciSup_of_le 1 (by simp))
    rw [Pi.smul_apply, projectiveSpaceHeight_projectiveSpacePoint, h,
      GeneralizedGlobalField.normalizedHeight_algebraMap_comp,
      Rat.logHeight_eq_max_abs_of_gcd_eq_one (by decide), hmax]
    simp

/-- **Check.** The base locus of `𝒪(1)` on projective space is empty. -/
example : (InvertibleSheaf.baseIdeal
    ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1, inferInstance⟩
      fun s ↦ s).support = ⊥ := by
  rw [Scheme.IdealSheafData.support_eq_bot_iff, InvertibleSheaf.baseIdeal_eq_top_iff]
  exact top_unique <| Proj.iSup_nonvanishingLocus_polynomialCoordinateSection_eq_top.ge.trans <|
    iSup_le fun i ↦ le_iSup (fun s ↦ Scheme.Modules.nonvanishingLocus
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1) s) _

/-- **Check.** The height on projective space is a nonnegative height function of `𝒪(1)`. -/
example : 0 ≤ projectiveSpaceHeight K Ω (ι := ι) ∧
    HeightClass.mk (projectiveSpaceHeight K Ω (ι := ι)) =
      weilHeight K Ω (Additive.ofMul (LineBundleClass.mk
        ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1, inferInstance⟩)) :=
  ⟨fun x ↦ InvertibleSheaf.sectionsHeight_nonneg K _ _ x.val, by
    rw [weilHeight_twistingSheaf, one_zsmul]⟩

end ProjectiveSpace

section NoSections

/-- **Check.** If a line bundle has no nonzero section, its base locus is the whole scheme, so there
are no points off the base locus. -/
theorem support_baseIdeal_eq_top {X : Scheme.{u}} (L : InvertibleSheaf X)
    (hL : ∀ s : Γ(L.obj, ⊤), s = 0) : (L.baseIdeal fun s : Γ(L.obj, ⊤) ↦ s).support = ⊤ := by
  have h : L.baseIdeal (fun s : Γ(L.obj, ⊤) ↦ s) = ⊥ :=
    le_bot_iff.mp <| (L.baseIdeal_le_iff _ _).mpr fun s ↦ by
      rw [hL s, InvertibleSheaf.zeroIdealSheaf_zero]
  rw [h, Scheme.IdealSheafData.support_bot]

/-- **Check.** The base locus of `𝒪(-1)` on the projective line is the whole projective line. -/
example (K : Type u) [Field K] : (InvertibleSheaf.baseIdeal
    ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) (-1), inferInstance⟩
      fun s ↦ s).support = ⊤ :=
  support_baseIdeal_eq_top _ <| Proj.twistingSheaf_top_eq_zero_of_regular_pair_of_neg
    (MvPolynomial.X_mem_homogeneousSubmodule 0) one_pos
    (MvPolynomial.X_mem_homogeneousSubmodule 1) one_pos
    (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0))
    (fun _ h ↦ (MvPolynomial.X_dvd_mul_iff.mp h).resolve_left
      fun h' ↦ zero_ne_one (MvPolynomial.X_dvd_X.mp h')) neg_one_lt_zero

/-- **Check.** Over `ℚ`, no height function of `𝒪(-1)` on the projective line is bounded below: the
height of `[1 : n]` is `log n`. So the restriction to points off the base locus is needed. -/
example {h : SchemePointTopology.Points (R := ℚ)
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) ↘ Spec (.of ℚ)) → ℝ}
    (hh : HeightClass.mk h = weilHeight ℚ ℚ (Additive.ofMul (LineBundleClass.mk
      ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) (-1), inferInstance⟩))) :
    ¬ BddBelow (Set.range h) := by
  rw [weilHeight_twistingSheaf, neg_one_zsmul, ← Submodule.Quotient.mk_neg] at hh
  obtain ⟨C, hC⟩ := HeightClass.mk_eq_mk_iff.mp hh
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (C - B))
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr <|
    Nat.cast_pos.mp ((Real.exp_pos _).trans hn)
  have hv : ((↑) : ℤ → ℚ) ∘ ![1, (n : ℤ)] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hmax : ⨆ i, |(![1, (n : ℤ)] : Fin 2 → ℤ) i| = n :=
    le_antisymm (ciSup_le fun i ↦ by
      fin_cases i
      · simpa using Nat.one_le_cast.mp hn₁
      · simp) (Finite.le_ciSup_of_le 1 (by simp))
  have hx := hC (projectiveSpacePoint ℚ ℚ _ hv)
  have hlog : projectiveSpaceHeight ℚ ℚ (projectiveSpacePoint ℚ ℚ _ hv) = Real.log n := by
    have := GeneralizedGlobalField.normalizedHeight_algebraMap_comp (K := ℚ) (Ω := ℚ)
      (((↑) : ℤ → ℚ) ∘ ![1, (n : ℤ)])
    rw [projectiveSpaceHeight_projectiveSpacePoint]
    refine this.trans ?_
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one (by simp [Finset.gcd, Fin.univ_succ]), hmax]
    simp
  rw [Pi.neg_apply, hlog] at hx
  linarith [(abs_le.mp hx).2, hB (Set.mem_range_self (projectiveSpacePoint ℚ ℚ _ hv)),
    (Real.lt_log_iff_exp_lt (by linarith)).mpr hn]

end NoSections

section Trivial

variable (K : Type u) [Field K]

variable [GeneralizedGlobalField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Check.** The structure sheaf has Weil height zero. -/
example (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsProjectiveOver K] :
    weilHeight K Ω (Additive.ofMul (1 : LineBundleClass X)) = 0 := by
  simp

/-- **Check.** On `Spec K` every line bundle has Weil height zero. -/
example (a : LineBundleClass (Spec (.of K))) : weilHeight K Ω (Additive.ofMul a) = 0 := by
  have : Mono (Spec (.of K) ↘ Spec (.of K)) := by
    rw [specOverSpec_over, Spec.map_algebraMap_self]
    infer_instance
  exact Subsingleton.elim _ _

end Trivial

section ScaleSections

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {ι : Type*} [Finite ι] {s : ι → Γ(L.obj, ⊤)}

/-- **Check.** Let the sections `s i` of a line bundle have no common zero. At a point with values
in a field in which `2 ≠ 0`, scaling the `s i` by `2` adds `log |2|_w` to the logarithm of the
largest value at an absolute value `w`. The values `a i` of the `s i` and `b i` of the `2 • s i` at
the point are taken in one trivialization. -/
example {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (w : AbsoluteValue F ℝ) {x : Spec (.of F) ⟶ X}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) {a b : ι → Γ(Spec (.of F), ⊤)}
    (h : x.IsHomogeneousCoordinates L.obj (Sum.elim s fun i ↦ (2 : Γ(X, ⊤)) • s i)
      (Sum.elim a b)) :
    Real.log (⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (b i))) =
      Real.log (w 2) + Real.log (⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i))) := by
  have hb (i : ι) : b i = 2 * a i := by
    have h₁ := h.eval_section (.inl i)
    have h₂ := h.eval_section (.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr] at h₁ h₂
    rw [← h₂, h.eval_smul, h₁, map_ofNat]
  have ha : (⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i))) ≠ 0 :=
    (Height.iSup_apply_pos_iff.2 ((h.comp_sections Sum.inl).ΓSpecIso_hom_comp_ne_zero hs)).ne'
  simp only [hb, map_mul, map_ofNat]
  rw [← Real.mul_iSup_of_nonneg (w.nonneg 2), Real.log_mul (w.ne_zero h2) ha]

/-- **Check.** Scaling the sections `s i` of a line bundle by `2` does not change the height of a
point with values in a field in which `2 ≠ 0`. -/
example (K : Type*) [Field K] [GeneralizedGlobalField K] {Ω : Type u} [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (h2 : (2 : Ω) ≠ 0) (x : Spec (.of Ω) ⟶ X) :
    L.sectionsHeight K (fun i ↦ (2 : Γ(X, ⊤)) • s i) x = L.sectionsHeight K s x := by
  obtain ⟨v, hv⟩ := x.exists_isHomogeneousCoordinates_of_isLocalRing L s
  rw [InvertibleSheaf.sectionsHeight_eq K hv,
    InvertibleSheaf.sectionsHeight_eq K (hv.isHomogeneousCoordinates_eval _),
    ← GeneralizedGlobalField.normalizedHeight_smul_eq_normalizedHeight K
      (fun i ↦ (Scheme.ΓSpecIso (.of Ω)).hom (v i)) h2]
  congr 1
  funext i
  rw [hv.eval_smul, hv.eval_section, map_ofNat, map_mul, map_ofNat, Pi.smul_apply, smul_eq_mul]

end ScaleSections

section AddSection

variable {K : Type} [Field K] {F : Type} [Field F] (w : AbsoluteValue F ℝ)

local notation "ℙ¹" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "𝒪(1)" => Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1
local notation "X" => Proj.polynomialCoordinateSection (R := K) (I := Fin 2) ⊤ 0
local notation "Y" => Proj.polynomialCoordinateSection (R := K) (I := Fin 2) ⊤ 1

/-- **Check.** Replacing the sections `X`, `Y` of `𝒪(1)` on the projective line by `X`, `Y`, `X + Y`
changes the largest absolute value at a point by a factor at most two, and does not change it if the
absolute value is nonarchimedean. The values `a i` of `X`, `Y` and `b j` of `X`, `Y`, `X + Y` at the
point are taken in one trivialization. -/
example {x : Spec (.of F) ⟶ ℙ¹} {a : Fin 2 → Γ(Spec (.of F), ⊤)} {b : Fin 3 → Γ(Spec (.of F), ⊤)}
    (h : x.IsHomogeneousCoordinates 𝒪(1) (Sum.elim ![X, Y] ![X, Y, X + Y]) (Sum.elim a b)) :
    ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i)) ≤
        ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) ∧
      ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) ≤
        2 * ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i)) ∧
      (IsNonarchimedean w → ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) =
        ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i))) := by
  have hX : h.eval X = a 0 := h.eval_section (.inl 0)
  have hY : h.eval Y = a 1 := h.eval_section (.inl 1)
  have hb₀ : b 0 = a 0 := (h.eval_section (.inr 0)).symm.trans hX
  have hb₁ : b 1 = a 1 := (h.eval_section (.inr 1)).symm.trans hY
  have hb₂ : b 2 = a 0 + a 1 := by
    rw [← hX, ← hY, ← h.eval_add]
    exact (h.eval_section (.inr 2)).symm
  have ha := Finite.le_ciSup fun i ↦ w ((Scheme.ΓSpecIso (.of F)).hom (a i))
  have hb := Finite.le_ciSup fun j ↦ w ((Scheme.ΓSpecIso (.of F)).hom (b j))
  have h0 := (w.nonneg _).trans (ha 0)
  have hle : ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i)) ≤
      ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) :=
    ciSup_le <| Fin.forall_fin_two.mpr ⟨hb₀ ▸ hb 0, hb₁ ▸ hb 1⟩
  refine ⟨hle, ciSup_le <| Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩,
    fun hw ↦ hle.antisymm' <| ciSup_le <| Fin.forall_fin_succ.mpr
      ⟨hb₀ ▸ ha 0, Fin.forall_fin_two.mpr ⟨hb₁ ▸ ha 1, ?_⟩⟩⟩
  · rw [hb₀]
    linarith [ha 0]
  · rw [Fin.succ_zero_eq_one, hb₁]
    linarith [ha 1]
  · rw [Fin.succ_one_eq_two, hb₂, map_add]
    linarith [w.add_le ((Scheme.ΓSpecIso (.of F)).hom (a 0)) ((Scheme.ΓSpecIso (.of F)).hom (a 1)),
      ha 0, ha 1]
  · rw [Fin.succ_one_eq_two, hb₂, map_add]
    exact (hw _ _).trans (max_le (ha 0) (ha 1))

end AddSection

end TauCeti.Examples.LineBundleHeight
