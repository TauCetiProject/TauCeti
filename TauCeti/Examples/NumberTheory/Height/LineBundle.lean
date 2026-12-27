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
public import TauCeti.NumberTheory.Height.LineBundle.ProjectiveSpace

/-!
# Tests of Weil heights of line bundles

* Over `ℚ`, twice the height `h_ℚ` on the projective line represents the Weil height of `𝒪(2)`, and
  its value at `[1 : 2]` is `2 log 2`.
* On points of projective space with coordinates in `K`, the height is the height of `K`.
* Scaling the sections of a line bundle by `2` adds `log |2|_w` to the logarithm of the largest
  value at an absolute value `w`, and does not change the height of a point.
* The line bundle `𝒪(-1)` on projective space has a presentation as a quotient of globally generated
  line bundles, and its Weil height is minus the class of the height.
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

end ProjectiveSpace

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

/-- **Check.** Scaling the sections `s i` of a line bundle by `2` adds `log |2|_w` to the logarithm
of the largest value at an absolute value `w`. The values `a i` of the `s i` and `b i` of the
`2 • s i` at the point are taken in one trivialization. -/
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
  have ha : (⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i))) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp
      ((h.comp_sections Sum.inl).ΓSpecIso_hom_comp_ne_zero hs)
    exact ((w.pos hi).trans_le
      (Finite.le_ciSup (fun i ↦ w ((Scheme.ΓSpecIso (.of F)).hom (a i))) i)).ne'
  simp only [hb, map_mul, map_ofNat]
  rw [← Real.mul_iSup_of_nonneg (w.nonneg 2), Real.log_mul (w.ne_zero h2) ha]

/-- **Check.** Scaling the sections `s i` of a line bundle by `2` does not change the height of a
point. -/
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

/-- If a point has the values `a` for two sections `s`, `t`, its values for `s`, `t`, `s + t` in the
same trivialization are `a 0`, `a 1`, `a 0 + a 1`. -/
theorem coordinates_add_section {T Z : Scheme.{u}} {x : T ⟶ Z} {M : Z.Modules} {s t : Γ(M, ⊤)}
    {a : Fin 2 → Γ(T, ⊤)} {b : Fin 3 → Γ(T, ⊤)}
    (h : x.IsHomogeneousCoordinates M (Sum.elim ![s, t] ![s, t, s + t]) (Sum.elim a b)) :
    b = ![a 0, a 1, a 0 + a 1] := by
  have h₀ : h.eval s = a 0 := h.eval_section (.inl 0)
  have h₁ : h.eval t = a 1 := h.eval_section (.inl 1)
  have hb₀ : h.eval s = b 0 := h.eval_section (.inr 0)
  have hb₁ : h.eval t = b 1 := h.eval_section (.inr 1)
  have hb₂ : h.eval (s + t) = b 2 := h.eval_section (.inr 2)
  rw [h.eval_add, h₀, h₁] at hb₂
  funext i
  fin_cases i
  exacts [hb₀.symm.trans h₀, hb₁.symm.trans h₁, hb₂.symm]

variable {K : Type} [Field K] {F : Type} [Field F] (w : AbsoluteValue F ℝ)

local notation "ℙ¹" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "𝒪(1)" => Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1
local notation "X" => Proj.polynomialCoordinateSection (R := K) (I := Fin 2) ⊤ 0
local notation "Y" => Proj.polynomialCoordinateSection (R := K) (I := Fin 2) ⊤ 1

/-- **Check.** Replacing the sections `X`, `Y` of `𝒪(1)` on the projective line by `X`, `Y`, `X + Y`
changes the largest absolute value at a point by a factor at most two. -/
example {x : Spec (.of F) ⟶ ℙ¹} {a : Fin 2 → Γ(Spec (.of F), ⊤)} {b : Fin 3 → Γ(Spec (.of F), ⊤)}
    (h : x.IsHomogeneousCoordinates 𝒪(1) (Sum.elim ![X, Y] ![X, Y, X + Y]) (Sum.elim a b)) :
    ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i)) ≤
        ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) ∧
      ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) ≤
        2 * ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i)) := by
  obtain rfl := coordinates_add_section h
  have ha := Finite.le_ciSup fun i ↦ w ((Scheme.ΓSpecIso (.of F)).hom (a i))
  have hb := Finite.le_ciSup fun j ↦
    w ((Scheme.ΓSpecIso (.of F)).hom ((![a 0, a 1, a 0 + a 1] : Fin 3 → _) j))
  have h0 := (w.nonneg _).trans (ha 0)
  refine ⟨ciSup_le fun i ↦ ?_, ciSup_le fun j ↦ ?_⟩
  · fin_cases i
    exacts [hb 0, hb 1]
  · fin_cases j
    · exact (ha 0).trans (by linarith)
    · exact (ha 1).trans (by linarith)
    · have := w.add_le ((Scheme.ΓSpecIso (.of F)).hom (a 0)) ((Scheme.ΓSpecIso (.of F)).hom (a 1))
      rw [← map_add] at this
      exact this.trans (by linarith [ha 0, ha 1])

/-- **Check.** Replacing the sections `X`, `Y` of `𝒪(1)` on the projective line by `X`, `Y`, `X + Y`
does not change the largest nonarchimedean absolute value at a point. -/
example (hw : IsNonarchimedean w) {x : Spec (.of F) ⟶ ℙ¹} {a : Fin 2 → Γ(Spec (.of F), ⊤)}
    {b : Fin 3 → Γ(Spec (.of F), ⊤)}
    (h : x.IsHomogeneousCoordinates 𝒪(1) (Sum.elim ![X, Y] ![X, Y, X + Y]) (Sum.elim a b)) :
    ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) =
      ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i)) := by
  obtain rfl := coordinates_add_section h
  have ha := Finite.le_ciSup fun i ↦ w ((Scheme.ΓSpecIso (.of F)).hom (a i))
  have hb := Finite.le_ciSup fun j ↦
    w ((Scheme.ΓSpecIso (.of F)).hom ((![a 0, a 1, a 0 + a 1] : Fin 3 → _) j))
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun i ↦ ?_)
  · fin_cases j
    · exact ha 0
    · exact ha 1
    · have := hw ((Scheme.ΓSpecIso (.of F)).hom (a 0)) ((Scheme.ΓSpecIso (.of F)).hom (a 1))
      rw [← map_add] at this
      exact this.trans (max_le (ha 0) (ha 1))
  · fin_cases i
    exacts [hb 0, hb 1]

end AddSection

end TauCeti.Examples.LineBundleHeight
