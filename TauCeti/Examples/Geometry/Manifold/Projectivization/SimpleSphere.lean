/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
public import TauCeti.Geometry.Manifold.Instances.OnePoint.SimpleSphere
public import TauCeti.Geometry.Manifold.Projectivization.HolomorphicSphere

/-!
# Examples: simple and multiply covered spheres in the projective plane

A nonconstant map `u` of the Riemann sphere is simple (`TauCeti.IsSimpleSphere`) when it does not
factor through a holomorphic map of the sphere to itself of degree greater than one. Two explicit
holomorphic spheres in `ℂℙ²`, built from polynomials by `TauCeti.RiemannSurface.polynomialSphere`,
show how this notion sits between injectivity and multiple covering.

* **The nodal cubic** `z ↦ [1 : z² - 1 : z³ - z]` is simple (`isSimpleSphere_nodalCubic`) but not
  injective (`not_injective_nodalCubic`): its image is the cubic `y² = x² (x + 1)` in the affine
  chart, whose node at the origin is the image of the two points `±1`. These are the only points
  sharing their image with another point (`setOf_exists_ne_nodalCubic_eq`), so the noninjective
  set `{1, -1}` is finite, and the two branches through the node are not identified with each
  other. Simplicity is therefore weaker than injectivity. The class of the cubic has Fubini–Study
  area `3` (`sphereIntegral_fubiniStudyForm_nodalCubic`).
* **The double line** `z ↦ [1 : z² : 0]` is the line `z ↦ [1 : z : 0]` composed with the power map
  `z ↦ z²` of the sphere (`doubleLine_eq_line_comp`). The line is injective
  (`line_injective`), hence simple (`isSimpleSphere_line`), and the double line is not
  (`not_isSimpleSphere_doubleLine`), as it factors through a map of degree `2`; accordingly its
  class has area `2`, twice the area `1` of the line (`sphereIntegral_fubiniStudyForm_doubleLine`,
  `sphereIntegral_fubiniStudyForm_line`). The simple factor of the double line is the line itself.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, §2.5 (simple and multiply covered curves).
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*,
  arXiv:1011.1690, §4 (somewhere injective curves and the factorization of multiple covers).
-/

public section

open Function OnePoint Polynomial Projectivization Set
open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace TauCeti.Examples.SimpleSphere

open RiemannSurface

/-! ### The nodal cubic -/

/-- The polynomials `1`, `X² - 1` and `X³ - X` of the parametrization of the nodal cubic. -/
noncomputable def nodalCubicPoly : Fin 3 → ℂ[X] := ![1, X ^ 2 - 1, X ^ 3 - X]

private theorem nodalCubicPoly_coeff_ne_zero : (fun j ↦ (nodalCubicPoly j).coeff 3) ≠ 0 :=
  fun h ↦ by simpa [nodalCubicPoly, coeff_X, coeff_one] using congr_fun h 2

private theorem nodalCubicPoly_eval_ne_zero (z : ℂ) :
    (fun j ↦ (nodalCubicPoly j).eval z) ≠ 0 :=
  fun h ↦ by simpa [nodalCubicPoly] using congr_fun h 0

/-- The **nodal cubic** `z ↦ [1 : z² - 1 : z³ - z]`, `∞ ↦ [0 : 0 : 1]`, a holomorphic sphere in
`ℂℙ²` whose image is the cubic `y² = x² (x + 1)` in the affine chart, with a node at the origin. -/
noncomputable def nodalCubic : OnePoint ℂ → ℙ ℂ (Fin 3 → ℂ) :=
  polynomialSphere nodalCubicPoly 3 nodalCubicPoly_coeff_ne_zero nodalCubicPoly_eval_ne_zero

private theorem natDegree_nodalCubicPoly_le (j : Fin 3) : (nodalCubicPoly j).natDegree ≤ 3 := by
  fin_cases j <;> simp [nodalCubicPoly, natDegree_sub_le_iff_left]

/-- The nodal cubic is a holomorphic sphere. -/
theorem contMDiff_nodalCubic : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω nodalCubic :=
  contMDiff_polynomialSphere natDegree_nodalCubicPoly_le

/-- Two finite points have the same image on the nodal cubic exactly when they are equal or are
the two preimages `±1` of the node. -/
private theorem nodalCubic_coe_eq_coe_iff (z w : ℂ) :
    nodalCubic z = nodalCubic w ↔ z = w ∨ z = 1 ∧ w = -1 ∨ z = -1 ∧ w = 1 := by
  simp only [nodalCubic, polynomialSphere_coe, mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have h0 : a = 1 := by simpa [nodalCubicPoly] using congr_fun ha 0
    have h1 : a * (w ^ 2 - 1) = z ^ 2 - 1 := by simpa [nodalCubicPoly] using congr_fun ha 1
    have h2 : a * (w ^ 3 - w) = z ^ 3 - z := by simpa [nodalCubicPoly] using congr_fun ha 2
    subst h0
    rcases mul_eq_zero.1 (show (w - z) * (w + z) = 0 by linear_combination h1) with h | h
    · exact Or.inl (sub_eq_zero.1 h).symm
    obtain rfl : w = -z := by linear_combination h
    have hz : z * (z - 1) * (z + 1) = 0 := by linear_combination (-1 / 2 : ℂ) * h2
    rcases mul_eq_zero.1 hz with hz | hz
    · rcases mul_eq_zero.1 hz with hz | hz
      · subst hz
        simp
      · exact Or.inr (Or.inl ⟨by linear_combination hz, by linear_combination -hz⟩)
    · exact Or.inr (Or.inr ⟨by linear_combination hz, by linear_combination -hz⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, one_smul _ _⟩
    all_goals
      refine ⟨1, funext fun j ↦ ?_⟩
      fin_cases j <;> norm_num [nodalCubicPoly]

/-- The point at infinity of the nodal cubic is not the image of a finite point. -/
private theorem nodalCubic_infty_ne_coe (z : ℂ) : nodalCubic ∞ ≠ nodalCubic z := by
  simp only [nodalCubic, polynomialSphere_infty, polynomialSphere_coe, ne_eq, mk_eq_mk_iff']
  rintro ⟨a, ha⟩
  have h0 := congr_fun ha 0
  have h2 := congr_fun ha 2
  simp [nodalCubicPoly, coeff_X, coeff_one] at h0 h2
  simp [h0] at h2

/-- The two branches of the nodal cubic through the node: `±1` have the same image `[1 : 0 : 0]`. -/
theorem nodalCubic_one_eq_neg_one : nodalCubic (1 : ℂ) = nodalCubic (-1 : ℂ) :=
  (nodalCubic_coe_eq_coe_iff 1 (-1)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- **The nodal cubic is not injective**: the node has the two preimages `±1`. -/
theorem not_injective_nodalCubic : ¬Injective nodalCubic := fun h ↦ by
  have := h nodalCubic_one_eq_neg_one
  norm_num [OnePoint.coe_eq_coe] at this

/-- The image of a point `x` of the nodal cubic has a second preimage exactly at the two points
`±1` over the node: the noninjective set of the nodal cubic is `{1, -1}`, which is finite. -/
theorem setOf_exists_ne_nodalCubic_eq :
    {x : OnePoint ℂ | ∃ y ≠ x, nodalCubic y = nodalCubic x} =
      {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨y, hyx, hy⟩
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => exact absurd rfl hyx
      | coe w => exact absurd hy.symm (nodalCubic_infty_ne_coe w)
    | coe z =>
      induction y using OnePoint.rec with
      | infty => exact absurd hy (nodalCubic_infty_ne_coe z)
      | coe w =>
        rcases (nodalCubic_coe_eq_coe_iff w z).1 hy with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact absurd rfl hyx
        · exact Or.inr rfl
        · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨(-1 : ℂ), by norm_num [OnePoint.coe_eq_coe], nodalCubic_one_eq_neg_one.symm⟩
    · exact ⟨(1 : ℂ), by norm_num [OnePoint.coe_eq_coe], nodalCubic_one_eq_neg_one⟩

/-- **The nodal cubic is simple:** it does not factor through a holomorphic map of the sphere to
itself of degree greater than one, although it is not injective (`not_injective_nodalCubic`). -/
theorem isSimpleSphere_nodalCubic : IsSimpleSphere nodalCubic := by
  have hinj : InjOn nodalCubic {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)}ᶜ := by
    intro x hx y _ hxy
    by_contra hne
    have hmem : x ∈ {x : OnePoint ℂ | ∃ y ≠ x, nodalCubic y = nodalCubic x} :=
      ⟨y, Ne.symm hne, hxy.symm⟩
    rw [setOf_exists_ne_nodalCubic_eq] at hmem
    exact hx hmem
  refine isSimpleSphere_of_injOn (z := ((0 : ℂ) : OnePoint ℂ))
    ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds ?_) hinj fun w hw ↦ ?_
  · norm_num [OnePoint.coe_eq_coe]
  · by_contra hne
    have hmem : ((0 : ℂ) : OnePoint ℂ) ∈
        {x : OnePoint ℂ | ∃ y ≠ x, nodalCubic y = nodalCubic x} := ⟨w, hne, hw⟩
    rw [setOf_exists_ne_nodalCubic_eq] at hmem
    norm_num [OnePoint.coe_eq_coe] at hmem

/-- **The nodal cubic has area `3`**: read in the model `ℂℙ²` of
`TauCeti.ComplexProjectiveSpace`, its class has Fubini–Study area `3`, three times that of a line,
as its parametrizing polynomials have degree `3`. -/
theorem sphereIntegral_fubiniStudyForm_nodalCubic :
    let u : C(OnePoint ℂ, ComplexProjectiveSpace 2) :=
      (ComplexProjectiveSpace.homeomorphProjectivization 2).symm.toContinuousMap.comp
        ⟨nodalCubic, contMDiff_nodalCubic.continuous⟩
    sphereIntegral (ComplexProjectiveSpace.fubiniStudyForm 2).val (u ∞)
      (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) = 3 := by
  intro u
  exact_mod_cast ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_of_eq_polynomialSphere
    (n := 1) (hc := nodalCubicPoly_coeff_ne_zero) (hP := nodalCubicPoly_eval_ne_zero)
    natDegree_nodalCubicPoly_le (u := u) fun x ↦ by simp [u, nodalCubic]

/-! ### A double cover of a line -/

/-- The polynomials `1`, `X` and `0` of a line. -/
noncomputable def linePoly : Fin 3 → ℂ[X] := ![1, X, 0]

private theorem linePoly_coeff_ne_zero : (fun j ↦ (linePoly j).coeff 1) ≠ 0 :=
  fun h ↦ by simpa [linePoly, coeff_X] using congr_fun h 1

private theorem linePoly_eval_ne_zero (z : ℂ) : (fun j ↦ (linePoly j).eval z) ≠ 0 :=
  fun h ↦ by simpa [linePoly] using congr_fun h 0

/-- The line `z ↦ [1 : z : 0]`, `∞ ↦ [0 : 1 : 0]` of `ℂℙ²`. -/
noncomputable def line : OnePoint ℂ → ℙ ℂ (Fin 3 → ℂ) :=
  polynomialSphere linePoly 1 linePoly_coeff_ne_zero linePoly_eval_ne_zero

/-- The polynomials `1`, `X²` and `0` of the double line. -/
noncomputable def doubleLinePoly : Fin 3 → ℂ[X] := ![1, X ^ 2, 0]

private theorem doubleLinePoly_coeff_ne_zero : (fun j ↦ (doubleLinePoly j).coeff 2) ≠ 0 :=
  fun h ↦ by simpa [doubleLinePoly, coeff_X_pow] using congr_fun h 1

private theorem doubleLinePoly_eval_ne_zero (z : ℂ) : (fun j ↦ (doubleLinePoly j).eval z) ≠ 0 :=
  fun h ↦ by simpa [doubleLinePoly] using congr_fun h 0

/-- The **double line** `z ↦ [1 : z² : 0]`, `∞ ↦ [0 : 1 : 0]`, the line `z ↦ [1 : z : 0]` composed
with the power map `z ↦ z²` of the sphere (`doubleLine_eq_line_comp`). -/
noncomputable def doubleLine : OnePoint ℂ → ℙ ℂ (Fin 3 → ℂ) :=
  polynomialSphere doubleLinePoly 2 doubleLinePoly_coeff_ne_zero doubleLinePoly_eval_ne_zero

private theorem natDegree_linePoly_le (j : Fin 3) : (linePoly j).natDegree ≤ 1 := by
  fin_cases j <;> simp [linePoly]

private theorem natDegree_doubleLinePoly_le (j : Fin 3) : (doubleLinePoly j).natDegree ≤ 2 := by
  fin_cases j <;> simp [doubleLinePoly]

/-- The line is a holomorphic sphere. -/
theorem contMDiff_line : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω line :=
  contMDiff_polynomialSphere natDegree_linePoly_le

/-- The double line is a holomorphic sphere. -/
theorem contMDiff_doubleLine : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω doubleLine :=
  contMDiff_polynomialSphere natDegree_doubleLinePoly_le

/-- The double line is the line composed with the power map `z ↦ z²` of the sphere. -/
theorem doubleLine_eq_line_comp : doubleLine = line ∘ OnePoint.map fun z : ℂ ↦ z ^ 2 := by
  funext x
  induction x using OnePoint.rec with
  | infty =>
    simp only [doubleLine, line, comp_apply, OnePoint.map_infty, polynomialSphere_infty]
    congr 1
    funext j
    fin_cases j <;> simp [doubleLinePoly, linePoly, coeff_X, coeff_X_pow, Polynomial.coeff_one]
  | coe z =>
    simp only [doubleLine, line, comp_apply, OnePoint.map_some, polynomialSphere_coe]
    congr 1
    funext j
    fin_cases j <;> simp [doubleLinePoly, linePoly]

/-- **The line is injective**: distinct points of the sphere have distinct images. -/
theorem line_injective : Injective line := by
  -- A finite point `z` and `∞` have distinct images: the first coordinate of `[1 : z : 0]` is
  -- nonzero while that of `[0 : 1 : 0]` vanishes.
  have hinf (z : ℂ) : line ∞ ≠ line z := by
    rw [line, polynomialSphere_infty, polynomialSphere_coe]
    intro hxy
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _ _).1 hxy
    have h0 : a = 0 := by simpa [linePoly, Polynomial.coeff_one] using congr_fun ha 0
    have h1 : a * z = 1 := by simpa [linePoly, coeff_X] using congr_fun ha 1
    simp [h0] at h1
  intro x y hxy
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd hxy (hinf w)
  | coe z =>
    induction y using OnePoint.rec with
    | infty => exact absurd hxy.symm (hinf z)
    | coe w =>
      rw [line, polynomialSphere_coe, polynomialSphere_coe] at hxy
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _ _).1 hxy
      have h0 : a = 1 := by simpa [linePoly] using congr_fun ha 0
      have h1 : a * w = z := by simpa [linePoly] using congr_fun ha 1
      rw [h0, one_mul] at h1
      rw [h1]

/-- **The line is simple**: it is injective. -/
theorem isSimpleSphere_line : IsSimpleSphere line :=
  isSimpleSphere_of_injOn (z := ∞) Filter.univ_mem line_injective.injOn
    fun _ hw ↦ line_injective hw

/-- **The double line is not simple**: it factors through the power map `z ↦ z²` of the sphere,
of degree `2`, over the simple line. -/
theorem not_isSimpleSphere_doubleLine : ¬IsSimpleSphere doubleLine := by
  have hdeg : 1 < RiemannSurface.degree
      (FiniteHolomorphicMap.spherePow (two_ne_zero : (2 : ℕ) ≠ 0)) := by
    rw [FiniteHolomorphicMap.coe_spherePow, degree_onePointMap_pow]
    norm_num
  rw [doubleLine_eq_line_comp, ← FiniteHolomorphicMap.coe_spherePow two_ne_zero]
  exact not_isSimpleSphere_comp hdeg line

/-- **The line has area `1`**: read in the model `ℂℙ²` of `TauCeti.ComplexProjectiveSpace`, its
class has Fubini–Study area `1`, the area of a line. -/
theorem sphereIntegral_fubiniStudyForm_line :
    let u : C(OnePoint ℂ, ComplexProjectiveSpace 2) :=
      (ComplexProjectiveSpace.homeomorphProjectivization 2).symm.toContinuousMap.comp
        ⟨line, contMDiff_line.continuous⟩
    sphereIntegral (ComplexProjectiveSpace.fubiniStudyForm 2).val (u ∞)
      (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) = 1 := by
  intro u
  exact_mod_cast ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_of_eq_polynomialSphere
    (n := 1) (hc := linePoly_coeff_ne_zero) (hP := linePoly_eval_ne_zero)
    natDegree_linePoly_le (u := u) fun x ↦ by simp [u, line]

/-- **The double line has area `2`**: read in the model `ℂℙ²` of `TauCeti.ComplexProjectiveSpace`,
its class has Fubini–Study area `2`, twice the area of the line, as it covers the line twice. -/
theorem sphereIntegral_fubiniStudyForm_doubleLine :
    let u : C(OnePoint ℂ, ComplexProjectiveSpace 2) :=
      (ComplexProjectiveSpace.homeomorphProjectivization 2).symm.toContinuousMap.comp
        ⟨doubleLine, contMDiff_doubleLine.continuous⟩
    sphereIntegral (ComplexProjectiveSpace.fubiniStudyForm 2).val (u ∞)
      (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) = 2 := by
  intro u
  exact_mod_cast ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_of_eq_polynomialSphere
    (n := 1) (hc := doubleLinePoly_coeff_ne_zero) (hP := doubleLinePoly_eval_ne_zero)
    natDegree_doubleLinePoly_le (u := u) fun x ↦ by simp [u, doubleLine]

end TauCeti.Examples.SimpleSphere
