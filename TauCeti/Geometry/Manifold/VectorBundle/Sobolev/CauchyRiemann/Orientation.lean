/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Crossing
public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Exponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Transport

/-!
# The canonical orientation of a real Cauchy–Riemann operator on a closed surface

Let `M` be a complex curve without boundary and `V → M` a complex vector bundle with
finite-dimensional model fibre `F` and a finite bundle atlas `A` (so `M` is compact). A smooth real
Cauchy–Riemann operator `D` on `V` has a Fredholm realization
`D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)`, `1 < p < ∞`
(`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevL`). This file orients its determinant line
`det (ker D) ⊗ (det (coker D))^*`, and so defines the determinant sign of `D`, for every bundle.
This is the sign with which a regular embedded curve enters a count of pseudoholomorphic curves,
read from its normal operator.

* **The canonical orientation.** The complex-linear part `D^ℂ = (D - i D i) / 2`
  (`TauCeti.sectionComplexLinearPart`) is a smooth real Cauchy–Riemann operator commuting with
  multiplication by `i`, so its realization is complex linear
  (`TauCeti.IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL`), and `D - D^ℂ` is a compact
  operator (`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub`). The canonical
  orientation (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`) is the complex
  orientation of `D^ℂ` transported along the segment of Fredholm operators `D^ℂ + t (D - D^ℂ)`,
  `0 ≤ t ≤ 1` (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). Its sign
  (`Module.Ray.detLineSign`) is the determinant sign of `D`: `1` or `-1` when `D` is bijective,
  according as the canonical orientation is or is not the orientation given by bijectivity, and
  `0` otherwise.
* **Any complex-linear reference.** The complex-linear part is only one choice: the complex
  orientation of any smooth complex-linear real Cauchy–Riemann operator `D₀` on `V`, transported
  along the segment from `D₀` to `D`, is the same orientation
  (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_eq`), by the independence of the
  canonical orientation from the reference
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). In particular the canonical
  orientation of a complex-linear operator is its complex orientation
  (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_of_isComplexLinearOperator`), so
  its determinant sign is never `-1`
  (`TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_ne_neg_one`).
* **Parity of the index.** The index of `D` is that of `D^ℂ`, a compact perturbation, whose kernel
  and cokernel are complex vector spaces, so it is even
  (`TauCeti.IsRealCauchyRiemannOperator.even_index_sobolevL`).
* **Invertible segments.** If every operator of the segment from a complex-linear reference `D₀` to
  `D` is bijective, the determinant sign of `D` is `1`, by
  `TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_of_forall_bijective`.
* **Families.** Along a family of smooth real Cauchy–Riemann operators whose realizations depend
  continuously on a parameter, orientation transport carries canonical orientations to canonical
  orientations
  (`TauCeti.IsRealCauchyRiemannOperator.detLineOrientationTransport_canonicalDetLineOrientation`),
  since all of them are compact perturbations of one complex-linear reference. Transport along
  invertible operators preserves determinant signs, so the determinant sign is constant along a
  family of bijective realizations, and can only change where the family degenerates (in the
  namespace `TauCeti.IsRealCauchyRiemannOperator`,
  `detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective`). Where the family crosses the
  degenerate operators regularly, with a kernel of dimension `k`, the determinant sign changes by
  `(-1) ^ k` (in the same namespace,
  `detLineSign_canonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing`).
* **Independence of the atlas.** The changes of atlas of sections and of `(0,1)`-forms conjugate the
  realizations on two finite bundle atlases and commute with multiplication by `i`, so they carry
  the canonical orientation on one atlas to that on the other
  (`TauCeti.IsRealCauchyRiemannOperator.map_detLineCongr_canonicalDetLineOrientation_atlasEquiv`),
  and the determinant signs agree
  (`TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_atlas`).
* **Independence of the exponent.** For `1 < p ≤ p' < ∞`, lowering the exponent identifies the
  kernels and the cokernels of the realizations at `p'` and at `p`, by elliptic regularity
  (`TauCeti.IsRealCauchyRiemannOperator.exists_ofExponentLEL_eq_of_sobolevL_eq`). Every operator of
  the segment from `D^ℂ` to `D` is the realization of a smooth real Cauchy–Riemann operator, so this
  identification carries the canonical orientation at `p'` to that at `p`
  (`TauCeti.IsRealCauchyRiemannOperator.map_detLineEquivOfRegularity_canonicalDetLineOrientation`),
  and the determinant sign does not depend on `p`
  (`TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_exponent`).
* **Naturality under bundle isomorphisms.** Isomorphisms of Sobolev spaces commuting with
  multiplication by `i` that conjugate two operators and their complex-linear parts carry one
  canonical orientation to the other
  (`TauCeti.IsRealCauchyRiemannOperator.map_detLineCongr_canonicalDetLineOrientation_of_comp_eq`).
  A smooth complex bundle isomorphism `Φ : V ≃ W` induces such isomorphisms for `D` and its
  transport `σ ↦ Φ ∘ D (Φ⁻¹ σ)` (`TauCeti.sectionTransport`), so it carries the canonical
  orientation of `D` to that of the transport (in the namespace
  `TauCeti.IsRealCauchyRiemannOperator`,
  `map_detLineCongr_canonicalDetLineOrientation_sectionTransport`), and the two operators have the
  same determinant sign
  (`TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_sectionTransport`).
  In particular the sign of a normal operator does not depend on the trivialization or the
  identification of the normal bundle in which it is written.
* **`C^1` sections.** Two smooth real Cauchy–Riemann operators agreeing on every `C^1` section
  have the same realization, and so the same canonical
  orientation up to the identification of their determinant lines
  (`TauCeti.IsRealCauchyRiemannOperator.map_detLineCongrOfEq_canonicalDetLineOrientation_of_eq`),
  and the same determinant sign
  (`TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_congr`).

So the determinant sign is an invariant of the smooth operator `D` alone.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`: the complex orientation of the
  complex-linear part, transported along the segment to `D`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_eq`: the canonical orientation
  can be read from any smooth complex-linear reference.
* `TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_of_isComplexLinearOperator`: the
  canonical orientation of a complex-linear operator is its complex orientation.
* `TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_of_forall_bijective`:
  the determinant sign is `1` along an invertible segment from a complex-linear reference.
* in the namespace `TauCeti.IsRealCauchyRiemannOperator`,
  `detLineOrientationTransport_canonicalDetLineOrientation`: transport along a continuous family
  carries canonical orientations to canonical orientations, and
  `detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective`: the determinant sign is constant
  along a continuous family of bijective realizations, and
  `detLineSign_canonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing`: it
  changes by `(-1) ^ k` across a regular crossing with a kernel of dimension `k`.
* `TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_atlas`,
  `TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_exponent`: the
  determinant sign depends neither on the atlas nor on the exponent.
* `TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_congr`: the
  determinant sign depends only on the values of the operator on `C^1` sections.
* in the namespace `TauCeti.IsRealCauchyRiemannOperator`,
  `map_detLineCongr_canonicalDetLineOrientation_sectionTransport`: smooth complex bundle
  isomorphisms carry canonical orientations to canonical orientations, and
  `detLineSign_canonicalDetLineOrientation_sectionTransport`: the determinant sign is invariant
  under smooth complex bundle isomorphisms.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Appendix A.2 (orientations of determinant lines through the complex-linear part),
  Exercise C.1.7 (the complex-linear part) and Theorem C.1.10 (regularity of kernel and cokernel).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the signs of the normal operators of embedded curves).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannOrientation : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/- A few theorems below with large statements bind these variables themselves instead of using the
section variables. For a theorem, Lean's `unusedSectionVars` linter searches the statement for each
section variable it uses, and that search does not share work between repeated subterms; on these
statements it took minutes. The binders are the same as the section variables, in the same order,
so the statements are unchanged. -/

namespace IsRealCauchyRiemannOperator

/-! ### The complex-linear part as a reference -/

/-- The realization `W^{1,p} → Lᵖ` of the complex-linear part `D^ℂ` of `D`, the complex-linear
reference of the canonical orientation. -/
abbrev complexLinearPartSobolevL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0 :=
  hD.isRealCauchyRiemannOperator_sectionComplexLinearPart.sobolevL A
    (contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs) volume p

variable (p) in
/-- The realization of the complex-linear part commutes with multiplication by `i`. -/
theorem isComplexLinearMap_complexLinearPartSobolevL :
    IsComplexLinearMap (SobolevSection.almostComplexStructure A volume p 1)
      (zeroOneSobolevSections.almostComplexStructure A volume p 0)
      (hD.complexLinearPartSobolevL A hDs p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0) :=
  isComplexLinearMap_sobolevL A volume p _ _ hD.isComplexLinearOperator_sectionComplexLinearPart

/-- The realization of the complex-linear part is Fredholm, `1 < p < ∞`. -/
theorem isFredholm_complexLinearPartSobolevL (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.complexLinearPartSobolevL A hDs p).IsFredholm :=
  isFredholm_sobolevL A _ _ hp hp_top

/-- The realization of `D` differs from that of its complex-linear part by a compact operator,
`1 ≤ p < ∞`. -/
theorem isCompactOperator_sobolevL_sub_complexLinearPartSobolevL (hp_top : p ≠ ⊤) :
    IsCompactOperator ⇑(hD.sobolevL A hDs volume p - hD.complexLinearPartSobolevL A hDs p) :=
  isCompactOperator_sobolevL_sub A _ _ hD hDs volume hp_top

include hD hDs in
/-- **The index is even.** The realization `W^{1,p} → Lᵖ`, `1 < p < ∞`, of a smooth real
Cauchy–Riemann operator has even index: it differs by a compact operator from the realization of
its complex-linear part, whose kernel and cokernel are complex vector spaces. -/
theorem even_index_sobolevL (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Even (hD.sobolevL A hDs volume p).index := by
  rw [← sub_add_cancel (hD.sobolevL A hDs volume p) (hD.complexLinearPartSobolevL A hDs p),
    add_comm, ContinuousLinearMap.index_add_of_isCompactOperator
      (hD.isFredholm_complexLinearPartSobolevL A hDs (p := p) hp hp_top)
      (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs (p := p) hp_top),
    ContinuousLinearMap.index_def]
  exact (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p).even_index

/-! ### The canonical orientation -/

variable (p) in
/-- The orientations of the determinant line of the realization `D : W^{1,p} → Lᵖ`. Naming this
type keeps the type of `TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation` small:
unification computes dependency information of a function from its type, and that computation
does not share work between repeated subterms of the unfolded type. -/
abbrev DetLineRay : Type _ :=
  Module.Ray ℝ (hD.sobolevL A hDs volume p :
    SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine

/-- The **canonical orientation** of the determinant line of the realization
`D : W^{1,p} → Lᵖ` of a smooth real Cauchy–Riemann operator, `1 < p < ∞`: the complex
orientation of the realization of the complex-linear part `D^ℂ = (D - i D i) / 2`, transported
along the segment of Fredholm operators `D^ℂ + t (D - D^ℂ)`, `0 ≤ t ≤ 1`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). Its sign (`Module.Ray.detLineSign`) is
the determinant sign of `D`. -/
def canonicalDetLineOrientation (hp : 1 < p) (hp_top : p ≠ ⊤) : hD.DetLineRay A hDs p :=
  (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p).canonicalDetLineOrientation
    (hD.isFredholm_complexLinearPartSobolevL A hDs (p := p) hp hp_top)
    (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs (p := p) hp_top)

/-- The canonical orientation of `D` is the canonical orientation of its realization as a compact
perturbation of the complex-linear realization of `D^ℂ`. -/
theorem canonicalDetLineOrientation_def (hp : 1 < p) (hp_top : p ≠ ⊤) :
    hD.canonicalDetLineOrientation A hDs hp hp_top =
      (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p).canonicalDetLineOrientation
        (hD.isFredholm_complexLinearPartSobolevL A hDs (p := p) hp hp_top)
        (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs (p := p) hp_top) :=
  (rfl)

/-- **The canonical orientation from any complex-linear reference.** Let `D₀` be a smooth real
Cauchy–Riemann operator on `V` commuting with multiplication by `i`. The complex orientation of its
realization, transported along the segment of Fredholm operators from it to the realization of
`D`, is the canonical orientation of `D`: the canonical orientation does not depend on the
complex-linear reference (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). -/
theorem canonicalDetLineOrientation_eq
    {D₀ : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD₀ : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D₀)
    (hD₀s : ContMDiffCovariantDerivativeOn F ∞ D₀ univ) (hD₀c : IsComplexLinearOperator F D₀)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    hD.canonicalDetLineOrientation A hDs hp hp_top =
      (isComplexLinearMap_sobolevL A volume p hD₀ hD₀s hD₀c).canonicalDetLineOrientation
        (isFredholm_sobolevL A hD₀ hD₀s hp hp_top)
        (isCompactOperator_sobolevL_sub A hD₀ hD₀s hD hDs volume hp_top) :=
  (hD.canonicalDetLineOrientation_def A hDs hp hp_top).trans <|
    IsComplexLinearMap.canonicalDetLineOrientation_congr
    (SobolevSection.continuous_almostComplexStructure (A := A) (μ := volume) (p := p) (k := 1))
    _ _ _ _ _ _

/-- **The canonical orientation of a complex-linear operator** is the complex orientation of its
realization (`TauCeti.IsComplexLinearMap.complexDetLineOrientation`). -/
theorem canonicalDetLineOrientation_of_isComplexLinearOperator
    (hDc : IsComplexLinearOperator F D) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    haveI hF := isFredholm_sobolevL A hD hDs hp hp_top
    haveI := hF.finite_ker
    haveI := hF.finite_coker
    hD.canonicalDetLineOrientation A hDs hp hp_top =
      (isComplexLinearMap_sobolevL A volume p hD hDs hDc).complexDetLineOrientation := by
  have hF := isFredholm_sobolevL A hD hDs hp hp_top
  have := hF.finite_ker
  have := hF.finite_coker
  rw [hD.canonicalDetLineOrientation_eq A hDs hD hDs hDc hp hp_top]
  exact IsComplexLinearMap.canonicalDetLineOrientation_self _ _ _

/-- **The determinant sign along an invertible segment.** Let `D₀` be a smooth complex-linear real
Cauchy–Riemann operator on `V`. If every operator `D₀ + t (D - D₀)`, `0 ≤ t ≤ 1`, of the segment
between the realizations is bijective, the determinant sign of `D` is `1`. -/
theorem detLineSign_canonicalDetLineOrientation_of_forall_bijective
    {D₀ : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD₀ : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D₀)
    (hD₀s : ContMDiffCovariantDerivativeOn F ∞ D₀ univ) (hD₀c : IsComplexLinearOperator F D₀)
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective ⇑(hD₀.sobolevL A hD₀s volume p +
      t • (hD.sobolevL A hDs volume p - hD₀.sobolevL A hD₀s volume p))) :
    (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign = 1 := by
  rw [hD.canonicalDetLineOrientation_eq A hDs hD₀ hD₀s hD₀c hp hp_top]
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective _ _ _ hb

/-- **A bijective complex-linear operator has determinant sign `1`.** -/
theorem detLineSign_canonicalDetLineOrientation_of_isComplexLinearOperator
    (hDc : IsComplexLinearOperator F D) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hb : Function.Bijective ⇑(hD.sobolevL A hDs volume p)) :
    (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign = 1 :=
  hD.detLineSign_canonicalDetLineOrientation_of_forall_bijective A hDs hD hDs hDc hp hp_top
    fun _ _ ↦ by simpa using hb

/-- **A complex-linear operator has no negative determinant sign.** Its canonical orientation is
its complex orientation, so its determinant sign is `1` when it is bijective and `0` otherwise. -/
theorem detLineSign_canonicalDetLineOrientation_ne_neg_one (hDc : IsComplexLinearOperator F D)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign ≠ -1 := by
  by_cases hb : Function.Bijective ⇑(hD.sobolevL A hDs volume p)
  · rw [hD.detLineSign_canonicalDetLineOrientation_of_isComplexLinearOperator A hDs hDc hp hp_top
      hb]
    decide
  · rw [Module.Ray.detLineSign_of_not_bijective hb]
    decide

/-! ### Families -/

section Family

variable {L : ℝ → (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hL : ∀ t, IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) (L t))
  (hLs : ∀ t, ContMDiffCovariantDerivativeOn F ∞ (L t) univ) {a b : ℝ}

/-- **Transport along a family preserves canonical orientations.** Let `L t` be smooth real
Cauchy–Riemann operators on `V` whose realizations `W^{1,p} → Lᵖ` depend continuously on `t`
between `a` and `b`, `1 < p < ∞`. Orientation transport along the realizations carries the
canonical orientation of `L a` to that of `L b`. All the operators differ from one complex-linear
reference, the complex-linear part of `L a`, by compact operators, and the canonical orientation
can be read from that reference
(`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_eq`), so this is
`TauCeti.IsComplexLinearMap.detLineOrientationTransport_canonicalDetLineOrientation`. -/
theorem detLineOrientationTransport_canonicalDetLineOrientation
    (hc : ContinuousOn (fun t ↦ (hL t).sobolevL A (hLs t) volume p) (uIcc a b)) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    detLineOrientationTransport a b hc (fun t _ ↦ isFredholm_sobolevL A (hL t) (hLs t) hp hp_top)
        ((hL a).canonicalDetLineOrientation A (hLs a) hp hp_top) =
      (hL b).canonicalDetLineOrientation A (hLs b) hp hp_top := by
  have hD₀ := (hL a).isRealCauchyRiemannOperator_sectionComplexLinearPart
  have hD₀s := contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) (hLs a)
  have hD₀c := (hL a).isComplexLinearOperator_sectionComplexLinearPart
  rw [(hL a).canonicalDetLineOrientation_eq A (hLs a) hD₀ hD₀s hD₀c hp hp_top,
    (hL b).canonicalDetLineOrientation_eq A (hLs b) hD₀ hD₀s hD₀c hp hp_top]
  exact IsComplexLinearMap.detLineOrientationTransport_canonicalDetLineOrientation
    (SobolevSection.continuous_almostComplexStructure (A := A) (μ := volume) (p := p) (k := 1))
    (A := fun _ ↦ hD₀.sobolevL A hD₀s volume p) continuousOn_const hc
    (fun _ _ ↦ isComplexLinearMap_sobolevL A volume p hD₀ hD₀s hD₀c)
    (fun _ _ ↦ isFredholm_sobolevL A hD₀ hD₀s hp hp_top)
    (fun t _ ↦ isCompactOperator_sobolevL_sub A hD₀ hD₀s (hL t) (hLs t) volume hp_top)

/-- **The determinant sign is constant along nondegenerate families.** Let `L t` be smooth real
Cauchy–Riemann operators on `V` whose realizations `W^{1,p} → Lᵖ`, `1 < p < ∞`, depend continuously
on `t` and are bijective for every `t` between `a` and `b`. Then `L a` and `L b` have the same
determinant sign: transport carries the canonical orientation of `L a` to that of `L b`
(`TauCeti.IsRealCauchyRiemannOperator.detLineOrientationTransport_canonicalDetLineOrientation`),
and transport along invertible operators preserves signs
(`TauCeti.detLineSign_detLineOrientationTransport`). So the determinant sign can only change
where an operator of the family degenerates. -/
theorem detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective
    (hc : ContinuousOn (fun t ↦ (hL t).sobolevL A (hLs t) volume p) (uIcc a b))
    (hb : ∀ t ∈ uIcc a b, Function.Bijective ⇑((hL t).sobolevL A (hLs t) volume p))
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ((hL a).canonicalDetLineOrientation A (hLs a) hp hp_top).detLineSign =
      ((hL b).canonicalDetLineOrientation A (hLs b) hp hp_top).detLineSign := by
  rw [← detLineOrientationTransport_canonicalDetLineOrientation A hL hLs hc hp hp_top]
  exact (detLineSign_detLineOrientationTransport hc _ hb _).symm

/-- **The determinant sign across a regular crossing.** Let `L t` be smooth real Cauchy–Riemann
operators on `V` whose realizations `D_t : W^{1,p} → Lᵖ`, `1 < p < ∞`, depend continuously on `t`
between `a < t₀ < b`, are bijective for every `t ≠ t₀` between `a` and `b`, and have derivative
`D'` at `t₀`. Suppose that they cross regularly at `t₀`: the crossing map
`ker D_(t₀) → Lᵖ ⧸ range D_(t₀)`, `v ↦ [D' v]`, is bijective. Then the determinant signs of `L b`
and `L a` differ by `(-1) ^ k`, where `k = dim ker D_(t₀)`. In particular a crossing with a
one-dimensional kernel reverses the determinant sign. -/
theorem detLineSign_canonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing
    {t₀ : ℝ} (hat : a < t₀) (htb : t₀ < b)
    (hc : ContinuousOn (fun t ↦ (hL t).sobolevL A (hLs t) volume p) (uIcc a b))
    {D' : SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0}
    (hd : HasDerivAt (fun t ↦ (hL t).sobolevL A (hLs t) volume p) D' t₀)
    (hb : ∀ t ∈ uIcc a b, t ≠ t₀ → Function.Bijective ⇑((hL t).sobolevL A (hLs t) volume p))
    (hΓ : Function.Bijective (ContinuousLinearMap.parameterToCoker
      (Λ := LinearMap.ker ((hL t₀).sobolevL A (hLs t₀) volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0))
      ((hL t₀).sobolevL A (hLs t₀) volume p)
      (D' ∘L (LinearMap.ker ((hL t₀).sobolevL A (hLs t₀) volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)).subtypeL)))
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ((hL b).canonicalDetLineOrientation A (hLs b) hp hp_top).detLineSign =
      (-1) ^ Module.finrank ℝ (LinearMap.ker ((hL t₀).sobolevL A (hLs t₀) volume p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)) *
        ((hL a).canonicalDetLineOrientation A (hLs a) hp hp_top).detLineSign := by
  rw [← detLineOrientationTransport_canonicalDetLineOrientation A hL hLs hc hp hp_top]
  exact detLineSign_detLineOrientationTransport_eq_neg_one_pow_mul hat htb hc
    (fun t _ ↦ isFredholm_sobolevL A (hL t) (hLs t) hp hp_top) hb hd hΓ _

end Family

/-! ### Naturality -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [FiberBundle G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)]

section Naturality

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace ℂ M'] [IsManifold 𝓘(ℂ) ∞ M'] [T2Space M']
  {W : M' → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [FiberBundle G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)]
  {D' : (Π x : M', W x) → Π x : M', TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}

/-- **Naturality of the canonical orientation.** Let `D` and `D'` be smooth real Cauchy–Riemann
operators on complex vector bundles `V` over `M` and `W` over `M'`, with finite bundle atlases `A`
and `B`, and let `e₁ : W^{1,p}(V) ≃ W^{1,p}(W)` and
`e₂ : Lᵖ(Λ^{0,1} ⊗ V) ≃ Lᵖ(Λ^{0,1} ⊗ W)` be isomorphisms commuting with multiplication by `i` which
conjugate the realization of `D` to that of `D'`, and the realization of the complex-linear part
`D^ℂ` to that of `D'^ℂ`. Then the induced isomorphism of determinant lines
(`LinearMap.detLineCongr`) carries the canonical orientation of `D` to that of `D'`
(`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`). -/
theorem map_detLineCongr_canonicalDetLineOrientation_of_comp_eq
    (hD' : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ M') D')
    (hD's : ContMDiffCovariantDerivativeOn G ∞ D' univ) (B : FiniteBundleAtlas ℂ M' G W)
    (e₁ : SobolevSection A volume p 1 ≃L[ℝ] SobolevSection B volume p 1)
    (e₂ : zeroOneSobolevSections A volume p 0 ≃L[ℝ] zeroOneSobolevSections B volume p 0)
    (he₁ : ∀ w, e₁ (SobolevSection.almostComplexStructure A volume p 1 w) =
      SobolevSection.almostComplexStructure B volume p 1 (e₁ w))
    (he₂ : ∀ w, e₂ (zeroOneSobolevSections.almostComplexStructure A volume p 0 w) =
      zeroOneSobolevSections.almostComplexStructure B volume p 0 (e₂ w))
    (hc : hD'.complexLinearPartSobolevL B hD's p ∘L (e₁ : SobolevSection A volume p 1 →L[ℝ] _) =
      (e₂ : zeroOneSobolevSections A volume p 0 →L[ℝ] _) ∘L hD.complexLinearPartSobolevL A hDs p)
    (he : hD'.sobolevL B hD's volume p ∘L (e₁ : SobolevSection A volume p 1 →L[ℝ] _) =
      (e₂ : zeroOneSobolevSections A volume p 0 →L[ℝ] _) ∘L hD.sobolevL A hDs volume p)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.Ray.map ((hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLineCongr
        e₁.toLinearEquiv e₂.toLinearEquiv (LinearMap.ext fun w ↦ DFunLike.congr_fun he w))
      (hD.canonicalDetLineOrientation A hDs hp hp_top) =
      hD'.canonicalDetLineOrientation B hD's hp hp_top := by
  refine (congrArg _ (hD.canonicalDetLineOrientation_def A hDs hp hp_top)).trans
    (.trans ?_ (hD'.canonicalDetLineOrientation_def B hD's hp hp_top).symm)
  exact IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p)
    (hD.isFredholm_complexLinearPartSobolevL A hDs hp hp_top)
    (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs hp_top)
    (hD'.isComplexLinearMap_complexLinearPartSobolevL B hD's p)
    (hD'.isFredholm_complexLinearPartSobolevL B hD's hp hp_top)
    (hD'.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL B hD's hp_top)
    e₁ e₂ he₁ he₂ hc he

end Naturality

/-! ### Independence of the atlas -/

section Atlas

variable {A' : FiniteBundleAtlas ℂ M F V}

/-- **The canonical orientation does not depend on the atlas.** Let `A` and `A'` be two finite
bundle atlases of `V`. The changes of atlas (`TauCeti.SobolevSection.atlasEquiv`,
`TauCeti.zeroOneAtlasEquiv`) conjugate the realizations of `D` on `A` and on `A'`, and the induced
isomorphism of determinant lines (`LinearMap.detLineCongr`) carries the canonical orientation for
`A` to the canonical orientation for `A'`. The changes of atlas commute with multiplication by `i`
and conjugate the realizations of the complex-linear part as well, so this is the naturality of
the canonical orientation
(`TauCeti.IsRealCauchyRiemannOperator.map_detLineCongr_canonicalDetLineOrientation_of_comp_eq`). -/
theorem map_detLineCongr_canonicalDetLineOrientation_atlasEquiv
    (h : SobolevSection.TransfersTo A A' volume p 1)
    (h' : SobolevSection.TransfersTo A' A volume p 1)
    (h₀ : SobolevSection.TransfersTo A.tangentHom A'.tangentHom volume p 0)
    (h₀' : SobolevSection.TransfersTo A'.tangentHom A.tangentHom volume p 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Module.Ray.map ((hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLineCongr
        (SobolevSection.atlasEquiv h h').toLinearEquiv (zeroOneAtlasEquiv h₀ h₀').toLinearEquiv
        (LinearMap.ext (hD.sobolevL_atlasEquiv_apply hDs h h' h₀ h₀' hp_top)))
      (hD.canonicalDetLineOrientation A hDs hp hp_top) =
      hD.canonicalDetLineOrientation A' hDs hp hp_top :=
  hD.map_detLineCongr_canonicalDetLineOrientation_of_comp_eq A hDs hD hDs A'
    (SobolevSection.atlasEquiv h h') (zeroOneAtlasEquiv h₀ h₀')
    (fun w ↦ by
      rw [SobolevSection.atlasEquiv_apply, SobolevSection.atlasEquiv_apply]
      exact SobolevSection.changeAtlas_almostComplexStructure h w)
    (fun w ↦ by
      rw [zeroOneAtlasEquiv_apply, zeroOneAtlasEquiv_apply]
      exact zeroOneChangeAtlas_almostComplexStructure h₀ w)
    (ContinuousLinearMap.ext
      (hD.isRealCauchyRiemannOperator_sectionComplexLinearPart.sobolevL_atlasEquiv_apply
        (contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs) h h' h₀ h₀'
        hp_top))
    (ContinuousLinearMap.ext (hD.sobolevL_atlasEquiv_apply hDs h h' h₀ h₀' hp_top)) hp hp_top

variable (A') in
/-- **The determinant sign does not depend on the atlas.** The realizations of a smooth real
Cauchy–Riemann operator on any two finite bundle atlases have the same determinant sign,
`1 < p < ∞`. -/
theorem detLineSign_canonicalDetLineOrientation_eq_of_atlas (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.canonicalDetLineOrientation A' hDs hp hp_top).detLineSign =
      (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign := by
  refine (congrArg Module.Ray.detLineSign
    (hD.map_detLineCongr_canonicalDetLineOrientation_atlasEquiv A hDs (A' := A')
      SobolevSection.transfersTo_of_contMDiffVectorBundle
      SobolevSection.transfersTo_of_contMDiffVectorBundle
      SobolevSection.transfersTo_of_contMDiffVectorBundle
      SobolevSection.transfersTo_of_contMDiffVectorBundle hp hp_top)).symm.trans ?_
  exact Module.Ray.detLineSign_map_detLineCongr _ _ _ _

end Atlas

/-! ### Operators agreeing on `C^1` sections -/

section Congr

variable {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
  (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ)

/-- **The canonical orientation only sees `C^1` sections.** Let `D'` be a smooth real
Cauchy–Riemann operator on `V` agreeing with `D` on every `C^1` section. Then `D` and `D'`, and
their complex-linear parts, have the same realization
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL_congr`), and the identification of their
determinant lines (`LinearMap.detLineCongrOfEq`) carries the canonical orientation of `D` to that of
`D'`. -/
theorem map_detLineCongrOfEq_canonicalDetLineOrientation_of_eq
    -- binders spelled out instead of section variables, see the note after the variables
    {M : Type u_1} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
    {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ F]
    {V : M → Type u_3} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
    {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ)
    (hDD' : ∀ s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯, D' s = D s) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.Ray.map (LinearMap.detLineCongrOfEq
        (congrArg ((↑) : (SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0) →
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)
          (sobolevL_congr volume p A hD hDs hD' hD's hDD' hp_top).symm))
      (hD.canonicalDetLineOrientation A hDs hp hp_top) =
      hD'.canonicalDetLineOrientation A hD's hp hp_top := by
  rw [LinearMap.detLineCongrOfEq_eq_detLineCongr]
  have he := sobolevL_congr volume p A hD hDs hD' hD's hDD' hp_top
  -- The complex-linear parts agree on `C^1` sections as well, since `i • s` is `C^1` with `s`.
  have hc : hD'.complexLinearPartSobolevL A hD's p = hD.complexLinearPartSobolevL A hDs p :=
    sobolevL_congr volume p A _ _ _ _ (fun s ↦ by
      funext x
      rw [sectionComplexLinearPart_apply, sectionComplexLinearPart_apply, hDD' s,
        ← ContMDiffSection.coeFn_mk (n := 1) (I := 𝓘(ℝ, ℂ)) (F := F) (V := V) (Complex.I • ⇑s)
          (ContMDiff.smul_totalSpace contMDiff_const s.contMDiff), hDD']) hp_top
  exact hD.map_detLineCongr_canonicalDetLineOrientation_of_comp_eq A hDs hD' hD's A
    (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by simp only [hc, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp])
    (by simp only [he, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]) hp hp_top

/-- **The determinant sign only sees `C^1` sections.** Two smooth real Cauchy–Riemann
operators on `V` which agree on every `C^1` section have the same determinant sign, `1 < p < ∞`. -/
theorem detLineSign_canonicalDetLineOrientation_congr
    (hDD' : ∀ s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯, D' s = D s) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD'.canonicalDetLineOrientation A hD's hp hp_top).detLineSign =
      (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign := by
  rw [← hD.map_detLineCongrOfEq_canonicalDetLineOrientation_of_eq A hDs hD' hD's hDD' hp hp_top,
    Module.Ray.detLineSign_map_detLineCongrOfEq]

end Congr

/-! ### Independence of the exponent -/

section Exponent

/-- **The segment from the complex-linear part.** For real `t` there is a smooth real
Cauchy–Riemann operator `D'`, independent of the exponent `p`, whose realization at every `p` is
`D^ℂ + t (D - D^ℂ)`, formed from the realizations of `D^ℂ` and `D`. -/
theorem exists_sobolevL_eq_complexLinearPartSobolevL_add_smul (t : ℝ) :
    ∃ (D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
      (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
      (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ),
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], hD'.sobolevL A hD's volume p =
        hD.complexLinearPartSobolevL A hDs p +
          t • (hD.sobolevL A hDs volume p - hD.complexLinearPartSobolevL A hDs p) := by
  have hDc := hD.isRealCauchyRiemannOperator_sectionComplexLinearPart
  have hDcs := contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs
  -- The weight of `D^ℂ` is the constant function `1 - t`.
  refine ⟨_, hDc.affineCombination hD fun _ ↦ 1 - t,
    hDcs.affine_combination (f := fun _ ↦ 1 - t) contMDiffOn_const hDs, fun p _ ↦ ?_⟩
  refine hDc.sobolevL_eq_add_smul_sub A hDcs volume p hD hDs _ _ t fun σ ↦ funext fun x ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply, Pi.one_apply]
  module

/-- **Regularity along the segment.** For `1 < p ≤ p' < ∞` and every operator
`D^ℂ + t (D - D^ℂ)` of the segment at exponent `p`, a `W^{1,p}` section whose image lies in
`L^{p'}` is a `W^{1,p'}` section: the operator is the realization of a smooth real Cauchy–Riemann
operator (`TauCeti.IsRealCauchyRiemannOperator.exists_ofExponentLEL_eq_of_sobolevL_eq`). -/
private theorem exists_ofExponentLEL_eq_of_segment_eq {p' : ℝ≥0∞} [Fact (1 ≤ p')] (t : ℝ)
    (hp : 1 < p) (hp'_top : p' ≠ ⊤) (hpp' : p ≤ p') {u : SobolevSection A volume p 1}
    {y : zeroOneSobolevSections A volume p' 0}
    (h : (hD.complexLinearPartSobolevL A hDs p +
      t • (hD.sobolevL A hDs volume p - hD.complexLinearPartSobolevL A hDs p)) u =
        zeroOneOfExponentLEL A volume 0 hpp' y) :
    ∃ u' : SobolevSection A volume p' 1, A.sectionChartData.ofExponentLEL volume 1 hpp' u' = u := by
  obtain ⟨D', hD', hD's, hD'eq⟩ := exists_sobolevL_eq_complexLinearPartSobolevL_add_smul A hD hDs t
  rw [← hD'eq] at h
  exact exists_ofExponentLEL_eq_of_sobolevL_eq A hD' hD's hp hp'_top hpp' h

/-- **The canonical orientation does not depend on the exponent.** For `1 < p ≤ p' < ∞`, lowering
the exponent identifies the kernels and the cokernels of the realizations `W^{1,p'} → L^{p'}` and
`W^{1,p} → Lᵖ` of `D`, and so their determinant lines
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). This identification carries the
canonical orientation at `p'` to the canonical orientation at `p`. -/
theorem map_detLineEquivOfRegularity_canonicalDetLineOrientation
    -- binders spelled out instead of section variables, see the note after the variables
    {M : Type u_1} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
    {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ F]
    {V : M → Type u_3} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
    {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    (hp : 1 < p) (hp'_top : p' ≠ ⊤) (hpp' : p ≤ p') :
    Module.Ray.map ((isFredholm_sobolevL A hD hDs hp
        (ne_top_of_le_ne_top hp'_top hpp')).detLineEquivOfRegularity
        (i := (A.sectionChartData.ofExponentLEL volume 1 hpp' :
          SobolevSection A volume p' 1 →ₗ[ℝ] SobolevSection A volume p 1))
        (j := (zeroOneOfExponentLEL A volume 0 hpp' :
          zeroOneSobolevSections A volume p' 0 →ₗ[ℝ] zeroOneSobolevSections A volume p 0))
        (hD.sobolevL_ofExponentLEL A hDs volume hpp')
        (SectionChartData.ofExponentLEL_injective hpp')
        (zeroOneOfExponentLEL_injective (A := A) (μ := volume) (k := 0) hpp')
        (denseRange_zeroOneOfExponentLEL A volume 0 hpp')
        (fun _ _ ↦ exists_ofExponentLEL_eq_of_sobolevL_eq A hD hDs hp hp'_top hpp'))
      (hD.canonicalDetLineOrientation A hDs (hp.trans_le hpp') hp'_top) =
    hD.canonicalDetLineOrientation A hDs hp (ne_top_of_le_ne_top hp'_top hpp') := by
  have hDc := hD.isRealCauchyRiemannOperator_sectionComplexLinearPart
  have hDcs := contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs
  -- Unfold both canonical orientations, keeping the proof terms of the statement, so that the
  -- two sides are matched syntactically.
  refine (congrArg _
    (hD.canonicalDetLineOrientation_def A hDs (hp.trans_le hpp') hp'_top)).trans
    (.trans (IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation
    (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p)
    (hD.isFredholm_complexLinearPartSobolevL A hDs (p := p) hp (ne_top_of_le_ne_top hp'_top hpp'))
    (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs (p := p)
      (ne_top_of_le_ne_top hp'_top hpp'))
    (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p')
    (hD.isFredholm_complexLinearPartSobolevL A hDs (p := p') (hp.trans_le hpp') hp'_top)
    (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs (p := p') hp'_top)
    (isFredholm_sobolevL A hD hDs hp (ne_top_of_le_ne_top hp'_top hpp'))
    (hDc.sobolevL_ofExponentLEL A hDcs volume hpp') (hD.sobolevL_ofExponentLEL A hDs volume hpp')
    (SectionChartData.ofExponentLEL_injective hpp')
    (zeroOneOfExponentLEL_injective (A := A) (μ := volume) (k := 0) hpp')
    (denseRange_zeroOneOfExponentLEL A volume 0 hpp')
    (fun t _ _ _ h ↦ exists_ofExponentLEL_eq_of_segment_eq A hD hDs t hp hp'_top hpp' h)
    (fun u ↦ (congrArg (A.sectionChartData.ofExponentLEL volume 1 hpp')
      (SobolevSection.almostComplexStructure_apply u)).trans
      ((SobolevSection.ofExponentLEL_complexStructureL hpp' u).trans
        (SobolevSection.almostComplexStructure_apply _).symm))
    (fun y ↦ (congrArg (zeroOneOfExponentLEL A volume 0 hpp')
      (zeroOneSobolevSections.almostComplexStructure_apply y)).trans
      ((zeroOneSobolevSections.zeroOneOfExponentLEL_complexStructureL hpp' y).trans
        (zeroOneSobolevSections.almostComplexStructure_apply _).symm)))
    (hD.canonicalDetLineOrientation_def A hDs hp (ne_top_of_le_ne_top hp'_top hpp')).symm)

/-- **The determinant sign does not depend on the exponent.** For `1 < p, p' < ∞`, the
determinant signs of the realizations `W^{1,p} → Lᵖ` and `W^{1,p'} → L^{p'}` of a smooth real
Cauchy–Riemann operator, read against their canonical orientations, agree. -/
theorem detLineSign_canonicalDetLineOrientation_eq_of_exponent {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hp' : 1 < p') (hp'_top : p' ≠ ⊤) :
    (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign =
      (hD.canonicalDetLineOrientation A hDs hp' hp'_top).detLineSign := by
  -- Lowering the exponent identifies the two canonical orientations; the orientations in the
  -- statement differ from those of that identification only in the proofs of the bounds on the
  -- exponents.
  wlog hpp' : p ≤ p' generalizing p p'
  · exact (this hp' hp'_top hp hp_top (le_of_not_ge hpp')).symm
  have h₁ : hD.canonicalDetLineOrientation A hDs hp hp_top =
      hD.canonicalDetLineOrientation A hDs hp (ne_top_of_le_ne_top hp'_top hpp') := by
    rw [Subsingleton.elim hp_top (ne_top_of_le_ne_top hp'_top hpp')]
  have h₂ : hD.canonicalDetLineOrientation A hDs hp' hp'_top =
      hD.canonicalDetLineOrientation A hDs (hp.trans_le hpp') hp'_top := by
    rw [Subsingleton.elim hp' (hp.trans_le hpp')]
  exact (congrArg _ h₁).trans <| (congrArg Module.Ray.detLineSign
    (hD.map_detLineEquivOfRegularity_canonicalDetLineOrientation A hDs hp hp'_top hpp')).symm.trans
    ((ContinuousLinearMap.IsFredholm.detLineSign_map_detLineEquivOfRegularity _ _ _ _ _ _ _).trans
      (congrArg _ h₂).symm)

end Exponent

/-! ### Bundle isomorphisms -/

section Transport

variable {Φ : ∀ x, V x ≃L[ℂ] W x}
  (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F →L[ℝ] G)) ∞ fun x ↦
    TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
      ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x))

/-- **The canonical orientation is natural under bundle isomorphisms.** Let `Φ : V ≃ W` be a
smooth complex bundle isomorphism and `σ ↦ Φ ∘ D (Φ⁻¹ σ)` the transport of `D` along it
(`TauCeti.sectionTransport`). The isomorphisms of Sobolev sections and of Sobolev `(0,1)`-forms
induced by `Φ` (`TauCeti.SobolevSection.bundleEquivL`, `TauCeti.zeroOneTransportEquivL`), for the
atlas `A.ofBaseSet h` of `W` with the base charts of `A`, conjugate the realizations of `D` and of
its transport, and the induced isomorphism of determinant lines carries the canonical orientation
of `D` to that of its transport. Both isomorphisms commute with multiplication by `i`, and the
complex-linear part of the transport is the transport of the complex-linear part
(`TauCeti.sectionComplexLinearPart_sectionTransport`). -/
theorem map_detLineCongr_canonicalDetLineOrientation_sectionTransport
    -- binders spelled out instead of section variables, see the note after the variables
    {M : Type u_1} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
    {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ F]
    {V : M → Type u_3} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
    {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {G : Type u_4} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G]
    {W : M → Type u_5} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [∀ x, ContinuousSMul ℂ (W x)] [FiberBundle G W] [VectorBundle ℂ G W]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)]
    {Φ : ∀ x, V x ≃L[ℂ] W x}
    (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F →L[ℝ] G)) ∞ fun x ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x))
    (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt G W (A.center i)).baseSet) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Module.Ray.map ((hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLineCongr
        (SobolevSection.bundleEquivL A h volume p 1 hΦ).toLinearEquiv
        (zeroOneTransportEquivL volume p 0 hΦ A h).toLinearEquiv
        (LinearMap.ext fun w ↦ DFunLike.congr_fun
          (zeroOneTransportEquivL_comp_sobolevL volume p hΦ A h hD hDs hp_top).symm w))
      (hD.canonicalDetLineOrientation A hDs hp hp_top) =
      (hD.transport_of_contMDiff hΦ).canonicalDetLineOrientation (A.ofBaseSet h)
        (hDs.sectionTransport_of_contMDiff hΦ) hp hp_top := by
  have hDc := hD.isRealCauchyRiemannOperator_sectionComplexLinearPart
  have hDcs := contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs
  -- The complex-linear part of the transport is the transport of the complex-linear part
  -- (`TauCeti.sectionComplexLinearPart_sectionTransport`), so the induced isomorphisms intertwine
  -- the two complex-linear references as well.
  have hc : (hD.transport_of_contMDiff hΦ).complexLinearPartSobolevL (A.ofBaseSet h)
      (hDs.sectionTransport_of_contMDiff hΦ) p ∘L
        (SobolevSection.bundleEquivL A h volume p 1 hΦ :
          SobolevSection A volume p 1 →L[ℝ] SobolevSection (A.ofBaseSet h) volume p 1) =
      (zeroOneTransportEquivL volume p 0 hΦ A h :
        zeroOneSobolevSections A volume p 0 →L[ℝ]
          zeroOneSobolevSections (A.ofBaseSet h) volume p 0) ∘L
        hD.complexLinearPartSobolevL A hDs p := by
    have h' : (hD.transport_of_contMDiff hΦ).complexLinearPartSobolevL (A.ofBaseSet h)
        (hDs.sectionTransport_of_contMDiff hΦ) p =
        (hDc.transport_of_contMDiff hΦ).sobolevL (A.ofBaseSet h)
          (hDcs.sectionTransport_of_contMDiff hΦ) volume p :=
      sobolevL_congr volume p (A.ofBaseSet h) _ _ _ _
        (fun s ↦ by rw [sectionComplexLinearPart_sectionTransport]) hp_top
    rw [h']
    exact (zeroOneTransportEquivL_comp_sobolevL volume p hΦ A h hDc hDcs hp_top).symm
  exact hD.map_detLineCongr_canonicalDetLineOrientation_of_comp_eq A hDs
    (hD.transport_of_contMDiff hΦ) (hDs.sectionTransport_of_contMDiff hΦ) (A.ofBaseSet h)
    (SobolevSection.bundleEquivL A h volume p 1 hΦ) (zeroOneTransportEquivL volume p 0 hΦ A h)
    (SobolevSection.bundleEquivL_almostComplexStructure volume p 1 hΦ A h)
    (zeroOneTransportEquivL_almostComplexStructure volume p 0 hΦ A h) hc
    (zeroOneTransportEquivL_comp_sobolevL volume p hΦ A h hD hDs hp_top).symm hp hp_top

/-- **The determinant sign is invariant under bundle isomorphisms.** A smooth real Cauchy–Riemann
operator `D` on `V` and its transport `σ ↦ Φ ∘ D (Φ⁻¹ σ)` along a smooth complex bundle
isomorphism `Φ : V ≃ W` have the same determinant sign, `1 < p < ∞`, with the realization of the
transport built on any finite bundle atlas `B` of `W`. -/
theorem detLineSign_canonicalDetLineOrientation_sectionTransport (B : FiniteBundleAtlas ℂ M G W)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ((hD.transport_of_contMDiff hΦ).canonicalDetLineOrientation B
        (hDs.sectionTransport_of_contMDiff hΦ) hp hp_top).detLineSign =
      (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign := by
  have := A.compactSpace
  obtain ⟨A₀, h₀⟩ := FiniteBundleAtlas.exists_closure_dom_subset_baseSet G W (E := ℂ) (F := F)
    (V := V)
  rw [(hD.transport_of_contMDiff hΦ).detLineSign_canonicalDetLineOrientation_eq_of_atlas
      (A₀.ofBaseSet h₀) (hDs.sectionTransport_of_contMDiff hΦ) B hp hp_top,
    ← hD.map_detLineCongr_canonicalDetLineOrientation_sectionTransport A₀ hDs hΦ h₀ hp hp_top,
    Module.Ray.detLineSign_map_detLineCongr,
    hD.detLineSign_canonicalDetLineOrientation_eq_of_atlas A hDs A₀ hp hp_top]

end Transport


end IsRealCauchyRiemannOperator

end TauCeti
