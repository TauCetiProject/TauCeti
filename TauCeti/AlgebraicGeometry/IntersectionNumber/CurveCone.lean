/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Dual
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericalSpace
public import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Basic

/-!
# Numerical classes of 1-cycles `N₁(X/S)` and the cone of curves `NE(X/S)`

Let `f : X ⟶ S` be a proper morphism of schemes. A *curve over `S`* is an integral closed curve
`C` in the fibre `X_s` of `f` over a closed point `s` of `S`; it is proper over the residue field
`κ(s)`. Its defining ideal sheaf in the fibre gives a single generator for real 1-cycles. A
line-bundle class `a` on `X` has a degree `(a · C)` on it, the intersection number
over `κ(s)` of the pullback of `a` to `X_s`. This degree depends only on the class of `a` in the
relative numerical group `Num(X/S)`, and its real-linear extension is a linear form
`α ↦ (α · C)` on the real numerical space `N¹(X/S) = ℝ ⊗ Num(X/S)`.

The space `N₁(X/S)` of numerical classes of real 1-cycles is the quotient of the real vector space
of 1-cycles `Σ tᵢ Cᵢ` on curves over `S` by the cycles pairing to zero with every line-bundle
class. Here it is realised as the image of the 1-cycles in the dual of `N¹(X/S)`: it is the real
span of the forms `(· · C)`, so that a 1-cycle maps to zero exactly when it pairs to zero with
every class. The evaluation pairing `N¹(X/S) × N₁(X/S) ⟶ ℝ` separates the points of `N₁(X/S)`,
and the class map from 1-cycles onto `N₁(X/S)` has kernel the right radical of the pairing
between `N¹(X/S)` and 1-cycles. The *cone of curves* `NE(X/S) ⊆ N₁(X/S)` is the convex cone of
nonnegative combinations `Σ tᵢ [Cᵢ]` of classes of curves over `S`.

A relatively nef class pairs nonnegatively with the cone of curves. Conversely, when every point
of `S` is closed, for instance when `S` is the spectrum of a field, a class pairing nonnegatively
with `NE(X/S)` is relatively nef. For a proper scheme `X` over a field `k`, a class is therefore
nef exactly when it pairs nonnegatively with `NE(X/k)`.

## Main declarations

* `LineBundleClass.RelCurve f`: the curves over `S`, integral closed curves in fibres of `f` over
  closed points, with `LineBundleClass.RelCurve.degree` their degree pairing with `N¹(X/S)`;
* `LineBundleClass.RelRealCurveClasses f`: the space `N₁(X/S)`, with the class
  `LineBundleClass.relCurveClass` of a curve and the class `LineBundleClass.relCycleClass` of a
  real 1-cycle;
* `LineBundleClass.relCurvePairing f`: the pairing `N¹(X/S) × N₁(X/S) ⟶ ℝ`, separating on the
  right (`LineBundleClass.relCurvePairing_separatingRight`);
* `LineBundleClass.relCycleClass_surjective`, `LineBundleClass.ker_relCycleClass` and
  `LineBundleClass.relCycleClass_eq_zero_iff`: `N₁(X/S)` is the quotient of the real 1-cycles by
  those pairing to zero with every line bundle;
* `LineBundleClass.relCurveCone f`: the cone of curves `NE(X/S)`, with
  `LineBundleClass.mem_relCurveCone_iff` describing its elements as nonnegative combinations of
  curve classes;
* `LineBundleClass.IsRelNef.relCurvePairing_nonneg`: a relatively nef class is nonnegative on
  `NE(X/S)`, and `LineBundleClass.isRelNef_iff_forall_relCurvePairing_nonneg` the converse when
  the points of `S` are closed;
* `LineBundleClass.isNef_iff_forall_relCurvePairing_nonneg`: over a field, the nef classes are
  those nonnegative on the cone of curves;
* the `Subsingleton` instance on `N₁(S/S)` for the identity of `S`.

## References

* B. Bhatt et al., *Globally +-regular varieties and the minimal model program for threefolds in
  mixed characteristic*, Publ. Math. IHÉS 138 (2023), §2.5, before Remark 2.22: the spaces
  `N₁(X/S)` and the cone `NE(X/S)`.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Section 1.4.C: numerical classes of curves and the cone of curves.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A **curve over `S`** for a morphism `f : X ⟶ S`: an integral closed curve `C` in the
scheme-theoretic fibre `X_s` of `f` over a closed point `s` of `S`, viewed as a scheme over the
residue field `κ(s)` through the fibre. These are the curves whose numerical classes span
`N₁(X/S)`. The closed subscheme is specified by its ideal sheaf in the fibre. -/
@[ext]
structure RelCurve where
  /-- The closed point of `S` under the curve. -/
  point : S
  /-- The point under the curve is closed. -/
  isClosed_point : IsClosed ({point} : Set S)
  /-- The defining ideal sheaf of the curve in the fibre. -/
  ideal : (f.fiber point).IdealSheafData
  [isIntegral : IsIntegral ideal.subscheme]
  /-- The curve has dimension one. -/
  dim_eq : topologicalKrullDim ideal.subscheme = 1

namespace RelCurve

attribute [instance] isIntegral

variable {f}

/-- A closed immersion of an integral curve into a fibre over a closed point determines a
relative curve through the defining ideal sheaf of its image. -/
def ofClosedImmersion {s : S} (hs : IsClosed ({s} : Set S)) {C : Scheme.{u}}
    [IsIntegral C] (i : C ⟶ f.fiber s) [IsClosedImmersion i]
    (hC : topologicalKrullDim C = 1) : RelCurve f where
  point := s
  isClosed_point := hs
  ideal := i.ker
  isIntegral := IsIntegral.of_isIso i.toImage
  dim_eq := i.toImage.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans hC

/-- Two closed immersions into the same fibre give the same curve exactly when their defining
ideal sheaves agree. -/
@[simp]
theorem ofClosedImmersion_eq_iff {s : S} (hs : IsClosed ({s} : Set S)) {C D : Scheme.{u}}
    [IsIntegral C] [IsIntegral D] (i : C ⟶ f.fiber s) (j : D ⟶ f.fiber s)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hC : topologicalKrullDim C = 1) (hD : topologicalKrullDim D = 1) :
    ofClosedImmersion hs i hC = ofClosedImmersion hs j hD ↔ i.ker = j.ker := by
  simp [ofClosedImmersion]

/-- The curve is a scheme over the residue field via its inclusion into the fibre. -/
instance (γ : RelCurve f) : γ.ideal.subscheme.Over (Spec (.of (S.residueField γ.point))) := by
  letI := f.fiberOverSpecResidueField γ.point
  exact γ.ideal.instOverSubscheme

/-- The structure morphism of the curve over the residue field is induced from the fibre. -/
theorem over_eq (γ : RelCurve f) :
    γ.ideal.subscheme ↘ Spec (.of (S.residueField γ.point)) =
      γ.ideal.subschemeι ≫ f.fiberToSpecResidueField γ.point :=
  (rfl)

variable [IsProper f]

/-- A curve over `S` is proper over the residue field of its point, as a closed subscheme of a
fibre of the proper morphism `f`. -/
instance (γ : RelCurve f) :
    IsProper (γ.ideal.subscheme ↘ Spec (.of (S.residueField γ.point))) :=
  inferInstanceAs (IsProper (γ.ideal.subschemeι ≫ f.fiberToSpecResidueField γ.point))

/-- The **degree** `α ↦ (α · C)` of real relative numerical classes on a curve `C` over `S`: the
real-linear extension of the intersection number over `κ(s)` with `C` of the restriction of a
class to the fibre `X_s`. -/
def degree (γ : RelCurve f) : Module.Dual ℝ (RelRealNumericalClasses f) :=
  relNumericalIntersectionNumberBaseChange γ.over_eq γ.dim_eq ℝ

/-- The degree of `r ⊗ [a]` on a curve `C` over `S` is `r` times the intersection number of the
pullback of `a` to the fibre with `C`. -/
@[simp]
theorem degree_tmul (γ : RelCurve f) (r : ℝ) (a : LineBundleClass X) :
    γ.degree (r ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) =
      r * intersectionNumber (S.residueField γ.point) γ.ideal.subschemeι
        (pullback (f.fiberι γ.point) a) := by
  rw [degree, relNumericalIntersectionNumberBaseChange_tmul, relNumericalIntersectionNumberHom_mk]

/-- The degree on the closed subscheme represented by `i` can be computed on its source. -/
theorem degree_ofClosedImmersion_tmul {s : S} (hs : IsClosed ({s} : Set S)) {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of (S.residueField s)))] (i : C ⟶ f.fiber s)
    [IsClosedImmersion i]
    (hi : C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s)
    (hC : topologicalKrullDim C = 1) (r : ℝ) (a : LineBundleClass X) :
    (ofClosedImmersion hs i hC).degree
        (r ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) =
      r * intersectionNumber (S.residueField s) i (pullback (f.fiberι s) a) := by
  rw [degree_tmul]
  let := f.fiberOverSpecResidueField s
  have he : i.toImage ≫ (i.ker.subscheme ↘ Spec (.of (S.residueField s))) =
      C ↘ Spec (.of (S.residueField s)) := by
    rw [i.ker.over_eq_subschemeι_comp, ← Scheme.Hom.imageι, i.toImage_imageι_assoc]
    exact hi.symm
  have h := intersectionNumber_comp_of_isIso (ι := i.imageι) i.toImage he
    (pullback (f.fiberι s) a)
  rw [i.toImage_imageι] at h
  exact congrArg (fun n : ℤ ↦ r * (n : ℝ)) h.symm

end RelCurve

variable [IsProper f]

/-- The space **`N₁(X/S)`** of numerical classes of real 1-cycles over `S`: the real span, in the
dual of `N¹(X/S) = ℝ ⊗ Num(X/S)`, of the degree forms `(· · C)` of the curves `C` over `S`. It is
the quotient of the real 1-cycles by the cycles pairing to zero with every class
(`LineBundleClass.relCycleClass_surjective`, `LineBundleClass.ker_relCycleClass`). -/
abbrev RelRealCurveClasses :=
  ↥(Submodule.span ℝ (Set.range (RelCurve.degree (f := f))))

variable {f}

/-- The numerical class `[C] ∈ N₁(X/S)` of a curve `C` over `S`. -/
def relCurveClass (γ : RelCurve f) : RelRealCurveClasses f :=
  ⟨γ.degree, Submodule.subset_span ⟨γ, rfl⟩⟩

variable (f) in
/-- The intersection pairing `N¹(X/S) × N₁(X/S) ⟶ ℝ`, `(α, z) ↦ α · z`. -/
def relCurvePairing : RelRealNumericalClasses f →ₗ[ℝ] RelRealCurveClasses f →ₗ[ℝ] ℝ :=
  (Submodule.subtype _).flip

/-- The pairing of `α` with `z ∈ N₁(X/S)` evaluates the linear form `z` at `α`. -/
theorem relCurvePairing_apply (α : RelRealNumericalClasses f) (z : RelRealCurveClasses f) :
    relCurvePairing f α z = (z : Module.Dual ℝ (RelRealNumericalClasses f)) α :=
  (rfl)

/-- The pairing of `α` with the class of a curve `C` is the degree `(α · C)`. -/
@[simp]
theorem relCurvePairing_relCurveClass (α : RelRealNumericalClasses f) (γ : RelCurve f) :
    relCurvePairing f α (relCurveClass γ) = γ.degree α :=
  (rfl)

variable (f) in
/-- **The pairing separates the points of `N₁(X/S)`**: a class of `N₁(X/S)` pairing to zero
with every class of `N¹(X/S)` is zero. -/
theorem relCurvePairing_separatingRight : (relCurvePairing f).SeparatingRight :=
  fun _ hz ↦ Subtype.ext (LinearMap.ext hz)

/-- Two classes of `N₁(X/S)` are equal when they pair equally with every class of `N¹(X/S)`. -/
theorem eq_of_forall_relCurvePairing_eq {z w : RelRealCurveClasses f}
    (h : ∀ α, relCurvePairing f α z = relCurvePairing f α w) : z = w :=
  Subtype.ext (LinearMap.ext h)

variable (f) in
/-- **The classes of curves span `N₁(X/S)`.** -/
theorem span_range_relCurveClass :
    Submodule.span ℝ (Set.range (relCurveClass (f := f))) = ⊤ := by
  have h : Set.range (relCurveClass (f := f)) =
      ((↑) : RelRealCurveClasses f → Module.Dual ℝ (RelRealNumericalClasses f)) ⁻¹'
        Set.range RelCurve.degree := by
    ext z
    refine ⟨?_, fun ⟨γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩⟩
    rintro ⟨γ, rfl⟩
    exact ⟨γ, rfl⟩
  rw [h, Submodule.span_span_coe_preimage]

section Cycles

variable (f) in
/-- The class map `Z₁(X/S)_ℝ ⟶ N₁(X/S)` from real 1-cycles `Σ tᵢ Cᵢ` on curves over `S`, written
as finitely supported real coefficients on curves, to their numerical classes `Σ tᵢ [Cᵢ]`. -/
def relCycleClass : (RelCurve f →₀ ℝ) →ₗ[ℝ] RelRealCurveClasses f :=
  Finsupp.linearCombination ℝ relCurveClass

/-- The class of a 1-cycle `Σ tᵢ Cᵢ` is `Σ tᵢ [Cᵢ]`. -/
theorem relCycleClass_apply (c : RelCurve f →₀ ℝ) :
    relCycleClass f c = c.sum fun γ t ↦ t • relCurveClass γ :=
  Finsupp.linearCombination_apply ℝ c

/-- The class of the 1-cycle `t C` is `t [C]`. -/
@[simp]
theorem relCycleClass_single (γ : RelCurve f) (t : ℝ) :
    relCycleClass f (Finsupp.single γ t) = t • relCurveClass γ :=
  Finsupp.linearCombination_single ℝ t γ

variable (f) in
/-- Every class of `N₁(X/S)` is the class of a real 1-cycle. -/
theorem relCycleClass_surjective : Function.Surjective (relCycleClass f) := by
  rw [← LinearMap.range_eq_top, relCycleClass, Finsupp.range_linearCombination,
    span_range_relCurveClass]

variable (f) in
/-- The intersection pairing `N¹(X/S) × Z₁(X/S)_ℝ ⟶ ℝ` of real numerical classes with real
1-cycles: `(α, Σ tᵢ Cᵢ) ↦ Σ tᵢ (α · Cᵢ)`. -/
def relCyclePairing : RelRealNumericalClasses f →ₗ[ℝ] (RelCurve f →₀ ℝ) →ₗ[ℝ] ℝ :=
  (relCurvePairing f).compl₂ (relCycleClass f)

/-- The pairing of `α` with a 1-cycle is the pairing of `α` with its class. -/
@[simp]
theorem relCyclePairing_apply (α : RelRealNumericalClasses f) (c : RelCurve f →₀ ℝ) :
    relCyclePairing f α c = relCurvePairing f α (relCycleClass f c) :=
  (rfl)

/-- The pairing of `α` with a 1-cycle `Σ tᵢ Cᵢ` is `Σ tᵢ (α · Cᵢ)`. -/
theorem relCyclePairing_eq_sum (α : RelRealNumericalClasses f) (c : RelCurve f →₀ ℝ) :
    relCyclePairing f α c = c.sum fun γ t ↦ t * γ.degree α := by
  simp [relCycleClass_apply, Finsupp.sum, map_sum]

variable (f) in
/-- **`N₁(X/S)` is the quotient of the real 1-cycles by numerical equivalence**: a real 1-cycle
has class zero in `N₁(X/S)` exactly when it pairs to zero with every class of `N¹(X/S)`, so the
kernel of the surjective class map is the right radical of the cycle pairing. -/
theorem ker_relCycleClass :
    LinearMap.ker (relCycleClass f) = rightRadical (relCyclePairing f) := by
  ext c
  rw [LinearMap.mem_ker, mem_rightRadical_iff]
  simp only [relCyclePairing_apply]
  exact ⟨fun h α ↦ by rw [h, map_zero], fun h ↦ relCurvePairing_separatingRight f _ h⟩

/-- A real 1-cycle has class zero in `N₁(X/S)` exactly when it pairs to zero with the class of
every line bundle on `X`, as these classes span `N¹(X/S)`. -/
theorem relCycleClass_eq_zero_iff (c : RelCurve f →₀ ℝ) :
    relCycleClass f c = 0 ↔ ∀ a : LineBundleClass X, relCyclePairing f
      ((1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) c =
        0 := by
  refine ⟨fun h a ↦ by rw [relCyclePairing_apply, h, map_zero],
    fun h ↦ relCurvePairing_separatingRight f _ fun α ↦ ?_⟩
  induction α using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    rw [← ofMul_toMul x, ← ha, ← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
      LinearMap.smul_apply, ← relCyclePairing_apply, h, smul_zero]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]

end Cycles

section Cone

variable (f) in
/-- The **cone of curves** `NE(X/S) ⊆ N₁(X/S)`: the convex cone of nonnegative real combinations
`Σ tᵢ [Cᵢ]` of classes of curves over `S`. -/
def relCurveCone : PointedCone ℝ (RelRealCurveClasses f) :=
  PointedCone.hull ℝ (Set.range relCurveClass)

/-- The class of a curve over `S` lies in the cone of curves. -/
theorem relCurveClass_mem_relCurveCone (γ : RelCurve f) : relCurveClass γ ∈ relCurveCone f :=
  PointedCone.subset_hull ⟨γ, rfl⟩

/-- The elements of the cone of curves are the classes of the effective real 1-cycles
`Σ tᵢ Cᵢ`, `tᵢ ≥ 0`. -/
theorem mem_relCurveCone_iff {z : RelRealCurveClasses f} :
    z ∈ relCurveCone f ↔ ∃ c : RelCurve f →₀ ℝ, (∀ γ, 0 ≤ c γ) ∧ relCycleClass f c = z := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      exact ⟨Finsupp.single γ 1, Finsupp.single_nonneg.mpr zero_le_one, by simp⟩
    | zero => exact ⟨0, fun _ ↦ le_rfl, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      exact ⟨c + d, fun γ ↦ add_nonneg (hc γ) (hd γ), map_add _ _ _⟩
    | smul t x _ hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨(t : ℝ) • c, fun γ ↦ mul_nonneg t.property (hc γ), by
        rw [map_smul, Nonneg.coe_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    rw [relCycleClass_apply]
    exact sum_mem fun γ _ ↦ (relCurveCone f).smul_mem (hc γ) (relCurveClass_mem_relCurveCone γ)

/-- A class of `N¹(X/S)` is nonnegative on the cone of curves exactly when it has nonnegative
degree on every curve over `S`. -/
theorem forall_relCurvePairing_nonneg_iff (α : RelRealNumericalClasses f) :
    (∀ z ∈ relCurveCone f, 0 ≤ relCurvePairing f α z) ↔ ∀ γ : RelCurve f, 0 ≤ γ.degree α := by
  refine ⟨fun h γ ↦ h _ (relCurveClass_mem_relCurveCone γ), fun h z hz ↦ ?_⟩
  have hle : relCurveCone f ≤ PointedCone.dual (relCurvePairing f) {α} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨γ, rfl⟩
    simpa using h γ
  simpa using hle hz

end Cone

section Nef

/-- **A relatively nef class is nonnegative on the cone of curves**: its degree on every curve
over a closed point of `S` is nonnegative. -/
theorem IsRelNef.relCurvePairing_nonneg {a : LineBundleClass X} (ha : IsRelNef f a)
    {z : RelRealCurveClasses f} (hz : z ∈ relCurveCone f) :
    0 ≤ relCurvePairing f
      ((1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) z := by
  refine (forall_relCurvePairing_nonneg_iff _).mpr (fun γ ↦ ?_) z hz
  rw [RelCurve.degree_tmul, one_mul]
  exact_mod_cast ((isRelNef_iff f a).mp ha γ.point).intersectionNumber_nonneg
    γ.ideal.subschemeι γ.over_eq γ.dim_eq

variable (f) in
/-- **Relative nefness is nonnegativity on the cone of curves** when every point of `S` is
closed: then every integral curve in a fibre of `f` is a curve over `S`. -/
theorem isRelNef_iff_forall_relCurvePairing_nonneg [T1Space S] (a : LineBundleClass X) :
    IsRelNef f a ↔ ∀ z ∈ relCurveCone f, 0 ≤ relCurvePairing f
      ((1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) z := by
  refine ⟨fun ha _ hz ↦ ha.relCurvePairing_nonneg hz, fun h ↦ (isRelNef_iff f a).mpr fun s ↦
    (isNef_iff _ _ _).mpr fun C _ _ _ i _ hi hC ↦ ?_⟩
  have hγ := h _
    (relCurveClass_mem_relCurveCone (RelCurve.ofClosedImmersion isClosed_singleton i hC))
  rw [relCurvePairing_relCurveClass, RelCurve.degree_ofClosedImmersion_tmul _ _ hi, one_mul] at hγ
  exact_mod_cast hγ

/-- **Nefness over a field is nonnegativity on the cone of curves**: a class on a proper scheme
`X` over a field `k` is nef exactly when it pairs nonnegatively with `NE(X/k)`. -/
theorem isNef_iff_forall_relCurvePairing_nonneg {k : Type u} [Field k] (x : X ⟶ Spec (.of k))
    [IsProper x] (a : LineBundleClass X) :
    IsNef k x a ↔ ∀ z ∈ relCurveCone x, 0 ≤ relCurvePairing x
      ((1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses x)) z := by
  have : T1Space (Spec (.of k)) :=
    ⟨fun s ↦ (Set.eq_univ_of_forall fun t ↦ Subsingleton.elim t s : ({s} : Set _) = _) ▸
      isClosed_univ⟩
  rw [← isRelNef_iff_isNef, isRelNef_iff_forall_relCurvePairing_nonneg]

end Nef

variable (S) in
/-- For the identity of `S`, `N₁(S/S)` is zero: `Num(S/S)` is trivial, so no class of `N¹(S/S)`
is detected by a 1-cycle. -/
instance : Subsingleton (RelRealCurveClasses (𝟙 S)) :=
  ⟨fun z w ↦ eq_of_forall_relCurvePairing_eq fun α ↦ by
    rw [Subsingleton.elim α 0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]⟩

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
