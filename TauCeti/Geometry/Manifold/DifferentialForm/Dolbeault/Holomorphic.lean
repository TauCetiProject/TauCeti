/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Complex

/-!
# The `∂bar`-closed functions are the holomorphic functions

Let `J` be a smooth almost complex structure on a manifold `M` and let `F` be a complex normed
space. On a smooth function `f : M → F`, regarded as a `0`-form, the operators `∂` and `∂bar` of
`J` are the Wirtinger parts of the differential:

`∂f(v) = (df(v) - i df(J v)) / 2`, `∂bar f(v) = (df(v) + i df(J v)) / 2`

(`TauCeti.SmoothAlmostComplexStructure.delBar_apply_apply` in
`TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic`). So `∂bar f` vanishes at a point
exactly when `df` is complex linear there, `df ∘ J = i df`; that is, exactly when `f` is
pseudoholomorphic there as a map into the complex vector space `F`.

On a complex manifold, with its almost complex structure
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold`, the pseudoholomorphic maps are the
holomorphic maps. Hence a smooth function satisfies `∂bar f = 0` exactly when it is holomorphic,
and for a finite-dimensional model the kernel of `∂bar` on smooth `0`-forms is the complex vector
space of holomorphic functions `M → F` (`TauCeti.kerDelBarZeroEquiv`). This is the Dolbeault
cohomology `H^(0,0)` of `M` with coefficients in `F`, since there are no forms of degree `-1`.

On a compact connected complex manifold the holomorphic functions are constant, by the maximum
principle `MDifferentiable.apply_eq_of_compactSpace`. So the kernel of `∂bar` on smooth
functions is `F` itself, and for complex valued functions on a closed Riemann surface it has real
dimension `2`. This is the kernel of the Cauchy–Riemann operator on the trivial line bundle, the
first ingredient of its index on a closed Riemann surface. The check at the end shows that the
identity of the noncompact manifold `ℂ` is a `∂bar`-closed function that is not constant.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.delBar_apply_eq_zero_iff_isPseudoholomorphicAt`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_eq_zero_iff_isPseudoholomorphic`: on any almost
  complex manifold, `∂bar f = 0` exactly when `f` is pseudoholomorphic.
* `TauCeti.SmoothAlmostComplexStructure.delBar_ofComplexManifold_apply_eq_zero_iff`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_ofComplexManifold_eq_zero_iff`: on a complex
  manifold, `∂bar f = 0` exactly when `f` is holomorphic.
* `TauCeti.SmoothAlmostComplexStructure.delBar_eq_zero_iff_exists_eq_const_of_compactSpace`:
  on a compact connected complex manifold, `∂bar f = 0` exactly when `f` is constant.
* `TauCeti.kerDelBarZeroEquiv`: the `∂bar`-closed smooth functions are the holomorphic
  functions.
* `TauCeti.kerDelBarZeroEquivOfCompactSpace`,
  `TauCeti.finrank_real_ker_delBar_zero_ofComplexManifold_complex`: on a compact connected
  complex manifold, the `∂bar`-closed smooth functions are the constants; for complex valued
  functions they form a real vector space of dimension `2`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.3 and 2.6.
* Dusa McDuff and Dietmar Salamon, *J-holomorphic Curves and Symplectic Topology*, second
  edition, AMS Colloquium Publications 52, 2012, Appendix C.1 and the proof of Theorem C.1.10.
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothAlmostComplexStructure

/-! ### `∂bar`-closed functions on an almost complex manifold -/

section AlmostComplex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] (J : SmoothAlmostComplexStructure I M)

/-- **`∂bar f = 0` is the Cauchy–Riemann equation.** On any almost complex manifold, `∂bar f`
vanishes at a point exactly when `f` is pseudoholomorphic there as a map into the complex vector
space `F`, whose almost complex structure is multiplication by `i`. -/
theorem delBar_apply_eq_zero_iff_isPseudoholomorphicAt (f : SmoothForm I M F 0) (x : M) :
    (J.delBar f).val x = 0 ↔
      IsPseudoholomorphicAt J (ofComplexManifold F F) (fun y ↦ f.val y 0) x := by
  rw [delBar_apply_eq_zero_iff_dbarFunction_eq_zero]
  exact J.dbarFunction_eq_zero_iff_isPseudoholomorphicAt
    (f.contMDiff_apply_zero.mdifferentiableAt (by simp))

/-- On any almost complex manifold, `∂bar f = 0` exactly when `f` is pseudoholomorphic as a map
into the complex vector space `F`. -/
theorem delBar_eq_zero_iff_isPseudoholomorphic (f : SmoothForm I M F 0) :
    J.delBar f = 0 ↔ IsPseudoholomorphic J (ofComplexManifold F F) (fun y ↦ f.val y 0) := by
  rw [isPseudoholomorphic_iff,
    ← forall_congr' (J.delBar_apply_eq_zero_iff_isPseudoholomorphicAt f)]
  exact ⟨fun h x ↦ by simp [h], fun h ↦ Subtype.ext (funext h)⟩

end AlmostComplex

/-! ### Holomorphic functions on a complex manifold -/

section ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The `∂bar`-closed functions are the holomorphic functions, pointwise.** On a complex
manifold, `∂bar f` vanishes at a point exactly when the smooth function `f` is holomorphic
there. -/
theorem delBar_ofComplexManifold_apply_eq_zero_iff (f : SmoothForm 𝓘(ℝ, E) M F 0) (x : M) :
    ((ofComplexManifold E M).delBar f).val x = 0 ↔
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) (fun y ↦ f.val y 0) x := by
  rw [delBar_apply_eq_zero_iff_dbarFunction_eq_zero]
  exact dbarFunction_ofComplexManifold_eq_zero_iff
    (f.contMDiff_apply_zero.mdifferentiableAt (by simp))

/-- **The `∂bar`-closed functions are the holomorphic functions.** On a complex manifold, a smooth
function `f` satisfies `∂bar f = 0` exactly when it is holomorphic. -/
theorem delBar_ofComplexManifold_eq_zero_iff (f : SmoothForm 𝓘(ℝ, E) M F 0) :
    (ofComplexManifold E M).delBar f = 0 ↔ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) (fun y ↦ f.val y 0) := by
  rw [delBar_eq_zero_iff_isPseudoholomorphic, isPseudoholomorphic_ofComplexManifold_iff]

/-- **The kernel of `∂bar` on functions over a compact connected complex manifold is the
constants.** A smooth function `f` satisfies `∂bar f = 0` exactly when it is constant: it is then
holomorphic on a compact connected complex manifold. -/
theorem delBar_eq_zero_iff_exists_eq_const_of_compactSpace [CompactSpace M]
    [PreconnectedSpace M] (f : SmoothForm 𝓘(ℝ, E) M F 0) :
    (ofComplexManifold E M).delBar f = 0 ↔ ∃ c : F, ∀ x, f.val x 0 = c := by
  rw [delBar_ofComplexManifold_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := MDifferentiable.exists_eq_const_of_compactSpace h
    exact ⟨c, fun x ↦ congrFun hc x⟩
  · rw [funext hc]
    exact mdifferentiable_const

end ComplexManifold

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

section HolomorphicFunctions

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Holomorphic functions are the `∂bar`-closed smooth functions.** On a complex manifold with
finite-dimensional model, the kernel of `∂bar` on smooth `F`-valued functions is the complex vector
space of holomorphic functions `M → F`, which are the complex `C^∞` maps. This is the Dolbeault
cohomology `H^(0,0)` of `M` with coefficients in `F`. -/
def kerDelBarZeroEquiv :
    LinearMap.ker ((ofComplexManifold E M).delBar (F := F) (k := 0)) ≃ₗ[ℂ]
      C^∞⟮𝓘(ℂ, E), M; 𝓘(ℂ, F), F⟯ where
  toFun φ := ⟨fun y ↦ φ.val.val y 0,
    ((delBar_ofComplexManifold_eq_zero_iff φ.val).1 (LinearMap.mem_ker.1 φ.property)).contMDiff⟩
  invFun g := ⟨⟨RoughForm.ofFunction 𝓘(ℝ, E) g,
      (isSmoothForm_ofFunction_iff.2 <| by
        simpa only [modelWithCornersSelf_restrictScalars] using
          g.contMDiff.restrictScalars ℝ).mem_smoothBundleForms⟩,
    LinearMap.mem_ker.2 <| (delBar_ofComplexManifold_eq_zero_iff _).2 <| by
      simpa only [RoughForm.ofFunction_apply] using g.contMDiff.mdifferentiable (by simp)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| Subtype.ext
    (RoughForm.eq_ofFunction (I := 𝓘(ℝ, E)) (F := F) φ.val.val).symm
  right_inv g := ContMDiffMap.ext fun x ↦ RoughForm.ofFunction_apply (I := 𝓘(ℝ, E)) (f := ⇑g) x 0

variable {E M F}

/-- The holomorphic function of a `∂bar`-closed smooth function is its value on the empty tuple of
tangent vectors. -/
@[simp]
theorem kerDelBarZeroEquiv_apply (φ : LinearMap.ker ((ofComplexManifold E M).delBar (F := F)
    (k := 0))) (x : M) : kerDelBarZeroEquiv E M F φ x = φ.val.val x 0 := by
  rw [kerDelBarZeroEquiv]
  rfl

/-- The `∂bar`-closed smooth function of a holomorphic function is its `0`-form. -/
@[simp]
theorem coe_kerDelBarZeroEquiv_symm_apply (g : C^∞⟮𝓘(ℂ, E), M; 𝓘(ℂ, F), F⟯) :
    ((kerDelBarZeroEquiv E M F).symm g).val.val = RoughForm.ofFunction 𝓘(ℝ, E) g := by
  rw [kerDelBarZeroEquiv]
  rfl

end HolomorphicFunctions

/-! ### Compact complex manifolds -/

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [ConnectedSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- By the maximum principle, a `∂bar`-closed smooth function on a compact connected complex
manifold takes the same value at any two points. -/
private theorem apply_eq_of_mem_ker_delBar
    (φ : LinearMap.ker ((ofComplexManifold E M).delBar (F := F) (k := 0))) (x y : M) :
    φ.val.val x 0 = φ.val.val y 0 :=
  ((delBar_ofComplexManifold_eq_zero_iff φ.val).1
      (LinearMap.mem_ker.1 φ.property)).apply_eq_of_compactSpace
    x y

variable (E M F) in
/-- **The `∂bar`-closed functions on a compact connected complex manifold are the constants.** By
the maximum principle the holomorphic functions `M → F` are constant, so the kernel of `∂bar` on
smooth `F`-valued functions is complex linearly equivalent to `F`, by the value at any point. -/
def kerDelBarZeroEquivOfCompactSpace :
    LinearMap.ker ((ofComplexManifold E M).delBar (F := F) (k := 0)) ≃ₗ[ℂ] F where
  toFun φ := φ.val.val (Classical.arbitrary M) 0
  invFun c := ⟨⟨RoughForm.ofFunction 𝓘(ℝ, E) fun _ : M ↦ c,
      (isSmoothForm_ofFunction_iff.2 contMDiff_const).mem_smoothBundleForms⟩,
    LinearMap.mem_ker.2 <| (delBar_ofComplexManifold_eq_zero_iff _).2 <| by
      simpa only [RoughForm.ofFunction_apply] using mdifferentiable_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| Subtype.ext <|
    (congrArg (RoughForm.ofFunction 𝓘(ℝ, E)) (funext (apply_eq_of_mem_ker_delBar φ _))).trans
      (RoughForm.eq_ofFunction (I := 𝓘(ℝ, E)) (F := F) φ.val.val).symm
  right_inv c := RoughForm.ofFunction_apply (I := 𝓘(ℝ, E)) (fun _ : M ↦ c) _ 0

/-- On a compact connected complex manifold, the constant value of a `∂bar`-closed smooth function
is its value at any point. -/
theorem kerDelBarZeroEquivOfCompactSpace_apply
    (φ : LinearMap.ker ((ofComplexManifold E M).delBar (F := F) (k := 0))) (x : M) :
    kerDelBarZeroEquivOfCompactSpace E M F φ = φ.val.val x 0 := by
  rw [kerDelBarZeroEquivOfCompactSpace]
  exact apply_eq_of_mem_ker_delBar φ _ x

/-- On a compact connected complex manifold, the `∂bar`-closed smooth function of a vector `c` is
the constant `0`-form `c`. -/
@[simp]
theorem coe_kerDelBarZeroEquivOfCompactSpace_symm_apply (c : F) :
    ((kerDelBarZeroEquivOfCompactSpace E M F).symm c).val.val =
      RoughForm.ofFunction 𝓘(ℝ, E) fun _ : M ↦ c := by
  rw [kerDelBarZeroEquivOfCompactSpace, LinearEquiv.coe_symm_mk]

variable (E M F) in
/-- On a compact connected complex manifold, the kernel of `∂bar` on smooth `F`-valued functions
has the real dimension of `F`. -/
theorem finrank_real_ker_delBar_zero_ofComplexManifold :
    Module.finrank ℝ (LinearMap.ker ((ofComplexManifold E M).delBar (F := F) (k := 0))) =
      Module.finrank ℝ F :=
  ((kerDelBarZeroEquivOfCompactSpace E M F).restrictScalars ℝ).finrank_eq

variable (E M) in
/-- On a compact connected complex manifold, for instance a closed Riemann surface, the kernel of
`∂bar` on smooth complex valued functions has real dimension `2`. -/
theorem finrank_real_ker_delBar_zero_ofComplexManifold_complex :
    Module.finrank ℝ (LinearMap.ker ((ofComplexManifold E M).delBar (F := ℂ) (k := 0))) = 2 := by
  rw [finrank_real_ker_delBar_zero_ofComplexManifold, Complex.finrank_real_complex]

end Compact

/-! ### Checks -/

/-- Compactness is needed for the `∂bar`-closed functions to be constant: on `ℂ`, the identity is
`∂bar`-closed and takes different values at `0` and `1`. -/
example : ∃ φ : LinearMap.ker ((ofComplexManifold ℂ ℂ).delBar (F := ℂ) (k := 0)),
    φ.val.val 0 0 ≠ φ.val.val 1 0 :=
  ⟨(kerDelBarZeroEquiv ℂ ℂ ℂ).symm ContMDiffMap.id, by
    rw [coe_kerDelBarZeroEquiv_symm_apply]
    simp [ContMDiffMap.id]⟩

end TauCeti

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault CategoryTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℂ, E'') ∞ M'']

namespace Dolbeault.closedForms

/-- Pullback of `∂bar`-closed forms of type `(p,q)` along a holomorphic map `f`, given as a smooth
map of the underlying real manifolds whose differential is complex-linear. -/
def mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    closedForms E' M' F p q →ₗ[ℂ] closedForms E M F p q :=
  (mpullbackType hf hJ p q).restrict fun φ hφ ↦ by
    rw [mem_closedForms, coe_mpullbackType, ← mpullback_delBar _ hf hJ,
      (mem_closedForms p q φ).1 hφ, map_zero]

/-- The underlying smooth form of the pullback of a `∂bar`-closed form is its pullback. -/
@[simp]
theorem coe_mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) :
    (mpullback hf hJ p q φ).val.val = SmoothForm.mpullback f hf φ.val.val :=
  coe_mpullbackType hf hJ p q φ.val

/-- Pullback of `∂bar`-closed forms along the identity is the identity. -/
@[simp]
theorem mpullback_id (p q : ℕ) :
    mpullback (F := F) (f := id) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M))
      p q = LinearMap.id :=
  LinearMap.ext fun φ ↦ Subtype.ext <| LinearMap.congr_fun (mpullbackType_id _ p q) φ.val

/-- Pullback of `∂bar`-closed forms reverses composition. -/
theorem mpullback_comp {f : M → M'} {g : M' → M''} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g)
    (p q : ℕ) :
    mpullback (F := F) (hg.comp hf) (hJ'.comp hJ) p q =
      mpullback hf hJ p q ∘ₗ mpullback hg hJ' p q :=
  LinearMap.ext fun φ ↦ Subtype.ext <|
    LinearMap.congr_fun (mpullbackType_comp hf hJ hg hJ' p q) φ.val

/-- Pullback along a holomorphic map preserves `∂bar`-exact forms. -/
theorem mpullback_mem_exactForms {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) (hφ : φ.val ∈ exactForms E' M' F p q) :
    (mpullback hf hJ p q φ).val ∈ exactForms E M F p q := by
  cases q with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ ⊢
    refine Subtype.ext ?_
    rw [coe_mpullback, hφ, Submodule.coe_zero, map_zero, Submodule.coe_zero]
  | succ q =>
    obtain ⟨ψ, hψ⟩ := (mem_exactForms_succ p q φ.val).1 hφ
    exact (mem_exactForms_succ p q _).2
      ⟨mpullbackType hf hJ p q ψ, by
        rw [coe_mpullbackType, ← mpullback_delBar _ hf hJ, hψ, coe_mpullback]⟩

end Dolbeault.closedForms

end TauCeti

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace Dolbeault.closedForms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem cast_complex_eq_real {a b : ℕ} (h : a = b) (φ : SmoothForm 𝓘(ℝ, E) M F a) :
    LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n) h φ =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n) h φ := by
  subst b
  rfl

/-- The holomorphic-degree differential on `∂bar`-closed forms of type `(p,q)`. -/
def del (p q : ℕ) :
    closedForms E M F p q →ₗ[ℂ] closedForms E M F (p + 1) q := by
  let J := ofComplexManifold E M
  let h : (p + q) + 1 = (p + 1) + q := by omega
  let c := LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n) h
  let L : J.typeForms (F := F) p q →ₗ[ℂ] J.typeForms (F := F) (p + 1) q :=
    ((c.toLinearMap.comp J.del).comp (J.typeForms (F := F) p q).subtype).codRestrict _
      fun φ ↦ (J.mem_typeForms _ _ _).2 <| by
        change (c (J.del φ.val)).IsOfType J (p + 1) q
        dsimp only [c]
        rw [cast_complex_eq_real]
        exact (((J.mem_typeForms p q _).1 φ.property).del).cast h
  exact L.restrict fun φ hφ ↦ by
    apply (mem_closedForms _ _ _).2
    change J.delBar (c (J.del φ.val)) = 0
    dsimp only [c]
    rw [cast_complex_eq_real]
    rw [delBar_cast, delBar_del_ofComplexManifold, (mem_closedForms p q φ).1 hφ,
      map_zero, neg_zero, map_zero]

/-- On underlying smooth forms the differential is `∂`, with total degree transported. -/
@[simp]
theorem coe_del (p q : ℕ) (φ : closedForms E M F p q) :
    (del p q φ).val.val =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n)
        (show (p + q) + 1 = (p + 1) + q by omega) ((ofComplexManifold E M).del φ.val.val) :=
  cast_complex_eq_real _ _

private theorem del_ofComplexManifold_cast {k l : ℕ} (h : k = l)
    (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).del
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n)
        (congrArg (· + 1) h) ((ofComplexManifold E M).del φ) := by
  subst l
  rfl

/-- Successive holomorphic differentials of closed forms compose to zero. -/
@[simp]
theorem del_comp_del (p q : ℕ) :
    (del (E := E) (M := M) (F := F) (p + 1) q).comp (del p q) = 0 := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  apply Subtype.ext
  simp only [LinearMap.comp_apply, coe_del, LinearMap.zero_apply, Submodule.coe_zero]
  rw [del_ofComplexManifold_cast, del_del_ofComplexManifold]
  simp only [map_zero]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']

/-- The holomorphic differential of closed forms commutes with holomorphic pullback. -/
theorem del_mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (p q : ℕ) (φ : closedForms E' M' F p q) :
    del p q (mpullback hf hJ p q φ) = mpullback hf hJ (p + 1) q (del p q φ) := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [coe_del, coe_mpullback]
  rw [SmoothForm.mpullback_cast, ← (ofComplexManifold E M).mpullback_del hf hJ]

end Dolbeault.closedForms

/-- Exterior differentiation of a holomorphic form. -/
def holomorphicFormD (p : ℕ) :
    closedForms E M ℂ p 0 →ₗ[ℂ] closedForms E M ℂ (p + 1) 0 :=
  closedForms.del p 0

/-- The holomorphic differential agrees with the exterior derivative. -/
@[simp]
theorem coe_holomorphicFormD (p : ℕ) (φ : closedForms E M ℂ p 0) :
    ((holomorphicFormD p φ).val.val : SmoothForm 𝓘(ℝ, E) M ℂ (p + 1)) =
      mextDerivₗ 𝓘(ℝ, E) (p + 0) φ.val.val := by
  change (ofComplexManifold E M).del φ.val.val = _
  symm
  have hbar := (mem_closedForms p 0 φ.val).1 φ.property
  simpa only [hbar, add_zero] using
    (mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ.val.val)

/-- Two successive holomorphic exterior derivatives compose to zero. -/
@[simp]
theorem holomorphicFormD_comp_holomorphicFormD (p : ℕ) :
    (holomorphicFormD (E := E) (M := M) (p + 1)).comp (holomorphicFormD p) = 0 := by
  exact closedForms.del_comp_del p 0

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']

/-- Holomorphic exterior differentiation commutes with pullback along holomorphic maps. -/
theorem holomorphicFormD_mpullback {f : M → M'}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (p : ℕ) (φ : closedForms E' M' ℂ p 0) :
    holomorphicFormD p (closedForms.mpullback hf hJ p 0 φ) =
      closedForms.mpullback hf hJ (p + 1) 0 (holomorphicFormD p φ) :=
  closedForms.del_mpullback hf hJ p 0 φ

end TauCeti

open CategoryTheory
universe u v

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The holomorphic de Rham complex consists of holomorphic forms with exterior derivative. -/
def holomorphicDeRhamComplex : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of
    (fun p ↦ ModuleCat.of ℂ (closedForms E M ℂ p 0))
    (fun p ↦ ModuleCat.ofHom (holomorphicFormD p))
    (fun p ↦ ModuleCat.hom_ext (holomorphicFormD_comp_holomorphicFormD p))

/-- The terms of the holomorphic de Rham complex are holomorphic forms. -/
def holomorphicDeRhamComplexXIso (p : ℕ) :
    (holomorphicDeRhamComplex (E := E) (M := M)).X p ≅
      ModuleCat.of ℂ (closedForms E M ℂ p 0) := Iso.refl _

/-- The differential of the holomorphic de Rham complex is exterior differentiation. -/
theorem holomorphicDeRhamComplex_d_apply (p : ℕ)
    (φ : (holomorphicDeRhamComplex (E := E) (M := M)).X p) :
    (holomorphicDeRhamComplex (E := E) (M := M)).d p (p + 1) φ =
      (holomorphicDeRhamComplexXIso (E := E) (M := M) (p + 1)).inv
        (holomorphicFormD p ((holomorphicDeRhamComplexXIso p).hom φ)) := by
  simp [holomorphicDeRhamComplex, holomorphicDeRhamComplexXIso, CochainComplex.of_d]
  rfl

end TauCeti

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault
open Opposite TopologicalSpace

variable {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {M₁ M₂ : Type v} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) ∞ M₂]

/-- Holomorphic pullback as a map of de Rham complexes. -/
def holomorphicDeRhamComplex.map {f : M₁ → M₂}
    (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f) :
    holomorphicDeRhamComplex (E := E₂) (M := M₂) ⟶
      holomorphicDeRhamComplex (E := E₁) (M := M₁) :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (closedForms.mpullback hf hJ p 0)) fun p ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      holomorphicDeRhamComplex, CochainComplex.of_d]
    exact (holomorphicFormD_mpullback hf hJ p φ).symm

/-- The cochain map is degreewise pullback under the canonical identifications. -/
@[reassoc]
theorem holomorphicDeRhamComplex.map_f {f : M₁ → M₂}
    (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f) (p : ℕ) :
    (holomorphicDeRhamComplex.map hf hJ).f p ≫
      (holomorphicDeRhamComplexXIso (E := E₁) (M := M₁) p).hom =
      (holomorphicDeRhamComplexXIso (E := E₂) (M := M₂) p).hom ≫
        ModuleCat.ofHom (closedForms.mpullback hf hJ p 0) := by
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identity induces the identity on the holomorphic de Rham complex. -/
@[simp]
theorem holomorphicDeRhamComplex.map_id :
    holomorphicDeRhamComplex.map (f := (id : M₁ → M₁)) contMDiff_id
      (isPseudoholomorphic_id (ofComplexManifold E₁ M₁)) = 𝟙 _ := by
  ext p : 2
  simp [holomorphicDeRhamComplex.map, ModuleCat.ofHom_id]
  rfl

variable {E₃ : Type u} [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  {M₃ : Type v} [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold 𝓘(ℂ, E₃) ∞ M₃]

/-- Pullback on holomorphic de Rham complexes reverses composition. -/
theorem holomorphicDeRhamComplex.map_comp {f : M₁ → M₂} {g : M₂ → M₃}
    (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f)
    (hg : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₃) ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E₂ M₂) (ofComplexManifold E₃ M₃) g) :
    holomorphicDeRhamComplex.map (hg.comp hf) (hJ'.comp hJ) =
      holomorphicDeRhamComplex.map hg hJ' ≫ holomorphicDeRhamComplex.map hf hJ := by
  ext p : 2
  simp only [holomorphicDeRhamComplex.map, HomologicalComplex.comp_f,
    closedForms.mpullback_comp hf hJ hg hJ', ModuleCat.ofHom_comp]
  rfl


end TauCeti
