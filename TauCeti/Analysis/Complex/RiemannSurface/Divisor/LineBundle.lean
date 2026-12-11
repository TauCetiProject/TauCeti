/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sheaf
public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Normalize
import TauCeti.Analysis.Complex.RiemannSurface.SphereMap
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Opens
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The sheaf of a line bundle with a meromorphic section is a divisor sheaf

Let `L` be a holomorphic line bundle on a Riemann surface `X`, and let `s` be a section of `L`
which is meromorphic everywhere: at each point `x`, the coordinate of `s` in the trivialization of
`L` at `x` is meromorphic at `x`. Suppose its order there is `D x` for a divisor `D`. Division by
`s` identifies the sheaf `𝒪(L)` of holomorphic sections of `L` with the sheaf `𝒪_D` of
meromorphic functions with divisor at least `-D`
(`TauCeti.RiemannSurface.holomorphicSectionSheafIsoDivisorSheaf`): a section `t` goes to the
function `t / s`, and a function `f` goes back to the section `f s`.

The quotient of two vectors of a fibre of `L` is the same in every trivialization, so `t / s` is a
function on `X`. Only the values of `s` off a closed discrete set matter: both maps fill in
removable singularities, and the map to `𝒪_D` resets the values at the poles allowed by `D`. Off
a closed discrete set they are the pointwise operations `t ↦ t / s` and `f ↦ f s`
(`TauCeti.RiemannSurface.holomorphicSectionsEquivDivisorSections_smul` and
`TauCeti.RiemannSurface.holomorphicSectionsEquivDivisorSections_symm_apply`).

## Main definitions

* `TauCeti.RiemannSurface.holomorphicSectionsEquivDivisorSections`: division by `s` on sections
  over an open set.
* `TauCeti.RiemannSurface.holomorphicSectionSheafIsoDivisorSheaf`: the isomorphism `𝒪(L) ≅ 𝒪_D`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §29 (the sheaf of a divisor as the sheaf of a line bundle with a meromorphic section).
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

open _root_.TauCeti.AlgebraicGeometry (WeilDivisor)
open holomorphicSectionSheaf

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {L : X → Type u} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle ℂ L] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [VectorBundle ℂ ℂ L]

/-! ### Quotients and products in the fibres -/

section Fibre

omit [IsManifold 𝓘(ℂ) 1 X]

omit [ChartedSpace ℂ X] [∀ x, TopologicalSpace (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] in
/-- In a line bundle, two trivializations give the same quotient of the coordinates of two
vectors of a fibre. -/
private theorem snd_div_snd_eq (e e' : Trivialization ℂ (π ℂ L)) [e.IsLinear ℂ] [e'.IsLinear ℂ]
    {z : X} (hz : z ∈ e.baseSet) (hz' : z ∈ e'.baseSet) (v w : L z) :
    (e ⟨z, v⟩).2 / (e ⟨z, w⟩).2 = (e' ⟨z, v⟩).2 / (e' ⟨z, w⟩).2 := by
  have h (a : ℂ) : e.coordChangeL ℂ e' z a = a * e.coordChangeL ℂ e' z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [← e.coordChangeL_apply_snd ℂ e' (p := ⟨z, v⟩) hz hz',
    ← e.coordChangeL_apply_snd ℂ e' (p := ⟨z, w⟩) hz hz', h, h (e ⟨z, w⟩).2,
    mul_div_mul_right _ _ (by simp)]

/-- The quotient `t z / s z` of two sections of a line bundle, read in the trivialization at
`z`. -/
private def sectionRatio (t s : ∀ x, L x) (z : X) : ℂ :=
  (trivializationAt ℂ L z ⟨z, t z⟩).2 / (trivializationAt ℂ L z ⟨z, s z⟩).2

omit [ChartedSpace ℂ X] in
/-- Near `x`, `sectionRatio t s` is the quotient of the coordinates of `t` and `s` in the
trivialization at `x`. -/
private theorem sectionRatio_eventuallyEq (t s : ∀ x, L x) (x : X) :
    sectionRatio t s =ᶠ[𝓝 x]
      fun z ↦ (trivializationAt ℂ L x ⟨z, t z⟩).2 / (trivializationAt ℂ L x ⟨z, s z⟩).2 := by
  filter_upwards [(trivializationAt ℂ L x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ℂ L x)] with z hz
  exact snd_div_snd_eq _ _ (mem_baseSet_trivializationAt ℂ L z) hz _ _

omit [ChartedSpace ℂ X] in
/-- Where `s` does not vanish, `sectionRatio t s z` is the coordinate of `t z` in the basis `s z`
of its fibre. -/
private theorem sectionRatio_smul {t s : ∀ x, L x} {z : X} (hs : s z ≠ 0) :
    sectionRatio t s z • s z = t z := by
  have hz := mem_baseSet_trivializationAt ℂ L z
  have hne : (trivializationAt ℂ L z ⟨z, s z⟩).2 ≠ 0 := by
    simpa using ((trivializationAt ℂ L z).linearEquivAt ℂ z hz).map_ne_zero_iff.2 hs
  apply ((trivializationAt ℂ L z).linearEquivAt ℂ z hz).injective
  rw [map_smul, Trivialization.linearEquivAt_apply, Trivialization.linearEquivAt_apply,
    smul_eq_mul, sectionRatio, div_mul_cancel₀ _ hne]

/-- The product of a function `f` and a section `s`, read at `y` in the trivialization at `y`,
with its removable singularity at `y` filled in. -/
private def multiplyValue (s : ∀ x, L x) (f : X → ℂ) (y : X) : L y :=
  (trivializationAt ℂ L y).symm y
    (OnePoint.affineChart (sphereMap (fun z ↦ f z * (trivializationAt ℂ L y ⟨z, s z⟩).2) y))

/-- At a point where `f` and the coordinate of `s` are continuous, `multiplyValue s f` is
`f • s`. -/
private theorem multiplyValue_eq_smul {s : ∀ x, L x} {f : X → ℂ} {y : X}
    (hf : ContinuousAt f y) (hs : ContinuousAt (fun z ↦ (trivializationAt ℂ L y ⟨z, s z⟩).2) y) :
    multiplyValue s f y = f y • s y := by
  have hy := mem_baseSet_trivializationAt ℂ L y
  rw [multiplyValue, sphereMap_of_continuousAt (hf.fun_mul hs), OnePoint.affineChart_coe,
    ← smul_eq_mul, ← Trivialization.linearEquivAt_symm_apply (R := ℂ) _ _ hy, map_smul,
    Trivialization.linearEquivAt_symm_apply, Trivialization.symm_apply_apply_mk _ hy]

end Fibre

/-! ### Division and multiplication by a meromorphic section -/

section Sections

variable [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] {s : ∀ x, L x} {D : WeilDivisor X} {U : Opens X}

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A section of `L` holomorphic near `x` has a holomorphic coordinate near `x` in the
trivialization at `x`. -/
theorem eventually_contMDiffAt_trivializationAt {t : ∀ x, L x} {x : X}
    (ht : ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ)) ω (fun z ↦ TotalSpace.mk' ℂ z (t z)) y) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z ↦ (trivializationAt ℂ L x ⟨z, t z⟩).2) y := by
  filter_upwards [ht, (trivializationAt ℂ L x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ℂ L x)] with y hy hyb
  exact ((trivializationAt ℂ L x).contMDiffAt_section_iff hyb).1 hy

omit [IsManifold 𝓘(ℂ) 1 X] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] in
/-- A holomorphic section over `U`, extended by zero, is holomorphic near every point of `U`. -/
private theorem eventually_contMDiffAt_extend
    (t : (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U)) {x : X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun z ↦ TotalSpace.mk' ℂ z (extendSectionByZero ⇑t z)) y := by
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact (contMDiff_mk_iff_extendSection _).1 (contMDiff t) ⟨y, hy⟩

omit [IsManifold 𝓘(ℂ) 1 X] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] in
/-- Two sections of `𝒪_D` over `U` which agree on a punctured neighbourhood of every point of `U`
are equal. -/
private theorem divisorSections_ext_nhdsNE {f g : divisorSections D U}
    (h : ∀ x : U, ∀ᶠ y in 𝓝[≠] x, f.val y = g.val y) : f = g :=
  Subtype.ext (eq_of_eventuallyEq_codiscrete f.property g.property
    (eventually_codiscrete_iff_forall_eventually_nhdsNE.2 h))

omit [IsManifold 𝓘(ℂ) 1 X] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] in
/-- Two holomorphic sections over `U` which agree on a punctured neighbourhood of every point of
`U` are equal. -/
private theorem holomorphicSections_ext_nhdsNE
    {t t' : (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U)}
    (h : ∀ x ∈ U, ∀ᶠ y in 𝓝[≠] x, extendSectionByZero ⇑t y = extendSectionByZero ⇑t' y) :
    t = t' := by
  have := ChartedSpace.perfectSpace (H := ℂ) (X := X)
  refine ext fun z ↦ ?_
  simpa only [extendSectionByZero_apply_coe] using Bundle.apply_eq_of_eventually_nhdsNE
    ((contMDiff_mk_iff_extendSection _).1 (contMDiff t) z).continuousAt
    ((contMDiff_mk_iff_extendSection _).1 (contMDiff t') z).continuousAt (h z z.property)

/-- A section of `L` whose coordinate in the trivialization at `x` is meromorphic at `x` is
holomorphic on a punctured neighbourhood of `x`. -/
theorem eventually_contMDiffAt_mk_of_meromorphicAt {x : X}
    (hs : MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x) :
    ∀ᶠ y in 𝓝[≠] x,
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ)) ω (fun z ↦ TotalSpace.mk' ℂ z (s z)) y := by
  filter_upwards [hs.eventually_contMDiffAt, nhdsWithin_le_nhds
    ((trivializationAt ℂ L x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ L x))]
    with y hy hyb
  exact ((trivializationAt ℂ L x).contMDiffAt_section_iff hyb).2 hy

omit [IsManifold 𝓘(ℂ) 1 X] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] in
/-- A section of `L` whose coordinate in the trivialization at `x` is meromorphic at `x`, of finite
order, does not vanish on a punctured neighbourhood of `x`. -/
theorem eventually_ne_zero_of_meromorphicOrderAt_ne_top {x : X}
    (hs : MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x)
    (ho : meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x ≠ ⊤) :
    ∀ᶠ y in 𝓝[≠] x, s y ≠ 0 := by
  filter_upwards [hs.eventually_ne_zero ho, nhdsWithin_le_nhds
    ((trivializationAt ℂ L x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ L x))]
    with y hy hyb h
  rw [h, ← Trivialization.linearEquivAt_apply (R := ℂ) _ _ hyb, map_zero] at hy
  exact hy rfl

variable (hs : ∀ x, MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x)
  (hD : ∀ x, meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x = D x)
include hs hD

omit [IsManifold 𝓘(ℂ) 1 X] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] in
/-- The section `s` does not vanish on a punctured neighbourhood of any point. -/
private theorem eventually_ne_zero (x : X) : ∀ᶠ y in 𝓝[≠] x, s y ≠ 0 :=
  eventually_ne_zero_of_meromorphicOrderAt_ne_top (hs x) (by rw [hD x]; exact WithTop.coe_ne_top)

/-- The quotient by `s` of a section holomorphic near `x` is meromorphic at `x`, with order at
least `-D x`. -/
private theorem meromorphicAt_sectionRatio {t : ∀ x, L x} {x : X}
    (ht : ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ)) ω (fun z ↦ TotalSpace.mk' ℂ z (t z)) y) :
    MeromorphicAt (sectionRatio t s) x ∧
      ((-D x : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (sectionRatio t s) x := by
  have hc := eventually_contMDiffAt_trivializationAt ht
  have hm : MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, t z⟩).2) x :=
    meromorphicAt_of_eventually_mdifferentiableAt
      (hc.mono fun _ h ↦ h.mdifferentiableAt (by simp))
  have heq : (fun z ↦ (trivializationAt ℂ L x ⟨z, t z⟩).2) *
      (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2)⁻¹ =ᶠ[𝓝[≠] x] sectionRatio t s :=
    ((sectionRatio_eventuallyEq t s x).filter_mono nhdsWithin_le_nhds).mono fun z h ↦ by
      simp only [h, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
  refine ⟨(hm.mul (hs x).inv).congr heq, ?_⟩
  rw [← meromorphicOrderAt_congr heq, meromorphicOrderAt_mul hm (hs x).inv,
    meromorphicOrderAt_inv, hD x, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
  exact le_add_of_nonneg_left
    (meromorphicOrderAt_nonneg_of_continuousAt hc.self_of_nhds.continuousAt)

/-- If `f` is a local section of `𝒪_D` near `x`, then `multiplyValue s f` is a section of `L`
which is holomorphic at `x`. -/
private theorem contMDiffAt_multiplyValue {f : X → ℂ} {x : X}
    (hf : ∀ᶠ y in 𝓝 x, IsDivisorSectionAt D f y) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun y ↦ TotalSpace.mk' ℂ y (multiplyValue s f y)) x := by
  have := ChartedSpace.t1Space ℂ X
  have hx := mem_baseSet_trivializationAt ℂ L x
  have hfx := hf.self_of_nhds
  set e := trivializationAt ℂ L x with he
  have hm : MeromorphicAt (f * fun z ↦ (e ⟨z, s z⟩).2) x := hfx.meromorphicAt.mul (hs x)
  have ho : 0 ≤ meromorphicOrderAt (f * fun z ↦ (e ⟨z, s z⟩).2) x := by
    rw [meromorphicOrderAt_mul hfx.meromorphicAt (hs x), hD x]
    calc (0 : WithTop ℤ) = ((-D x : ℤ) : WithTop ℤ) + ((D x : ℤ) : WithTop ℤ) := by
          norm_cast
          ring
      _ ≤ _ := add_le_add_left hfx.neg_le_meromorphicOrderAt _
  refine (contMDiffAt_section_iff x).2
    ((contMDiffAt_affineChart_sphereMap hm ho).congr_of_eventuallyEq ?_)
  refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds hf, D.eventually_eq_zero_nhdsNE x,
      eventually_contMDiffAt_mk_of_meromorphicAt (hs x),
      nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hx)] with y hfy hDy hsy hyb
    have hfc : ContinuousAt f y := (hfy.contMDiffAt hDy.le).continuousAt
    have hsc : ContinuousAt (fun z ↦ (e ⟨z, s z⟩).2) y :=
      ((e.contMDiffAt_section_iff hyb).1 hsy).continuousAt
    rw [multiplyValue_eq_smul hfc ((contMDiffAt_section_iff y).1 hsy).continuousAt,
      ← Trivialization.linearEquivAt_apply (R := ℂ) e y hyb, map_smul,
      Trivialization.linearEquivAt_apply, smul_eq_mul,
      sphereMap_of_continuousAt (hfc.mul hsc : ContinuousAt (f * fun z ↦ (e ⟨z, s z⟩).2) y),
      OnePoint.affineChart_coe]
    rfl
  · simp only [multiplyValue, ← he, e.apply_mk_symm hx]
    rfl

/-- Division of a holomorphic section of `L` over `U` by `s`, as a section of `𝒪_D`. -/
private def divideSection (t : (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U)) :
    divisorSections D U :=
  ⟨toDivisorSection D (sectionRatio (extendSectionByZero ⇑t) s) ∘ Subtype.val,
    comp_val_mem_divisorSections fun _ hx ↦
      (meromorphicAt_sectionRatio hs hD (eventually_contMDiffAt_extend t hx)).elim
        isDivisorSectionAt_toDivisorSection⟩

/-- Off the support of `D`, `divideSection t` is `t / s`. -/
private theorem toDivisorSection_sectionRatio_smul_eventuallyEq
    (t : (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U)) {x : X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[≠] x, toDivisorSection D (sectionRatio (extendSectionByZero ⇑t) s) y • s y =
      extendSectionByZero ⇑t y := by
  filter_upwards [toDivisorSection_eventuallyEq D
      (meromorphicAt_sectionRatio hs hD (eventually_contMDiffAt_extend t hx)).1,
    eventually_ne_zero hs hD x] with y hy hne
  rw [hy, sectionRatio_smul hne]

private theorem divideSection_smul_eventuallyEq
    (t : (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U)) (x : U) :
    ∀ᶠ y in 𝓝[≠] x, (divideSection hs hD t).val y • s y = t y := by
  have ht := continuous_subtypeVal.continuousAt.tendsto_nhdsNE (x := x) Subtype.val_injective
  filter_upwards [ht.eventually (toDivisorSection_sectionRatio_smul_eventuallyEq hs hD t
    x.property)] with y hy
  exact hy.trans (extendSectionByZero_apply_coe _ y)

/-- Multiplication of a section of `𝒪_D` over `U` by `s`, as a holomorphic section of `L`. -/
private def multiplySection (f : divisorSections D U) :
    (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U) :=
  ofContMDiff (fun y : U ↦ multiplyValue s (Subtype.val.extend f.val 0) y) fun x ↦
    (contMDiffAt_mk_subtype_iff _ _ (fun _ ↦ rfl) x).2
      (contMDiffAt_multiplyValue hs hD (by
        filter_upwards [U.isOpen.mem_nhds x.property] with y hy
        exact isDivisorSectionAt_extend f.property ⟨y, hy⟩))

private theorem multiplySection_apply (f : divisorSections D U) (y : U) :
    multiplySection hs hD f y = multiplyValue s (Subtype.val.extend f.val 0) y :=
  ofContMDiff_apply _ _ y

omit hD in
/-- Off the support of `D`, `multiplySection f` is `f s`. -/
private theorem multiplyValue_extend_eventuallyEq (f : divisorSections D U) {x : X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[≠] x, multiplyValue s (Subtype.val.extend f.val 0) y =
      Subtype.val.extend f.val 0 y • s y := by
  have := ChartedSpace.t1Space ℂ X
  filter_upwards [nhdsWithin_le_nhds (U.isOpen.mem_nhds hx), D.eventually_eq_zero_nhdsNE x,
    eventually_contMDiffAt_mk_of_meromorphicAt (hs x)] with y hyU hDy hsy
  exact multiplyValue_eq_smul
    ((isDivisorSectionAt_extend f.property ⟨y, hyU⟩).contMDiffAt hDy.le).continuousAt
    ((contMDiffAt_section_iff y).1 hsy).continuousAt

private theorem multiplySection_eventuallyEq (f : divisorSections D U) (x : U) :
    ∀ᶠ y in 𝓝[≠] x, multiplySection hs hD f y = f.val y • s y := by
  have ht := continuous_subtypeVal.continuousAt.tendsto_nhdsNE (x := x) Subtype.val_injective
  filter_upwards [ht.eventually (multiplyValue_extend_eventuallyEq hs f x.property)]
    with y hy
  rw [multiplySection_apply, hy, Subtype.val_injective.extend_apply]

omit [IsManifold 𝓘(ℂ) 1 X] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] in
private theorem eventually_apply_ne_zero (x : U) : ∀ᶠ y : U in 𝓝[≠] x, s y ≠ 0 :=
  (continuous_subtypeVal.continuousAt.tendsto_nhdsNE Subtype.val_injective).eventually
    (eventually_ne_zero hs hD x)

/-- **Division by `s` on sections.** If `s` is a section of a holomorphic line bundle `L` which
is meromorphic everywhere, with order `D x` at every point `x`, then `t ↦ t / s` identifies the
holomorphic sections of `L` over `U` with the sections of `𝒪_D` over `U`. Off a closed discrete
set it is the pointwise quotient
(`TauCeti.RiemannSurface.holomorphicSectionsEquivDivisorSections_smul`), and its inverse is
`f ↦ f s` (`TauCeti.RiemannSurface.holomorphicSectionsEquivDivisorSections_symm_apply`). -/
def holomorphicSectionsEquivDivisorSections (U : Opens X) :
    (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U) ≃ₗ[ℂ] divisorSections D U where
  toFun := divideSection hs hD
  invFun := multiplySection hs hD
  map_add' t t' := divisorSections_ext_nhdsNE fun x ↦ by
    filter_upwards [divideSection_smul_eventuallyEq hs hD (t + t') x,
      divideSection_smul_eventuallyEq hs hD t x, divideSection_smul_eventuallyEq hs hD t' x,
      eventually_apply_ne_zero hs hD x] with y hst ht ht' hne
    refine smul_left_injective ℂ hne ?_
    simp only [Submodule.coe_add, Pi.add_apply] at hst ⊢
    rw [hst, add_smul, ht, ht', holomorphicSectionSheaf.add_apply]
  map_smul' c t := divisorSections_ext_nhdsNE fun x ↦ by
    filter_upwards [divideSection_smul_eventuallyEq hs hD (c • t) x,
      divideSection_smul_eventuallyEq hs hD t x, eventually_apply_ne_zero hs hD x]
      with y hct ht hne
    refine smul_left_injective ℂ hne ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] at hct ⊢
    rw [hct, mul_smul, ht, holomorphicSectionSheaf.smul_apply]
  left_inv t := holomorphicSections_ext_nhdsNE fun x hx ↦ by
    filter_upwards [multiplyValue_extend_eventuallyEq hs (divideSection hs hD t) hx,
      toDivisorSection_sectionRatio_smul_eventuallyEq hs hD t hx,
      nhdsWithin_le_nhds (U.isOpen.mem_nhds hx)] with y h₁ h₂ hyU
    rw [extendSectionByZero_of_mem _ hyU, multiplySection_apply]
    refine h₁.trans (Eq.trans ?_ h₂)
    congr 1
    exact Subtype.val_injective.extend_apply (divideSection hs hD t).val 0 ⟨y, hyU⟩
  right_inv f := divisorSections_ext_nhdsNE fun x ↦ by
    filter_upwards [divideSection_smul_eventuallyEq hs hD (multiplySection hs hD f) x,
      multiplySection_eventuallyEq hs hD f x, eventually_apply_ne_zero hs hD x]
      with y h₁ h₂ hne
    exact smul_left_injective ℂ hne (h₁.trans h₂)

/-- Off a closed discrete set, `holomorphicSectionsEquivDivisorSections` is the quotient by `s`:
`(t / s) s = t`. -/
theorem holomorphicSectionsEquivDivisorSections_smul
    (t : (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U)) :
    ∀ᶠ y in codiscrete U, (holomorphicSectionsEquivDivisorSections hs hD U t).val y • s y = t y :=
  eventually_codiscrete_iff_forall_eventually_nhdsNE.2 (divideSection_smul_eventuallyEq hs hD t)

/-- Off a closed discrete set, the inverse of `holomorphicSectionsEquivDivisorSections` is
multiplication by `s`. -/
theorem holomorphicSectionsEquivDivisorSections_symm_apply (f : divisorSections D U) :
    ∀ᶠ y in codiscrete U, (holomorphicSectionsEquivDivisorSections hs hD U).symm f y =
      f.val y • s y :=
  eventually_codiscrete_iff_forall_eventually_nhdsNE.2 (multiplySection_eventuallyEq hs hD f)

/-- `holomorphicSectionsEquivDivisorSections` commutes with restriction to a smaller open set. -/
private theorem holomorphicSectionsEquivDivisorSections_restrict {W : Opens X} (i : W ⟶ U)
    (t : (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U)) :
    (holomorphicSectionsEquivDivisorSections hs hD W
        ((holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.map i.op t)).val =
      (holomorphicSectionsEquivDivisorSections hs hD U t).val ∘ Opens.inclusion i.le := by
  funext y
  refine toDivisorSection_congr_nhdsNE ?_
  filter_upwards [nhdsWithin_le_nhds (W.isOpen.mem_nhds y.property)] with z hz
  have hres : extendSectionByZero ⇑((holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.map i.op t) z =
      extendSectionByZero ⇑t z := by
    rw [extendSectionByZero_of_mem _ hz, extendSectionByZero_of_mem _ (i.le hz), map_apply]
  rw [sectionRatio, sectionRatio, hres]

end Sections

/-! ### The sheaf isomorphism -/

section Sheaf

variable [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] {s : ∀ x, L x} {D : WeilDivisor X}

/-- The component of `holomorphicSectionSheafIsoDivisorSheaf` on the sections over `U`. -/
private def holomorphicSectionSheafIsoDivisorSheafComponent
    (hs : ∀ x, MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x)
    (hD : ∀ x, meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x = D x)
    (U : Opens X) :
    (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U) ≅ (divisorSheaf D).obj.obj (op U) :=
  ((holomorphicSectionsEquivDivisorSections hs hD U).trans
    (divisorSheafSectionsEquiv D U).symm).toModuleIso

/-- **`𝒪(L) ≅ 𝒪_D` by division by a meromorphic section.** Let `s` be a section of a holomorphic
line bundle `L` whose coordinate in the trivialization at each point `x` is meromorphic at `x`,
of order `D x`. Then `t ↦ t / s` is an isomorphism from the sheaf of holomorphic sections of `L`
to the sheaf `𝒪_D` of meromorphic functions with divisor at least `-D`, with inverse
`f ↦ f s`. -/
def holomorphicSectionSheafIsoDivisorSheaf (s : ∀ x, L x)
    (hs : ∀ x, MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x)
    (hD : ∀ x, meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x = D x) :
    holomorphicSectionSheaf 𝓘(ℂ) ℂ L ≅ divisorSheaf D :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <|
    NatIso.ofComponents (fun U ↦ holomorphicSectionSheafIsoDivisorSheafComponent hs hD U.unop)
      fun {U W} i ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        apply (divisorSheafSectionsEquiv D W.unop).injective
        apply Subtype.ext
        -- Restate both composites with the restriction maps `F.obj.map i.unop.op` of the two
        -- sheaves, for which the section lemmas are stated.
        change (divisorSheafSectionsEquiv D W.unop ((divisorSheafSectionsEquiv D W.unop).symm
            (holomorphicSectionsEquivDivisorSections hs hD W.unop
              ((holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.map i.unop.op t)))).val =
          (divisorSheafSectionsEquiv D W.unop ((divisorSheaf D).obj.map i.unop.op
            ((divisorSheafSectionsEquiv D U.unop).symm
              (holomorphicSectionsEquivDivisorSections hs hD U.unop t)))).val
        rw [LinearEquiv.apply_symm_apply, divisorSheafSectionsEquiv_map,
          LinearEquiv.apply_symm_apply]
        exact holomorphicSectionsEquivDivisorSections_restrict hs hD i.unop t

variable (hs : ∀ x, MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x)
  (hD : ∀ x, meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x = D x)

/-- On sections, `holomorphicSectionSheafIsoDivisorSheaf` is
`holomorphicSectionsEquivDivisorSections`. -/
theorem holomorphicSectionSheafIsoDivisorSheaf_hom_app (U : Opens X)
    (t : (holomorphicSectionSheaf 𝓘(ℂ) ℂ L).obj.obj (op U)) :
    divisorSheafSectionsEquiv D U
        ((holomorphicSectionSheafIsoDivisorSheaf s hs hD).hom.hom.app (op U) t) =
      holomorphicSectionsEquivDivisorSections hs hD U t :=
  (divisorSheafSectionsEquiv D U).apply_symm_apply _

/-- On sections, the inverse of `holomorphicSectionSheafIsoDivisorSheaf` is the inverse of
`holomorphicSectionsEquivDivisorSections`. -/
theorem holomorphicSectionSheafIsoDivisorSheaf_inv_app (U : Opens X)
    (f : (divisorSheaf D).obj.obj (op U)) :
    (holomorphicSectionSheafIsoDivisorSheaf s hs hD).inv.hom.app (op U) f =
      (holomorphicSectionsEquivDivisorSections hs hD U).symm (divisorSheafSectionsEquiv D U f) := by
  simp [holomorphicSectionSheafIsoDivisorSheaf, holomorphicSectionSheafIsoDivisorSheafComponent]

end Sheaf

end TauCeti.RiemannSurface
