/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy

/-!
# Parallel sections of the adjoint bundle are determined by one value

Let `P → B` be a smooth principal `G`-bundle with connection form `A`. A section of the adjoint
bundle is a tensorial zero-form, an equivariant map `ξ : P → 𝔤`, `ξ(x · g) = Ad(g⁻¹) ξ(x)`, and it
is parallel when `d_A ξ = dξ + [A, ξ] = 0`. The parallel sections form the space
`H⁰_A(ad P) = ker (d_A : Ω⁰(B; ad P) → Ω¹(B; ad P))`, the Lie algebra of the stabilizer of `A` in
the gauge group. This file shows that evaluation at a point of `P` embeds `H⁰_A(ad P)` into the
subspace of `𝔤` fixed by the holonomy of `A` at that point, over a preconnected base. It is the
infinitesimal counterpart of the embedding of the stabilizer of `A` into `G` in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation`.

**Horizontally constant sections.** On a horizontal vector `v`, one with `A(v) = 0`, the bracket
term of `d_A ξ (v) = dξ(v) + [A(v), ξ]` vanishes, so a parallel section has `dξ(v) = 0`
(`TauCeti.PrincipalBundle.mfderiv_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero`). Conversely, for
a connection form `A` and a tensorial `ξ`, `d_A ξ` is tensorial and vanishes on vertical vectors,
so a section whose derivative kills the horizontal vectors at a point is parallel there
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCovariantDeriv_val_eq_zero_of_mfderiv_eq_zero`),
and a section whose derivative kills all horizontal vectors is parallel
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCovariantDeriv_eq_zero_iff`). Hence a parallel
section is constant along horizontal curves
(`TauCeti.PrincipalBundle.apply_eq_of_gaugeCovariantDeriv_eq_zero_of_isHorizontalMap`), and in
particular invariant under parallel transport
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_of_gaugeCovariantDeriv_eq_zero`).

**Holonomy.** Transport around a loop based at `γ s` takes `p` to `p · hol_p(γ)`, so
`ξ(p) = ξ(p · hol_p(γ)) = Ad(hol_p(γ)⁻¹) ξ(p)`: the value of a parallel section at `p` is fixed by
the adjoint action of every holonomy based at `p`
(`IsConnectionForm.adjointContinuousLinearMap_holonomy_apply_of_gaugeCovariantDeriv_eq_zero`, in
the namespace `TauCeti.PrincipalBundle`).

**Evaluation.** Over a preconnected base every point `y` of `P` is a right translate `z · g` of the
parallel transport `z` of a fixed point `x₀` along a smooth path
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_op_smul_horizontalLift_eq`), so a parallel
section satisfies `ξ(y) = Ad(g⁻¹) ξ(x₀)`. A parallel section vanishing at `x₀` therefore vanishes
(`IsConnectionForm.eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_eq_zero`, in the same
namespace), and evaluation at `x₀`, a linear map `H⁰_A(ad P) → 𝔤`
(`TauCeti.PrincipalBundle.evalKerAdCovariantDeriv`), is injective
(`TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_injective`). So `H⁰_A(ad P)` is
finite-dimensional, of dimension at most `dim 𝔤`
(`TauCeti.PrincipalBundle.IsConnectionForm.finrank_ker_adCovariantDeriv_le`). No flatness of `A`,
no compactness of `G` or of the base, and no hypothesis on the dimension of the base is used; the
Lie algebra `𝔤` is finite-dimensional.

## Main definitions

* `TauCeti.PrincipalBundle.evalKerAdCovariantDeriv hβ hA x₀`: evaluation of the parallel sections
  of the adjoint bundle at a point `x₀` of the total space, a linear map `H⁰_A(ad P) → 𝔤`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCovariantDeriv_val_eq_zero_of_mfderiv_eq_zero`:
  `d_A ξ` vanishes at a point where the derivative of `ξ` vanishes on horizontal vectors.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCovariantDeriv_eq_zero_iff`: a section of the
  adjoint bundle is parallel exactly when its derivative vanishes on horizontal vectors.
* `TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_of_gaugeCovariantDeriv_eq_zero`:
  parallel sections are invariant under parallel transport.
* `IsConnectionForm.adjointContinuousLinearMap_holonomy_apply_of_gaugeCovariantDeriv_eq_zero`, in
  the namespace `TauCeti.PrincipalBundle`: the value of a parallel section at `p` is fixed by every
  holonomy based at `p`.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_eq_zero`
  and `TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_injective`: over a
  preconnected base, a parallel section is determined by its value at one point.
* `TauCeti.PrincipalBundle.IsConnectionForm.finrank_ker_adCovariantDeriv_le`: over a preconnected
  base, `dim H⁰_A(ad P) ≤ dim 𝔤`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 and §2 (the Lie algebra
  `H⁰_A(ad P)` of the stabilizer and the based gauge group).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (parallel sections of the adjoint bundle
  and the holonomy).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §§3–4 (parallel displacement of fibres and the holonomy group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}

/-! ### Horizontally constant sections -/

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- On a horizontal vector `v`, `A(v) = 0`, the covariant derivative `d_A ξ = dξ + [A, ξ]` is the
derivative of `ξ`. -/
theorem gaugeCovariantDeriv_val_eq_mfderiv_of_mem_horizontalDistribution
    {x : ManifoldTotalSpace G P} {v : TangentSpace (IB.prod IG) x}
    (hv : v ∈ horizontalDistribution A x) :
    (gaugeCovariantDeriv β A ξ).val x ![v] =
      mfderiv (IB.prod IG) 𝓘(ℝ, EG) (fun y ↦ ξ.val y 0) x v := by
  -- The bracket term vanishes as `A(v) = 0`.
  rw [gaugeCovariantDeriv_val, mem_horizontalDistribution.mp hv, ContinuousLinearMap.map_zero₂,
    add_zero]
  -- On a zero-form, `dξ(v)` is the derivative of `ξ` along `v`.
  rw [← mextDerivₗ_apply (I := IB.prod IG) 0 ξ, mextDerivₗ_zero_apply]
  rfl

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **A parallel section has zero derivative on horizontal vectors**: if `d_A ξ = 0`, then
`dξ(v) = d_A ξ (v) - [A(v), ξ] = 0` on a vector `v` with `A(v) = 0`. -/
theorem mfderiv_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero (hd : gaugeCovariantDeriv β A ξ = 0)
    {x : ManifoldTotalSpace G P} {v : TangentSpace (IB.prod IG) x}
    (hv : v ∈ horizontalDistribution A x) :
    mfderiv (IB.prod IG) 𝓘(ℝ, EG) (fun y ↦ ξ.val y 0) x v = 0 := by
  rw [← gaugeCovariantDeriv_val_eq_mfderiv_of_mem_horizontalDistribution hv, hd]
  exact SmoothBundleForm.val_zero_apply x ![v]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **A parallel section is constant along horizontal curves**: if `c : N → P` is a differentiable
map from a preconnected real manifold all of whose tangent vectors are horizontal for `A`, then
`ξ ∘ c` is constant. -/
theorem apply_eq_of_gaugeCovariantDeriv_eq_zero_of_isHorizontalMap
    (hd : gaugeCovariantDeriv β A ξ = 0)
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J 1 N] [PreconnectedSpace N]
    {c : N → ManifoldTotalSpace G P} (hc : MDifferentiable J (IB.prod IG) c)
    (hch : IsHorizontalMap J (horizontalDistribution A) c) (y y' : N) :
    ξ.val (c y) 0 = ξ.val (c y') 0 :=
  hch.apply_eq_of_mfderiv_apply_eq_zero hc (ξ.contMDiff_apply_zero.mdifferentiable (by simp))
    (fun _ _ ↦ mfderiv_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero hd) y y'

namespace IsConnectionForm

variable [FiniteDimensional ℝ EG] [IG.Boundaryless]

/-- **A section of `ad P` is parallel at a point where it is horizontally constant**: if the
derivative of a tensorial zero-form `ξ` at `x` vanishes on every horizontal vector, then `d_A ξ`
vanishes at `x`. The one-form `d_A ξ` is tensorial, so it vanishes on the vertical part
`A(v)♯` of a tangent vector `v`, and on its horizontal part `v - A(v)♯` it is `dξ`. -/
theorem gaugeCovariantDeriv_val_eq_zero_of_mfderiv_eq_zero
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hξ : IsAdTensorialForm ξ)
    {x : ManifoldTotalSpace G P}
    (h : ∀ w ∈ horizontalDistribution A x,
      mfderiv (IB.prod IG) 𝓘(ℝ, EG) (fun y ↦ ξ.val y 0) x w = 0) :
    (gaugeCovariantDeriv β A ξ).val x = 0 := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := by
    ext i
    fin_cases i
    rfl
  rw [hv]
  set w := v 0
  set ζ : GroupLieAlgebra IG G := A.val x ![w]
  have hhor : w - rightFundamentalVectorField (IB.prod IG) ζ x ∈ horizontalDistribution A x :=
    mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x w)
  have hvert := (isAdTensorialForm_one_iff.1 (hA.isAdTensorialForm_gaugeCovariantDeriv hβ hξ)).1 x ζ
  have hh := (gaugeCovariantDeriv_val_eq_mfderiv_of_mem_horizontalDistribution (β := β)
    hhor).trans (h _ hhor)
  rw [ContinuousAlternatingMap.map_vecCons_sub, hvert, sub_zero] at hh
  exact hh.trans rfl

/-- **The parallel sections of the adjoint bundle are the horizontally constant ones**: for a
connection form `A`, a tensorial zero-form `ξ` has `d_A ξ = 0` exactly when its derivative vanishes
on every horizontal vector. The one-form `d_A ξ` is tensorial, so it vanishes on vertical vectors,
and on horizontal vectors it is `dξ`. -/
theorem gaugeCovariantDeriv_eq_zero_iff (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hξ : IsAdTensorialForm ξ) :
    gaugeCovariantDeriv β A ξ = 0 ↔ ∀ (x : ManifoldTotalSpace G P),
      ∀ v ∈ horizontalDistribution A x,
        mfderiv (IB.prod IG) 𝓘(ℝ, EG) (fun y ↦ ξ.val y 0) x v = 0 :=
  ⟨fun hd _ _ hv ↦ mfderiv_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero hd hv, fun h ↦
    Subtype.ext (funext fun x ↦ gaugeCovariantDeriv_val_eq_zero_of_mfderiv_eq_zero hβ hA hξ (h x))⟩

end IsConnectionForm

/-! ### Invariance under parallel transport and holonomy -/

variable [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G]

namespace IsConnectionForm

/-- **A parallel section of the adjoint bundle is invariant under parallel transport**: its value
at the horizontal lift through `p₀` of a `C²` path is its value at `p₀`. -/
theorem apply_horizontalLift_of_gaugeCovariantDeriv_eq_zero (hA : IsConnectionForm A)
    (hd : gaugeCovariantDeriv β A ξ = 0) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s : ℝ}
    {p₀ : ManifoldTotalSpace G P} (hp₀ : proj G P p₀ = γ s) (t : ℝ) :
    ξ.val (horizontalLift A γ s p₀ t) 0 = ξ.val p₀ 0 :=
  hA.apply_horizontalLift_of_mfderiv_apply_eq_zero (IM := 𝓘(ℝ, EG))
    (f := fun y ↦ ξ.val y 0) (ξ.contMDiff_apply_zero.mdifferentiable (by simp))
    (fun _ _ ↦ mfderiv_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero hd) hγ hp₀ t

/-- **The value of a parallel section is fixed by the holonomy**: for a parallel section `ξ` of
the adjoint bundle, a `C²` loop `γ` with `γ t = γ s` and a point `p` over `γ s`,
`Ad(hol_p(γ)) ξ(p) = ξ(p)`. Transport around the loop takes `p` to `p · hol_p(γ)`, where `ξ` takes
the value `Ad(hol_p(γ)⁻¹) ξ(p)`. -/
theorem adjointContinuousLinearMap_holonomy_apply_of_gaugeCovariantDeriv_eq_zero
    (hA : IsConnectionForm A) (hξ : IsAdTensorialForm ξ) (hd : gaugeCovariantDeriv β A ξ = 0)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s t : ℝ} {p : ManifoldTotalSpace G P}
    (hp : proj G P p = γ s) (hts : γ t = γ s) :
    Lie.adjointContinuousLinearMap (I := IG) (holonomy A γ s t p)
      (ξ.val p 0 : GroupLieAlgebra IG G) = ξ.val p 0 := by
  have h := hA.apply_horizontalLift_of_gaugeCovariantDeriv_eq_zero hd hγ hp t
  rw [hA.horizontalLift_eq_op_holonomy_smul hγ hp hts, hξ.apply_op_smul_zero] at h
  conv_lhs => rw [← h]
  exact Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv _ _

/-- **A parallel section vanishing at one point vanishes.** Over a preconnected base, a parallel
section `ξ` of the adjoint bundle with `ξ(x₀) = 0` at one point `x₀` of the total space is zero:
every point is `z · g` for a parallel transport `z` of `x₀`, where `ξ` takes the value
`Ad(g⁻¹) ξ(x₀)`. -/
theorem eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_eq_zero [PreconnectedSpace B]
    (hA : IsConnectionForm A) (hξ : IsAdTensorialForm ξ) (hd : gaugeCovariantDeriv β A ξ = 0)
    {x₀ : ManifoldTotalSpace G P} (h : ξ.val x₀ 0 = 0) : ξ = 0 := by
  refine Subtype.ext (funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [Subsingleton.elim v 0]
  -- Transport `x₀` along a smooth path to the fibre of `y`, and compare in that fibre.
  obtain ⟨γ, hγ, hp₀, g, hg⟩ := hA.exists_op_smul_horizontalLift_eq x₀ y
  rw [← hg, hξ.apply_op_smul_zero, hA.apply_horizontalLift_of_gaugeCovariantDeriv_eq_zero hd hγ hp₀,
    h]
  exact map_zero _

/-- **A parallel section is determined by its value at one point**, over a preconnected base. -/
theorem eq_of_gaugeCovariantDeriv_eq_zero_of_apply_eq [PreconnectedSpace B]
    (hA : IsConnectionForm A) {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hξ : IsAdTensorialForm ξ) (hη : IsAdTensorialForm η) (hdξ : gaugeCovariantDeriv β A ξ = 0)
    (hdη : gaugeCovariantDeriv β A η = 0) {x₀ : ManifoldTotalSpace G P}
    (h : ξ.val x₀ 0 = η.val x₀ 0) : ξ = η :=
  sub_eq_zero.mp (hA.eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_eq_zero (hξ.sub hη)
    (by rw [map_sub, hdξ, hdη, sub_zero]) (x₀ := x₀)
    (by rw [Submodule.coe_sub, Pi.sub_apply, _root_.sub_apply, h, sub_self]))

end IsConnectionForm

/-! ### Evaluation of `H⁰_A(ad P)` at a point -/

section Evaluation

omit [CompleteSpace EG] [BoundarylessManifold IG G]

variable [FiniteDimensional ℝ EG] [IG.Boundaryless]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

omit [T2Space G] in
/-- **Evaluation of the parallel sections of the adjoint bundle at a point** `x₀` of the total
space, a linear map `H⁰_A(ad P) → 𝔤`. Over a preconnected base it is injective
(`TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_injective`) and its values are
fixed by the holonomy based at `x₀`
(`IsConnectionForm.adjointContinuousLinearMap_holonomy_evalKerAdCovariantDeriv`, in the same
namespace). -/
def evalKerAdCovariantDeriv (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    LinearMap.ker (adCovariantDeriv hβ hA) →ₗ[ℝ] GroupLieAlgebra IG G where
  toFun ξ :=
    ((ξ : adTensorialForms G P IB IG 0) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val
      x₀ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [T2Space G] in
/-- Evaluation of `H⁰_A(ad P)` at `x₀` is the value of the section at `x₀`. -/
@[simp]
theorem evalKerAdCovariantDeriv_apply (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    evalKerAdCovariantDeriv hβ hA x₀ ξ =
      ((ξ : adTensorialForms G P IB IG 0) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0 :=
  (rfl)

namespace IsConnectionForm

variable {hβ} in
/-- **Evaluation of `H⁰_A(ad P)` lands in the holonomy invariants**: the value at `x₀` of a
parallel section of the adjoint bundle is fixed by the adjoint action of every holonomy based at
`x₀`. -/
theorem adjointContinuousLinearMap_holonomy_evalKerAdCovariantDeriv (hA : IsConnectionForm A)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s t : ℝ} {x₀ : ManifoldTotalSpace G P}
    (hx₀ : proj G P x₀ = γ s) (hts : γ t = γ s) (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    Lie.adjointContinuousLinearMap (I := IG) (holonomy A γ s t x₀)
      (evalKerAdCovariantDeriv hβ hA x₀ ξ) = evalKerAdCovariantDeriv hβ hA x₀ ξ :=
  hA.adjointContinuousLinearMap_holonomy_apply_of_gaugeCovariantDeriv_eq_zero
    (mem_adTensorialForms.mp (ξ : adTensorialForms G P IB IG 0).property)
    ((mem_ker_adCovariantDeriv_iff hβ hA).mp ξ.property) hγ hx₀ hts

/-- **Evaluation at a point is injective on `H⁰_A(ad P)`**, over a preconnected base: a parallel
section of the adjoint bundle is determined by its value at one point of the total space. -/
theorem evalKerAdCovariantDeriv_injective [PreconnectedSpace B] (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) : Injective (evalKerAdCovariantDeriv hβ hA x₀) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  exact Subtype.ext (Subtype.ext (hA.eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_eq_zero
    (mem_adTensorialForms.mp (ξ : adTensorialForms G P IB IG 0).property)
    ((mem_ker_adCovariantDeriv_iff hβ hA).mp ξ.property) hξ))

omit [T2Space G] in
/-- Over an empty base the total space is empty, so `H⁰_A(ad P)` has only the zero section. -/
private theorem subsingleton_ker_adCovariantDeriv [IsEmpty B] (hA : IsConnectionForm A) :
    Subsingleton (LinearMap.ker (adCovariantDeriv hβ hA)) :=
  ⟨fun _ _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (funext fun x ↦ isEmptyElim (proj G P x))))⟩

/-- **`H⁰_A(ad P)` is finite-dimensional** over a preconnected base, since it embeds in the Lie
algebra by evaluation at a point. -/
theorem finiteDimensional_ker_adCovariantDeriv [PreconnectedSpace B] (hA : IsConnectionForm A) :
    FiniteDimensional ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
  · have := subsingleton_ker_adCovariantDeriv hβ hA
    exact Module.Finite.of_finite
  · exact Module.Finite.of_injective _
      (hA.evalKerAdCovariantDeriv_injective hβ (preferredSection G P b b))

/-- **`dim H⁰_A(ad P) ≤ dim 𝔤`** over a preconnected base, since `H⁰_A(ad P)` embeds in the Lie
algebra by evaluation at a point. -/
theorem finrank_ker_adCovariantDeriv_le [PreconnectedSpace B] (hA : IsConnectionForm A) :
    Module.finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) ≤ Module.finrank ℝ EG := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
  · have := subsingleton_ker_adCovariantDeriv hβ hA
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  · exact LinearMap.finrank_le_finrank_of_injective
      (hA.evalKerAdCovariantDeriv_injective hβ (preferredSection G P b b))

end IsConnectionForm

end Evaluation

end TauCeti.PrincipalBundle
