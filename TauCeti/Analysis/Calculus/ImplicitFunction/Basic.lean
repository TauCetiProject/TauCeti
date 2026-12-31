/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Smoothness of the complemented-kernel implicit function theorem

Let `f : E → F` be a map between Banach spaces which is strictly differentiable at `a` with
surjective derivative `f'` whose kernel is complemented. Mathlib's
`HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented` straightens `f` near `a`: it is
the homeomorphism `x ↦ (f x, P (x - a))` onto a neighbourhood of `(f a, 0)` in `F × ker f'`, where
`P` is the continuous projection onto `ker f'` chosen by the complementation hypothesis, and its
inverse restricted to the slice `{f a} × ker f'` is the implicit function of `f`.

Mathlib records the strict differentiability of that homeomorphism and of its inverse. This file
adds the `C^n` statements, obtained from Mathlib's smooth inverse theorem for an
`OpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm`, and the value of the inverse
homeomorphism at `(f a, 0)`.

Smoothness of the inverse at a point of the target needs the derivative of the coordinate map to
be invertible there. At the base point that is the hypothesis of the theorem; away from it, it is
supplied by `TauCeti.Analysis.Calculus.InverseFunctionTheorem`, on the open neighbourhood
`HasStrictFDerivAt.implicitCoordSource` of the base point that the inverse function theorem itself
produced. So the implicit function is `C^n` on a whole neighbourhood of the origin of the slice,
not only at the origin: enough to compare two implicit-function charts smoothly, which is what a
manifold structure on a level set asks for.

Mathlib's `ImplicitFunctionData.contDiffAt_implicitFunction` is a `C^n` implicit function theorem
for the same data. It does not cover the complemented-kernel results below: it is stated over
`[RCLike 𝕜]` and assumes `n ≠ 0`,
whereas the results below hold over an arbitrary `[NontriviallyNormedField K]` — the generality in
which the underlying homeomorphism, and its consumer `TauCeti.levelSetChart`, are stated — and for
every `n : ℕ∞ω`. For product domains over `RCLike` scalars, this file strengthens Mathlib's
pointwise conclusion to smoothness on one open neighbourhood.

The implicit-function chart `Φ x = (f x, P (x - a))` also shows that a function `g` is locally a
function of `f` as soon as its derivative vanishes on the kernel of the derivative of `f`. Read
through `Φ`, such a `g` has zero derivative along each slice `{y} × ker f'`, so it is constant on
the convex pieces of those slices. Near `a` it is therefore `h ∘ f` with `h y = g (Φ⁻¹ (y, 0))`,
and `h` is as smooth as `f` and `g`.

## Main results

* `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`: a `C^n` equation on an open set with
  invertible partial derivative has an implicit function which is `C^n` on one open neighbourhood.
* `ContDiffOn.exists_isOpen_contDiffOn_implicitParameter`: the case of a scalar unknown, solving
  `ℓ (H (λ, u)) = 0` for `λ` when `ℓ` is one on the derivative of `H` in the `λ` direction.
* `ContDiffAt.exists_contDiffAt_zero_continuation`: a zero of `f (p₀, ·)` with invertible
  derivative continues to a family of zeros of `f (p, ·)`, `C^n` at `p₀` and locally unique.
* `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_symm_self`: the inverse
  homeomorphism sends `(f a, 0)` back to the base point `a`.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented`: the
  complemented-kernel implicit-function homeomorphism is as smooth as the equation, at every point
  where the equation is.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm`: so is its
  inverse, at the image `(f a, 0)` of the base point.
* `HasStrictFDerivAt.eventually_implicitFunctionOfComplemented_eq`: near `0`, Mathlib's two
  spellings of the implicit function agree.
* `ContinuousLinearMap.implicitCoordEquiv`: the derivative `x ↦ (f' x, P x)` of the coordinate
  map, as a continuous linear equivalence; its inverse is the inclusion on `{0} × ker f'`
  (`ContinuousLinearMap.implicitCoordEquiv_symm_apply_zero_mk`).
* `ContinuousLinearMap.exists_isInvertible_prod_ker_of_surjective`: over `ℝ` or `ℂ`, for an onto
  operator `f` with finite-dimensional kernel there is a continuous linear map `q` to its kernel
  making the pair `(f, q)` invertible.
* `ContinuousLinearMap.linearCoord`: for a surjective linear map `A` between finite-dimensional
  real spaces, the coordinates `x ↦ (A x, P x)` with `P` a projection onto `ker A`
  (`ContinuousLinearMap.linearCoord_apply_fst`, `ContinuousLinearMap.linearCoord_coe`),
  and the linear section `ContinuousLinearMap.linearSection` of `A`, `y ↦ L⁻¹ (y, 0)`
  (`ContinuousLinearMap.apply_linearSection`, `ContinuousLinearMap.linearCoord_linearSection`).
  Every `x` is `s (A x) + P x` (`ContinuousLinearMap.linearSection_add_linearCoord_snd`).
* `HasStrictFDerivAt.implicitCoordSource`: an open neighbourhood of the base point on which the
  derivative of the coordinate map stays invertible.
* `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_congr` and
  `HasStrictFDerivAt.implicitCoordSource_congr`: both constructions depend only on the equation
  and the base point.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem`: the
  inverse homeomorphism is `C^n` at every point of the target coming from that neighbourhood.
* `HasStrictFDerivAt.surjective_of_mem_implicitCoordSource`: the derivative of the equation stays
  surjective on that neighbourhood.
* `HasStrictFDerivAt.exists_isSliceChart_preimage_zero`: near a point where a `C^n` map has
  surjective derivative with complemented kernel, a `C^n` ambient chart flattens its zero set onto
  that kernel.
* `HasFDerivAt.exists_isSliceChart_ker_of_eventually`: the same for a set which agrees with the zero
  set near the point, with a chart whose source lies in any given neighbourhood.
* `ContDiffAt.exists_eventuallyEq_comp_of_ker_fderiv_le`: near such a point, a `C^n` function
  whose derivative vanishes on the kernel of the derivative of `f` is `h ∘ f` for a function `h`
  which is `C^n` at `f a`.
* `ContDiffOn.exists_openPartialHomeomorph_eqOn_fderiv_comp`: the local normal form of a
  submersion. Near such a point a `C^n` map is its derivative composed with a `C^n` diffeomorphism
  `Θ x = L⁻¹ (f x, P (x - a))`, where `L = ContinuousLinearMap.implicitCoordEquiv`, so in suitable
  source coordinates a submersion is a surjective linear map.
* `ContDiffOn.exists_straightening_of_surjective_fderiv`: in finite dimensions, a `C¹` map with
  surjective derivative at `x₀` is `Dθ(x₀) ∘ Ψ` for a `C¹` map `Ψ` whose derivative is invertible
  near `x₀`.
* `ContDiffOn.exists_openPartialHomeomorph_apply_eq_of_linearIndependent`: in finite dimensions,
  a `C^m` map to `ℝ^S`, `m ≥ 1`, whose derivative components are linearly independent has its
  components among the coordinates of a `C^m` chart with values in `ℝⁿ`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace ContDiffOn

variable {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A `C^n` equation on an open subset of a product whose derivative in the second variable is
invertible has an implicit function which is `C^n` on one open neighbourhood of the base parameter.

Mathlib proves smoothness at the base point. The local inverse used in that proof is smooth on its
whole open target, so restricting that target to the slice through the equation value gives a
single neighbourhood on which the implicit function is smooth. This distinction matters at
infinite regularity, where pointwise smoothness need not provide one neighbourhood valid for all
finite orders. -/
theorem exists_isOpen_contDiffOn_implicitFunction {u : E₁ × E₂} {f : E₁ × E₂ → F}
    {s : Set (E₁ × E₂)} {n : ℕ∞ω} (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s)
    (hu : u ∈ s) (hn : n ≠ 0)
    (hi : (fderiv 𝕜 f u ∘L ContinuousLinearMap.inr 𝕜 E₁ E₂).IsInvertible) :
    ∃ U : Set E₁, IsOpen U ∧ u.1 ∈ U ∧
      ContDiffOn 𝕜 n ((hf.contDiffAt (hs.mem_nhds hu)).implicitFunction hn hi) U := by
  let hfu : ContDiffAt 𝕜 n f u := hf.contDiffAt (hs.mem_nhds hu)
  let hstrict := hfu.hasStrictFDerivAt_fderiv hn
  let φ := hstrict.implicitFunctionDataOfProdDomain hi
  let e₀ := φ.hasStrictFDerivAt.toOpenPartialHomeomorph φ.prodFun
  let e := e₀.restrOpen s hs
  let U : Set E₁ := (fun x ↦ (f u, x)) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hue : u ∈ e.source := by
    -- Restricting `e₀` to `s` replaces its source by `e₀.source ∩ s`.
    change u ∈ e₀.source ∩ s
    refine ⟨?_, hu⟩
    simpa only [e₀, φ, HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using
      φ.hasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
  have huU : u.1 ∈ U := by
    -- Membership in `U` unfolds to membership of the corresponding slice point in `e.target`.
    change (f u, u.1) ∈ e.target
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen, e₀, φ,
      HasStrictFDerivAt.toOpenPartialHomeomorph_coe, ImplicitFunctionData.prodFun_apply,
      HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using e.map_source hue
  have hinv : ContDiffOn 𝕜 n e.symm e.target := by
    intro y hy
    have hxe : e.symm y ∈ e.source := e.map_target hy
    have hxe₀ : e.symm y ∈ e₀.source := hxe.1
    have hxS : e.symm y ∈ s := hxe.2
    have hy₀ : y ∈ e₀.target := by
      rw [← e.right_inv hy]
      exact e₀.map_source hxe₀
    have hprodAt : ContDiffAt 𝕜 n φ.prodFun (e₀.symm y) := by
      have hfAt : ContDiffAt 𝕜 n f (e₀.symm y) := by
        apply hf.contDiffAt (hs.mem_nhds ?_)
        simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hxS
      convert hfAt.prodMk contDiffAt_fst using 1
      funext x
      simp only [ImplicitFunctionData.prodFun_apply, φ,
        HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
        HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain]
    have hiAt : ContDiffAt 𝕜 n e₀.symm y :=
      φ.hasStrictFDerivAt.contDiffAt_toOpenPartialHomeomorph_symm hy₀ hprodAt
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hiAt.contDiffWithinAt
  refine ⟨U, hU, huU, ?_⟩
  have hcomp : ContDiffOn 𝕜 n (fun x ↦ (e.symm (f u, x)).2) U :=
    (hinv.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ hx).snd
  simpa only [hfu, hstrict, φ, e₀, e, U, ContDiffAt.implicitFunction_def,
    HasStrictFDerivAt.implicitFunctionOfProdDomain_def,
    ImplicitFunctionData.implicitFunction_def, Function.curry_apply,
    OpenPartialHomeomorph.coe_restrOpen_symm] using hcomp

/-- **Solving for a scalar parameter.** Let `H : 𝕜 × E → C` be `C^n` (`n ≠ 0`) on an open set
`O ∋ w₀`, with `H w₀ = 0` and derivative `A` at `w₀`, and `ℓ` a linear form with
`ℓ (A (1, 0)) = 1`. Then the implicit function theorem solves `ℓ (H (λ, u)) = 0` for `λ = Λ u`:
`Λ` is `C^n` on an open set `V ∋ w₀.2`, with graph in `O` and derivative `u ↦ -ℓ (A (0, u))` at
`w₀.2`, and near `w₀` every solution lies on its graph. -/
theorem exists_isOpen_contDiffOn_implicitParameter {E C : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup C] [NormedSpace 𝕜 C]
    {H : 𝕜 × E → C} {O : Set (𝕜 × E)} {n : ℕ∞ω} (hH : ContDiffOn 𝕜 n H O) (hO : IsOpen O)
    {w₀ : 𝕜 × E} (hw₀ : w₀ ∈ O) (hn : n ≠ 0) {A : 𝕜 × E →L[𝕜] C} (hA : HasFDerivAt H A w₀)
    (hH₀ : H w₀ = 0) (ℓ : C →L[𝕜] 𝕜) (hℓ : ℓ (A (1, 0)) = 1) :
    ∃ (Λ : E → 𝕜) (V : Set E), IsOpen V ∧ w₀.2 ∈ V ∧ ContDiffOn 𝕜 n Λ V ∧ Λ w₀.2 = w₀.1 ∧
      HasFDerivAt Λ (-(ℓ ∘L A ∘L .inr 𝕜 𝕜 E)) w₀.2 ∧
      (∀ x ∈ V, (Λ x, x) ∈ O ∧ ℓ (H (Λ x, x)) = 0) ∧
      ∀ᶠ w in 𝓝 w₀, ℓ (H w) = 0 → w.1 = Λ w.2 := by
  -- Solve `f (x, s) = ℓ (H (s, x)) = 0` for `s`, whose partial derivative is `ℓ (A (1, 0)) = 1`.
  set f : E × 𝕜 → 𝕜 := fun p ↦ ℓ (H (p.2, p.1))
  set u : E × 𝕜 := (w₀.2, w₀.1)
  set σ : E × 𝕜 →L[𝕜] 𝕜 × E := (ContinuousLinearMap.snd 𝕜 E 𝕜).prod (ContinuousLinearMap.fst 𝕜 E 𝕜)
  have hOs : IsOpen (σ ⁻¹' O) := hO.preimage σ.continuous
  have hu : u ∈ σ ⁻¹' O := by simpa [σ, u] using hw₀
  have hf : ContDiffOn 𝕜 n f (σ ⁻¹' O) :=
    ℓ.contDiff.comp_contDiffOn (hH.comp σ.contDiff.contDiffOn fun _ hp ↦ hp)
  have hfd : HasFDerivAt f (ℓ ∘L A ∘L σ) u := ℓ.hasFDerivAt.comp u (hA.comp u σ.hasFDerivAt)
  have hinr : fderiv 𝕜 f u ∘L ContinuousLinearMap.inr 𝕜 E 𝕜 = ContinuousLinearMap.id 𝕜 𝕜 := by
    rw [hfd.fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    simpa [σ] using hℓ
  have hinl : fderiv 𝕜 f u ∘L ContinuousLinearMap.inl 𝕜 E 𝕜 = ℓ ∘L A ∘L .inr 𝕜 𝕜 E := by
    rw [hfd.fderiv]
    ext v
    simp [σ]
  have hi : (fderiv 𝕜 f u ∘L ContinuousLinearMap.inr 𝕜 E 𝕜).IsInvertible :=
    hinr ▸ ⟨ContinuousLinearEquiv.refl 𝕜 𝕜, rfl⟩
  have hcd : ContDiffAt 𝕜 n f u := hf.contDiffAt (hOs.mem_nhds hu)
  obtain ⟨V₀, hV₀, huV₀, hΛV₀⟩ := hf.exists_isOpen_contDiffOn_implicitFunction hOs hu hn hi
  set Λ := hcd.implicitFunction hn hi
  have hΛu : Λ w₀.2 = w₀.1 := hcd.implicitFunction_apply_self hn hi
  have hfu : f u = 0 := by simp [f, u, hH₀]
  have hΛd : HasFDerivAt Λ (-(ℓ ∘L A ∘L .inr 𝕜 𝕜 E)) w₀.2 := by
    have h := (hcd.hasStrictFDerivAt_implicitFunction hn hi).hasFDerivAt
    rwa [hinr, hinl, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp] at h
  -- Near `w₀.2`, the graph of `Λ` stays in `O` and solves the equation.
  have hgraph : ∀ᶠ x in 𝓝 w₀.2, x ∈ V₀ ∧ (Λ x, x) ∈ O ∧ ℓ (H (Λ x, x)) = 0 := by
    have hc : ContinuousAt (fun x ↦ (Λ x, x)) w₀.2 :=
      ((hΛV₀.continuousOn.continuousAt (hV₀.mem_nhds huV₀))).prodMk continuousAt_id
    filter_upwards [hV₀.mem_nhds huV₀, hc.preimage_mem_nhds (by rw [hΛu]; exact hO.mem_nhds hw₀),
      hcd.eventually_apply_implicitFunction hn hi] with x hx hxO hx0
    exact ⟨hx, hxO, hx0.trans hfu⟩
  obtain ⟨V, hVsub, hV, hw₀V⟩ := mem_nhds_iff.1 hgraph
  refine ⟨Λ, V, hV, hw₀V, hΛV₀.mono fun x hx ↦ (hVsub hx).1, hΛu, hΛd,
    fun x hx ↦ (hVsub hx).2, ?_⟩
  -- The zero set of `f` near `u` is the graph of `Λ`.
  have hiff := hcd.eventually_apply_eq_iff_implicitFunction hn hi
  rw [hfu] at hiff
  filter_upwards [(continuous_swap.tendsto' w₀ u rfl).eventually hiff] with w hw hw0
  exact (hw.1 hw0).symm

end ContDiffOn

namespace ContDiffAt

variable {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Following a zero through a `C^n` family.** Let `f : E₁ × E₂ → F` be `C^n`, `n ≠ 0`, at
`(p₀, u₀)`, where `f (p₀, ·)` vanishes at `u₀` with invertible derivative `A`. Mathlib's implicit
function theorem gives zeros `x p` of `f (p, ·)` for `p` near `p₀`, with `x p₀ = u₀` and `x` of
class `C^n` at `p₀`; near `(p₀, u₀)` these are the only zeros of `f`. -/
theorem exists_contDiffAt_zero_continuation {f : E₁ × E₂ → F} {p₀ : E₁} {u₀ : E₂} {n : ℕ∞ω}
    {A : E₂ →L[𝕜] F} (hf : ContDiffAt 𝕜 n f (p₀, u₀)) (hn : n ≠ 0) (hf₀ : f (p₀, u₀) = 0)
    (hA : HasFDerivAt (fun u ↦ f (p₀, u)) A u₀) (hAinv : A.IsInvertible) :
    ∃ x : E₁ → E₂, x p₀ = u₀ ∧ ContDiffAt 𝕜 n x p₀ ∧ (∀ᶠ p in 𝓝 p₀, f (p, x p) = 0) ∧
      ∀ᶠ q in 𝓝 (p₀, u₀), f q = 0 → q.2 = x q.1 := by
  have hinr : fderiv 𝕜 f (p₀, u₀) ∘L .inr 𝕜 E₁ E₂ = A :=
    (((hf.differentiableAt hn).hasFDerivAt).comp u₀ (hasFDerivAt_prodMk_right p₀ u₀)).unique hA
  have hinv : (fderiv 𝕜 f (p₀, u₀) ∘L .inr 𝕜 E₁ E₂).IsInvertible := hinr ▸ hAinv
  exact ⟨_, hf.implicitFunction_apply_self hn hinv, hf.contDiffAt_implicitFunction hn hinv,
    (hf.eventually_apply_implicitFunction hn hinv).mono fun p hp ↦ hp.trans hf₀,
    (hf.eventually_apply_eq_iff_implicitFunction hn hinv).mono fun q hq h ↦
      (hq.1 (h.trans hf₀.symm)).symm⟩

end ContDiffAt

namespace ContinuousLinearMap

variable {K E F : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]

/-- The derivative at the base point of the implicit-function coordinate map
`x ↦ (f x, P (x - a))`, as a continuous linear equivalence `E ≃L[K] F × ker f'`: it is
`x ↦ (f' x, P x)`, where `P` is the projection onto `ker f'` chosen by the complementation
hypothesis. -/
noncomputable def implicitCoordEquiv (f' : E →L[K] F) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) : E ≃L[K] F × f'.ker :=
  f'.equivProdOfSurjectiveOfIsCompl (Classical.choose hker) hf'
    (LinearMap.range_eq_of_proj (Classical.choose_spec hker))
    (LinearMap.isCompl_of_proj (Classical.choose_spec hker))

@[simp]
theorem coe_implicitCoordEquiv (f' : E →L[K] F) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) :
    (f'.implicitCoordEquiv hf' hker : E →L[K] F × f'.ker) = f'.prod (Classical.choose hker) :=
  ContinuousLinearMap.ext fun x ↦ by
    simp [implicitCoordEquiv, ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply]

/-- The equivalence `ContinuousLinearMap.implicitCoordEquiv` sends `v` to `(f' v, P v)`. -/
@[simp]
theorem implicitCoordEquiv_apply (f' : E →L[K] F) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (v : E) :
    f'.implicitCoordEquiv hf' hker v = (f' v, Classical.choose hker v) := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_implicitCoordEquiv, ContinuousLinearMap.prod_apply]

/-- The inverse of `ContinuousLinearMap.implicitCoordEquiv` sends `(0, k)` to the kernel vector
`k`. -/
@[simp]
theorem implicitCoordEquiv_symm_apply_zero_mk (f' : E →L[K] F) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (k : f'.ker) :
    (f'.implicitCoordEquiv hf' hker).symm (0, k) = k := by
  rw [ContinuousLinearEquiv.symm_apply_eq, implicitCoordEquiv_apply, Classical.choose_spec hker k,
    ← ContinuousLinearMap.coe_coe, LinearMap.mem_ker.1 k.property]

variable [IsRCLikeNormedField K] in
/-- **Kernel coordinates of a surjection.** For an onto operator `f` between Banach spaces over
`ℝ` or `ℂ` whose kernel is finite-dimensional, there is a continuous linear map `q : E → ker f`
such that the pair `(f, q)` is invertible (for example, the projection given by a closed
complement of the kernel). -/
theorem exists_isInvertible_prod_ker_of_surjective {f : E →L[K] F} [FiniteDimensional K f.ker]
    (hf : Function.Surjective f) : ∃ q : E →L[K] f.ker, (f.prod q).IsInvertible :=
  have hK := Submodule.ClosedComplemented.of_finiteDimensional f.ker
  ⟨_, f.implicitCoordEquiv (LinearMap.range_eq_top.2 hf) hK, coe_implicitCoordEquiv _ _ hK⟩

/-- A surjective map `f' : E → F` with complemented kernel, together with an identification `φ`
of its kernel with a model space `G`, gives a linear homeomorphism `G × F ≃ E` whose inverse has
the model coordinate of the chosen kernel projection as first component and `f'` itself as second
component. -/
theorem exists_continuousLinearEquiv_symm_eq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace K G] (f' : E →L[K] F) (hf' : Function.Surjective f')
    (hker : f'.ker.ClosedComplemented) (φ : f'.ker ≃L[K] G) :
    ∃ A : (G × F) ≃L[K] E,
      (∀ x, (A.symm x).1 = φ (Classical.choose hker x)) ∧ ∀ x, (A.symm x).2 = f' x := by
  let L := f'.implicitCoordEquiv (LinearMap.range_eq_top.2 hf') hker
  let A : (G × F) ≃L[K] E :=
    ((φ.symm.prodCongr (ContinuousLinearEquiv.refl K F)).trans
      (ContinuousLinearEquiv.prodComm K _ _)).trans L.symm
  -- Inverting the product equivalences puts the kernel coordinate first.
  have hA_symm (x : E) : A.symm x = (φ (L x).2, (L x).1) := by
    simp only [A, ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodComm_symm,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.prodComm_apply,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      Prod.fst_swap, Prod.snd_swap]
  exact ⟨A, fun x ↦ by rw [hA_symm, implicitCoordEquiv_apply],
    fun x ↦ by rw [hA_symm, implicitCoordEquiv_apply]⟩

end ContinuousLinearMap

namespace ContinuousLinearMap

/-! ### Linear coordinates adapted to a surjective linear map -/

section LinearCoord

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  (A : E →L[ℝ] E') (hA : Function.Surjective A)

/-- The linear equivalence `L : E ≃ E' × ker A` whose first component is `A`, that is,
`L x = (A x, P x)` for a projection `P` onto `ker A`. -/
noncomputable def linearCoord : E ≃L[ℝ] E' × (A : E →ₗ[ℝ] E').ker :=
  A.implicitCoordEquiv (LinearMap.range_eq_top.2 hA) (.of_finiteDimensional _)

/-- The first component of `linearCoord` is `A`. -/
@[simp]
theorem linearCoord_apply_fst (x : E) : (A.linearCoord hA x).1 = A x := by
  simp [linearCoord]

/-- The linear section `y ↦ L⁻¹ (y, 0)` of `A`, where `L = linearCoord`. -/
noncomputable def linearSection : E' →L[ℝ] E :=
  ((A.linearCoord hA).symm : E' × (A : E →ₗ[ℝ] E').ker →L[ℝ] E).comp
    (ContinuousLinearMap.inl ℝ E' (A : E →ₗ[ℝ] E').ker)

/-- `linearSection` is `y ↦ L⁻¹ (y, 0)`, where `L = linearCoord`. -/
theorem linearSection_apply (y : E') :
    A.linearSection hA y = (A.linearCoord hA).symm (y, 0) := by
  simp [linearSection]

/-- The inverse of `linearCoord` sends `(y, k)` to `s y + k`, where `s = linearSection`. -/
@[simp]
theorem linearCoord_symm_apply (y : E') (k : (A : E →ₗ[ℝ] E').ker) :
    (A.linearCoord hA).symm (y, k) = A.linearSection hA y + k := by
  have h : ((y, k) : E' × (A : E →ₗ[ℝ] E').ker) = (y, 0) + (0, k) := by simp
  rw [h, map_add, linearSection_apply, linearCoord, A.implicitCoordEquiv_symm_apply_zero_mk]

/-- In the coordinates `linearCoord`, an element `k` of `ker A` is `(0, k)`: the second component
of `linearCoord` is a projection onto `ker A`. -/
@[simp]
theorem linearCoord_coe (k : (A : E →ₗ[ℝ] E').ker) : A.linearCoord hA k = (0, k) := by
  have h := A.linearCoord_symm_apply hA 0 k
  rw [map_zero, zero_add, ContinuousLinearEquiv.symm_apply_eq] at h
  exact h.symm

/-- In the coordinates `linearCoord`, `linearSection y` is `(y, 0)`. -/
@[simp]
theorem linearCoord_linearSection (y : E') :
    A.linearCoord hA (A.linearSection hA y) = (y, 0) := by
  rw [linearSection_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- `linearSection` is a pointwise right inverse of `A`. -/
@[simp]
theorem apply_linearSection (y : E') : A (A.linearSection hA y) = y := by
  rw [← A.linearCoord_apply_fst hA, linearCoord_linearSection]

/-- `linearSection` is a right inverse of `A`. -/
@[simp]
theorem comp_linearSection : A.comp (A.linearSection hA) = ContinuousLinearMap.id ℝ E' := by
  ext y
  exact A.apply_linearSection hA y

/-- Every `x` decomposes as `s (A x) + P x`, where `s = linearSection` and `P x ∈ ker A` is the
second component of `linearCoord`. -/
theorem linearSection_add_linearCoord_snd (x : E) :
    A.linearSection hA (A x) + ((A.linearCoord hA x).2 : E) = x := by
  rw [← linearCoord_symm_apply, ← A.linearCoord_apply_fst hA x]
  exact (A.linearCoord hA).symm_apply_apply x

end LinearCoord

end ContinuousLinearMap

namespace HasStrictFDerivAt

variable {K E F : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
variable {f : E → F} {f' : E →L[K] F} {a : E}

/-- The complemented-kernel implicit-function homeomorphism is the coordinate map
`x ↦ (f x, P (x - a))`, as an equality of functions rather than pointwise. -/
private theorem coe_implicitToOpenPartialHomeomorphOfComplemented (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    ⇑(hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker) =
      fun x ↦ (f x, Classical.choose hker (x - a)) :=
  funext (hf.implicitToOpenPartialHomeomorphOfComplemented_apply hf' hker)

/-- The inverse of Mathlib's complemented-kernel implicit-function homeomorphism sends the image
`(f a, 0)` of the base point back to the base point. -/
@[simp]
theorem implicitToOpenPartialHomeomorphOfComplemented_symm_self (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (f a, 0) = a := by
  rw [← hf.implicitToOpenPartialHomeomorphOfComplemented_self hf' hker]
  exact (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).left_inv
    (hf.mem_implicitToOpenPartialHomeomorphOfComplemented_source hf' hker)

/-- Mathlib's complemented-kernel implicit-function homeomorphism is as smooth as the original map
at every point where the original map is smooth. -/
theorem contDiffAt_implicitToOpenPartialHomeomorphOfComplemented {n : ℕ∞ω} {x : E}
    (hf : HasStrictFDerivAt f f' a) (hcont : ContDiffAt K n f x)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    ContDiffAt K n (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker) x := by
  rw [hf.coe_implicitToOpenPartialHomeomorphOfComplemented hf' hker]
  fun_prop

/-- The implicit-function coordinate map `x ↦ (f x, P (x - a))` is strictly differentiable at the
base point, with derivative the equivalence `ContinuousLinearMap.implicitCoordEquiv`. -/
theorem hasStrictFDerivAt_implicitCoord (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) :
    HasStrictFDerivAt (fun x ↦ (f x, Classical.choose hker (x - a)))
      (f'.implicitCoordEquiv hf' hker : E →L[K] F × f'.ker) a := by
  rw [ContinuousLinearMap.coe_implicitCoordEquiv]
  exact hf.prodMk ((Classical.choose hker).hasStrictFDerivAt.comp a
    ((hasStrictFDerivAt_id a).sub_const a))

/-- **The inverse of the implicit-function homeomorphism is `C^n` wherever the coordinate map has
invertible derivative.** Mathlib's `OpenPartialHomeomorph.contDiffAt_symm` asks for an invertible
derivative at the point one inverts around; `A` below is the derivative of the equation there, and
`(A, P)` is the derivative of the coordinate map. -/
theorem contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_isInvertible {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented)
    {y : F × f'.ker}
    (hy : y ∈ (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).target)
    {A : E →L[K] F}
    (hA : HasFDerivAt f A ((hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y))
    (hAinv : (A.prod (Classical.choose hker)).IsInvertible)
    (hcont : ContDiffAt K n f
      ((hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y)) :
    ContDiffAt K n (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y := by
  obtain ⟨M, hM⟩ := hAinv
  refine (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).contDiffAt_symm
    (f₀' := M) hy ?_ (hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented hcont hf' hker)
  rw [hf.coe_implicitToOpenPartialHomeomorphOfComplemented hf' hker, hM]
  exact hA.prodMk ((Classical.choose hker).hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const a))

/-- The inverse of Mathlib's complemented-kernel implicit-function homeomorphism is as smooth as
the original map at the image of the base point. -/
theorem contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f f' a) (hcont : ContDiffAt K n f a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    ContDiffAt K n
      (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (f a, 0) := by
  have hbase := hf.implicitToOpenPartialHomeomorphOfComplemented_symm_self hf' hker
  refine hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_isInvertible hf' hker
    (hf.mem_implicitToOpenPartialHomeomorphOfComplemented_target hf' hker) (A := f') ?_ ?_ ?_
  · rw [hbase]; exact hf.hasFDerivAt
  · exact ⟨f'.implicitCoordEquiv hf' hker, ContinuousLinearMap.coe_implicitCoordEquiv ..⟩
  · rw [hbase]; exact hcont

/-! ### The neighbourhood on which the coordinate map stays invertible -/

/-- An open neighbourhood of the base point on which the derivative of the implicit-function
coordinate map `x ↦ (f x, P (x - a))` is still invertible: the source of the homeomorphism that
the inverse function theorem builds from that map. Like Mathlib's implicit-function homeomorphism
itself, it is a choice, and is described only through the lemmas below. -/
noncomputable def implicitCoordSource (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) : Set E :=
  ((hf.hasStrictFDerivAt_implicitCoord hf' hker).toOpenPartialHomeomorph
    fun x ↦ (f x, Classical.choose hker (x - a))).source

theorem isOpen_implicitCoordSource (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) : IsOpen (hf.implicitCoordSource hf' hker) :=
  OpenPartialHomeomorph.open_source _

theorem mem_implicitCoordSource (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) : a ∈ hf.implicitCoordSource hf' hker :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

/-- The implicit-function homeomorphism depends only on the equation and the base point, not on
how they are written: equal equations at equal base points give equal homeomorphisms. -/
theorem implicitToOpenPartialHomeomorphOfComplemented_congr {g : E → F} {b : E}
    (hf : HasStrictFDerivAt f f' a) (hg : HasStrictFDerivAt g f' b) (hfg : f = g) (hab : a = b)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker =
      hg.implicitToOpenPartialHomeomorphOfComplemented g f' hf' hker := by
  subst hfg hab
  rfl

/-- The neighbourhood `HasStrictFDerivAt.implicitCoordSource` depends only on the equation and the
base point, not on how they are written. -/
theorem implicitCoordSource_congr {g : E → F} {b : E} (hf : HasStrictFDerivAt f f' a)
    (hg : HasStrictFDerivAt g f' b) (hfg : f = g) (hab : a = b) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) :
    hf.implicitCoordSource hf' hker = hg.implicitCoordSource hf' hker := by
  subst hfg hab
  rfl

/-- **The derivative of the coordinate map stays invertible on
`HasStrictFDerivAt.implicitCoordSource`.** If `f` has derivative `A` at a point of that
neighbourhood, then `(A, P)` is a continuous linear equivalence, exactly as `(f', P)` is at the
base point. -/
theorem isInvertible_prod_of_mem_implicitCoordSource (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) {x : E}
    (hx : x ∈ hf.implicitCoordSource hf' hker) {A : E →L[K] F} (hA : HasFDerivAt f A x) :
    (A.prod (Classical.choose hker)).IsInvertible := by
  have : CompleteSpace f'.ker := hker.isClosed.completeSpace_coe
  exact (hf.hasStrictFDerivAt_implicitCoord hf'
    hker).isInvertible_of_mem_toOpenPartialHomeomorph_source hx
      (hA.prodMk ((Classical.choose hker).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)))

/-- **The derivative of the equation stays surjective on
`HasStrictFDerivAt.implicitCoordSource`.** The pair `(A, P)` is invertible there, and a pair is
invertible only if its first component is onto.

Surjectivity of the derivative is the hypothesis under which the level set of `f` is locally a
manifold, so this says that a regular point of a level set has a whole neighbourhood of regular
points, with no continuity argument on `x ↦ fderiv f x`. -/
theorem surjective_of_mem_implicitCoordSource (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) {x : E}
    (hx : x ∈ hf.implicitCoordSource hf' hker) {A : E →L[K] F} (hA : HasFDerivAt f A x) :
  Function.Surjective A := by
  intro x
  obtain ⟨y, hy⟩ := (Prod.fst_surjective.comp
    (hf.isInvertible_prod_of_mem_implicitCoordSource hf' hker hx hA).surjective) x
  exact ⟨y, by simpa using hy⟩

/-- **The implicit function is `C^n` on a whole neighbourhood of the origin of the slice.** The
inverse of the implicit-function homeomorphism is `C^n` at every point of its target whose
preimage lies in `HasStrictFDerivAt.implicitCoordSource`. -/
theorem contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented)
    {y : F × f'.ker}
    (hy : y ∈ (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).target)
    (hmem : (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y ∈
      hf.implicitCoordSource hf' hker)
    (hcont : ContDiffAt K n f
      ((hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y)) :
    ContDiffAt K n (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact contDiffAt_zero.2 ⟨_, (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf'
      hker).open_target.mem_nhds hy, (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf'
      hker).continuousOn_symm⟩
  have hA := (hcont.differentiableAt hn).hasFDerivAt
  exact hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_isInvertible hf' hker
    hy hA (hf.isInvertible_prod_of_mem_implicitCoordSource hf' hker hmem hA) hcont

/- Mathlib names the complemented-kernel implicit function twice, once as
`HasStrictFDerivAt.implicitFunctionOfComplemented` and once as the inverse of
`HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented`. The two are equal by
definition, but neither definition is `@[expose]`d, so downstream they can only be identified
through Mathlib's own API, `HasStrictFDerivAt.eq_implicitFunctionOfComplemented`; that lemma is
itself eventual, which is why the statement below is too. -/

/-- Near `0`, the implicit function of `f` at the value `f a` agrees on the slice
`{f a} × ker f'` with the inverse of the complemented-kernel implicit-function homeomorphism. -/
theorem eventually_implicitFunctionOfComplemented_eq (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    ∀ᶠ k : f'.ker in 𝓝 0,
      hf.implicitFunctionOfComplemented f f' hf' hker (f a) k =
        (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (f a, k) := by
  set e := hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker with he
  have htarget : (f a, (0 : f'.ker)) ∈ e.target :=
    hf.mem_implicitToOpenPartialHomeomorphOfComplemented_target hf' hker
  have hslice : ContinuousAt (fun k : f'.ker ↦ (f a, k)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hsymm : ContinuousAt (fun k : f'.ker ↦ e.symm (f a, k)) 0 :=
    (e.continuousAt_symm htarget).comp hslice
  have hmem : ∀ᶠ k : f'.ker in 𝓝 0, (f a, k) ∈ e.target :=
    hslice.preimage_mem_nhds (e.open_target.mem_nhds htarget)
  have himplicit :
      {x | hf.implicitFunctionOfComplemented f f' hf' hker (f x) (e x).snd = x} ∈
        𝓝 (e.symm (f a, 0)) := by
    rw [he, hf.implicitToOpenPartialHomeomorphOfComplemented_symm_self hf' hker]
    exact hf.eq_implicitFunctionOfComplemented hf' hker
  have hnear := hsymm.preimage_mem_nhds himplicit
  filter_upwards [hmem, hnear] with k hk hkey
  have hright := e.right_inv hk
  have hfst : f (e.symm (f a, k)) = f a :=
    (hf.implicitToOpenPartialHomeomorphOfComplemented_fst hf' hker _).symm.trans
      (congrArg Prod.fst hright)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hkey
  rw [hright, hfst] at hkey
  exact hkey

/-- **A regular zero set is flattened by an ambient chart.** If `f` is `C^n` on an open
set `U` around `a`, with surjective strict derivative `f'` at `a` whose kernel is complemented,
then a `C^n` chart of `E` with `C^n` inverse, defined around `a` with source inside `U`, flattens
the zero set of `f` onto `ker f'`. -/
theorem exists_isSliceChart_preimage_zero {n : ℕ∞ω} (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) {U : Set E} (hU : IsOpen U)
    (haU : a ∈ U) (hC : ∀ z ∈ U, ContDiffAt K n f z) :
    ∃ e : OpenPartialHomeomorph E E, a ∈ e.source ∧ e.source ⊆ U ∧
      (∀ z ∈ e.source, ContDiffAt K n e z) ∧
      (∀ z ∈ e.target, ContDiffAt K n e.symm z) ∧
      TauCeti.IsSliceChart e (f'.ker : Set E) (f ⁻¹' {0}) := by
  have : CompleteSpace f'.ker := hker.isClosed.completeSpace_coe
  -- Straighten `f` with the implicit-function chart `x ↦ (f x, P (x - a))`, then return to `E`
  -- through its derivative `J`, which carries `{0} × ker f'` onto `ker f'`.
  set Φ := hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker
  set J := f'.implicitCoordEquiv hf' hker
  have hJ (p : F × f'.ker) : f' (J.symm p) = p.1 := by
    have := congrArg Prod.fst (J.apply_symm_apply p)
    rwa [← ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_implicitCoordEquiv] at this
  set W := U ∩ hf.implicitCoordSource hf' hker
  have hW : IsOpen W := hU.inter (hf.isOpen_implicitCoordSource hf' hker)
  set e := (Φ.restrOpen W hW).transHomeomorph J.symm.toHomeomorph
  -- The inverse chart first applies `J`, then the inverse implicit-function homeomorphism.
  have he_symm : ⇑e.symm = Φ.symm ∘ J := rfl
  refine ⟨e, ⟨hf.mem_implicitToOpenPartialHomeomorphOfComplemented_source hf' hker, haU,
      hf.mem_implicitCoordSource hf' hker⟩, fun z hz ↦ hz.2.1, fun z hz ↦ ?_, fun w hw ↦ ?_,
    TauCeti.isSliceChart_iff.2 fun z _ ↦ ?_⟩
  · exact J.symm.contDiff.contDiffAt.comp z
      (hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented (hC z hz.2.1) hf' hker)
  · obtain ⟨hwt, hwW⟩ := hw
    have hCw := hC _ hwW.1
    rw [he_symm]
    exact (hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem hf' hker hwt
      hwW.2 hCw).comp w J.contDiff.contDiffAt
  · simp only [e, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, hJ, OpenPartialHomeomorph.coe_restrOpen, Φ,
      HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_fst, mem_preimage,
      mem_singleton_iff]

end HasStrictFDerivAt

namespace HasFDerivAt

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **A regular zero set, given near the point, is flattened by an ambient chart.** Let `f` be
`C^n`, `n ≠ 0`, near `a`, with surjective derivative `f'` at `a` whose kernel is complemented. If
the zeros of `f` near `a` are the points of `Z`, and `Q` holds near `a`, then a `C^n` chart of `E`
around `a` with `C^n` inverse and with `Q` on its source flattens `Z` onto `ker f'`. -/
theorem exists_isSliceChart_ker_of_eventually {n : ℕ∞ω} (hn : n ≠ 0) {f : E → F}
    {f' : E →L[𝕜] F} {a : E} (hf : HasFDerivAt f f' a) (hC : ∀ᶠ z in 𝓝 a, ContDiffAt 𝕜 n f z)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) {Q : E → Prop}
    (hQ : ∀ᶠ z in 𝓝 a, Q z) {Z : Set E} (hZ : ∀ᶠ z in 𝓝 a, f z = 0 ↔ z ∈ Z) :
    ∃ e : OpenPartialHomeomorph E E, a ∈ e.source ∧ (∀ z ∈ e.source, Q z) ∧
      ContDiffOn 𝕜 n e e.source ∧ ContDiffOn 𝕜 n e.symm e.target ∧
      TauCeti.IsSliceChart e (f'.ker : Set E) Z := by
  obtain ⟨O, hO, hOo, haO⟩ := eventually_nhds_iff.1 (hC.and (hQ.and hZ))
  obtain ⟨e, hae, heO, hes, het, he⟩ := (hC.self_of_nhds.hasStrictFDerivAt hf
    hn).exists_isSliceChart_preimage_zero hf' hker hOo haO fun z hz ↦ (hO z hz).1
  refine ⟨e, hae, fun z hz ↦ (hO z (heO hz)).2.1, fun z hz ↦ (hes z hz).contDiffWithinAt,
    fun z hz ↦ (het z hz).contDiffWithinAt, TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_⟩
  rw [← TauCeti.isSliceChart_iff.1 he z hz, mem_preimage, mem_singleton_iff]
  exact (hO z (heO hz)).2.2.symm

end HasFDerivAt

/-! ### Functions constant along the level sets of a submersion -/

namespace ContDiffAt

open Metric

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E → F} {g : E → G} {a : E} {n : ℕ∞ω}

/-- **Slices of the implicit-function chart.**  Let `Φ` be the implicit-function chart
`x ↦ (f x, P (x - a))` of a submersion `f` with complemented kernel, and let `g` be differentiable
near `a` with derivative vanishing on the kernels of the derivative of `f`.  On a ball around
`(f a, 0)` on which the chart has a `C¹` inverse, `g ∘ Φ.symm` has zero derivative along each slice
`{y} × ker f'`, so it is constant on it. -/
private theorem apply_symm_eq_of_forall_mem_ball {f' : E →L[𝕜] F}
    (hfs : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented)
    {Φ : OpenPartialHomeomorph E (F × f'.ker)}
    (hΦ : Φ = hfs.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker) {ε : ℝ}
    (hε : 0 < ε) (hball : ∀ p ∈ ball (f a, (0 : f'.ker)) ε, p ∈ Φ.target ∧
      (ContDiffAt 𝕜 1 f (Φ.symm p) ∧ DifferentiableAt 𝕜 g (Φ.symm p) ∧
        (fderiv 𝕜 f (Φ.symm p)).ker ≤ (fderiv 𝕜 g (Φ.symm p)).ker ∧
        Φ.symm p ∈ hfs.implicitCoordSource hf' hker)) :
    ∀ y ∈ ball (f a) ε, ∀ v ∈ ball (0 : f'.ker) ε,
      g (Φ.symm (y, v)) = g (Φ.symm (y, 0)) := by
  subst hΦ
  set Φ := hfs.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker
  intro y hy v hv
  have hmem : ∀ w ∈ ball (0 : f'.ker) ε, (y, w) ∈ ball (f a, (0 : f'.ker)) ε := fun w hw ↦ by
    rw [← ball_prod_same]; exact ⟨hy, hw⟩
  have hderiv : ∀ w ∈ ball (0 : f'.ker) ε,
      DifferentiableAt 𝕜 (fun w ↦ Φ.symm (y, w)) w ∧
        DifferentiableAt 𝕜 (fun w ↦ g (Φ.symm (y, w))) w ∧
        fderiv 𝕜 (fun w ↦ g (Φ.symm (y, w))) w = 0 := by
    intro w hw
    obtain ⟨hpt, hfp, hgp, hkp, hsp⟩ := hball _ (hmem w hw)
    have hsymm : ContDiffAt 𝕜 1 Φ.symm (y, w) :=
      hfs.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem hf' hker hpt hsp hfp
    have hs : DifferentiableAt 𝕜 (fun w ↦ Φ.symm (y, w)) w :=
      (hsymm.differentiableAt one_ne_zero).comp w
        (differentiableAt_const _ |>.prodMk differentiableAt_id)
    refine ⟨hs, hgp.comp w hs, ?_⟩
    -- The slice map stays in the level `f ⁻¹' {y}`, so its derivative lands in `ker df`.
    have hlevel : (fun w ↦ f (Φ.symm (y, w))) =ᶠ[𝓝 w] fun _ ↦ y := by
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
      have := congrArg Prod.fst (Φ.right_inv (hball _ (hmem w' hw')).1)
      rwa [hfs.implicitToOpenPartialHomeomorphOfComplemented_fst hf' hker] at this
    have hf0 : (fderiv 𝕜 f (Φ.symm (y, w))).comp (fderiv 𝕜 (fun w ↦ Φ.symm (y, w)) w) = 0 := by
      rw [← fderiv_fun_comp w (hfp.differentiableAt one_ne_zero) hs]
      exact hlevel.fderiv_eq.trans (fderiv_const_apply y)
    rw [fderiv_fun_comp w hgp hs]
    ext u
    exact hkp (LinearMap.mem_ker.2 (DFunLike.congr_fun hf0 u))
  let : NormedSpace ℝ f'.ker := NormedSpace.restrictScalars ℝ 𝕜 _
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun w hw ↦ (hderiv w hw).2.1.differentiableWithinAt) (fun w hw ↦ (hderiv w hw).2.2) hv
    (mem_ball_self hε)

/-- **A function whose derivative kills the kernel of a submersion locally factors through it.**
Let `f` be `C^n`, `n ≠ 0`, at `a`, with surjective derivative there whose kernel is complemented,
and let `g` be `C^n` at `a`. If at every point near `a` the derivative of `g` vanishes on the kernel
of the derivative of `f`, then near `a` the function `g` is `h ∘ f` for a function `h` which is
`C^n` at `f a`. In other words `g` is locally a function of `f`. -/
theorem exists_eventuallyEq_comp_of_ker_fderiv_le (hf : ContDiffAt 𝕜 n f a)
    (hg : ContDiffAt 𝕜 n g a) (hn : n ≠ 0) (hf' : (fderiv 𝕜 f a).range = ⊤)
    (hker : (fderiv 𝕜 f a).ker.ClosedComplemented)
    (hfg : ∀ᶠ x in 𝓝 a, (fderiv 𝕜 f x).ker ≤ (fderiv 𝕜 g x).ker) :
    ∃ h : F → G, ContDiffAt 𝕜 n h (f a) ∧ g =ᶠ[𝓝 a] h ∘ f := by
  -- Straighten `f` with the implicit-function chart `Φ x = (f x, P (x - a))`. On a ball around
  -- `(f a, 0)`, `g ∘ Φ.symm` is constant along each slice `{y} × ker f'`, so the factor is
  -- `h y = g (Φ.symm (y, 0))`.
  set f' := fderiv 𝕜 f a
  have hfs : HasStrictFDerivAt f f' a := hf.hasStrictFDerivAt_fderiv hn
  have : CompleteSpace f'.ker := hker.isClosed.completeSpace_coe
  set Φ := hfs.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker
  have hΦa : Φ.symm (f a, 0) = a :=
    hfs.implicitToOpenPartialHomeomorphOfComplemented_symm_self hf' hker
  have htarget : (f a, (0 : f'.ker)) ∈ Φ.target :=
    hfs.mem_implicitToOpenPartialHomeomorphOfComplemented_target hf' hker
  have h1 : (1 : ℕ∞ω) ≤ n := ENat.one_le_iff_ne_zero_withTop.2 hn
  -- The points near `a` at which `f` is `C¹`, `g` is differentiable, the kernel inclusion holds
  -- and the implicit-function chart has a `C¹` inverse.
  have hgood : ∀ᶠ x in 𝓝 a, ContDiffAt 𝕜 1 f x ∧ DifferentiableAt 𝕜 g x ∧
      (fderiv 𝕜 f x).ker ≤ (fderiv 𝕜 g x).ker ∧ x ∈ hfs.implicitCoordSource hf' hker := by
    filter_upwards [(hf.of_le h1).eventually (by simp), (hg.of_le h1).eventually (by simp), hfg,
      (hfs.isOpen_implicitCoordSource hf' hker).mem_nhds (hfs.mem_implicitCoordSource hf' hker)]
      with x hfx hgx hx hsx
    exact ⟨hfx, hgx.differentiableAt one_ne_zero, hx, hsx⟩
  have hW : ∀ᶠ p in 𝓝 (f a, (0 : f'.ker)), p ∈ Φ.target ∧ (ContDiffAt 𝕜 1 f (Φ.symm p) ∧
      DifferentiableAt 𝕜 g (Φ.symm p) ∧ (fderiv 𝕜 f (Φ.symm p)).ker ≤ (fderiv 𝕜 g (Φ.symm p)).ker ∧
      Φ.symm p ∈ hfs.implicitCoordSource hf' hker) := by
    refine (Φ.open_target.eventually_mem htarget).and ?_
    have hcont : Tendsto Φ.symm (𝓝 (f a, 0)) (𝓝 a) := by
      have := Φ.continuousAt_symm htarget
      rwa [ContinuousAt, hΦa] at this
    exact hcont.eventually hgood
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  -- On each slice `{y} × ker f'` of the ball, `g ∘ Φ.symm` has zero derivative, so it is constant.
  have hslice := apply_symm_eq_of_forall_mem_ball hfs hf' hker rfl hε fun p hp => hball hp
  refine ⟨fun y ↦ g (Φ.symm (y, 0)), ?_, ?_⟩
  · have hsymm := hfs.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm hf hf' hker
    rw [← hΦa] at hg
    exact hg.comp (f a) (hsymm.comp (f a) (contDiffAt_id.prodMk contDiffAt_const))
  · have hsrc := hfs.mem_implicitToOpenPartialHomeomorphOfComplemented_source hf' hker
    have hΦself : Φ a = (f a, 0) := hfs.implicitToOpenPartialHomeomorphOfComplemented_self hf' hker
    have hcont : Tendsto Φ (𝓝 a) (𝓝 (f a, 0)) := hΦself ▸ Φ.continuousAt hsrc
    filter_upwards [Φ.open_source.mem_nhds hsrc, hcont (ball_mem_nhds _ hε)] with x hx hxb
    have hΦx : Φ x = (f x, (Φ x).2) :=
      Prod.ext (hfs.implicitToOpenPartialHomeomorphOfComplemented_fst hf' hker x) rfl
    rw [Set.mem_preimage, ← ball_prod_same, hΦx] at hxb
    calc g x = g (Φ.symm (f x, (Φ x).2)) := by rw [← hΦx, Φ.left_inv hx]
      _ = g (Φ.symm (f x, 0)) := hslice _ hxb.1 _ hxb.2

end ContDiffAt

namespace ContDiffOn

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {n : ℕ∞ω} {f : E → F} {s : Set E} {a : E}

/-- **Local normal form of a submersion.** A map `f` that is `C^n`, `1 ≤ n`, on an open set `s` and
whose derivative at `a ∈ s` is surjective with complemented kernel agrees, on a neighbourhood of
`a` contained in `s`, with its derivative at `a` composed with a `C^n` diffeomorphism `Θ` onto an
open set, whose inverse is `C^n` as well. -/
theorem exists_openPartialHomeomorph_eqOn_fderiv_comp (hf : ContDiffOn 𝕜 n f s)
    (hs : IsOpen s) (ha : a ∈ s) (hn : 1 ≤ n) (hsurj : (fderiv 𝕜 f a).range = ⊤)
    (hker : (fderiv 𝕜 f a).ker.ClosedComplemented) :
    ∃ Θ : OpenPartialHomeomorph E E, a ∈ Θ.source ∧ Θ.source ⊆ s ∧
      ContDiffOn 𝕜 n Θ Θ.source ∧ ContDiffOn 𝕜 n Θ.symm Θ.target ∧
      EqOn f (fderiv 𝕜 f a ∘ Θ) Θ.source := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  set f' := fderiv 𝕜 f a
  set L := f'.implicitCoordEquiv hsurj hker
  -- The second coordinate of `L` is a projection onto the kernel of `f'`.
  set g : E → E := fun x ↦ L.symm (f x, (L (x - a)).2)
  have hg : ContDiffOn 𝕜 n g s := by
    have hL : ContDiff 𝕜 n fun x ↦ (L (x - a)).2 := by fun_prop
    exact L.symm.contDiff.comp_contDiffOn (hf.prodMk hL.contDiffOn)
  have hfa : HasFDerivAt f f' a :=
    ((hf.differentiableOn hn0).differentiableAt (hs.mem_nhds ha)).hasFDerivAt
  have hga : HasFDerivAt g (ContinuousLinearMap.id 𝕜 E) a := by
    have hsnd : HasFDerivAt (fun x ↦ (L (x - a)).2)
        ((ContinuousLinearMap.snd 𝕜 F f'.ker).comp (L : E →L[𝕜] F × f'.ker)) a :=
      ((ContinuousLinearMap.snd 𝕜 F f'.ker).comp (L : E →L[𝕜] F × f'.ker)).hasFDerivAt.comp a
        ((hasFDerivAt_id a).sub_const a) |>.congr_fderiv (by ext; simp)
    refine ((L.symm : F × f'.ker →L[𝕜] E).hasFDerivAt.comp a (hfa.prodMk hsnd)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_id',
      id_eq]
    rw [ContinuousLinearEquiv.symm_apply_eq, Prod.ext_iff]
    simp [L, f']
  obtain ⟨Θ, hΘ, haΘ, hΘs, hΘ'⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hg hs ha hn
    (e := ContinuousLinearEquiv.refl 𝕜 E) (by simpa using hga.fderiv.symm)
  refine ⟨Θ, haΘ, hΘs, hΘ ▸ hg.mono hΘs, hΘ', fun x _ ↦ ?_⟩
  simp only [Function.comp_apply, hΘ, g]
  -- `f' v` is the first coordinate of `L v`.
  have h := f'.implicitCoordEquiv_apply hsurj hker (L.symm (f x, (L (x - a)).2))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact congrArg Prod.fst h

end ContDiffOn

namespace ContDiffOn

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E'] in
/-- **Straightening a submersion.** Near a point `x₀` of an open set on which `θ` is `C¹` with
surjective derivative at `x₀`, `θ = A ∘ Ψ` for the surjective linear map `A = Dθ(x₀)` and a `C¹`
map `Ψ` with invertible derivative.

Compared with `ContDiffOn.exists_openPartialHomeomorph_eqOn_fderiv_comp`, the identity
`A ∘ Ψ = θ` holds everywhere rather than on a neighbourhood, and only the invertibility of `DΨ` is
recorded, not a local inverse of `Ψ`. -/
theorem exists_straightening_of_surjective_fderiv {s : Set E} {θ : E → E'}
    (hθ : ContDiffOn ℝ 1 θ s) (hs : IsOpen s) {x₀ : E} (hx₀ : x₀ ∈ s)
    (hA : Function.Surjective (fderiv ℝ θ x₀)) :
    ∃ t : Set E, IsOpen t ∧ x₀ ∈ t ∧ t ⊆ s ∧ ∃ Ψ : E → E, ContDiffOn ℝ 1 Ψ t ∧
      (∀ x ∈ t, (fderiv ℝ Ψ x).det ≠ 0) ∧ ∀ x, fderiv ℝ θ x₀ (Ψ x) = θ x := by
  set A := fderiv ℝ θ x₀
  have : FiniteDimensional ℝ E' := Module.Finite.of_surjective A.toLinearMap hA
  set σ := A.linearSection hA
  set Ψ : E → E := fun x ↦ x + σ (θ x - A x)
  have hAΨ (x : E) : A (Ψ x) = θ x := by
    have h := A.apply_linearSection hA (θ x - A x)
    simp only [Ψ, map_add, σ, h]
    abel
  have hΨ : ContDiffOn ℝ 1 Ψ s :=
    contDiffOn_id.add (σ.contDiff.comp_contDiffOn (hθ.sub A.contDiff.contDiffOn))
  have hdΨ : ∀ x ∈ s, fderiv ℝ Ψ x = ContinuousLinearMap.id ℝ E + σ.comp (fderiv ℝ θ x - A) :=
    fun x hx ↦ by
      have hθx : DifferentiableAt ℝ θ x :=
        (hθ.differentiableOn one_ne_zero x hx).differentiableAt (hs.mem_nhds hx)
      exact ((hasFDerivAt_id x).add
        (σ.hasFDerivAt.comp x (hθx.hasFDerivAt.sub A.hasFDerivAt))).fderiv
  have hcont : ContinuousOn (fun x ↦ (fderiv ℝ Ψ x).det) s :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hΨ.continuousOn_fderiv_of_isOpen hs le_rfl)
  refine ⟨s ∩ (fun x ↦ (fderiv ℝ Ψ x).det) ⁻¹' {0}ᶜ,
    hcont.isOpen_inter_preimage hs isOpen_compl_singleton, ⟨hx₀, ?_⟩,
    inter_subset_left, Ψ, hΨ.mono inter_subset_left, fun x hx ↦ hx.2, hAΨ⟩
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, hdΨ x₀ hx₀, A, sub_self,
    ContinuousLinearMap.comp_zero, add_zero]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact one_ne_zero

end ContDiffOn

namespace ContDiffOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type*} [Fintype S] {n : ℕ} {m : ℕ∞ω}

/-- **Normal form of transverse constraints.** Let `F : E → ℝ^S` be `C^m`, `m ≥ 1`, on an open set
`s` containing `a`, with derivative at `a` given by linearly independent forms `D i`. Then near `a`
there are coordinates `Θ'` with values in `ℝⁿ`, `n = dim E`, that are `C^m` with `C^m` inverse, in
which the components of `F` are coordinates: `Θ' v (σ i)` is `F v i` for an injective `σ`. The
other coordinates of `a` take prescribed values `b j`. -/
theorem exists_openPartialHomeomorph_apply_eq_of_linearIndependent {F : E → S → ℝ} {s : Set E}
    (hF : ContDiffOn ℝ m F s) (hs : IsOpen s) {a : E} (ha : a ∈ s) (hm : 1 ≤ m)
    {D : S → E →L[ℝ] ℝ} (hD : HasFDerivAt F (ContinuousLinearMap.pi D) a)
    (hli : LinearIndependent ℝ fun i ↦ (D i : Module.Dual ℝ E)) (hn : Module.finrank ℝ E = n)
    (b : Fin n → ℝ) :
    ∃ Θ' : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n)), a ∈ Θ'.source ∧
      ContDiffOn ℝ m Θ' Θ'.source ∧ ContDiffOn ℝ m Θ'.symm Θ'.target ∧
      ∃ σ : S → Fin n, Function.Injective σ ∧ (∀ v ∈ Θ'.source, ∀ i, Θ' v (σ i) = F v i) ∧
        ∀ j, j ∉ range σ → Θ' a j = b j := by
  classical
  obtain ⟨σ, A, hσ, hA⟩ := hli.exists_linearEquiv_pi_apply_eq hn
  -- The derivative of `F` is surjective, since the `D i` are linearly independent.
  have hsurj : (fderiv ℝ F a).range = ⊤ := by
    rw [hD.fderiv, LinearMap.range_eq_top]
    intro y
    obtain ⟨v, hv⟩ := hli.pi_surjective y
    exact ⟨v, by simpa only [← ContinuousLinearMap.coe_pi, ContinuousLinearMap.coe_coe] using hv⟩
  obtain ⟨Θ, haΘ, -, hΘ, hΘsymm, hFΘ⟩ := hF.exists_openPartialHomeomorph_eqOn_fderiv_comp hs ha
    hm hsurj ((fderiv ℝ F a).ker_closedComplemented_of_finiteDimensional_range)
  -- Translate the coordinates outside the image of `σ` so that they are `b` at `a`.
  let c : Fin n → ℝ := fun j ↦ if j ∈ range σ then 0 else b j - A (Θ a) j
  let Ψ : E ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (A.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph
  have hΨ (v : E) (j : Fin n) : Ψ v j = A v j + c j := by simp [Ψ]
  have hΨc : ContDiff ℝ m Ψ :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
      (A.toContinuousLinearEquiv.contDiff.add contDiff_const)
  have hΨsymm : ContDiff ℝ m Ψ.symm :=
    A.toContinuousLinearEquiv.symm.contDiff.comp
      (((EuclideanSpace.equiv (Fin n) ℝ).contDiff).sub contDiff_const)
  refine ⟨Θ.trans Ψ.toOpenPartialHomeomorph, by simpa using haΘ,
    by simpa using hΨc.comp_contDiffOn hΘ, ?_, σ, hσ, fun v hv i ↦ ?_, fun j hj ↦ ?_⟩
  · have h := hΘsymm.comp (s := Ψ.symm ⁻¹' Θ.target) hΨsymm.contDiffOn fun _ hv ↦ hv
    simpa [OpenPartialHomeomorph.trans_target] using h
  · have hvΘ : v ∈ Θ.source := by simpa using hv
    simp [hΨ, c, hA, hFΘ hvΘ, hD.fderiv]
  · have hcj : c j = b j - A (Θ a) j := ite_eq_right_of_eq_false _ _ (eq_false hj)
    simp [hΨ, hcj]

end ContDiffOn

end
