/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.RCLike
import TauCeti.Geometry.Manifold.ContMDiffMap.L2

/-!
# The domain of the Laplacian of a closed manifold is `H²`

Let `M` be a closed manifold modelled on `ℝⁿ`, `n ≠ 0`, with a smooth Riemannian metric and its
Riemannian volume `dV`. The nonnegative Laplacian `Δ⁺ = -div grad` has two self-adjoint
realizations on `L²(M)`:

* the **form realization** `TauCeti.Manifold.SobolevH1.negLaplacian` on real `L²(M)`, the operator
  of the Dirichlet form `D(u, v) = ∫ ⟪∇u, ∇v⟫ dV` on `H¹(M)`, whose domain is the maximal weak
  domain `{u ∈ H¹(M) | v ↦ D(u, v) is L²-bounded}`;
* the **`H²` realization** `TauCeti.chartSobolevRealization` of the complexified operator
  `-Δ`, an elliptic classical pseudodifferential operator of order `2`, on complex `L²(M)`, whose
  domain is the Sobolev space `H²(M)` of a chart partition (`TauCeti.chartSobolevSpace`).

This file shows that they are the same operator: a pair `(f, g)` of real functions lies on the
graph of the form realization exactly when the pair of their complexifications lies on the graph of
the `H²` realization
(`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_iff_mem_graph_chartSobolevRealization`). In
particular the domain of `Δ⁺` is exactly the set of real functions lying in `H²(M)`
(`TauCeti.Manifold.SobolevH1.mem_domain_negLaplacian_iff_exists_chartSobolevToLp_eq`).

## The argument

Both inclusions come from self-adjointness, together with elliptic regularity.

* If `Δ⁺ f = g`, then `f` is a weak solution of `-Δ f = g`: since `Δ⁺` is symmetric and agrees with
  `-Δ` on smooth functions, `⟪f, -Δ v⟫ = ⟪g, v⟫` for every smooth `v`. The same identity holds for
  the complexifications against complex smooth test functions, by splitting them into real and
  imaginary parts. Elliptic regularity for weak `L²` solutions
  (`TauCeti.IsClassicalElliptic.exists_chartSobolevToLp_eq_of_forall_inner_eq`) puts `f` in
  `H²(M)`, and since the `H²` realization is symmetric its value at `f` is `g`.
* Conversely let `f` lie in `H²(M)`, with `w` the value of the `H²` realization at `f`. For every
  `h` in the domain of `Δ⁺`, the first step and the symmetry of the `H²` realization give
  `⟪Δ⁺ h, f⟫ = Re ⟪h, w⟫ = ⟪h, Re w⟫`. So `f` lies in the domain of the adjoint of `Δ⁺`, with value
  `Re w`, and `Δ⁺` is self-adjoint.

## Main results

* `TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_iff_mem_graph_chartSobolevRealization`: the
  form realization of `Δ⁺` is the `H²` realization of `-Δ`, on real functions.
* `TauCeti.Manifold.SobolevH1.mem_domain_negLaplacian_iff_exists_chartSobolevToLp_eq`: the domain
  of `Δ⁺` is `H²(M)`.
* `TauCeti.Manifold.SobolevH1.ofRealCLM_compLp_negLaplacian`: on its domain, the complexification
  of `Δ⁺ f` is the value of the `H²` realization at the complexification of `f`.

Along the way, the complexification of `-Δ` is shown to be a classical pseudodifferential operator
of order `2`
(`TauCeti.complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators`),
elliptic (`TauCeti.isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami`) and formally
self-adjoint for `dV` (`TauCeti.integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami`), so
that its `H²` realization is symmetric
(`TauCeti.isFormalAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami`).

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in `L²`).
* T. Kato, *Perturbation Theory for Linear Operators*, Chapter VI, §2 (the operator of a closed
  form).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace Distributions

noncomputable section

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

attribute [local instance] Manifold.SobolevH1.instIsContinuousRiemannianBundleOfContMDiffInfty

namespace Manifold.SobolevH1

/-! ### Smooth functions -/

omit [T2Space M] in
/-- The complexification of the value in `L²` of a real smooth function `a` is the class of the
complex smooth function `a`. -/
private theorem ofRealCLM_compLp_toLp_ofSmooth (a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
    (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth a)) =
      ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) (ContMDiffMap.ofReal a) := by
  refine Lp.ext ?_
  rw [toLp_ofSmooth, ContMDiffMap.toL2_apply]
  filter_upwards [(RCLike.ofRealCLM (K := ℂ)).coeFn_compLp (p := 2)
      (ContinuousMap.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) ℝ (a : C(M, ℝ))),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
      (a : C(M, ℝ)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
      ((ContMDiffMap.ofReal a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : C(M, ℂ))]
    with x h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  simp

omit [T2Space M] in
/-- The class of a complex smooth function `u` is the complexification of the value of its real
part plus `i` times the complexification of the value of its imaginary part. -/
private theorem toL2_eq_ofRealCLM_compLp_add
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u =
      (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth (ContMDiffMap.re u))) +
        Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth (ContMDiffMap.im u))) := by
  conv_lhs => rw [← ContMDiffMap.ofReal_re_add_I_smul_im u]
  rw [map_add, map_smul, ofRealCLM_compLp_toLp_ofSmooth, ofRealCLM_compLp_toLp_ofSmooth]

/-- The value of `-Δ a` in `L²`, for a real smooth `a`, is `Δ⁺` applied to the value of `a`. -/
private theorem toLp_ofSmooth_neg_smoothLaplaceBeltrami
    (a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
    toLp (ofSmooth ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) a)) =
      negLaplacian 𝓘(ℝ, CoordinateSpace n) M
        ⟨toLp (ofSmooth a), toLp_ofSmooth_mem_domain_negLaplacian a⟩ := by
  rw [negLaplacian_toLp_ofSmooth, LinearMap.neg_apply, map_neg, map_neg]

/-- **`-Δ` is symmetric on real smooth functions**, for the `L²` inner product of the Riemannian
volume. -/
private theorem inner_toLp_ofSmooth_neg_smoothLaplaceBeltrami
    (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
    ⟪toLp (ofSmooth ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) a)),
        toLp (ofSmooth b)⟫_ℝ =
      ⟪toLp (ofSmooth a),
        toLp (ofSmooth ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) b))⟫_ℝ := by
  rw [toLp_ofSmooth_neg_smoothLaplaceBeltrami, toLp_ofSmooth_neg_smoothLaplaceBeltrami]
  exact (isSelfAdjoint_negLaplacian (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)).isFormalAdjoint
    _ ⟨_, toLp_ofSmooth_mem_domain_negLaplacian (I := 𝓘(ℝ, CoordinateSpace n)) b⟩

omit [T2Space M] in
/-- The class of the complexification of `-Δ` applied to a complex smooth function `u`, through the
real and imaginary parts of `u`. -/
private theorem toL2_complexifyLinearMap_neg_smoothLaplaceBeltrami
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) u) =
      (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth
          ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) (ContMDiffMap.re u)))) +
        Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth
          ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) (ContMDiffMap.im u)))) := by
  rw [ContMDiffMap.complexifyLinearMap_apply, map_add, map_smul,
    ofRealCLM_compLp_toLp_ofSmooth, ofRealCLM_compLp_toLp_ofSmooth]

omit [T2Space M] in
/-- **A real weak solution of `-Δ f = g` is a complex one.** If `⟪f, -Δ a⟫ = ⟪g, a⟫` for every real
smooth `a`, then the complexifications satisfy the same identity against every complex smooth
function. -/
private theorem inner_ofRealCLM_compLp_toL2_complexifyLinearMap
    {f g : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)}
    (hfg : ∀ a, ⟪f, toLp (ofSmooth ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) a))⟫_ℝ =
      ⟪g, toLp (ofSmooth a)⟫_ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⟪(RCLike.ofRealCLM (K := ℂ)).compLp f,
      ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) u)⟫_ℂ =
      ⟪(RCLike.ofRealCLM (K := ℂ)).compLp g,
        ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u⟫_ℂ := by
  rw [toL2_complexifyLinearMap_neg_smoothLaplaceBeltrami, toL2_eq_ofRealCLM_compLp_add u]
  simp only [inner_add_right, inner_smul_right, Lp.inner_ofRealCLM_compLp, hfg]

end Manifold.SobolevH1

/-! ### The complexified Laplace–Beltrami operator -/

open Manifold.SobolevH1 in
/-- **The complexification of `-Δ` is formally self-adjoint** for the Riemannian volume. -/
theorem integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami
    (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∫ x, ⟪ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) u x,
        v x⟫_ℂ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M =
      ∫ x, ⟪u x,
        ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) v x⟫_ℂ
          ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
  rw [← ContMDiffMap.inner_toL2, ← ContMDiffMap.inner_toL2,
    toL2_complexifyLinearMap_neg_smoothLaplaceBeltrami,
    toL2_complexifyLinearMap_neg_smoothLaplaceBeltrami, toL2_eq_ofRealCLM_compLp_add u,
    toL2_eq_ofRealCLM_compLp_add v]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Lp.inner_ofRealCLM_compLp, inner_toLp_ofSmooth_neg_smoothLaplaceBeltrami]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The complexification of `-Δ` is a classical pseudodifferential operator of order `2`. -/
theorem complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators :
    ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) ∈
      classicalPseudodifferentialOperators (n := n) (M := M) 2 := by
  simpa using complexifyLinearMap_mem_classicalPseudodifferentialOperators
    (neg_mem (smoothLaplaceBeltrami_mem_differentialOperators_two
      (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The complexification of `-Δ` is elliptic of order `2`. -/
theorem isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami :
    IsClassicalElliptic 2
      (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) := by
  simpa using (isLaplaceType_neg_smoothLaplaceBeltrami (I := 𝓘(ℝ, CoordinateSpace n))
    (M := M)).isClassicalElliptic_complexifyLinearMap

variable [NeZero n] {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)

omit [NeZero n] in
/-- The `H²` realization of the complexification of `-Δ` is formally self-adjoint. -/
theorem isFormalAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).IsFormalAdjoint
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two) :=
  isFormalAdjoint_chartSobolevRealization _ hc ψ hψ _ _
    complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators
    complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators
    integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami

/-! ### The two realizations of the Laplacian -/

namespace Manifold.SobolevH1

/-- **The form realization lies in the `H²` realization.** If `Δ⁺ f = g`, then the
complexification of `f` lies in `H²(M)` and the `H²` realization of `-Δ` sends it to the
complexification of `g`. -/
private theorem mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian
    {f g : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)}
    (h : (f, g) ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).graph) :
    ((RCLike.ofRealCLM (K := ℂ)).compLp f, (RCLike.ofRealCLM (K := ℂ)).compLp g) ∈
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).graph := by
  obtain ⟨⟨f, hf⟩, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
  -- `f` is a weak solution of `-Δ f = Δ⁺ f`, also against complex test functions.
  have hweak := inner_ofRealCLM_compLp_toL2_complexifyLinearMap (n := n) (M := M) fun a ↦ by
    rw [toLp_ofSmooth_neg_smoothLaplaceBeltrami]
    exact ((isSelfAdjoint_negLaplacian (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)).isFormalAdjoint
      ⟨f, hf⟩ ⟨_, toLp_ofSmooth_mem_domain_negLaplacian a⟩).symm
  -- By elliptic regularity, the complexification of `f` lies in `H²(M)`.
  obtain ⟨x, hx⟩ := IsClassicalElliptic.exists_chartSobolevToLp_eq_of_forall_inner_eq
    hasSmoothPositiveDensity_riemannianVolume hc ψ hψ zero_le_two
    isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami
    (by simpa only [ContMDiffMap.toL2_apply] using hweak)
  have hdom := (mem_domain_chartSobolevRealization_iff hasSmoothPositiveDensity_riemannianVolume hc
    ψ hψ (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
    zero_le_two).2 ⟨x, hx⟩
  refine (LinearPMap.mem_graph_iff _).2 ⟨⟨_, hdom⟩, rfl, ext_inner_right ℂ fun w ↦ ?_⟩
  -- Both sides have the same inner products with the classes of smooth functions, which are dense.
  refine (ContMDiffMap.denseRange_toL2 (I := 𝓘(ℝ, CoordinateSpace n))
    (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  have hsymm := isFormalAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami hc ψ hψ
    ⟨_, hdom⟩ ⟨_, toLp_mem_domain_chartSobolevRealization _ hc ψ hψ _ _ u⟩
  rw [chartSobolevRealization_toLp _ hc ψ hψ _ _
    complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators u]
    at hsymm
  simp only [ContMDiffMap.toL2_apply] at hweak ⊢
  exact hsymm.trans (hweak u)

/-- **The `H²` realization lies in the form realization.** If the complexification of `f` lies in
`H²(M)`, then `f` lies in the domain of `Δ⁺`, and `Δ⁺ f` is the real part of the value of the `H²`
realization of `-Δ` at the complexification of `f`. -/
private theorem mem_graph_negLaplacian_reCLM_compLp
    {f : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)}
    (hf : (RCLike.ofRealCLM (K := ℂ)).compLp f ∈ (chartSobolevRealization
      hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).domain) :
    (f, (RCLike.reCLM (K := ℂ)).compLp (chartSobolevRealization
      hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two ⟨_, hf⟩)) ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).graph := by
  set T := chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
    (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
    zero_le_two
  -- For `h` in the domain of `Δ⁺`, `⟪Δ⁺ h, f⟫ = Re ⟪h, T f⟫`, by the symmetry of `T`.
  have hadj (h : (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).domain) :
      ⟪(RCLike.reCLM (K := ℂ)).compLp (T ⟨_, hf⟩), (h : Lp ℝ 2 _)⟫_ℝ =
        ⟪f, negLaplacian 𝓘(ℝ, CoordinateSpace n) M h⟫_ℝ := by
    obtain ⟨⟨_, hh⟩, hh₁, hh₂⟩ := (LinearPMap.mem_graph_iff _).1
      (mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ
        ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).mem_graph h))
    have hsymm := isFormalAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami hc ψ hψ
      ⟨_, hh⟩ ⟨_, hf⟩
    simp only at hh₁ hh₂
    subst hh₁
    rw [hh₂, Lp.inner_ofRealCLM_compLp] at hsymm
    rw [real_inner_comm, ← Lp.re_inner_ofRealCLM_compLp, ← hsymm, RCLike.ofReal_re,
      real_inner_comm]
  have hmem : f ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hadj⟩
  have hval := LinearPMap.adjoint_apply_eq isSelfAdjoint_negLaplacian.dense_domain ⟨f, hmem⟩ hadj
  have hgraph := ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).adjoint.mem_graph_iff
    (x := (f, (RCLike.reCLM (K := ℂ)).compLp (T ⟨_, hf⟩)))).2 ⟨⟨f, hmem⟩, rfl, hval⟩
  rwa [LinearPMap.isSelfAdjoint_def.1 isSelfAdjoint_negLaplacian] at hgraph

/-- **The form realization of the Laplacian is its `H²` realization.** On a closed manifold
modelled on `ℝⁿ`, `n ≠ 0`, with a smooth Riemannian metric, a pair `(f, g)` of real `L²` functions
lies on the graph of `Δ⁺`, the operator of the Dirichlet form, exactly when the pair of their
complexifications lies on the graph of the realization of the complexified operator `-Δ` with
domain the Sobolev space `H²(M)` of a chart partition. -/
theorem mem_graph_negLaplacian_iff_mem_graph_chartSobolevRealization
    {f g : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    (f, g) ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).graph ↔
      ((RCLike.ofRealCLM (K := ℂ)).compLp f, (RCLike.ofRealCLM (K := ℂ)).compLp g) ∈
        (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).graph := by
  refine ⟨mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ, fun h ↦ ?_⟩
  obtain ⟨⟨_, hf⟩, hf₁, hf₂⟩ := (LinearPMap.mem_graph_iff _).1 h
  simp only at hf₁ hf₂
  subst hf₁
  have hgraph := mem_graph_negLaplacian_reCLM_compLp hc ψ hψ hf
  rwa [hf₂, Lp.reCLM_compLp_ofRealCLM_compLp] at hgraph

/-- **The domain of the Laplacian is `H²`.** On a closed manifold modelled on `ℝⁿ`, `n ≠ 0`, with a
smooth Riemannian metric, a real `L²` function lies in the domain of `Δ⁺`, the operator of the
Dirichlet form, exactly when its complexification lies in the Sobolev space `H²(M)` of a chart
partition. -/
theorem mem_domain_negLaplacian_iff_exists_chartSobolevToLp_eq
    {f : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    f ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).domain ↔
      ∃ x : chartSobolevSpace hc ψ 2, chartSobolevToLp (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        hc ψ hasSmoothPositiveDensity_riemannianVolume hψ zero_le_two x =
          (RCLike.ofRealCLM (K := ℂ)).compLp f := by
  rw [← mem_domain_chartSobolevRealization_iff hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
    (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
    zero_le_two]
  refine ⟨fun hf ↦ LinearPMap.mem_domain_of_mem_graph
    (mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ
      ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).mem_graph ⟨f, hf⟩)),
    fun hf ↦ LinearPMap.mem_domain_of_mem_graph (mem_graph_negLaplacian_reCLM_compLp hc ψ hψ hf)⟩

/-- **The Laplacian on its domain is the `H²` realization.** For `f` in the domain of `Δ⁺`, the
complexification of `Δ⁺ f` is the value at the complexification of `f` of the realization of the
complexified operator `-Δ` with domain `H²(M)`. -/
theorem ofRealCLM_compLp_negLaplacian (f : (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).domain) :
    (RCLike.ofRealCLM (K := ℂ)).compLp (negLaplacian 𝓘(ℝ, CoordinateSpace n) M f) =
      chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two ⟨(RCLike.ofRealCLM (K := ℂ)).compLp f,
          (mem_domain_chartSobolevRealization_iff _ hc ψ hψ _ _).2
            ((mem_domain_negLaplacian_iff_exists_chartSobolevToLp_eq hc ψ hψ).1 f.property)⟩ :=
  (LinearPMap.mem_graph_snd_inj _
    (mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ
      ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).mem_graph f))
    (LinearPMap.mem_graph _ _) rfl)

end Manifold.SobolevH1

end TauCeti
