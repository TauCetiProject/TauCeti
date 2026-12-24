/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The rough Laplacian of a connection

Let `∇` be a connection on a vector bundle `V` over a Riemannian manifold `M`, and `∇ᵀ` a
connection on the tangent bundle. The **rough Laplacian** (or connection Laplacian, Bochner
Laplacian) of a smooth section `σ` is the negative metric trace of its second covariant
derivative,

`∇*∇ σ = -tr_g ∇²σ = -∑ᵢ ∇²σ(eᵢ, eᵢ)`,

for any orthonormal basis `eᵢ` of the tangent space. Its principal symbol is `-|ξ|²_g` times
the identity in the geometric convention, equivalently `|ξ|²_g` in the Fourier convention: this
file computes the double commutator with multiplication by functions,

`[[∇*∇, f], g] σ = ∇*∇(f g σ) - f ∇*∇(g σ) - g ∇*∇(f σ) + f g ∇*∇ σ = -2 ⟪grad f, grad g⟫ σ`,

so `(1/2!) [[∇*∇, f], f] = -|df|²_g`. When `∇ᵀ` is the Levi-Civita connection, it also proves
the Leibniz rule `∇*∇(f σ) = f ∇*∇ σ - 2 ∇_{grad f} σ - (Δ f) σ`, where `Δ = div ∘ grad` is
`TauCeti.Manifold.laplaceBeltrami`. For the canonical flat connection on the trivial line bundle
this gives `∇*∇ f = -Δ f`. A section whose covariant derivative has rank one,
`∇_v σ = ⟪B, v⟫ τ` for a vector field `B` and a section `τ`, has
`∇*∇ σ = -(div B) τ - ∇_B τ`; this computes the rough Laplacian on a line with a unitary frame,
where the connection is `d + i b` for a real one-form `b`.

The trace is the metric trace `LinearMap.BilinMap.metricTrace` of the vector-valued bilinear map
`∇²σ`, its contraction against the canonical covariant tensor, so the definition involves no choice
of basis.

## Main definitions and results

* `CovariantDerivative.roughLaplacian`: the rough Laplacian `∇*∇ σ` at a point.
* `CovariantDerivative.roughLaplacian_def`: it is the negative metric trace of `∇²σ`.
* `CovariantDerivative.roughLaplacian_eq_sum`: its value in an orthonormal basis.
* `CovariantDerivative.roughLaplacian_eq_zero_of_apply_eq_zero`: parallel sections have zero rough
  Laplacian.
* `CovariantDerivative.roughLaplacian_smul_smul_sub`: the double commutator of `∇*∇` with
  multiplication by two functions is `-2 ⟪grad f, grad g⟫ σ`.
* `CovariantDerivative.roughLaplacian_smul`: the Leibniz rule for the rough Laplacian of the
  Levi-Civita second covariant derivative.
* `CovariantDerivative.roughLaplacian_sub_smul_of_parallel`: subtracting `f • G` for parallel `G`
  adds `(Δ f) • G` to the positive rough Laplacian.
* `CovariantDerivative.roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul`: if
  `∇σ = ⟪B, ·⟫ ⊗ τ`, then `∇*∇ σ = -(div B) τ - ∇_B τ`.
* `CovariantDerivative.roughLaplacian_eq_of_apply_eq_inner_smul`: for smooth sections rotated into
  each other along a vector field `Y`, `∇σ = ⟪Y, ·⟫ τ` and `∇τ = -⟪Y, ·⟫ σ`, the rough Laplacian is
  `∇*∇ σ = ‖Y‖² σ - (div Y) τ`.
* `CovariantDerivative.roughLaplacian_trivial`: on the trivial line bundle, `∇*∇ f = -Δ f`.
* `CovariantDerivative.roughLaplacian_eq_neg_laplaceBeltrami_sub_add`: the rough Laplacian of a
  smooth connection `∇` on the trivial line, `∇*∇ f = -Δ f - 2 ω(grad f) + f ∇*∇ 1` for `ω = ∇ 1`.
* `CovariantDerivative.roughLaplacian_trivialAddInner`: the rough Laplacian of the connection
  `d + ⟪Y, ·⟫`, `∇*∇ f = -Δ f - 2 df(Y) - (div Y + ‖Y‖²) f`.

## References

* P. Gilkey, *The spectral geometry of operators of Dirac and Laplace type*, §2 (the rough
  Laplacian and operators of Laplace type).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (the second covariant derivative and traces).
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {σ : Π y : M, V y} {f g : M → ℝ}

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **rough Laplacian** `∇*∇ σ = -tr_g ∇²σ` of a section `σ` at `x`: the negative metric
trace of the second covariant derivative of `σ` for the connections `∇` on `V` and `∇ᵀ` on the
tangent bundle. In an orthonormal basis it is `-∑ᵢ ∇²σ(eᵢ, eᵢ)` (`roughLaplacian_eq_sum`). It is
zero when `σ` is not smooth. -/
def roughLaplacian (σ : Π y : M, V y) (x : M) : V x :=
  -LinearMap.BilinMap.metricTrace (cov.secondCovariantDerivative covT σ x)

/-- The rough Laplacian is the negative metric trace of the second covariant derivative. -/
theorem roughLaplacian_def (σ : Π y : M, V y) (x : M) :
    cov.roughLaplacian covT σ x =
      -LinearMap.BilinMap.metricTrace (cov.secondCovariantDerivative covT σ x) :=
  (rfl)

/-- The rough Laplacian only depends on the values of the connection on smooth sections. -/
theorem roughLaplacian_congr (cov' : _root_.CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov' ∞]
    (h : ∀ τ : Π y : M, V y, CMDiff ∞ (T% τ) → cov τ = cov' τ) :
    cov.roughLaplacian covT σ = cov'.roughLaplacian covT σ := by
  funext x
  rw [roughLaplacian_def, roughLaplacian_def, secondCovariantDerivative_congr cov covT cov' h]

/-- The rough Laplacian in an orthonormal basis: `∇*∇ σ = -∑ᵢ ∇²σ(eᵢ, eᵢ)`. -/
theorem roughLaplacian_eq_sum (σ : Π y : M, V y) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.roughLaplacian covT σ x = -∑ i, cov.secondCovariantDerivative covT σ x (b i) (b i) := by
  rw [roughLaplacian_def, LinearMap.BilinMap.metricTrace_eq_sum _ b]

/-- The rough Laplacian of a section which is not smooth is zero. -/
@[simp]
theorem roughLaplacian_of_not_contMDiff (hσ : ¬CMDiff ∞ (T% σ)) (x : M) :
    cov.roughLaplacian covT σ x = 0 := by
  simp [roughLaplacian_def, hσ]

/-- The rough Laplacian of the zero section is zero. -/
@[simp]
theorem roughLaplacian_zero (x : M) :
    cov.roughLaplacian covT (0 : Π y : M, V y) x = 0 := by
  simp [roughLaplacian_def]

/-- The rough Laplacian is additive on smooth sections. -/
theorem roughLaplacian_add {τ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ))
    (x : M) :
    cov.roughLaplacian covT (σ + τ) x =
      cov.roughLaplacian covT σ x + cov.roughLaplacian covT τ x := by
  simp only [roughLaplacian_def, secondCovariantDerivative_add cov covT hσ hτ x, map_add,
    neg_add]

/-- The rough Laplacian commutes with multiplication of a section by a constant. -/
@[simp]
theorem roughLaplacian_const_smul (c : ℝ) (x : M) :
    cov.roughLaplacian covT (c • σ) x = c • cov.roughLaplacian covT σ x := by
  simp only [roughLaplacian_def, secondCovariantDerivative_const_smul cov covT c x, map_smul,
    smul_neg]

/-- The rough Laplacian commutes with negation of a section. -/
@[simp]
theorem roughLaplacian_neg (x : M) :
    cov.roughLaplacian covT (-σ) x = -cov.roughLaplacian covT σ x := by
  rw [← neg_one_smul ℝ σ, roughLaplacian_const_smul, neg_one_smul]

/-- The rough Laplacian commutes with differences of smooth sections. -/
theorem roughLaplacian_sub {τ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ))
    (x : M) :
    cov.roughLaplacian covT (σ - τ) x =
      cov.roughLaplacian covT σ x - cov.roughLaplacian covT τ x := by
  have hτ' : CMDiff ∞ (T% (-τ)) := by
    simpa using (hτ.const_smul_section (a := (-1 : ℝ)) :)
  rw [sub_eq_add_neg, roughLaplacian_add cov covT hσ hτ' x, roughLaplacian_neg cov covT x,
    sub_eq_add_neg]

/-- The rough Laplacian of a parallel section is zero: `∇σ = 0` implies `∇*∇ σ = 0`. For a section
which is not smooth this is the junk value of the rough Laplacian. -/
theorem roughLaplacian_eq_zero_of_apply_eq_zero (h : cov σ = 0) :
    cov.roughLaplacian covT σ = 0 := by
  funext x
  by_cases hσ : CMDiff ∞ (T% σ)
  swap
  · exact cov.roughLaplacian_of_not_contMDiff covT hσ x
  rw [cov.roughLaplacian_eq_sum covT σ x (stdOrthonormalBasis ℝ _)]
  refine neg_eq_zero.2 (Finset.sum_eq_zero fun i _ ↦ ?_)
  obtain ⟨W, hW, hWx⟩ := exists_contMDiff_section_eq I E ∞ (stdOrthonormalBasis ℝ _ i)
  have hW0 : (fun y ↦ cov σ y (W y)) = 0 := funext fun y ↦ by simp [h]
  rw [← hWx, cov.secondCovariantDerivative_apply covT hσ x hW, hW0]
  simp [h]

/-- **The principal symbol of the rough Laplacian.** For smooth functions `f`, `g` and a smooth
section `σ`, the double commutator of `∇*∇` with multiplication by `f` and `g` is
`∇*∇(f g σ) - f ∇*∇(g σ) - g ∇*∇(f σ) + f g ∇*∇ σ = -2 ⟪grad f, grad g⟫ σ`.
This computes the geometric principal symbol of `∇*∇` as `-|ξ|²_g` times the identity. -/
theorem roughLaplacian_smul_smul_sub (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hσ : CMDiff ∞ (T% σ)) (x : M) :
    cov.roughLaplacian covT (f • g • σ) x - f x • cov.roughLaplacian covT (g • σ) x -
        g x • cov.roughLaplacian covT (f • σ) x + (f x * g x) • cov.roughLaplacian covT σ x =
      -(2 * ⟪TauCeti.Manifold.mgradient I f x, TauCeti.Manifold.mgradient I g x⟫) • σ x := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  -- `∑ᵢ df(eᵢ) dg(eᵢ) = ⟪grad f, grad g⟫` by Parseval.
  have hsum : ∑ i, d% f x (b i) * d% g x (b i) =
      ⟪TauCeti.Manifold.mgradient I f x, TauCeti.Manifold.mgradient I g x⟫ := by
    rw [← b.sum_inner_mul_inner]
    simp only [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient_right]
  simp only [roughLaplacian_eq_sum cov covT _ x b, smul_neg, Finset.smul_sum]
  calc _ = -∑ i, (cov.secondCovariantDerivative covT (f • g • σ) x (b i) (b i) -
          f x • cov.secondCovariantDerivative covT (g • σ) x (b i) (b i) -
            g x • cov.secondCovariantDerivative covT (f • σ) x (b i) (b i) +
              (f x * g x) • cov.secondCovariantDerivative covT σ x (b i) (b i)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        abel
    _ = -∑ i, (2 * (d% f x (b i) * d% g x (b i))) • σ x := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [secondCovariantDerivative_smul_smul_sub cov covT hf hg hσ x]
        congr 1
        ring
    _ = _ := by
        rw [← Finset.sum_smul, ← Finset.mul_sum, hsum, neg_smul]

/-- The diagonal case of `roughLaplacian_smul_smul_sub`:
`∇*∇(f² σ) - 2 f ∇*∇(f σ) + f² ∇*∇ σ = -2 |grad f|² σ`, so that
`(1/2!) [[∇*∇, f], f] = -|df|²_g`. -/
theorem roughLaplacian_smul_smul_sub_self (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hσ : CMDiff ∞ (T% σ))
    (x : M) :
    cov.roughLaplacian covT (f • f • σ) x - (2 * f x) • cov.roughLaplacian covT (f • σ) x +
        (f x ^ 2) • cov.roughLaplacian covT σ x =
      -(2 * ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) • σ x := by
  rw [← real_inner_self_eq_norm_sq, ← roughLaplacian_smul_smul_sub cov covT hf hf hσ x]
  module

section LeviCivita

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- In the rough Laplacian of any section, one may replace a Levi-Civita tangent connection
by the canonical Levi-Civita connection for the same Riemannian structure. -/
theorem roughLaplacian_eq_roughLaplacian_leviCivitaConnection
    (hcov : covT.IsLeviCivitaConnection) (x : M) :
    cov.roughLaplacian covT σ x =
      cov.roughLaplacian (leviCivitaConnection I M) σ x := by
  by_cases hσ : CMDiff ∞ (T% σ)
  · let c₀ := leviCivitaConnection I M
    have hS : cov.secondCovariantDerivative covT σ x = cov.secondCovariantDerivative c₀ σ x := by
      refine (eq_secondCovariantDerivative_iff cov _ hσ x _).2 ?_
      intro Y hY u
      have hY' : covT Y x = c₀ Y x :=
        ContinuousLinearMap.ext (IsLeviCivitaConnection.uniqueness I hcov
          (isLeviCivitaConnection_leviCivitaConnection I) (hY.mdifferentiableAt (by simp)))
      rw [secondCovariantDerivative_apply cov covT hσ x hY, hY']
    rw [roughLaplacian_def, roughLaplacian_def, hS]
  · simp [hσ]

/-- **Leibniz rule for the rough Laplacian.** With the Levi-Civita connection on the tangent
bundle, `∇*∇(f σ) = f ∇*∇ σ - 2 ∇_{grad f} σ - (Δ f) σ` for a smooth function `f` and a smooth
section `σ`, where `Δ = div ∘ grad` is the Laplace–Beltrami operator. -/
theorem roughLaplacian_smul (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hσ : CMDiff ∞ (T% σ)) (x : M) :
    cov.roughLaplacian (leviCivitaConnection I M) (f • σ) x =
      f x • cov.roughLaplacian (leviCivitaConnection I M) σ x -
        (2 : ℝ) • cov σ x (TauCeti.Manifold.mgradient I f x) -
          TauCeti.Manifold.laplaceBeltrami I f x • σ x := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  -- Each diagonal term of `∇²(f σ)` is computed with a smooth extension `Y` of `b i`, and its
  -- scalar coefficient is the Hessian of `f`.
  have hterm (i) : cov.secondCovariantDerivative (leviCivitaConnection I M) (f • σ) x (b i) (b i) =
      f x • cov.secondCovariantDerivative (leviCivitaConnection I M) σ x (b i) (b i) +
        (2 * d% f x (b i)) • cov σ x (b i) +
          TauCeti.Manifold.hessian I f x (b i) (b i) • σ x := by
    obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    obtain ⟨X, -, hX⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    have hS := secondCovariantDerivative_smul_apply cov (leviCivitaConnection I M) hf hσ x hY
      (b i)
    have hH := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := I) x
      (hf.contMDiffAt.of_le (by simp)) X Y (hY.mdifferentiable (by simp) x)
    rw [hX, hYx] at hH
    rw [hYx] at hS
    rw [hS, hH]
    module
  -- `∑ᵢ df(eᵢ) ∇_{eᵢ} σ = ∇_{grad f} σ`: the metric trace of the rank-one map
  -- `(v, w) ↦ ⟪grad f, v⟫ • ∇_w σ`.
  have hgrad : ∑ i, d% f x (b i) • cov σ x (b i) =
      cov σ x (TauCeti.Manifold.mgradient I f x) := by
    rw [← ContinuousLinearMap.coe_coe (cov σ x),
      ← LinearMap.BilinMap.metricTrace_innerₗ_smulRight,
      ← TauCeti.Manifold.toLinearMap_mvfderiv_eq_innerₗ_mgradient,
      LinearMap.BilinMap.metricTrace_eq_sum _ b]
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
  rw [roughLaplacian_eq_sum cov _ _ x b, roughLaplacian_eq_sum cov _ _ x b,
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I f x b, ← hgrad]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, mul_smul,
    smul_neg]
  module

/-- Subtracting a scalar function times a parallel section adds its scalar Laplacian times that
section to the positive rough Laplacian. -/
theorem roughLaplacian_sub_smul_of_parallel (hcov : covT.IsLeviCivitaConnection)
    {B G : Π y : M, V y} (hB : CMDiff ∞ (T% B)) (hG : CMDiff ∞ (T% G)) (hpar : cov G = 0)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    cov.roughLaplacian covT (B - f • G) x =
      cov.roughLaplacian covT B x + TauCeti.Manifold.laplaceBeltrami I f x • G x := by
  rw [roughLaplacian_eq_roughLaplacian_leviCivitaConnection cov covT (σ := B - f • G) hcov,
    roughLaplacian_eq_roughLaplacian_leviCivitaConnection cov covT (σ := B) hcov,
    roughLaplacian_sub _ _ hB (hf.smul_section hG), roughLaplacian_smul _ hf hG,
    cov.roughLaplacian_eq_zero_of_apply_eq_zero (leviCivitaConnection I M) hpar, hpar]
  simp only [Pi.zero_apply, zero_apply, smul_zero, sub_zero, zero_sub, sub_neg_eq_add]

/-- If `∇_v σ = ⟪Y, v⟫ τ`, then, with the Levi-Civita connection on the tangent bundle, the
diagonal second covariant derivative is `∇²σ(e, e) = ⟪∇_e Y, e⟫ τ + ⟪Y, e⟫ ∇_e τ`. -/
private theorem secondCovariantDerivative_apply_self_of_apply_eq_inner_smul
    (hσ : CMDiff ∞ (T% σ)) {τ : Π y : M, V y} {Y : Π y : M, TangentSpace I y} {x : M}
    (hτ : MDiffAt (T% τ) x) (hY : MDiffAt (T% Y) x)
    (hσY : ∀ y v, cov σ y v = ⟪Y y, v⟫ • τ y) (e : TangentSpace I x) :
    cov.secondCovariantDerivative (leviCivitaConnection I M) σ x e e =
      ⟪leviCivitaConnection I M Y x e, e⟫ • τ x + ⟪Y x, e⟫ • cov τ x e := by
  obtain ⟨W, hW, hWx⟩ := exists_contMDiff_section_eq I E ∞ e
  have hWd : MDiffAt (T% W) x := hW.mdifferentiable (by simp) x
  have hS := cov.secondCovariantDerivative_apply (leviCivitaConnection I M) hσ x hW e
  -- The section `y ↦ ∇_{W y} σ` is `⟪Y, W⟫ τ`.
  have hfun : (fun y ↦ cov σ y (W y)) = (fun y ↦ ⟪Y y, W y⟫) • τ := by
    funext y
    simp only [hσY, Pi.smul_apply']
  have hφd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ⟪Y y, W y⟫) x :=
    MDifferentiableAt.inner_bundle (F := E) (E := fun y : M ↦ TangentSpace I y) hY hWd
  have hLC := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E e) hY hWd
  simp only [FiberBundle.extend_apply_self] at hLC
  rw [hfun, cov.isCovariantDerivativeOnUniv.leibniz_apply hτ hφd, hσY] at hS
  rw [hWx] at hS hLC
  rw [hS, hLC]
  module

/-- **The rough Laplacian of a section with a derivative of rank one.** With the Levi-Civita
connection on the tangent bundle, if `∇_v σ = ⟪B, v⟫ τ` for every tangent vector `v`, where the
vector field `B` and the section `τ` are differentiable at `x`, then
`∇*∇ σ = -(div B) τ - ∇_B τ` at `x`. -/
theorem roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul (hσ : CMDiff ∞ (T% σ))
    {B : Π y : M, TangentSpace I y} {τ : Π y : M, V y} {x : M} (hB : MDiffAt (T% B) x)
    (hτ : MDiffAt (T% τ) x) (h : ∀ y v, cov σ y v = ⟪B y, v⟫ • τ y) :
    cov.roughLaplacian (leviCivitaConnection I M) σ x =
      -TauCeti.Manifold.divergence I B x • τ x - cov τ x (B x) := by
  set covT := leviCivitaConnection I M
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  -- Each diagonal term is `∇²σ(eᵢ, eᵢ) = ⟪∇_{eᵢ} B, eᵢ⟫ τ + ⟪B, eᵢ⟫ ∇_{eᵢ} τ`.
  have hterm (i) : cov.secondCovariantDerivative covT σ x (b i) (b i) =
      ⟪covT B x (b i), b i⟫ • τ x + ⟪B x, b i⟫ • cov τ x (b i) :=
    cov.secondCovariantDerivative_apply_self_of_apply_eq_inner_smul hσ hτ hB h (b i)
  rw [roughLaplacian_eq_sum cov covT _ x b, TauCeti.Manifold.divergence_eq_sum_inner I _ x b]
  -- `∑ᵢ ⟪B, eᵢ⟫ ∇_{eᵢ} τ = ∇_B τ`, by expanding `B` in the basis.
  have hB' : ∑ i, ⟪B x, b i⟫ • cov τ x (b i) = cov τ x (B x) := by
    conv_rhs => rw [← b.sum_repr' (B x)]
    simp only [map_sum, map_smul, real_inner_comm (b _) (B x)]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, hB', covT]
  module

/-- **The rough Laplacian of a rotating pair of sections.** Let `σ` and `τ` be smooth sections
which the connection rotates into each other along a vector field `Y`,

`∇_v σ = ⟪Y, v⟫ τ`,   `∇_v τ = -⟪Y, v⟫ σ`,

as `u` and `J u` do on a complex line with the connection `d + i ⟪Y, ·⟫` in the frame `u`. Then,
with the Levi-Civita connection on the tangent bundle, `∇*∇ σ = ‖Y‖² σ - (div Y) τ`. -/
theorem roughLaplacian_eq_of_apply_eq_inner_smul (hσ : CMDiff ∞ (T% σ))
    {τ : Π y : M, V y} {Y : Π y : M, TangentSpace I y} {x : M} (hτ : MDiffAt (T% τ) x)
    (hY : MDiffAt (T% Y) x)
    (hσY : ∀ y v, cov σ y v = ⟪Y y, v⟫ • τ y) (hτY : ∀ v, cov τ x v = -(⟪Y x, v⟫ • σ x)) :
    cov.roughLaplacian (leviCivitaConnection I M) σ x =
      ‖Y x‖ ^ 2 • σ x - TauCeti.Manifold.divergence I Y x • τ x := by
  rw [roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul cov hσ hY hτ hσY, hτY,
    real_inner_self_eq_norm_sq]
  module

/-- **The rough Laplacian of a function.** For the canonical flat connection on the trivial line
bundle and the Levi-Civita connection on the tangent bundle, the rough Laplacian of a smooth
function is minus its Laplace–Beltrami operator: `∇*∇ f = -Δ f`. -/
theorem roughLaplacian_trivial (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    (trivial (I := I) (M := M) ℝ).roughLaplacian (leviCivitaConnection I M) f x =
      -TauCeti.Manifold.laplaceBeltrami I f x := by
  -- Write `f` as `f • 1`; the constant section `1` is parallel, so only `-(Δ f) • 1` survives.
  set one : Π y : M, Trivial M ℝ y := fun _ ↦ (1 : ℝ)
  have hone : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun y ↦ (⟨y, one y⟩ : TotalSpace ℝ (Trivial M ℝ))) :=
    fun y ↦ by
      simp only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply]
      exact contMDiffAt_const
  have hpar (y : M) : trivial (I := I) ℝ one y = 0 := by
    simp only [one, trivial_apply, mvfderiv_const]
  have hsecond : (trivial (I := I) (M := M) ℝ).secondCovariantDerivative
      (leviCivitaConnection I M) one x = 0 := by
    refine ((eq_secondCovariantDerivative_iff _ _ hone x 0).2 fun Y _ u ↦ ?_).symm
    simp only [one, trivial_apply, mvfderiv_const, zero_apply, LinearMap.zero_apply, sub_zero]
    -- What remains is the derivative of the zero section, whose values lie in the fibres
    -- `Trivial M ℝ y`; these are `ℝ` only up to unfolding `Bundle.Trivial`, so `mvfderiv_const`
    -- applies by definitional unfolding rather than by rewriting.
    exact ((DFunLike.congr_fun (mvfderiv_const (I := I) (x := x) (0 : ℝ)) u).trans
      (zero_apply u)).symm
  have hf1 : f • one = f := by
    funext y
    simp [one]
  have h := roughLaplacian_smul (trivial (I := I) (M := M) ℝ) hf hone x
  rw [hf1] at h
  rw [h, roughLaplacian_def, hsecond, hpar]
  simp [one]

/-- **The rough Laplacian on the trivial line.** For a smooth connection `∇` on the trivial line
bundle with connection form `ω = ∇ 1`, and the Levi-Civita connection on the tangent bundle,
`∇*∇ f = -Δ f - 2 ω(grad f) + f ∇*∇ 1` for every smooth function `f`. -/
theorem roughLaplacian_eq_neg_laplaceBeltrami_sub_add
    (cov : CovariantDerivative I ℝ (Bundle.Trivial M ℝ)) [ContMDiffCovariantDerivative cov ∞]
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    cov.roughLaplacian (leviCivitaConnection I M) f x =
      -TauCeti.Manifold.laplaceBeltrami I f x -
        2 * cov (1 : M → ℝ) x (TauCeti.Manifold.mgradient I f x) +
        f x * cov.roughLaplacian (leviCivitaConnection I M) (1 : M → ℝ) x := by
  have h := cov.roughLaplacian_smul hf (σ := (1 : M → ℝ)) (Trivial.contMDiff_mk_const 1) x
  rw [Trivial.smul_one] at h
  rw [h]
  simp only [smul_eq_mul, Pi.one_apply, mul_one]
  ring

end LeviCivita

section TrivialAddInner

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The rough Laplacian of the constant function `1` for `d + ⟪Y, ·⟫` is `-(div Y + ‖Y‖²)`. -/
theorem roughLaplacian_trivialAddInner_one (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) :
    (trivialAddInner (Y : Π x : M, TangentSpace I x)).roughLaplacian
        (leviCivitaConnection I M) (1 : M → ℝ) x =
      -(TauCeti.Manifold.divergence I Y x + ⟪Y x, Y x⟫) := by
  have hYd : MDiffAt (T% (Y : Π x : M, TangentSpace I x)) x :=
    (Y.contMDiff x).mdifferentiableAt (by simp)
  have h1 := Trivial.contMDiff_mk_const (I := I) (B := M) (n := ∞) (1 : ℝ)
  -- `∇_v 1 = ⟪Y, v⟫ • 1`, a derivative of rank one.
  rw [roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul _ (σ := (1 : M → ℝ)) h1
    (τ := (1 : M → ℝ)) hYd (h1.mdifferentiableAt (by simp)) fun y v ↦ by
      rw [trivialAddInner_one, innerSL_apply_apply, Pi.one_apply, smul_eq_mul, mul_one],
    trivialAddInner_one, innerSL_apply_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  ring

/-- **The rough Laplacian of `d + ⟪Y, ·⟫`.** With the Levi-Civita connection on the tangent bundle,
`∇*∇ f = -Δ f - 2 df(Y) - (div Y + ‖Y‖²) f` for every smooth function `f`. -/
theorem roughLaplacian_trivialAddInner (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    (trivialAddInner (Y : Π x : M, TangentSpace I x)).roughLaplacian
        (leviCivitaConnection I M) f x =
      -TauCeti.Manifold.laplaceBeltrami I f x - 2 * mvfderiv I f x (Y x) -
        (TauCeti.Manifold.divergence I Y x + ⟪Y x, Y x⟫) * f x := by
  rw [roughLaplacian_eq_neg_laplaceBeltrami_sub_add _ hf, roughLaplacian_trivialAddInner_one,
    trivialAddInner_one, innerSL_apply_apply, TauCeti.Manifold.inner_mgradient_right]
  ring

end TrivialAddInner

end CovariantDerivative
