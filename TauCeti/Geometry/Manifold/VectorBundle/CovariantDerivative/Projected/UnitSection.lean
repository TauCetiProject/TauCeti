/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic

/-!
# The projected connection on the complex line of a unit section

Let `V` be a real vector bundle with fibre inner products and a field `J` of skew-adjoint complex
structures, so that `V` is a Hermitian bundle with multiplication by `i` given by `J`, and let `u`
be a section of unit vectors. The orthogonal projection onto the complex line `ℂ u = ℝ u ⊕ ℝ J u`
is

`P s = ⟪u, s⟫ u + ⟪J u, s⟫ J u`.

For a connection `∇`, the projected connection `∇ᴾ` (`CovariantDerivative.projected`) restricts
to a connection on this line. This file computes it in the frame `(u, J u)`. If `∇` is metric
and `∇ (J u) = J ∇u`, then

`∇ᴾ u = θ ⊗ J u`,   `∇ᴾ (J u) = -θ ⊗ u`

(`CovariantDerivative.projected_apply_self_of_apply_eq_inner_smul_add`,
`CovariantDerivative.projected_apply_apply_self_of_apply_eq_inner_smul_add`), where
`θ(v) = ⟪J u, ∇_v u⟫` is the phase form of `u` (`CovariantDerivative.phaseForm`). Hence, writing a
section of the line as `α u` with `α = f + i g`, that is `f u + g J u`,

`∇ᴾ_v (f u + g J u) = (df(v) - g θ(v)) u + (dg(v) + f θ(v)) J u`

(`CovariantDerivative.projected_smul_add_smul_apply_of_apply_eq_inner_smul_add`): in the frame `u`
the line carries the connection `d + i θ`, and `∇ᴾ (α u) = (dα + i θ α) u`. In particular
`|∇ᴾ_v (α u)| = |dα(v) + i θ(v) α|`
(`CovariantDerivative.norm_projected_smul_add_smul_apply_sq_of_apply_eq_inner_smul_add`), and the
Hilbert–Schmidt norm of `∇ᴾ (α u)` is that of `dα + i θ α`
(`CovariantDerivative.innerCovariantDerivative_projected_smul_add_smul_of_apply_eq_inner_smul_add`).

**Taubes's canonical connection.** In Taubes's analysis of the Seiberg–Witten equations on a
symplectic four-manifold, `u = u₀` is the canonical spinor spanning the trivial summand of
`W⁺ = ℂ ⊕ K⁻¹`, and a solution is written `ψ = α u₀ + β`; its two components satisfy a coupled
system for the projected connection
(`TauCeti.SeibergWitten.roughLaplacian_projected_sub_smul_eq_canonical`). The canonical connection
`A₀` is the connection adapted to `u₀` (`CovariantDerivative.unitSectionConnection`), whose phase
form vanishes. So the projected connection of the canonical connection makes `u₀` and `J u₀`
parallel (`CovariantDerivative.projected_unitSectionConnection_apply_self_eq_zero`,
`CovariantDerivative.projected_unitSectionConnection_apply_apply_self_eq_zero`): on the canonical
line, `A₀` is the trivial connection in the frame `u₀`. For the spin connection of `A₀ + 2 i b`,
the twist `∇' + b ⊗ J` of the adapted connection `∇'`, the phase form of `u₀` is `b`, so that
`∇ᴾ u₀ = b ⊗ J u₀` and `∇ᴾ (J u₀) = -b ⊗ u₀`
(`CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_self`,
`CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_apply_self`), and

`∇ᴾ (α u₀) = (dα + i b α) u₀ = (∇_b α) u₀`

(`CovariantDerivative.projected_addOneForm_unitSectionConnection_smul_add_smul_apply`): the
canonical component of the projected connection is the covariant derivative `∇_a α` of the
coefficient `α`, for the connection `a = i b` on the twisting line, the form in which Taubes
states his bounds. For the canonical connection itself the projected rough Laplacian on the
canonical line is the scalar Laplacian of the coefficients,
`∇ᴾ*∇ᴾ (f u₀ + g J u₀) = -(Δ f) u₀ - (Δ g) J u₀`
(`CovariantDerivative.roughLaplacian_projected_unitSectionConnection_smul_add_smul`), with the
Laplace–Beltrami operator `Δ = div ∘ grad`.

**The magnetic Laplacian.** For the twisted connection `∇'' = ∇' + b ⊗ J`, the frame rotates along
the metric dual `b♯` of `b`: `∇''ᴾ_v u₀ = b(v) J u₀` and `∇''ᴾ_v (J u₀) = -b(v) u₀`. A section
with a derivative of rank one, `∇_v σ = ⟪B, v⟫ τ`, has rough Laplacian `-(div B) τ - ∇_B τ`
(`CovariantDerivative.roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul`), so the
rough Laplacian of the rotating pair is `‖b♯‖² u₀ - (div b♯) J u₀`, and with the Leibniz rule this
gives the projected rough Laplacian on the canonical line,

`∇''ᴾ*∇''ᴾ (f u₀ + g J u₀) = (-Δ f + 2 dg(b♯) + (div b♯) g + |b♯|² f) u₀`
`  + (-Δ g - 2 df(b♯) - (div b♯) f + |b♯|² g) J u₀`

(`CovariantDerivative.roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul`;
`roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul_of_eq_inner`
states it for any vector field `B` with `b = ⟪B, ·⟫` that is differentiable at the point).
In complex notation `∇''ᴾ*∇''ᴾ (α u₀) = (∇_b*∇_b α) u₀`, where
`∇_b*∇_b α = -Δ α - 2 i dα(b♯) - i (div b♯) α + |b♯|² α` is the magnetic Laplacian of the
connection `∇_b = d + i b` on the coefficient. So on the canonical line the projected rough
Laplacian of the twisted connection is a scalar operator on the coefficient `α`, the form in which
Taubes uses the canonical component of the projected equations.

## Main results

* `CovariantDerivative.projected_smul_add_smul_apply_of_apply_eq_inner_smul_add`: the projected
  connection on `ℂ u` is `d + i θ` in the frame `u`.
* `CovariantDerivative.innerCovariantDerivative_projected_smul_add_smul_of_apply_eq_inner_smul_add`:
  its Hilbert–Schmidt norm.
* `CovariantDerivative.projected_unitSectionConnection_apply_self_eq_zero`: the projected
  connection of the adapted connection makes `u` parallel.
* `CovariantDerivative.projected_addOneForm_unitSectionConnection_smul_add_smul_apply`: for the
  adapted connection twisted by `b ⊗ J`, the projected connection on `ℂ u` is `d + i b`.
* `CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_self`,
  `CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_apply_self`: for the
  twisted adapted connection, `∇''ᴾ u = b ⊗ J u` and `∇''ᴾ (J u) = -b ⊗ u`.
* `CovariantDerivative.roughLaplacian_projected_unitSectionConnection_smul_add_smul`: the projected
  rough Laplacian of the adapted connection on `ℂ u` is the scalar Laplacian.
* `CovariantDerivative.roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul`:
  for the adapted connection twisted by `b ⊗ J`, the projected rough Laplacian on `ℂ u` is the
  magnetic Laplacian of `d + i b` on the coefficients.
* `roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul_of_eq_inner`:
  the same identity for any vector field `B` with `b = ⟪B, ·⟫`, differentiable at the point.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and §2.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience,
  1969, Chapter VII, §1 (connections induced on subbundles).
-/

public section

open Bundle FiberBundle Filter TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {J P : Π x : M, V x →L[ℝ] V x} {u : Π x : M, V x}

omit [TopologicalSpace M] in
/-- A skew-adjoint complex structure `J` keeps a section `u` of unit vectors of unit length. -/
private theorem norm_apply_self_eq_one
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1) (x : M) :
    ‖J x (u x)‖ = 1 := by
  rw [TauCeti.norm_apply_of_skew_of_sq_neg_id (hJ x) (hJJ x), hu₁]

/-! ### The projected connection in the frame `(u, J u)` -/

section FirstOrder

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V} {x : M}

/-- **The projected connection on a unit section.** If `∇` is metric and `P` is the projection
onto the complex line `ℂ u` of a section `u` of unit vectors, then `∇ᴾ_v u = θ(v) J u`, where
`θ(v) = ⟪J u, ∇_v u⟫` is the phase form of `u`. -/
theorem projected_apply_self_of_apply_eq_inner_smul_add (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b)) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (v : TangentSpace I x) :
    cov.projected P u x v = cov.phaseForm J u x v • J x (u x) := by
  have h₀ : inner ℝ (u x) (cov u x v) = 0 := by
    rw [real_inner_comm]
    exact hcov.inner_apply_self_eq_zero_of_eventually_norm_eq_one hu (.of_forall hu₁) v
  -- The projection onto `ℂ u` fixes `u`, since `⟪J u, u⟫ = 0`.
  have hPu (y : M) : P y (u y) = u y := by
    rw [hP, real_inner_self_eq_norm_sq, hu₁, TauCeti.inner_apply_self_eq_zero_of_skew (hJ y)]
    simp
  rw [cov.projected_apply_of_apply_eq_self hPu hPd hu v, hP, h₀, phaseForm_apply, zero_smul,
    zero_add]

/-- **The projected connection on `J u`.** If `∇` is metric, `∇ (J u) = J ∇u` at `x` and `P` is
the projection onto the complex line `ℂ u` of a section `u` of unit vectors, then
`∇ᴾ_v (J u) = -θ(v) u`, where `θ(v) = ⟪J u, ∇_v u⟫` is the phase form of `u`. -/
theorem projected_apply_apply_self_of_apply_eq_inner_smul_add (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) (v : TangentSpace I x) :
    cov.projected P (fun y ↦ J y (u y)) x v = -cov.phaseForm J u x v • u x := by
  have h₀ : inner ℝ (u x) (cov u x v) = 0 := by
    rw [real_inner_comm]
    exact hcov.inner_apply_self_eq_zero_of_eventually_norm_eq_one hu (.of_forall hu₁) v
  -- The projection onto `ℂ u` fixes `J u`, since `J` is an isometry and `⟪u, J u⟫ = 0`.
  have hPJu (y : M) : P y (J y (u y)) = J y (u y) := by
    rw [hP, real_inner_self_eq_norm_sq, norm_apply_self_eq_one hJ hJJ hu₁,
      TauCeti.inner_self_apply_eq_zero_of_skew (hJ y)]
    simp
  rw [cov.projected_apply_of_apply_eq_self hPJu hPd hJu v, hcomm, hP,
    TauCeti.inner_apply_apply_of_skew_of_sq_neg_id (hJ x) (hJJ x), h₀, phaseForm_apply,
    hJ x (u x) (cov u x v)]
  simp

/-- **The projected connection on the line of a unit section.** If `∇` is metric,
`∇ (J u) = J ∇u` at `x` and `P` is the projection onto the complex line `ℂ u` of a section `u` of
unit vectors, then for functions `f`, `g` differentiable at `x`,

`∇ᴾ_v (f u + g J u) = (df(v) - g θ(v)) u + (dg(v) + f θ(v)) J u`,

where `θ(v) = ⟪J u, ∇_v u⟫` is the phase form of `u`. In complex notation, with `α = f + i g`,
this is `∇ᴾ (α u) = (dα + i θ α) u`: in the frame `u` the projected connection on `ℂ u` is
`d + i θ`. -/
theorem projected_smul_add_smul_apply_of_apply_eq_inner_smul_add (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) {f g : M → ℝ}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TangentSpace I x) :
    cov.projected P (f • u + g • fun y ↦ J y (u y)) x v =
      (mvfderiv I f x v - g x * cov.phaseForm J u x v) • u x +
        (mvfderiv I g x v + f x * cov.phaseForm J u x v) • J x (u x) := by
  have hfu : MDiffAt (T% (f • u)) x := hf.smul_section hu
  have hgJu : MDiffAt (T% (g • fun y ↦ J y (u y))) x := hg.smul_section hJu
  have hcovP := (cov.projected P).isCovariantDerivativeOnUniv
  rw [hcovP.add hfu hgJu, add_apply, hcovP.leibniz_apply hu hf, hcovP.leibniz_apply hJu hg,
    projected_apply_self_of_apply_eq_inner_smul_add hcov hJ hu₁ hP hPd hu,
    projected_apply_apply_self_of_apply_eq_inner_smul_add hcov hJ hJJ hu₁ hP hPd hu hJu hcomm]
  module

/-- **The norm of the projected connection on the line of a unit section.** Under the
hypotheses of `CovariantDerivative.projected_smul_add_smul_apply_of_apply_eq_inner_smul_add`,
`|∇ᴾ_v (f u + g J u)|² = (df(v) - g θ(v))² + (dg(v) + f θ(v))²`, that is
`|∇ᴾ_v (α u)| = |dα(v) + i θ(v) α|` for `α = f + i g`. -/
theorem norm_projected_smul_add_smul_apply_sq_of_apply_eq_inner_smul_add
    (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) {f g : M → ℝ}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TangentSpace I x) :
    ‖cov.projected P (f • u + g • fun y ↦ J y (u y)) x v‖ ^ 2 =
      (mvfderiv I f x v - g x * cov.phaseForm J u x v) ^ 2 +
        (mvfderiv I g x v + f x * cov.phaseForm J u x v) ^ 2 := by
  rw [projected_smul_add_smul_apply_of_apply_eq_inner_smul_add hcov hJ hJJ hu₁ hP hPd hu hJu
    hcomm hf hg, ← real_inner_self_eq_norm_sq]
  have hJu₀ : inner ℝ (u x) (J x (u x)) = 0 := TauCeti.inner_self_apply_eq_zero_of_skew (hJ x) _
  have hJu₁ : inner ℝ (J x (u x)) (J x (u x)) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_apply_self_eq_one hJ hJJ hu₁, one_pow]
  have hu₁' : inner ℝ (u x) (u x) = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hJu₀,
    real_inner_comm (u x) (J x (u x)), hJu₁, hu₁']
  ring

/-- **The Hilbert–Schmidt norm of the projected connection on the line of a unit section.** Under
the hypotheses of `CovariantDerivative.projected_smul_add_smul_apply_of_apply_eq_inner_smul_add`,
in every orthonormal basis `eᵢ` of the tangent space,
`|∇ᴾ (f u + g J u)|² = ∑ᵢ ((df(eᵢ) - g θ(eᵢ))² + (dg(eᵢ) + f θ(eᵢ))²)`, the squared
Hilbert–Schmidt norm of `dα + i θ α` for `α = f + i g`. -/
theorem innerCovariantDerivative_projected_smul_add_smul_of_apply_eq_inner_smul_add
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) {f g : M → ℝ}
    (hf : MDiffAt f x) (hg : MDiffAt g x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (cov.projected P).innerCovariantDerivative (f • u + g • fun y ↦ J y (u y))
        (f • u + g • fun y ↦ J y (u y)) x =
      ∑ i, ((mvfderiv I f x (b i) - g x * cov.phaseForm J u x (b i)) ^ 2 +
        (mvfderiv I g x (b i) + f x * cov.phaseForm J u x (b i)) ^ 2) := by
  rw [innerCovariantDerivative_eq_sum _ _ _ x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq,
    norm_projected_smul_add_smul_apply_sq_of_apply_eq_inner_smul_add hcov hJ hJJ hu₁ hP hPd hu
      hJu hcomm hf hg]

end FirstOrder

/-! ### Taubes's canonical connection on the canonical line -/

section Adapted

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V} {x : M}

/-- **The adapted connection makes `u` parallel on its line.** For the connection `∇'` adapted to
a section `u` of unit vectors (`CovariantDerivative.unitSectionConnection`) of a metric connection
`∇`, the projected connection of the projection onto `ℂ u` has `∇'ᴾ u = 0`. For Taubes's
canonical spinor `u₀` this says that `u₀` is parallel on the canonical line for the canonical
connection `A₀`. -/
theorem projected_unitSectionConnection_apply_self_eq_zero (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) :
    (cov.unitSectionConnection J u).projected P u x = 0 := by
  ext v
  rw [projected_apply_self_of_apply_eq_inner_smul_add (hcov.unitSectionConnection J u hJ) hJ hu₁
    hP hPd hu, cov.phaseForm_unitSectionConnection J u (norm_apply_self_eq_one hJ hJJ hu₁ x)]
  simp

/-- **The adapted connection makes `J u` parallel on the line of `u`.** For the connection `∇'`
adapted to a section `u` of unit vectors of a metric connection `∇` with `∇ (J u) = J ∇u` at `x`,
the projected connection of the projection onto `ℂ u` has `∇'ᴾ (J u) = 0`. -/
theorem projected_unitSectionConnection_apply_apply_self_eq_zero (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) :
    (cov.unitSectionConnection J u).projected P (fun y ↦ J y (u y)) x = 0 := by
  ext v
  rw [projected_apply_apply_self_of_apply_eq_inner_smul_add (hcov.unitSectionConnection J u hJ)
    hJ hJJ hu₁ hP hPd hu hJu (fun w ↦ cov.unitSectionConnection_apply_comm J u (hcomm w)),
    cov.phaseForm_unitSectionConnection J u (norm_apply_self_eq_one hJ hJJ hu₁ x)]
  simp

/-- **The twisted adapted connection on a unit section.** Let `∇'` be the connection adapted to a
section `u` of unit vectors of a metric connection `∇`, and `∇'' = ∇' + b ⊗ J` its twist by a real
one-form `b`. Then the projected connection of `∇''` on the line `ℂ u` has `∇''ᴾ_v u = b(v) J u`. -/
theorem projected_addOneForm_unitSectionConnection_apply_self (hcov : cov.IsMetricCompatible)
    (b : SmoothForm I M ℝ 1) (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (v : TangentSpace I x) :
    ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P u x v =
      b.val x ![v] • J x (u x) := by
  rw [projected_apply_self_of_apply_eq_inner_smul_add
    ((hcov.unitSectionConnection J u hJ).addOneForm_smulRightOneForm b hJ) hJ hu₁ hP hPd hu,
    cov.phaseForm_addOneForm_smulRightOneForm_unitSectionConnection J u b
      (norm_apply_self_eq_one hJ hJJ hu₁ x)]

/-- **The twisted adapted connection on `J u`.** Under the hypotheses of
`CovariantDerivative.projected_addOneForm_unitSectionConnection_apply_self`, if moreover
`∇ (J u) = J ∇u` at `x`, then `∇''ᴾ_v (J u) = -b(v) u`. -/
theorem projected_addOneForm_unitSectionConnection_apply_apply_self
    (hcov : cov.IsMetricCompatible) (b : SmoothForm I M ℝ 1)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) (v : TangentSpace I x) :
    ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P
        (fun y ↦ J y (u y)) x v =
      -b.val x ![v] • u x := by
  rw [projected_apply_apply_self_of_apply_eq_inner_smul_add
    ((hcov.unitSectionConnection J u hJ).addOneForm_smulRightOneForm b hJ) hJ hJJ hu₁ hP hPd hu
    hJu (fun w ↦ (cov.unitSectionConnection J u).addOneForm_smulRightOneForm_apply_comm b J
      (cov.unitSectionConnection_apply_comm J u (hcomm w))),
    cov.phaseForm_addOneForm_smulRightOneForm_unitSectionConnection J u b
      (norm_apply_self_eq_one hJ hJJ hu₁ x)]

/-- **Taubes's projected connection on the canonical line.** Let `∇'` be the connection adapted
to a section `u` of unit vectors of a metric connection `∇` with `∇ (J u) = J ∇u` at `x`, and
`∇'' = ∇' + b ⊗ J` its twist by a real one-form `b`, the spin connection of `A₀ + 2 i b` when `∇'`
is that of Taubes's canonical connection `A₀`. Then the projected connection of `∇''` on the line
`ℂ u` is `d + i b` in the frame `u`:

`∇''ᴾ_v (f u + g J u) = (df(v) - g b(v)) u + (dg(v) + f b(v)) J u`,

that is `∇''ᴾ (α u) = (∇_b α) u` with `∇_b α = dα + i b α` and `α = f + i g`. -/
theorem projected_addOneForm_unitSectionConnection_smul_add_smul_apply
    (hcov : cov.IsMetricCompatible) (b : SmoothForm I M ℝ 1)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hu : MDiffAt (T% u) x) (hJu : MDiffAt (T% (fun y ↦ J y (u y))) x)
    (hcomm : ∀ v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v)) {f g : M → ℝ}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TangentSpace I x) :
    ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P
        (f • u + g • fun y ↦ J y (u y)) x v =
      (mvfderiv I f x v - g x * b.val x ![v]) • u x +
        (mvfderiv I g x v + f x * b.val x ![v]) • J x (u x) := by
  rw [projected_smul_add_smul_apply_of_apply_eq_inner_smul_add
    ((hcov.unitSectionConnection J u hJ).addOneForm_smulRightOneForm b hJ) hJ hJJ hu₁ hP hPd hu
    hJu (fun w ↦ (cov.unitSectionConnection J u).addOneForm_smulRightOneForm_apply_comm b J
      (cov.unitSectionConnection_apply_comm J u (hcomm w))) hf hg,
    cov.phaseForm_addOneForm_smulRightOneForm_unitSectionConnection J u b
      (norm_apply_self_eq_one hJ hJJ hu₁ x)]

end Adapted

/-! ### The rough Laplacian on the canonical line -/

section Laplacian

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle I 1 F V]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- **The projected rough Laplacian of the adapted connection on the line of a unit section.** Let
`∇'` be the connection adapted to a smooth section `u` of unit vectors of a smooth metric
connection `∇` with `∇ (J u) = J ∇u`, and `P` the projection onto `ℂ u`. Since `∇'ᴾ` makes `u` and
`J u` parallel, its rough Laplacian, for the Levi-Civita connection, on a section of `ℂ u` is the
scalar Laplacian of the coefficients:

`∇'ᴾ*∇'ᴾ (f u + g J u) = -(Δ f) u - (Δ g) J u`,

with the Laplace–Beltrami operator `Δ = div ∘ grad`. For Taubes's canonical spinor `u₀` and
canonical connection `A₀`, this is `∇ᴾ*∇ᴾ (α u₀) = -(Δ α) u₀`. -/
theorem roughLaplacian_projected_unitSectionConnection_smul_add_smul
    (hcov : cov.IsMetricCompatible)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hu : CMDiff ∞ (T% u)) (hcomm : ∀ x v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v))
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : M) :
    haveI := cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu
    haveI := ContMDiffCovariantDerivative.projected (cov.unitSectionConnection J u) hPs
    ((cov.unitSectionConnection J u).projected P).roughLaplacian (leviCivitaConnection I M)
        (f • u + g • fun y ↦ J y (u y)) x =
      -TauCeti.Manifold.laplaceBeltrami I f x • u x -
        TauCeti.Manifold.laplaceBeltrami I g x • J x (u x) := by
  have := cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu
  have := ContMDiffCovariantDerivative.projected (cov.unitSectionConnection J u) hPs
  have hJu : CMDiff ∞ (T% (fun y ↦ J y (u y))) := hJs.clm_bundle_apply hu
  have hPd (y : M) := hPs.mdifferentiableAt (n := ∞) (by simp) (x := y)
  have h₀ : (cov.unitSectionConnection J u).projected P u = 0 := funext fun y ↦
    projected_unitSectionConnection_apply_self_eq_zero hcov hJ hJJ hu₁ hP (hPd y)
      (hu.mdifferentiableAt (by simp))
  have h₁ : (cov.unitSectionConnection J u).projected P (fun y ↦ J y (u y)) = 0 := funext fun y ↦
    projected_unitSectionConnection_apply_apply_self_eq_zero hcov hJ hJJ hu₁ hP (hPd y)
      (hu.mdifferentiableAt (by simp)) (hJu.mdifferentiableAt (by simp)) (hcomm y)
  rw [roughLaplacian_add _ _ (hf.smul_section hu) (hg.smul_section hJu),
    roughLaplacian_smul _ hf hu, roughLaplacian_smul _ hg hJu,
    roughLaplacian_eq_zero_of_apply_eq_zero _ _ hu h₀,
    roughLaplacian_eq_zero_of_apply_eq_zero _ _ hJu h₁, h₀, h₁]
  simp only [Pi.zero_apply, smul_zero, zero_apply, sub_zero, zero_sub]
  module

/-- **Taubes's projected rough Laplacian on the canonical line: the magnetic Laplacian.** Let `∇'`
be the connection adapted to a smooth section `u` of unit vectors of a smooth metric connection `∇`
with `∇ (J u) = J ∇u`, `P` the projection onto `ℂ u`, and `∇'' = ∇' + b ⊗ J` the twist of `∇'` by
a real one-form `b` with metric dual `B`, so that `b(v) = ⟪B, v⟫`. On the line `ℂ u`, the rough
Laplacian of the projected connection `∇''ᴾ`, for the Levi-Civita connection, is

`∇''ᴾ*∇''ᴾ (f u + g J u) = (-Δ f + 2 dg(B) + (div B) g + |B|² f) u`
`    + (-Δ g - 2 df(B) - (div B) f + |B|² g) J u`,

with the Laplace–Beltrami operator `Δ = div ∘ grad`. In complex notation, with `α = f + i g`, this
is `∇''ᴾ*∇''ᴾ (α u) = ((d + i b)*(d + i b) α) u`, where
`(d + i b)*(d + i b) α = -Δ α - 2 i ⟪b, dα⟫ - i (div B) α + |b|² α` is the magnetic Laplacian of
`α`. For Taubes's canonical spinor `u₀`, canonical connection `A₀` and the connection
`A₀ + 2 i b`, this is `∇ᴾ*∇ᴾ (α u₀) = (∇_b*∇_b α) u₀`. Here `B` need only be differentiable at
the point, and the metric of the tangent bundle only `C¹`;
`CovariantDerivative.roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul`
states the identity for the metric dual `B = b♯` of a smooth form. -/
theorem roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul_of_eq_inner
    (hcov : cov.IsMetricCompatible) (b : SmoothForm I M ℝ 1) {B : Π y : M, TangentSpace I y}
    (hbB : ∀ y v, b.val y ![v] = inner ℝ (B y) v)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hu : CMDiff ∞ (T% u)) (hcomm : ∀ x v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v))
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) {x : M}
    (hB : MDiffAt (T% B) x) :
    haveI h₁ := cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm h₁ b hJs
    haveI := ContMDiffCovariantDerivative.projected
      ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)) hPs
    (((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected
        P).roughLaplacian (leviCivitaConnection I M) (f • u + g • fun y ↦ J y (u y)) x =
      (-TauCeti.Manifold.laplaceBeltrami I f x + 2 * mvfderiv I g x (B x) +
          TauCeti.Manifold.divergence I B x * g x + inner ℝ (B x) (B x) * f x) • u x +
        (-TauCeti.Manifold.laplaceBeltrami I g x - 2 * mvfderiv I f x (B x) -
          TauCeti.Manifold.divergence I B x * f x + inner ℝ (B x) (B x) * g x) • J x (u x) := by
  have h₁ := cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm h₁ b hJs
  have := ContMDiffCovariantDerivative.projected
    ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)) hPs
  set cov'' := ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P
  have hJu : CMDiff ∞ (T% (fun y ↦ J y (u y))) := hJs.clm_bundle_apply hu
  have hPd (y : M) := hPs.mdifferentiableAt (n := ∞) (by simp) (x := y)
  have hud (y : M) : MDiffAt (T% u) y := hu.mdifferentiableAt (by simp)
  have hJud (y : M) : MDiffAt (T% (fun y ↦ J y (u y))) y := hJu.mdifferentiableAt (by simp)
  -- `∇''ᴾ u = ⟪B, ·⟫ ⊗ J u` and `∇''ᴾ (J u) = ⟪B, ·⟫ ⊗ (-u)`: both have derivatives of rank one.
  have h₀ (y : M) (v : TangentSpace I y) : cov'' u y v = inner ℝ (B y) v • J y (u y) := by
    rw [← hbB]
    exact projected_addOneForm_unitSectionConnection_apply_self hcov b hJ hJJ hu₁ hP (hPd y)
      (hud y) v
  have hJ₀ (y : M) (v : TangentSpace I y) :
      cov'' (fun y ↦ J y (u y)) y v = inner ℝ (B y) v • (-u) y := by
    rw [projected_addOneForm_unitSectionConnection_apply_apply_self hcov b hJ hJJ hu₁ hP (hPd y)
      (hud y) (hJud y) (hcomm y), hbB, Pi.neg_apply, smul_neg, neg_smul]
  have hLu := cov''.roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul hu hB
    (hJud x) h₀
  have hLJu := cov''.roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul hJu hB
    ((hu x).neg_section.mdifferentiableAt (by simp)) hJ₀
  rw [cov''.isCovariantDerivativeOnUniv.neg (hud x), neg_apply, h₀] at hLJu
  rw [roughLaplacian_add _ _ (hf.smul_section hu) (hg.smul_section hJu),
    roughLaplacian_smul _ hf hu, roughLaplacian_smul _ hg hJu, hLu, hLJu, hJ₀, h₀, hJ₀,
    TauCeti.Manifold.inner_mgradient_right, TauCeti.Manifold.inner_mgradient_right, Pi.neg_apply]
  module

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Taubes's magnetic Laplacian on the canonical line.** Let `∇'` be the connection adapted to
a smooth section `u` of unit vectors of a smooth metric connection `∇` with `∇ (J u) = J ∇u`,
`∇'' = ∇' + b ⊗ J` its twist by a smooth real one-form `b`, the spin connection of `A₀ + 2 i b`
when `∇'` is that of Taubes's canonical connection `A₀`, and `P` the projection onto `ℂ u`. With
`b♯` the metric dual of `b`, the rough Laplacian of the projected connection, for the
Levi-Civita connection, is

`∇''ᴾ*∇''ᴾ (f u + g J u) = (-Δ f + 2 dg(b♯) + (div b♯) g + |b♯|² f) u`
`  + (-Δ g - 2 df(b♯) - (div b♯) f + |b♯|² g) J u`,

with the Laplace–Beltrami operator `Δ = div ∘ grad`. In complex notation, with `α = f + i g`,
this is `∇''ᴾ*∇''ᴾ (α u) = (∇_b*∇_b α) u` for the magnetic Laplacian
`∇_b*∇_b α = -Δ α - 2 i dα(b♯) - i (div b♯) α + |b♯|² α` of the connection `∇_b = d + i b` on the
coefficient, the operator of Taubes's equation for the coefficient `α` of a solution. -/
theorem roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul
    (hcov : cov.IsMetricCompatible) (b : SmoothForm I M ℝ 1)
    (hJ : ∀ y (a b : V y), inner ℝ (J y a) b = -inner ℝ a (J y b))
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hPs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hu : CMDiff ∞ (T% u)) (hcomm : ∀ x v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v))
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : M) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu) b hJs
    haveI := ContMDiffCovariantDerivative.projected
      ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)) hPs
    (((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected P).roughLaplacian
        (leviCivitaConnection I M) (f • u + g • fun y ↦ J y (u y)) x =
      (-TauCeti.Manifold.laplaceBeltrami I f x +
          2 * mvfderiv I g x (RoughForm.metricDual b.val x) +
          TauCeti.Manifold.divergence I (RoughForm.metricDual b.val) x * g x +
          ‖RoughForm.metricDual b.val x‖ ^ 2 * f x) • u x +
        (-TauCeti.Manifold.laplaceBeltrami I g x -
          2 * mvfderiv I f x (RoughForm.metricDual b.val x) -
          TauCeti.Manifold.divergence I (RoughForm.metricDual b.val) x * f x +
          ‖RoughForm.metricDual b.val x‖ ^ 2 * g x) • J x (u x) := by
  have hbB (y : M) (v : TangentSpace I y) :
      b.val y ![v] = inner ℝ (RoughForm.metricDual b.val y) v :=
    (RoughForm.inner_metricDual (α := b.val) v).symm
  rw [roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul_of_eq_inner hcov b
    hbB hJ hJJ hu₁ hP hPs hJs hu hcomm hf hg (b.mdifferentiableAt_metricDual x),
    real_inner_self_eq_norm_sq]

end Laplacian

end CovariantDerivative
