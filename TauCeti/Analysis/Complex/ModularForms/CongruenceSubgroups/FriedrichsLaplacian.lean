/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.PeriodizedLaplacian
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.SemiboundedForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.NumberTheory.Modular.OrbitHeight
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.CompactSupport
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.CuspCutoff

/-!
# The self-adjoint hyperbolic Laplacian of `Γ \ ℍ`

For a subgroup `Γ ≤ SL(2, ℤ)`, the periodizations of the test functions on `ℍ` are dense in
`L²(Γ \ ℍ, μ_Γ)` (`Subgroup.dense_domain_periodizedLaplacian`). The hyperbolic Laplacian
`Δ = -y² (∂ₓ² + ∂ᵧ²)` on these periodizations, `Subgroup.periodizedLaplacian Γ`, is therefore a
densely defined nonnegative symmetric operator, and its Friedrichs extension
`Subgroup.friedrichsLaplacian Γ` is a nonnegative self-adjoint operator on `L²(Γ \ ℍ, μ_Γ)`: the
hyperbolic Laplacian of the orbifold `Γ \ ℍ`. It applies in particular to the congruence quotients
`Γ₀(N) \ ℍ`. No condition is needed at the elliptic points: a periodization is smooth on `ℍ` and
invariant, which is what smoothness on the orbifold means. The closure of the energy `⟪Δ u, v⟫`
on the periodizations is the closed Dirichlet form `Subgroup.dirichletForm Γ`, whose domain consists
of the vectors of finite energy and whose operator is `Subgroup.friedrichsLaplacian Γ`.

Density is proved by unfolding. If `u ∈ L²(Γ \ ℍ, μ_Γ)` is orthogonal to every periodization, then
the lift of `u` to `ℍ`, a locally integrable function, integrates to zero against every test
function on `ℍ`, hence vanishes almost everywhere.

The operator is not zero, whatever `Γ` is (`Subgroup.exists_friedrichsLaplacian_ne_zero`). Around a
point `z₀` choose a test function `φ` equal to `y²` near `z₀`, with support so small that it meets
the orbit of `z₀` only in `z₀`. Since `Δ y² = -2 y²`, the periodization of `Δ φ` takes at the orbit
of `z₀` the value `-2 (im z₀)²` multiplied by the order of the stabilizer of `z₀` in the image of
`Γ` in `PSL(2, ℝ)`.

## Main declarations

* `Subgroup.dense_domain_periodizedLaplacian`: the periodized test functions are dense in
  `L²(Γ \ ℍ, μ_Γ)`.
* `Subgroup.friedrichsLaplacian`: the hyperbolic Laplacian of `Γ \ ℍ`, the Friedrichs extension of
  `Subgroup.periodizedLaplacian Γ`, which it extends
  (`Subgroup.periodizedLaplacian_le_friedrichsLaplacian`,
  `Subgroup.friedrichsLaplacian_periodizeLp_restrictTestFunction`).
* `Subgroup.isSelfAdjoint_friedrichsLaplacian`, `Subgroup.dense_domain_friedrichsLaplacian`,
  `Subgroup.re_inner_friedrichsLaplacian_self_nonneg`: it is self-adjoint, densely defined and
  nonnegative.
* `Subgroup.re_inner_friedrichsLaplacian_self_pos_iff`: `0 < re ⟪Δ u, u⟫` exactly when `Δ u ≠ 0`.
* `Subgroup.exists_seq_tendsto_inner_friedrichsLaplacian`: every `u` in its domain is a limit of
  periodized test functions, together with the energies.
* `Subgroup.exists_friedrichsLaplacian_ae_eq_comp_quotientOrbitHeight`: for `Γ` of finite index and
  `H` the height on `Γ \ ℍ`, a function `f ∘ H` with `f` smooth on `(0, ∞)`, constant below some
  `a > 1` and zero above some `b` lies in the domain, with `Δ (f ∘ H) = -H² f''(H)`.
* `Subgroup.dirichletForm`: the closed Dirichlet form of `Γ \ ℍ`, the closure of `⟪Δ u, v⟫` on the
  periodized test functions; it is closed and nonnegative, represents `Δ`
  (`Subgroup.operator_dirichletForm`) and equals `⟪Δ u, v⟫` on the domain of `Δ`
  (`Subgroup.dirichletForm_form_eq_inner`).
* `Subgroup.mem_domain_dirichletForm_iff`: the domain of the Dirichlet form consists of the limits
  of periodized test functions that are Cauchy for the energy; on a periodized test function `φ` the
  form is the pairing with the periodization of `Δ φ`
  (`Subgroup.dirichletForm_form_periodizeLp_restrictTestFunction`).
* `Subgroup.exists_friedrichsLaplacian_ne_zero`: `Δ u ≠ 0` for some periodized test function `u`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §4.1.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3.
-/

public section

noncomputable section

open MeasureTheory MulAction Set Filter Topology TopologicalSpace TauCeti.ModularGroup
open TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open scoped ContDiff MatrixGroups ComplexConjugate InnerProductSpace Distributions

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-! ### Density of the periodized test functions -/

/-- **The periodized test functions are dense in `L²(Γ \ ℍ, μ_Γ)`**: the operator
`Subgroup.periodizedLaplacian Γ`, whose domain they are, is densely defined. -/
theorem dense_domain_periodizedLaplacian :
    Dense (Γ.periodizedLaplacian.domain : Set (Lp ℂ 2 Γ.quotientVolume)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  have hloc : LocallyIntegrable u Γ.quotientVolume := (Lp.memLp u).locallyIntegrable one_le_two
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine Γ.ae_quotientMk_iff.mp (ae_eq_zero_of_forall_integral_mul_conj_testFunction_eq_zero
    (Γ.locallyIntegrable_comp_quotientMk hloc) fun φ ↦ ?_)
  have h0 := (Submodule.mem_orthogonal _ _).mp hu _
    (Γ.periodizeLp_restrictTestFunction_mem_domain φ)
  simpa only [inner_periodizeLp_left, restrictTestFunction_apply] using h0

/-! ### The Friedrichs extension -/

/-- **The hyperbolic Laplacian of `Γ \ ℍ`**: the nonnegative self-adjoint operator on
`L²(Γ \ ℍ, μ_Γ)` that is the Friedrichs extension of `Δ = -y² (∂ₓ² + ∂ᵧ²)` on the periodizations
of the test functions on `ℍ`, `Subgroup.periodizedLaplacian Γ`. -/
def friedrichsLaplacian : Lp ℂ 2 Γ.quotientVolume →ₗ.[ℂ] Lp ℂ 2 Γ.quotientVolume :=
  LinearPMap.friedrichsExtension Γ.isSymmetricBoundedBelow_periodizedLaplacian
    Γ.dense_domain_periodizedLaplacian

/-- `Subgroup.friedrichsLaplacian Γ` is the Friedrichs extension of
`Subgroup.periodizedLaplacian Γ`. -/
theorem friedrichsLaplacian_eq_friedrichsExtension :
    Γ.friedrichsLaplacian =
      LinearPMap.friedrichsExtension Γ.isSymmetricBoundedBelow_periodizedLaplacian
        Γ.dense_domain_periodizedLaplacian :=
  (rfl)

/-- **The hyperbolic Laplacian of `Γ \ ℍ` is self-adjoint.** -/
theorem isSelfAdjoint_friedrichsLaplacian : IsSelfAdjoint Γ.friedrichsLaplacian :=
  LinearPMap.isSelfAdjoint_friedrichsExtension _ _

/-- The hyperbolic Laplacian of `Γ \ ℍ` is densely defined. -/
theorem dense_domain_friedrichsLaplacian :
    Dense (Γ.friedrichsLaplacian.domain : Set (Lp ℂ 2 Γ.quotientVolume)) :=
  Γ.isSelfAdjoint_friedrichsLaplacian.dense_domain

/-- The hyperbolic Laplacian of `Γ \ ℍ` extends the Laplacian on periodized test functions. -/
theorem periodizedLaplacian_le_friedrichsLaplacian :
    Γ.periodizedLaplacian ≤ Γ.friedrichsLaplacian :=
  LinearPMap.le_friedrichsExtension _ _

/-- The periodization of a test function on `ℍ` lies in the domain of the hyperbolic Laplacian of
`Γ \ ℍ`. -/
theorem periodizeLp_restrictTestFunction_mem_domain_friedrichsLaplacian
    (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
    Γ.periodizeLp (restrictTestFunction φ) ∈ Γ.friedrichsLaplacian.domain :=
  Γ.periodizedLaplacian_le_friedrichsLaplacian.1 (Γ.periodizeLp_restrictTestFunction_mem_domain φ)

/-- On the periodization of a test function `φ` on `ℍ`, the hyperbolic Laplacian of `Γ \ ℍ` is the
periodization of `Δ φ = -y² (∂ₓ² + ∂ᵧ²) φ`. -/
@[simp]
theorem friedrichsLaplacian_periodizeLp_restrictTestFunction
    (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
    Γ.friedrichsLaplacian ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain_friedrichsLaplacian φ⟩ =
      Γ.periodizeLp (hyperbolicLaplacianTestFunction φ) := by
  rw [← periodizedLaplacian_apply]
  exact (Γ.periodizedLaplacian_le_friedrichsLaplacian.2 rfl).symm

/-- **The hyperbolic Laplacian of `Γ \ ℍ` is nonnegative**: `0 ≤ re ⟪Δ u, u⟫` on its domain. -/
theorem re_inner_friedrichsLaplacian_self_nonneg (u : Γ.friedrichsLaplacian.domain) :
    0 ≤ RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ := by
  have h := LinearPMap.mul_norm_sq_le_re_inner_friedrichsExtension
    Γ.isSymmetricBoundedBelow_periodizedLaplacian Γ.dense_domain_periodizedLaplacian u
  rwa [zero_mul] at h

/-- **Approximation by periodized test functions in the energy.** Every `u` in the domain of the
hyperbolic Laplacian of `Γ \ ℍ` is the limit in `L²(Γ \ ℍ, μ_Γ)` of periodizations `u_n` of test
functions `φ_n` on `ℍ` whose energies `⟪Δ u_n, u_n⟫` converge to `⟪Δ u, u⟫`. -/
theorem exists_seq_tendsto_inner_friedrichsLaplacian (u : Γ.friedrichsLaplacian.domain) :
    ∃ φ : ℕ → 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
      Tendsto (fun n ↦ Γ.periodizeLp (restrictTestFunction (φ n))) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ ⟪Γ.periodizeLp (hyperbolicLaplacianTestFunction (φ n)),
        Γ.periodizeLp (restrictTestFunction (φ n))⟫_ℂ) atTop
          (𝓝 ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ) := by
  obtain ⟨y, hy, hform⟩ := LinearPMap.exists_seq_tendsto_inner_friedrichsExtension
    Γ.isSymmetricBoundedBelow_periodizedLaplacian Γ.dense_domain_periodizedLaplacian u
  choose φ hφ hΔ using fun n ↦ Γ.exists_periodizedLaplacian_eq (y n)
  simp only [← hφ, hΔ] at hy hform
  exact ⟨φ, hy, hform⟩

/-- The quadratic form of the hyperbolic Laplacian of `Γ \ ℍ` is positive at `u` exactly when
`Δ u ≠ 0`. -/
theorem re_inner_friedrichsLaplacian_self_pos_iff {u : Γ.friedrichsLaplacian.domain} :
    0 < RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ ↔
      Γ.friedrichsLaplacian u ≠ 0 := by
  rw [(Γ.re_inner_friedrichsLaplacian_self_nonneg u).lt_iff_ne', ne_eq,
    Γ.isSelfAdjoint_friedrichsLaplacian.isFormalAdjoint.re_inner_apply_eq_zero_iff_apply_eq_zero
      Γ.dense_domain_friedrichsLaplacian Γ.re_inner_friedrichsLaplacian_self_nonneg]

/-! ### Functions of the height in the domain of the Laplacian -/

/-- **The hyperbolic Laplacian of a function of the height.** Let `f` be smooth on `(0, ∞)` and
constant below some `a > 1`, and let it vanish above some `b`. Then `f ∘ H`, for `H` the orbit
height on `Γ \ ℍ` with `Γ` of finite index, represents a vector of the domain of the hyperbolic
Laplacian `Δ`, and `Δ (f ∘ H) = -H² f''(H)`. -/
theorem exists_friedrichsLaplacian_ae_eq_comp_quotientOrbitHeight [Γ.FiniteIndex] {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {a b : ℝ} (ha : 1 < a) {c : ℂ}
    (hc : ∀ t, 0 < t → t < a → f t = c) (hb : ∀ t, b < t → f t = 0) :
    ∃ u : Γ.friedrichsLaplacian.domain,
      (u : Lp ℂ 2 Γ.quotientVolume) =ᵐ[Γ.quotientVolume] (fun x ↦ f (Γ.quotientOrbitHeight x)) ∧
      Γ.friedrichsLaplacian u =ᵐ[Γ.quotientVolume] fun x ↦
        -(Γ.quotientOrbitHeight x : ℂ) ^ 2 * deriv (deriv f) (Γ.quotientOrbitHeight x) := by
  have hsmooth : IsSmoothOnUpperHalfPlane fun z ↦
      f (Γ.quotientOrbitHeight (Quotient.mk (orbitRel Γ ℍ) z)) := by
    simpa only [quotientOrbitHeight_mk] using
      isSmoothOnUpperHalfPlane_of_contDiffAt (contDiffAt_comp_orbitHeight hf ha hc)
  have hcompact : HasCompactSupport fun x ↦ f (Γ.quotientOrbitHeight x) :=
    .of_support_subset_isCompact (Γ.isCompact_setOf_quotientOrbitHeight_le b) fun x hx ↦
      not_lt.1 fun h ↦ hx (hb _ h)
  obtain ⟨φ, hφ, -⟩ := exists_periodize_restrictTestFunction_eq hsmooth hcompact
  refine ⟨⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain_friedrichsLaplacian φ⟩,
    hφ ▸ Γ.coeFn_periodizeLp _, ?_⟩
  rw [friedrichsLaplacian_periodizeLp_restrictTestFunction]
  refine (Γ.coeFn_periodizeLp _).trans (.of_eq (funext fun x ↦ ?_))
  induction x using Quotient.inductionOn with | _ z =>
  have h := congrFun (hyperbolicLaplacian_periodize (Γ := Γ)
    (restrictTestFunction φ).hasCompactSupport
    (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)) z
  simp only [hφ, quotientOrbitHeight_mk] at h
  rw [coe_hyperbolicLaplacianTestFunction, ← h, quotientOrbitHeight_mk]
  exact hyperbolicLaplacian_comp_orbitHeight (hf.of_le (by simp)) ha hc z

/-! ### The closed Dirichlet form -/

/-- **The closed Dirichlet form of `Γ \ ℍ`**: the closure of the energy `⟪Δ u, v⟫` on the
periodizations of the test functions on `ℍ`. It is a closed nonnegative form on
`L²(Γ \ ℍ, μ_Γ)` (`Subgroup.isClosed_dirichletForm`, `Subgroup.isLowerBound_dirichletForm`) whose
operator is the hyperbolic Laplacian (`Subgroup.operator_dirichletForm`); its domain consists of the
vectors of finite energy, the limits of periodized test functions that are Cauchy for the energy
(`Subgroup.mem_domain_dirichletForm_iff`). -/
def dirichletForm : TauCeti.SemiboundedForm ℂ (Lp ℂ 2 Γ.quotientVolume) :=
  LinearPMap.friedrichsClosedForm Γ.isSymmetricBoundedBelow_periodizedLaplacian

/-- `Subgroup.dirichletForm Γ` is the closure of the form of `Subgroup.periodizedLaplacian Γ`. -/
theorem dirichletForm_eq_friedrichsClosedForm :
    Γ.dirichletForm =
      LinearPMap.friedrichsClosedForm Γ.isSymmetricBoundedBelow_periodizedLaplacian :=
  (rfl)

/-- **The Dirichlet form of `Γ \ ℍ` is closed.** -/
theorem isClosed_dirichletForm : Γ.dirichletForm.IsClosed :=
  LinearPMap.isClosed_friedrichsClosedForm _

/-- **The Dirichlet form of `Γ \ ℍ` is nonnegative**: `0 ≤ re q(u, u)` on its domain. -/
theorem isLowerBound_dirichletForm : Γ.dirichletForm.IsLowerBound 0 :=
  LinearPMap.isLowerBound_friedrichsClosedForm _

/-- The domain of the Dirichlet form of `Γ \ ℍ` is dense in `L²(Γ \ ℍ, μ_Γ)`. -/
theorem dense_domain_dirichletForm :
    Dense (Γ.dirichletForm.domain : Set (Lp ℂ 2 Γ.quotientVolume)) :=
  LinearPMap.dense_domain_friedrichsClosedForm _ Γ.dense_domain_periodizedLaplacian

/-- **The Dirichlet form of `Γ \ ℍ` represents the hyperbolic Laplacian.** -/
theorem operator_dirichletForm :
    Γ.dirichletForm.operator Γ.dense_domain_dirichletForm = Γ.friedrichsLaplacian :=
  LinearPMap.operator_friedrichsClosedForm _ _

/-- The domain of the hyperbolic Laplacian of `Γ \ ℍ` lies in the domain of its Dirichlet form. -/
theorem domain_friedrichsLaplacian_le_domain_dirichletForm :
    Γ.friedrichsLaplacian.domain ≤ Γ.dirichletForm.domain :=
  LinearPMap.domain_friedrichsExtension_le_domain_friedrichsClosedForm _ _

/-- **The domain of the Dirichlet form of `Γ \ ℍ`**: the vectors `u` of finite energy, that is, the
limits in `L²(Γ \ ℍ, μ_Γ)` of periodizations `u_n` of test functions `φ_n` on `ℍ` that are Cauchy
for the energy: `re ⟪Δ (u_n - u_m), u_n - u_m⟫ → 0` as `n, m → ∞`. -/
theorem mem_domain_dirichletForm_iff {u : Lp ℂ 2 Γ.quotientVolume} :
    u ∈ Γ.dirichletForm.domain ↔
      ∃ φ : ℕ → 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
        Tendsto (fun n ↦ Γ.periodizeLp (restrictTestFunction (φ n))) atTop (𝓝 u) ∧
        Tendsto (fun p : ℕ × ℕ ↦
          RCLike.re ⟪Γ.periodizeLp (hyperbolicLaplacianTestFunction (φ p.1 - φ p.2)),
            Γ.periodizeLp (restrictTestFunction (φ p.1 - φ p.2))⟫_ℂ) atTop (𝓝 0) := by
  rw [dirichletForm_eq_friedrichsClosedForm, LinearPMap.mem_domain_friedrichsClosedForm_iff]
  -- The energy of a difference of periodized test functions.
  have key (φ : ℕ → 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) (p : ℕ × ℕ) :
      RCLike.re ⟪Γ.periodizedLaplacian (⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain (φ p.1)⟩ -
          ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain (φ p.2)⟩),
        ((⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain (φ p.1)⟩ -
          ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain (φ p.2)⟩ :
            Γ.periodizedLaplacian.domain) : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ -
        0 * ‖((⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain (φ p.1)⟩ -
          ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain (φ p.2)⟩ :
            Γ.periodizedLaplacian.domain) : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 =
      RCLike.re ⟪Γ.periodizeLp (hyperbolicLaplacianTestFunction (φ p.1 - φ p.2)),
        Γ.periodizeLp (restrictTestFunction (φ p.1 - φ p.2))⟫_ℂ := by
    simp only [zero_mul, sub_zero, LinearPMap.map_sub, periodizedLaplacian_apply,
      Submodule.coe_sub, map_sub]
  constructor
  · rintro ⟨s, hsu, hs⟩
    choose φ hφ _ using fun n ↦ Γ.exists_periodizedLaplacian_eq (s n)
    obtain rfl : s = fun n ↦ ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain (φ n)⟩ :=
      funext fun n ↦ Subtype.ext (hφ n).symm
    exact ⟨φ, hsu, hs.congr (key φ)⟩
  · rintro ⟨φ, hφu, hφ⟩
    exact ⟨fun n ↦ ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain (φ n)⟩, hφu,
      hφ.congr fun p ↦ (key φ p).symm⟩

/-- The periodization of a test function on `ℍ` lies in the domain of the Dirichlet form of
`Γ \ ℍ`. -/
theorem periodizeLp_restrictTestFunction_mem_domain_dirichletForm
    (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
    Γ.periodizeLp (restrictTestFunction φ) ∈ Γ.dirichletForm.domain :=
  Γ.domain_friedrichsLaplacian_le_domain_dirichletForm
    (Γ.periodizeLp_restrictTestFunction_mem_domain_friedrichsLaplacian φ)

/-- On the domain of the hyperbolic Laplacian, the Dirichlet form of `Γ \ ℍ` is the pairing with the
Laplacian: `q(u, v) = ⟪Δ u, v⟫`. -/
@[simp]
theorem dirichletForm_form_eq_inner (u : Γ.friedrichsLaplacian.domain)
    (v : Γ.dirichletForm.domain) :
    Γ.dirichletForm.form ⟨u, Γ.domain_friedrichsLaplacian_le_domain_dirichletForm u.property⟩ v =
      ⟪Γ.friedrichsLaplacian u, (v : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ :=
  LinearPMap.friedrichsClosedForm_form_eq_inner _ _ u v

/-- On the periodization of a test function `φ` on `ℍ`, the Dirichlet form of `Γ \ ℍ` is the
pairing with the periodization of `Δ φ = -y² (∂ₓ² + ∂ᵧ²) φ`. -/
@[simp]
theorem dirichletForm_form_periodizeLp_restrictTestFunction
    (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) (v : Γ.dirichletForm.domain) :
    Γ.dirichletForm.form ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain_dirichletForm φ⟩ v =
      ⟪Γ.periodizeLp (hyperbolicLaplacianTestFunction φ), (v : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ := by
  rw [← friedrichsLaplacian_periodizeLp_restrictTestFunction]
  exact Γ.dirichletForm_form_eq_inner
    ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain_friedrichsLaplacian φ⟩ v

/-! ### The Laplacian is not zero -/

/-- **The hyperbolic Laplacian of `Γ \ ℍ` is not zero**: it is nonzero at the periodization of some
test function on `ℍ`. -/
theorem exists_friedrichsLaplacian_ne_zero :
    ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
      Γ.friedrichsLaplacian
        ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain_friedrichsLaplacian φ⟩ ≠ 0 := by
  let z₀ : ℍ := UpperHalfPlane.I
  obtain ⟨U, hU, hUs⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self (Γ.map sl2zToPSL2R) z₀
  obtain ⟨φ, hφU, hφ⟩ := exists_testFunction_hyperbolicLaplacian_eq hU
  refine ⟨φ, fun h0 ↦ ?_⟩
  rw [friedrichsLaplacian_periodizeLp_restrictTestFunction, periodizeLp_eq_zero_iff] at h0
  have h1 := congrFun h0 (Quotient.mk (orbitRel Γ ℍ) z₀)
  have hfin := ProperlyDiscontinuousSMul.finite_stabilizer' (Γ.map sl2zToPSL2R) z₀
  -- Only the stabilizer of `z₀` contributes to the orbit sum at `z₀`.
  have hterm (g : Γ.map sl2zToPSL2R) : hyperbolicLaplacianTestFunction φ (g • z₀) =
      ({g | g • z₀ = z₀} : Set (Γ.map sl2zToPSL2R)).indicator
        (fun _ ↦ -2 * (z₀.im : ℂ) ^ 2) g := by
    by_cases hg : g • z₀ = z₀
    · rw [indicator_of_mem (show g ∈ {g | g • z₀ = z₀} from hg), hg, hφ]
    · rw [indicator_of_notMem (show g ∉ {g | g • z₀ = z₀} from hg),
        hyperbolicLaplacianTestFunction_apply]
      exact hyperbolicLaplacian_eq_zero_of_notMem_tsupport fun hmem ↦
        hg (hUs g ⟨g • z₀, ⟨z₀, mem_of_mem_nhds hU, rfl⟩, hφU hmem⟩)
  rw [periodize_mk, Pi.zero_apply, tsum_congr hterm, ← tsum_subtype, tsum_const,
    smul_eq_zero] at h1
  have : Finite {g : Γ.map sl2zToPSL2R | g • z₀ = z₀} := hfin.to_subtype
  have : Nonempty {g : Γ.map sl2zToPSL2R | g • z₀ = z₀} := ⟨⟨1, one_smul _ _⟩⟩
  rcases h1 with h1 | h1
  · exact Nat.card_pos.ne' h1
  · simp [z₀.im_pos.ne'] at h1

end Subgroup
