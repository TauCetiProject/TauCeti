/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Collar.Radial
public import TauCeti.Geometry.Symplectic.Liouville.RadialFunction
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# The step Hamiltonian of a Liouville subdomain

Let `V ⊆ M` be a Liouville subdomain of a symplectic manifold, with Liouville field `Z`, and let
`ρ` be the radial coordinate of a collar `U` of its boundary
(`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`): `dρ(Z) = ρ` on `U`, and a point of `U`
lies in `V` exactly when `ρ ≤ 1`. For a profile `φ : ℝ → ℝ` that is constant on `(-∞, a]` and on
`[b, ∞)`, with `a ≤ 1 ≤ b`, the **step Hamiltonian** (`TauCeti.stepHamiltonian`) is `φ ∘ ρ` on `U`,
`φ a` on the rest of `V` and `φ b` outside `V ∪ U`. It is nearly constant inside `V`, rises across
the collar and is constant outside: it is the Hamiltonian from which the Viterbo transfer map of the
subdomain `V` is built.

When the band `{a ≤ ρ ≤ b}` of `U` is closed and `∂V ⊆ U`, the step Hamiltonian is locally
constant off `U` (`TauCeti.stepHamiltonian_eventuallyEq_of_notMem_of_mem`,
`TauCeti.stepHamiltonian_eventuallyEq_of_notMem_of_notMem`), hence as smooth as `φ` and `ρ`
(`TauCeti.contMDiff_stepHamiltonian`). The collar of a Liouville domain whose boundary is the image
of a compact hypersurface satisfies these hypotheses for every band inside the collar
(`TauCeti.IsLiouvilleDomain.exists_contMDiff_stepHamiltonian`).

The `1`-periodic orbits of its Hamiltonian vector field are of two kinds. An orbit meeting `U` stays
on a level of `ρ` (`TauCeti.SmoothTwoForm.IsNondegenerate.mem_and_apply_eq_of_isMIntegralCurve`);
an orbit off `U` is constant, since the Hamiltonian is locally constant there
(`TauCeti.SmoothTwoForm.IsNondegenerate.apply_eq_of_isMIntegralCurve_stepHamiltonian`). Let the
profile be convex and nondecreasing on `[a, c₀]` and concave and nondecreasing on `[c₀, b]`, and let
`l` be a threshold with `-φ b < l < -φ a` that the action bounds of the two bends clear at the
periods of the closed orbits of `X_ρ` on the levels of `U`
(`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_eq_or_gt_of_convexOn`,
`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_eq_or_lt_of_concaveOn`). Then
the action `-∫_γ α - ∫₀¹ F(γ(t)) dt` of a `1`-periodic orbit `γ` is greater than `l` exactly when
`γ` lies in the inner region `(V \ U) ∪ {x ∈ U | ρ x ≤ c₀}`, and less than `l` exactly when it lies
outside it
(`TauCeti.SmoothTwoForm.IsNondegenerate.lt_neg_pathIntegral_sub_integral_stepHamiltonian_iff`,
`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_stepHamiltonian_lt_iff`). This
separation of the generators by action lets the action filtration of the Floer complex of the step
Hamiltonian split off the generators in the inner region `(V \ U) ∪ {x ∈ U | ρ x ≤ c₀}`, which
approximates `V` when `c₀` is close to `1`, as the Viterbo transfer map requires.

## Main definitions

* `TauCeti.stepHamiltonian`: `φ ∘ ρ` on the collar `U`, `φ a` on the rest of `V`, `φ b` elsewhere.

## Main results

* `TauCeti.contMDiff_stepHamiltonian`: the step Hamiltonian is smooth.
* `TauCeti.IsLiouvilleDomain.exists_contMDiff_stepHamiltonian`: the boundary collar of a Liouville
  domain carries smooth step Hamiltonians.
* `TauCeti.SmoothTwoForm.IsNondegenerate.apply_eq_of_isMIntegralCurve_stepHamiltonian`: the orbits
  of the step Hamiltonian off the collar are constant.
* `TauCeti.SmoothTwoForm.IsNondegenerate.lt_neg_pathIntegral_sub_integral_stepHamiltonian_iff`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_stepHamiltonian_lt_iff`: the
  action of a `1`-periodic orbit is above the threshold exactly in the inner region, and below it
  exactly outside.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 7(7a).
* C. Viterbo, *Functors and computations in Floer homology with applications. I*, Geom. Funct.
  Anal. 9 (1999), 985–1033, Section 1.
-/

public section

open Filter Function Set
open scoped Manifold Topology

namespace TauCeti

section Def

variable {M : Type*}

open Classical in
/-- The **step Hamiltonian** of a profile `φ` along a function `ρ` on a collar `U` of the boundary
of `V`: it is `φ ∘ ρ` on `U`, and off `U` it is `φ a` on `V` and `φ b` outside `V`. For the radial
coordinate `ρ` of a boundary collar `U` of a Liouville domain `V`, on which `ρ` takes its values
in `(e^{-ε}, e^ε)`, and a smooth profile constant on `(-∞, a]` and on `[b, ∞)` with
`e^{-ε} < a ≤ 1 ≤ b < e^ε`, it is smooth (`TauCeti.contMDiff_stepHamiltonian`,
`TauCeti.IsLiouvilleDomain.exists_contMDiff_stepHamiltonian`). -/
noncomputable def stepHamiltonian (φ : ℝ → ℝ) (a b : ℝ) (V U : Set M) (ρ : M → ℝ) : M → ℝ :=
  U.piecewise (φ ∘ ρ) (V.piecewise (fun _ ↦ φ a) fun _ ↦ φ b)

variable {φ : ℝ → ℝ} {a b : ℝ} {V U : Set M} {ρ : M → ℝ} {x : M}

@[simp]
theorem stepHamiltonian_of_mem (hx : x ∈ U) : stepHamiltonian φ a b V U ρ x = φ (ρ x) := by
  simp [stepHamiltonian, hx]

@[simp]
theorem stepHamiltonian_of_notMem_of_mem (hxU : x ∉ U) (hxV : x ∈ V) :
    stepHamiltonian φ a b V U ρ x = φ a := by
  simp [stepHamiltonian, hxU, hxV]

@[simp]
theorem stepHamiltonian_of_notMem_of_notMem (hxU : x ∉ U) (hxV : x ∉ V) :
    stepHamiltonian φ a b V U ρ x = φ b := by
  simp [stepHamiltonian, hxU, hxV]

theorem eqOn_stepHamiltonian : EqOn (stepHamiltonian φ a b V U ρ) (φ ∘ ρ) U :=
  fun _ hx ↦ stepHamiltonian_of_mem hx

end Def

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {φ : ℝ → ℝ} {a b : ℝ} {V U : Set M} {ρ : M → ℝ} {x : M}

omit [ChartedSpace H M] in
/-- **The step Hamiltonian is locally constant inside `V` off the collar.** Let `φ` be constant on
`(-∞, a]` with `1 ≤ b`, let `∂V ⊆ U`, let a point of `U` lie in `V` only when `ρ ≤ 1`, and let the
band `{x ∈ U | a ≤ ρ x ≤ b}` be closed. Then near a point of `V` off `U` the step Hamiltonian is the
constant `φ a`: nearby points of `U` lie in `V`, below the band. -/
theorem stepHamiltonian_eventuallyEq_of_notMem_of_mem (hφa : ∀ r ≤ a, φ r = φ a) (hb : 1 ≤ b)
    (hfr : frontier V ⊆ U) (hUV : ∀ y ∈ U, y ∈ V → ρ y ≤ 1)
    (hK : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc a b}) (hxU : x ∉ U) (hxV : x ∈ V) :
    stepHamiltonian φ a b V U ρ =ᶠ[𝓝 x] fun _ ↦ φ a := by
  have hint : x ∈ interior V := by
    rw [← self_sdiff_frontier]
    exact ⟨hxV, fun h ↦ hxU (hfr h)⟩
  filter_upwards [isOpen_interior.mem_nhds hint, hK.isOpen_compl.mem_nhds fun h ↦ hxU h.1]
    with y hyV hyK
  by_cases hyU : y ∈ U
  · have hy1 : ρ y ≤ 1 := hUV y hyU (interior_subset hyV)
    have hya : ρ y ≤ a := by
      by_contra h
      exact hyK ⟨hyU, (not_le.1 h).le, hy1.trans hb⟩
    rw [stepHamiltonian_of_mem hyU, hφa _ hya]
  · exact stepHamiltonian_of_notMem_of_mem hyU (interior_subset hyV)

omit [ChartedSpace H M] in
/-- **The step Hamiltonian is locally constant outside `V` off the collar.** Let `φ` be constant on
`[b, ∞)` with `a ≤ 1`, let `V` be closed, let a point of `U` with `ρ ≤ 1` lie in `V`, and let the
band `{x ∈ U | a ≤ ρ x ≤ b}` be closed. Then near a point outside `V ∪ U` the step Hamiltonian is
the constant `φ b`: nearby points of `U` lie outside `V`, above the band. -/
theorem stepHamiltonian_eventuallyEq_of_notMem_of_notMem (hφb : ∀ r, b ≤ r → φ r = φ b)
    (ha : a ≤ 1) (hV : IsClosed V) (hUV : ∀ y ∈ U, ρ y ≤ 1 → y ∈ V)
    (hK : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc a b}) (hxU : x ∉ U) (hxV : x ∉ V) :
    stepHamiltonian φ a b V U ρ =ᶠ[𝓝 x] fun _ ↦ φ b := by
  filter_upwards [hV.isOpen_compl.mem_nhds hxV, hK.isOpen_compl.mem_nhds fun h ↦ hxU h.1]
    with y hyV hyK
  by_cases hyU : y ∈ U
  · have hy1 : 1 < ρ y := not_le.1 fun h ↦ hyV (hUV y hyU h)
    have hyb : b ≤ ρ y := by
      by_contra h
      exact hyK ⟨hyU, ha.trans hy1.le, (not_le.1 h).le⟩
    rw [stepHamiltonian_of_mem hyU, hφb _ hyb]
  · exact stepHamiltonian_of_notMem_of_notMem hyU hyV

omit [ChartedSpace H M] in
/-- Off the collar the step Hamiltonian is locally constant: the two cases
`TauCeti.stepHamiltonian_eventuallyEq_of_notMem_of_mem` and
`TauCeti.stepHamiltonian_eventuallyEq_of_notMem_of_notMem` together. -/
private theorem exists_stepHamiltonian_eventuallyEq_const (hφa : ∀ r ≤ a, φ r = φ a)
    (hφb : ∀ r, b ≤ r → φ r = φ b) (ha : a ≤ 1) (hb : 1 ≤ b) (hV : IsClosed V)
    (hfr : frontier V ⊆ U) (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1)
    (hK : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc a b}) (hxU : x ∉ U) :
    ∃ c : ℝ, stepHamiltonian φ a b V U ρ =ᶠ[𝓝 x] fun _ ↦ c := by
  by_cases hxV : x ∈ V
  · exact ⟨_, stepHamiltonian_eventuallyEq_of_notMem_of_mem hφa hb hfr (fun y hy ↦ (hUV y hy).1)
      hK hxU hxV⟩
  · exact ⟨_, stepHamiltonian_eventuallyEq_of_notMem_of_notMem hφb ha hV
      (fun y hy ↦ (hUV y hy).2) hK hxU hxV⟩

/-- **The step Hamiltonian is smooth.** Let `U` be open, `ρ` be `Cⁿ` on `U` and `φ` be `Cⁿ`,
constant on `(-∞, a]` and on `[b, ∞)` with `a ≤ 1 ≤ b`. Let `V` be closed with `∂V ⊆ U`, let a
point of `U` lie in `V` exactly when `ρ ≤ 1`, and let the band `{x ∈ U | a ≤ ρ x ≤ b}` be closed.
Then the step Hamiltonian is `Cⁿ`: it is `φ ∘ ρ` on the open set `U` and locally constant off
it. -/
theorem contMDiff_stepHamiltonian {n : WithTop ℕ∞} (hU : IsOpen U)
    (hρ : ContMDiffOn I 𝓘(ℝ) n ρ U) (hφ : ContDiff ℝ n φ) (hφa : ∀ r ≤ a, φ r = φ a)
    (hφb : ∀ r, b ≤ r → φ r = φ b) (ha : a ≤ 1) (hb : 1 ≤ b) (hV : IsClosed V)
    (hfr : frontier V ⊆ U) (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1)
    (hK : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc a b}) :
    ContMDiff I 𝓘(ℝ) n (stepHamiltonian φ a b V U ρ) := fun x ↦ by
  by_cases hx : x ∈ U
  · exact ((hφ.contMDiff.comp_contMDiffOn hρ).contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
      (eqOn_stepHamiltonian.eventuallyEq_of_mem (hU.mem_nhds hx))
  · obtain ⟨c, hc⟩ := exists_stepHamiltonian_eventuallyEq_const hφa hφb ha hb hV hfr hUV hK hx
    exact contMDiffAt_const.congr_of_eventuallyEq hc

namespace IsLiouvilleDomain

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J (⊤ : ℕ∞) S] {ι : S → M}

/-- **Step Hamiltonians on the boundary collar of a Liouville domain.** Let `V` be a Liouville
domain with Liouville field `Z`, and let `ι : S → M` be a smooth injective immersion of a nonempty
compact boundaryless manifold of one dimension less onto the boundary of `V`. Then for some
`ε > 0` the boundary has an open collar `U` with a radial function `ρ` of `Z`, smooth on `U`, with
`ρ = 1` on `∂V`, `V ∩ U = {ρ ≤ 1}`, compact levels `{y ∈ U | ρ y = c}` and compact bands
`{y ∈ U | c ≤ ρ y ≤ d}` for `e^{-ε} < c` and `d < e^ε`, such that for every smooth profile `φ`
constant on `(-∞, a]` and on `[b, ∞)`, with `e^{-ε} < a ≤ 1 ≤ b < e^ε`, the step Hamiltonian is
smooth. -/
theorem exists_contMDiff_stepHamiltonian [Nonempty S] [CompactSpace S]
    (h : IsLiouvilleDomain ω α V) (hZ : RoughForm.interior Z ω.val = α.val)
    (hι : ContMDiff J I (⊤ : ℕ∞) ι) (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιi : Injective ι)
    (hιV : range ι = frontier V) (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E) :
    ∃ ε > 0, ∃ U : Set M, ∃ ρ : M → ℝ, IsOpen U ∧ frontier V ⊆ U ∧
      ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) ρ U ∧ (∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) ∧
      (∀ y ∈ frontier V, ρ y = 1) ∧ (∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1) ∧
      (∀ c, IsCompact {y | y ∈ U ∧ ρ y = c}) ∧
      (∀ c d, Real.exp (-ε) < c → d < Real.exp ε → IsCompact {y | y ∈ U ∧ ρ y ∈ Icc c d}) ∧
      ∀ φ : ℝ → ℝ, ∀ a b : ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → (∀ r ≤ a, φ r = φ a) →
        (∀ r, b ≤ r → φ r = φ b) → Real.exp (-ε) < a → a ≤ 1 → 1 ≤ b → b < Real.exp ε →
        ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (stepHamiltonian φ a b V U ρ) := by
  obtain ⟨ε, hε, U, ρ, hU, hιU, hρ, hρZ, hρι, hUV, -, -, hlev, hband⟩ :=
    h.exists_collarRadialFunction hZ hι hιs hιi (fun s ↦ hιV ▸ mem_range_self s) hdim
  refine ⟨ε, hε, U, ρ, hU, hιV ▸ hιU, hρ, hρZ, ?_, hUV, hlev, hband,
    fun φ a b hφ hφa hφb hεa ha hb hbε ↦ ?_⟩
  · rw [← hιV]
    rintro _ ⟨s, rfl⟩
    exact hρι s
  exact contMDiff_stepHamiltonian hU hρ hφ hφa hφb ha hb h.isClosed (hιV ▸ hιU) hUV
    (hband a b hεa hbε).isClosed

end IsLiouvilleDomain

/-! ### The periodic orbits of the step Hamiltonian and their actions -/

namespace SmoothTwoForm.IsNondegenerate

variable [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x} {γ : ℝ → M} {t₀ : ℝ}

/-- **The orbits of the step Hamiltonian off the collar are constant.** Let `U` be open, `ρ` be
differentiable on `U` with closed levels in `U`, and `φ` be differentiable on `ρ(U)`, constant on
`(-∞, a]` and on `[b, ∞)` with `a ≤ 1 ≤ b`. Let `V` be closed with `∂V ⊆ U`, let a point of `U` lie
in `V` exactly when `ρ ≤ 1`, and let the band `{x ∈ U | a ≤ ρ x ≤ b}` be closed. An integral curve
of the Hamiltonian vector field of the step Hamiltonian off `U` at one time is constant: it never
enters `U`, since an orbit meeting `U` stays on a level of `ρ` in `U`, and off `U` the Hamiltonian
is locally constant, so its vector field vanishes along the curve. -/
theorem apply_eq_of_isMIntegralCurve_stepHamiltonian (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hlev : ∀ c, IsClosed {y | y ∈ U ∧ ρ y = c}) (hφa : ∀ r ≤ a, φ r = φ a)
    (hφb : ∀ r, b ≤ r → φ r = φ b) (ha : a ≤ 1) (hb : 1 ≤ b) (hV : IsClosed V)
    (hfr : frontier V ⊆ U) (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1)
    (hK : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc a b})
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField (stepHamiltonian φ a b V U ρ)))
    (ht₀ : γ t₀ ∉ U) (t : ℝ) : γ t = γ t₀ := by
  have hγU (s : ℝ) : γ s ∉ U := fun hs ↦
    ht₀ (hω.mem_and_apply_eq_of_isMIntegralCurve hU hρ eqOn_stepHamiltonian hφ hγ hs
      (hlev _) t₀).1
  refine hγ.apply_eq_of_forall_eq_zero (fun s ↦ ?_) t₀ t
  obtain ⟨c, hc⟩ := exists_stepHamiltonian_eventuallyEq_const hφa hφb ha hb hV hfr hUV hK (hγU s)
  rw [hc.hamiltonianVectorField_eq, hamiltonianVectorField_const, Pi.zero_apply]

variable (hZ : RoughForm.interior Z ω.val = α.val)

include hZ in
/-- The action of a `1`-periodic orbit of the step Hamiltonian, on the two sides of a threshold
`l`: above `l` in the inner region `(V \ U) ∪ {x ∈ U | ρ x ≤ c₀}`, below it outside. This is the
common case analysis behind the two public forms. -/
private theorem lt_and_mem_or_lt_and_notMem_stepHamiltonian (hω : ω.IsNondegenerate)
    (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hlev : ∀ c, IsClosed {y | y ∈ U ∧ ρ y = c}) (hφa : ∀ r ≤ a, φ r = φ a)
    (hφb : ∀ r, b ≤ r → φ r = φ b) (ha : a ≤ 1) (hb : 1 ≤ b) (hV : IsClosed V)
    (hfr : frontier V ⊆ U) (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1)
    (hK : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc a b}) {c₀ l : ℝ} (hac₀ : a < c₀) (hc₀b : c₀ < b)
    (hφcv : ConvexOn ℝ (Icc a c₀) φ) (hφmv : MonotoneOn φ (Icc a c₀))
    (hφcc : ConcaveOn ℝ (Icc c₀ b) φ) (hφmc : MonotoneOn φ (Icc c₀ b))
    (hlow : ∀ c ∈ Icc a c₀, 0 < deriv φ c → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField ρ) ∧ Periodic δ (deriv φ c) ∧
        ∀ t, δ t ∈ U ∧ ρ (δ t) = c) → l < a * deriv φ c - φ a)
    (hup : ∀ c ∈ Icc c₀ b, 0 < deriv φ c → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField ρ) ∧ Periodic δ (deriv φ c) ∧
        ∀ t, δ t ∈ U ∧ ρ (δ t) = c) → b * deriv φ c - φ b < l)
    (hla : l < -φ a) (hlb : -φ b < l)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField (stepHamiltonian φ a b V U ρ)))
    (hγ1 : Periodic γ 1) :
    (l < -pathIntegral α.val γ 0 1 - ∫ t in 0..1, stepHamiltonian φ a b V U ρ (γ t) ∧
        γ 0 ∈ V \ U ∪ {y | y ∈ U ∧ ρ y ≤ c₀}) ∨
      (-pathIntegral α.val γ 0 1 - ∫ t in 0..1, stepHamiltonian φ a b V U ρ (γ t) < l ∧
        γ 0 ∉ V \ U ∪ {y | y ∈ U ∧ ρ y ≤ c₀}) := by
  set F := stepHamiltonian φ a b V U ρ
  by_cases h0 : γ 0 ∈ U
  · set c := ρ (γ 0)
    -- On a level where the profile is locally constant, the orbit has action `-φ(c)`.
    have hflat (hd : deriv φ c = 0) :
        -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) = -φ c := by
      rw [hω.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hU hρ hρZ eqOn_stepHamiltonian hφ
        hγ h0 (hlev _), hd, mul_zero, zero_sub]
    have hnotMem : γ 0 ∉ V \ U ∪ {y | y ∈ U ∧ ρ y ≤ c₀} ↔ c₀ < c := by
      simp [h0, c]
    rcases lt_or_ge c a with hca | hac
    · -- Below the band the profile is the constant `φ a`.
      have hd : deriv φ c = 0 := by
        rw [(eventuallyEq_of_mem (Iio_mem_nhds hca) fun r hr ↦ hφa r (le_of_lt hr)).deriv_eq,
          deriv_const]
      exact Or.inl ⟨by rw [hflat hd, hφa c hca.le]; exact hla, Or.inr ⟨h0, (hca.trans hac₀).le⟩⟩
    rcases le_or_gt c c₀ with hcc₀ | hc₀c
    · -- The lower bend.
      refine Or.inl ⟨?_, Or.inr ⟨h0, hcc₀⟩⟩
      rcases hω.neg_pathIntegral_sub_integral_eq_or_gt_of_convexOn hZ hU hρ hρZ
        eqOn_stepHamiltonian hφ hac₀ hφcv hφmv hlow hγ hγ1 h0 (hlev _) ⟨hac, hcc₀⟩ with h | h
      · exact h.2 ▸ hla
      · exact h
    rcases le_or_gt c b with hcb | hbc
    · -- The upper bend.
      refine Or.inr ⟨?_, hnotMem.2 hc₀c⟩
      rcases hω.neg_pathIntegral_sub_integral_eq_or_lt_of_concaveOn hZ hU hρ hρZ
        eqOn_stepHamiltonian hφ hc₀b hφcc hφmc hup hγ hγ1 h0 (hlev _) ⟨hc₀c.le, hcb⟩ with h | h
      · exact h.2 ▸ hlb
      · exact h
    · -- Above the band the profile is the constant `φ b`.
      have hd : deriv φ c = 0 := by
        rw [(eventuallyEq_of_mem (Ioi_mem_nhds hbc) fun r hr ↦ hφb r (le_of_lt hr)).deriv_eq,
          deriv_const]
      exact Or.inr ⟨by rw [hflat hd, hφb c hbc.le]; exact hlb, hnotMem.2 (hc₀b.trans hbc)⟩
  · -- Off the collar the orbit is constant, with action `-F(γ 0)`.
    have hconst : γ = fun _ ↦ γ 0 := funext fun t ↦
      hω.apply_eq_of_isMIntegralCurve_stepHamiltonian hU hρ hφ hlev hφa hφb ha hb hV hfr hUV hK hγ
        h0 t
    have haction : -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) = -F (γ 0) := by
      rw [hconst]
      simp
    rw [haction]
    by_cases hV0 : γ 0 ∈ V
    · have hF0 : F (γ 0) = φ a := stepHamiltonian_of_notMem_of_mem h0 hV0
      exact Or.inl ⟨hF0 ▸ hla, Or.inl ⟨hV0, h0⟩⟩
    · have hF0 : F (γ 0) = φ b := stepHamiltonian_of_notMem_of_notMem h0 hV0
      exact Or.inr ⟨hF0 ▸ hlb, by simp [h0, hV0]⟩

include hZ in
/-- **The orbits of the step Hamiltonian with action above the threshold are those in the inner
region.** Let `V` be closed with `∂V ⊆ U`, where `U` is open and a point of `U` lies in `V` exactly
when `ρ ≤ 1`. Let `ρ` be a radial function of the Liouville field on `U`, `dρ(Z) = ρ`, with closed
levels and closed band `{a ≤ ρ ≤ b}` in `U`. Let the profile `φ` be differentiable on `ρ(U)`,
constant on `(-∞, a]` and on `[b, ∞)`, convex and nondecreasing on `[a, c₀]` and concave and
nondecreasing on `[c₀, b]`, where `a < c₀ < b` and `a ≤ 1 ≤ b`. Let `l` be a threshold with
`-φ b < l < -φ a` that the action bounds of the two bends clear: `l < a φ'(c) - φ(a)` for every
level `c ∈ [a, c₀]`, and `b φ'(c) - φ(b) < l` for every level `c ∈ [c₀, b]`, on which `φ'(c) > 0`
and `U` carries a `φ'(c)`-periodic orbit of `X_ρ`. Then a `1`-periodic orbit `γ` of the step
Hamiltonian has action greater than `l` exactly when it lies in the inner region
`(V \ U) ∪ {x ∈ U | ρ x ≤ c₀}`. -/
theorem lt_neg_pathIntegral_sub_integral_stepHamiltonian_iff (hω : ω.IsNondegenerate)
    (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hlev : ∀ c, IsClosed {y | y ∈ U ∧ ρ y = c}) (hφa : ∀ r ≤ a, φ r = φ a)
    (hφb : ∀ r, b ≤ r → φ r = φ b) (ha : a ≤ 1) (hb : 1 ≤ b) (hV : IsClosed V)
    (hfr : frontier V ⊆ U) (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1)
    (hK : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc a b}) {c₀ l : ℝ} (hac₀ : a < c₀) (hc₀b : c₀ < b)
    (hφcv : ConvexOn ℝ (Icc a c₀) φ) (hφmv : MonotoneOn φ (Icc a c₀))
    (hφcc : ConcaveOn ℝ (Icc c₀ b) φ) (hφmc : MonotoneOn φ (Icc c₀ b))
    (hlow : ∀ c ∈ Icc a c₀, 0 < deriv φ c → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField ρ) ∧ Periodic δ (deriv φ c) ∧
        ∀ t, δ t ∈ U ∧ ρ (δ t) = c) → l < a * deriv φ c - φ a)
    (hup : ∀ c ∈ Icc c₀ b, 0 < deriv φ c → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField ρ) ∧ Periodic δ (deriv φ c) ∧
        ∀ t, δ t ∈ U ∧ ρ (δ t) = c) → b * deriv φ c - φ b < l)
    (hla : l < -φ a) (hlb : -φ b < l)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField (stepHamiltonian φ a b V U ρ)))
    (hγ1 : Periodic γ 1) :
    l < -pathIntegral α.val γ 0 1 - ∫ t in 0..1, stepHamiltonian φ a b V U ρ (γ t) ↔
      γ 0 ∈ V \ U ∪ {y | y ∈ U ∧ ρ y ≤ c₀} := by
  rcases lt_and_mem_or_lt_and_notMem_stepHamiltonian hZ hω hU hρ hρZ hφ hlev hφa hφb ha hb hV hfr
    hUV hK hac₀ hc₀b hφcv hφmv hφcc hφmc hlow hup hla hlb hγ hγ1 with h | h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false h.1.asymm h.2

include hZ in
/-- **The orbits of the step Hamiltonian with action below the threshold are those outside the
inner region.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.lt_neg_pathIntegral_sub_integral_stepHamiltonian_iff`, a
`1`-periodic orbit `γ` of the step Hamiltonian has action less than `l` exactly when it lies outside
the inner region `(V \ U) ∪ {x ∈ U | ρ x ≤ c₀}`. In particular no `1`-periodic orbit has action
`l`. -/
theorem neg_pathIntegral_sub_integral_stepHamiltonian_lt_iff (hω : ω.IsNondegenerate)
    (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hlev : ∀ c, IsClosed {y | y ∈ U ∧ ρ y = c}) (hφa : ∀ r ≤ a, φ r = φ a)
    (hφb : ∀ r, b ≤ r → φ r = φ b) (ha : a ≤ 1) (hb : 1 ≤ b) (hV : IsClosed V)
    (hfr : frontier V ⊆ U) (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1)
    (hK : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc a b}) {c₀ l : ℝ} (hac₀ : a < c₀) (hc₀b : c₀ < b)
    (hφcv : ConvexOn ℝ (Icc a c₀) φ) (hφmv : MonotoneOn φ (Icc a c₀))
    (hφcc : ConcaveOn ℝ (Icc c₀ b) φ) (hφmc : MonotoneOn φ (Icc c₀ b))
    (hlow : ∀ c ∈ Icc a c₀, 0 < deriv φ c → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField ρ) ∧ Periodic δ (deriv φ c) ∧
        ∀ t, δ t ∈ U ∧ ρ (δ t) = c) → l < a * deriv φ c - φ a)
    (hup : ∀ c ∈ Icc c₀ b, 0 < deriv φ c → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField ρ) ∧ Periodic δ (deriv φ c) ∧
        ∀ t, δ t ∈ U ∧ ρ (δ t) = c) → b * deriv φ c - φ b < l)
    (hla : l < -φ a) (hlb : -φ b < l)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField (stepHamiltonian φ a b V U ρ)))
    (hγ1 : Periodic γ 1) :
    -pathIntegral α.val γ 0 1 - ∫ t in 0..1, stepHamiltonian φ a b V U ρ (γ t) < l ↔
      γ 0 ∉ V \ U ∪ {y | y ∈ U ∧ ρ y ≤ c₀} := by
  rcases lt_and_mem_or_lt_and_notMem_stepHamiltonian hZ hω hU hρ hρZ hφ hlev hφa hφb ha hb hV hfr
    hUV hK hac₀ hc₀b hφcv hφmv hφcc hφmc hlow hup hla hlb hγ hγ1 with h | h
  · exact iff_of_false h.1.asymm (not_not.2 h.2)
  · exact iff_of_true h.1 h.2

end SmoothTwoForm.IsNondegenerate

end TauCeti
