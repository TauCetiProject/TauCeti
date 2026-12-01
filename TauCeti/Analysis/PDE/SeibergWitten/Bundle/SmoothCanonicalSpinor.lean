/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CanonicalSpinor

/-!
# Smoothness of the canonical spinor

Let `E → X` be a rank-four real vector bundle with a fibrewise orthogonal complex structure `J`,
`𝔰` its canonical `Spinᶜ` structure, and `u₀` its canonical spinor
(`TauCeti.OrthonormalFrameBundle.canonicalSpinor`), the section `x ↦ [[p, 1], u]` of the
positive half-spinor bundle `W⁺` for unitary frames `p` and a model spinor `u` on Taubes's
canonical line. This file shows that `u₀` is a smooth section, and that the components of
Taubes's decomposition `ψ = α u₀ + β` of a smooth positive spinor are smooth.

Smoothness is measured, as for the Clifford map and the quadratic two-form of `𝔰`
(`TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMap`), in the charts of the associated
bundle `W⁺`, which are those of the principal bundle of `𝔰`; no smoothness of the unitary frame
bundle itself is used. When the unitary frames form a smooth principal bundle, these charts form
the smooth vector bundle structure of `W⁺`.

**The charts of `u₀`.** The principal bundle of `𝔰` is the extension `P ×_σ Spinᶜ(4)` of the
unitary frames `P` along the lift `σ`, and its preferred chart at `x₀` reads the point `[p, 1]`
over the frame `p` as `σ` of the coordinate of `p` in the preferred chart of `P` at `x₀`
(`TauCeti.PrincipalBundle.Extend.trivializationAt_inl`). Over each point `y` of the base set of
that chart, choose the frame `p` with coordinate `1`. Since `u₀(y) = [[p, 1], u]` for every unitary
frame (`TauCeti.OrthonormalFrameBundle.canonicalSpinor_eq_mk`), the coordinate of `u₀(y)` in the
preferred chart of `W⁺` at `x₀` is `σ(1) • u = u`
(`TauCeti.OrthonormalFrameBundle.trivializationAt_canonicalSpinor_snd`). So `u₀` is constant in
every preferred chart, hence a `C^n` section for every `n`
(`TauCeti.OrthonormalFrameBundle.contMDiff_canonicalSpinor`).

**The components of a smooth spinor.** The preferred charts of `W⁺` preserve the Hermitian inner
product (`TauCeti.AssociatedBundle.inner_trivializationAt`). For a `C^n` section `ψ` of `W⁺`, the
coefficient `α = ⟪u₀, ψ⟫` therefore reads `⟪u, c⟫` in the chart at `x₀`, where `c` is the
coordinate of `ψ`, so it is a `C^n` function (`ContMDiff.inner_canonicalSpinor`), and the
component `β = ψ - ⟪u₀, ψ⟫ u₀` along the complement of the canonical line is a `C^n` section
(`ContMDiff.sub_inner_canonicalSpinor_smul`). For a unit model spinor, when the model Kähler form
is self-dual and the positive half-spinors have complex rank two, these are Taubes's `α` and
`β = P_β ψ` (`TauCeti.OrthonormalFrameBundle.cliffordProjection_neg_kahlerForm_apply`), the
components in which the large-parameter Seiberg–Witten equations are projected.

## Main results

* `TauCeti.OrthonormalFrameBundle.trivializationAt_canonicalSpinor_snd`: in the preferred chart of
  `W⁺` at `x₀`, the canonical spinor has the constant coordinate `u` on the base set.
* `TauCeti.OrthonormalFrameBundle.contMDiff_canonicalSpinor`: the canonical spinor is a `C^n`
  section of `W⁺`.
* `ContMDiff.inner_canonicalSpinor`: the coefficient `⟪u₀, ψ⟫` of a `C^n` section `ψ` is a `C^n`
  function.
* `ContMDiff.sub_inner_canonicalSpinor_smul`: the component `ψ - ⟪u₀, ψ⟫ u₀` of a `C^n` section
  `ψ` is a `C^n` section.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold ContDiff InnerProductSpace Topology

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

open Orientation.HalfSpinModel TauCeti.SeibergWitten

local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalSmoothCanonicalSpinorModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X] {n : ℕ∞ω}

namespace TauCeti.OrthonormalFrameBundle

/-! ### The canonical spinor in the preferred charts -/

include hJV hu in
/-- **The canonical spinor in a preferred chart.** In the preferred chart of the positive
half-spinor bundle at `x₀`, the canonical spinor `u₀` over every point `y` of the base set of the
chart has coordinate `u`, when `u` lies on the canonical line of the model. -/
theorem trivializationAt_canonicalSpinor_snd {x₀ y : X}
    (hy : y ∈ (trivializationAt SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P
      x₀).baseSet) :
    (trivializationAt (o.HalfSpinModel hQ b ρ hρ 1)
        ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1) x₀
        ⟨y, canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u y⟩).2 = u := by
  -- `Trivialization.symm` takes a `Zero` instance on the fibres for its value off the base set;
  -- the unitary frames have none, and the value off the base set is never used below.
  let : ∀ y, Zero ((unitaryFrameLift hJ hJ₂ hJ₀ hF).P y) := fun _ ↦ ⟨Classical.arbitrary _⟩
  set t := trivializationAt (Subgroup.centralizer {J₀}) (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x₀
  -- The principal bundle of the canonical `Spinᶜ` structure is the extension of the unitary
  -- frames along `σ`, with the charts of `TauCeti.PrincipalBundle.Extend`.
  have hyU : y ∈ t.baseSet :=
    (PrincipalBundle.Extend.baseSet_trivializationAt (P := (unitaryFrameLift hJ hJ₂ hJ₀ hF).P)
      (unitarySpinCLift hJ₀ e h₀ h₂) (continuous_unitarySpinCLift hJ₀ e h₀ h₂) x₀).le hy
  have hinl := PrincipalBundle.Extend.trivializationAt_inl (unitarySpinCLift hJ₀ e h₀ h₂)
    (continuous_unitarySpinCLift hJ₀ e h₀ h₂) hyU (t.symm y 1)
  rw [t.apply_mk_symm hyU, map_one] at hinl
  rw [canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu (t.symm y 1),
    AssociatedBundle.trivializationAt_mk_snd hy, canonicalSpinCStructureInl]
  exact (congrArg (fun q ↦ q.2 • u) hinl).trans (one_smul _ u)

/-- Near `x₀`, every point lies in the base set of the preferred chart at `x₀` of the principal
bundle of the canonical `Spinᶜ` structure. -/
private theorem eventually_mem_baseSet_trivializationAt_canonicalSpinCStructure (x₀ : X) :
    ∀ᶠ y in 𝓝 x₀,
      y ∈ (trivializationAt SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P x₀).baseSet :=
  (trivializationAt SpinC _ x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀)

include hJV hu in
/-- **The canonical spinor is a smooth section**: `u₀` is a `C^n` section of the positive
half-spinor bundle for every `n`, in the charts of the associated bundle, when `u` lies on the
canonical line of the model. -/
theorem contMDiff_canonicalSpinor :
    ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n fun x ↦
      TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) := by
  intro x₀
  rw [contMDiffAt_section_iff]
  refine (contMDiffAt_const (c := u)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_baseSet_trivializationAt_canonicalSpinCStructure hJ hJ₂ hJ₀ hF e
    h₀ h₂ x₀] with y hy
  exact trivializationAt_canonicalSpinor_snd hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hy

end TauCeti.OrthonormalFrameBundle

/-! ### The components of a smooth positive spinor -/

open TauCeti.OrthonormalFrameBundle

variable {ψ : ∀ x, (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 x}
  {x₀ : X}

include hJV hu in
/-- **The coefficient of a smooth spinor along the canonical spinor is smooth**: for a section `ψ`
of the positive half-spinor bundle that is `C^n` at `x₀`, the coefficient `x ↦ ⟪u₀(x), ψ(x)⟫` is
`C^n` at `x₀`. For a unit model spinor this is the coefficient `α` of Taubes's decomposition
`ψ = α u₀ + β`. -/
theorem ContMDiffAt.inner_canonicalSpinor
    (hψ : ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)) x₀) :
    ContMDiffAt IB 𝓘(ℝ, ℂ) n
      (fun x ↦ ⟪canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x, ψ x⟫_ℂ) x₀ := by
  rw [contMDiffAt_section_iff] at hψ
  refine (((contDiff_const (c := u)).inner ℂ contDiff_id).comp_contMDiffAt
    hψ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_baseSet_trivializationAt_canonicalSpinCStructure hJ hJ₂ hJ₀ hF e
    h₀ h₂ x₀] with y hy
  -- The preferred charts preserve the inner product, and `u₀` has coordinate `u` in them.
  exact (AssociatedBundle.inner_trivializationAt hy _ _).symm.trans
    (congrArg (⟪·, _⟫_ℂ) (trivializationAt_canonicalSpinor_snd hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ
      hJV hu hy))

include hJV hu in
/-- **The coefficient of a smooth spinor along the canonical spinor is smooth**: for a `C^n`
section `ψ` of the positive half-spinor bundle, the coefficient `x ↦ ⟪u₀(x), ψ(x)⟫` is `C^n`. -/
theorem ContMDiff.inner_canonicalSpinor
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x))) :
    ContMDiff IB 𝓘(ℝ, ℂ) n
      (fun x ↦ ⟪canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x, ψ x⟫_ℂ) :=
  fun x₀ ↦ (hψ x₀).inner_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu

include hJV hu in
/-- **The component of a smooth spinor orthogonal to the canonical spinor is smooth**: for a
section `ψ` of the positive half-spinor bundle that is `C^n` at `x₀`, the section
`x ↦ ψ(x) - ⟪u₀(x), ψ(x)⟫ u₀(x)` is `C^n` at `x₀`. For a unit model spinor, when the model Kähler
form is self-dual and the positive half-spinors have complex rank two, this is the component
`β = P_β ψ` of Taubes's decomposition `ψ = α u₀ + β`
(`TauCeti.OrthonormalFrameBundle.cliffordProjection_neg_kahlerForm_apply`). -/
theorem ContMDiffAt.sub_inner_canonicalSpinor_smul
    (hψ : ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)) x₀) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x
        (ψ x - ⟪canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x, ψ x⟫_ℂ •
          canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)) x₀ := by
  rw [contMDiffAt_section_iff] at hψ ⊢
  refine ((contDiff_id.sub (((contDiff_const (c := u)).inner ℂ contDiff_id).smul
    (contDiff_const (c := u)))).comp_contMDiffAt hψ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_baseSet_trivializationAt_canonicalSpinCStructure hJ hJ₂ hJ₀ hF e
    h₀ h₂ x₀] with y hy
  -- The coordinates in the preferred chart are complex linear on the fibre, preserve the inner
  -- product, and give `u₀` the coordinate `u`.
  set t := trivializationAt (o.HalfSpinModel hQ b ρ hρ 1)
    ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1) x₀
  have hy' : y ∈ t.baseSet := by simpa [t] using hy
  have hu₀ := trivializationAt_canonicalSpinor_snd hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hy
  have hα := (AssociatedBundle.inner_trivializationAt hy _ (ψ y)).symm.trans
    (congrArg (⟪·, _⟫_ℂ) hu₀)
  have hlin := t.linear ℂ hy'
  refine (hlin.map_sub _ _).trans ?_
  rw [hlin.map_smul, hu₀, hα]
  -- The sides agree up to evaluating the composite on the right and unfolding the abbreviation
  -- `TauCeti.SpinCStructure.halfSpinorBundle` of the associated bundle in the chart.
  rfl

include hJV hu in
/-- **The component of a smooth spinor orthogonal to the canonical spinor is smooth**: for a `C^n`
section `ψ` of the positive half-spinor bundle, the section `x ↦ ψ(x) - ⟪u₀(x), ψ(x)⟫ u₀(x)` is
`C^n`. -/
theorem ContMDiff.sub_inner_canonicalSpinor_smul
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x
        (ψ x - ⟪canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x, ψ x⟫_ℂ •
          canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)) :=
  fun x₀ ↦ (hψ x₀).sub_inner_canonicalSpinor_smul hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu

