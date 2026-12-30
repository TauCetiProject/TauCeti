/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Action.Gauge
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.TorusFamily
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Algebra.Module.ZLattice.Family.Lift
import TauCeti.Geometry.Manifold.RegularValue.Section

/-!
# Lifting a second section through the Hamiltonian flows

Let `σ` be a symplectic form on a boundaryless manifold `M` of dimension `2 |ι|`, and let
`F : M → (ι → ℝ)` be a smooth family of pairwise Poisson-commuting functions with complete
Hamiltonian vector fields, with the conventions `ι_{X_f} σ = df` and `{f, g} = σ(X_f, X_g)`. Their
flows generate an action `v • y` of `ι → ℝ` on `M`
(`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction`).

Let `s` be a smooth section of `F` over an open set `U` of values, and `P` a continuous family of
lattices over `U` whose lattice at `c` is exactly the group of periods of `s c`. A second section
`s'` through the same orbits, `s' c = v_c • s c`, determines `v_c` only up to the periods of
`s c`. This file shows that over a simply connected `U` these vectors can be chosen as a function
of `c` as regular as `s'`: there is a `Cⁿ` map `h` with

`s' c = h(c) • s c` on `U`

(`TauCeti.SmoothTwoForm.IsSymplectic.exists_contDiffOn_hamiltonianFlowAction_section_eq`). Here the
parametrizations of the lattices need not be injective: their kernel is the same at every `c`, and
`Λ` may be divided by it. When they are injective, on a preconnected `U` two continuous such maps
differ by a single lattice vector,
`h' c = h c + P c l` (`exists_eq_add_of_hamiltonianFlowAction_section_eq`, in the same namespace).

The sweep `[c, v] ↦ v • s c` is a homeomorphism from the period quotient `(U × ℝ^ι)/Λ` onto an open
subset of `M` (`TauCeti.SmoothTwoForm.IsSymplectic.isOpenEmbedding_torusFamilyMap`), so `s'` is a
continuous map into this quotient, whose fibres are tori when the lattices have full rank. Its orbit
projection `U × ℝ^ι → (U × ℝ^ι)/Λ` is a covering map, so `s'` lifts continuously over the simply
connected `U` (`TauCeti.exists_continuous_lift_torusFamily`), and the lift is `Cⁿ` because the sweep
`(v, c) ↦ v • s c` is a local diffeomorphism
(`TauCeti.SmoothTwoForm.IsSymplectic.isLocalDiffeomorphOn_hamiltonianFlowAction_section`). Simple
connectivity cannot be dropped: over an annulus of values, a section winding once around the orbits
relative to `s` has no continuous lift.

This supplies the move `h` taken as given in
`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Action.Gauge`, so the uniqueness there extends
from a moved section `h • s` to any second isotropic section through the same orbits. Over a
star-convex open set `D` of values, two systems of isotropic action-angle data `(s, λ, A)` and
`(s', λ', A')`, whose sections pass through the same orbits, are related by an integral affine
change of the actions and an angle gauge,

`A' = P A + b` and `Ψ'(θ, c) = Ψ(θ P + g(c), c)` with `∑ᵢ gᵢ dAᵢ = dS`

(`exists_eq_mulVec_add_and_angleMap_eq_of_exists_hamiltonianFlowAction_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsSymplectic`). In action-angle coordinates `(θ, I)` this is the change
`(θ, I) ↦ (P⁻ᵀ (θ + ∂φ/∂I), P I + b)` for a function `φ` of the actions.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsSymplectic`:

* `exists_contDiffOn_hamiltonianFlowAction_section_eq`: a `Cⁿ` section through the orbits of `s`
  over a simply connected set of values is `h • s` for a `Cⁿ` map `h`.
* `exists_eq_add_of_hamiltonianFlowAction_section_eq`: two continuous such maps differ by a single
  period.
* `exists_eq_mulVec_add_and_angleMap_eq_of_exists_hamiltonianFlowAction_eq`: action-angle data along
  two isotropic sections through the same orbits are unique up to integral affine changes and angle
  gauge.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (Lagrangian sections and the ambiguity of action-angle coordinates).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (action-angle variables).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.33 (the
  lifting criterion).
-/

public section

open Set Filter Module Topology Function Real Matrix
open ContinuousLinearMap (proj)
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type*} [Fintype ι] {F : M → ι → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
  (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))
  {s s' : (ι → ℝ) → M}

/-! ### Lifting a section through the period lattices -/

section Lift

variable {U : TopologicalSpace.Opens (ι → ℝ)} {Λ : Type*} [AddCommGroup Λ]
  {P : U → Λ →ₗ[ℤ] (ι → ℝ)}
  (hper : ∀ (c : U) (l : Λ), P c l ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc (s c))
  (hstab : ∀ (c : U) (v : ι → ℝ), v ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc (s c) →
    v ∈ LinearMap.range (P c))
  (hcont : ∀ l, Continuous fun c : U ↦ P c l) (hFs : ∀ c ∈ U, F (s c) = c)

include hσ hF hcomm hc hper hcont hFs

/-- The relations among the period parametrizations are the same at every point of a preconnected
set of values: a period that depends continuously on `c` and tends to zero is zero, since the sweep
`(v, c) ↦ v • s c` is injective near `(0, c₀)`. -/
private theorem ker_le_ker_of_mem_hamiltonianFlowStabilizer
    (hdim : 2 * Fintype.card ι = finrank ℝ E) (hU : IsPreconnected (U : Set (ι → ℝ)))
    (hs : ContMDiffOn 𝓘(ℝ, ι → ℝ) I ∞ s U) (c c' : U) :
    LinearMap.ker (P c) ≤ LinearMap.ker (P c') := by
  intro l hl
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU
  have hclopen : IsClopen {c : U | P c l = 0} := by
    refine ⟨isClosed_eq (hcont l) continuous_const, isOpen_iff_mem_nhds.2 fun c₀ hc₀ ↦ ?_⟩
    have h := hσ.isLocalDiffeomorphOn_hamiltonianFlowAction_section hF hcomm hc hdim U.isOpen hs
      hFs ⟨(0, c₀), mem_univ _, c₀.property⟩
    -- The local inverse of the sweep at `(0, c₀)` separates the points near `(0, c₀)`.
    have h1 := (((hcont l).prodMk continuous_subtypeVal).tendsto' c₀ (0, (c₀ : ι → ℝ))
      (by rw [show P c₀ l = 0 from hc₀])).eventually h.localInverse_eventuallyEq_left
    have h0 := ((continuous_const.prodMk continuous_subtypeVal).tendsto' c₀ (0, (c₀ : ι → ℝ))
      rfl).eventually h.localInverse_eventuallyEq_left
    filter_upwards [h1, h0] with c h1 h0
    refine congrArg Prod.fst (h1.symm.trans (Eq.trans (congrArg h.localInverse ?_) h0))
    exact (hσ.hamiltonianFlowAction_apply_eq_iff hF hcomm hc).2
      (by simpa using neg_mem (hper c l))
  exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨c, hl⟩) c'

include hstab

/-- The case of `exists_contDiffOn_hamiltonianFlowAction_section_eq` in which the period
parametrizations are injective. -/
private theorem exists_contDiffOn_hamiltonianFlowAction_section_eq_of_injective
    (hinj : ∀ c, Injective (P c)) (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hU : IsSimplyConnected (U : Set (ι → ℝ)))
    (hs : ContMDiffOn 𝓘(ℝ, ι → ℝ) I ∞ s U) {n : ℕ∞} (hs' : ContMDiffOn 𝓘(ℝ, ι → ℝ) I n s' U)
    (hss' : ∀ c ∈ U, ∃ v, s' c = (hσ.hamiltonianFlowAction hF hcomm hc v).toMul (s c)) :
    ∃ h : (ι → ℝ) → ι → ℝ, ContDiffOn ℝ n h U ∧
      ∀ c ∈ U, s' c = (hσ.hamiltonianFlowAction hF hcomm hc (h c)).toMul (s c) := by
  let _ := periodAddAction P
  -- `s c` is a regular point of `F`, so its group of periods is discrete.
  have (c : U) : DiscreteTopology (LinearMap.range (P c)) := by
    have hreg : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F (s c) :=
      isRegularPoint_of_contMDiffOn_section (by simp) U.isOpen hs hFs c.property (hF (s c))
    have h := hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc hreg
    exact h.of_subset (range_subset_iff.2 (hper c))
  have : SimplyConnectedSpace U := hU
  have : LocallyPathConnectedSpace U :=
    U.isOpen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  -- Each value `s' c` is the image under the descended sweep of a point `τ c` over `c`.
  have hτ (c : U) : ∃ z, hσ.torusFamilyMap hF hcomm hc s P hper z = s' c ∧
      torusFamilyProjection P z = c := by
    obtain ⟨v, hv⟩ := hss' c c.property
    exact ⟨Quotient.mk _ (c, v), by rw [torusFamilyMap_mk, hv], torusFamilyProjection_mk P _⟩
  choose τ hτ hτc using hτ
  -- `τ` is continuous, since the descended sweep is an embedding and `s'` is continuous on `U`.
  have hτcont : Continuous τ := by
    rw [(hσ.isOpenEmbedding_torusFamilyMap hF hcomm hc s P hper hdim hs hFs
      hstab).isEmbedding.continuous_iff, show _ ∘ τ = (U : Set (ι → ℝ)).domRestrict s' from
      funext hτ]
    exact hs'.continuousOn.domRestrict
  -- Lift `τ` through the period covering of the simply connected set `U`.
  obtain ⟨β, hβ, hβτ⟩ := exists_continuous_lift_torusFamily P hcont hinj hτcont
  have hβs (c : U) : s' c = (hσ.hamiltonianFlowAction hF hcomm hc (β c)).toMul (s c) := by
    rw [← hτ c, ← hβτ c, hτc c, torusFamilyMap_mk]
  -- Extend the lift by zero off `U`.
  set h : (ι → ℝ) → ι → ℝ := Function.extend (↑) β 0
  have hh (c : U) : h c = β c := Subtype.val_injective.extend_apply β 0 c
  have hhc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.2 <| by
    rwa [show (U : Set (ι → ℝ)).domRestrict h = β from funext hh]
  have hhs : ∀ c ∈ U, s' c = (hσ.hamiltonianFlowAction hF hcomm hc (h c)).toMul (s c) :=
    fun c hcU ↦ by rw [hh ⟨c, hcU⟩]; exact hβs ⟨c, hcU⟩
  refine ⟨h, ?_, hhs⟩
  -- The sweep is a local diffeomorphism, so the continuous lift `c ↦ (h c, c)` of `s'` is `Cⁿ`.
  have hloc : IsLocalDiffeomorphOn (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ι → ℝ)) I n
      (fun p : (ι → ℝ) × (ι → ℝ) ↦ (hσ.hamiltonianFlowAction hF hcomm hc p.1).toMul (s p.2))
      (univ ×ˢ U) := fun x ↦
    (hσ.isLocalDiffeomorphOn_hamiltonianFlowAction_section hF hcomm hc hdim U.isOpen hs hFs
      x).of_le (by exact_mod_cast le_top)
  have hg := (hloc.comp_contMDiffOn_iff (f := fun c ↦ (h c, c)) (fun _ hcU ↦ ⟨mem_univ _, hcU⟩)
    (hhc.prodMk continuousOn_id)).1 (hs'.congr fun c hcU ↦ (hhs c hcU).symm)
  exact contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn hg)

/-- **A section through the same orbits is a move by the flows.** On a manifold of dimension
`2 · |ι|`, let `s` be a smooth section of `F` over a simply connected open set `U` of values, and
let `P c : Λ →ₗ[ℤ] (ι → ℝ)`, for `c ∈ U`, be a continuous family of maps whose range is exactly the
group of periods of `s c`; they need not be injective. Let `s'` be a `Cⁿ` map on `U` with `s' c` in
the orbit of `s c` under the flows for every `c ∈ U`. Then there is a `Cⁿ` map `h` on `U` with
`s' c = h(c) • s c` for every `c ∈ U`. -/
theorem exists_contDiffOn_hamiltonianFlowAction_section_eq
    (hdim : 2 * Fintype.card ι = finrank ℝ E) (hU : IsSimplyConnected (U : Set (ι → ℝ)))
    (hs : ContMDiffOn 𝓘(ℝ, ι → ℝ) I ∞ s U) {n : ℕ∞} (hs' : ContMDiffOn 𝓘(ℝ, ι → ℝ) I n s' U)
    (hss' : ∀ c ∈ U, ∃ v, s' c = (hσ.hamiltonianFlowAction hF hcomm hc v).toMul (s c)) :
    ∃ h : (ι → ℝ) → ι → ℝ, ContDiffOn ℝ n h U ∧
      ∀ c ∈ U, s' c = (hσ.hamiltonianFlowAction hF hcomm hc (h c)).toMul (s c) := by
  have : SimplyConnectedSpace U := hU
  obtain ⟨c₀⟩ : Nonempty U := inferInstance
  have hker := hσ.ker_le_ker_of_mem_hamiltonianFlowStabilizer hF hcomm hc hper hcont hFs hdim
    hU.isPathConnected.isConnected.isPreconnected hs
  -- Divide `Λ` by the common kernel of the parametrizations.
  let Q (c : U) : (Λ ⧸ LinearMap.ker (P c₀)) →ₗ[ℤ] (ι → ℝ) :=
    (LinearMap.ker (P c₀)).liftQ (P c) (hker c₀ c)
  have hrange (c : U) : LinearMap.range (Q c) = LinearMap.range (P c) :=
    Submodule.range_liftQ ..
  refine hσ.exists_contDiffOn_hamiltonianFlowAction_section_eq_of_injective hF hcomm hc (P := Q)
    (fun c l ↦ ?_) (fun c v hv ↦ (hrange c).symm ▸ hstab c v hv)
    (fun l ↦ Submodule.Quotient.induction_on _ l hcont) hFs (fun c ↦ ?_) hdim hU hs hs' hss'
  · induction l using Submodule.Quotient.induction_on with
    | H l => exact hper c l
  · exact LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ (hker c c₀))

end Lift

section Unique

variable {U : Set (ι → ℝ)} {Λ : Type*} [AddCommGroup Λ] {P : U → Λ →ₗ[ℤ] (ι → ℝ)}
  [∀ c, DiscreteTopology (LinearMap.range (P c))]
  (hstab : ∀ (c : U) (v : ι → ℝ), v ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc (s c) →
    v ∈ LinearMap.range (P c))
  (hcont : ∀ l, Continuous fun c : U ↦ P c l) (hinj : ∀ c, Injective (P c))

include hσ hF hcomm hc hstab hcont hinj

/-- **The move between two sections is unique up to a period.** Let `U` be a preconnected set
of values, `s` a map from `U` to `M`, and `P` a continuous family of discrete lattices over `U`
whose lattice at `c` contains every period of `s c`. If two continuous maps `h` and `h'` on `U` move
`s` to the same map, `h'(c) • s c = h(c) • s c`, then they differ by a single lattice vector:
`h' c = h c + P c l` for one `l : Λ` and every `c ∈ U`. -/
theorem exists_eq_add_of_hamiltonianFlowAction_section_eq
    (hU : IsPreconnected (U : Set (ι → ℝ))) {h h' : (ι → ℝ) → ι → ℝ} (hh : ContinuousOn h U)
    (hh' : ContinuousOn h' U)
    (hhh' : ∀ c ∈ U, (hσ.hamiltonianFlowAction hF hcomm hc (h' c)).toMul (s c) =
      (hσ.hamiltonianFlowAction hF hcomm hc (h c)).toMul (s c)) :
    ∃ l : Λ, ∀ c : U, h' c = h c + P c l := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU
  -- At each `c`, the difference `h' c - h c` fixes `s c`, so it is a lattice vector.
  obtain ⟨l, hl⟩ := exists_eq_period_of_mem_range P hcont hinj continuous_id
    (hh'.domRestrict.sub hh.domRestrict) fun c ↦ hstab c _ <| by
      rw [Pi.sub_apply, ← neg_add_eq_sub]
      exact (hσ.hamiltonianFlowAction_apply_eq_iff hF hcomm hc).1 (hhh' c c.property).symm
  exact ⟨l, fun c ↦ eq_add_of_sub_eq' (hl c)⟩

end Unique

/-! ### Uniqueness of action-angle data along two sections -/

/-- **Action-angle data along two sections are unique up to integral affine changes and angle
gauge.** On a manifold of dimension `2 · |ι|`, let `s` be a smooth isotropic section of `F` over a
star-convex open set `D` of values, and `s'` a `C¹` isotropic map on `D` with `s' c` in the orbit
of `s c` under the flows for every `c ∈ D`. Let `λ⁽ⁱ⁾` and `λ'⁽ⁱ⁾` be continuous families of
vectors on `D`, the `λ⁽ⁱ⁾(c)` linearly independent, with action variables `A` and `A'`:
`dAᵢ = (2π)⁻¹ ∑ⱼ λ⁽ⁱ⁾ⱼ dcⱼ` and `dA'ᵢ = (2π)⁻¹ ∑ⱼ λ'⁽ⁱ⁾ⱼ dcⱼ`. Suppose both describe the period
lattice: for every `c ∈ D`, the periods of `s c` form `2π (DA_c)ᵀ ℤ^ι`, and those of `s' c` form
`2π (DA'_c)ᵀ ℤ^ι`. Then there are `P ∈ GL(ι, ℤ)`, `b : ι → ℝ`, a `C²` function `S` on `D` and
angle shifts `g(c)` such that on `D`

* the actions change by the integral affine map `A' = P A + b`;
* the periods change by `λ'⁽ⁱ⁾ = ∑ₖ Pᵢₖ λ⁽ᵏ⁾`;
* the angle shift is a gradient in the actions: `∑ᵢ gᵢ dAᵢ = dS`, that is `g = ∂S/∂I`;
* the angle maps `Ψ` of `(s, λ)` and `Ψ'` of `(s', λ')` are related by
  `Ψ'(θ, c) = Ψ(θ P + g(c), c)`. -/
theorem exists_eq_mulVec_add_and_angleMap_eq_of_exists_hamiltonianFlowAction_eq [DecidableEq ι]
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {D : Set (ι → ℝ)} {c₀ : ι → ℝ} (hDo : IsOpen D)
    (hD : StarConvex ℝ c₀ D) (hs : ContMDiffOn 𝓘(ℝ, ι → ℝ) I ∞ s D) (hFs : ∀ c ∈ D, F (s c) = c)
    (hL : ∀ c ∈ D, ∀ b b' : ι → ℝ, SmoothBundleForm.eval₂ σ (s c)
      (mfderiv 𝓘(ℝ, ι → ℝ) I s c b) (mfderiv 𝓘(ℝ, ι → ℝ) I s c b') = 0)
    (hs' : ContMDiffOn 𝓘(ℝ, ι → ℝ) I 1 s' D)
    (hss' : ∀ c ∈ D, ∃ v, s' c = (hσ.hamiltonianFlowAction hF hcomm hc v).toMul (s c))
    (hL' : ∀ c ∈ D, ∀ b b' : ι → ℝ, SmoothBundleForm.eval₂ σ (s' c)
      (mfderiv 𝓘(ℝ, ι → ℝ) I s' c b) (mfderiv 𝓘(ℝ, ι → ℝ) I s' c b') = 0)
    {p p' : ι → (ι → ℝ) → ι → ℝ} {A A' : (ι → ℝ) → ι → ℝ}
    (hp : ∀ i, ContinuousOn (p i) D) (hp' : ∀ i, ContinuousOn (p' i) D)
    (hli : ∀ c ∈ D, LinearIndependent ℝ fun i ↦ p i c)
    (hA : ∀ c ∈ D, ∀ i, HasFDerivAt (fun c ↦ A c i)
      ((2 * π)⁻¹ • ∑ j, p i c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c)
    (hA' : ∀ c ∈ D, ∀ i, HasFDerivAt (fun c ↦ A' c i)
      ((2 * π)⁻¹ • ∑ j, p' i c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c)
    (hΛ : ∀ c ∈ D, hσ.hamiltonianFlowStabilizer hF hcomm hc (s c) =
      ((2 * π) • fderiv ℝ A c).transposeLattice)
    (hΛ' : ∀ c ∈ D, hσ.hamiltonianFlowStabilizer hF hcomm hc (s' c) =
      ((2 * π) • fderiv ℝ A' c).transposeLattice) :
    ∃ (P : GL ι ℤ) (b : ι → ℝ) (S : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ), ContDiffOn ℝ 2 S D ∧
      ∀ c ∈ D, A' c = (P : Matrix ι ι ℤ).map (↑) *ᵥ A c + b ∧
        (∀ i, p' i c = ∑ k, ((P : Matrix ι ι ℤ) i k : ℝ) • p k c) ∧
        HasFDerivAt S (∑ i, g c i • fderiv ℝ (fun c ↦ A c i) c) c ∧
        ∀ θ, hσ.angleMap hF hcomm hc s' p' (θ, c) =
          hσ.angleMap hF hcomm hc s p (θ ᵥ* (P : Matrix ι ι ℤ).map (↑) + g c, c) := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, 0, 0, contDiffOn_empty, fun _ hcD ↦ hcD.elim⟩
  let U : TopologicalSpace.Opens (ι → ℝ) := ⟨D, hDo⟩
  have : ContractibleSpace U := hD.contractibleSpace hne
  -- The periods of `s c` are the integral combinations `n ↦ ∑ i, nᵢ λ⁽ⁱ⁾(c)`, a continuous
  -- family of lattices over `U`.
  let Pc : U → (ι → ℤ) →ₗ[ℤ] (ι → ℝ) := fun c ↦ Fintype.linearCombination ℤ fun i ↦ p i c
  have hstabP (c : U) : hσ.hamiltonianFlowStabilizer hF hcomm hc (s c) =
      (LinearMap.range (Pc c)).toAddSubgroup := by
    rw [hΛ c c.property, transposeLattice_eq_closure_of_hasFDerivAt (hA c c.property),
      Fintype.range_linearCombination, Submodule.span_int_eq_addSubgroupClosure]
  -- `s'` is the move `h • s` of `s` by a `C¹` map `h`.
  obtain ⟨h, hh, hhs⟩ := hσ.exists_contDiffOn_hamiltonianFlowAction_section_eq hF hcomm hc
    (U := U) (P := Pc) (fun c l ↦ by rw [hstabP]; exact LinearMap.mem_range_self _ _)
    (fun c v hv ↦ by rwa [hstabP] at hv)
    (fun l ↦ continuous_finsetSum _ fun i _ ↦ (hp i).domRestrict.const_smul (l i))
    hFs hdim (inferInstance : SimplyConnectedSpace U) hs (n := 1) hs' hss'
  have heq (c : ι → ℝ) (hcD : c ∈ D) :
      s' =ᶠ[𝓝 c] fun c ↦ (hσ.hamiltonianFlowAction hF hcomm hc (h c)).toMul (s c) :=
    eventually_of_mem (hDo.mem_nhds hcD) hhs
  -- Apply the uniqueness theorem for the moved section `h • s`.
  obtain ⟨P, b, S, g, hS, hPb⟩ :=
    hσ.exists_eq_mulVec_add_and_angleMap_hamiltonianFlowAction_section_eq hF hcomm hc hDo hD
      (hs.mdifferentiableOn (by simp)) hFs hL hh (fun c hcD b b' ↦ by
        -- Near `c` the moved section is `s'`, so it has the same differential at `c`.
        have hd (v : ι → ℝ) : mfderiv 𝓘(ℝ, ι → ℝ) I
            (fun c ↦ (hσ.hamiltonianFlowAction hF hcomm hc (h c)).toMul (s c)) c v =
              mfderiv 𝓘(ℝ, ι → ℝ) I s' c v := by
          rw [(heq c hcD).mfderiv_eq]
          -- `tangentSpaceCast` is the identity on the underlying vectors.
          rfl
        rw [hd, hd, ← hhs c hcD]
        exact hL' c hcD b b')
      hp hp' hli hA hA' hΛ fun c hcD ↦ by rw [← hhs c hcD]; exact hΛ' c hcD
  refine ⟨P, b, S, g, hS, fun c hcD ↦ ⟨(hPb c hcD).1, (hPb c hcD).2.1, (hPb c hcD).2.2.1,
    fun θ ↦ ?_⟩⟩
  have hθ := (hPb c hcD).2.2.2 θ
  simp only [angleMap_apply] at hθ ⊢
  rwa [hhs c hcD]

end IsSymplectic

end SmoothTwoForm

end TauCeti
