/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Cylinder
public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Kernel
public import TauCeti.Geometry.Symplectic.Flux.Cylinder

import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-!
# The kernel of the compactly supported flux on a cylinder

Let `N` be a compact connected boundaryless finite-dimensional manifold and let `σ` be a
symplectic form on the cylinder `ℝ × N`, exact or not: for instance the area form `dr ∧ dθ` of
`ℝ × S¹`, or `dr ∧ dθ₁ + dθ₂ ∧ dθ₃` on `ℝ × T³`, whose class does not vanish. The compactly
supported endpoint flux `Symp_(c,0)(ℝ × N, σ) → H¹_c(ℝ × N) / Γ_(σ,c)`
(`TauCeti.compactEndpointFlux`) is onto (`TauCeti.compactEndpointFlux_surjective`) and vanishes on
`Ham_c(ℝ × N, σ)` (`TauCeti.compactHamiltonianGroup_subgroupOf_le_ker_compactEndpointFlux`). This
file proves that its kernel is exactly `Ham_c(ℝ × N, σ)`
(`TauCeti.ker_compactEndpointFlux_prod_real`), which completes the exact sequence

`1 → Ham_c(ℝ × N, σ) → Symp_(c,0)(ℝ × N, σ) → H¹_c(ℝ × N) / Γ_(σ,c) → 0`

(`TauCeti.quotientCompactHamiltonianGroupEquivProdReal`). Here `H¹_c(ℝ × N)` is a line, detected
by the integral along a line `r ↦ (r, x₀)`
(`TauCeti.compactlySupportedDeRhamCohomology.mk_eq_zero_iff_integral_eq_zero`), so unlike in
`TauCeti.compactHamiltonianGroup_eq_compactIsotopyStabilizer` the last term does not vanish.
Therefore a compactly supported isotopy preserving `σ` ends in `Ham_c` exactly when its compactly
supported flux lies in the flux group `Γ_(σ,c)`
(`Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_iff_compactFlux_mem_compactFluxGroup`, in
the namespace `TauCeti`).
For an exact form `Γ_(σ,c)` is trivial (`TauCeti.compactFluxGroup_eq_bot_of_mem_exactForms`), and
this says that the flux form integrates to zero along one line
(`TauCeti.Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_iff_integral_fluxForm_eq_zero`),
for instance for the cylinder `ℝ × AddCircle p` with `dr ∧ dθ`
(`final_mem_compactHamiltonianGroup_cylinderAreaClosedForm_iff_integral_fluxForm_eq_zero`, in the
namespace `TauCeti`).

The proof corrects the isotopy by a single symplectic flow, as in the compact case
(`TauCeti.Diffeotopy.exists_isHamiltonian_homotopicWith_of_flux_eq_zero`). Let `φ_t` be a
diffeotopy preserving `σ`, equal to the identity outside a compact set `K`, with zero compactly
supported flux.

* **Period coordinates.** After a reparametrization fixing both ends of time, which keeps the
  compactly supported flux (`TauCeti.Diffeotopy.compactFlux_reparam`), `φ_t` is read at all real
  times `u`, with velocity fields `X_u` vanishing outside `K`. Fix a compactly supported closed
  one-form `α` whose class spans `H¹_c(ℝ × N)` and the compactly supported symplectic vector field
  `Y = (σ♭)⁻¹ α`. Then `[ι_(X_u) σ] = a(u) [α]` in `H¹_c`, where `a(u)` is a quotient of line
  integrals, smooth in `u`, so `X_u - a(u) Y` is the Hamiltonian vector field of a compactly
  supported function:
  `TauCeti.exists_contDiff_hasCompactSupport_isHamiltonianVectorField_eulerianField_sub_prod_real`.
* **The correction.** With `A(t) = ∫₀ᵗ a`, let `ψ_t` be the flow of `Y` for time `A(t)`. The
  corrected isotopy `ψ_t⁻¹ ∘ φ_t` has compactly supported Hamiltonians at every time, so it ends in
  `Ham_c` (`TauCeti.Diffeotopy.final_mem_compactHamiltonianGroup_of_forall_hasCompactSupport`).
* **The total time vanishes.** For the same reason the compactly supported flux of the corrected
  isotopy vanishes (`TauCeti.Diffeotopy.compactFlux_eq_zero_of_forall_hasCompactSupport`). It is
  the flux of `φ`, which is zero, minus the flux `A(1) [α]` of `ψ`. Hence `A(1) = 0`, so `ψ₁` is
  the identity and `ψ_t⁻¹ ∘ φ_t` ends at `φ₁`.
* **The path class.** Since `A(1) = 0`, scaling the times `A(t)` by `1 - s` contracts `ψ_t` to the
  constant diffeotopy through flows of `Y`, which preserve `σ` and fix every point where `Y`
  vanishes (`TauCeti.Diffeotopy.homotopicWith_inf_fixingSubgroup_globalFlowDiffeotopyAlong_refl`).
  So `φ_t = ψ_t ∘ (ψ_t⁻¹ ∘ φ_t)` is homotopic to `ψ_t⁻¹ ∘ φ_t` relative to both time ends, through
  diffeomorphisms preserving `σ` and equal to the identity outside one compact set.

Every step compares fluxes of paths, never only of endpoints, so exactness of `σ` is not needed.
The result is the path-kernel theorem with common compact support: a compactly supported
symplectic isotopy has zero compactly supported flux exactly when, for some compact `L`, it is
homotopic relative to both time ends, through diffeomorphisms preserving `σ` and equal to the
identity outside `L`, to an isotopy with a Hamiltonian vanishing outside `L`
(`TauCeti.Diffeotopy.compactFlux_eq_zero_iff_exists_hasHamiltonian_homotopicWith_prod_real`).
Its endpoint form is the kernel theorem above.

## Main results

* `TauCeti.exists_contDiff_hasCompactSupport_isHamiltonianVectorField_eulerianField_sub_prod_real`:
  smooth period coordinates of the velocity fields of a compactly supported symplectic isotopy of
  a cylinder.
* `TauCeti.Diffeotopy.exists_hasHamiltonian_homotopicWith_prod_real_of_compactFlux_eq_zero`,
  `TauCeti.Diffeotopy.compactFlux_eq_zero_iff_exists_hasHamiltonian_homotopicWith_prod_real`: a
  compactly supported symplectic isotopy of a cylinder has zero compactly supported flux exactly
  when it is homotopic, with a common compact support, to a compactly supported Hamiltonian
  isotopy.
* `TauCeti.Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_of_compactFlux_eq_zero`: a
  compactly supported symplectic isotopy of a cylinder with zero compactly supported flux ends in
  `Ham_c`.
* `TauCeti.ker_compactEndpointFlux_prod_real`: the kernel of the compactly supported endpoint flux
  is `Ham_c`.
* `TauCeti.quotientCompactHamiltonianGroupEquivProdReal`: the exact sequence, as an isomorphism
  `Symp_(c,0) ⧸ Ham_c ≃* H¹_c / Γ_(σ,c)`.
* `Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_iff_compactFlux_mem_compactFluxGroup`,
  in the namespace `TauCeti`: a compactly supported symplectic isotopy of a cylinder ends in
  `Ham_c` exactly when its compactly supported flux lies in `Γ_(σ,c)`.
* `TauCeti.Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_iff_integral_fluxForm_eq_zero`:
  for an exact form, exactly when its flux form integrates to zero along one line.
* `TauCeti.ker_compactEndpointFlux_cylinderAreaClosedForm`,
  `final_mem_compactHamiltonianGroup_cylinderAreaClosedForm_iff_integral_fluxForm_eq_zero`: the
  case of `ℝ × AddCircle p` with `dr ∧ dθ`.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 4 (the flux homomorphism on compactly supported symplectomorphisms and its kernel).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

open SmoothForm Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type}
  [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N] [CompactSpace N]
  [ConnectedSpace N]

/-! ### Period coordinates of the velocity fields -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space N] [CompactSpace N] [ConnectedSpace N] in
/-- The integral of `ι_(X_u) σ` along a line `r ↦ (r, x₀)` of the cylinder is smooth in `u`, for
the velocity fields `X_u` of a smooth family of diffeomorphisms which are the identity outside a
compact set: it is a line integral over a fixed bounded interval. -/
private theorem contDiff_integral_interior_eulerianField (σ : SmoothTwoForm (𝓘(ℝ).prod I) (ℝ × N))
    {φ : ℝ → (ℝ × N) ≃ (ℝ × N)}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × (ℝ × N) ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × (ℝ × N) ↦ (φ p.1).symm p.2))
    {K : Set (ℝ × N)} (hK : IsCompact K) (hφK : ∀ u, ∀ x ∉ K, φ u x = x) (x₀ : N) :
    ContDiff ℝ ∞ fun u ↦ ∫ r, RoughForm.interior (eulerianField (𝓘(ℝ).prod I) φ u) σ.val (r, x₀)
      (fun _ ↦ ((1 : ℝ), (0 : E))) := by
  -- `K` lies over a bounded interval `(-R, R)`, off which the integrands vanish.
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).1 (hK.image continuous_fst).isBounded
  set γ : ℝ → ℝ × N := fun r ↦ (r, x₀)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ).prod I) ∞ γ := contMDiff_id.prodMk contMDiff_const
  have hγv (r : ℝ) : Manifold.curveVelocity (𝓘(ℝ).prod I) γ r = ((1 : ℝ), (0 : E)) := by
    rw [Manifold.curveVelocity_apply, mfderiv_prod_left]
    -- `ContinuousLinearMap.inl ℝ (TangentSpace 𝓘(ℝ) r) (TangentSpace I x₀) 1` is `(1, 0)` by
    -- definition, the tangent spaces being type synonyms of the model spaces `ℝ` and `E`.
    rfl
  have hsupp (u : ℝ) : Function.support (fun r ↦ RoughForm.interior
      (eulerianField (𝓘(ℝ).prod I) φ u) σ.val (r, x₀) (fun _ ↦ ((1 : ℝ), (0 : E)))) ⊆
      Ioc (-R) R := by
    intro r hr
    by_contra hrK
    simp only [Function.mem_support, ne_eq] at hr
    refine hr ?_
    have hx : (r, x₀) ∉ K := fun h ↦ hrK (Ioo_subset_Ioc_self (by
      simpa [Real.ball_eq_Ioo] using hR ⟨(r, x₀), h, rfl⟩))
    refine (RoughForm.interior_apply _ _ _ _).trans ?_
    rw [eulerianField_eq_zero_of_forall_apply_eq (hφK · _ hx)]
    exact (σ.val (r, x₀)).map_coord_zero 0 rfl
  have heq : (fun u ↦ ∫ r, RoughForm.interior (eulerianField (𝓘(ℝ).prod I) φ u) σ.val (r, x₀)
      (fun _ ↦ ((1 : ℝ), (0 : E)))) = fun u ↦
      pathIntegral (RoughForm.interior (eulerianField (𝓘(ℝ).prod I) φ u) σ.val) γ (-R) R := by
    funext u
    rw [pathIntegral_def, ← intervalIntegral.integral_eq_integral_of_support_subset (hsupp u)]
    simp only [γ, hγv]
  rw [heq]
  exact contDiff_pathIntegral_interior_eulerianField (by simp) hφ hφ' σ hγ (-R) R

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- On `H¹_c(ℝ × N)`, the class of `ι_X σ` is the multiple `Λ[ι_X σ] / Λ[ι_Y σ]` of the class of
`ι_Y σ ≠ 0`, for the line integral `Λ` through `x₀`; so `X` minus this multiple of `Y` is the
Hamiltonian vector field of a smooth compactly supported function. -/
private theorem exists_hasCompactSupport_isHamiltonianVectorField_sub_smul
    (σ : SmoothTwoForm (𝓘(ℝ).prod I) (ℝ × N)) (x₀ : N)
    {X Y : Cₛ^∞⟮𝓘(ℝ).prod I; ℝ × E, TangentSpace (𝓘(ℝ).prod I) (M := ℝ × N)⟯}
    (hX : σ.interiorₗ X ∈ compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1)
    (hY : σ.interiorₗ Y ∈ compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1)
    (hY₀ : compactlySupportedDeRhamCohomology.mk (𝓘(ℝ).prod I) 1 ⟨_, hY⟩ ≠ 0) :
    ∃ f : ℝ × N → ℝ, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      σ.IsHamiltonianVectorField f fun x ↦ X x -
        ((∫ r, (σ.interiorₗ X).val (r, x₀) (fun _ ↦ ((1 : ℝ), (0 : E)))) /
          ∫ r, (σ.interiorₗ Y).val (r, x₀) (fun _ ↦ ((1 : ℝ), (0 : E)))) • Y x := by
  -- The line integral through `x₀`, an injective linear functional on `H¹_c(ℝ × N)`.
  let Λ : compactlySupportedDeRhamCohomology (𝓘(ℝ).prod I) (ℝ × N) 1 →ₗ[ℝ] ℝ :=
    (compactlySupportedDeRhamCohomology.integral Manifold.Orientation.real).comp
      (compactlySupportedDeRhamCohomology.map (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod I)
        (fun r : ℝ ↦ (r, x₀)) (contMDiff_id.prodMk contMDiff_const)
        ((isClosed_singleton (x := x₀)).isProperMap_prodMk_right) 1)
  have hΛ : Function.Injective Λ :=
    (compactlySupportedDeRhamCohomology.bijective_integral_real _).injective.comp
      (compactlySupportedDeRhamCohomology.injective_map_prodMk x₀)
  obtain ⟨x, hx⟩ : ∃ x : compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1,
      x.val = σ.interiorₗ X := ⟨⟨_, hX⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1,
      y.val = σ.interiorₗ Y := ⟨⟨_, hY⟩, rfl⟩
  have hΛx : Λ (compactlySupportedDeRhamCohomology.mk _ 1 x) =
      ∫ r, (σ.interiorₗ X).val (r, x₀) (fun _ ↦ ((1 : ℝ), (0 : E))) :=
    (compactlySupportedDeRhamCohomology.integral_map_prodMk_mk x x₀).trans (by rw [hx])
  have hΛy : Λ (compactlySupportedDeRhamCohomology.mk _ 1 y) =
      ∫ r, (σ.interiorₗ Y).val (r, x₀) (fun _ ↦ ((1 : ℝ), (0 : E))) :=
    (compactlySupportedDeRhamCohomology.integral_map_prodMk_mk y x₀).trans (by rw [hy])
  rw [← hΛx, ← hΛy]
  set s := Λ (compactlySupportedDeRhamCohomology.mk _ 1 x) /
    Λ (compactlySupportedDeRhamCohomology.mk _ 1 y)
  -- `[x] = s [y]`, since both have the same line integral; so `x - s y` is exact.
  have hclass : compactlySupportedDeRhamCohomology.mk (𝓘(ℝ).prod I) 1 x =
      s • compactlySupportedDeRhamCohomology.mk (𝓘(ℝ).prod I) 1 y := by
    have hyY : y = ⟨_, hY⟩ := Subtype.ext hy
    have hy₀ : Λ (compactlySupportedDeRhamCohomology.mk _ 1 y) ≠ 0 := fun h ↦
      hY₀ (hΛ (by rw [← hyY]; exact h.trans (map_zero Λ).symm))
    refine hΛ ?_
    rw [map_smul, smul_eq_mul]
    exact (div_mul_cancel₀ _ hy₀).symm
  rw [← map_smul, ← sub_eq_zero, ← map_sub, compactlySupportedDeRhamCohomology.mk_eq_zero_iff]
    at hclass
  have hval : (x - s • y).val = σ.interiorₗ (X - s • Y) := by
    rw [Submodule.coe_sub, Submodule.coe_smul, hx, hy, map_sub, map_smul]
  obtain ⟨f, hf, hfc, hdf⟩ :=
    exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms _ hclass
  refine ⟨f, hf, hfc, SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.2 ?_⟩
  rw [hdf, hval, SmoothTwoForm.coe_interiorₗ, ContMDiffSection.coe_sub, ContMDiffSection.coe_smul]
  -- `⇑X - s • ⇑Y` is `fun x ↦ X x - s • Y x` by the definition of the pointwise operations.
  rfl

omit [FiniteDimensional ℝ E] in
/-- **Period coordinates of the velocity fields of a compactly supported symplectic isotopy of a
cylinder.** Let `N` be a compact connected manifold, `σ` a closed two-form on `ℝ × N`, and
`φ_u`, `u ∈ ℝ`, a smooth family of diffeomorphisms, with smooth inverses, all preserving `σ` and
equal to the identity outside a compact set. Let `Y` be a vector field whose contraction
`ι_Y σ` is compactly supported and closed, with nonzero class in `H¹_c(ℝ × N)`. Then there is a
smooth function `a` of time such that at every time `u` the Eulerian velocity field `X_u` differs
from `a(u) Y` by the Hamiltonian vector field of a smooth compactly supported function:
`[ι_(X_u) σ] = a(u) [ι_Y σ]` in `H¹_c(ℝ × N)`. -/
theorem exists_contDiff_hasCompactSupport_isHamiltonianVectorField_eulerianField_sub_prod_real
    {σ : SmoothTwoForm (𝓘(ℝ).prod I) (ℝ × N)} (hσ : σ.IsClosed) {φ : ℝ → (ℝ × N) ≃ (ℝ × N)}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × (ℝ × N) ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × (ℝ × N) ↦ (φ p.1).symm p.2))
    (hφσ : ∀ u, mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (φ u)
      (σ : RoughForm (𝓘(ℝ).prod I) (ℝ × N) ℝ 2) = σ)
    {K : Set (ℝ × N)} (hK : IsCompact K) (hφK : ∀ u, ∀ x ∉ K, φ u x = x)
    {Y : Cₛ^∞⟮𝓘(ℝ).prod I; ℝ × E, TangentSpace (𝓘(ℝ).prod I) (M := ℝ × N)⟯}
    (hY : σ.interiorₗ Y ∈ compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1)
    (hY₀ : compactlySupportedDeRhamCohomology.mk (𝓘(ℝ).prod I) 1 ⟨_, hY⟩ ≠ 0) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ u, ∃ f : ℝ × N → ℝ, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f ∧
      HasCompactSupport f ∧ σ.IsHamiltonianVectorField f
        fun x ↦ eulerianField (𝓘(ℝ).prod I) φ u x - a u • Y x := by
  obtain ⟨x₀⟩ : Nonempty N := inferInstance
  -- The velocity fields `Z u`, whose contractions `ι_(Z u) σ` are compactly supported and closed.
  have hZ (u : ℝ) : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun x ↦
        (⟨x, eulerianField (𝓘(ℝ).prod I) φ u x⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × N))) :=
    (contMDiff_eulerianField (m := ∞) (n := ∞) (by simp) hφ hφ').comp
      (contMDiff_const.prodMk contMDiff_id)
  let Z (u : ℝ) : Cₛ^∞⟮𝓘(ℝ).prod I; ℝ × E, TangentSpace (𝓘(ℝ).prod I) (M := ℝ × N)⟯ :=
    ⟨eulerianField (𝓘(ℝ).prod I) φ u, hZ u⟩
  have hβ (u : ℝ) := interiorₗ_mem_compactlySupportedClosedForms_of_eulerianField hσ hφ hφ' hφσ hK
    hφK u (Z := Z u) rfl
  refine ⟨fun u ↦ (∫ r, (σ.interiorₗ (Z u)).val (r, x₀) (fun _ ↦ ((1 : ℝ), (0 : E)))) /
      ∫ r, (σ.interiorₗ Y).val (r, x₀) (fun _ ↦ ((1 : ℝ), (0 : E))), ?_,
    fun u ↦ exists_hasCompactSupport_isHamiltonianVectorField_sub_smul σ x₀ (hβ u) hY hY₀⟩
  -- The coordinate is a line integral of `ι_(X_u) σ`, smooth in `u`, divided by a constant.
  refine ContDiff.div_const ?_ _
  simp only [Z, SmoothTwoForm.coe_interiorₗ]
  exact contDiff_integral_interior_eulerianField σ hφ hφ' hK hφK x₀

/-! ### The kernel theorem -/

/-- A compactly supported closed one-form `α` with nonzero class in `H¹_c(ℝ × N)`, and the
complete symplectic vector field `Y = (σ♭)⁻¹ α`, which contracts to `α` and vanishes outside a
compact set
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_symplecticVectorFields_interiorₗ_eq`). -/
private theorem exists_mk_ne_zero_interiorₗ_eq (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    ∃ α : compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1,
      compactlySupportedDeRhamCohomology.mk _ 1 α ≠ 0 ∧
      ∃ Y : Cₛ^∞⟮𝓘(ℝ).prod I; ℝ × E, TangentSpace (𝓘(ℝ).prod I) (M := ℝ × N)⟯,
        Y ∈ SmoothTwoForm.symplecticVectorFields σ.val ∧
        SmoothTwoForm.interiorₗ σ.val Y = α.val ∧ IsCompleteVectorField Y ∧
        ∃ L : Set (ℝ × N), IsCompact L ∧ ∀ x ∉ L, Y x = 0 := by
  -- `H¹_c(ℝ × N)` is a line, so it has a nonzero class.
  have : Nontrivial (compactlySupportedDeRhamCohomology (𝓘(ℝ).prod I) (ℝ × N) 1) :=
    Module.nontrivial_of_finrank_eq_succ finrank_compactlySupportedDeRhamCohomology_prod_real
  obtain ⟨c, hc⟩ := exists_ne (0 : compactlySupportedDeRhamCohomology (𝓘(ℝ).prod I) (ℝ × N) 1)
  obtain ⟨α, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective _ 1 c
  obtain ⟨Y, hY, hYα, hYc, hYL⟩ := hσ.exists_mem_symplecticVectorFields_interiorₗ_eq α
  exact ⟨α, hc, Y, hY, hYα, hYc, _, (mem_compactlySupportedForms _).mp
    ((mem_compactlySupportedClosedForms _).mp α.property).1, hYL⟩

omit [CompactSpace N] [ConnectedSpace N] in
/-- **The correction.** Let `φ_t` be a diffeotopy, read at all real times as a family `φ_u`, and
let `ψ_t` be the flow of a complete symplectic vector field `Y` for the times `A t`. If at every
time the velocity field `X_u` of `φ` differs from `A'(u) Y` by the Hamiltonian vector field of a
compactly supported function, then at every time the velocity field of the corrected isotopy
`ψ_t⁻¹ ∘ φ_t` is the Hamiltonian vector field of a compactly supported function. -/
private theorem forall_exists_hasCompactSupport_isHamiltonianVectorField_velocity_trans_symm
    {σ : SmoothTwoForm (𝓘(ℝ).prod I) (ℝ × N)} (hσ : σ.IsClosed)
    {Φ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N)} {φ : ℝ → (ℝ × N) ≃ (ℝ × N)}
    (hφΦ : ∀ (s : unitInterval) (y : ℝ × N), φ s y = Φ (s, y))
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × (ℝ × N) ↦ φ p.1 p.2))
    {Y : Cₛ^∞⟮𝓘(ℝ).prod I; ℝ × E, TangentSpace (𝓘(ℝ).prod I) (M := ℝ × N)⟯}
    (hY : Y ∈ σ.symplecticVectorFields) (hYc : IsCompleteVectorField Y) {A : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hA₀ : A 0 = 0)
    (hHam : ∀ u, ∃ f : ℝ × N → ℝ, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      σ.IsHamiltonianVectorField f fun x ↦ eulerianField (𝓘(ℝ).prod I) φ u x - deriv A u • Y x)
    (t : unitInterval) :
    ∃ f : ℝ × N → ℝ, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      σ.IsHamiltonianVectorField f
        ((Φ.trans (globalFlowDiffeotopyAlong le_top Y.contMDiff hYc A hA hA₀).symm).velocity
          t) := by
  set Ψ := globalFlowDiffeotopyAlong le_top Y.contMDiff hYc A hA hA₀
  have hΨσ := timeSlice_globalFlowDiffeotopyAlong_mem_diffeomorphStabilizer hσ hY hYc A hA hA₀
  -- At time `t`, `X_t - A'(t) Y` is the difference of the velocity fields of `φ` and `ψ`, so its
  -- compactly supported Hamiltonian, transported along `ψ_t`, generates `ψ_t⁻¹ ∘ φ_t`.
  obtain ⟨f, hf, hfc, hfX⟩ := hHam t
  have hX : (fun x ↦ Φ.velocity t x - Ψ.velocity t x) =
      fun x ↦ eulerianField (𝓘(ℝ).prod I) φ t x - deriv A t • Y x := by
    funext x
    rw [Φ.velocity_eq_eulerianField (by simp) hφΦ
      ((hφ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)),
      velocity_globalFlowDiffeotopyAlong]
  exact ⟨f ∘ Ψ.timeSlice t, hf.comp (Ψ.timeSlice t).contMDiff,
    hfc.comp_homeomorph (Ψ.timeSlice t).toHomeomorph,
    isHamiltonianVectorField_velocity_trans_symm Φ Ψ (hΨσ t) (hf.mdifferentiable (by simp))
      (hX ▸ hfX)⟩

omit [CompactSpace N] in
/-- **The total time vanishes.** Let `φ_t` be a compactly supported diffeotopy preserving `σ` with
zero compactly supported flux, and `ψ_t` the flow of a compactly supported symplectic vector field
`Y` for the times `A t`, where `ι_Y σ = α` has nonzero class in `H¹_c`. If the velocity fields of
`ψ_t⁻¹ ∘ φ_t` have compactly supported Hamiltonians, then `A 1 = 0`: the compactly supported flux
of `ψ_t⁻¹ ∘ φ_t` vanishes, while it is that of `φ` minus `A 1 [α]`. -/
private theorem apply_one_eq_zero_of_compactFlux_eq_zero
    (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2)
    {Φ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N)} {K : Set (ℝ × N)} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦσ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val)
    (hΦ : Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦσ)
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0)
    {α : compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1}
    (hα : compactlySupportedDeRhamCohomology.mk _ 1 α ≠ 0)
    {Y : Cₛ^∞⟮𝓘(ℝ).prod I; ℝ × E, TangentSpace (𝓘(ℝ).prod I) (M := ℝ × N)⟯}
    (hY : Y ∈ SmoothTwoForm.symplecticVectorFields σ.val)
    (hYα : SmoothTwoForm.interiorₗ σ.val Y = α.val) (hYc : IsCompleteVectorField Y)
    {L : Set (ℝ × N)} (hL : IsCompact L) (hYL : ∀ x ∉ L, Y x = 0) {A : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hA₀ : A 0 = 0)
    (hcorr : ∀ t, ∃ f : ℝ × N → ℝ, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      SmoothTwoForm.IsHamiltonianVectorField σ.val f
        ((Φ.trans (globalFlowDiffeotopyAlong le_top Y.contMDiff hYc A hA hA₀).symm).velocity t)) :
    A 1 = 0 := by
  have hσc : σ.val.IsClosed := (isClosed_def _).2 ((mem_closedForms _ σ.val).1 σ.property)
  set Ψ := globalFlowDiffeotopyAlong le_top Y.contMDiff hYc A hA hA₀
  have hΨσ := timeSlice_globalFlowDiffeotopyAlong_mem_diffeomorphStabilizer hσc hY hYc A hA hA₀
  have hΨL (t : unitInterval) : EqOn (fun x ↦ Ψ (t, x)) id Lᶜ := fun x hx ↦
    globalFlowDiffeotopyAlong_apply_of_eq_zero le_top Y.contMDiff hYc A hA hA₀ (hYL x hx) t
  have hσ'' : ∀ t, (Φ.trans Ψ.symm).timeSlice t ∈ diffeomorphStabilizer σ.val :=
    timeSlice_trans_mem_diffeomorphStabilizer hΦσ (timeSlice_symm_mem_diffeomorphStabilizer hΨσ)
  have hK'' := eqOn_id_trans hΦK (eqOn_id_symm hΨL)
  -- The velocity fields of `ψ_t⁻¹ ∘ φ_t` have compactly supported Hamiltonians, so its compactly
  -- supported flux vanishes.
  have hker := (Φ.trans Ψ.symm).compactFlux_eq_zero_of_forall_hasCompactSupport (hK.union hL)
    hK'' hcorr (final_mem_diffeomorphStabilizer hσ'')
    ((Φ.trans Ψ.symm).fluxForm_mem_compactlySupportedForms σ.val (hK.union hL) hK'')
  rw [Φ.compactFlux_trans Ψ.symm σ (final_mem_diffeomorphStabilizer hΦσ)
      (final_mem_diffeomorphStabilizer (timeSlice_symm_mem_diffeomorphStabilizer hΨσ)) _
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK)
      (Ψ.symm.fluxForm_mem_compactlySupportedForms σ.val hL (eqOn_id_symm hΨL)) _ hK hΦK,
    Ψ.compactFlux_symm σ (final_mem_diffeomorphStabilizer hΨσ) _
      (Ψ.fluxForm_mem_compactlySupportedForms σ.val hL hΨL) _ hL hΨL, hΦ, add_zero,
    neg_eq_zero, compactFlux_def] at hker
  -- The flux form of `ψ` is `A 1 ι_Y σ = A 1 α`.
  have hΨflux : (⟨_, (Ψ.fluxForm_mem_compactlySupportedClosedForms hσc
      (final_mem_diffeomorphStabilizer hΨσ) hL hΨL)⟩ :
      compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1) = A 1 • α :=
    Subtype.ext ((fluxForm_globalFlowDiffeotopyAlong hY hYc A hA hA₀).trans
      (by rw [hYα, Submodule.coe_smul]))
  rw [hΨflux, map_smul, smul_eq_zero] at hker
  exact hker.resolve_right hα

/-- **The correction, with common support.** Let `φ_t` be a compactly supported diffeotopy
preserving `σ` with zero compactly supported flux, whose motion on `[0, 1]` is the restriction of a
smooth family `φ_u`, `u ∈ ℝ`, of diffeomorphisms preserving `σ` and equal to the identity outside
`K`. Correcting `φ_t` by the flow `ψ_t` of `Y = (σ♭)⁻¹ α` for the times `A t` gives a diffeotopy
`ψ_t⁻¹ ∘ φ_t` with a Hamiltonian vanishing outside a compact set `L ⊇ K`, and `φ_t` is homotopic
to it through diffeomorphisms preserving `σ` and fixing `Lᶜ`: `ψ_t` contracts in that way because
`A 1 = 0`. -/
private theorem exists_hasHamiltonian_homotopicWith_of_apply_eq
    (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N)} {φ : ℝ → (ℝ × N) ≃ (ℝ × N)} {K : Set (ℝ × N)}
    (hK : IsCompact K) (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦσ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val)
    (hφΦ : ∀ (s : unitInterval) (y : ℝ × N), φ s y = Φ (s, y))
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × (ℝ × N) ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × (ℝ × N) ↦ (φ p.1).symm p.2))
    (hφσ : ∀ u, mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (φ u)
      (σ.val : RoughForm (𝓘(ℝ).prod I) (ℝ × N) ℝ 2) = σ.val)
    (hφK : ∀ u, ∀ x ∉ K, φ u x = x)
    (h : Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦσ)
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0) :
    ∃ (L : Set (ℝ × N)) (Ψ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N))
      (F : (ℝ × N) × unitInterval → ℝ), IsCompact L ∧ K ⊆ L ∧ Ψ.HasHamiltonian σ.val F ∧
      (∀ x ∉ L, ∀ t, F (x, t) = 0) ∧
      HomotopicWith (diffeomorphStabilizer σ.val ⊓ Diffeomorph.fixingSubgroup Lᶜ) Φ Ψ := by
  have hσc : σ.val.IsClosed := (isClosed_def _).2 ((mem_closedForms _ σ.val).1 σ.property)
  -- The correcting field `Y = (σ♭)⁻¹ α`, the period coordinates `a` of the velocity fields of `φ`
  -- along `[α]`, and their integral `A`.
  obtain ⟨α, hα, Y, hY, hYα, hYc, L, hL, hYL⟩ := exists_mk_ne_zero_interiorₗ_eq σ hσ
  have hYmem :
      SmoothTwoForm.interiorₗ σ.val Y ∈ compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1 :=
    hYα ▸ α.property
  obtain ⟨a, ha, hHam⟩ :=
    exists_contDiff_hasCompactSupport_isHamiltonianVectorField_eulerianField_sub_prod_real hσc hφ
      hφ' hφσ hK hφK hYmem (by rwa [show (⟨_, hYmem⟩ : compactlySupportedClosedForms _ _ 1) = α from
        Subtype.ext hYα])
  let A (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, a v
  have hderiv : deriv A = a := funext (ha.continuous.deriv_integral _ 0)
  have hA : ContDiff ℝ ∞ A := (intervalIntegral.contDiff_primitive_of_contDiff ha 0).of_le le_rfl
  have hA₀ : A 0 = 0 := intervalIntegral.integral_same
  -- The corrected isotopy `ψ_t⁻¹ ∘ φ_t` has compactly supported Hamiltonians at every time, so it
  -- has one Hamiltonian vanishing outside a compact set `L'`, and the total time `A 1` vanishes.
  have hcorr := forall_exists_hasCompactSupport_isHamiltonianVectorField_velocity_trans_symm hσc
    hφΦ hφ hY hYc hA hA₀ (by rw [hderiv]; exact hHam)
  set Ψ := globalFlowDiffeotopyAlong le_top Y.contMDiff hYc A hA hA₀
  have hΨσ := timeSlice_globalFlowDiffeotopyAlong_mem_diffeomorphStabilizer hσc hY hYc A hA hA₀
  have hΨL (t : unitInterval) : EqOn (fun x ↦ Ψ (t, x)) id Lᶜ := fun x hx ↦
    globalFlowDiffeotopyAlong_apply_of_eq_zero le_top Y.contMDiff hYc A hA hA₀ (hYL x hx) t
  have hCK := eqOn_id_trans hΦK (eqOn_id_symm hΨL)
  obtain ⟨F, L', hF, hL', hFL'⟩ :=
    (Φ.trans Ψ.symm).exists_hasHamiltonian_of_forall_hasCompactSupport (hK.union hL) hCK hcorr
  have hA₁ : A 1 = 0 :=
    apply_one_eq_zero_of_compactFlux_eq_zero σ hK hΦK hΦσ h hα hY hYα hYc hL hYL hA hA₀ hcorr
  -- With `L₀ = K ∪ L ∪ L'`, `ψ_t` contracts through diffeomorphisms preserving `σ` and fixing
  -- `L₀ᶜ`, so `φ_t = ψ_t ∘ (ψ_t⁻¹ ∘ φ_t)` is homotopic to `ψ_t⁻¹ ∘ φ_t` in the same way.
  have hΨrefl := homotopicWith_inf_fixingSubgroup_globalFlowDiffeotopyAlong_refl hσc hY hYc hA hA₀
    hA₁ (s := (K ∪ L ∪ L')ᶜ) fun x hx ↦ hYL x fun h ↦ hx (.inl (.inr h))
  refine ⟨K ∪ L ∪ L', _, F, (hK.union hL).union hL', subset_union_left.trans subset_union_left,
    hF, fun x hx t ↦ hFL' x (fun h ↦ hx (.inr h)) t,
    hΨrefl.homotopicWith_trans_symm (mem_sliceSubgroup.2 fun t ↦ ⟨?_, ?_⟩)⟩
  · exact timeSlice_trans_mem_diffeomorphStabilizer hΦσ
      (timeSlice_symm_mem_diffeomorphStabilizer hΨσ) t
  · exact Diffeomorph.mem_fixingSubgroup_iff.2 fun x hx ↦
      (timeSlice_apply _ t x).trans (hCK t fun h ↦ hx (.inl h))

/-- **Compactly supported symplectic isotopies of a cylinder with zero compactly supported flux are
homotopic with common support to compactly supported Hamiltonian isotopies.** Let `N` be a compact
connected boundaryless finite-dimensional manifold and `σ` a symplectic form on `ℝ × N`. If a
diffeotopy `φ_t` preserving `σ` at every time and equal to the identity outside a compact set has
zero compactly supported flux, then there are a compact set `L` and a diffeotopy `ψ_t` with a
Hamiltonian, read along the motion, vanishing outside `L` at every time, such that `φ_t` is
homotopic to `ψ_t` relative to both time ends through diffeomorphisms preserving `σ` and equal to
the identity outside `L`. -/
theorem Diffeotopy.exists_hasHamiltonian_homotopicWith_prod_real_of_compactFlux_eq_zero
    (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N)} {K : Set (ℝ × N)} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val)
    (h : Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦ)
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0) :
    ∃ (L : Set (ℝ × N)) (Ψ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N))
      (F : (ℝ × N) × unitInterval → ℝ), IsCompact L ∧ Ψ.HasHamiltonian σ.val F ∧
      (∀ x ∉ L, ∀ t, F (x, t) = 0) ∧
      HomotopicWith (diffeomorphStabilizer σ.val ⊓ Diffeomorph.fixingSubgroup Lᶜ) Φ Ψ := by
  -- Read the motion at all real times as a smooth family `φ_u` of time slices of `Φ`, by a
  -- reparametrization `Φ.reparam ρ` fixing both ends; `compactFlux_reparam` keeps the flux.
  obtain ⟨Φ', φ, -, ⟨ρ, hρ₀, hρ₁, rfl⟩, hΦ'σ, hφΦ', hφΦ, hφ, hφ', hφσ⟩ :=
    exists_homotopicWith_apply_eq hΦ
  have hφK (u : ℝ) (x : ℝ × N) (hx : x ∉ K) : φ u x = x := by
    obtain ⟨s, hs⟩ := hφΦ u
    exact (hs x).trans (hΦK s hx)
  have hΦ'K (t : unitInterval) : EqOn (fun x ↦ Φ.reparam ρ (t, x)) id Kᶜ := fun x hx ↦
    (hφΦ' t x).symm.trans (hφK t x hx)
  obtain ⟨L, Ψ, F, hL, hKL, hF, hFL, hhom⟩ :=
    exists_hasHamiltonian_homotopicWith_of_apply_eq σ hσ hK hΦ'K hΦ'σ hφΦ' hφ hφ' hφσ hφK
      ((Φ.compactFlux_reparam σ hρ₀ hρ₁ (final_mem_diffeomorphStabilizer hΦ) _
        (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) _ hK hΦK).trans h)
  -- The straight-line homotopy of the reparametrization passes through time slices of `Φ`, which
  -- preserve `σ` and fix `Lᶜ ⊆ Kᶜ`.
  refine ⟨L, Ψ, F, hL, hF, hFL, HomotopicWith.trans ?_ hhom le_rfl⟩
  exact (reparam_homotopicWith
    (S := diffeomorphStabilizer σ.val ⊓ Diffeomorph.fixingSubgroup Lᶜ)
    (mem_sliceSubgroup.2 fun t ↦ ⟨hΦ t, Diffeomorph.mem_fixingSubgroup_iff.2 fun x hx ↦
      (Φ.timeSlice_apply t x).trans (hΦK t fun h ↦ hx (hKL h))⟩) hρ₀ hρ₁).symm

/-- **The path-kernel theorem for the compactly supported flux of a cylinder.** Let `N` be a compact
connected boundaryless finite-dimensional manifold and `σ` a symplectic form on `ℝ × N`. A
diffeotopy `φ_t` preserving `σ` at every time and equal to the identity outside a compact set has
zero compactly supported flux exactly when, for some compact set `L`, it is homotopic relative to
both time ends, through diffeomorphisms preserving `σ` and equal to the identity outside `L`, to a
diffeotopy with a Hamiltonian, read along the motion, vanishing outside `L` at every time. -/
theorem Diffeotopy.compactFlux_eq_zero_iff_exists_hasHamiltonian_homotopicWith_prod_real
    (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N)} {K : Set (ℝ × N)} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val) :
    Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦ)
        (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0 ↔
      ∃ (L : Set (ℝ × N)) (Ψ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N))
        (F : (ℝ × N) × unitInterval → ℝ), IsCompact L ∧ Ψ.HasHamiltonian σ.val F ∧
        (∀ x ∉ L, ∀ t, F (x, t) = 0) ∧
        HomotopicWith (diffeomorphStabilizer σ.val ⊓ Diffeomorph.fixingSubgroup Lᶜ) Φ Ψ :=
  ⟨Φ.exists_hasHamiltonian_homotopicWith_prod_real_of_compactFlux_eq_zero σ hσ hK hΦK hΦ,
    fun ⟨_, _, _, hL, hF, hFL, hhom⟩ ↦ compactFlux_eq_zero_of_homotopicWith_hasHamiltonian hL hF hFL
      (hhom.mono inf_le_right) _ _⟩

/-- **Compactly supported symplectic isotopies of a cylinder with zero compactly supported flux end
in `Ham_c`.** Let `N` be a compact connected boundaryless finite-dimensional manifold and `σ` a
symplectic form on `ℝ × N`. If a diffeotopy `φ_t` preserving `σ` at every time and equal to the
identity outside a compact set has zero compactly supported flux, then `φ₁` lies in
`Ham_c(ℝ × N, σ)`. -/
theorem Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_of_compactFlux_eq_zero
    (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N)} {K : Set (ℝ × N)} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val)
    (h : Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦ)
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0) :
    Φ.final ∈ compactHamiltonianGroup σ.val := by
  obtain ⟨L, Ψ, F, hL, hF, hFL, hhom⟩ :=
    Φ.exists_hasHamiltonian_homotopicWith_prod_real_of_compactFlux_eq_zero σ hσ hK hΦK hΦ h
  -- The maps of `Ψ` preserve `σ` and are the identity outside `L`.
  have hΨ := mem_sliceSubgroup.1 hhom.mem_sliceSubgroup_right
  rw [hhom.final_eq]
  exact final_mem_compactHamiltonianGroup hL
    (fun t x hx ↦ (Ψ.timeSlice_apply t x).symm.trans
      (Diffeomorph.mem_fixingSubgroup_iff.1 (hΨ t).2 x hx))
    (fun t ↦ (hΨ t).1) hF hL hFL

/-- **The kernel of the compactly supported endpoint flux on a cylinder.** Let `N` be a compact
connected boundaryless finite-dimensional manifold and `σ` a symplectic form on `ℝ × N`. An element
of `Symp_(c,0)(ℝ × N, σ)` has trivial compactly supported endpoint flux exactly when it lies in
`Ham_c(ℝ × N, σ)`. -/
theorem ker_compactEndpointFlux_prod_real (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    (compactEndpointFlux σ).ker =
      (compactHamiltonianGroup σ.val).subgroupOf (compactIsotopyStabilizer σ.val) := by
  refine le_antisymm (fun φ hφ ↦ ?_)
    (compactHamiltonianGroup_subgroupOf_le_ker_compactEndpointFlux σ)
  obtain ⟨Φ, K, hK, hΦK, hΦ, hfin, h0⟩ := mem_ker_compactEndpointFlux_iff.1 hφ
  exact Subgroup.mem_subgroupOf.2
    (hfin ▸ Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_of_compactFlux_eq_zero σ hσ hK
      hΦK hΦ h0)

/-- **The compactly supported flux exact sequence on a cylinder.** Let `N` be a compact connected
boundaryless finite-dimensional manifold and `σ` a symplectic form on `ℝ × N`. The compactly
supported endpoint flux identifies `Symp_(c,0)(ℝ × N, σ) ⧸ Ham_c(ℝ × N, σ)` with
`H¹_c(ℝ × N) / Γ_(σ,c)`. This is the exact sequence
`1 → Ham_c(ℝ × N, σ) → Symp_(c,0)(ℝ × N, σ) → H¹_c(ℝ × N) / Γ_(σ,c) → 0`, read through the first
isomorphism theorem. The isomorphism sends the class of `φ` to its compactly supported endpoint
flux (`TauCeti.quotientCompactHamiltonianGroupEquivProdReal_mk`). -/
def quotientCompactHamiltonianGroupEquivProdReal (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    compactIsotopyStabilizer σ.val ⧸
        (compactHamiltonianGroup σ.val).subgroupOf (compactIsotopyStabilizer σ.val) ≃*
      Multiplicative
        (compactlySupportedDeRhamCohomology (𝓘(ℝ).prod I) (ℝ × N) 1 ⧸ compactFluxGroup σ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_compactEndpointFlux_prod_real σ hσ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (compactEndpointFlux_surjective hσ))

/-- The isomorphism `Symp_(c,0) ⧸ Ham_c ≃* H¹_c / Γ_(σ,c)` of a cylinder sends the class of `φ` to
its compactly supported endpoint flux. -/
@[simp]
theorem quotientCompactHamiltonianGroupEquivProdReal_mk (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) (φ : compactIsotopyStabilizer σ.val) :
    quotientCompactHamiltonianGroupEquivProdReal σ hσ φ = compactEndpointFlux σ φ := by
  simp only [quotientCompactHamiltonianGroupEquivProdReal, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk _ _

/-- **Compactly supported Hamiltonian isotopies of a cylinder, by the flux group.** Let `N` be a
compact connected boundaryless finite-dimensional manifold and `σ` a symplectic form on `ℝ × N`. A
diffeotopy preserving `σ` at every time and equal to the identity outside a compact set ends in
`Ham_c(ℝ × N, σ)` exactly when its compactly supported flux lies in the compactly supported flux
group `Γ_(σ,c)`. -/
theorem Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_iff_compactFlux_mem_compactFluxGroup
    (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N)} {K : Set (ℝ × N)} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val) :
    Φ.final ∈ compactHamiltonianGroup σ.val ↔
      Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦ)
        (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) ∈ compactFluxGroup σ := by
  have h := SetLike.ext_iff.1 (ker_compactEndpointFlux_prod_real σ hσ)
    ⟨Φ.final, final_mem_compactIsotopyStabilizer hK hΦK hΦ⟩
  rw [MonoidHom.mem_ker, compactEndpointFlux_apply _ hK hΦK hΦ rfl
    (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK), ofAdd_eq_one,
    QuotientAddGroup.eq_zero_iff, Subgroup.mem_subgroupOf] at h
  exact h.symm

/-- **Compactly supported Hamiltonian isotopies of a cylinder, by a line integral.** Let `N` be a
compact connected boundaryless finite-dimensional manifold and `σ` an exact symplectic form on
`ℝ × N`. A diffeotopy preserving `σ` at every time and equal to the identity outside a compact set
ends in `Ham_c(ℝ × N, σ)` exactly when its flux form integrates to zero along one line
`r ↦ (r, x₀)`. -/
theorem Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_iff_integral_fluxForm_eq_zero
    (σ : closedForms (𝓘(ℝ).prod I) (ℝ × N) 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    (hσe : σ.val ∈ exactForms (𝓘(ℝ).prod I) (ℝ × N) 2)
    {Φ : Diffeotopy (𝓘(ℝ).prod I) ∞ (ℝ × N)} {K : Set (ℝ × N)} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val) (x₀ : N) :
    Φ.final ∈ compactHamiltonianGroup σ.val ↔
      ∫ r, (Φ.fluxForm σ.val).val (r, x₀) (fun _ ↦ ((1 : ℝ), (0 : E))) = 0 := by
  -- For an exact form the flux group is trivial.
  rw [Φ.final_mem_compactHamiltonianGroup_prod_real_iff_compactFlux_mem_compactFluxGroup σ hσ hK
    hΦK hΦ, compactFluxGroup_eq_bot_of_mem_exactForms hσe, AddSubgroup.mem_bot, compactFlux_def]
  exact compactlySupportedDeRhamCohomology.mk_eq_zero_iff_integral_eq_zero _ x₀

/-! ### The cylinder `ℝ × AddCircle p` -/

section AddCircle

variable (p : ℝ) [Fact (0 < p)]

/-- **The kernel of the compactly supported endpoint flux of `ℝ × AddCircle p`.** For the area
form `dr ∧ dθ`, a compactly supported area-preserving diffeomorphism isotopic to the identity
through such maps has trivial compactly supported endpoint flux exactly when it lies in
`Ham_c(ℝ × AddCircle p, dr ∧ dθ)`. -/
theorem ker_compactEndpointFlux_cylinderAreaClosedForm :
    (compactEndpointFlux (cylinderAreaClosedForm p)).ker =
      (compactHamiltonianGroup (cylinderAreaClosedForm p).val).subgroupOf
        (compactIsotopyStabilizer (cylinderAreaClosedForm p).val) :=
  ker_compactEndpointFlux_prod_real _
    ((coe_cylinderAreaClosedForm p).symm ▸ isNondegenerate_cylinderAreaForm p)

/-- **Compactly supported Hamiltonian isotopies of the cylinder, by a line integral.** A diffeotopy
of `ℝ × AddCircle p` preserving `dr ∧ dθ` at every time and equal to the identity outside a
compact set ends in `Ham_c(ℝ × AddCircle p, dr ∧ dθ)` exactly when its flux form integrates to zero
along one line `r ↦ (r, θ₀)`. -/
theorem final_mem_compactHamiltonianGroup_cylinderAreaClosedForm_iff_integral_fluxForm_eq_zero
    {Φ : Diffeotopy (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × AddCircle p)} {K : Set (ℝ × AddCircle p)}
    (hK : IsCompact K) (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer (cylinderAreaClosedForm p).val)
    (θ₀ : AddCircle p) :
    Φ.final ∈ compactHamiltonianGroup (cylinderAreaClosedForm p).val ↔
      ∫ r, (Φ.fluxForm (cylinderAreaClosedForm p).val).val (r, θ₀)
        (fun _ ↦ ((1 : ℝ), (0 : ℝ))) = 0 :=
  Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_iff_integral_fluxForm_eq_zero _
    ((coe_cylinderAreaClosedForm p).symm ▸ isNondegenerate_cylinderAreaForm p)
    ((coe_cylinderAreaClosedForm p).symm ▸ cylinderAreaForm_mem_exactForms p) hK hΦK hΦ θ₀

end AddCircle

end TauCeti
