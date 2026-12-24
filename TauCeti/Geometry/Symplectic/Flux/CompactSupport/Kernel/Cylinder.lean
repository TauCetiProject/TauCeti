/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Cylinder
public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Kernel.Symplectic
public import TauCeti.Geometry.Symplectic.Flux.Cylinder

/-!
# The kernel of the compactly supported flux on a cylinder

Let `N` be a compact connected boundaryless finite-dimensional manifold and let `σ` be a
symplectic form on the cylinder `ℝ × N`, exact or not: for instance the area form `dr ∧ dθ` of
`ℝ × S¹`, or `dr ∧ dθ₁ + dθ₂ ∧ dθ₃` on `ℝ × T³`, whose class does not vanish. As on every
connected symplectic manifold, the kernel of the compactly supported endpoint flux
`Symp_(c,0)(ℝ × N, σ) → H¹_c(ℝ × N) / Γ_(σ,c)` is exactly `Ham_c(ℝ × N, σ)`
(`TauCeti.ker_compactEndpointFlux`), and a compactly supported isotopy
preserving `σ` ends in `Ham_c` exactly when its compactly supported flux lies in the flux group
`Γ_(σ,c)`
(`TauCeti.Diffeotopy.final_mem_compactHamiltonianGroup_iff_compactFlux_mem_compactFluxGroup`).
Unlike in `TauCeti.compactHamiltonianGroup_eq_compactIsotopyStabilizer` the last term of the exact
sequence does not vanish.

Here `H¹_c(ℝ × N)` is a line (`TauCeti.finrank_compactlySupportedDeRhamCohomology_prod_real`), and
a class in it is detected by the integral along a line `r ↦ (r, x₀)`
(`TauCeti.compactlySupportedDeRhamCohomology.mk_eq_zero_iff_integral_eq_zero`). For an exact form
`Γ_(σ,c)` is trivial (`TauCeti.compactFluxGroup_eq_bot_of_mem_exactForms`), so an isotopy ends in
`Ham_c` exactly when its flux form integrates to zero along one line
(`TauCeti.Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_iff_integral_fluxForm_eq_zero`),
for instance for the cylinder `ℝ × AddCircle p` with `dr ∧ dθ`
(`final_mem_compactHamiltonianGroup_cylinderAreaClosedForm_iff_integral_fluxForm_eq_zero`, in the
namespace `TauCeti`), whose compactly supported endpoint flux has kernel `Ham_c`
(`TauCeti.ker_compactEndpointFlux_cylinderAreaClosedForm`).

## Main results

* `TauCeti.Diffeotopy.final_mem_compactHamiltonianGroup_prod_real_iff_integral_fluxForm_eq_zero`:
  for an exact symplectic form on `ℝ × N`, an isotopy ends in `Ham_c` exactly when its flux form
  integrates to zero along one line.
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
  rw [Φ.final_mem_compactHamiltonianGroup_iff_compactFlux_mem_compactFluxGroup σ hσ hK hΦK hΦ,
    compactFluxGroup_eq_bot_of_mem_exactForms hσe, AddSubgroup.mem_bot, compactFlux_def]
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
  ker_compactEndpointFlux _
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
