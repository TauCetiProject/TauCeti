/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport.PathIntegral
public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Kernel
public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.OrderedFlow

import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.FiniteDimensional
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic

/-!
# The kernel of the compactly supported flux of a symplectic form

Let `σ` be a symplectic form on a connected boundaryless finite-dimensional manifold `M`, compact
or not. Its first compactly supported de Rham cohomology `H¹_c(M)` may be infinite-dimensional,
for instance for a surface of infinite genus. The compactly supported endpoint flux
`Symp_(c,0)(M, σ) → H¹_c(M) / Γ_(σ,c)` (`TauCeti.compactEndpointFlux`) is onto
(`TauCeti.compactEndpointFlux_surjective`) and vanishes on `Ham_c(M, σ)`
(`TauCeti.compactHamiltonianGroup_subgroupOf_le_ker_compactEndpointFlux`). This file proves that
its kernel is exactly `Ham_c(M, σ)` (`TauCeti.ker_compactEndpointFlux`), which gives the exact
sequence

`1 → Ham_c(M, σ) → Symp_(c,0)(M, σ) → H¹_c(M) / Γ_(σ,c) → 0`

(`TauCeti.quotientCompactHamiltonianGroupEquiv`). It is the path-kernel theorem with common compact
support: a compactly supported symplectic isotopy has zero compactly supported flux exactly when,
for some compact `L`, it is homotopic relative to both time ends, through diffeomorphisms preserving
`σ` and equal to the identity outside `L`, to an isotopy with a Hamiltonian vanishing outside `L`
(`TauCeti.Diffeotopy.compactFlux_eq_zero_iff_exists_hasHamiltonian_homotopicWith`). For
symplectic `σ` this recovers the case `H¹_c(M) = 0`, which
`TauCeti.compactHamiltonianGroup_eq_compactIsotopyStabilizer` proves for every closed `σ`, and it
contains the case of a cylinder `ℝ × N`, where `H¹_c` is a line
(`TauCeti.Geometry.Symplectic.Flux.CompactSupport.Kernel.Cylinder`).

The proof is that of the compact case (`TauCeti.ker_endpointFlux`), with every primitive chosen
with compact support. Let `φ_t` be a diffeotopy preserving `σ`, equal to the identity outside a
compact set `K`, with zero compactly supported flux.

* **Period coordinates.** After a reparametrization fixing both ends of time, the motion is a smooth
  family `φ_u`, `u ∈ ℝ`, with velocity fields `X_u` vanishing outside `K`. The classes in `H¹_c(M)`
  of the compactly supported closed one-forms vanishing outside `K` span a finite-dimensional
  subspace `V` (`TauCeti.compactlySupportedDeRhamCohomology.finiteDimensional_spanSupportedIn`). Fix
  complete symplectic vector fields `Y i`, vanishing outside a compact set, such that the classes
  `[ι_(Y i) σ]` form a basis of `V`. The coordinates `a i u` of `[ι_(X_u) σ] ∈ V` in that basis are
  finite linear combinations of line integrals of `ι_(X_u) σ` along smooth curves
  (`TauCeti.compactlySupportedDeRhamCohomology.exists_apply_mk_eq_sum_pathIntegral`), so they are
  smooth in `u`, and `X_u - ∑ i, a i u • Y i` is the Hamiltonian vector field of a compactly
  supported function
  (`TauCeti.exists_contDiff_hasCompactSupport_isHamiltonianVectorField_eulerianField_sub_sum`).
* **The correction.** With `A i t = ∫₀ᵗ a i`, let `ψ_t` be the ordered flow of the `Y i` along the
  times `A i t`. Pushing a compactly supported symplectic vector field forward by a diffeomorphism
  isotopic to the identity with compact support changes it by the Hamiltonian vector field of a
  compactly supported function
  (`TauCeti.Diffeotopy.exists_hasCompactSupport_eval₂_mfderiv_final_eq_add`), because such a
  diffeomorphism acts trivially on `H¹_c(M)`
  (`TauCeti.Diffeotopy.mpullback_final_sub_mem_exactCompactlySupportedForms`). So the velocity
  fields of the corrected isotopy `ψ_t⁻¹ ∘ φ_t` have compactly supported Hamiltonians at every time,
  hence one Hamiltonian vanishing outside a compact set.
* **The total times vanish.** The compactly supported flux of `ψ_t⁻¹ ∘ φ_t` therefore vanishes, so
  the compactly supported flux `∑ i, A i 1 [ι_(Y i) σ]` of `ψ`
  (`TauCeti.Diffeotopy.compactFlux_orderedGlobalFlowDiffeotopy`) equals that of `φ`, which is zero,
  and every `A i 1` vanishes. Then `ψ_t` contracts, through ordered flows of the `Y i`, which fix
  every point where all the `Y i` vanish, so `φ_t` is homotopic to `ψ_t⁻¹ ∘ φ_t` with common
  compact support.

## Main results

* `TauCeti.exists_contDiff_hasCompactSupport_isHamiltonianVectorField_eulerianField_sub_sum`: smooth
  period coordinates in `H¹_c(M)` of the velocity fields of a compactly supported symplectic
  isotopy.
* `TauCeti.Diffeotopy.compactFlux_eq_zero_iff_exists_hasHamiltonian_homotopicWith`: the path-kernel
  theorem with common compact support.
* `TauCeti.Diffeotopy.final_mem_compactHamiltonianGroup_iff_compactFlux_mem_compactFluxGroup`: a
  compactly supported symplectic isotopy ends in `Ham_c` exactly when its compactly supported flux
  lies in `Γ_(σ,c)`.
* `TauCeti.ker_compactEndpointFlux`: the kernel of the compactly supported endpoint flux is `Ham_c`.
* `TauCeti.quotientCompactHamiltonianGroupEquiv`: the exact sequence, as an isomorphism
  `Symp_(c,0) ⧸ Ham_c ≃* H¹_c / Γ_(σ,c)`.

## References

* Augustin Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Proposition II.1.1 and the
  diagram on p. 191.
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
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-! ### Period coordinates of the velocity fields -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The contraction `ι_(X_u) σ` of the velocity field of a smooth family of diffeomorphisms
vanishes at every point that no diffeomorphism of the family moves. -/
private theorem interior_eulerianField_apply_eq_zero {σ : SmoothTwoForm I M} {φ : ℝ → M ≃ M}
    {x : M} (hx : ∀ u, φ u x = x) (u : ℝ) :
    RoughForm.interior (eulerianField I φ u) σ.val x = 0 := by
  ext v
  rw [RoughForm.interior_apply, eulerianField_eq_zero_of_forall_apply_eq hx]
  exact (σ.val x).map_coord_zero 0 rfl

/-- The coordinates in `H¹_c(M)` of the classes `[ι_(X_u) σ]` of the velocity fields `X_u` of a
smooth family of diffeomorphisms equal to the identity outside a compact set are smooth in `u`. On
the forms vanishing outside a suitable compact set, a linear functional on `H¹_c(M)` is a finite
combination of line integrals, and those of `ι_(X_u) σ` are smooth in `u`. -/
private theorem contDiff_apply_mk_of_eq_interior_eulerianField [PreconnectedSpace M]
    {σ : SmoothTwoForm I M} {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (φ p.1).symm p.2)) {K : Set M}
    (hK : IsCompact K) (hφK : ∀ u, ∀ x ∉ K, φ u x = x)
    {β : ℝ → compactlySupportedClosedForms I M 1}
    (hβ : ∀ u, ((β u : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) =
      RoughForm.interior (eulerianField I φ u) σ.val)
    (f : Module.Dual ℝ (compactlySupportedDeRhamCohomology I M 1)) :
    ContDiff ℝ ∞ fun u ↦ f (compactlySupportedDeRhamCohomology.mk I 1 (β u)) := by
  -- A compact `L ⊇ K` all of whose complementary components have noncompact closure; every
  -- `β u` vanishes outside `K`.
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL, -, hLc⟩ := exists_isCompact_finite_connectedComponents_compl hK
  have hβL (u : ℝ) (x : M) (hx : x ∉ L) : (β u).val.val x = 0 := by
    rw [hβ]
    exact interior_eulerianField_apply_eq_zero (hφK · x fun h ↦ hx (interior_subset (hKL h))) u
  obtain ⟨n, γ, c, hγ, hc⟩ :=
    compactlySupportedDeRhamCohomology.exists_apply_mk_eq_sum_pathIntegral hL hLc f
  have heq : (fun u ↦ f (compactlySupportedDeRhamCohomology.mk I 1 (β u))) =
      fun u ↦ ∑ j, c j * pathIntegral (RoughForm.interior (eulerianField I φ u) σ.val)
        (γ j) 0 1 := by
    funext u
    rw [hc (β u) (hβL u), ← hβ]
  rw [heq]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    (contDiff_pathIntegral_interior_eulerianField (by simp) hφ hφ' σ (hγ j).1 0 1)

/-- **Period coordinates in `H¹_c` of the velocity fields of a compactly supported symplectic
isotopy.** On a connected manifold `M`, let `σ` be a closed two-form and `φ_u`, `u ∈ ℝ`, a smooth
family of diffeomorphisms, with smooth inverses, all preserving `σ` and equal to the identity
outside a compact set `K`. Let `V` be a subspace of `H¹_c(M)` containing the classes of the
compactly supported closed one-forms vanishing outside `K`, and `Y i` vector fields whose
contractions `ι_(Y i) σ` are compactly supported and closed, with classes forming a basis of `V`.
Then there are smooth functions `a i` of time such that at every time `u` the Eulerian velocity
field `X_u` differs from `∑ i, a i u • Y i` by the Hamiltonian vector field of a smooth compactly
supported function: `[ι_(X_u) σ] = ∑ i, a i u [ι_(Y i) σ]` in `H¹_c(M)`. Such a finite-dimensional
`V` is `TauCeti.compactlySupportedDeRhamCohomology.spanSupportedIn I 1 K`
(`TauCeti.compactlySupportedDeRhamCohomology.finiteDimensional_spanSupportedIn`). -/
theorem exists_contDiff_hasCompactSupport_isHamiltonianVectorField_eulerianField_sub_sum
    [PreconnectedSpace M] {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) {φ : ℝ → M ≃ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    (hφσ : ∀ u, mpullback I I (φ u) (σ : RoughForm I M ℝ 2) = σ) {K : Set M} (hK : IsCompact K)
    (hφK : ∀ u, ∀ x ∉ K, φ u x = x) {V : Submodule ℝ (compactlySupportedDeRhamCohomology I M 1)}
    (hV : ∀ α : compactlySupportedClosedForms I M 1, (∀ x ∉ K, α.val.val x = 0) →
      compactlySupportedDeRhamCohomology.mk I 1 α ∈ V)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    {Y : ι → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, σ.interiorₗ (Y i) ∈ compactlySupportedClosedForms I M 1)
    (hYb : ∀ i, compactlySupportedDeRhamCohomology.mk I 1 ⟨_, hY i⟩ = b i) :
    ∃ a : ι → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (a i)) ∧ ∀ u, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      HasCompactSupport f ∧ σ.IsHamiltonianVectorField f
        fun x ↦ eulerianField I φ u x - ∑ i, a i u • Y i x := by
  -- The velocity fields `Z u`, whose contractions `β u = ι_(Z u) σ` are compactly supported and
  -- closed, with classes in `V`.
  have hZ (u : ℝ) : ContMDiff I I.tangent ∞
      (fun x ↦ (⟨x, eulerianField I φ u x⟩ : TangentBundle I M)) :=
    (contMDiff_eulerianField (m := ∞) (n := ∞) (by simp) hφ hφ').comp
      (contMDiff_const.prodMk contMDiff_id)
  let Z (u : ℝ) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := ⟨eulerianField I φ u, hZ u⟩
  let β (u : ℝ) : compactlySupportedClosedForms I M 1 :=
    ⟨_, interiorₗ_mem_compactlySupportedClosedForms_of_eulerianField hσ hφ hφ' hφσ hK hφK u
      (Z := Z u) rfl⟩
  have hβ (u : ℝ) : ((β u : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) =
      RoughForm.interior (eulerianField I φ u) σ.val :=
    SmoothTwoForm.coe_interiorₗ (Z u)
  have hβV (u : ℝ) : compactlySupportedDeRhamCohomology.mk I 1 (β u) ∈ V := hV _ fun x hx ↦ by
    rw [hβ]
    exact interior_eulerianField_apply_eq_zero (hφK · x hx) u
  -- The coordinate functionals of `b`, extended to `H¹_c(M)`, and the coordinates `a i u` of the
  -- classes, smooth in `u`.
  choose g hg using fun i ↦ LinearMap.exists_extend (b.coord i)
  refine ⟨fun i u ↦ g i (compactlySupportedDeRhamCohomology.mk I 1 (β u)),
    fun i ↦ contDiff_apply_mk_of_eq_interior_eulerianField hφ hφ' hK hφK hβ (g i), fun u ↦ ?_⟩
  -- The class of `Z u - ∑ i, a i u • Y i` vanishes in `H¹_c(M)`, so this field is the Hamiltonian
  -- vector field of a compactly supported function.
  set a : ι → ℝ := fun i ↦ g i (compactlySupportedDeRhamCohomology.mk I 1 (β u))
  have ha (i : ι) : a i = b.coord i ⟨_, hβV u⟩ := by
    rw [← hg i, LinearMap.comp_apply, Submodule.subtype_apply]
  have hval : (β u - ∑ i, a i • ⟨_, hY i⟩ : compactlySupportedClosedForms I M 1).val =
      σ.interiorₗ (Z u - ∑ i, a i • Y i) := by
    simp [β, map_sub, map_sum, map_smul]
  have hclass : compactlySupportedDeRhamCohomology.mk I 1
      (β u - ∑ i, a i • ⟨_, hY i⟩ : compactlySupportedClosedForms I M 1) = 0 := by
    -- `rw [map_sub]` does not find the difference behind the local definition `β`, so the
    -- linearity of the class map is instantiated explicitly.
    rw [map_sub (compactlySupportedDeRhamCohomology.mk I 1) (β u),
      map_sum (compactlySupportedDeRhamCohomology.mk I 1), sub_eq_zero]
    refine (congrArg Subtype.val (b.sum_repr ⟨_, hβV u⟩)).symm.trans ?_
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul (compactlySupportedDeRhamCohomology.mk I 1), hYb, ha, Submodule.coe_smul,
      Module.Basis.coord_apply]
  rw [compactlySupportedDeRhamCohomology.mk_eq_zero_iff, hval] at hclass
  obtain ⟨f, hf, hfc, hdf⟩ :=
    exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I hclass
  refine ⟨f, hf, hfc, SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.2 ?_⟩
  rw [hdf, SmoothTwoForm.coe_interiorₗ]
  congr 1
  funext x
  simp [Z, Finset.sum_apply, a]

/-! ### The kernel theorem -/

variable [PreconnectedSpace M]

omit [PreconnectedSpace M] in
/-- **Symplectic fields dual to a basis of the classes supported in a compact set.** For a
symplectic form `σ` and a compact set `K`, there are a finite-dimensional subspace `V` of
`H¹_c(M)` containing the classes of the compactly supported closed one-forms vanishing outside `K`,
and complete symplectic vector fields `Y i`, all vanishing outside one compact set, whose
contractions `ι_(Y i) σ` are compactly supported closed one-forms with classes forming a basis of
`V`. -/
private theorem exists_basis_symplecticVectorFields (σ : closedForms I M 2)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) {K : Set M} (hK : IsCompact K) :
    ∃ V : Submodule ℝ (compactlySupportedDeRhamCohomology I M 1),
      (∀ α : compactlySupportedClosedForms I M 1, (∀ x ∉ K, α.val.val x = 0) →
        compactlySupportedDeRhamCohomology.mk I 1 α ∈ V) ∧
      ∃ (k : ℕ) (b : Module.Basis (Fin k) ℝ V)
      (Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (L : Set M), IsCompact L ∧
      (∀ i, Y i ∈ SmoothTwoForm.symplecticVectorFields σ.val) ∧
      (∀ i, IsCompleteVectorField (Y i)) ∧ (∀ i, ∀ x ∉ L, Y i x = 0) ∧
      ∃ hY : ∀ i, SmoothTwoForm.interiorₗ σ.val (Y i) ∈ compactlySupportedClosedForms I M 1,
        ∀ i, compactlySupportedDeRhamCohomology.mk I 1 ⟨_, hY i⟩ = b i := by
  -- The classes of the forms vanishing outside the compact set `K` span a finite-dimensional
  -- subspace `V`.
  let V := compactlySupportedDeRhamCohomology.spanSupportedIn I 1 K
  have : FiniteDimensional ℝ V :=
    compactlySupportedDeRhamCohomology.finiteDimensional_spanSupportedIn hK
  refine ⟨V, fun α hα ↦ compactlySupportedDeRhamCohomology.mk_mem_spanSupportedIn
    (closure_minimal (Function.support_subset_iff'.2 hα) hK.isClosed), ?_⟩
  -- Compactly supported representatives `α i` of a basis of `V`, and `Y i = (σ♭)⁻¹ α i`, which
  -- vanish outside the compact union `L` of the supports of the `α i`.
  let b := Module.finBasis ℝ V
  choose α hα using fun i ↦ compactlySupportedDeRhamCohomology.mk_surjective I 1
    (b i : compactlySupportedDeRhamCohomology I M 1)
  choose Y hY hYα hYc hYL using fun i ↦ hσ.exists_mem_symplecticVectorFields_interiorₗ_eq (α i)
  refine ⟨_, b, Y, ⋃ i, _root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) (α i).val.val,
    isCompact_iUnion fun i ↦ (mem_compactlySupportedForms _).mp
      ((mem_compactlySupportedClosedForms _).mp (α i).property).1,
    hY, hYc, fun i x hx ↦ hYL i x fun h ↦ hx (mem_iUnion_of_mem i h),
    fun i ↦ (hYα i) ▸ (α i).property, fun i ↦ ?_⟩
  rw [show (⟨_, (hYα i) ▸ (α i).property⟩ : compactlySupportedClosedForms I M 1) = α i from
    Subtype.ext (hYα i), hα i]

/-- **The total times vanish.** Let `φ_t` be a compactly supported diffeotopy preserving `σ` with
zero compactly supported flux, and `ψ_t` the ordered flow of compactly supported symplectic vector
fields `Y i`, with linearly independent classes `[ι_(Y i) σ]` in `H¹_c`, for the times `A i t`. If
the velocity fields of `ψ_t⁻¹ ∘ φ_t` have compactly supported Hamiltonians, then every `A i 1`
vanishes: the compactly supported flux of `ψ_t⁻¹ ∘ φ_t` vanishes, while it is that of `φ`, which is
zero, minus `∑ i, A i 1 [ι_(Y i) σ]`. -/
private theorem apply_one_eq_zero_of_compactFlux_eq_zero (σ : closedForms I M 2)
    {Φ : Diffeotopy I ∞ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦσ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val)
    (h : Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦσ)
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0)
    {k : ℕ} {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ SmoothTwoForm.symplecticVectorFields σ.val)
    (hYc : ∀ i, IsCompleteVectorField (Y i)) {L : Set M} (hL : IsCompact L)
    (hYL : ∀ i, ∀ x ∉ L, Y i x = 0)
    (hYmem : ∀ i, SmoothTwoForm.interiorₗ σ.val (Y i) ∈ compactlySupportedClosedForms I M 1)
    (hli : LinearIndependent ℝ fun i ↦ compactlySupportedDeRhamCohomology.mk I 1 ⟨_, hYmem i⟩)
    (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0)
    (hcorr : ∀ t, ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      SmoothTwoForm.IsHamiltonianVectorField σ.val g
        ((Φ.trans (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hYc
          A hA hA₀).symm).velocity t))
    (i : Fin k) : A i 1 = 0 := by
  have hσc : σ.val.IsClosed := (isClosed_def _).2 ((mem_closedForms _ σ.val).1 σ.property)
  set Ψ := orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hYc A hA hA₀
  have hΨσ := timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer hσc hY hYc A hA hA₀
  have hΨL (t : unitInterval) : EqOn (fun x ↦ Ψ (t, x)) id Lᶜ := fun x hx ↦
    orderedGlobalFlowDiffeotopy_apply_of_forall_eq_zero le_top _ _ _ _ _ _ (fun i ↦ hYL i x hx) t
  have hHσ : ∀ t, (Φ.trans Ψ.symm).timeSlice t ∈ diffeomorphStabilizer σ.val :=
    timeSlice_trans_mem_diffeomorphStabilizer hΦσ (timeSlice_symm_mem_diffeomorphStabilizer hΨσ)
  have hCK := eqOn_id_trans hΦK (eqOn_id_symm hΨL)
  have hker := (Φ.trans Ψ.symm).compactFlux_eq_zero_of_forall_hasCompactSupport (hK.union hL)
    hCK hcorr (final_mem_diffeomorphStabilizer hHσ)
    ((Φ.trans Ψ.symm).fluxForm_mem_compactlySupportedForms σ.val (hK.union hL) hCK)
  rw [Φ.compactFlux_trans Ψ.symm σ (final_mem_diffeomorphStabilizer hΦσ)
      (final_mem_diffeomorphStabilizer (timeSlice_symm_mem_diffeomorphStabilizer hΨσ)) _
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK)
      (Ψ.symm.fluxForm_mem_compactlySupportedForms σ.val hL (eqOn_id_symm hΨL)) _ hK hΦK,
    Ψ.compactFlux_symm σ (final_mem_diffeomorphStabilizer hΨσ) _
      (Ψ.fluxForm_mem_compactlySupportedForms σ.val hL hΨL) _ hL hΨL, h, add_zero,
    neg_eq_zero, compactFlux_orderedGlobalFlowDiffeotopy σ hY hYc hL hYL (α := fun i ↦ ⟨_, hYmem i⟩)
      fun _ ↦ rfl] at hker
  exact Fintype.linearIndependent_iff.1 hli _ hker i

/-- **The correction, with common support.** Let `φ_t` be a compactly supported diffeotopy
preserving `σ` with zero compactly supported flux, whose motion on `[0, 1]` is the restriction of a
smooth family `φ_u`, `u ∈ ℝ`, of diffeomorphisms preserving `σ` and equal to the identity outside
`K`. Correcting `φ_t` by the ordered flow `ψ_t` of fields `Y i = (σ♭)⁻¹ α i`, where the `[α i]`
form a basis of a finite-dimensional subspace of `H¹_c(M)` containing the classes of the forms
vanishing outside `K`, along the integrals `A i t` of the period coordinates of the velocity
fields of `φ`, gives a diffeotopy `ψ_t⁻¹ ∘ φ_t` with a Hamiltonian vanishing outside a compact set
`L ⊇ K`, and `φ_t` is homotopic to it through diffeomorphisms preserving `σ` and fixing `Lᶜ`:
`ψ_t` contracts in that way because every `A i 1` vanishes. -/
private theorem exists_hasHamiltonian_homotopicWith_of_apply_eq
    (σ : closedForms I M 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy I ∞ M} {φ : ℝ → M ≃ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦσ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val)
    (hφΦ : ∀ (s : unitInterval) (y : M), φ s y = Φ (s, y))
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (φ p.1).symm p.2))
    (hφσ : ∀ u, mpullback I I (φ u) (σ.val : RoughForm I M ℝ 2) = σ.val)
    (hφK : ∀ u, ∀ x ∉ K, φ u x = x)
    (h : Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦσ)
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0) :
    ∃ (L : Set M) (Ψ : Diffeotopy I ∞ M) (F : M × unitInterval → ℝ), IsCompact L ∧ K ⊆ L ∧
      Ψ.HasHamiltonian σ.val F ∧ (∀ x ∉ L, ∀ t, F (x, t) = 0) ∧
      HomotopicWith (diffeomorphStabilizer σ.val ⊓ Diffeomorph.fixingSubgroup Lᶜ) Φ Ψ := by
  have hσc : σ.val.IsClosed := (isClosed_def _).2 ((mem_closedForms _ σ.val).1 σ.property)
  -- Symplectic fields `Y i` dual to a basis of a finite-dimensional subspace `V` of `H¹_c(M)`
  -- containing the classes of the forms vanishing outside `K`, the period coordinates `a i` of the
  -- velocity fields of `φ` in that basis, and their integrals `A i`.
  obtain ⟨V, hV, k, b, Y, L₀, hL₀, hY, hYc, hYL₀, hYmem, hYb⟩ :=
    exists_basis_symplecticVectorFields σ hσ hK
  obtain ⟨a, ha, hHam⟩ :=
    exists_contDiff_hasCompactSupport_isHamiltonianVectorField_eulerianField_sub_sum hσc hφ hφ' hφσ
      hK hφK hV b hYmem hYb
  let A (i : Fin k) (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, a i v
  have hderiv (i : Fin k) : deriv (A i) = a i := funext ((ha i).continuous.deriv_integral _ 0)
  have hA (i : Fin k) : ContDiff ℝ ∞ (A i) :=
    ((ha i).contDiff_add_one_integral 0).of_le (by simp)
  have hA₀ (i : Fin k) : A i 0 = 0 := intervalIntegral.integral_same
  -- The corrected isotopy `ψ_t⁻¹ ∘ φ_t`, for the ordered flow `ψ` of the `Y i` along the `A i`, has
  -- compactly supported Hamiltonians at every time.
  set Ψ := orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hYc A hA hA₀
  have hΨσ := timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer hσc hY hYc A hA hA₀
  have hCK := eqOn_id_trans hΦK (eqOn_id_symm fun t x hx ↦
    orderedGlobalFlowDiffeotopy_apply_of_forall_eq_zero le_top (fun i ↦ Y i)
      (fun i ↦ (Y i).contMDiff) hYc A hA hA₀ (fun i ↦ hYL₀ i x hx) t)
  have hcorr (t : unitInterval) : ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      SmoothTwoForm.IsHamiltonianVectorField σ.val g ((Φ.trans Ψ.symm).velocity t) := by
    obtain ⟨f, hf, hfc, hfX⟩ := hHam t
    have hvel (x : M) : Φ.velocity t x = eulerianField I φ t x :=
      Φ.velocity_eq_eulerianField (by simp) hφΦ
        ((hφ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp))
    exact exists_hasCompactSupport_isHamiltonianVectorField_velocity_trans_symm hσc hY hYc hL₀
      hYL₀ A hA hA₀ Φ t hf hfc (by simpa only [hvel, hderiv] using hfX)
  obtain ⟨F, L', hF, hL', hFL'⟩ :=
    (Φ.trans Ψ.symm).exists_hasHamiltonian_of_forall_hasCompactSupport (hK.union hL₀) hCK hcorr
  -- Every total time `A i 1` vanishes, so `ψ_t` contracts through diffeomorphisms preserving `σ`
  -- and fixing `Lᶜ` for `L = K ∪ L₀ ∪ L'`, and `φ_t = ψ_t ∘ (ψ_t⁻¹ ∘ φ_t)` is homotopic to
  -- `ψ_t⁻¹ ∘ φ_t` in the same way.
  have hA₁ := apply_one_eq_zero_of_compactFlux_eq_zero σ hK hΦK hΦσ h hY hYc hL₀ hYL₀ hYmem
    (by
      -- In `H¹_c(M)`, the basis vectors of `V` are the classes of the `ι_(Y i) σ`.
      have hb : ⇑V.subtype ∘ ⇑b = fun i ↦ compactlySupportedDeRhamCohomology.mk I 1 ⟨_, hYmem i⟩ :=
        funext fun i ↦ by rw [Function.comp_apply, Submodule.subtype_apply, hYb]
      exact hb ▸ b.linearIndependent.map' V.subtype V.ker_subtype) A hA hA₀ hcorr
  have hΨrefl := homotopicWith_inf_fixingSubgroup_orderedGlobalFlowDiffeotopy_refl hσc hY hYc A hA
    hA₀ hA₁ (s := (K ∪ L₀ ∪ L')ᶜ) fun x hx i ↦ hYL₀ i x fun h ↦ hx (.inl (.inr h))
  refine ⟨K ∪ L₀ ∪ L', _, F, (hK.union hL₀).union hL', subset_union_left.trans subset_union_left,
    hF, fun x hx t ↦ hFL' x (fun h ↦ hx (.inr h)) t,
    hΨrefl.homotopicWith_trans_symm (mem_sliceSubgroup_inf.2 ⟨mem_sliceSubgroup.2
      (timeSlice_trans_mem_diffeomorphStabilizer hΦσ
        (timeSlice_symm_mem_diffeomorphStabilizer hΨσ)),
      mem_sliceSubgroup_fixingSubgroup_iff.2 fun t ↦
        (hCK t).mono (compl_subset_compl.2 subset_union_left)⟩)⟩

/-- **Compactly supported symplectic isotopies with zero compactly supported flux are homotopic with
common support to compactly supported Hamiltonian isotopies.** Let `M` be a connected boundaryless
finite-dimensional manifold and `σ` a symplectic form on `M`. If a diffeotopy `φ_t` preserving `σ`
at every time and equal to the identity outside a compact set has zero compactly supported flux,
then there are a compact set `L` and a diffeotopy `ψ_t` with a Hamiltonian, read along the motion,
vanishing outside `L` at every time, such that `φ_t` is homotopic to `ψ_t` relative to both time
ends through diffeomorphisms preserving `σ` and equal to the identity outside `L`. -/
theorem Diffeotopy.exists_hasHamiltonian_homotopicWith_of_compactFlux_eq_zero
    (σ : closedForms I M 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy I ∞ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val)
    (h : Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦ)
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0) :
    ∃ (L : Set M) (Ψ : Diffeotopy I ∞ M) (F : M × unitInterval → ℝ), IsCompact L ∧
      Ψ.HasHamiltonian σ.val F ∧ (∀ x ∉ L, ∀ t, F (x, t) = 0) ∧
      HomotopicWith (diffeomorphStabilizer σ.val ⊓ Diffeomorph.fixingSubgroup Lᶜ) Φ Ψ := by
  -- Read the motion at all real times as a smooth family `φ_u` of time slices of `Φ`, by a
  -- reparametrization `Φ.reparam ρ` fixing both ends; `compactFlux_reparam` keeps the flux.
  obtain ⟨Φ', φ, hrep, ⟨ρ, hρ₀, hρ₁, rfl⟩, hΦ'σ, hΦ'K, hφΦ', hφK, hφ, hφ', hφσ⟩ :=
    exists_homotopicWith_inf_fixingSubgroup_apply_eq hΦK hΦ
  obtain ⟨L, Ψ, F, hL, hKL, hF, hFL, hhom⟩ :=
    exists_hasHamiltonian_homotopicWith_of_apply_eq σ hσ hK hΦ'K hΦ'σ hφΦ' hφ hφ' hφσ hφK
      ((Φ.compactFlux_reparam σ hρ₀ hρ₁ (final_mem_diffeomorphStabilizer hΦ) _
        (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) _ hK hΦK).trans h)
  exact ⟨L, Ψ, F, hL, hF, hFL, (hrep L hKL).symm.trans hhom le_rfl⟩

/-- **The path-kernel theorem for the compactly supported flux.** Let `M` be a connected
boundaryless finite-dimensional manifold and `σ` a symplectic form on `M`. A diffeotopy `φ_t`
preserving `σ` at every time and equal to the identity outside a compact set has zero compactly
supported flux exactly when, for some compact set `L`, it is homotopic relative to both time ends,
through diffeomorphisms preserving `σ` and equal to the identity outside `L`, to a diffeotopy with a
Hamiltonian, read along the motion, vanishing outside `L` at every time. -/
theorem Diffeotopy.compactFlux_eq_zero_iff_exists_hasHamiltonian_homotopicWith
    (σ : closedForms I M 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy I ∞ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val) :
    Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦ)
        (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0 ↔
      ∃ (L : Set M) (Ψ : Diffeotopy I ∞ M) (F : M × unitInterval → ℝ), IsCompact L ∧
        Ψ.HasHamiltonian σ.val F ∧ (∀ x ∉ L, ∀ t, F (x, t) = 0) ∧
        HomotopicWith (diffeomorphStabilizer σ.val ⊓ Diffeomorph.fixingSubgroup Lᶜ) Φ Ψ :=
  ⟨Φ.exists_hasHamiltonian_homotopicWith_of_compactFlux_eq_zero σ hσ hK hΦK hΦ,
    fun ⟨_, _, _, hL, hF, hFL, hhom⟩ ↦ compactFlux_eq_zero_of_homotopicWith_hasHamiltonian hL hF hFL
      (hhom.mono inf_le_right) _ _⟩

/-- **Compactly supported symplectic isotopies with zero compactly supported flux end in `Ham_c`.**
Let `M` be a connected boundaryless finite-dimensional manifold and `σ` a symplectic form on `M`. If
a diffeotopy `φ_t` preserving `σ` at every time and equal to the identity outside a compact set has
zero compactly supported flux, then `φ₁` lies in `Ham_c(M, σ)`. -/
theorem Diffeotopy.final_mem_compactHamiltonianGroup_of_compactFlux_eq_zero
    (σ : closedForms I M 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy I ∞ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val)
    (h : Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦ)
      (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) = 0) :
    Φ.final ∈ compactHamiltonianGroup σ.val := by
  obtain ⟨L, Ψ, F, hL, hF, hFL, hhom⟩ :=
    Φ.exists_hasHamiltonian_homotopicWith_of_compactFlux_eq_zero σ hσ hK hΦK hΦ h
  exact hhom.final_mem_compactHamiltonianGroup hL hF hFL

/-- **The kernel of the compactly supported endpoint flux.** Let `M` be a connected boundaryless
finite-dimensional manifold and `σ` a symplectic form on `M`. An element of `Symp_(c,0)(M, σ)` has
trivial compactly supported endpoint flux exactly when it lies in `Ham_c(M, σ)`. -/
theorem ker_compactEndpointFlux (σ : closedForms I M 2)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    (compactEndpointFlux σ).ker =
      (compactHamiltonianGroup σ.val).subgroupOf (compactIsotopyStabilizer σ.val) := by
  refine le_antisymm (fun φ hφ ↦ ?_)
    (compactHamiltonianGroup_subgroupOf_le_ker_compactEndpointFlux σ)
  obtain ⟨Φ, K, hK, hΦK, hΦ, hfin, h0⟩ := mem_ker_compactEndpointFlux_iff.1 hφ
  exact Subgroup.mem_subgroupOf.2
    (hfin ▸ Diffeotopy.final_mem_compactHamiltonianGroup_of_compactFlux_eq_zero σ hσ hK hΦK hΦ h0)

/-- **The compactly supported flux exact sequence.** Let `M` be a connected boundaryless
finite-dimensional manifold and `σ` a symplectic form on `M`. The compactly supported endpoint flux
identifies `Symp_(c,0)(M, σ) ⧸ Ham_c(M, σ)` with `H¹_c(M) / Γ_(σ,c)`. This is the exact sequence `1
→ Ham_c(M, σ) → Symp_(c,0)(M, σ) → H¹_c(M) / Γ_(σ,c) → 0`, read through the first isomorphism
theorem. The isomorphism sends the class of `φ` to its compactly supported endpoint flux
(`TauCeti.quotientCompactHamiltonianGroupEquiv_mk`). -/
def quotientCompactHamiltonianGroupEquiv (σ : closedForms I M 2)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    compactIsotopyStabilizer σ.val ⧸
        (compactHamiltonianGroup σ.val).subgroupOf (compactIsotopyStabilizer σ.val) ≃*
      Multiplicative (compactlySupportedDeRhamCohomology I M 1 ⧸ compactFluxGroup σ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_compactEndpointFlux σ hσ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (compactEndpointFlux_surjective hσ))

/-- The isomorphism `Symp_(c,0) ⧸ Ham_c ≃* H¹_c / Γ_(σ,c)` sends the class of `φ` to its compactly
supported endpoint flux. -/
@[simp]
theorem quotientCompactHamiltonianGroupEquiv_mk (σ : closedForms I M 2)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) (φ : compactIsotopyStabilizer σ.val) :
    quotientCompactHamiltonianGroupEquiv σ hσ φ = compactEndpointFlux σ φ := by
  simp only [quotientCompactHamiltonianGroupEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk _ _

/-- **Compactly supported Hamiltonian isotopies, by the flux group.** Let `M` be a connected
boundaryless finite-dimensional manifold and `σ` a symplectic form on `M`. A diffeotopy preserving
`σ` at every time and equal to the identity outside a compact set ends in `Ham_c(M, σ)` exactly when
its compactly supported flux lies in the compactly supported flux group `Γ_(σ,c)`. -/
theorem Diffeotopy.final_mem_compactHamiltonianGroup_iff_compactFlux_mem_compactFluxGroup
    (σ : closedForms I M 2) (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {Φ : Diffeotopy I ∞ M} {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ.val) :
    Φ.final ∈ compactHamiltonianGroup σ.val ↔
      Φ.compactFlux σ (final_mem_diffeomorphStabilizer hΦ)
        (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK) ∈ compactFluxGroup σ := by
  have h := SetLike.ext_iff.1 (ker_compactEndpointFlux σ hσ)
    ⟨Φ.final, final_mem_compactIsotopyStabilizer hK hΦK hΦ⟩
  rw [MonoidHom.mem_ker, compactEndpointFlux_apply _ hK hΦK hΦ rfl
    (Φ.fluxForm_mem_compactlySupportedForms σ.val hK hΦK), ofAdd_eq_one,
    QuotientAddGroup.eq_zero_iff, Subgroup.mem_subgroupOf] at h
  exact h.symm

end TauCeti
