/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Endpoint
import TauCeti.Geometry.Symplectic.Hamiltonian.Complete

/-!
# The compactly supported Hamiltonian group

Let `σ` be a two-form on a manifold `M`, for instance a symplectic form on a noncompact manifold.
The **compactly supported Hamiltonian group** `Ham_c(M, σ)`
(`TauCeti.SmoothForm.compactHamiltonianGroup σ`) consists of the final diffeomorphisms `φ₁` of
the diffeotopies `φ_t` such that

* every `φ_t` preserves `σ`, and all of them are the identity outside one common compact set, and
* `φ_t` has a Hamiltonian `F` (`TauCeti.Diffeotopy.HasHamiltonian`), read along the motion, which
  vanishes outside one common compact set at every time.

For a symplectic form these are the time-one maps of the time-dependent Hamiltonian flows with a
common compact support. In particular the time-one map of the flow of a time-dependent
Hamiltonian vector field `X_t` of a Hamiltonian `K_t`, both vanishing outside one compact set,
lies in `Ham_c(M, σ)`
(`TauCeti.SmoothForm.final_timeDependentFlowDiffeotopy_mem_compactHamiltonianGroup`).

Hamiltonians compose as `G(φ_t x, t) + F(x, t)` and invert as `-F(φ_t⁻¹ x, t)`
(`TauCeti.Diffeotopy.HasHamiltonian.trans`, `TauCeti.Diffeotopy.HasHamiltonian.symm`). When the
diffeotopies are the identity outside a compact set, both formulas vanish outside a compact set
again, so `Ham_c(M, σ)` is a subgroup. It sits in the compactly supported isotopy stabilizer
`Symp_(c,0)(M, σ)` (`TauCeti.SmoothForm.compactHamiltonianGroup_le_compactIsotopyStabilizer`) and
in the Hamiltonian group `Ham(M, σ)`
(`TauCeti.SmoothForm.compactHamiltonianGroup_le_hamiltonianGroup`), and it is normalized by the
diffeomorphisms preserving `σ` (`TauCeti.SmoothForm.mul_mul_inv_mem_compactHamiltonianGroup`).

For a closed form on a Hausdorff manifold, a compactly supported Hamiltonian makes the flux form
exact with a compactly supported primitive, so `Ham_c(M, σ)` lies in the kernel of the compactly
supported endpoint flux `Symp_(c,0)(M, σ) → H¹_c(M) / Γ_(σ,c)`
(`TauCeti.compactHamiltonianGroup_subgroupOf_le_ker_compactEndpointFlux`). This is the left half
of the exact sequence

`1 → Ham_c(M, σ) → Symp_(c,0)(M, σ) → H¹_c(M) / Γ_(σ,c) → 0`,

whose surjectivity, for a symplectic form `σ`, is `TauCeti.compactEndpointFlux_surjective`. The
reverse inclusion, that a compactly supported symplectic isotopy with zero compactly supported
flux is homotopic with common support to a compactly supported Hamiltonian isotopy, is not proved
here. When `H¹_c(M) = 0` both groups agree
(`TauCeti.compactHamiltonianGroup_eq_compactIsotopyStabilizer`, from the path statement
`TauCeti.Diffeotopy.exists_hasHamiltonian_homotopicWith`, in
`TauCeti.Geometry.Symplectic.Flux.CompactSupport.Kernel`). On every connected manifold with a
symplectic form the path statement holds
(`TauCeti.Diffeotopy.compactFlux_eq_zero_iff_exists_hasHamiltonian_homotopicWith`), so `Ham_c` is
the whole kernel (`TauCeti.ker_compactEndpointFlux`, both in
`TauCeti.Geometry.Symplectic.Flux.CompactSupport.Kernel.Symplectic`).

Vanishing of the ordinary flux is a weaker condition: on the cylinder, a compactly supported shear
along `g` with `∫ g ≠ 0` has zero ordinary flux but does not lie in `Ham_c`
(`TauCeti.Geometry.Symplectic.Flux.Cylinder`).

## Main definitions

* `TauCeti.SmoothForm.compactHamiltonianGroup σ`: the group `Ham_c(M, σ)`.

## Main results

* `TauCeti.SmoothForm.compactHamiltonianGroup_le_compactIsotopyStabilizer`,
  `TauCeti.SmoothForm.compactHamiltonianGroup_le_hamiltonianGroup`:
  `Ham_c(M, σ) ≤ Symp_(c,0)(M, σ)` and `Ham_c(M, σ) ≤ Ham(M, σ)`.
* `TauCeti.SmoothForm.compactHamiltonianGroup_le_diffeomorphStabilizer`,
  `TauCeti.SmoothForm.mpullback_comp_of_mem_compactHamiltonianGroup`: elements of `Ham_c(M, σ)`
  preserve `σ`, and so does their composite with a smooth map preserving `σ`.
* `TauCeti.Diffeotopy.HomotopicWith.final_mem_compactHamiltonianGroup`: a diffeotopy homotopic,
  with a common compact support, to a compactly supported Hamiltonian diffeotopy ends in
  `Ham_c(M, σ)`.
* `TauCeti.SmoothForm.mul_mul_inv_mem_compactHamiltonianGroup`: `Ham_c(M, σ)` is normalized by the
  diffeomorphisms preserving `σ`, so it is a normal subgroup of `Symp_(c,0)(M, σ)` and of the
  stabilizer of `σ`.
* `TauCeti.SmoothForm.final_timeDependentFlowDiffeotopy_mem_compactHamiltonianGroup`: time-one
  maps of compactly supported time-dependent Hamiltonian flows lie in `Ham_c(M, σ)`.
* `TauCeti.SmoothForm.final_globalFlowDiffeotopy_mem_compactHamiltonianGroup`: the flows of the
  Hamiltonian vector fields of compactly supported functions lie in `Ham_c(M, σ)`.
* `TauCeti.compactHamiltonianGroup_subgroupOf_le_ker_compactEndpointFlux`: `Ham_c(M, σ)` lies in
  the kernel of the compactly supported endpoint flux.
* `TauCeti.Diffeotopy.compactFlux_eq_zero_of_final_mem_compactHamiltonianGroup`: for an exact
  form `σ`, a compactly supported diffeotopy preserving `σ` and ending in `Ham_c(M, σ)` has zero
  compactly supported flux.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 4 (the compactly supported Hamiltonian group as the kernel of the flux homomorphism).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

namespace Diffeotopy

omit [IsManifold J ∞ M]

variable {Φ : Diffeotopy J ∞ M} {F G : M × unitInterval → ℝ} {K L L' : Set M}

/-- The Hamiltonian `G(φ_t x, t) + F(x, t)` of a pointwise composite vanishes outside `L ∪ K ∪ L'`
when `F` vanishes outside `L`, `G` vanishes outside `L'` and every `φ_t` is the identity outside
`K`. -/
private theorem trans_hamiltonian_eq_zero (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hFL : ∀ x ∉ L, ∀ t, F (x, t) = 0) (hGL : ∀ x ∉ L', ∀ t, G (x, t) = 0) :
    ∀ x ∉ L ∪ K ∪ L', ∀ t, G (Φ.cylinderMap (x, t), t) + F (x, t) = 0 := by
  intro x hx t
  simp only [mem_union, not_or] at hx
  rw [cylinderMap_apply, hΦK t hx.1.2, id_eq, hGL x hx.2, hFL x hx.1.1, add_zero]

/-- The Hamiltonian `-F(φ_t⁻¹ x, t)` of a pointwise inverse vanishes outside `K ∪ L` when `F`
vanishes outside `L` and every `φ_t` is the identity outside `K`. -/
private theorem symm_hamiltonian_eq_zero (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hFL : ∀ x ∉ L, ∀ t, F (x, t) = 0) :
    ∀ x ∉ K ∪ L, ∀ t, -F (Φ.symm.cylinderMap (x, t), t) = 0 := by
  intro x hx t
  simp only [mem_union, not_or] at hx
  rw [cylinderMap_apply, eqOn_id_symm hΦK t hx.1, id_eq, hFL x hx.2, neg_zero]

end Diffeotopy

namespace SmoothForm

variable {σ : SmoothForm J M ℝ 2}

/-! ### The compactly supported Hamiltonian group -/

variable (σ) in
/-- The **compactly supported Hamiltonian group** `Ham_c(M, σ)` of a two-form `σ`: the final
diffeomorphisms `φ₁` of the diffeotopies `φ_t` which preserve `σ` and are the identity outside one
common compact set at every time, and which have a Hamiltonian `F`
(`TauCeti.Diffeotopy.HasHamiltonian`), read along the motion, vanishing outside one common compact
set at every time. For a symplectic form these are the time-one maps of the time-dependent
Hamiltonian flows with a common compact support. -/
def compactHamiltonianGroup : Subgroup (M ≃ₘ⟮J, J⟯ M) where
  carrier := {φ | ∃ Φ : Diffeotopy J ∞ M,
    (∃ K, IsCompact K ∧ ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) ∧
      (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧
      (∃ F L, Φ.HasHamiltonian σ F ∧ IsCompact L ∧ ∀ x ∉ L, ∀ t, F (x, t) = 0) ∧ Φ.final = φ}
  one_mem' := ⟨Diffeotopy.refl J ∞ M, ⟨∅, isCompact_empty, fun _ _ _ ↦ by simp⟩,
    timeSlice_refl_mem_diffeomorphStabilizer,
    ⟨0, ∅, Diffeotopy.hasHamiltonian_refl, isCompact_empty, fun _ _ _ ↦ rfl⟩,
    Diffeotopy.final_refl⟩
  mul_mem' := by
    rintro _ _ ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, ⟨F, L, hF, hL, hFL⟩, rfl⟩
      ⟨Ψ, ⟨K', hK', hΨK⟩, hΨ, ⟨G, L', hG, hL', hGL⟩, rfl⟩
    exact ⟨Ψ.trans Φ, ⟨K' ∪ K, hK'.union hK, Diffeotopy.eqOn_id_trans hΨK hΦK⟩,
      timeSlice_trans_mem_diffeomorphStabilizer hΨ hΦ,
      ⟨_, L' ∪ K' ∪ L, hG.trans hF hΦ, (hL'.union hK').union hL,
        Diffeotopy.trans_hamiltonian_eq_zero hΨK hGL hFL⟩,
      by rw [Diffeotopy.final_trans, Diffeomorph.mul_def]⟩
  inv_mem' := by
    rintro _ ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, ⟨F, L, hF, hL, hFL⟩, rfl⟩
    exact ⟨Φ.symm, ⟨K, hK, Diffeotopy.eqOn_id_symm hΦK⟩,
      timeSlice_symm_mem_diffeomorphStabilizer hΦ,
      ⟨_, K ∪ L, hF.symm hΦ, hK.union hL, Diffeotopy.symm_hamiltonian_eq_zero hΦK hFL⟩,
      by rw [Diffeotopy.final_symm, Diffeomorph.inv_def]⟩

/-- A diffeomorphism lies in the compactly supported Hamiltonian group of `σ` exactly when it is
the final diffeomorphism of a diffeotopy preserving `σ`, the identity outside a compact set, with
a Hamiltonian vanishing outside a compact set. -/
theorem mem_compactHamiltonianGroup {φ : M ≃ₘ⟮J, J⟯ M} :
    φ ∈ compactHamiltonianGroup σ ↔
      ∃ Φ : Diffeotopy J ∞ M, (∃ K, IsCompact K ∧ ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) ∧
        (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧
        (∃ F L, Φ.HasHamiltonian σ F ∧ IsCompact L ∧ ∀ x ∉ L, ∀ t, F (x, t) = 0) ∧
          Φ.final = φ :=
  Iff.rfl

/-- The final diffeomorphism of a diffeotopy preserving `σ`, the identity outside a compact set,
with a Hamiltonian vanishing outside a compact set, lies in the compactly supported Hamiltonian
group. -/
theorem final_mem_compactHamiltonianGroup {Φ : Diffeotopy J ∞ M} {K L : Set M}
    {F : M × unitInterval → ℝ} (hK : IsCompact K) (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) (hF : Φ.HasHamiltonian σ F)
    (hL : IsCompact L) (hFL : ∀ x ∉ L, ∀ t, F (x, t) = 0) :
    Φ.final ∈ compactHamiltonianGroup σ :=
  ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, ⟨F, L, hF, hL, hFL⟩, rfl⟩

/-- **Diffeotopies homotopic with a common compact support to compactly supported Hamiltonian
diffeotopies end in `Ham_c(M, σ)`.** If `Φ` is homotopic relative to both time ends, through
diffeomorphisms preserving `σ` and equal to the identity outside a compact set `L`, to a diffeotopy
`Ψ` with a Hamiltonian, read along the motion, vanishing outside `L` at every time, then the final
diffeomorphism of `Φ` lies in `Ham_c(M, σ)`. -/
theorem _root_.TauCeti.Diffeotopy.HomotopicWith.final_mem_compactHamiltonianGroup
    {Φ Ψ : Diffeotopy J ∞ M} {L : Set M} {F : M × unitInterval → ℝ} (hL : IsCompact L)
    (h : Diffeotopy.HomotopicWith (diffeomorphStabilizer σ ⊓ Diffeomorph.fixingSubgroup Lᶜ) Φ Ψ)
    (hF : Ψ.HasHamiltonian σ F) (hFL : ∀ x ∉ L, ∀ t, F (x, t) = 0) :
    Φ.final ∈ compactHamiltonianGroup σ := by
  -- The maps of `Ψ`, the right end of the homotopy, preserve `σ` and are the identity outside `L`.
  obtain ⟨hΨσ, hΨL⟩ := Diffeotopy.mem_sliceSubgroup_inf.1 h.mem_sliceSubgroup_right
  rw [h.final_eq]
  exact SmoothForm.final_mem_compactHamiltonianGroup hL
    (Diffeotopy.mem_sliceSubgroup_fixingSubgroup_iff.1 hΨL) (Diffeotopy.mem_sliceSubgroup.1 hΨσ)
    hF hL hFL

/-- Compactly supported Hamiltonian diffeomorphisms are endpoints of compactly supported
`σ`-preserving isotopies: `Ham_c(M, σ) ≤ Symp_(c,0)(M, σ)`. -/
theorem compactHamiltonianGroup_le_compactIsotopyStabilizer :
    compactHamiltonianGroup σ ≤ compactIsotopyStabilizer σ := by
  rintro _ ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, -, rfl⟩
  exact final_mem_compactIsotopyStabilizer hK hΦK hΦ

/-- Compactly supported Hamiltonian diffeomorphisms preserve `σ`: `Ham_c(M, σ)` lies in the
stabilizer of `σ`. -/
theorem compactHamiltonianGroup_le_diffeomorphStabilizer :
    compactHamiltonianGroup σ ≤ diffeomorphStabilizer σ :=
  compactHamiltonianGroup_le_compactIsotopyStabilizer.trans
    (compactIsotopyStabilizer_le_isotopyStabilizer.trans isotopyStabilizer_le_diffeomorphStabilizer)

/-- A smooth map `g` preserving `σ`, composed with an element `Φ` of `Ham_c(M, σ)`, preserves `σ`:
`(g ∘ Φ)^* σ = Φ^* (g^* σ) = σ`. -/
theorem mpullback_comp_of_mem_compactHamiltonianGroup {g : M → M} (hg : ContMDiff J J ∞ g)
    (hgσ : mpullback g hg σ = σ) {Φ : M ≃ₘ⟮J, J⟯ M} (hΦ : Φ ∈ compactHamiltonianGroup σ) :
    mpullback (g ∘ Φ) (hg.comp Φ.contMDiff) σ = σ := by
  rw [mpullback_comp Φ g Φ.contMDiff hg, LinearMap.comp_apply, hgσ,
    mem_diffeomorphStabilizer.1 (compactHamiltonianGroup_le_diffeomorphStabilizer hΦ)]

/-- Compactly supported Hamiltonian diffeomorphisms are Hamiltonian:
`Ham_c(M, σ) ≤ Ham(M, σ)`. -/
theorem compactHamiltonianGroup_le_hamiltonianGroup :
    compactHamiltonianGroup σ ≤ hamiltonianGroup σ := by
  rintro _ ⟨Φ, -, hΦ, ⟨F, -, hF, -⟩, rfl⟩
  exact final_mem_hamiltonianGroup (Diffeotopy.isHamiltonian_iff.2 ⟨hΦ, F, hF⟩)

/-- Conjugating a compactly supported Hamiltonian diffeomorphism by a diffeomorphism `f`
preserving `σ` gives a compactly supported Hamiltonian diffeomorphism: the conjugate isotopy
`f ∘ φ_t ∘ f⁻¹` is the identity outside the image under `f` of the support of `φ_t`, and has the
Hamiltonian `F(f⁻¹ x, t)`. -/
theorem mul_mul_inv_mem_compactHamiltonianGroup {f φ : M ≃ₘ⟮J, J⟯ M}
    (hf : f ∈ diffeomorphStabilizer σ) (hφ : φ ∈ compactHamiltonianGroup σ) :
    f * φ * f⁻¹ ∈ compactHamiltonianGroup σ := by
  obtain ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, ⟨F, L, hF, hL, hFL⟩, rfl⟩ := hφ
  refine ⟨Φ.transDiffeomorph f, ⟨f '' K, hK.image f.continuous,
      Diffeotopy.eqOn_id_transDiffeomorph f hΦK⟩,
    timeSlice_transDiffeomorph_mem_diffeomorphStabilizer hf hΦ,
    ⟨fun p ↦ F (f.symm p.1, p.2), f '' L, ?_, hL.image f.continuous, fun x hx t ↦ ?_⟩,
    Diffeotopy.final_transDiffeomorph_eq_mul_mul_inv Φ f⟩
  · refine Diffeotopy.HasHamiltonian.transDiffeomorph (F := F) f ?_
    rwa [mem_diffeomorphStabilizer.1 hf]
  · exact hFL _ (fun h ↦ hx ⟨_, h, f.apply_symm_apply x⟩) t

/-- The compactly supported Hamiltonian group of `σ` is a normal subgroup of the group of
diffeomorphisms preserving `σ`. -/
instance normal_compactHamiltonianGroup_subgroupOf_diffeomorphStabilizer :
    ((compactHamiltonianGroup σ).subgroupOf (diffeomorphStabilizer σ)).Normal :=
  (Subgroup.normal_subgroupOf_iff compactHamiltonianGroup_le_diffeomorphStabilizer).2
    fun _ _ hφ hf ↦ mul_mul_inv_mem_compactHamiltonianGroup hf hφ

/-- The compactly supported Hamiltonian group of `σ` is a normal subgroup of the compactly
supported isotopy stabilizer `Symp_(c,0)(M, σ)`. -/
instance normal_compactHamiltonianGroup_subgroupOf_compactIsotopyStabilizer :
    ((compactHamiltonianGroup σ).subgroupOf (compactIsotopyStabilizer σ)).Normal :=
  (Subgroup.normal_subgroupOf_iff compactHamiltonianGroup_le_compactIsotopyStabilizer).2
    fun _ _ hφ hf ↦ mul_mul_inv_mem_compactHamiltonianGroup
      (compactIsotopyStabilizer_le_isotopyStabilizer.trans
        isotopyStabilizer_le_diffeomorphStabilizer hf) hφ

/-! ### Time-dependent Hamiltonian flows with compact support -/

section TimeDependent

variable [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space M] {σ : SmoothTwoForm J M}
  {X : ℝ → (x : M) → TangentSpace J x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent ∞
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle J M)))
  (hc : IsCompleteVectorField (timeDependentSuspensionField X)) {K : M × unitInterval → ℝ}

/-- **Compactly supported time-dependent Hamiltonian flows are in `Ham_c`.** Let `σ` be closed,
and let `X_t` be a time-dependent Hamiltonian vector field of a smooth `K_t = K (·, t)`,
`ι_{X_t} σ = dK_t` for `t ∈ [0, 1]`. If `X` and `K` vanish outside one compact set `L`, then the
time-one map of the flow of `X` lies in the compactly supported Hamiltonian group of `σ`. -/
theorem final_timeDependentFlowDiffeotopy_mem_compactHamiltonianGroup (hσ : σ.IsClosed)
    (hK : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ K)
    (hXK : ∀ t : unitInterval, σ.IsHamiltonianVectorField (fun y ↦ K (y, t)) (X t))
    {L : Set M} (hL : IsCompact L) (hXL : ∀ u, ∀ x ∉ L, X u x = 0)
    (hKL : ∀ x ∉ L, ∀ t, K (x, t) = 0) :
    (timeDependentFlowDiffeotopy le_top hX hc).final ∈ compactHamiltonianGroup σ := by
  -- The flow fixes every point outside `L`, where the field vanishes at all times.
  have hΦL : ∀ t, EqOn (fun x ↦ timeDependentFlowDiffeotopy le_top hX hc (t, x)) id Lᶜ :=
    fun t x hx ↦ timeDependentFlowDiffeotopy_apply_of_forall_eq_zero le_top hX hc
      (fun u ↦ hXL u x hx) t
  refine final_mem_compactHamiltonianGroup hL hΦL
    (Diffeotopy.isHamiltonian_iff.1
      (Diffeotopy.isHamiltonian_timeDependentFlowDiffeotopy hX hc hσ hK hXK)).1
    (Diffeotopy.hasHamiltonian_timeDependentFlowDiffeotopy hX hc hK hXK) hL fun x hx t ↦ ?_
  rw [Diffeotopy.cylinderMap_apply, hΦL t hx, id_eq, hKL x hx]

end TimeDependent

/-! ### Autonomous Hamiltonian flows with compact support -/

section Autonomous

variable [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space M] {σ : SmoothTwoForm J M}
  {X : Cₛ^∞⟮J; E, TangentSpace J (M := M)⟯} {f : M → ℝ}

/-- **Compactly supported autonomous Hamiltonian flows are in `Ham_c`.** Let `σ` be closed and
nondegenerate, and let `X` be a smooth Hamiltonian vector field of a smooth compactly supported
function `f`, `ι_X σ = df`. Then running the flow of `X` for any duration `a` gives an element of
the compactly supported Hamiltonian group of `σ`: the flow fixes every point outside the support
of `f`, where `X` vanishes, and `(x, t) ↦ a f(x)` is a Hamiltonian of it vanishing there too. -/
theorem final_globalFlowDiffeotopy_mem_compactHamiltonianGroup (hσ : σ.IsClosed)
    (hnd : σ.IsNondegenerate) (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hX : σ.IsHamiltonianVectorField f X) (hc : IsCompleteVectorField X) (a : ℝ) :
    (globalFlowDiffeotopy le_top X.contMDiff hc a).final ∈ compactHamiltonianGroup σ := by
  refine final_mem_compactHamiltonianGroup hfc
    (fun t y hy ↦ globalFlowDiffeotopy_apply_of_eq_zero le_top X.contMDiff hc a
      (hX.apply_eq_zero_of_notMem_tsupport hnd hy) t)
    (Diffeotopy.isHamiltonian_iff.1
      (Diffeotopy.isHamiltonian_globalFlowDiffeotopy hσ hf hX hc a)).1
    (Diffeotopy.hasHamiltonian_globalFlowDiffeotopy hf hX hc a) hfc fun x hx t ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

end Autonomous

end SmoothForm

/-! ### The compactly supported endpoint flux -/

/-- **Compactly supported Hamiltonian diffeomorphisms have trivial compactly supported endpoint
flux.** For a closed two-form `σ` on a Hausdorff manifold, `Ham_c(M, σ)` lies in the kernel of the
compactly supported endpoint flux `Symp_(c,0)(M, σ) → H¹_c(M) / Γ_(σ,c)`. -/
theorem compactHamiltonianGroup_subgroupOf_le_ker_compactEndpointFlux [T2Space M]
    (σ : closedForms J M 2) :
    (SmoothForm.compactHamiltonianGroup σ.val).subgroupOf
        (SmoothForm.compactIsotopyStabilizer σ.val) ≤
      (compactEndpointFlux σ).ker := by
  rintro ⟨φ, hφc⟩ hφ
  obtain ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, ⟨F, L, hF, hL, hFL⟩, rfl⟩ :=
    SmoothForm.mem_compactHamiltonianGroup.1 (Subgroup.mem_subgroupOf.1 hφ)
  exact mem_ker_compactEndpointFlux_of_hasHamiltonian hK hΦK hΦ hF hL hFL

/-- **Compactly supported isotopies ending in `Ham_c` have zero compactly supported flux, for an
exact form.** Let `σ` be an exact two-form on a Hausdorff manifold and `φ_t` a diffeotopy
preserving `σ` at every time and equal to the identity outside a compact set. If `φ₁` lies in
`Ham_c(M, σ)`, then the compactly supported flux of `φ_t` vanishes. -/
theorem Diffeotopy.compactFlux_eq_zero_of_final_mem_compactHamiltonianGroup [T2Space M]
    {σ : closedForms J M 2} (hσe : σ.val ∈ exactForms J M 2) {Φ : Diffeotopy J ∞ M} {K : Set M}
    (hK : IsCompact K) (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ.val)
    (h : Φ.final ∈ SmoothForm.compactHamiltonianGroup σ.val)
    (hΦf : Φ.final ∈ SmoothForm.diffeomorphStabilizer σ.val)
    (hc : Φ.fluxForm σ.val ∈ compactlySupportedForms J M 1) : Φ.compactFlux σ hΦf hc = 0 := by
  -- `φ₁` has trivial compactly supported endpoint flux, and `Γ_(σ,c) = 0` as `σ` is exact.
  have hker := compactHamiltonianGroup_subgroupOf_le_ker_compactEndpointFlux σ
    (x := ⟨_, SmoothForm.final_mem_compactIsotopyStabilizer hK hΦK hΦ⟩)
    (Subgroup.mem_subgroupOf.2 h)
  rwa [MonoidHom.mem_ker, compactEndpointFlux_apply _ hK hΦK hΦ rfl hc, ofAdd_eq_one,
    QuotientAddGroup.eq_zero_iff, compactFluxGroup_eq_bot_of_mem_exactForms hσe,
    AddSubgroup.mem_bot] at hker

end TauCeti
