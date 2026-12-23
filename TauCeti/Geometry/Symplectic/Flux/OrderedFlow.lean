/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.OrderedFlow
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Symplectic.Flux.Flow
public import TauCeti.Geometry.Symplectic.Flux.Trans
public import TauCeti.Geometry.Symplectic.Flux.Velocity

import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# The flux of ordered symplectic flows

Let `σ` be a closed two-form on a boundaryless finite-dimensional manifold `M`, for instance a
symplectic form, and let `Y₀, …, Y_(k-1)` be complete smooth symplectic vector fields, those whose
contractions `ι_(Y i) σ` are closed (`TauCeti.SmoothTwoForm.symplecticVectorFields`). For smooth
time functions `A i : ℝ → ℝ` with `A i 0 = 0`, the **ordered symplectic flow**

`ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)`

(`TauCeti.orderedGlobalFlowDiffeotopy`) is a diffeotopy all of whose maps preserve `σ`
(`TauCeti.Diffeotopy.timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer`). Its flux
is

`Flux(ψ) = ∑ i, A i 1 [ι_(Y i) σ]`

(`TauCeti.Diffeotopy.flux_orderedGlobalFlowDiffeotopy`): each factor running `Y i` along `A i` has
flux `A i 1 [ι_(Y i) σ]` (`TauCeti.Diffeotopy.flux_globalFlowDiffeotopyAlong`), whatever the
time function in between, and the flux is additive on pointwise composites
(`TauCeti.Diffeotopy.flux_trans`).

The instantaneous contraction classes of an ordered symplectic flow are those of its generators,
weighted by the derivatives of the time functions: at every time `t` the velocity field `X_t` of
`ψ` differs from `∑ i, A i'(t) Y i` by the Hamiltonian vector field of a smooth function, so
`[ι_(X_t) σ] = ∑ i, A i'(t) [ι_(Y i) σ]`
(`TauCeti.Diffeotopy.exists_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub`).
By induction on the number of fields, the velocity field of `ψ^(Y 0)_(A 0 t) ∘ ψ'_t` is
`A 0'(t) Y 0 + (ψ^(Y 0)_(A 0 t))_* X'_t`, and pushing a symplectic vector field forward by a
symplectomorphism isotopic to the identity changes it by a Hamiltonian vector field
(`TauCeti.Diffeotopy.exists_eval₂_mfderiv_final_eq_add`). The same induction keeps the Hamiltonians
in any class of functions containing `0`, stable under sums and under composition with
diffeomorphisms, and respected by these pushforwards
(`exists_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub_of_eval₂`); this is how
the compactly supported version is obtained.

These are the flows that correct a symplectic isotopy `φ_t` whose instantaneous contraction
classes are `[ι_(X_t) σ] = ∑ i, a i t [ι_(Y i) σ]`: with `A i t = ∫₀ᵗ a i`, the velocity field of
the corrected isotopy `ψ_t⁻¹ ∘ φ_t` is at every time the Hamiltonian vector field of a smooth
function
(`Diffeotopy.exists_isHamiltonianVectorField_velocity_trans_symm_orderedGlobalFlowDiffeotopy`).
If the flux of `φ` vanishes and the classes
`[ι_(Y i) σ]` are linearly independent, every total time `A i 1` vanishes
(`TauCeti.Diffeotopy.apply_one_eq_zero_of_flux_orderedGlobalFlowDiffeotopy_eq_zero`). Then `ψ` is a
loop, and it contracts to the constant diffeotopy relative to both time ends through maps preserving
`σ`, by scaling all the time functions by `1 - r` at the homotopy parameter `r`
(`TauCeti.Diffeotopy.homotopicWith_orderedGlobalFlowDiffeotopy_refl`). The ordered flows fix every
common zero of the fields, so when all the `Y i` vanish on a set `s` this contraction runs through
maps fixing every point of `s`
(`TauCeti.Diffeotopy.homotopicWith_inf_fixingSubgroup_orderedGlobalFlowDiffeotopy_refl`, and
`TauCeti.Diffeotopy.homotopicWith_inf_fixingSubgroup_globalFlowDiffeotopyAlong_refl` for a single
field). For fields vanishing outside a compact set this is a contraction with common compact
support.

## Main results

* `TauCeti.Diffeotopy.timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer`: ordered
  symplectic flows are symplectic isotopies.
* `TauCeti.exists_mem_diffeomorphStabilizer_coe_eq_orderedFlowOf`: every ordered flow
  of complete symplectic fields preserves `σ`.
* `TauCeti.Diffeotopy.flux_orderedGlobalFlowDiffeotopy`: the flux of an ordered symplectic flow.
* `TauCeti.Diffeotopy.apply_one_eq_zero_of_flux_orderedGlobalFlowDiffeotopy_eq_zero`: an ordered
  flow of fields with linearly independent classes and zero flux has vanishing total times.
* `TauCeti.Diffeotopy.homotopicWith_orderedGlobalFlowDiffeotopy_refl`: an ordered symplectic flow
  with vanishing total times contracts relative to both time ends through maps preserving `σ`.
* `TauCeti.Diffeotopy.homotopicWith_inf_fixingSubgroup_orderedGlobalFlowDiffeotopy_refl`: the
  contraction fixes every common zero of the fields.
* `TauCeti.Diffeotopy.exists_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub`:
  the instantaneous contraction classes of an ordered symplectic flow.
* `exists_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub_of_eval₂`, in the
  namespace `TauCeti.Diffeotopy`: the same, with Hamiltonians in any class of functions that the
  pushforwards by the individual flows respect, such as compactly supported functions.
* `Diffeotopy.exists_isHamiltonianVectorField_velocity_trans_symm_orderedGlobalFlowDiffeotopy`:
  the corrected isotopy `ψ_t⁻¹ ∘ φ_t` is generated at every time by a Hamiltonian vector field.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the proof of Theorem 10.2.5).
* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Section 3.1.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {k : ℕ}

namespace Diffeotopy

/-- **Ordered symplectic flows are symplectic isotopies.** For a closed two-form `σ` and complete
smooth vector fields `Y i` with closed contractions `ι_(Y i) σ`, every map of the ordered flow
`ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)` preserves `σ`. -/
theorem timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ σ.symplecticVectorFields) (hc : ∀ i, IsCompleteVectorField (Y i))
    (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0) (t : unitInterval) :
    (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
      hA₀).timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ := by
  induction k generalizing t with
  | zero =>
    rw [orderedGlobalFlowDiffeotopy_of_fin_zero]
    exact SmoothForm.timeSlice_refl_mem_diffeomorphStabilizer t
  | succ k ih =>
    rw [orderedGlobalFlowDiffeotopy_succ]
    exact SmoothForm.timeSlice_trans_mem_diffeomorphStabilizer
      (ih (Y := fun i ↦ Y i.succ) (fun i ↦ hY i.succ) (fun i ↦ hc i.succ) _ _ _)
      (timeSlice_globalFlowDiffeotopyAlong_mem_diffeomorphStabilizer hσ (hY 0) (hc 0) _ _ _) t

end Diffeotopy

/-- **Ordered symplectic flows preserve the form.** For a closed two-form `σ`, complete smooth
vector fields `Y i` with closed contractions `ι_(Y i) σ` and any times `s i`, the ordered flow
`ψ^(Y 0)_(s 0) ∘ ⋯ ∘ ψ^(Y (k-1))_(s (k-1))` is a diffeomorphism preserving `σ`. -/
theorem exists_mem_diffeomorphStabilizer_coe_eq_orderedFlowOf {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ σ.symplecticVectorFields) (hc : ∀ i, IsCompleteVectorField (Y i))
    (s : Fin k → ℝ) :
    ∃ f ∈ SmoothForm.diffeomorphStabilizer σ, ⇑f = orderedFlowOf (fun i ↦ Y i) s := by
  -- `f` is the final map of the ordered flow along the linear time functions `r ↦ s i * r`.
  have hA : ∀ i, ContDiff ℝ ∞ fun r : ℝ ↦ s i * r := fun i ↦ contDiff_const.mul contDiff_id
  have hA₀ : ∀ i, s i * 0 = 0 := fun i ↦ mul_zero (s i)
  refine ⟨(orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc
    (fun i r ↦ s i * r) hA hA₀).final,
    SmoothForm.final_mem_diffeomorphStabilizer
      (Diffeotopy.timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer hσ hY hc _ hA
        hA₀), ?_⟩
  rw [Diffeotopy.final_def, Diffeotopy.timeSlice_orderedGlobalFlowDiffeotopy]
  simp

namespace Diffeotopy

/-- **The flux of an ordered symplectic flow.** For a closed two-form `σ`, complete smooth
symplectic vector fields `Y i` and smooth time functions `A i` with `A i 0 = 0`, the ordered flow
`ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)` has flux `∑ i, A i 1 [ι_(Y i) σ]`. -/
theorem flux_orderedGlobalFlowDiffeotopy (σ : closedForms I M 2)
    {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ SmoothTwoForm.symplecticVectorFields σ.val)
    (hc : ∀ i, IsCompleteVectorField (Y i)) (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hA₀ : ∀ i, A i 0 = 0)
    (hΦ : (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
      hA₀).final ∈ SmoothForm.diffeomorphStabilizer σ.val) :
    (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA hA₀).flux
      σ hΦ = ∑ i, A i 1 • SmoothTwoForm.interiorClass σ.val ⟨Y i, hY i⟩ := by
  have hσ : SmoothForm.IsClosed σ.val :=
    (SmoothForm.isClosed_def _).2 ((mem_closedForms I σ.val).1 σ.property)
  induction k with
  | zero =>
    rw [Fin.sum_univ_zero]
    simp_rw [orderedGlobalFlowDiffeotopy_of_fin_zero] at hΦ ⊢
    exact flux_refl σ hΦ
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp_rw [orderedGlobalFlowDiffeotopy_succ] at hΦ ⊢
    rw [flux_trans _ _ σ
      (SmoothForm.final_mem_diffeomorphStabilizer
        (timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer hσ
          (Y := fun i ↦ Y i.succ) (fun i ↦ hY i.succ) (fun i ↦ hc i.succ) _ _ _))
      (SmoothForm.final_mem_diffeomorphStabilizer
        (timeSlice_globalFlowDiffeotopyAlong_mem_diffeomorphStabilizer hσ (hY 0) (hc 0) _ _ _)),
      flux_globalFlowDiffeotopyAlong, ih (Y := fun i ↦ Y i.succ) (fun i ↦ hY i.succ)]

/-- **Ordered symplectic flows of zero flux have vanishing total times.** For a closed two-form
`σ`, complete smooth symplectic vector fields `Y i` whose classes `[ι_(Y i) σ]` are linearly
independent, and smooth time functions `A i` with `A i 0 = 0`, if the ordered flow
`ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)` has zero flux, then every total time `A i 1`
vanishes. -/
theorem apply_one_eq_zero_of_flux_orderedGlobalFlowDiffeotopy_eq_zero (σ : closedForms I M 2)
    {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ SmoothTwoForm.symplecticVectorFields σ.val)
    (hc : ∀ i, IsCompleteVectorField (Y i)) (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hA₀ : ∀ i, A i 0 = 0)
    (hli : LinearIndependent ℝ fun i ↦ SmoothTwoForm.interiorClass σ.val ⟨Y i, hY i⟩)
    (hΦ : (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
      hA₀).final ∈ SmoothForm.diffeomorphStabilizer σ.val)
    (h : (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
      hA₀).flux σ hΦ = 0) (i : Fin k) :
    A i 1 = 0 :=
  Fintype.linearIndependent_iff.1 hli _
    ((flux_orderedGlobalFlowDiffeotopy σ hY hc A hA hA₀ hΦ).symm.trans h) i

/-- **Ordered symplectic flows with vanishing total times contract symplectically, with support.**
For a closed two-form `σ`, complete smooth symplectic vector fields `Y i` vanishing on a set `s`
and smooth time functions `A i` with `A i 0 = 0 = A i 1`, the ordered flow
`ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)` is a loop, and it is homotopic to the
constant diffeotopy relative to both time ends through maps preserving `σ` and fixing every point
of `s`: the intermediate maps are the ordered flows for the scaled times `(1 - r) A i t`, where `r`
is the homotopy parameter. -/
theorem homotopicWith_inf_fixingSubgroup_orderedGlobalFlowDiffeotopy_refl
    {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ σ.symplecticVectorFields) (hc : ∀ i, IsCompleteVectorField (Y i))
    (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0)
    (h₁ : ∀ i, A i 1 = 0) {s : Set M} (hs : ∀ x ∈ s, ∀ i, Y i x = 0) :
    HomotopicWith (SmoothForm.diffeomorphStabilizer σ ⊓ Diffeomorph.fixingSubgroup s)
      (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA hA₀)
      (refl I ∞ M) := by
  refine homotopicWith_iff.2 ⟨_, _,
    isHomotopy_orderedGlobalFlowDiffeotopy_refl le_top _ _ hc A hA hA₀ h₁, fun t r ↦ ?_⟩
  obtain ⟨f, hf, hfeq⟩ :=
    exists_mem_diffeomorphStabilizer_coe_eq_orderedFlowOf hσ hY hc fun i ↦ (1 - (r : ℝ)) * A i t
  refine ⟨f, ⟨hf, Diffeomorph.mem_fixingSubgroup_iff.2 fun x hx ↦ ?_⟩, hfeq⟩
  rw [hfeq]
  exact orderedFlowOf_eq_self_of_forall_eq_zero
    (fun i ↦ (Y i).contMDiff.contMDiffAt.of_le (by simp))
    (hs x hx) _

/-- **Ordered symplectic flows with vanishing total times contract symplectically.** For a closed
two-form `σ`, complete smooth symplectic vector fields `Y i` and smooth time functions `A i` with
`A i 0 = 0 = A i 1`, the ordered flow `ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)` is a
loop, and it is homotopic to the constant diffeotopy relative to both time ends through maps
preserving `σ`: the intermediate maps are the ordered flows for the scaled times `(1 - s) A i t`. -/
theorem homotopicWith_orderedGlobalFlowDiffeotopy_refl
    {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ σ.symplecticVectorFields) (hc : ∀ i, IsCompleteVectorField (Y i))
    (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0)
    (h₁ : ∀ i, A i 1 = 0) :
    HomotopicWith (SmoothForm.diffeomorphStabilizer σ)
      (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA hA₀)
      (refl I ∞ M) :=
  (homotopicWith_inf_fixingSubgroup_orderedGlobalFlowDiffeotopy_refl hσ hY hc A hA hA₀ h₁
    (s := ∅) fun _ hx ↦ hx.elim).mono inf_le_left

/-- **Symplectic flows with vanishing total time contract symplectically, with support.** For a
closed two-form `σ`, a complete smooth symplectic vector field `Y` vanishing on a set `s` and a
smooth time function `A` with `A 0 = 0 = A 1`, the flow `ψ_t = ψ^Y_(A t)` is homotopic to the
constant diffeotopy relative to both time ends through maps preserving `σ` and fixing every point
of `s`: the intermediate maps are the flows `ψ^Y_((1 - r) A t)`, where `r` is the homotopy
parameter. -/
theorem homotopicWith_inf_fixingSubgroup_globalFlowDiffeotopyAlong_refl
    {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) {Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : Y ∈ σ.symplecticVectorFields) (hc : IsCompleteVectorField Y) {A : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hA₀ : A 0 = 0) (h₁ : A 1 = 0) {s : Set M} (hs : ∀ x ∈ s, Y x = 0) :
    HomotopicWith (SmoothForm.diffeomorphStabilizer σ ⊓ Diffeomorph.fixingSubgroup s)
      (globalFlowDiffeotopyAlong le_top Y.contMDiff hc A hA hA₀) (refl I ∞ M) := by
  -- The flow of `Y` along `A` is the ordered flow of the single field `Y`.
  have h := homotopicWith_inf_fixingSubgroup_orderedGlobalFlowDiffeotopy_refl hσ
    (Y := fun _ : Fin 1 ↦ Y) (fun _ ↦ hY) (fun _ ↦ hc) (fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ hA₀)
    (fun _ ↦ h₁) fun x hx _ ↦ hs x hx
  rwa [orderedGlobalFlowDiffeotopy_succ, orderedGlobalFlowDiffeotopy_of_fin_zero, refl_trans] at h

/-- **The velocity field of an ordered symplectic flow, with Hamiltonians in a class.** Let `σ` be
a closed two-form, `Y i` complete smooth symplectic vector fields and `A i` smooth time functions
with `A i 0 = 0`, with ordered flow `ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)`. Let `P`
be a property of functions that holds for `0` and is stable under sums and under composition with
diffeomorphisms. Suppose that whenever a time-`s` map of the flow of some `Y i` preserves `σ`, it
changes every symplectic vector field vanishing at the common zeros of the `Y j` by the Hamiltonian
vector field of a smooth function with property `P`. Then the velocity field `X_t` of `ψ` differs
at each time `t` from `∑ i, A i'(t) Y i` by the Hamiltonian vector field of a smooth function with
property `P`. -/
theorem exists_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub_of_eval₂
    {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ σ.symplecticVectorFields) (hc : ∀ i, IsCompleteVectorField (Y i))
    (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0) (t : unitInterval)
    {P : (M → ℝ) → Prop} (hP₀ : P 0) (hPadd : ∀ {f g}, P f → P g → P (f + g))
    (hPcomp : ∀ {f} (φ : Diffeomorph I I M M ∞), P f → P (f ∘ φ))
    (hPY : ∀ i (s : ℝ),
      (globalFlowDiffeotopy le_top (Y i).contMDiff (hc i) s).final ∈
        SmoothForm.diffeomorphStabilizer σ →
      ∀ Z ∈ σ.symplecticVectorFields, (∀ x, (∀ j, Y j x = 0) → Z x = 0) →
      ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ P g ∧ ∀ (z : M)
        (v : TangentSpace I ((globalFlowDiffeotopy le_top (Y i).contMDiff (hc i) s).final z)),
        SmoothBundleForm.eval₂ σ _
            (mfderiv I I (globalFlowDiffeotopy le_top (Y i).contMDiff (hc i) s).final z (Z z)) v =
          SmoothBundleForm.eval₂ σ _
              (Z ((globalFlowDiffeotopy le_top (Y i).contMDiff (hc i) s).final z)) v +
            mvfderiv I g ((globalFlowDiffeotopy le_top (Y i).contMDiff (hc i) s).final z) v) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ P f ∧ σ.IsHamiltonianVectorField f fun x ↦
      (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
        hA₀).velocity t x - ∑ i, deriv (A i) t • Y i x := by
  induction k with
  | zero =>
    simp_rw [orderedGlobalFlowDiffeotopy_of_fin_zero, velocity_refl, Fin.sum_univ_zero,
      Pi.zero_apply, sub_zero]
    exact ⟨0, contMDiff_const, hP₀, SmoothTwoForm.isHamiltonianVectorField_const 0⟩
  | succ k ih =>
    -- The ordered flow of the last `k` fields satisfies the claim for the times `A i.succ`.
    obtain ⟨f, hf, hfP, hfX⟩ := ih (Y := fun i ↦ Y i.succ) (fun i ↦ hY i.succ)
      (fun i ↦ hc i.succ) (fun i ↦ A i.succ) (fun i ↦ hA i.succ) (fun i ↦ hA₀ i.succ)
      fun i s hΦ Z hZ hZ0 ↦ hPY i.succ s hΦ Z hZ fun x hx ↦ hZ0 x fun j ↦ hx j.succ
    set F := globalFlowDiffeotopyAlong le_top (Y 0).contMDiff (hc 0) (A 0) (hA 0) (hA₀ 0)
    have hF := timeSlice_globalFlowDiffeotopyAlong_mem_diffeomorphStabilizer hσ (hY 0) (hc 0)
      (A 0) (hA 0) (hA₀ 0) t
    -- The remaining fields, weighted by the derivatives of their time functions.
    set Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := ∑ i : Fin k, deriv (A i.succ) t • Y i.succ
    have hZ : Z ∈ σ.symplecticVectorFields :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hY i.succ)
    have hZx : ∀ x, Z x = ∑ i : Fin k, deriv (A i.succ) t • Y i.succ x := fun x ↦ by simp [Z]
    -- The time-`t` map `ψ^(Y 0)_(A 0 t)` is the final map of the flow of `Y 0` for that duration,
    -- so it changes `Z` by a Hamiltonian vector field of a function with property `P`.
    have hGF : (globalFlowDiffeotopy le_top (Y 0).contMDiff (hc 0) (A 0 t)).final =
        F.timeSlice t := Diffeomorph.ext fun x ↦ by
      rw [final_apply, globalFlowDiffeotopy_apply, timeSlice_apply, globalFlowDiffeotopyAlong_apply]
      simp
    obtain ⟨g, hg, hgP, hgZ⟩ := hPY 0 (A 0 t) (hGF ▸ hF) Z hZ fun x hx ↦ by simp [hZx, hx]
    rw [hGF] at hgZ
    have key := isHamiltonianVectorField_velocity_trans_sub_sub _ F hF
      (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) (by simpa only [hZx] using hfX)
      hgZ
    refine ⟨fun x ↦ f ((F.timeSlice t).symm x) + g x,
      (hf.comp (F.timeSlice t).symm.contMDiff).add hg, hPadd (hPcomp _ hfP) hgP, ?_⟩
    rw [orderedGlobalFlowDiffeotopy_succ]
    convert key using 2 with x
    rw [velocity_globalFlowDiffeotopyAlong, Fin.sum_univ_succ, hZx]
    abel

/-- **The velocity field of an ordered symplectic flow.** For a closed two-form `σ`, complete
smooth symplectic vector fields `Y i` and smooth time functions `A i` with `A i 0 = 0`, the
velocity field `X_t` of the ordered flow `ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)`
differs at each time `t` from `∑ i, A i'(t) Y i` by the Hamiltonian vector field of a smooth
function. In cohomology, `[ι_(X_t) σ] = ∑ i, A i'(t) [ι_(Y i) σ]`. -/
theorem exists_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub
    {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ σ.symplecticVectorFields) (hc : ∀ i, IsCompleteVectorField (Y i))
    (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0) (t : unitInterval) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ σ.IsHamiltonianVectorField f fun x ↦
      (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
        hA₀).velocity t x - ∑ i, deriv (A i) t • Y i x := by
  obtain ⟨f, hf, -, hfX⟩ :=
    exists_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub_of_eval₂ hσ hY hc A
      hA hA₀ t (P := fun _ ↦ True) trivial (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
      fun _ _ hΦ _ hZ _ ↦
        (exists_eval₂_mfderiv_final_eq_add _ hΦ hZ).imp fun _ h ↦ ⟨h.1, trivial, h.2⟩
  exact ⟨f, hf, hfX⟩

/-- **Correcting an isotopy by an ordered symplectic flow.** Let `σ` be a closed two-form, `Y i`
complete smooth symplectic vector fields and `A i` smooth time functions with `A i 0 = 0`, with
ordered flow `ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)`. If the velocity field of a
diffeotopy `φ_t` at time `t` differs from `∑ i, A i'(t) Y i` by the Hamiltonian vector field of a
smooth function, that is `[ι_(X_t) σ] = ∑ i, A i'(t) [ι_(Y i) σ]`, then the velocity field of the
corrected diffeotopy `ψ_t⁻¹ ∘ φ_t` at time `t` is the Hamiltonian vector field of a smooth
function. -/
theorem exists_isHamiltonianVectorField_velocity_trans_symm_orderedGlobalFlowDiffeotopy
    {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ σ.symplecticVectorFields) (hc : ∀ i, IsCompleteVectorField (Y i))
    (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0)
    (Φ : Diffeotopy I ∞ M) (t : unitInterval) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hΦ : σ.IsHamiltonianVectorField f fun x ↦ Φ.velocity t x - ∑ i, deriv (A i) t • Y i x) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ σ.IsHamiltonianVectorField g
      ((Φ.trans (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A
        hA hA₀).symm).velocity t) := by
  set Ψ := orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA hA₀
  obtain ⟨h, hh, hΨ⟩ := exists_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub
    hσ hY hc A hA hA₀ t
  exact ⟨(f - h) ∘ Ψ.timeSlice t, (hf.sub hh).comp (Ψ.timeSlice t).contMDiff,
    isHamiltonianVectorField_velocity_trans_symm_of_sub Φ Ψ
      (timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer hσ hY hc A hA hA₀ t)
      (hf.mdifferentiable (by simp)) (hh.mdifferentiable (by simp)) hΦ hΨ⟩

end Diffeotopy

end TauCeti
