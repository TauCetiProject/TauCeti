/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reeb.Basic
public import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian
import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Symplectic.Hamiltonian.Reeb.Liouville
import TauCeti.Geometry.Symplectic.Liouville.Flow.Out
import TauCeti.Geometry.Symplectic.Liouville.Flow.Radial
import TauCeti.Geometry.Symplectic.Liouville.Scaling

/-!
# The radial field of a completion and the Reeb flow of the boundary

Let `M` be a completion of the Liouville domain `W ⊆ M` (`TauCeti.IsLiouvilleCompletion`), for the
form `ω` with primitive `α`, Liouville field `Z` (`ι_Z ω = α`) and Liouville flow `ψ`, and let
`r = TauCeti.liouvilleRadialCoordinate Z W` be the radial coordinate of its cylindrical end. The
`1`-periodic orbits of a Hamiltonian linear at infinity with slope `a` on the cylindrical end are
the closed orbits of the Hamiltonian vector field `X_r` of period `a`
(`TauCeti.IsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff`). This file identifies
those closed orbits with the closed orbits of the Reeb flow of the boundary `∂W`, with the
convention `ι_{X_H} ω = dH`.

The boundary is described by a smooth map `ι : S → M` with injective differentials into the
frontier of `W`, from a manifold of one dimension less, typically the inclusion of the boundary
`∂W`, a regular level of a defining function, with its regular-level atlas. For `t > 0` the map
`ψ_t ∘ ι` lands on the level `{r = e^t}`, its differential is onto the kernel of `dr`
(`TauCeti.IsLiouvilleCompletion.range_mfderiv_flowOf_comp`), and it pulls `α` back to `e^t ι^* α`.
So the Liouville field, along which `dr(Z) = r` does not vanish, is transverse to it, and the
restriction `ι^* α` is a contact form (`TauCeti.IsLiouvilleDomain.isContactForm_mpullback`):
the boundary of a Liouville domain is a contact manifold. Since `α(X_r) = -r` on the
cylindrical end, the Reeb field `R` of `ι^* α` is carried to minus the radial field,

`d(ψ_t ∘ ι)(R) = -X_r`

(`TauCeti.IsLiouvilleCompletion.mfderiv_flowOf_comp_reebVectorField`). Hence the Liouville flow
carries the Reeb orbits of `∂W`, run backwards, to the orbits of `X_r` on each level `{r = c}`,
`c > 1` (`TauCeti.IsLiouvilleCompletion.isMIntegralCurve_flowOf_comp_reebVectorField`). When `ι` is
injective and its image is the whole frontier of `W`, every orbit of `X_r` on the level `c` arises
this way, so `X_r` has a `T`-periodic orbit on the level `c` exactly when the Reeb field of `ι^* α`
has a `T`-periodic orbit
(`TauCeti.IsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff_reebVectorField`). Off
`W` the radial coordinate is the radial function of the flow-out of `∂W`, so this is a special case
of the corresponding statement on every level of that radial function
(`TauCeti.IsLiouvilleDomain.exists_periodic_hamiltonianVectorField_iff_reebVectorField`).

The slope condition of symplectic homology therefore reads as usual: if the slope `a ≠ 0` of a
Hamiltonian linear at infinity is not the period of a closed Reeb orbit of `∂W`, then all its
`1`-periodic orbits lie in a compact set
(`TauCeti.IsLinearAtInfinity.exists_isCompact_forall_mem_of_reebVectorField`).

## Main results

* `TauCeti.IsLiouvilleCompletion.range_mfderiv_flowOf_comp`: the flow-out `ψ_t ∘ ι` of the
  boundary is tangent to the kernel of `dr`.
* `TauCeti.IsLiouvilleCompletion.mfderiv_flowOf_comp_reebVectorField`: the Liouville flow carries
  the Reeb field of the boundary to `-X_r`.
* `TauCeti.IsLiouvilleCompletion.isMIntegralCurve_flowOf_comp_reebVectorField`: it carries
  reversed Reeb orbits to orbits of `X_r`.
* `TauCeti.IsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff_reebVectorField`: the
  periods of `X_r` on a level are the periods of the Reeb field of the boundary.
* `TauCeti.IsLinearAtInfinity.exists_isCompact_forall_mem_of_reebVectorField`: the `1`-periodic
  orbits of a Hamiltonian linear at infinity whose slope is not a Reeb period of the boundary lie
  in a compact set.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Hamiltonians linear at infinity and the Reeb periods of the boundary).
* A. Oancea, *A survey of Floer homology for manifolds with contact type boundary or symplectic
  homology*, Ensaios Matemáticos 7 (2004), Section 3.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.5 (hypersurfaces of contact type and their characteristic line fields).
-/

public section

open Function Module Set
open scoped Manifold Topology

namespace TauCeti

namespace IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J (⊤ : ℕ∞) S]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {ι : S → M} {t : ℝ}

omit [IsManifold J (⊤ : ℕ∞) S] in
/-- The time-`t` map of the Liouville flow of a completion composed with a smooth map is
smooth. -/
private theorem contMDiff_flowOf_comp (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J I (⊤ : ℕ∞) ι) (t : ℝ) :
    ContMDiff J I (⊤ : ℕ∞) (flowOf Z t ∘ ι) := by
  rw [h.flowOf_eq_globalFlowDiffeomorph hZ t]
  exact (Diffeomorph.contMDiff _).comp hι

/-- The Liouville flow rescales the restriction of the primitive, `(ψ_t ∘ ι)^* α = e^t ι^* α`. -/
private theorem mpullback_flowOf_comp (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J I (⊤ : ℕ∞) ι) (t : ℝ) :
    SmoothForm.mpullback (flowOf Z t ∘ ι) (h.contMDiff_flowOf_comp hZ hι t) α =
      Real.exp t • SmoothForm.mpullback ι hι α := by
  have hZs := h.contMDiff_of_interior_eq hZ
  have hψ : MDifferentiable I I (flowOf Z t) := by
    rw [h.flowOf_eq_globalFlowDiffeomorph hZ t]
    exact (Diffeomorph.contMDiff _).mdifferentiable (by simp)
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, Submodule.coe_smul, SmoothForm.coe_mpullback,
    mpullback_comp (hι.mdifferentiable (by simp)) hψ,
    flowOf_eq_globalFlow (hZs.of_le (by simp)) (h.isCompleteVectorField hZ),
    mpullback_globalFlow_eq_exp_smul_of_interior_eq (h.isCompleteVectorField hZ)
      (hZs.of_le (by simp)) α.mdifferentiable h.mextDeriv_eq hZ t, mpullback_smul]

omit [TopologicalSpace S] in
/-- For `t > 0` the Liouville flow carries the boundary of the Liouville domain into the
cylindrical end. -/
private theorem flowOf_comp_notMem (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hιW : ∀ s, ι s ∈ frontier W) (ht : 0 < t) (s : S) :
    flowOf Z t (ι s) ∉ W := by
  rw [← h.one_lt_liouvilleRadialCoordinate_iff hZ,
    h.liouvilleRadialCoordinate_flowOf hZ (hιW s) ht.le]
  exact Real.one_lt_exp_iff.2 ht

omit [IsManifold J (⊤ : ℕ∞) S] in
/-- The differential of `ψ_t ∘ ι` is injective when that of `ι` is. -/
private theorem injective_mfderiv_flowOf_comp (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (t : ℝ) (s : S) :
    Function.Injective (mfderiv J I (flowOf Z t ∘ ι) s) := by
  have hψ : MDifferentiableAt I I (flowOf Z t) (ι s) := by
    rw [h.flowOf_eq_globalFlowDiffeomorph hZ t]
    exact (Diffeomorph.contMDiff _ _).mdifferentiableAt (by simp)
  rw [mfderiv_comp s hψ ((hι s).mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
  exact (bijective_mfderiv_flowOf ((h.contMDiff_of_interior_eq hZ).of_le (by simp))
    ((h.isCompleteVectorField hZ).mem_flowDomain t (ι s))).1.comp (hιs s)

omit [IsManifold J (⊤ : ℕ∞) S] in
/-- **The flow-out of the boundary is a level of the radial coordinate, infinitesimally.** Let
`ι : S → M` be a smooth map with injective differentials into the frontier of the Liouville
domain, from a manifold of one dimension less. For `t > 0` the image of the differential of
`ψ_t ∘ ι` at `s` is the kernel of the differential of the radial coordinate at `ψ_t (ι s)`. -/
theorem range_mfderiv_flowOf_comp (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιW : ∀ s, ι s ∈ frontier W)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (ht : 0 < t) (s : S) :
    (mfderiv J I (flowOf Z t ∘ ι) s).range =
      (mvfderiv I (liouvilleRadialCoordinate Z W) (flowOf Z t (ι s))).ker := by
  have hx : flowOf Z t (ι s) ∉ W := h.flowOf_comp_notMem hZ hιW ht s
  -- `r ∘ ψ_t ∘ ι` is the constant `e^t`, and `dr(Z) = r` does not vanish.
  have hreg : IsRegularPoint I 𝓘(ℝ) (liouvilleRadialCoordinate Z W) (flowOf Z t (ι s)) :=
    isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0 ↦ by
      have hZx := h.mvfderiv_liouvilleRadialCoordinate_apply hZ hx
      rw [h0, zero_apply] at hZx
      linarith [one_le_liouvilleRadialCoordinate Z W (flowOf Z t (ι s))]
  rw [ker_mvfderiv]
  exact hreg.range_mfderiv_eq_ker_mfderiv
    (Filter.Eventually.of_forall fun s' ↦ h.liouvilleRadialCoordinate_flowOf hZ (hιW s') ht.le)
    (h.injective_mfderiv_flowOf_comp hZ hι hιs t s) (by rwa [Module.finrank_self])

/-- **The Liouville flow carries the Reeb field of the boundary to minus the radial field.** Let
`ι : S → M` be a smooth map with injective differentials into the frontier of the Liouville
domain, from a manifold of one dimension less. For `t > 0`, the differential of `ψ_t ∘ ι` sends
the Reeb vector field of the contact form `ι^* α` to `-X_r` at `ψ_t (ι s)`. -/
theorem mfderiv_flowOf_comp_reebVectorField (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιW : ∀ s, ι s ∈ frontier W)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (ht : 0 < t) (s : S) :
    mfderiv J I (flowOf Z t ∘ ι) s ((SmoothForm.mpullback ι hι α).reebVectorField s) =
      -ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) (flowOf Z t (ι s)) := by
  have hα₀ := h.toIsLiouvilleDomain.isContactForm_mpullback hι hιW hιs hdim
  have het : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  -- The restriction of `α` to the level `e^t` is `e^t ι^* α`, with Reeb field `(e^t)⁻¹ R`.
  have hpull := h.mpullback_flowOf_comp hZ hι t
  have key := h.isNondegenerate.mfderiv_reebVectorField_mpullback_of_interior_eq
    (h.contMDiff_flowOf_comp hZ hι t)
    (by rwa [hpull, SmoothForm.isContactForm_smul_iff het]) (by rw [h.mextDeriv_eq])
    (z := Z ((flowOf Z t ∘ ι) s)) (fun v ↦ by rw [← hZ, RoughForm.interior_apply])
    (h.range_mfderiv_flowOf_comp hZ hι hιW hιs hdim ht s)
  -- `dr(Z) = r = e^t` on the level.
  rw [hpull, hα₀.reebVectorField_smul, map_smul, comp_apply,
    h.mvfderiv_liouvilleRadialCoordinate_apply hZ (h.flowOf_comp_notMem hZ hιW ht s),
    h.liouvilleRadialCoordinate_flowOf hZ (hιW s) ht.le, neg_smul, ← smul_neg] at key
  exact smul_right_injective _ (inv_ne_zero het) key

/-- **The Liouville flow carries reversed Reeb orbits of the boundary to orbits of the radial
field.** Let `ι : S → M` be a smooth map with injective differentials into the frontier of the
Liouville domain, from a manifold of one dimension less, and let `γ` be an integral curve of the
Reeb field of `ι^* α`. For `t > 0`, the curve `τ ↦ ψ_t (ι (γ (-τ)))`, on the level `e^t` of the
radial coordinate, is an integral curve of `X_r`. -/
theorem isMIntegralCurve_flowOf_comp_reebVectorField (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιW : ∀ s, ι s ∈ frontier W)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (ht : 0 < t) {γ : ℝ → S}
    (hγ : IsMIntegralCurve γ (SmoothForm.mpullback ι hι α).reebVectorField) :
    IsMIntegralCurve (fun τ ↦ flowOf Z t (ι (γ (-τ))))
      (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W)) :=
  hγ.map_comp_neg_of_mfderiv_eq_neg (f := flowOf Z t ∘ ι)
    (fun _ ↦ (h.contMDiff_flowOf_comp hZ hι t _).mdifferentiableAt (by simp))
    (fun _ ↦ h.mfderiv_flowOf_comp_reebVectorField hZ hι hιW hιs hdim ht _)

/-- **The periods of the radial field are the Reeb periods of the boundary.** Let `ι : S → M` be
an injective smooth map with injective differentials from a boundaryless manifold of one dimension
less onto the frontier of the Liouville domain. For a level `c > 1` of the radial coordinate, the
Hamiltonian vector field `X_r` has a `T`-periodic integral curve on the level `c` exactly when the
Reeb field of the contact form `ι^* α` has a `T`-periodic integral curve: the Liouville flow
`ψ_{log c} ∘ ι` carries the reversed Reeb orbits onto the orbits of `X_r` on the level `c`. Off `W`
the radial coordinate is the radial function of the flow-out of `∂W`, so this is the case `c > 1`
of `TauCeti.IsLiouvilleDomain.exists_periodic_hamiltonianVectorField_iff_reebVectorField`. -/
theorem exists_periodic_hamiltonianVectorField_iff_reebVectorField [FiniteDimensional ℝ E']
    [BoundarylessManifold J S] (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιW : ∀ s, ι s ∈ frontier W)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hinj : Injective ι) (hWι : frontier W ⊆ range ι) {c T : ℝ} (hc : 1 < c) :
    (∃ δ : ℝ → M, IsMIntegralCurve δ (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W)) ∧
        Periodic δ T ∧ ∀ τ, liouvilleRadialCoordinate Z W (δ τ) = c) ↔
      ∃ γ : ℝ → S, IsMIntegralCurve γ (SmoothForm.mpullback ι hι α).reebVectorField ∧
        Periodic γ T := by
  have hcpl := h.isCompleteVectorField hZ
  rw [← h.toIsLiouvilleDomain.exists_periodic_hamiltonianVectorField_iff_reebVectorField hZ hcpl hι
    hιs ((range_subset_iff.2 hιW).antisymm hWι) hdim hinj (one_pos.trans hc)]
  -- Off `W` the radial coordinate `r` is the radial function `ρ` of the flow-out, near every point.
  have hρ {x : M} (hx : x ∉ W) : liouvilleRadialCoordinate Z W x = liouvilleFlowOutRadius Z W x :=
    (h.liouvilleFlowOutRadius_eq_liouvilleRadialCoordinate hZ fun hi ↦ hx (interior_subset hi)).symm
  have hX {x : M} (hx : x ∉ W) :
      ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x =
        ω.hamiltonianVectorField (liouvilleFlowOutRadius Z W) x :=
    Filter.EventuallyEq.hamiltonianVectorField_eq ω
      (Filter.eventually_of_mem (h.isClosed.isOpen_compl.mem_nhds hx) fun _ ↦ hρ)
  -- The level `c > 1` of `r` is the level `c` of `ρ` in the flow-out.
  have hlev {x : M} : liouvilleRadialCoordinate Z W x = c ↔
      x ∈ liouvilleFlowOut Z W ∧ liouvilleFlowOutRadius Z W x = c := by
    constructor
    · intro hx
      have hxW : x ∉ W := (h.one_lt_liouvilleRadialCoordinate_iff hZ).1 (hx ▸ hc)
      exact ⟨mem_liouvilleFlowOut.2 ⟨_, h.flowOf_neg_log_liouvilleRadialCoordinate_mem_frontier hZ
        fun hi ↦ hxW (interior_subset hi)⟩, hρ hxW ▸ hx⟩
    · rintro ⟨hxU, hx⟩
      have hxW : x ∉ W := fun hxW ↦ by
        linarith [(h.mem_iff_liouvilleFlowOutRadius_le_one hZ hcpl hxU).1 hxW]
      rwa [hρ hxW]
  have hW {δ : ℝ → M} (hδ : ∀ τ, liouvilleRadialCoordinate Z W (δ τ) = c) (τ : ℝ) : δ τ ∉ W :=
    (h.one_lt_liouvilleRadialCoordinate_iff hZ).1 ((hδ τ).symm ▸ hc)
  refine exists_congr fun δ ↦ ⟨fun ⟨hδ, hT, hδc⟩ ↦ ⟨?_, hT, fun τ ↦ hlev.1 (hδc τ)⟩,
    fun ⟨hδ, hT, hδc⟩ ↦ ⟨?_, hT, fun τ ↦ hlev.2 (hδc τ)⟩⟩
  · exact (isMIntegralCurve_congr_vectorField fun τ ↦ hX (hW hδc τ)).1 hδ
  · exact (isMIntegralCurve_congr_vectorField fun τ ↦
      hX (hW (fun τ ↦ hlev.2 (hδc τ)) τ)).2 hδ

end IsLiouvilleCompletion

/-- **Periodic orbits of Hamiltonians linear at infinity lie in a compact set** when the slope is
not a Reeb period of the boundary. On a completion of the Liouville domain `W`, let `ι : S → M`
be an injective smooth map with injective differentials from a boundaryless manifold of one
dimension less onto the frontier of `W`. If `F` is linear at infinity with slope `a ≠ 0`, and
the Reeb field of the contact form `ι^* α` has no `a`-periodic integral curve, then a compact set
contains every `1`-periodic orbit of `F`. -/
theorem IsLinearAtInfinity.exists_isCompact_forall_mem_of_reebVectorField {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {E' H' S : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
    [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S] {ω : SmoothTwoForm I M}
    {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x} {ι : S → M}
    {F : M → ℝ} {a : ℝ} (hF : IsLinearAtInfinity Z W F a) (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιW : ∀ s, ι s ∈ frontier W)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hinj : Function.Injective ι) (hWι : frontier W ⊆ range ι) (ha : a ≠ 0)
    (hper : ¬∃ γ : ℝ → S, IsMIntegralCurve γ (SmoothForm.mpullback ι hι α).reebVectorField ∧
      Function.Periodic γ a) :
    ∃ K : Set M, IsCompact K ∧ ∀ γ : ℝ → M, IsMIntegralCurve γ (ω.hamiltonianVectorField F) →
      Function.Periodic γ 1 → ∀ t, γ t ∈ K :=
  hF.exists_isCompact_forall_mem h hZ ha one_lt_two fun hδ ↦ hper
    ((h.exists_periodic_hamiltonianVectorField_iff_reebVectorField hZ hι hιW hιs hdim hinj hWι
      one_lt_two).1 hδ)

end TauCeti
