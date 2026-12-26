/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer.Topology
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.PathSmoothing
import TauCeti.Topology.Homotopy.Path

/-!
# Continuous paths in `Symp_(c,0)` are homotopic to smooth isotopies

Let `σ` be a symplectic form on a σ-compact manifold `M`, which need not be compact. The group
`Symp_(c,0)(M, σ)` of endpoints of compactly supported symplectic isotopies
(`TauCeti.SmoothForm.compactIsotopyStabilizer σ`) carries the inductive limit topology of
`Diffeomorph.compactSupportTopology`. This file proves that every continuous path in this group from
the identity is homotopic, with both ends fixed, to the path traced by a smooth symplectic isotopy
which is the identity outside one compact set and is stationary near both time ends
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic_compactIsotopyStabilizer`).

It also identifies the group itself. Let `Symp_c(M, σ)` be the group of all compactly supported
symplectomorphisms, with its inductive limit topology. A symplectomorphism is joined to the identity
by a continuous path in `Symp_c(M, σ)` exactly when it is the endpoint of a smooth compactly
supported symplectic isotopy: the identity path component of `Symp_c(M, σ)` is `Symp_(c,0)(M, σ)`
(`TauCeti.SmoothTwoForm.IsSymplectic.map_pathComponentOne_eq_compactIsotopyStabilizer`).

**The argument.** A path which is continuous for the inductive limit topology has common compact
support `K` (`Diffeomorph.continuous_compactSupportTopology_iff_exists_isCompact`), so it is a path
in the group of the symplectomorphisms equal to the identity outside `K`, with its weak Whitney
topology. There it is homotopic to the path of a smooth isotopy
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic_of_isCompact`). Every
symplectomorphism met by the homotopy is joined to the identity inside the group of `K`, so by the
same theorem it is the endpoint of a smooth isotopy supported in `K`. Hence the homotopy runs in
`Symp_(c,0)(M, σ)`, and it is continuous there because its support stays in `K`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.mem_compactIsotopyStabilizer_of_joined`: a symplectomorphism
  joined to the identity among those equal to the identity outside a compact set lies in
  `Symp_(c,0)(M, σ)`.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic_compactIsotopyStabilizer`:
  continuous paths in `Symp_(c,0)(M, σ)` are homotopic to smooth, compactly supported, collared
  symplectic isotopies.
* `TauCeti.SmoothTwoForm.IsSymplectic.map_pathComponentOne_eq_compactIsotopyStabilizer`: the
  identity path component of `Symp_c(M, σ)` is `Symp_(c,0)(M, σ)`.

## References

* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II.
* A. Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997, Chapter 4.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2.
-/

public section

noncomputable section

open Set
-- `Diff_K(M)` carries its weak Whitney topology, since that scope is opened last.
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney
  TauCeti.DiffeomorphCompactSupport TauCeti.FixingSubgroupWeakWhitney

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {σ : SmoothTwoForm I M}

/-- Let `σ` be a symplectic form on a manifold `M`, which need not be compact, and let `K ⊆ M` be
compact. A symplectomorphism joined to the identity by a continuous path of symplectomorphisms equal
to the identity outside `K`, for the weak Whitney topology, is the endpoint of a smooth compactly
supported symplectic isotopy. -/
theorem mem_compactIsotopyStabilizer_of_joined [SecondCountableTopology M] (hσ : σ.IsSymplectic)
    {K : Set M} (hK : IsCompact K)
    {g : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ)} (hg : Joined 1 g) :
    g.val.val ∈ SmoothForm.compactIsotopyStabilizer σ := by
  obtain ⟨γ⟩ := hg
  obtain ⟨Φ, p, -, hp, -⟩ := hσ.exists_diffeotopy_path_homotopic_of_isCompact hK γ
  have hfin : Φ.final = g.val.val := by rw [Diffeotopy.final_def, ← hp, p.target]
  exact hfin ▸ SmoothForm.final_mem_compactIsotopyStabilizer hK
    (fun t x hx ↦ by
      rw [← Diffeotopy.timeSlice_apply, ← hp, id_eq]
      exact Diffeomorph.apply_eq_of_mem_fixingSubgroup (p t).val.property hx)
    fun t ↦ hp t ▸ Subgroup.mem_subgroupOf.1 (p t).property

variable [SigmaCompactSpace M]

omit [I.Boundaryless] in
/-- A path from the identity in a group `G` of compactly supported diffeomorphisms preserving `σ`,
continuous for the inductive limit topology, is a path among the diffeomorphisms preserving `σ` and
equal to the identity outside some compact set `K`, with their weak Whitney topology. -/
private theorem exists_path_subgroupOf_fixingSubgroup {G : Subgroup (M ≃ₘ⟮I, I⟯ M)}
    (hG : G ≤ SmoothForm.diffeomorphStabilizer σ ⊓ Diffeomorph.compactSupportSubgroup I M ∞)
    {g : G} (γ : Path 1 g) :
    ∃ K, IsCompact K ∧ ∃ (g' : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ)) (γ' : Path 1 g'),
      g'.val.val = g ∧ ∀ t, (γ' t).val.val = γ t := by
  obtain ⟨⟨K, hK, hγK⟩, hγ⟩ := (Diffeomorph.continuous_compactSupportTopology_iff_exists_isCompact
    fun t ↦ Diffeomorph.mem_compactSupportSubgroup.1 (hG (γ t).property).2).1 γ.continuous
  exact ⟨K, hK, ⟨⟨g, γ.target ▸ hγK 1⟩, (hG g.property).1⟩,
    { toFun := fun t ↦ ⟨⟨γ t, hγK t⟩, (hG (γ t).property).1⟩
      continuous_toFun := (Diffeomorph.continuous_fixingSubgroup_iff.2 hγ).subtype_mk _
      source' := by ext; simp
      target' := by ext; simp }, rfl, fun _ ↦ rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The endpoints of compactly supported isotopies preserving `σ` are compactly supported and
preserve `σ`. -/
private theorem compactIsotopyStabilizer_le_inf :
    SmoothForm.compactIsotopyStabilizer σ ≤
      SmoothForm.diffeomorphStabilizer σ ⊓ Diffeomorph.compactSupportSubgroup I M ∞ :=
  le_inf (SmoothForm.compactIsotopyStabilizer_le_isotopyStabilizer.trans
    SmoothForm.isotopyStabilizer_le_diffeomorphStabilizer) fun _ h ↦
      Diffeomorph.mem_compactSupportSubgroup.2 <|
        SmoothForm.exists_isCompact_mem_fixingSubgroup_of_mem_compactIsotopyStabilizer h

/-- **Continuous paths in `Symp_(c,0)` are homotopic to smooth symplectic isotopies.** Let `σ` be a
symplectic form on a σ-compact manifold `M`, which need not be compact. Every path `γ` from the
identity to `g` in `Symp_(c,0)(M, σ)`, continuous for the inductive limit topology, is homotopic in
`Symp_(c,0)(M, σ)`, with fixed ends, to the path `p` traced by a smooth isotopy `Φ` which is the
identity outside one compact set and is stationary near both time ends. The time slices of `Φ` are
the points of `p`, so they all preserve `σ`, and `Φ` ends at `g`. -/
theorem exists_diffeotopy_path_homotopic_compactIsotopyStabilizer (hσ : σ.IsSymplectic)
    {g : SmoothForm.compactIsotopyStabilizer σ} (γ : Path 1 g) :
    ∃ (Φ : Diffeotopy I ∞ M) (p : Path 1 g), Φ.IsCollared ∧
      (∃ K, IsCompact K ∧ ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) ∧
      (∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = Φ.timeSlice t) ∧ γ.Homotopic p := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  -- The path runs in the group of the symplectomorphisms equal to the identity outside some `K`.
  obtain ⟨K, hK, g', γ', hg', hγ'⟩ :=
    exists_path_subgroupOf_fixingSubgroup compactIsotopyStabilizer_le_inf γ
  obtain ⟨Φ, p, hΦ, hp, ⟨F⟩⟩ := hσ.exists_diffeotopy_path_homotopic_of_isCompact hK γ'
  -- Every value of the homotopy is joined to the identity, so it lies in `Symp_(c,0)`.
  have hF (x : unitInterval × unitInterval) :
      (F x).val.val ∈ SmoothForm.compactIsotopyStabilizer σ :=
    hσ.mem_compactIsotopyStabilizer_of_joined hK ((F.eval x.1).mem_pathComponent x.2)
  have hFc : Continuous fun x ↦ (⟨(F x).val.val, hF x⟩ : SmoothForm.compactIsotopyStabilizer σ) :=
    Diffeomorph.continuous_compactSupportTopology_of_forall_mem_fixingSubgroup hK
      (fun x ↦ (F x).val.property)
      (Diffeomorph.continuous_fixingSubgroup_iff.1 (continuous_subtypeVal.comp F.continuous))
  let p' : Path 1 g :=
    { toFun := fun t ↦ ⟨(F (1, t)).val.val, hF (1, t)⟩
      continuous_toFun := hFc.comp (by fun_prop)
      source' := by ext; simp
      target' := by ext; simp [hg'] }
  have hpF (t : unitInterval) : (p' t : M ≃ₘ⟮I, I⟯ M) = Φ.timeSlice t := by
    rw [← hp]
    exact congrArg (fun h ↦ h.val.val) (F.apply_one t)
  refine ⟨Φ, p', hΦ, ⟨K, hK, fun t x hx ↦ ?_⟩, hpF, ⟨{
    toFun := fun x ↦ ⟨(F x).val.val, hF x⟩
    continuous_toFun := hFc
    map_zero_left := fun t ↦ by ext; simp [hγ']
    map_one_left := fun t ↦ rfl
    prop' := fun s t ht ↦ ?_ }⟩⟩
  · rw [← Diffeotopy.timeSlice_apply, ← hp, id_eq]
    exact Diffeomorph.apply_eq_of_mem_fixingSubgroup (p t).val.property hx
  · exact Subtype.ext ((congrArg (fun h ↦ h.val.val) (F.eq_fst s ht)).trans (hγ' t))

/-- **The identity path component of the compactly supported symplectomorphisms.** Let `σ` be a
symplectic form on a σ-compact manifold `M`, which need not be compact. In the group `Symp_c(M, σ)`
of all compactly supported symplectomorphisms, with the inductive limit topology, the path component
of the identity is the group `Symp_(c,0)(M, σ)` of endpoints of smooth compactly supported
symplectic isotopies. -/
theorem map_pathComponentOne_eq_compactIsotopyStabilizer (hσ : σ.IsSymplectic) :
    (Subgroup.pathComponentOne ↥(SmoothForm.diffeomorphStabilizer σ ⊓
      Diffeomorph.compactSupportSubgroup I M ∞)).map (Subgroup.subtype _) =
      SmoothForm.compactIsotopyStabilizer σ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine le_antisymm ?_ fun φ hφ ↦ ?_
  · rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.coe_pathComponentOne, mem_pathComponent_iff] at hg
    obtain ⟨γ⟩ := hg
    -- A path has common compact support `K`, so it joins `g` to the identity in the group of `K`.
    obtain ⟨K, hK, g', γ', hg', -⟩ := exists_path_subgroupOf_fixingSubgroup le_rfl γ
    rw [Subgroup.coe_subtype, ← hg']
    exact hσ.mem_compactIsotopyStabilizer_of_joined hK ⟨γ'⟩
  · have := SmoothForm.pathConnectedSpace_compactIsotopyStabilizer (σ := σ)
    refine ⟨⟨φ, compactIsotopyStabilizer_le_inf hφ⟩, ?_, rfl⟩
    rw [Subgroup.coe_pathComponentOne, mem_pathComponent_iff]
    exact (PathConnectedSpace.joined 1 (⟨φ, hφ⟩ : SmoothForm.compactIsotopyStabilizer σ)).map
      (Diffeomorph.continuous_inclusion_compactSupportTopology
        compactIsotopyStabilizer_le_inf)

end TauCeti.SmoothTwoForm.IsSymplectic
