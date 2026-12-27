/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer.Topology
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.HomotopySmoothing
import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.PathSmoothing
import TauCeti.Topology.Homotopy.Path

/-!
# Continuous paths and homotopies in `Symp_(c,0)` have smooth representatives

Let `σ` be a symplectic form on a σ-compact manifold `M`, which need not be compact. The group
`Symp_(c,0)(M, σ)` of endpoints of compactly supported symplectic isotopies
(`TauCeti.SmoothForm.compactIsotopyStabilizer σ`) carries the inductive limit topology of
`Diffeomorph.compactSupportTopology`. This file proves that every continuous path in this group from
the identity is homotopic, with both ends fixed, to the path traced by a smooth symplectic isotopy
which is the identity outside one compact set and is stationary near both time ends
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic_compactIsotopyStabilizer`).

Two such isotopies with the same end are homotopic, with fixed ends, as continuous paths in
`Symp_(c,0)(M, σ)` exactly when they are homotopic through smooth symplectic isotopies which are the
identity outside one compact set
(`TauCeti.SmoothTwoForm.IsSymplectic.path_homotopic_iff_exists_homotopicWith`).
In particular continuously homotopic isotopies have the same compactly supported flux, by
`TauCeti.Diffeotopy.HomotopicWith.compactFlux_eq`.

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
`Symp_(c,0)(M, σ)`, and it is continuous there because its support stays in `K`. The comparison of
homotopies is reduced in the same way to the group of the symplectomorphisms equal to the identity
outside `K`, where it is
`TauCeti.SmoothTwoForm.IsSymplectic.path_homotopic_iff_homotopicWith_of_isCompact`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.mem_compactIsotopyStabilizer_of_joined`: a symplectomorphism
  joined to the identity among those equal to the identity outside a compact set lies in
  `Symp_(c,0)(M, σ)`.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic_compactIsotopyStabilizer`:
  continuous paths in `Symp_(c,0)(M, σ)` are homotopic to smooth, compactly supported, collared
  symplectic isotopies.
* `TauCeti.SmoothTwoForm.IsSymplectic.path_homotopic_iff_exists_homotopicWith`:
  two smooth isotopies in `Symp_(c,0)(M, σ)` are homotopic through smooth isotopies with common
  compact support exactly when their paths are homotopic.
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
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.FixingSubgroupWeakWhitney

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
    (Diffeotopy.mem_sliceSubgroup_fixingSubgroup_iff.1
      (Diffeotopy.mem_sliceSubgroup.2 fun t ↦ hp t ▸ (p t).val.property))
    fun t ↦ hp t ▸ Subgroup.mem_subgroupOf.1 (p t).property

-- The statement above only involves the weak Whitney topology, so the inductive limit topology is
-- opened only here.
open scoped TauCeti.DiffeomorphCompactSupport

variable [SigmaCompactSpace M]

/-- Let `K ⊆ M` be compact. If two paths among the symplectomorphisms equal to the identity outside
`K`, continuous for the weak Whitney topology, are homotopic there with fixed ends, then as paths in
`Symp_(c,0)(M, σ)` they are homotopic for the inductive limit topology. -/
private theorem path_homotopic_compactIsotopyStabilizer (hσ : σ.IsSymplectic)
    {K : Set M} (hK : IsCompact K)
    {g' : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ)} {p' q' : Path 1 g'}
    (h : p'.Homotopic q') {g : SmoothForm.compactIsotopyStabilizer σ} {p q : Path 1 g}
    (hp : ∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = (p' t).val.val)
    (hq : ∀ t, (q t : M ≃ₘ⟮I, I⟯ M) = (q' t).val.val) : p.Homotopic q := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨F⟩ := h
  -- Every value of the homotopy is joined to the identity, so it lies in `Symp_(c,0)`.
  have hF (x : unitInterval × unitInterval) :
      (F x).val.val ∈ SmoothForm.compactIsotopyStabilizer σ :=
    hσ.mem_compactIsotopyStabilizer_of_joined hK ((F.eval x.1).mem_pathComponent x.2)
  refine ⟨{
    toFun := fun x ↦ ⟨(F x).val.val, hF x⟩
    continuous_toFun := Diffeomorph.continuous_compactSupportTopology_of_forall_mem_fixingSubgroup
      hK (fun x ↦ (F x).val.property)
      (Diffeomorph.continuous_fixingSubgroup_iff.1 (continuous_subtypeVal.comp F.continuous))
    map_zero_left := fun t ↦ by ext; simp [hp]
    map_one_left := fun t ↦ by ext; simp [hq]
    prop' := fun s t ht ↦ ?_ }⟩
  exact Subtype.ext ((congrArg (fun h ↦ h.val.val) (F.eq_fst s ht)).trans (hp t).symm)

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
  have hle := SmoothForm.compactIsotopyStabilizer_le_inf_compactSupportSubgroup (σ := σ)
  -- The path runs in the group of the symplectomorphisms equal to the identity outside some `K`.
  obtain ⟨K, hK, g', γ', hg', hγ'⟩ :=
    Diffeomorph.exists_path_subgroupOf_fixingSubgroup (le_inf_iff.1 hle).2 (le_inf_iff.1 hle).1 γ
  obtain ⟨Φ, p, hΦ, hp, h⟩ := hσ.exists_diffeotopy_path_homotopic_of_isCompact hK γ'
  -- The path of `Φ` runs in `Symp_(c,0)`, where it is continuous since its support stays in `K`.
  let p' : Path 1 g :=
    { toFun := fun t ↦ ⟨(p t).val.val,
        hσ.mem_compactIsotopyStabilizer_of_joined hK (p.mem_pathComponent t)⟩
      continuous_toFun :=
        Diffeomorph.continuous_compactSupportTopology_of_forall_mem_fixingSubgroup hK
          (fun t ↦ (p t).val.property)
          (Diffeomorph.continuous_fixingSubgroup_iff.1 (continuous_subtypeVal.comp p.continuous))
      source' := by ext; simp
      target' := by ext; simp [hg'] }
  exact ⟨Φ, p', hΦ, ⟨K, hK, Diffeotopy.mem_sliceSubgroup_fixingSubgroup_iff.1
    (Diffeotopy.mem_sliceSubgroup.2 fun t ↦ hp t ▸ (p t).val.property)⟩, hp,
    hσ.path_homotopic_compactIsotopyStabilizer hK h (fun t ↦ (hγ' t).symm) fun _ ↦ rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- A path in `Symp_(c,0)(M, σ)`, continuous for the inductive limit topology, all of whose points
are the identity outside `K` is a path among the symplectomorphisms equal to the identity outside
`K`, continuous for the weak Whitney topology. -/
private theorem exists_path_subgroupOf_fixingSubgroup_of_forall_mem {K : Set M}
    {g : SmoothForm.compactIsotopyStabilizer σ} (p : Path 1 g)
    (hpK : ∀ t, (p t : M ≃ₘ⟮I, I⟯ M) ∈ Diffeomorph.fixingSubgroup Kᶜ)
    {g' : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ)} (hg' : g'.val.val = g) :
    ∃ p' : Path 1 g', ∀ t, (p' t).val.val = p t := by
  have hc : Continuous fun t ↦ (p t : M ≃ₘ⟮I, I⟯ M).toContMDiffMap :=
    Diffeomorph.continuous_compactSupportTopology_toContMDiffMap.comp p.continuous
  exact ⟨{
    toFun := fun t ↦ ⟨⟨p t, hpK t⟩, (le_inf_iff.1
      SmoothForm.compactIsotopyStabilizer_le_inf_compactSupportSubgroup).1 (p t).property⟩
    continuous_toFun := (Diffeomorph.continuous_fixingSubgroup_iff.2 hc).subtype_mk _
    source' := by ext; simp
    target' := by ext; simp [hg'] }, fun _ ↦ rfl⟩

/-- **Isotopies in `Symp_(c,0)` are smoothly homotopic exactly when they are continuously
homotopic.** Let `σ` be a symplectic form on a σ-compact manifold `M`, which need not be compact,
and let `Φ` and `Ψ` be smooth isotopies tracing paths `p` and `q` from the identity to `g` in
`Symp_(c,0)(M, σ)`, continuous for the inductive limit topology. Then `p` and `q` are homotopic in
`Symp_(c,0)(M, σ)`, with fixed ends, exactly when `Φ` and `Ψ` are homotopic, with fixed ends,
through smooth isotopies preserving `σ` and equal to the identity outside one compact set. If `Φ`
and `Ψ` are stationary near both time ends, the smooth homotopy can be chosen stationary there too
(`TauCeti.Diffeotopy.HomotopicWith.collaredHomotopicWith`). -/
theorem path_homotopic_iff_exists_homotopicWith (hσ : σ.IsSymplectic)
    {Φ Ψ : Diffeotopy I ∞ M} {g : SmoothForm.compactIsotopyStabilizer σ} {p q : Path 1 g}
    (hp : ∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = Φ.timeSlice t)
    (hq : ∀ t, (q t : M ≃ₘ⟮I, I⟯ M) = Ψ.timeSlice t) :
    p.Homotopic q ↔ ∃ K, IsCompact K ∧ Diffeotopy.HomotopicWith
      (SmoothForm.diffeomorphStabilizer σ ⊓ Diffeomorph.fixingSubgroup Kᶜ) Φ Ψ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hle := le_inf_iff.1
    (SmoothForm.compactIsotopyStabilizer_le_inf_compactSupportSubgroup (σ := σ))
  constructor
  · -- The homotopy has common compact support `K`, so it is a homotopy in the group of `K`.
    rintro ⟨F⟩
    obtain ⟨⟨K, hK, hFK⟩, hFc⟩ :=
      (Diffeomorph.continuous_compactSupportTopology_iff_exists_isCompact
        fun x ↦ Diffeomorph.mem_compactSupportSubgroup.1 (hle.2 (F x).property)).1 F.continuous
    obtain ⟨g', hg'⟩ : ∃ g' : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
        (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ), g'.val.val = g :=
      ⟨⟨⟨g, by simpa using hFK (0, 1)⟩, hle.1 g.property⟩, rfl⟩
    obtain ⟨p', hp'⟩ := exists_path_subgroupOf_fixingSubgroup_of_forall_mem p
      (fun t ↦ by simpa using hFK (0, t)) hg'
    obtain ⟨q', hq'⟩ := exists_path_subgroupOf_fixingSubgroup_of_forall_mem q
      (fun t ↦ by simpa using hFK (1, t)) hg'
    refine ⟨K, hK, (hσ.path_homotopic_iff_homotopicWith_of_isCompact hK
      (fun t ↦ (hp' t).trans (hp t)) fun t ↦ (hq' t).trans (hq t)).1 ⟨{
        toFun := fun x ↦ ⟨⟨F x, hFK x⟩, hle.1 (F x).property⟩
        continuous_toFun := (Diffeomorph.continuous_fixingSubgroup_iff.2 hFc).subtype_mk _
        map_zero_left := fun t ↦ Subtype.ext (Subtype.ext (by simp [hp']))
        map_one_left := fun t ↦ Subtype.ext (Subtype.ext (by simp [hq']))
        prop' := fun s t ht ↦ Subtype.ext (Subtype.ext ?_) }⟩⟩
    exact (congrArg Subtype.val (F.eq_fst s ht)).trans (hp' t).symm
  · -- Both paths run in the group of `K`, where they are homotopic.
    rintro ⟨K, hK, h⟩
    have hΦ := Diffeotopy.mem_sliceSubgroup.1 h.mem_sliceSubgroup_left
    have hΨ := Diffeotopy.mem_sliceSubgroup.1 h.mem_sliceSubgroup_right
    obtain ⟨g', hg'⟩ : ∃ g' : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
        (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ), g'.val.val = g :=
      ⟨⟨⟨g, p.target ▸ hp 1 ▸ (hΦ 1).2⟩, hle.1 g.property⟩, rfl⟩
    obtain ⟨p', hp'⟩ := exists_path_subgroupOf_fixingSubgroup_of_forall_mem p
      (fun t ↦ hp t ▸ (hΦ t).2) hg'
    obtain ⟨q', hq'⟩ := exists_path_subgroupOf_fixingSubgroup_of_forall_mem q
      (fun t ↦ hq t ▸ (hΨ t).2) hg'
    exact hσ.path_homotopic_compactIsotopyStabilizer hK
      ((hσ.path_homotopic_iff_homotopicWith_of_isCompact hK
        (fun t ↦ (hp' t).trans (hp t)) fun t ↦ (hq' t).trans (hq t)).2 h)
      (fun t ↦ (hp' t).symm) fun t ↦ (hq' t).symm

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
    obtain ⟨K, hK, g', γ', hg', -⟩ :=
      Diffeomorph.exists_path_subgroupOf_fixingSubgroup inf_le_right inf_le_left γ
    rw [Subgroup.coe_subtype, ← hg']
    exact hσ.mem_compactIsotopyStabilizer_of_joined hK ⟨γ'⟩
  · have := SmoothForm.pathConnectedSpace_compactIsotopyStabilizer (σ := σ)
    refine ⟨⟨φ, SmoothForm.compactIsotopyStabilizer_le_inf_compactSupportSubgroup hφ⟩, ?_, rfl⟩
    rw [Subgroup.coe_pathComponentOne, mem_pathComponent_iff]
    exact (PathConnectedSpace.joined 1 (⟨φ, hφ⟩ : SmoothForm.compactIsotopyStabilizer σ)).map
      (Diffeomorph.continuous_inclusion_compactSupportTopology
        SmoothForm.compactIsotopyStabilizer_le_inf_compactSupportSubgroup)

end TauCeti.SmoothTwoForm.IsSymplectic
