/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Continuity
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Semisimple.Restriction

/-!
# Gluing attached Galois representations on open normal subgroups

Let `F` be a number field, `K` a Hausdorff topological field, and `M`, `M'` finite-dimensional
`K`-vector spaces carrying their `K`-module topologies (`IsModuleTopology K M`,
`IsModuleTopology K M'`). Suppose `ρ₀` on a normal subgroup `N₀ ≤ G_F` and `ρ T` (`T : ℕ`) on
normal subgroups `N T ≤ G_F` are continuous representations over `K` attached
(`TauCeti.ContinuousRep.IsAttached`) to the same polynomial system `P` along the subgroup
inclusions (which automatically implies that `N₀` and each `N T` are open in `G_F`).

* `TauCeti.ContinuousRep.IsAttached.exists_equiv_on_inf`: over a Hausdorff topological field `K`,
  two attached representations on normal subgroups `N₀` and `N₁` on finite-dimensional spaces
  carrying the `K`-module topology have equivalent restrictions to `N₀ ⊓ N₁`, by Clifford
  restriction of semisimplicity (`Representation.isSemisimpleRepresentation_comp_inclusion`),
  equality of Frobenius characteristic polynomials
  (`TauCeti.ContinuousRep.IsAttached.charpoly_eq`), and Brauer–Nesbitt
  (`Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation`).
* `TauCeti.ContinuousRep.IsAttached.of_locally_equiv`: a continuous semisimple representation `R`
  of `G_F` that is equivalent on each `N T` to `ρ T` is attached to `P`, provided every Frobenius
  datum has its Frobenius element in some `N T`.
* `TauCeti.ContinuousRep.IsAttached.exists_isAttached_of_open_subgroups`: over a Hausdorff
  topological field `K` and a finite-dimensional space `M` carrying the `K`-module topology, if a
  set `I ⊆ G_F` forces every subgroup containing `I` to meet every coset of `N₀`, every conjugate
  of every `s ∈ I` lies in every `N T` and is killed by `ρ T`, and every Frobenius datum has its
  Frobenius element in some `N T`, then `ρ₀` extends to a continuous representation `R` of `G_F`
  attached to `P` with `R.toRepresentation.comp N₀.subtype = ρ₀.toRepresentation`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.exists_equiv_on_inf`: attached representations on normal
  subgroups are equivalent on their intersection.
* `TauCeti.ContinuousRep.IsAttached.of_locally_equiv`: local equivalence on subgroups covering all
  Frobenius data implies attachment on `G_F`.
* `TauCeti.ContinuousRep.IsAttached.exists_isAttached_of_open_subgroups`: gluing attached
  representations on normal subgroups to an attached representation of `G_F` extending `ρ₀`.

## Provenance

Adapted and generalized from `New.GaloisRep.Attached.exists_conj_on_inf`,
`New.GaloisRep.attached_of_locally_conj`, and `New.GaloisRep.exists_attached_of_open_subgroups` in
`src/Lib/GaloisRep/Main/OddRank.lean` of `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep.IsAttached

open GaloisRep

variable {F K M M' : Type*} [Field F] [NumberField F]
  [Field K] [TopologicalSpace K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [AddCommGroup M'] [Module K M'] [FiniteDimensional K M'] [TopologicalSpace M']
  {P : HeightOneSpectrum (𝓞 F) → K[X]}

/-- A continuous semisimple representation `R` of `G_F` that is equivalent on each subgroup `N T`
to a representation `ρ T` attached to `P` along `(N T).subtype` is attached to `P` on `G_F`,
provided every Frobenius datum has its Frobenius element in some `N T`. -/
theorem of_locally_equiv {N : ℕ → Subgroup (Field.absoluteGaloisGroup F)}
    {ρ : (T : ℕ) → ContinuousRep (N T) K M}
    (hρ : ∀ T : ℕ, (ρ T).IsAttached P (N T).subtype)
    {R : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    (hR_ss : R.toRepresentation.IsSemisimpleRepresentation)
    (hR_equiv : ∀ T : ℕ,
      Nonempty (Representation.Equiv (R.toRepresentation.comp (N T).subtype)
        (ρ T).toRepresentation))
    (h_frob : ∀ y : FrobeniusDatum F, ∃ T : ℕ, y.frob ∈ N T) :
    R.IsAttached P id := by
  refine ⟨hR_ss, IsOpenMap.id, fun U hU ↦ mem_mostFrobenii_iff.mpr fun V hV hV_ne ↦ ?_⟩
  obtain ⟨y, -, hyV⟩ :=
    hV.exists_frobeniusDatum_mem hV_ne (Eventually.of_forall fun _ ↦ _root_.trivial)
  obtain ⟨T, hyN⟩ := h_frob y
  have hNT_open : IsOpen (N T : Set (Field.absoluteGaloisGroup F)) := by
    simpa only [Subgroup.coe_subtype, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq] using
      (hρ T).isOpenMap.isOpen_range
  obtain ⟨O, hO, hO_open, hO_ne, hO_ev⟩ := mem_mostFrobenii_iff.mp ((hρ T).eventually_coeff_mem hU)
    (V ∩ N T) (hV.inter hNT_open) ⟨y.frob, hyV, hyN⟩
  obtain ⟨e⟩ := hR_equiv T
  refine ⟨O, hO.trans Set.inter_subset_left, hO_open, hO_ne,
    hO_ev.mono fun w hw d hdw hdO x hx i ↦ ?_⟩
  subst hx
  have hdN : d.frob ∈ N T := (hO hdO).right
  have hcp : (R d.frob).charpoly = (ρ T ⟨d.frob, hdN⟩).charpoly := by
    simpa only [ContinuousRep.coe_toRepresentation, MonoidHom.comp_apply,
      Subgroup.coe_subtype] using e.charpoly_apply_eq ⟨d.frob, hdN⟩
  rw [hcp]
  exact hw d hdw hdO ⟨d.frob, hdN⟩ rfl i

variable [IsTopologicalRing K] [T2Space K] [IsModuleTopology K M] [IsModuleTopology K M']

/-- Two continuous representations on normal subgroups `N₀` and `N₁` of `G_F`, on finite-dimensional
spaces carrying the `K`-module topology over a Hausdorff topological field `K`, that are attached
to the same polynomial system `P` have equivalent restrictions to `N₀ ⊓ N₁`. -/
theorem exists_equiv_on_inf {N₀ N₁ : Subgroup (Field.absoluteGaloisGroup F)}
    [N₀.Normal] [N₁.Normal]
    {ρ₀ : ContinuousRep N₀ K M} {ρ₁ : ContinuousRep N₁ K M'}
    (hρ₀ : ρ₀.IsAttached P N₀.subtype) (hρ₁ : ρ₁.IsAttached P N₁.subtype) :
    Nonempty (Representation.Equiv
      (ρ₀.toRepresentation.comp (Subgroup.inclusion (inf_le_left : N₀ ⊓ N₁ ≤ N₀)))
      (ρ₁.toRepresentation.comp (Subgroup.inclusion (inf_le_right : N₀ ⊓ N₁ ≤ N₁)))) := by
  have : ρ₀.toRepresentation.IsSemisimpleRepresentation := hρ₀.isSemisimple
  have : ρ₁.toRepresentation.IsSemisimpleRepresentation := hρ₁.isSemisimple
  have := Representation.isSemisimpleRepresentation_comp_inclusion
    (inf_le_left : N₀ ⊓ N₁ ≤ N₀) ρ₀.toRepresentation
  have := Representation.isSemisimpleRepresentation_comp_inclusion
    (inf_le_right : N₀ ⊓ N₁ ≤ N₁) ρ₁.toRepresentation
  exact Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation _ _ fun x ↦ by
    simpa only [MonoidHom.comp_apply, ContinuousRep.coe_toRepresentation] using
      hρ₀.charpoly_eq hρ₁ (x := Subgroup.inclusion inf_le_left x)
        (x' := Subgroup.inclusion inf_le_right x)
        (by simp only [Subgroup.coe_subtype, Subgroup.coe_inclusion])

open Subgroup _root_.QuotientGroup in
/-- **Gluing attached representations on open normal subgroups.** Over a Hausdorff topological
field `K`, let `M` be a finite-dimensional `K`-vector space carrying the `K`-module topology, and
let `ρ₀` on a normal subgroup `N₀ ≤ G_F` and `ρ T` on normal subgroups `N T ≤ G_F` be attached to
`P` along the subgroup inclusions. If a set `I ⊆ G_F` forces every subgroup containing `I` to meet
every coset of `N₀`, every conjugate of every `s ∈ I` lies in every `N T` and is killed by `ρ T`,
and every Frobenius datum has its Frobenius element in some `N T`, then `ρ₀` extends to a
continuous representation `R` of `G_F` attached to `P` with
`R.toRepresentation.comp N₀.subtype = ρ₀.toRepresentation`. -/
theorem exists_isAttached_of_open_subgroups
    {N₀ : Subgroup (Field.absoluteGaloisGroup F)} [N₀.Normal]
    {ρ₀ : ContinuousRep N₀ K M} (hρ₀ : ρ₀.IsAttached P N₀.subtype)
    {N : ℕ → Subgroup (Field.absoluteGaloisGroup F)} [∀ T : ℕ, (N T).Normal]
    {ρ : (T : ℕ) → ContinuousRep (N T) K M}
    (hρ : ∀ T : ℕ, (ρ T).IsAttached P (N T).subtype)
    {I : Set (Field.absoluteGaloisGroup F)}
    (h_gen : ∀ H : Subgroup (Field.absoluteGaloisGroup F),
      I ⊆ H → ∀ g : Field.absoluteGaloisGroup F, ∃ h ∈ H, g * h ∈ N₀)
    (h_kill : ∀ s ∈ I, ∀ (c : Field.absoluteGaloisGroup F) (T : ℕ),
      ∃ h_mem : c * s * c⁻¹ ∈ N T, ρ T ⟨c * s * c⁻¹, h_mem⟩ = 1)
    (h_frob : ∀ y : FrobeniusDatum F, ∃ T : ℕ, y.frob ∈ N T) :
    ∃ R : ContinuousRep (Field.absoluteGaloisGroup F) K M,
      R.IsAttached P id ∧ R.toRepresentation.comp N₀.subtype = ρ₀.toRepresentation := by
  let Ksub := (⨅ T : ℕ, (ρ T).toRepresentation.ker.map (N T).subtype).normalCore
  let e (T : ℕ) := Classical.choice (hρ₀.exists_equiv_on_inf (hρ T))
  have hKsub (T) {x} (hx : x ∈ Ksub) : ∃ h : x ∈ N T, (ρ T).toRepresentation ⟨x, h⟩ = 1 := by
    obtain ⟨y', hy', rfl⟩ := Subgroup.mem_map.mp (Subgroup.mem_iInf.mp (normalCore_le _ hx) T)
    exact ⟨y'.property, MonoidHom.mem_ker.mp hy'⟩
  choose σ σ_mem mul_σ_mem using h_gen Ksub fun s hs ↦ by
    simp only [SetLike.mem_coe, Ksub, normalCore_eq_iInf_comap_conj, Subgroup.mem_iInf,
      Subgroup.mem_comap]; intro c T; obtain ⟨hm, h1⟩ := h_kill s hs c T
    exact Subgroup.mem_map.mpr ⟨⟨c * s * c⁻¹, hm⟩, by simpa [MonoidHom.mem_ker] using h1, rfl⟩
  have hsup : N₀ ⊔ Ksub = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    simpa [mul_assoc] using mul_mem (mem_sup_left (mul_σ_mem g)) (mem_sup_right (inv_mem (σ_mem g)))
  let q := (mk' Ksub).comp N₀.subtype
  have hq := TauCeti.QuotientGroup.mk'_comp_subtype_surjective_of_sup_eq_top hsup
  have hρ₀_triv : Representation.IsTrivial (ρ₀.toRepresentation.comp q.ker.subtype) := ⟨fun y ↦ by
    obtain ⟨hy0, h1⟩ := hKsub 0 (by simpa only [q, MonoidHom.mem_ker, MonoidHom.comp_apply,
      coe_subtype, mk'_apply, eq_one_iff] using y.property)
    let z : ↥(N₀ ⊓ N 0) := ⟨y.val.val, y.val.property, hy0⟩
    simpa only [MonoidHom.comp_apply, coe_subtype, Module.End.one_eq_id,
      (Subtype.ext (coe_inclusion inf_le_left z) : _ = y.val)] using MonoidHom.mem_ker.mp
      ((SetLike.ext_iff.mp (e 0).ker_eq z).mpr (by simpa only [MonoidHom.mem_ker,
        MonoidHom.comp_apply, (Subtype.ext (coe_inclusion inf_le_right z) : _ = ⟨_, hy0⟩)]
        using h1))⟩
  let R_rep : Representation K _ M := (ρ₀.toRepresentation.ofSurjective q hq).comp (mk' Ksub)
  have hR_comp : R_rep.comp N₀.subtype = ρ₀.toRepresentation :=
    (MonoidHom.comp_assoc _ _ _).trans (ρ₀.toRepresentation.ofSurjective_comp q hq)
  have hR_ss := (Representation.isSemisimpleRepresentation_iff_comp_subtype_of_sup_eq_top R_rep
    hsup fun k hk ↦ by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, mk'_apply,
      (eq_one_iff k).mpr hk, map_one]).mpr (hR_comp ▸ hρ₀.isSemisimple)
  let R := ofEqOnOpenSubgroup R_rep (by simpa only [coe_subtype, Subtype.range_coe_subtype,
    SetLike.setOfPred_mem_eq] using hρ₀.isOpenMap.isOpen_range) ρ₀ hR_comp
  refine ⟨R, of_locally_equiv hρ (by rwa [toRepresentation_ofEqOnOpenSubgroup])
    (fun T ↦ ⟨Representation.Equiv.mk (e T).toLinearEquiv fun g ↦ LinearMap.ext fun v ↦ ?_⟩) h_frob,
    by rwa [toRepresentation_ofEqOnOpenSubgroup]⟩
  obtain ⟨hσT, hσ1⟩ := hKsub T (σ_mem g)
  let z : ↥(N₀ ⊓ N T) := ⟨g.val * σ g, mul_σ_mem g, mul_mem g.property hσT⟩
  have hmk : mk' Ksub g = q ⟨_, mul_σ_mem g⟩ := by simpa only [q, MonoidHom.comp_apply,
    coe_subtype, mk'_apply] using QuotientGroup.eq.mpr (by simpa [mul_assoc] using σ_mem g)
  have hmul : (ρ T).toRepresentation ⟨_, z.property.right⟩ = (ρ T).toRepresentation g := by
    rw [(Subtype.ext rfl : (⟨_, z.property.right⟩ : N T) = g * ⟨σ g, hσT⟩), map_mul, hσ1, mul_one]
  simpa only [R, LinearMap.comp_apply, MonoidHom.comp_apply, coe_subtype, coe_ofEqOnOpenSubgroup,
    toRepresentation_ofEqOnOpenSubgroup, coe_toRepresentation, R_rep, hmk, hmul,
    Representation.ofSurjective_apply,
    (Subtype.ext (coe_inclusion inf_le_left z) : _ = ⟨_, mul_σ_mem g⟩),
    (Subtype.ext (coe_inclusion inf_le_right z) : _ = ⟨_, z.property.right⟩)] using
    LinearMap.congr_fun ((e T).isIntertwining' z) v

end TauCeti.ContinuousRep.IsAttached
