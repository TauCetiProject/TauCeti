/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic
import TauCeti.RepresentationTheory.Semisimple.Restriction
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Gluing attached Galois representations on open normal subgroups

Let `F` be a number field and `K` a Hausdorff topological field. Suppose `ρ₀` on a normal subgroup
`N₀ ≤ G_F` and `ρ T` (`T : ℕ`) on open normal subgroups `N T ≤ G_F` are continuous
finite-dimensional representations over `K` attached (`TauCeti.ContinuousRep.IsAttached`) to the
same polynomial system `P` along the subgroup inclusions.

* `TauCeti.ContinuousRep.IsAttached.exists_equiv_on_inf`: two attached representations on normal
  subgroups `N₀` and `N₁` have equivalent restrictions to `N₀ ⊓ N₁`, by Clifford restriction of
  semisimplicity (`Representation.isSemisimpleRepresentation_comp_inclusion`), equality of
  Frobenius characteristic polynomials (`TauCeti.ContinuousRep.IsAttached.charpoly_eq`), and
  Brauer–Nesbitt (`Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation`).
* `TauCeti.ContinuousRep.IsAttached.of_locally_equiv`: a continuous semisimple representation `R`
  of `G_F` that is equivalent on each open `N T` to `ρ T` is attached to `P`, provided every
  Frobenius datum has its Frobenius element in some `N T`.
* `TauCeti.ContinuousRep.IsAttached.exists_isAttached_of_open_subgroups`: if a set `I ⊆ G_F`
  forces every subgroup containing `I` to meet every coset of `N₀`, every conjugate of every
  `s ∈ I` lies in every `N T` and is killed by `ρ T`, and every Frobenius datum has its Frobenius
  element in some `N T`, then there is a continuous representation of `G_F` attached to `P`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.exists_equiv_on_inf`: attached representations on normal
  subgroups are equivalent on their intersection.
* `TauCeti.ContinuousRep.IsAttached.of_locally_equiv`: local equivalence on open subgroups covering
  all Frobenius data implies attachment on `G_F`.
* `TauCeti.ContinuousRep.IsAttached.exists_isAttached_of_open_subgroups`: gluing attached
  representations on open normal subgroups to an attached representation of `G_F`.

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

/-- A continuous semisimple representation `R` of `G_F` that is equivalent on each open subgroup
`N T` to a representation `ρ T` attached to `P` is attached to `P` on `G_F`, provided every
Frobenius datum has its Frobenius element in some `N T`. -/
theorem of_locally_equiv {N : ℕ → Subgroup (Field.absoluteGaloisGroup F)}
    (N_open : ∀ T : ℕ, IsOpen (N T : Set (Field.absoluteGaloisGroup F)))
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
  obtain ⟨O, hO, hO_open, hO_ne, hO_ev⟩ := mem_mostFrobenii_iff.mp ((hρ T).eventually_coeff_mem hU)
    (V ∩ N T) (hV.inter (N_open T)) ⟨y.frob, hyV, hyN⟩
  obtain ⟨e⟩ := hR_equiv T
  refine ⟨O, hO.trans Set.inter_subset_left, hO_open, hO_ne,
    hO_ev.mono fun w hw d hdw hdO x hx i ↦ ?_⟩
  subst hx
  have hdN : d.frob ∈ N T := (hO hdO).right
  have hcp : (R d.frob).charpoly = (ρ T ⟨d.frob, hdN⟩).charpoly :=
    e.charpoly_apply_eq ⟨d.frob, hdN⟩
  rw [hcp]
  exact hw d hdw hdO ⟨d.frob, hdN⟩ rfl i

variable [IsTopologicalRing K] [T2Space K] [IsModuleTopology K M] [IsModuleTopology K M']

/-- Two continuous representations on normal subgroups `N₀` and `N₁` of `G_F` attached to the same
polynomial system `P` have equivalent restrictions to `N₀ ⊓ N₁`. -/
theorem exists_equiv_on_inf {N₀ N₁ : Subgroup (Field.absoluteGaloisGroup F)}
    [N₀.Normal] [N₁.Normal]
    {ρ₀ : ContinuousRep N₀ K M} {ρ₁ : ContinuousRep N₁ K M'}
    (hρ₀ : ρ₀.IsAttached P N₀.subtype) (hρ₁ : ρ₁.IsAttached P N₁.subtype) :
    Nonempty (Representation.Equiv
      (ρ₀.toRepresentation.comp (Subgroup.inclusion (inf_le_left : N₀ ⊓ N₁ ≤ N₀)))
      (ρ₁.toRepresentation.comp (Subgroup.inclusion (inf_le_right : N₀ ⊓ N₁ ≤ N₁)))) := by
  have : ρ₀.toRepresentation.IsSemisimpleRepresentation := hρ₀.isSemisimple
  have : ρ₁.toRepresentation.IsSemisimpleRepresentation := hρ₁.isSemisimple
  have := Representation.isSemisimpleRepresentation_comp_inclusion ρ₀.toRepresentation
    (inf_le_left : N₀ ⊓ N₁ ≤ N₀)
  have := Representation.isSemisimpleRepresentation_comp_inclusion ρ₁.toRepresentation
    (inf_le_right : N₀ ⊓ N₁ ≤ N₁)
  exact Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation _ _ fun _ ↦
    hρ₀.charpoly_eq hρ₁ rfl

/-- **Gluing attached representations on open normal subgroups.** Let `ρ₀` on a normal subgroup
`N₀ ≤ G_F` and `ρ T` on open normal subgroups `N T ≤ G_F` be attached to `P` along the subgroup
inclusions. If a set `I ⊆ G_F` forces every subgroup containing `I` to meet every coset of `N₀`,
every conjugate of every `s ∈ I` lies in every `N T` and is killed by `ρ T`, and every Frobenius
datum has its Frobenius element in some `N T`, then there is a continuous representation of `G_F`
attached to `P`. -/
theorem exists_isAttached_of_open_subgroups
    {N₀ : Subgroup (Field.absoluteGaloisGroup F)} [N₀.Normal]
    {ρ₀ : ContinuousRep N₀ K M} (hρ₀ : ρ₀.IsAttached P N₀.subtype)
    {N : ℕ → Subgroup (Field.absoluteGaloisGroup F)} [∀ T : ℕ, (N T).Normal]
    (N_open : ∀ T : ℕ, IsOpen (N T : Set (Field.absoluteGaloisGroup F)))
    {ρ : (T : ℕ) → ContinuousRep (N T) K M}
    (hρ : ∀ T : ℕ, (ρ T).IsAttached P (N T).subtype)
    {I : Set (Field.absoluteGaloisGroup F)}
    (h_gen : ∀ H : Subgroup (Field.absoluteGaloisGroup F),
      I ⊆ H → ∀ g : Field.absoluteGaloisGroup F, ∃ h ∈ H, g * h ∈ N₀)
    (h_kill : ∀ s ∈ I, ∀ (c : Field.absoluteGaloisGroup F) (T : ℕ),
      ∃ h_mem : c * s * c⁻¹ ∈ N T, ρ T ⟨c * s * c⁻¹, h_mem⟩ = 1)
    (h_frob : ∀ y : FrobeniusDatum F, ∃ T : ℕ, y.frob ∈ N T) :
    ∃ R : ContinuousRep (Field.absoluteGaloisGroup F) K M, R.IsAttached P id := by
  let Ksub : Subgroup (Field.absoluteGaloisGroup F) :=
    (⨅ T : ℕ, (ρ T).toRepresentation.asGroupHom.ker.map (N T).subtype).normalCore
  let e (T : ℕ) := Classical.choice (hρ₀.exists_equiv_on_inf (hρ T))
  have h_equiv_on (T : ℕ) (g : N T) (y : Field.absoluteGaloisGroup F) (hy : y ∈ Ksub)
      (hgy : (g : Field.absoluteGaloisGroup F) * y ∈ N₀) (v : M) :
      e T (ρ₀ ⟨(g : Field.absoluteGaloisGroup F) * y, hgy⟩ v) = ρ T g (e T v) := by
    obtain ⟨y', hy'_ker, hy'_eq⟩ := Subgroup.mem_iInf.mp (Subgroup.normalCore_le _ hy) T
    have hgy_mem : (g : Field.absoluteGaloisGroup F) * y ∈ N T := hy'_eq ▸ (g * y').property
    have hmul : ρ T g = ρ T ⟨_, hgy_mem⟩ := by
      have h1 : ρ T y' = 1 := Units.ext_iff.mp (MonoidHom.mem_ker.mp hy'_ker)
      rw [(Subtype.ext (by simp [← hy'_eq]) : (⟨_, hgy_mem⟩ : N T) = g * y'), map_mul, h1, mul_one]
    rw [hmul]
    exact LinearMap.congr_fun ((e T).isIntertwining' ⟨_, hgy, hgy_mem⟩) v
  choose σ σ_mem mul_σ_mem using h_gen Ksub fun s hs c ↦ Subgroup.mem_iInf.mpr fun T ↦ by
    obtain ⟨h_mem, h_one⟩ := h_kill s hs c T; exact ⟨⟨c * s * c⁻¹, h_mem⟩, Units.ext h_one, rfl⟩
  have hρ₀_kills (y : N₀) (hy : (y : Field.absoluteGaloisGroup F) ∈ Ksub) :
      ρ₀.toRepresentation.asGroupHom y = 1 := by
    refine Units.ext (LinearMap.ext fun v ↦ (e 0).toLinearEquiv.injective ?_)
    have h1y : ((1 : N 0) : Field.absoluteGaloisGroup F) * y ∈ N₀ := by simp
    have h_eq := h_equiv_on 0 1 y hy h1y v
    rw [(Subtype.ext (one_mul _) : (⟨_, h1y⟩ : N₀) = y), map_one, one_apply_eq_self] at h_eq
    rw [Representation.asGroupHom_apply, Units.val_one, one_apply_eq_self]
    exact h_eq
  obtain ⟨R_hom, hR_apply, hR_eq⟩ :=
    MonoidHom.exists_eq_of_mul_mem ρ₀.toRepresentation.asGroupHom σ_mem mul_σ_mem hρ₀_kills
  let R_rep : Representation K _ M := (Units.coeHom (Module.End K M)).comp R_hom
  have hR_eq_rep (x : N₀) : R_rep x = ρ₀ x := congrArg Units.val (hR_eq x).symm
  have hR_apply_rep (g) : R_rep g = ρ₀ ⟨g * σ g, mul_σ_mem g⟩ := congrArg Units.val (hR_apply g)
  have hR_ss : R_rep.IsSemisimpleRepresentation :=
    (N₀.subtype.isSemisimpleRepresentation_comp_iff_of_range_subset R_rep fun _ ⟨g, hg⟩ ↦
      ⟨⟨g * σ g, mul_σ_mem g⟩, by rw [← hg, MonoidHom.comp_apply, Subgroup.coe_subtype,
        hR_eq_rep, hR_apply_rep]⟩).mp
      ((MonoidHom.ext hR_eq_rep : R_rep.comp N₀.subtype = ρ₀.toRepresentation) ▸ hρ₀.isSemisimple)
  have : ContinuousAdd M := IsModuleTopology.toContinuousAdd K M
  have hR_cont : Continuous fun p : Field.absoluteGaloisGroup F × M ↦ R_rep p.fst p.snd :=
    (continuous_uncurry_of_apply_mul (P := M) ρ₀ (by simpa using hρ₀.isOpenMap.isOpen_range)
      (F := fun m g ↦ R_rep g m) (fun m h g ↦ by rw [map_mul, mul_apply_eq_comp, hR_eq_rep])
      fun g ↦ IsModuleTopology.continuous_of_linearMap (R_rep g)).comp continuous_swap
  refine ⟨⟨R_rep, hR_cont⟩, of_locally_equiv N_open hρ hR_ss
    (fun T ↦ ⟨Representation.Equiv.mk (e T).toLinearEquiv fun g ↦ LinearMap.ext fun v ↦ ?_⟩)
    h_frob⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
    hR_apply_rep]
  exact h_equiv_on T g (σ g) (σ_mem g) (mul_σ_mem g) v

end TauCeti.ContinuousRep.IsAttached
