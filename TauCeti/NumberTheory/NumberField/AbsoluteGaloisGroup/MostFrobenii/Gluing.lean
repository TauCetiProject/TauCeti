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
import TauCeti.RepresentationTheory.Semisimple.Restriction

/-!
# Gluing attached Galois representations on open normal subgroups

Let `F` be a number field, `K` a Hausdorff topological field, and `M`, `M'` finite-dimensional
`K`-vector spaces carrying their `K`-module topologies (`IsModuleTopology K M`,
`IsModuleTopology K M'`). Suppose `ρ₀` on a normal subgroup `N₀ ≤ G_F` and `ρ t` (`t : ι`) on
normal subgroups `N t ≤ G_F` are continuous representations over `K` attached
(`TauCeti.ContinuousRep.IsAttached`) to the same polynomial system `P` along the subgroup
inclusions (which automatically implies that `N₀` and each `N t` are open in `G_F`, by
`TauCeti.ContinuousRep.IsAttached.isOpen_subgroup`).

* `TauCeti.ContinuousRep.IsAttached.exists_equiv_on_inf`: over a Hausdorff topological field `K`,
  two attached representations on normal subgroups `N₀` and `N₁` on finite-dimensional spaces
  carrying the `K`-module topology have equivalent restrictions to `N₀ ⊓ N₁`, by Clifford
  restriction of semisimplicity (`Representation.isSemisimpleRepresentation_comp_inclusion`),
  equality of Frobenius characteristic polynomials
  (`TauCeti.ContinuousRep.IsAttached.charpoly_eq`), and Brauer–Nesbitt
  (`Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation`). In particular,
  any element of `N₀ ⊓ N₁` killed by `ρ₁` is also killed by `ρ₀`
  (`TauCeti.ContinuousRep.IsAttached.apply_eq_one_of_mem_inf`).
* `TauCeti.ContinuousRep.IsAttached.of_locally_equiv`: a continuous semisimple representation `R`
  of `G_F` that is equivalent on each `N t` to `ρ t` is attached to `P`, provided every Frobenius
  datum has its Frobenius element in some `N t`.
* `TauCeti.ContinuousRep.IsAttached.exists_isAttached_of_open_subgroups`: over a Hausdorff
  topological field `K` and a finite-dimensional space `M` carrying the `K`-module topology, if
  `N₀ ⊔ Subgroup.closure I = ⊤`, every conjugate of every `s ∈ I` lies in every `N t` and is
  killed by `ρ t`, and every Frobenius datum has its Frobenius element in some `N t`, then `ρ₀`
  extends to a continuous representation `R` of `G_F` attached to `P` with
  `R.toRepresentation.comp N₀.subtype = ρ₀.toRepresentation`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.isOpen_subgroup`: the domain subgroup of a representation
  attached along `N.subtype` is open in `G_F`.
* `TauCeti.ContinuousRep.IsAttached.exists_equiv_on_inf`: attached representations on normal
  subgroups are equivalent on their intersection.
* `TauCeti.ContinuousRep.IsAttached.apply_eq_one_of_mem_inf`: an element of `N₀ ⊓ N₁` killed by
  one attached representation is killed by the other.
* `TauCeti.ContinuousRep.IsAttached.of_locally_equiv`: local equivalence on subgroups covering all
  Frobenius data implies attachment on `G_F`.
* `TauCeti.ContinuousRep.IsAttached.exists_isAttached_of_open_subgroups`: gluing attached
  representations on normal subgroups to an attached representation of `G_F` extending `ρ₀`.

## Provenance

Adapted and generalized (from `PadicAlgCl ℓ` with `GL n` and `ℕ`-indexed subgroups to arbitrary
Hausdorff topological fields of arbitrary characteristic, `ContinuousRep`, and arbitrary index types
`ι`) from `New.GaloisRep.Attached.exists_conj_on_inf`, `New.GaloisRep.attached_of_locally_conj`,
and `New.GaloisRep.exists_attached_of_open_subgroups` in `src/Lib/GaloisRep/Main/OddRank.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep.IsAttached

open GaloisRep

variable {F K M M' : Type*} [Field F]
  [Field K] [TopologicalSpace K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [AddCommGroup M'] [Module K M'] [FiniteDimensional K M'] [TopologicalSpace M']
  {P : HeightOneSpectrum (𝓞 F) → K[X]}

/-- If a continuous representation on a subgroup `N ≤ G_F` is attached along `N.subtype`, then `N`
is an open subgroup of `G_F`. -/
theorem isOpen_subgroup {N : Subgroup (Field.absoluteGaloisGroup F)}
    {ρ : ContinuousRep N K M} (hρ : ρ.IsAttached P N.subtype) :
    IsOpen (N : Set (Field.absoluteGaloisGroup F)) := by
  simpa only [Subgroup.coe_subtype, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq] using
    hρ.isOpenMap.isOpen_range

variable [NumberField F]

/-- A continuous semisimple representation `R` of `G_F` that is equivalent on each subgroup `N t`
to a representation `ρ t` attached to `P` along `(N t).subtype` is attached to `P` on `G_F`,
provided every Frobenius datum has its Frobenius element in some `N t`. -/
theorem of_locally_equiv {ι : Type*} {N : ι → Subgroup (Field.absoluteGaloisGroup F)}
    {ρ : (t : ι) → ContinuousRep (N t) K M}
    (hρ : ∀ t : ι, (ρ t).IsAttached P (N t).subtype)
    {R : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    (hR_ss : R.toRepresentation.IsSemisimpleRepresentation)
    (hR_equiv : ∀ t : ι,
      Nonempty (Representation.Equiv (R.toRepresentation.comp (N t).subtype)
        (ρ t).toRepresentation))
    (h_frob : ∀ y : FrobeniusDatum F, ∃ t : ι, y.frob ∈ N t) :
    R.IsAttached P id := by
  refine ⟨hR_ss, IsOpenMap.id, fun U hU ↦ mem_mostFrobenii_iff.mpr fun V hV hV_ne ↦ ?_⟩
  obtain ⟨y, -, hyV⟩ :=
    hV.exists_frobeniusDatum_mem hV_ne (Eventually.of_forall fun _ ↦ _root_.trivial)
  obtain ⟨t, hyN⟩ := h_frob y
  obtain ⟨O, hO, hO_open, hO_ne, hO_ev⟩ := mem_mostFrobenii_iff.mp ((hρ t).eventually_coeff_mem hU)
    (V ∩ N t) (hV.inter (hρ t).isOpen_subgroup) ⟨y.frob, hyV, hyN⟩
  obtain ⟨e⟩ := hR_equiv t
  refine ⟨O, hO.trans Set.inter_subset_left, hO_open, hO_ne,
    hO_ev.mono fun w hw d hdw hdO x hx i ↦ ?_⟩
  subst hx
  have hdN : d.frob ∈ N t := (hO hdO).right
  have hcp : (R d.frob).charpoly = (ρ t ⟨d.frob, hdN⟩).charpoly := by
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

/-- If two attached representations on normal subgroups `N₀` and `N₁` of `G_F` share the same
polynomial system `P`, then any element of `N₀ ⊓ N₁` killed by `ρ₁` is also killed by `ρ₀`. -/
theorem apply_eq_one_of_mem_inf {N₀ N₁ : Subgroup (Field.absoluteGaloisGroup F)}
    [N₀.Normal] [N₁.Normal]
    {ρ₀ : ContinuousRep N₀ K M} {ρ₁ : ContinuousRep N₁ K M'}
    (hρ₀ : ρ₀.IsAttached P N₀.subtype) (hρ₁ : ρ₁.IsAttached P N₁.subtype)
    {x : Field.absoluteGaloisGroup F} (hx₀ : x ∈ N₀) (hx₁ : x ∈ N₁)
    (h1 : ρ₁ ⟨x, hx₁⟩ = 1) : ρ₀ ⟨x, hx₀⟩ = 1 := by
  obtain ⟨e⟩ := hρ₀.exists_equiv_on_inf hρ₁
  let z : ↥(N₀ ⊓ N₁) := ⟨x, hx₀, hx₁⟩
  have hz_r : Subgroup.inclusion inf_le_right z = ⟨x, hx₁⟩ :=
    Subtype.ext (Subgroup.coe_inclusion inf_le_right z)
  have hz_l : Subgroup.inclusion inf_le_left z = ⟨x, hx₀⟩ :=
    Subtype.ext (Subgroup.coe_inclusion inf_le_left z)
  have hz₁ : z ∈ (ρ₁.toRepresentation.comp (Subgroup.inclusion inf_le_right)).ker := by
    rwa [MonoidHom.mem_ker, MonoidHom.comp_apply, hz_r]
  have hz₀ := (SetLike.ext_iff.mp e.ker_eq z).mpr hz₁
  rwa [MonoidHom.mem_ker, MonoidHom.comp_apply, hz_l] at hz₀

/-- **Gluing attached representations on open normal subgroups.** Over a Hausdorff topological
field `K`, let `M` be a finite-dimensional `K`-vector space carrying the `K`-module topology, and
let `ρ₀` on a normal subgroup `N₀ ≤ G_F` and `ρ t` on normal subgroups `N t ≤ G_F` be attached to
`P` along the subgroup inclusions. If `N₀ ⊔ Subgroup.closure I = ⊤`, every conjugate of every
`s ∈ I` lies in every `N t` and is killed by `ρ t`, and every Frobenius datum has its Frobenius
element in some `N t`, then `ρ₀` extends to a continuous representation `R` of `G_F` attached to
`P` with `R.toRepresentation.comp N₀.subtype = ρ₀.toRepresentation`. -/
theorem exists_isAttached_of_open_subgroups {ι : Type*}
    {N₀ : Subgroup (Field.absoluteGaloisGroup F)} [N₀.Normal]
    {ρ₀ : ContinuousRep N₀ K M} (hρ₀ : ρ₀.IsAttached P N₀.subtype)
    {N : ι → Subgroup (Field.absoluteGaloisGroup F)} [∀ t : ι, (N t).Normal]
    {ρ : (t : ι) → ContinuousRep (N t) K M}
    (hρ : ∀ t : ι, (ρ t).IsAttached P (N t).subtype)
    {I : Set (Field.absoluteGaloisGroup F)}
    (h_gen : N₀ ⊔ Subgroup.closure I = ⊤)
    (h_kill : ∀ s ∈ I, ∀ (c : Field.absoluteGaloisGroup F) (t : ι),
      ∃ h_mem : c * s * c⁻¹ ∈ N t, ρ t ⟨c * s * c⁻¹, h_mem⟩ = 1)
    (h_frob : ∀ y : FrobeniusDatum F, ∃ t : ι, y.frob ∈ N t) :
    ∃ R : ContinuousRep (Field.absoluteGaloisGroup F) K M,
      R.IsAttached P id ∧ R.toRepresentation.comp N₀.subtype = ρ₀.toRepresentation := by
  -- Normal core of the intersection of the kernels, and equivalences on `N₀ ⊓ N t`.
  let Ksub := (⨅ t : ι, (ρ t).toRepresentation.ker.map (N t).subtype).normalCore
  let e (t : ι) := Classical.choice (hρ₀.exists_equiv_on_inf (hρ t))
  have hKsub (t : ι) {x} (hx : x ∈ Ksub) : ∃ h : x ∈ N t, (ρ t) ⟨x, h⟩ = 1 :=
    let ⟨y', hy', h⟩ := Subgroup.mem_map.mp (Subgroup.mem_iInf.mp (Subgroup.normalCore_le _ hx) t)
    h ▸ ⟨y'.property, MonoidHom.mem_ker.mp hy'⟩
  -- Show `N₀ ⊔ Ksub = ⊤` using `h_kill` and `h_gen`.
  have hIK : I ⊆ Ksub := fun s hs c ↦ Subgroup.mem_iInf.mpr fun t ↦
    let ⟨hm, h1⟩ := h_kill s hs c t
    Subgroup.mem_map.mpr ⟨⟨c * s * c⁻¹, hm⟩, MonoidHom.mem_ker.mpr h1, rfl⟩
  have hsup : N₀ ⊔ Ksub = ⊤ :=
    eq_top_iff.mpr (h_gen.symm.le.trans (sup_le_sup_left ((Subgroup.closure_le Ksub).mpr hIK) _))
  -- Show `ρ₀` vanishes on `N₀ ⊓ Ksub` via `apply_eq_one_of_mem_inf` at any `t₀`.
  have h_ker (y : N₀) (hy : (y : Field.absoluteGaloisGroup F) ∈ Ksub) : ρ₀ y = 1 := by
    obtain ⟨y₀, -, -⟩ := isOpen_univ.exists_frobeniusDatum_mem (F := F) Set.univ_nonempty
      (Eventually.of_forall fun _ ↦ _root_.trivial)
    obtain ⟨t₀, -⟩ := h_frob y₀
    exact let ⟨hm, h1⟩ := hKsub t₀ hy; hρ₀.apply_eq_one_of_mem_inf (hρ t₀) y.property hm h1
  -- Extend `ρ₀` to `G_F` killing `Ksub`, and lift semisimplicity and continuity.
  obtain ⟨R_rep, ⟨hR_comp, hR_ker⟩, -⟩ :=
    ρ₀.toRepresentation.existsUnique_extend_of_sup_eq_top hsup h_ker
  have hR_ss := (Representation.isSemisimpleRepresentation_iff_comp_subtype_of_sup_eq_top
    R_rep hsup fun _ hk ↦ hR_ker hk).mpr (hR_comp ▸ hρ₀.isSemisimple)
  let R := ofEqOnOpenSubgroup R_rep hρ₀.isOpen_subgroup ρ₀ hR_comp
  -- Verify local equivalence with `ρ t` on each `N t` and conclude via `of_locally_equiv`.
  refine ⟨R, of_locally_equiv hρ (by rwa [toRepresentation_ofEqOnOpenSubgroup]) (fun t ↦
    ⟨Representation.Equiv.mk (e t).toLinearEquiv fun g ↦ ?_⟩) h_frob,
    by rwa [toRepresentation_ofEqOnOpenSubgroup]⟩
  obtain ⟨x, hx, k, hk, hxk⟩ := Subgroup.mem_sup_of_normal_right.mp
    (hsup.symm ▸ Subgroup.mem_top (g : Field.absoluteGaloisGroup F))
  obtain ⟨hk_mem, hk_triv⟩ := hKsub t (Ksub.inv_mem hk)
  have hx_eq : x = (g : Field.absoluteGaloisGroup F) * k⁻¹ := by rw [← hxk, mul_inv_cancel_right]
  let z : ↥(N₀ ⊓ N t) := ⟨x, hx, hx_eq ▸ mul_mem g.property hk_mem⟩
  have hz_l : Subgroup.inclusion inf_le_left z = ⟨x, hx⟩ := Subtype.ext (Subgroup.coe_inclusion _ _)
  have hz_r : Subgroup.inclusion inf_le_right z = g * ⟨k⁻¹, hk_mem⟩ := Subtype.ext
    ((Subgroup.coe_inclusion _ _).trans (hx_eq.trans (Subgroup.coe_mul (N t) g ⟨k⁻¹, hk_mem⟩).symm))
  have hRg : R g = ρ₀ (Subgroup.inclusion inf_le_left z) := by
    rw [coe_ofEqOnOpenSubgroup, hz_l, ← hxk, R_rep.map_mul, MonoidHom.mem_ker.mp (hR_ker hk),
      mul_one, ← ContinuousRep.coe_toRepresentation, ← DFunLike.congr_fun hR_comp ⟨x, hx⟩,
      MonoidHom.comp_apply, Subgroup.coe_subtype]
  have hρg : ρ t (Subgroup.inclusion inf_le_right z) = ρ t g := by
    rw [hz_r, map_mul, hk_triv, mul_one]
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, ContinuousRep.coe_toRepresentation,
    ← hRg, hρg] using (e t).isIntertwining' z

end TauCeti.ContinuousRep.IsAttached
