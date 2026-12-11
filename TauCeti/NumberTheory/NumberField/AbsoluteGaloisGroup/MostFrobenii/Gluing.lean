/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.Topology.Instances.Matrix
-- Non-public: used only inside proofs.
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Charpoly
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.Semisimple.Restriction
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Gluing Galois representations from open normal subgroups along most Frobenii

Let `F` be a number field, `G_F = Field.absoluteGaloisGroup F` with the Krull topology, and `K` a
Hausdorff topological field (of arbitrary characteristic). Suppose we are given a continuous
semisimple representation `ρ₀ : N₀ →* GL n K` on an open normal subgroup `N₀ ≤ G_F` and a family
`ρ t : N t →* GL n K` of continuous semisimple representations on open normal subgroups
`N t ≤ G_F`, all approximating the characteristic polynomials of a common family
`P : FrobeniusDatum F → K[X]` along `mostFrobenii F`, uniformly in the coefficient index (the
approximation clause of `TauCeti.ContinuousRep.IsAttached`).

Suppose further that `N₀` together with a set `I ⊆ G_F` generates `G_F`
(`N₀ ⊔ Subgroup.closure I = ⊤`), that every conjugate of an element of `I` lies in `ker (ρ t)` for
every `t`, and that every Frobenius datum `y : FrobeniusDatum F` has `y.frob ∈ N t` for some `t`.
Then `ρ₀` extends to a continuous semisimple representation `R : G_F →* GL n K` that is conjugate
to `ρ t` on each `N t` and has the same approximation property
(`TauCeti.GaloisRep.exists_glued_of_open_subgroups`). The representations agree up to conjugacy
on the intersections by Brauer–Nesbitt, and `R` is the unique extension of `ρ₀` killing the
normal core of the kernels.

## Main results

* `TauCeti.GaloisRep.exists_conj_on_inf_of_mostFrobenii_approx`: conjugacy on `N₀ ⊓ N₁` of two
  continuous semisimple representations on open normal subgroups sharing characteristic-polynomial
  approximation along `mostFrobenii F`.
* `TauCeti.GaloisRep.eventually_mostFrobenii_approx_of_locally_conj`: transfer of characteristic-
  polynomial approximation along `mostFrobenii F` from a locally conjugate open-subgroup family.
* `TauCeti.GaloisRep.exists_glued_of_open_subgroups`: gluing continuous semisimple representations
  from open normal subgroups to `Field.absoluteGaloisGroup F`.

## Provenance

Adapted and generalized (from `PadicAlgCl ℓ` with `IsTraceNondeg` and `ℕ`-indexed subgroups to
arbitrary Hausdorff topological fields of arbitrary characteristic, native Mathlib
`Representation.IsSemisimpleRepresentation`, and arbitrary index types `ι`) from
`New.GaloisRep.exists_monoidHom_eq_of_mul_mem`, `New.GaloisRep.Attached.exists_conj_on_inf`,
`New.GaloisRep.attached_of_locally_conj`, and `New.GaloisRep.exists_attached_of_open_subgroups` in
`grh/src/Lib/GaloisRep/Main/OddRank.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField
open scoped Polynomial Pointwise

namespace TauCeti.GaloisRep

section Gluing

variable {F : Type*} [Field F] [NumberField F]

/-- Two continuous semisimple representations on open normal subgroups `N₀, N₁ ≤ G_F` over a
Hausdorff topological field `K` that share characteristic-polynomial approximation by `P` along
`mostFrobenii F` are conjugate on `N₀ ⊓ N₁`. -/
theorem exists_conj_on_inf_of_mostFrobenii_approx {K n : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [Fintype n] [DecidableEq n]
    {P : FrobeniusDatum F → K[X]}
    {N₀ N₁ : Subgroup (Field.absoluteGaloisGroup F)} [N₀.Normal] [N₁.Normal]
    (hN₀ : IsOpen (N₀ : Set (Field.absoluteGaloisGroup F)))
    (hN₁ : IsOpen (N₁ : Set (Field.absoluteGaloisGroup F)))
    {ρ₀ : N₀ →* GL n K} {ρ₁ : N₁ →* GL n K}
    (hρ₀_cont : Continuous ρ₀) (hρ₁_cont : Continuous ρ₁)
    [hρ₀_ss : (Representation.ofGL ρ₀).IsSemisimpleRepresentation]
    [hρ₁_ss : (Representation.ofGL ρ₁).IsSemisimpleRepresentation]
    (hρ₀_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N₀, (z : Field.absoluteGaloisGroup F) = y.frob →
        ∀ i : ℕ, ((ρ₀ z).val.charpoly - P y).coeff i ∈ U)
    (hρ₁_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N₁, (z : Field.absoluteGaloisGroup F) = y.frob →
        ∀ i : ℕ, ((ρ₁ z).val.charpoly - P y).coeff i ∈ U) :
    ∃ Q : GL n K, ∀ g : ↥(N₀ ⊓ N₁),
      ρ₀ (Subgroup.inclusion inf_le_left g) = Q * ρ₁ (Subgroup.inclusion inf_le_right g) * Q⁻¹ := by
  let ι₀ : ↥(N₀ ⊓ N₁) →* N₀ := Subgroup.inclusion inf_le_left
  let ι₁ : ↥(N₀ ⊓ N₁) →* N₁ := Subgroup.inclusion inf_le_right
  have h_ss₀ : (Representation.ofGL (ρ₀.comp ι₀)).IsSemisimpleRepresentation := by
    have heq : Representation.ofGL (ρ₀.comp ι₀) = (Representation.ofGL ρ₀).comp ι₀ := by
      ext g; simp [Representation.ofGL_apply]
    rw [heq]
    exact Representation.isSemisimpleRepresentation_comp_inclusion inf_le_left
      (Representation.ofGL ρ₀)
  have h_ss₁ : (Representation.ofGL (ρ₁.comp ι₁)).IsSemisimpleRepresentation := by
    have heq : Representation.ofGL (ρ₁.comp ι₁) = (Representation.ofGL ρ₁).comp ι₁ := by
      ext g; simp [Representation.ofGL_apply]
    rw [heq]
    exact Representation.isSemisimpleRepresentation_comp_inclusion inf_le_right
      (Representation.ofGL ρ₁)
  have h_cp (g : ↥(N₀ ⊓ N₁)) :
      (Representation.ofGL (ρ₀.comp ι₀) g).charpoly =
        (Representation.ofGL (ρ₁.comp ι₁) g).charpoly := by
    rw [Representation.ofGL_apply, Representation.ofGL_apply, MonoidHom.comp_apply,
      MonoidHom.comp_apply, Matrix.toLin'_apply', Matrix.toLin'_apply',
      Matrix.charpoly_mulVecLin, Matrix.charpoly_mulVecLin]
    exact charpoly_eq_of_mostFrobeniiAt_approx
      (fun s hs ↦ hN₀.isOpenMap_subtypeVal.image_mem_nhds hs)
      (fun s hs ↦ hN₁.isOpenMap_subtypeVal.image_mem_nhds hs)
      (continuous_iff_continuousAt.mp (Units.continuous_val.comp hρ₀_cont) _)
      (continuous_iff_continuousAt.mp (Units.continuous_val.comp hρ₁_cont) _)
      (fun i U hU ↦ ((hρ₀_approx U hU).mono fun _ hy z hz ↦ hy z hz i).filter_mono
        (mostFrobeniiAt_le_mostFrobenii _))
      (fun i U hU ↦ ((hρ₁_approx U hU).mono fun _ hy z hz ↦ hy z hz i).filter_mono
        (mostFrobeniiAt_le_mostFrobenii _)) rfl
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation
    (Representation.ofGL (ρ₀.comp ι₀)) (Representation.ofGL (ρ₁.comp ι₁)) h_cp
  exact e.exists_conj_ofGL

/-- If `R : G_F →* GL n K` is conjugate on each open subgroup `N t` to a representation `ρ t`
approximating `P` along `mostFrobenii F` uniformly in the coefficient index, and
every Frobenius datum `y` has `y.frob ∈ N t` for some `t`, then `R` satisfies approximation by `P`
along `mostFrobenii F` uniformly in the coefficient index. -/
theorem eventually_mostFrobenii_approx_of_locally_conj {K n ι : Type*} [CommRing K]
    [TopologicalSpace K] [Fintype n] [DecidableEq n]
    {P : FrobeniusDatum F → K[X]}
    {N : ι → Subgroup (Field.absoluteGaloisGroup F)}
    (hN_open : ∀ t : ι, IsOpen (N t : Set (Field.absoluteGaloisGroup F)))
    {ρ : ∀ t : ι, N t →* GL n K}
    (hρ_approx : ∀ t : ι, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N t, (z : Field.absoluteGaloisGroup F) = y.frob →
        ∀ i : ℕ, ((ρ t z).val.charpoly - P y).coeff i ∈ U)
    {R : Field.absoluteGaloisGroup F →* GL n K} (Q : ι → GL n K)
    (hR_conj : ∀ (t : ι) (g : N t), R g = Q t * ρ t g * (Q t)⁻¹)
    (h_frob : ∀ y : FrobeniusDatum F, ∃ t : ι, y.frob ∈ N t) :
    ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ i : ℕ, ((R y.frob).val.charpoly - P y).coeff i ∈ U := by
  intro U hU
  rw [Filter.eventually_iff, mem_mostFrobenii_iff]
  intro V hV hV_ne
  obtain ⟨y₀, -, hy₀_mem⟩ :=
    hV.exists_frobeniusDatum_mem hV_ne (Filter.Eventually.of_forall fun _ ↦ trivial)
  obtain ⟨t, hy₀_N⟩ := h_frob y₀
  have h_open_inter : IsOpen (V ∩ (N t : Set (Field.absoluteGaloisGroup F))) := hV.inter (hN_open t)
  have h_ne_inter : (V ∩ (N t : Set (Field.absoluteGaloisGroup F))).Nonempty :=
    ⟨y₀.frob, hy₀_mem, hy₀_N⟩
  obtain ⟨O, hO_sub, hO_open, hO_ne, h_ev⟩ :=
    (mem_mostFrobenii_iff.mp (Filter.eventually_iff.mp (hρ_approx t U hU)))
      _ h_open_inter h_ne_inter
  refine ⟨O, hO_sub.trans Set.inter_subset_left, hO_open, hO_ne, ?_⟩
  filter_upwards [h_ev] with w hw y hyw hyO
  have hyN : y.frob ∈ N t := (hO_sub hyO).right
  have h_cp : (R y.frob).val.charpoly = (ρ t ⟨y.frob, hyN⟩).val.charpoly := by
    rw [hR_conj t ⟨y.frob, hyN⟩, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj]
  intro i
  rw [h_cp]
  exact hw y hyw hyO ⟨y.frob, hyN⟩ rfl i

/-- **Gluing continuous semisimple Galois representations from open normal subgroups.**
Let `ρ₀` on an open normal subgroup `N₀ ≤ G_F` and `ρ t` (`t : ι`) on open normal
subgroups `N t ≤ G_F` be continuous semisimple representations into `GL n K` over a Hausdorff
topological field `K` (of arbitrary characteristic), all approximating the characteristic
polynomials `P` along `mostFrobenii F` uniformly in the coefficient index. Suppose `N₀` together
with `I ⊆ G_F` generates `G_F` (`N₀ ⊔ Subgroup.closure I = ⊤`), every conjugate of an element of
`I` lies in `ker (ρ t)` for all `t`,
and every Frobenius datum has its Frobenius element in some `N t`. Then `ρ₀` extends to a
continuous semisimple representation `R : G_F →* GL n K` conjugate to `ρ t` on each `N t` and
satisfying characteristic-polynomial approximation by `P` along `mostFrobenii F`. -/
theorem exists_glued_of_open_subgroups {K n ι : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [Fintype n] [DecidableEq n]
    {P : FrobeniusDatum F → K[X]}
    {N₀ : Subgroup (Field.absoluteGaloisGroup F)} [N₀.Normal]
    (hN₀_open : IsOpen (N₀ : Set (Field.absoluteGaloisGroup F)))
    {ρ₀ : N₀ →* GL n K} (hρ₀_cont : Continuous ρ₀)
    [hρ₀_ss : (Representation.ofGL ρ₀).IsSemisimpleRepresentation]
    (hρ₀_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N₀, (z : Field.absoluteGaloisGroup F) = y.frob →
        ∀ i : ℕ, ((ρ₀ z).val.charpoly - P y).coeff i ∈ U)
    {N : ι → Subgroup (Field.absoluteGaloisGroup F)} [∀ t : ι, (N t).Normal]
    (hN_open : ∀ t : ι, IsOpen (N t : Set (Field.absoluteGaloisGroup F)))
    {ρ : ∀ t : ι, N t →* GL n K} (hρ_cont : ∀ t : ι, Continuous (ρ t))
    [hρ_ss : ∀ t : ι, (Representation.ofGL (ρ t)).IsSemisimpleRepresentation]
    (hρ_approx : ∀ t : ι, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N t, (z : Field.absoluteGaloisGroup F) = y.frob →
        ∀ i : ℕ, ((ρ t z).val.charpoly - P y).coeff i ∈ U)
    {I : Set (Field.absoluteGaloisGroup F)}
    (h_gen : N₀ ⊔ Subgroup.closure I = ⊤)
    (h_kill : ∀ s ∈ I, ∀ (c : Field.absoluteGaloisGroup F) (t : ι),
      ∃ h_mem : c * s * c⁻¹ ∈ N t, ρ t ⟨c * s * c⁻¹, h_mem⟩ = 1)
    (h_frob : ∀ y : FrobeniusDatum F, ∃ t : ι, y.frob ∈ N t) :
    ∃ R : Field.absoluteGaloisGroup F →* GL n K,
      Continuous R ∧ (Representation.ofGL R).IsSemisimpleRepresentation ∧
      R.comp N₀.subtype = ρ₀ ∧
      (∀ t : ι, ∃ Q : GL n K, ∀ g : N t, R g = Q * ρ t g * Q⁻¹) ∧
      ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
        ∀ i : ℕ, ((R y.frob).val.charpoly - P y).coeff i ∈ U := by
  let L : Subgroup (Field.absoluteGaloisGroup F) :=
    (⨅ t : ι, (ρ t).ker.map (N t).subtype).normalCore
  choose Q hQ using fun t ↦ exists_conj_on_inf_of_mostFrobenii_approx hN₀_open (hN_open t)
    hρ₀_cont (hρ_cont t) hρ₀_approx (hρ_approx t)
  have h_conj (t : ι) (g : N t) (y : Field.absoluteGaloisGroup F) (hy : y ∈ L)
      (hgy : (g : Field.absoluteGaloisGroup F) * y ∈ N₀) :
      ρ₀ ⟨(g : Field.absoluteGaloisGroup F) * y, hgy⟩ = Q t * ρ t g * (Q t)⁻¹ := by
    obtain ⟨y', hy'_ker, rfl⟩ := Subgroup.mem_iInf.mp (Subgroup.normalCore_le _ hy) t
    have h_mul : ρ t g = ρ t (g * y') := by
      rw [(ρ t).map_mul, MonoidHom.mem_ker.mp hy'_ker, mul_one]
    exact h_mul ▸ hQ t ⟨(g : Field.absoluteGaloisGroup F) * y', hgy, (g * y').prop⟩
  have hIL : I ⊆ L := fun s hs c ↦
    Subgroup.mem_iInf.mpr fun t ↦ let ⟨hm, h1⟩ := h_kill s hs c t; ⟨⟨c * s * c⁻¹, hm⟩, h1, rfl⟩
  have h_sup : N₀ ⊔ L = ⊤ :=
    eq_top_iff.mpr (h_gen.symm.le.trans (sup_le_sup_left ((Subgroup.closure_le L).mpr hIL) _))
  have h_ker (y : N₀) (hy : (y : Field.absoluteGaloisGroup F) ∈ L) : ρ₀ y = 1 := by
    obtain ⟨y₀, -, -⟩ := isOpen_univ.exists_frobeniusDatum_mem (F := F) Set.univ_nonempty
      (Eventually.of_forall fun _ ↦ trivial)
    obtain ⟨t₀, -⟩ := h_frob y₀
    have h1y : (⟨(1 : N t₀) * (y : Field.absoluteGaloisGroup F), by simp [y.prop]⟩ : N₀) = y :=
      Subtype.ext (one_mul _)
    have h := h_conj t₀ 1 y hy (by simp [y.prop])
    rw [h1y] at h
    simpa using h
  obtain ⟨R, ⟨hR_comp, hR_ker⟩, -⟩ := ρ₀.existsUnique_extend_of_sup_eq_top h_sup h_ker
  have hR_cont : Continuous R :=
    (R.continuous_iff_continuous_domRestrict_of_isOpen hN₀_open).mpr
      (hρ₀_cont.congr fun g ↦ DFunLike.congr_fun hR_comp.symm g)
  have hR_ss : (Representation.ofGL R).IsSemisimpleRepresentation := by
    refine ((Representation.ofGL R).isSemisimpleRepresentation_iff_comp_subtype_of_sup_eq_top
      h_sup fun k hk ↦ by
        simp [Representation.ofGL_apply, MonoidHom.mem_ker.mp (hR_ker hk),
          Module.End.one_eq_id]).mpr ?_
    have heq : (Representation.ofGL R).comp N₀.subtype = Representation.ofGL ρ₀ := by
      ext g; simp [Representation.ofGL_apply, ← DFunLike.congr_fun hR_comp g]
    rw [heq]
    exact hρ₀_ss
  have hR_conj (t : ι) (g : N t) : R g = Q t * ρ t g * (Q t)⁻¹ := by
    have hg : (g : Field.absoluteGaloisGroup F) ∈ N₀ ⊔ L := h_sup ▸ Subgroup.mem_top _
    obtain ⟨x, hx, k, hk, hxk⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    have hg_inv : (g : Field.absoluteGaloisGroup F) * k⁻¹ ∈ N₀ := by
      rw [← hxk, mul_inv_cancel_right]; exact hx
    have hR_eq : R g = ρ₀ ⟨(g : Field.absoluteGaloisGroup F) * k⁻¹, hg_inv⟩ := by
      rw [← DFunLike.congr_fun hR_comp, MonoidHom.comp_apply, Subgroup.coe_subtype, R.map_mul,
        MonoidHom.mem_ker.mp (hR_ker (L.inv_mem hk)), mul_one]
    exact hR_eq.trans (h_conj t g k⁻¹ (L.inv_mem hk) hg_inv)
  exact ⟨R, hR_cont, hR_ss, hR_comp, fun t ↦ ⟨Q t, hR_conj t⟩,
    eventually_mostFrobenii_approx_of_locally_conj hN_open hρ_approx Q hR_conj h_frob⟩

end Gluing

end TauCeti.GaloisRep
