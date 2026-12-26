/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.NhdsSet
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Trapping regions, attracting blocks, and compact attractors

For `f : X → X` on a topological space (closures and interiors taken in `X`), an open set `U` is
a *trapping region* (`TauCeti.IsTrappingRegion f U`) when `f '' closure U ⊆ U`, and a closed set
`D` is an *attracting block* (`TauCeti.IsAttractingBlock f D`) when `f '' D ⊆ interior D`. Dually,
without requiring an inverse map, an open set `W` is a *repelling region*
(`TauCeti.IsRepellingRegion f W`) when `f ⁻¹' closure W ⊆ W`, and a closed set `R` is a
*repelling block* (`TauCeti.IsRepellingBlock f R`) when `f ⁻¹' R ⊆ interior R`. No continuity is
assumed in these definitions.

Complements exchange attracting and repelling notions; closures send regions to blocks and
interiors send blocks to regions; all four notions pass to positive iterates `f^[k]` (`k ≥ 1`),
finite intersections, and topological conjugacies, and for `h : X ≃ₜ X` the repelling notions of
`h` are the trapping/attracting notions of `h.symm`. For a compact attracting block `D` of a
continuous map on a Hausdorff space, `Λ = ⋂ n : ℕ, f^[n] '' D` is a compact invariant attractor in
`interior D` (`f '' Λ = Λ`, nonempty when `D` is, uniformly attracting `D`), and
`TauCeti.attractingBasin f Λ = ⋃ n : ℕ, f^[n] ⁻¹' D` is open; conversely, every compact invariant
set with a compact uniformly attracted neighbourhood arises from a compact attracting block and a
trapping region with compact closure. For semiflows (`Flow (AddSubmonoid.nonneg ℝ) X`) and real
flows (`Flow ℝ X`), a compact forward-invariant set `D` that is an attracting block for some
`φ t₀` (`t₀ > 0`) has `⋂_{t ≥ 0} φ t '' D = ⋂ n : ℕ, (φ t₀)^[n] '' D`, giving compactness, exact
flow invariance, continuous-time uniform attraction, and an open continuous-time basin.

## Main declarations

* `TauCeti.IsTrappingRegion`, `TauCeti.IsAttractingBlock`, `TauCeti.IsRepellingRegion`,
  `TauCeti.IsRepellingBlock`, `TauCeti.attractingBasin`.
* `TauCeti.IsTrappingRegion.isAttractingBlock_closure`,
  `TauCeti.IsAttractingBlock.isTrappingRegion_interior`, `TauCeti.IsTrappingRegion.iterate`,
  `TauCeti.IsAttractingBlock.iterate`, `TauCeti.isRepellingRegion_homeomorph_iff`,
  `TauCeti.isRepellingBlock_homeomorph_iff`.
* `TauCeti.IsAttractingBlock.isCompact_iInter_image_iterate`,
  `TauCeti.IsAttractingBlock.image_iInter_image_iterate`,
  `TauCeti.IsAttractingBlock.eventually_image_iterate_subset`,
  `TauCeti.exists_isAttractingBlock_iff_isCompact_attractor`,
  `TauCeti.IsAttractingBlock.isOpen_attractingBasin`.
* `Flow.iInter_image_nonneg_eq_iInter_iterate`, `Flow.image_iInter_image_nonneg`,
  `Flow.eventually_image_nonneg_subset`, `Flow.isOpen_setOf_tendsto_nonneg_nhdsSet_iInter`, and
  their `Flow ℝ X` counterparts.

## References

* C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS 38, AMS, 1978.
* C. Robinson, *Dynamical Systems: Stability, Symbolic Dynamics, and Chaos*, 2nd ed., CRC Press,
  1999.
-/

public section

open Filter Function Set Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y}
  {U V W W' D D' R R' Λ K : Set X}

/-! ### Definitions and basic properties -/

/-- An open set `U` is a **trapping region** of `f` if `f '' closure U ⊆ U`. -/
structure IsTrappingRegion (f : X → X) (U : Set X) : Prop where
  /-- A trapping region is open. -/
  isOpen : IsOpen U
  /-- The image of the closure lies inside the region. -/
  image_closure_subset : f '' closure U ⊆ U

/-- A closed set `D` is an **attracting block** of `f` if `f '' D ⊆ interior D`. -/
structure IsAttractingBlock (f : X → X) (D : Set X) : Prop where
  /-- An attracting block is closed. -/
  isClosed : IsClosed D
  /-- The image of the block lies inside its interior. -/
  image_subset_interior : f '' D ⊆ interior D

/-- An open set `W` is a **repelling region** of `f` if `f ⁻¹' closure W ⊆ W`. -/
structure IsRepellingRegion (f : X → X) (W : Set X) : Prop where
  /-- A repelling region is open. -/
  isOpen : IsOpen W
  /-- The preimage of the closure lies inside the region. -/
  preimage_closure_subset : f ⁻¹' closure W ⊆ W

/-- A closed set `R` is a **repelling block** of `f` if `f ⁻¹' R ⊆ interior R`. -/
structure IsRepellingBlock (f : X → X) (R : Set X) : Prop where
  /-- A repelling block is closed. -/
  isClosed : IsClosed R
  /-- The preimage of the block lies inside its interior. -/
  preimage_subset_interior : f ⁻¹' R ⊆ interior R

theorem isTrappingRegion_iff : IsTrappingRegion f U ↔ IsOpen U ∧ f '' closure U ⊆ U :=
  ⟨fun h ↦ ⟨h.isOpen, h.image_closure_subset⟩, fun h ↦ ⟨h.left, h.right⟩⟩
theorem isAttractingBlock_iff : IsAttractingBlock f D ↔ IsClosed D ∧ f '' D ⊆ interior D :=
  ⟨fun h ↦ ⟨h.isClosed, h.image_subset_interior⟩, fun h ↦ ⟨h.left, h.right⟩⟩
theorem isRepellingRegion_iff : IsRepellingRegion f W ↔ IsOpen W ∧ f ⁻¹' closure W ⊆ W :=
  ⟨fun h ↦ ⟨h.isOpen, h.preimage_closure_subset⟩, fun h ↦ ⟨h.left, h.right⟩⟩
theorem isRepellingBlock_iff : IsRepellingBlock f R ↔ IsClosed R ∧ f ⁻¹' R ⊆ interior R :=
  ⟨fun h ↦ ⟨h.isClosed, h.preimage_subset_interior⟩, fun h ↦ ⟨h.left, h.right⟩⟩
@[simp] theorem isTrappingRegion_empty (f : X → X) : IsTrappingRegion f ∅ := ⟨isOpen_empty, by simp⟩
@[simp] theorem isTrappingRegion_univ (f : X → X) : IsTrappingRegion f univ :=
  ⟨isOpen_univ, subset_univ _⟩
@[simp] theorem isAttractingBlock_empty (f : X → X) : IsAttractingBlock f ∅ :=
  ⟨isClosed_empty, by simp⟩
@[simp] theorem isAttractingBlock_univ (f : X → X) : IsAttractingBlock f univ :=
  ⟨isClosed_univ, by simp⟩
@[simp] theorem isRepellingRegion_empty (f : X → X) : IsRepellingRegion f ∅ :=
  ⟨isOpen_empty, by simp⟩
@[simp] theorem isRepellingRegion_univ (f : X → X) : IsRepellingRegion f univ :=
  ⟨isOpen_univ, subset_univ _⟩
@[simp] theorem isRepellingBlock_empty (f : X → X) : IsRepellingBlock f ∅ :=
  ⟨isClosed_empty, by simp⟩
@[simp] theorem isRepellingBlock_univ (f : X → X) : IsRepellingBlock f univ :=
  ⟨isClosed_univ, by simp⟩
theorem IsTrappingRegion.mapsTo (h : IsTrappingRegion f U) : MapsTo f U U :=
  mapsTo_iff_image_subset.mpr ((image_mono subset_closure).trans h.image_closure_subset)
theorem IsAttractingBlock.mapsTo (h : IsAttractingBlock f D) : MapsTo f D D :=
  mapsTo_iff_image_subset.mpr (h.image_subset_interior.trans interior_subset)
theorem IsRepellingRegion.preimage_subset (h : IsRepellingRegion f W) : f ⁻¹' W ⊆ W :=
  (preimage_mono subset_closure).trans h.preimage_closure_subset
theorem IsRepellingBlock.preimage_subset (h : IsRepellingBlock f R) : f ⁻¹' R ⊆ R :=
  h.preimage_subset_interior.trans interior_subset

/-! ### Complement duality, intersections, and the identity map -/

/-- The complement of a set is a repelling region iff the set is an attracting block. -/
theorem isRepellingRegion_compl_iff : IsRepellingRegion f Dᶜ ↔ IsAttractingBlock f D := by
  rw [isRepellingRegion_iff, isAttractingBlock_iff, isOpen_compl_iff, closure_compl]
  exact and_congr_right fun _ ↦ by
    rw [image_subset_iff, ← compl_subset_compl, preimage_compl, compl_compl, compl_compl]
/-- The complement of a set is a repelling block iff the set is a trapping region. -/
theorem isRepellingBlock_compl_iff : IsRepellingBlock f Uᶜ ↔ IsTrappingRegion f U := by
  rw [isRepellingBlock_iff, isTrappingRegion_iff, isClosed_compl_iff, interior_compl]
  exact and_congr_right fun _ ↦ by
    rw [image_subset_iff, ← compl_subset_compl, preimage_compl, compl_compl, compl_compl]
theorem isAttractingBlock_compl_iff : IsAttractingBlock f Wᶜ ↔ IsRepellingRegion f W := by
  rw [← isRepellingRegion_compl_iff, compl_compl]
theorem isTrappingRegion_compl_iff : IsTrappingRegion f Rᶜ ↔ IsRepellingBlock f R := by
  rw [← isRepellingBlock_compl_iff, compl_compl]

theorem IsTrappingRegion.inter (hU : IsTrappingRegion f U) (hV : IsTrappingRegion f V) :
    IsTrappingRegion f (U ∩ V) :=
  ⟨hU.isOpen.inter hV.isOpen,
    (image_mono closure_inter_subset).trans <| (image_inter_subset f _ _).trans <|
      inter_subset_inter hU.image_closure_subset hV.image_closure_subset⟩
theorem IsAttractingBlock.inter (hD : IsAttractingBlock f D) (hD' : IsAttractingBlock f D') :
    IsAttractingBlock f (D ∩ D') :=
  ⟨hD.isClosed.inter hD'.isClosed, by
    rw [interior_inter]
    exact (image_inter_subset f D D').trans
      (inter_subset_inter hD.image_subset_interior hD'.image_subset_interior)⟩
theorem IsRepellingRegion.inter (hW : IsRepellingRegion f W) (hW' : IsRepellingRegion f W') :
    IsRepellingRegion f (W ∩ W') :=
  ⟨hW.isOpen.inter hW'.isOpen, (preimage_mono closure_inter_subset).trans <|
    inter_subset_inter hW.preimage_closure_subset hW'.preimage_closure_subset⟩
theorem IsRepellingBlock.inter (hR : IsRepellingBlock f R) (hR' : IsRepellingBlock f R') :
    IsRepellingBlock f (R ∩ R') :=
  ⟨hR.isClosed.inter hR'.isClosed, by
    rw [interior_inter]
    exact inter_subset_inter hR.preimage_subset_interior hR'.preimage_subset_interior⟩

theorem isTrappingRegion_id_iff : IsTrappingRegion (id : X → X) U ↔ IsClopen U := by
  rw [isTrappingRegion_iff, image_id, closure_subset_iff_isClosed, IsClopen, and_comm]
theorem isAttractingBlock_id_iff : IsAttractingBlock (id : X → X) D ↔ IsClopen D := by
  rw [isAttractingBlock_iff, image_id, subset_interior_iff_isOpen, IsClopen]
/-- On a preconnected space, the only trapping regions of `id` are `∅` and `univ`. -/
theorem isTrappingRegion_id_iff_eq_empty_or_univ [PreconnectedSpace X] :
    IsTrappingRegion (id : X → X) U ↔ U = ∅ ∨ U = univ :=
  isTrappingRegion_id_iff.trans isClopen_iff
theorem isAttractingBlock_id_iff_eq_empty_or_univ [PreconnectedSpace X] :
    IsAttractingBlock (id : X → X) D ↔ D = ∅ ∨ D = univ :=
  isAttractingBlock_id_iff.trans isClopen_iff

/-! ### Passage between regions and blocks, and positive iterates -/

theorem IsTrappingRegion.isAttractingBlock_closure (h : IsTrappingRegion f U) :
    IsAttractingBlock f (closure U) :=
  ⟨isClosed_closure, h.image_closure_subset.trans (interior_maximal subset_closure h.isOpen)⟩
theorem IsAttractingBlock.isTrappingRegion_interior (h : IsAttractingBlock f D) :
    IsTrappingRegion f (interior D) :=
  ⟨isOpen_interior,
    (image_mono (closure_minimal interior_subset h.isClosed)).trans h.image_subset_interior⟩
theorem IsRepellingRegion.isRepellingBlock_closure (h : IsRepellingRegion f W) :
    IsRepellingBlock f (closure W) :=
  ⟨isClosed_closure, h.preimage_closure_subset.trans (interior_maximal subset_closure h.isOpen)⟩
theorem IsRepellingBlock.isRepellingRegion_interior (h : IsRepellingBlock f R) :
    IsRepellingRegion f (interior R) :=
  ⟨isOpen_interior,
    (preimage_mono (closure_minimal interior_subset h.isClosed)).trans h.preimage_subset_interior⟩

/-- A trapping region of `f` is a trapping region of every positive iterate `f^[k]`. -/
theorem IsTrappingRegion.iterate (h : IsTrappingRegion f U) {k : ℕ} (hk : 0 < k) :
    IsTrappingRegion f^[k] U := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨h.isOpen, ?_⟩; rw [iterate_succ, image_comp]
  exact (image_mono h.image_closure_subset).trans (h.mapsTo.iterate m).image_subset
/-- An attracting block of `f` is an attracting block of every positive iterate `f^[k]`. -/
theorem IsAttractingBlock.iterate (h : IsAttractingBlock f D) {k : ℕ} (hk : 0 < k) :
    IsAttractingBlock f^[k] D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨h.isClosed, ?_⟩; rw [iterate_succ', image_comp]
  exact (image_mono (h.mapsTo.iterate m).image_subset).trans h.image_subset_interior
theorem IsRepellingRegion.iterate (h : IsRepellingRegion f W) {k : ℕ} (hk : 0 < k) :
    IsRepellingRegion f^[k] W :=
  isAttractingBlock_compl_iff.mp ((isAttractingBlock_compl_iff.mpr h).iterate hk)
theorem IsRepellingBlock.iterate (h : IsRepellingBlock f R) {k : ℕ} (hk : 0 < k) :
    IsRepellingBlock f^[k] R :=
  isTrappingRegion_compl_iff.mp ((isTrappingRegion_compl_iff.mpr h).iterate hk)

theorem IsTrappingRegion.iInter_image_iterate_closure (h : IsTrappingRegion f U) :
    (⋂ n : ℕ, f^[n] '' closure U) = ⋂ n : ℕ, f^[n] '' U :=
  Subset.antisymm (subset_iInter fun n ↦ (iInter_subset _ (n + 1)).trans <| by
    rw [iterate_succ, image_comp]; exact image_mono h.image_closure_subset)
    (iInter_mono fun _ ↦ image_mono subset_closure)
theorem IsAttractingBlock.iInter_image_iterate_interior (h : IsAttractingBlock f D) :
    (⋂ n : ℕ, f^[n] '' interior D) = ⋂ n : ℕ, f^[n] '' D :=
  Subset.antisymm (iInter_mono fun _ ↦ image_mono interior_subset)
    (subset_iInter fun n ↦ (iInter_subset _ (n + 1)).trans <| by
      rw [iterate_succ, image_comp]; exact image_mono h.image_subset_interior)
theorem IsAttractingBlock.iInter_image_iterate_subset_interior (h : IsAttractingBlock f D) :
    (⋂ n : ℕ, f^[n] '' D) ⊆ interior D :=
  (iInter_subset _ 1).trans (by simpa using h.image_subset_interior)

/-! ### Homeomorphisms and topological conjugacy -/

theorem isRepellingRegion_homeomorph_iff (h : X ≃ₜ X) :
    IsRepellingRegion h W ↔ IsTrappingRegion h.symm W := by
  simp only [isRepellingRegion_iff, isTrappingRegion_iff, Homeomorph.image_symm]
theorem isRepellingBlock_homeomorph_iff (h : X ≃ₜ X) :
    IsRepellingBlock h R ↔ IsAttractingBlock h.symm R := by
  simp only [isRepellingBlock_iff, isAttractingBlock_iff, Homeomorph.image_symm]

private theorem semiconj_image_eq (e : X ≃ₜ Y) (hfg : Semiconj e f g) (s : Set X) :
    g '' (e '' s) = e '' (f '' s) := by
  rw [← image_comp, ← image_comp]; exact image_congr fun x _ ↦ (hfg x).symm

theorem isTrappingRegion_image_iff_of_semiconj (e : X ≃ₜ Y) (hfg : Semiconj e f g) :
    IsTrappingRegion g (e '' U) ↔ IsTrappingRegion f U := by
  simp only [isTrappingRegion_iff, e.isOpen_image, ← e.image_closure, semiconj_image_eq e hfg,
    Set.image_subset_image_iff e.injective]
theorem isAttractingBlock_image_iff_of_semiconj (e : X ≃ₜ Y) (hfg : Semiconj e f g) :
    IsAttractingBlock g (e '' D) ↔ IsAttractingBlock f D := by
  simp only [isAttractingBlock_iff, e.isClosed_image, ← e.image_interior, semiconj_image_eq e hfg,
    Set.image_subset_image_iff e.injective]
theorem isRepellingRegion_image_iff_of_semiconj (e : X ≃ₜ Y) (hfg : Semiconj e f g) :
    IsRepellingRegion g (e '' W) ↔ IsRepellingRegion f W := by
  rw [← isAttractingBlock_compl_iff, ← e.image_compl,
    isAttractingBlock_image_iff_of_semiconj e hfg, isAttractingBlock_compl_iff]
theorem isRepellingBlock_image_iff_of_semiconj (e : X ≃ₜ Y) (hfg : Semiconj e f g) :
    IsRepellingBlock g (e '' R) ↔ IsRepellingBlock f R := by
  rw [← isTrappingRegion_compl_iff, ← e.image_compl,
    isTrappingRegion_image_iff_of_semiconj e hfg, isTrappingRegion_compl_iff]

/-! ### The attractor of a compact attracting block -/

omit [TopologicalSpace X] in
theorem image_iInter_image_iterate_subset (hmap : MapsTo f D D) :
    f '' (⋂ n : ℕ, f^[n] '' D) ⊆ ⋂ n : ℕ, f^[n] '' D := by
  rintro _ ⟨x, hx, rfl⟩; refine mem_iInter.mpr fun n ↦ ?_
  cases n with
  | zero => simpa using hmap (by simpa using mem_iInter.mp hx 0)
  | succ m => rw [iterate_succ', image_comp]; exact mem_image_of_mem f (mem_iInter.mp hx m)
omit [TopologicalSpace X] in
theorem subset_iInter_image_iterate_of_subset_image {B : Set X} (hBD : B ⊆ D)
    (hB : B ⊆ f '' B) : B ⊆ ⋂ n : ℕ, f^[n] '' D :=
  subset_iInter fun n ↦ (by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ', image_comp]; exact hB.trans (image_mono ih) :
      B ⊆ f^[n] '' B).trans (image_mono hBD)
omit [TopologicalSpace X] in
private theorem antitone_image_iterate_of_mapsTo (hmap : MapsTo f D D) :
    Antitone fun n : ℕ ↦ f^[n] '' D :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [iterate_succ, image_comp]; exact image_mono hmap.image_subset
private theorem isCompact_image_iterate_of_mapsTo (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) (n : ℕ) : IsCompact (f^[n] '' D) :=
  hK.image_of_continuousOn <| by
    induction n with
    | zero => exact continuousOn_id
    | succ n ih => rw [iterate_succ']; exact hf.comp ih (hmap.iterate n)

theorem isCompact_iInter_image_iterate_of_mapsTo [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) : IsCompact (⋂ n : ℕ, f^[n] '' D) :=
  hK.of_isClosed_subset
    (isClosed_iInter fun n ↦ (isCompact_image_iterate_of_mapsTo hmap hK hf n).isClosed)
    (by simpa using iInter_subset (fun n : ℕ ↦ f^[n] '' D) 0)
theorem nonempty_iInter_image_iterate_of_mapsTo [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) (hne : D.Nonempty) :
    (⋂ n : ℕ, f^[n] '' D).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ f^[n] '' D)
    (fun n ↦ antitone_image_iterate_of_mapsTo hmap (Nat.le_succ n)) (fun n ↦ hne.image _)
    (by simpa using hK) (fun n ↦ (isCompact_image_iterate_of_mapsTo hmap hK hf n).isClosed)

theorem image_iInter_image_iterate_of_mapsTo [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) :
    f '' (⋂ n : ℕ, f^[n] '' D) = ⋂ n : ℕ, f^[n] '' D := by
  refine Subset.antisymm (image_iInter_image_iterate_subset hmap) fun y hy ↦ ?_
  have hcl : IsClosed (D ∩ f ⁻¹' {y}) :=
    hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ f^[n] '' D ∩ f ⁻¹' {y})
    (fun n ↦ inter_subset_inter_left _ (antitone_image_iterate_of_mapsTo hmap (Nat.le_succ n)))
    (fun n ↦ by
      have hy' : y ∈ f^[n + 1] '' D := mem_iInter.mp hy (n + 1)
      rw [iterate_succ', image_comp] at hy'; obtain ⟨x, hx, rfl⟩ := hy'; exact ⟨x, hx, rfl⟩)
    (by simpa using hK.of_isClosed_subset hcl inter_subset_left)
    (fun n ↦ by
      have hsub : f^[n] '' D ⊆ D := (hmap.iterate n).image_subset
      rw [show f^[n] '' D ∩ f ⁻¹' {y} = f^[n] '' D ∩ (D ∩ f ⁻¹' {y}) by
        ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩]
      exact (isCompact_image_iterate_of_mapsTo hmap hK hf n).isClosed.inter hcl)
  exact ⟨x, mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).left, (mem_iInter.mp hx 0).right⟩

theorem eventually_image_iterate_subset_of_mapsTo [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) {O : Set X} (hO : IsOpen O)
    (hsub : (⋂ n : ℕ, f^[n] '' D) ⊆ O) : ∀ᶠ n in atTop, f^[n] '' D ⊆ O := by
  by_contra hnot
  have hne : ∀ n : ℕ, (f^[n] '' D \ O).Nonempty := fun n ↦ by
    by_contra hempty; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    exact hnot (eventually_atTop.mpr ⟨n, fun m hm ↦
      (antitone_image_iterate_of_mapsTo hmap hm).trans hempty⟩)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ f^[n] '' D \ O)
    (fun n ↦ sdiff_subset_sdiff_left (antitone_image_iterate_of_mapsTo hmap (Nat.le_succ n)))
    hne (by simpa using hK.diff hO)
    (fun n ↦ (isCompact_image_iterate_of_mapsTo hmap hK hf n).isClosed.sdiff hO)
  exact (mem_iInter.mp hx 0).right (hsub (mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).left))

theorem IsAttractingBlock.isCompact_iInter_image_iterate [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : ContinuousOn f D) : IsCompact (⋂ n : ℕ, f^[n] '' D) :=
  isCompact_iInter_image_iterate_of_mapsTo hD.mapsTo hK hf
theorem IsAttractingBlock.nonempty_iInter_image_iterate [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : ContinuousOn f D) (hne : D.Nonempty) :
    (⋂ n : ℕ, f^[n] '' D).Nonempty :=
  nonempty_iInter_image_iterate_of_mapsTo hD.mapsTo hK hf hne
theorem IsAttractingBlock.image_iInter_image_iterate [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : ContinuousOn f D) :
    f '' (⋂ n : ℕ, f^[n] '' D) = ⋂ n : ℕ, f^[n] '' D :=
  image_iInter_image_iterate_of_mapsTo hD.mapsTo hK hf
theorem IsAttractingBlock.eventually_image_iterate_subset [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : ContinuousOn f D) {O : Set X} (hO : IsOpen O)
    (hsub : (⋂ n : ℕ, f^[n] '' D) ⊆ O) : ∀ᶠ n in atTop, f^[n] '' D ⊆ O :=
  eventually_image_iterate_subset_of_mapsTo hD.mapsTo hK hf hO hsub

/-! ### Characterization of compact attractors -/

private theorem exists_isOpen_closure_subset_interior [T2Space X] {C : Set X}
    (hK : IsCompact K) (hC : IsCompact C) (hCK : C ⊆ interior K) :
    ∃ V : Set X, IsOpen V ∧ C ⊆ V ∧ closure V ⊆ interior K := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hCU₁, hBU₂, hU₁₂⟩ := SeparatedNhds.of_isCompact_isCompact hC
    (hK.diff isOpen_interior) (disjoint_left.mpr fun _ hxC hxB ↦ hxB.right (hCK hxC))
  refine ⟨U₁ ∩ interior K, hU₁.inter isOpen_interior, subset_inter hCU₁ hCK, fun x hx ↦ ?_⟩
  have hxK := closure_minimal (inter_subset_right.trans interior_subset) hK.isClosed hx
  have hxU₂ :=
    closure_minimal (inter_subset_left.trans hU₁₂.subset_compl_right) hU₂.isClosed_compl hx
  by_contra hnot; exact hxU₂ (hBU₂ ⟨hxK, hnot⟩)

private theorem exists_nested_isOpen_in_interior [T2Space X] {W : Set X}
    (hK : IsCompact K) (hW : IsOpen W) (hWK : closure W ⊆ interior K) :
    ∃ G : ℕ → Set X, G 0 = W ∧ (∀ r, IsOpen (G r)) ∧
      (∀ r, closure (G r) ⊆ G (r + 1)) ∧ (∀ r, closure (G r) ⊆ interior K) := by
  have hstep : ∀ V : Set X, closure V ⊆ interior K →
      ∃ V' : Set X, IsOpen V' ∧ closure V ⊆ V' ∧ closure V' ⊆ interior K := fun V hVK ↦
    exists_isOpen_closure_subset_interior hK
      (hK.of_isClosed_subset isClosed_closure (hVK.trans interior_subset)) hVK
  choose next hopen hsub hcl using hstep
  let seq : ℕ → {V : Set X // IsOpen V ∧ closure V ⊆ interior K} :=
    Nat.rec ⟨W, hW, hWK⟩ fun _ s ↦ ⟨next s.val s.property.right, hopen _ _, hcl _ _⟩
  exact ⟨fun r ↦ (seq r).val, rfl, fun r ↦ (seq r).property.left,
    fun r ↦ hsub (seq r).val (seq r).property.right, fun r ↦ (seq r).property.right⟩

private theorem isTrappingRegion_nested_iInter (hf : Continuous f) {G : ℕ → Set X} {m : ℕ}
    (hm : 0 < m) (hGopen : ∀ r, IsOpen (G r)) (hGstep : ∀ r, closure (G r) ⊆ G (r + 1))
    (hGcl : ∀ r, closure (G r) ⊆ interior K) (hmK : f^[m] '' K ⊆ G 0) :
    let U : Set X := ⋂ j : Fin m, f^[j.val] ⁻¹' G (m - 1 - j.val)
    IsTrappingRegion f U ∧ closure U ⊆ interior K := by
  intro U
  have hUcl : closure U ⊆ interior K :=
    (closure_mono (iInter_subset _ ⟨0, hm⟩)).trans (by simpa using hGcl (m - 1))
  refine ⟨⟨isOpen_iInter_of_finite fun j ↦ (hGopen _).preimage (hf.iterate j.val), ?_⟩, hUcl⟩
  rintro _ ⟨x, hx, rfl⟩; refine mem_iInter.mpr fun j ↦ ?_
  change f^[j.val] (f x) ∈ G (m - 1 - j.val); rw [← iterate_succ_apply, Nat.succ_eq_add_one]
  by_cases hlt : j.val + 1 < m
  · have hx' := closure_mono (iInter_subset _ ⟨j.val + 1, hlt⟩) hx
    have hfx := closure_mono (image_preimage_subset _ _)
      (image_closure_subset_closure_image (hf.iterate (j.val + 1)) ⟨x, hx', rfl⟩)
    rw [show m - 1 - j.val = (m - 1 - (j.val + 1)) + 1 by omega]; exact hGstep _ hfx
  · rw [show j.val + 1 = m by omega, show m - 1 - j.val = 0 by omega]
    exact hmK (mem_image_of_mem _ (interior_subset (hUcl hx)))

/-- Every compact invariant set `Λ` with a compact neighbourhood uniformly attracted to `Λ` is
`⋂ n, f^[n] '' U` for a trapping region `U` with compact closure inside `interior K`. -/
theorem exists_isTrappingRegion_iInter_eq [T2Space X] (hf : Continuous f)
    (hΛ : IsCompact Λ) (hΛinv : f '' Λ = Λ) (hK : IsCompact K) (hΛK : Λ ⊆ interior K)
    (hatt : ∀ O : Set X, IsOpen O → Λ ⊆ O → ∀ᶠ n in atTop, f^[n] '' K ⊆ O) :
    ∃ U : Set X, IsCompact (closure U) ∧ IsTrappingRegion f U ∧ closure U ⊆ interior K ∧
      Λ = ⋂ n : ℕ, f^[n] '' U := by
  obtain ⟨W, hW, hΛW, hWK⟩ := exists_isOpen_closure_subset_interior hK hΛ hΛK
  obtain ⟨G, hG0, hGopen, hGstep, hGcl⟩ := exists_nested_isOpen_in_interior hK hW hWK
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp (hatt W hW hΛW)
  let m := m0 + 1
  obtain ⟨htrap, hUcl⟩ := isTrappingRegion_nested_iInter hf (Nat.succ_pos m0) hGopen hGstep hGcl
    (hG0.symm ▸ hm0 m (Nat.le_succ m0))
  let U : Set X := ⋂ j : Fin m, f^[j.val] ⁻¹' G (m - 1 - j.val)
  have hGmono : Monotone G := monotone_nat_of_le_succ fun r ↦ subset_closure.trans (hGstep r)
  have hΛU : Λ ⊆ U := subset_iInter fun j x hx ↦
    hGmono (Nat.zero_le _)
      (hG0.symm ▸ hΛW ((mapsTo_iff_image_subset.mpr hΛinv.subset).iterate _ hx))
  refine ⟨U, hK.of_isClosed_subset isClosed_closure (hUcl.trans interior_subset), htrap, hUcl,
    Subset.antisymm (subset_iInter_image_iterate_of_subset_image hΛU hΛinv.superset) fun y hy ↦ ?_⟩
  by_contra hyΛ
  obtain ⟨O, _, hO, _, hΛO, hyO, hdisj⟩ := SeparatedNhds.of_isCompact_isCompact hΛ
    isCompact_singleton (disjoint_singleton_right.mpr hyΛ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hatt O hO hΛO)
  have hUK : U ⊆ K := subset_closure.trans (hUcl.trans interior_subset)
  exact disjoint_left.mp hdisj (hN N le_rfl (image_mono hUK (mem_iInter.mp hy N))) (hyO rfl)

theorem exists_isAttractingBlock_iInter_eq [T2Space X] (hf : Continuous f)
    (hΛ : IsCompact Λ) (hΛinv : f '' Λ = Λ) (hK : IsCompact K) (hΛK : Λ ⊆ interior K)
    (hatt : ∀ O : Set X, IsOpen O → Λ ⊆ O → ∀ᶠ n in atTop, f^[n] '' K ⊆ O) :
    ∃ D : Set X, IsCompact D ∧ IsAttractingBlock f D ∧ D ⊆ interior K ∧
      Λ = ⋂ n : ℕ, f^[n] '' D := by
  obtain ⟨U, hKc, hU, hUcl, hΛU⟩ := exists_isTrappingRegion_iInter_eq hf hΛ hΛinv hK hΛK hatt
  exact ⟨closure U, hKc, hU.isAttractingBlock_closure, hUcl,
    hΛU.trans hU.iInter_image_iterate_closure.symm⟩

/-- **Characterization of compact attractors by compact attracting blocks.** A set `Λ` is
`⋂ n, f^[n] '' D` for some compact attracting block `D` iff `Λ` is compact, satisfies `f '' Λ = Λ`,
and has a compact neighbourhood uniformly attracted to `Λ`. -/
theorem exists_isAttractingBlock_iff_isCompact_attractor [T2Space X] (hf : Continuous f) :
    (∃ D : Set X, IsCompact D ∧ IsAttractingBlock f D ∧ Λ = ⋂ n : ℕ, f^[n] '' D) ↔
      IsCompact Λ ∧ f '' Λ = Λ ∧
        ∃ K : Set X, IsCompact K ∧ Λ ⊆ interior K ∧
          ∀ O : Set X, IsOpen O → Λ ⊆ O → ∀ᶠ n in atTop, f^[n] '' K ⊆ O :=
  ⟨fun ⟨D, hK, hD, hEq⟩ ↦ hEq ▸ ⟨hD.isCompact_iInter_image_iterate hK hf.continuousOn,
    hD.image_iInter_image_iterate hK hf.continuousOn, D, hK,
    hD.iInter_image_iterate_subset_interior,
    fun _ hO hsub ↦ hD.eventually_image_iterate_subset hK hf.continuousOn hO hsub⟩,
   fun ⟨hΛ, hΛinv, _, hK, hΛK, hatt⟩ ↦
    let ⟨D, hDc, hD, _, hEq⟩ := exists_isAttractingBlock_iInter_eq hf hΛ hΛinv hK hΛK hatt
    ⟨D, hDc, hD, hEq⟩⟩

theorem exists_isTrappingRegion_iff_exists_isAttractingBlock :
    (∃ U : Set X, IsCompact (closure U) ∧ IsTrappingRegion f U ∧ Λ = ⋂ n : ℕ, f^[n] '' U) ↔
      ∃ D : Set X, IsCompact D ∧ IsAttractingBlock f D ∧ Λ = ⋂ n : ℕ, f^[n] '' D :=
  ⟨fun ⟨U, hK, hU, hEq⟩ ↦
    ⟨closure U, hK, hU.isAttractingBlock_closure, hEq.trans hU.iInter_image_iterate_closure.symm⟩,
   fun ⟨D, hK, hD, hEq⟩ ↦ ⟨interior D,
    hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hD.isClosed),
    hD.isTrappingRegion_interior, hEq.trans hD.iInter_image_iterate_interior.symm⟩⟩

/-! ### Basin of attraction and openness -/

/-- The **basin of attraction** of `Λ` under `f`: points whose forward iterates tend to `𝓝ˢ Λ`. -/
def attractingBasin (f : X → X) (Λ : Set X) : Set X :=
  {x | Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝ˢ Λ)}

theorem mem_attractingBasin_iff {x : X} :
    x ∈ attractingBasin f Λ ↔ Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝ˢ Λ) := Iff.rfl
theorem mem_attractingBasin_iff_forall_isOpen {x : X} :
    x ∈ attractingBasin f Λ ↔ ∀ O : Set X, IsOpen O → Λ ⊆ O → ∀ᶠ n in atTop, f^[n] x ∈ O := by
  rw [mem_attractingBasin_iff, (hasBasis_nhdsSet Λ).tendsto_right_iff]; simp only [and_imp]
@[simp] theorem preimage_attractingBasin (f : X → X) (Λ : Set X) :
    f ⁻¹' attractingBasin f Λ = attractingBasin f Λ := by
  ext x
  simp only [mem_preimage, mem_attractingBasin_iff, ← iterate_succ_apply, Nat.succ_eq_add_one]
  exact tendsto_add_atTop_iff_nat (f := fun n ↦ f^[n] x) 1

theorem IsAttractingBlock.iUnion_preimage_interior_eq (hD : IsAttractingBlock f D) :
    (⋃ n : ℕ, f^[n] ⁻¹' interior D) = ⋃ n : ℕ, f^[n] ⁻¹' D :=
  Subset.antisymm (iUnion_mono fun _ ↦ preimage_mono interior_subset)
    (iUnion_subset fun n x hx ↦ mem_iUnion.mpr ⟨n + 1, by
      rw [mem_preimage, iterate_succ_apply']
      exact hD.image_subset_interior (mem_image_of_mem f hx)⟩)
theorem IsAttractingBlock.isOpen_iUnion_preimage (hD : IsAttractingBlock f D) (hf : Continuous f) :
    IsOpen (⋃ n : ℕ, f^[n] ⁻¹' D) := by
  rw [← hD.iUnion_preimage_interior_eq]
  exact isOpen_iUnion fun n ↦ isOpen_interior.preimage (hf.iterate n)

/-- The basin of attraction of `⋂ n, f^[n] '' D` for a compact attracting block is
`⋃ n, f^[n] ⁻¹' D`. -/
theorem IsAttractingBlock.attractingBasin_eq_iUnion_preimage [T2Space X]
    (hD : IsAttractingBlock f D) (hK : IsCompact D) (hf : ContinuousOn f D) :
    attractingBasin f (⋂ n : ℕ, f^[n] '' D) = ⋃ n : ℕ, f^[n] ⁻¹' D := by
  ext x; rw [mem_attractingBasin_iff_forall_isOpen, mem_iUnion]
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ O hO hsub ↦ ?_⟩
  · obtain ⟨n, hn⟩ :=
      (hx (interior D) isOpen_interior hD.iInter_image_iterate_subset_interior).exists
    exact ⟨n, mem_preimage.mpr (interior_subset hn)⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hD.eventually_image_iterate_subset hK hf hO hsub)
    refine eventually_atTop.mpr ⟨N + m, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_left m N) hn)
    rw [add_comm m k, iterate_add_apply]; exact hN k (by omega) (mem_image_of_mem _ hm)

/-- The basin of attraction of the attractor of a compact attracting block is open. -/
theorem IsAttractingBlock.isOpen_attractingBasin [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : Continuous f) : IsOpen (attractingBasin f (⋂ n : ℕ, f^[n] '' D)) := by
  rw [hD.attractingBasin_eq_iUnion_preimage hK hf.continuousOn]; exact hD.isOpen_iUnion_preimage hf

theorem IsTrappingRegion.attractingBasin_eq_iUnion_preimage [T2Space X]
    (hU : IsTrappingRegion f U) (hK : IsCompact (closure U)) (hf : ContinuousOn f (closure U)) :
    attractingBasin f (⋂ n : ℕ, f^[n] '' U) = ⋃ n : ℕ, f^[n] ⁻¹' U := by
  rw [← hU.iInter_image_iterate_closure,
    hU.isAttractingBlock_closure.attractingBasin_eq_iUnion_preimage hK hf]
  refine Subset.antisymm (iUnion_subset fun n x hx ↦ mem_iUnion.mpr ⟨n + 1, ?_⟩)
    (iUnion_mono fun _ ↦ preimage_mono subset_closure)
  rw [mem_preimage, iterate_succ_apply']
  exact hU.image_closure_subset (mem_image_of_mem f hx)
theorem IsTrappingRegion.isOpen_attractingBasin [T2Space X] (hU : IsTrappingRegion f U)
    (hK : IsCompact (closure U)) (hf : Continuous f) :
    IsOpen (attractingBasin f (⋂ n : ℕ, f^[n] '' U)) := by
  rw [hU.attractingBasin_eq_iUnion_preimage hK hf.continuousOn]
  exact isOpen_iUnion fun n ↦ hU.isOpen.preimage (hf.iterate n)

end TauCeti

/-! ### Continuous-time flows and semiflows -/

namespace Flow
open TauCeti
variable {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]

section Monoid
variable [AddMonoid τ] (φ : Flow τ X) {U D A N : Set X}

theorem map_nsmul_eq_iterate (t : τ) (n : ℕ) : φ (n • t) = (φ t)^[n] := by
  induction n with
  | zero => simp [Flow.map_zero]
  | succ n ih => ext x; rw [succ_nsmul', φ.map_add, ih, iterate_succ_apply']
theorem isTrappingRegion_nsmul {t : τ} (h : IsTrappingRegion (φ t) U) {k : ℕ} (hk : 0 < k) :
    IsTrappingRegion (φ (k • t)) U := by rw [φ.map_nsmul_eq_iterate]; exact h.iterate hk
theorem isAttractingBlock_nsmul {t : τ} (h : IsAttractingBlock (φ t) D) {k : ℕ} (hk : 0 < k) :
    IsAttractingBlock (φ (k • t)) D := by rw [φ.map_nsmul_eq_iterate]; exact h.iterate hk
/-- If `N ⊆ A` is closed in an invariant set `A`, `V` is open with `V ∩ A ⊆ N`, and `φ t '' N ⊆ V`,
then `N` (in `A`) is an attracting block of `φ.restrict hA t`. -/
theorem isAttractingBlock_restrict (hA : IsInvariant φ A) (t : τ)
    (hN : IsClosed ((Subtype.val : A → X) ⁻¹' N)) {V : Set X} (hV : IsOpen V) (hVN : V ∩ A ⊆ N)
    (htrap : φ t '' N ⊆ V) :
    IsAttractingBlock (φ.restrict hA t) ((Subtype.val : A → X) ⁻¹' N) := by
  refine ⟨hN, Subset.trans ?_
    (interior_maximal (fun a ha ↦ hVN ⟨ha, a.property⟩) (hV.preimage continuous_subtypeVal))⟩
  rintro _ ⟨a, ha, rfl⟩; exact htrap ⟨a.val, ha, rfl⟩
theorem isTrappingRegion_interior_restrict (hA : IsInvariant φ A) (t : τ)
    (hN : IsClosed ((Subtype.val : A → X) ⁻¹' N)) {V : Set X} (hV : IsOpen V) (hVN : V ∩ A ⊆ N)
    (htrap : φ t '' N ⊆ V) :
    IsTrappingRegion (φ.restrict hA t) (interior ((Subtype.val : A → X) ⁻¹' N)) :=
  (φ.isAttractingBlock_restrict hA t hN hV hVN htrap).isTrappingRegion_interior
end Monoid

section Group
variable [AddGroup τ] (φ : Flow τ X) {W R : Set X}
theorem isRepellingRegion_iff_isTrappingRegion_neg (t : τ) :
    IsRepellingRegion (φ t) W ↔ IsTrappingRegion (φ (-t)) W :=
  isRepellingRegion_homeomorph_iff (φ.toHomeomorph t)
theorem isRepellingBlock_iff_isAttractingBlock_neg (t : τ) :
    IsRepellingBlock (φ t) R ↔ IsAttractingBlock (φ (-t)) R :=
  isRepellingBlock_homeomorph_iff (φ.toHomeomorph t)
end Group

section Reverse
variable [AddCommGroup τ] [ContinuousNeg τ] (φ : Flow τ X) {U D : Set X}
theorem isTrappingRegion_reverse_iff (t : τ) :
    IsTrappingRegion (φ.reverse t) U ↔ IsRepellingRegion (φ t) U :=
  (φ.isRepellingRegion_iff_isTrappingRegion_neg t).symm
theorem isAttractingBlock_reverse_iff (t : τ) :
    IsAttractingBlock (φ.reverse t) D ↔ IsRepellingBlock (φ t) D :=
  (φ.isRepellingBlock_iff_isAttractingBlock_neg t).symm
end Reverse

section Semiflow
variable (φ : Flow (AddSubmonoid.nonneg ℝ) X) {D : Set X}

private theorem coe_nsmul_nonneg (n : ℕ) (t : AddSubmonoid.nonneg ℝ) :
    ((n • t : AddSubmonoid.nonneg ℝ) : ℝ) = (n : ℝ) * (t : ℝ) := by simp [nsmul_eq_mul]
private theorem exists_nsmul_eq_add {t₀ : AddSubmonoid.nonneg ℝ} (ht₀ : (0 : ℝ) < t₀)
    (t : AddSubmonoid.nonneg ℝ) : ∃ (n : ℕ) (r : AddSubmonoid.nonneg ℝ), n • t₀ = t + r := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ) / (t₀ : ℝ))
  have hle : (t : ℝ) ≤ (n : ℝ) * (t₀ : ℝ) := by have := (div_lt_iff₀ ht₀).mp hn; linarith
  exact ⟨n, ⟨(n : ℝ) * (t₀ : ℝ) - (t : ℝ), sub_nonneg.mpr hle⟩, by ext; simp [nsmul_eq_mul]⟩
private theorem image_add_eq (a b : AddSubmonoid.nonneg ℝ) (s : Set X) :
    φ (a + b) '' s = φ a '' (φ b '' s) := by
  rw [← image_comp]; exact image_congr fun x _ ↦ φ.map_add a b x
private theorem image_iInter_image_nonneg_subset (hinv : IsInvariant φ D)
    (t : AddSubmonoid.nonneg ℝ) :
    φ t '' (⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D) ⊆ ⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D := by
  rintro _ ⟨x, hx, rfl⟩; refine mem_iInter.mpr fun s ↦ ?_
  by_cases hst : (s : ℝ) ≤ (t : ℝ)
  · let r : AddSubmonoid.nonneg ℝ := ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hst⟩
    rw [show t = s + r by ext; simp [r], φ.map_add]
    exact mem_image_of_mem _ (hinv r (by simpa using mem_iInter.mp hx 0))
  · let r : AddSubmonoid.nonneg ℝ := ⟨(s : ℝ) - (t : ℝ), sub_nonneg.mpr (le_of_not_ge hst)⟩
    obtain ⟨y, hyD, rfl⟩ := mem_iInter.mp hx r
    rw [← φ.map_add, show t + r = s by ext; simp [r]]; exact mem_image_of_mem _ hyD

/-- For a forward-invariant set `D` of a semiflow and `t₀ > 0`,
`⋂_{t ≥ 0} φ t '' D = ⋂ n : ℕ, (φ t₀)^[n] '' D`. -/
theorem iInter_image_nonneg_eq_iInter_iterate (hinv : IsInvariant φ D)
    {t₀ : AddSubmonoid.nonneg ℝ} (ht₀ : (0 : ℝ) < t₀) :
    (⋂ t : AddSubmonoid.nonneg ℝ, φ t '' D) = ⋂ n : ℕ, (φ t₀)^[n] '' D := by
  refine Subset.antisymm (subset_iInter fun n ↦ ?_) (subset_iInter fun t ↦ ?_)
  · rw [← φ.map_nsmul_eq_iterate]; exact iInter_subset _ (n • t₀)
  · obtain ⟨n, r, hsum⟩ := exists_nsmul_eq_add ht₀ t
    refine (iInter_subset _ n).trans ?_
    rw [← φ.map_nsmul_eq_iterate, hsum, φ.image_add_eq]
    exact image_mono ((isInvariant_iff_image _ _).mp hinv r)

theorem isCompact_iInter_image_nonneg [T2Space X] (hK : IsCompact D) (hinv : IsInvariant φ D)
    {t₀ : AddSubmonoid.nonneg ℝ} (ht₀ : (0 : ℝ) < t₀) (hD : IsAttractingBlock (φ t₀) D) :
    IsCompact (⋂ t : AddSubmonoid.nonneg ℝ, φ t '' D) :=
  φ.iInter_image_nonneg_eq_iInter_iterate hinv ht₀ ▸
    hD.isCompact_iInter_image_iterate hK (φ.continuous_toFun t₀).continuousOn

/-- Every time map `φ t` of a semiflow carries `⋂_{s ≥ 0} φ s '' D` onto itself. -/
theorem image_iInter_image_nonneg [T2Space X] (hK : IsCompact D) (hinv : IsInvariant φ D)
    {t₀ : AddSubmonoid.nonneg ℝ} (ht₀ : (0 : ℝ) < t₀) (hD : IsAttractingBlock (φ t₀) D)
    (t : AddSubmonoid.nonneg ℝ) :
    φ t '' (⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D) = ⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D := by
  set Λ := ⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D
  have hΛt₀ : φ t₀ '' Λ = Λ := by
    rw [show Λ = ⋂ n : ℕ, (φ t₀)^[n] '' D from φ.iInter_image_nonneg_eq_iInter_iterate hinv ht₀]
    exact hD.image_iInter_image_iterate hK (φ.continuous_toFun t₀).continuousOn
  have hiter : ∀ k : ℕ, (φ t₀)^[k] '' Λ = Λ := fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [iterate_succ', image_comp, ih, hΛt₀]
  refine Subset.antisymm (φ.image_iInter_image_nonneg_subset hinv t) ?_
  obtain ⟨n, r, hsum⟩ := exists_nsmul_eq_add ht₀ t
  calc Λ = (φ t₀)^[n] '' Λ := (hiter n).symm
    _ = φ (t + r) '' Λ := by rw [← φ.map_nsmul_eq_iterate, hsum]
    _ = φ t '' (φ r '' Λ) := φ.image_add_eq t r Λ
    _ ⊆ φ t '' Λ := image_mono (φ.image_iInter_image_nonneg_subset hinv r)

/-- The attractor `⋂_{s ≥ 0} φ s '' D` uniformly attracts `D` in continuous time. -/
theorem eventually_image_nonneg_subset [T2Space X] (hK : IsCompact D) (hinv : IsInvariant φ D)
    {t₀ : AddSubmonoid.nonneg ℝ} (ht₀ : (0 : ℝ) < t₀) (hD : IsAttractingBlock (φ t₀) D)
    {O : Set X} (hO : IsOpen O) (hsub : (⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D) ⊆ O) :
    ∀ᶠ t in atTop, φ t '' D ⊆ O := by
  rw [φ.iInter_image_nonneg_eq_iInter_iterate hinv ht₀] at hsub
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hD.eventually_image_iterate_subset hK (φ.continuous_toFun t₀).continuousOn hO hsub)
  refine eventually_atTop.mpr ⟨N • t₀, fun t ht ↦ ?_⟩
  let r : AddSubmonoid.nonneg ℝ :=
    ⟨(t : ℝ) - ((N • t₀ : AddSubmonoid.nonneg ℝ) : ℝ), sub_nonneg.mpr ht⟩
  rw [show t = N • t₀ + r by ext; simp [r], φ.image_add_eq, φ.map_nsmul_eq_iterate]
  exact (image_mono ((isInvariant_iff_image _ _).mp hinv r)).trans (hN N le_rfl)

/-- The continuous-time basin of attraction of `⋂_{s ≥ 0} φ s '' D` coincides with the discrete
basin for `φ t₀`. -/
theorem setOf_tendsto_nonneg_nhdsSet_eq_attractingBasin [T2Space X] (hK : IsCompact D)
    (hinv : IsInvariant φ D) {t₀ : AddSubmonoid.nonneg ℝ} (ht₀ : (0 : ℝ) < t₀)
    (hD : IsAttractingBlock (φ t₀) D) :
    {x | Tendsto (fun t : AddSubmonoid.nonneg ℝ ↦ φ t x) atTop
      (𝓝ˢ (⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D))} =
      attractingBasin (φ t₀) (⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D) := by
  set Λ := ⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D
  ext x; rw [mem_ofPred_eq, (hasBasis_nhdsSet Λ).tendsto_right_iff,
    mem_attractingBasin_iff_forall_isOpen]
  refine ⟨fun hx O hO hΛO ↦ ?_, fun hx O ⟨hO, hΛO⟩ ↦ ?_⟩
  · obtain ⟨T, hT⟩ := eventually_atTop.mp (hx O ⟨hO, hΛO⟩)
    obtain ⟨N, r, hNr⟩ := exists_nsmul_eq_add ht₀ T
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩; rw [← φ.map_nsmul_eq_iterate]
    have hNn : N • t₀ ≤ n • t₀ := by
      change ((N • t₀ : AddSubmonoid.nonneg ℝ) : ℝ) ≤ ((n • t₀ : AddSubmonoid.nonneg ℝ) : ℝ)
      rw [coe_nsmul_nonneg, coe_nsmul_nonneg]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht₀.le
    exact hT (n • t₀) (le_trans (le_trans (le_add_of_nonneg_right r.property) hNr.ge) hNn)
  · have hx' : x ∈ attractingBasin (φ t₀) (⋂ n : ℕ, (φ t₀)^[n] '' D) := by
      rw [← φ.iInter_image_nonneg_eq_iInter_iterate hinv ht₀]
      exact mem_attractingBasin_iff_forall_isOpen.mpr hx
    rw [hD.attractingBasin_eq_iUnion_preimage hK (φ.continuous_toFun t₀).continuousOn,
      mem_iUnion] at hx'
    obtain ⟨m, hm⟩ := hx'
    obtain ⟨T, hT⟩ := eventually_atTop.mp (φ.eventually_image_nonneg_subset hK hinv ht₀ hD hO hΛO)
    refine eventually_atTop.mpr ⟨T + m • t₀, fun t ht ↦ ?_⟩
    have ht' : (T : ℝ) + ((m • t₀ : AddSubmonoid.nonneg ℝ) : ℝ) ≤ (t : ℝ) := ht
    let r : AddSubmonoid.nonneg ℝ := ⟨(t : ℝ) - ((m • t₀ : AddSubmonoid.nonneg ℝ) : ℝ),
      sub_nonneg.mpr (le_trans (le_add_of_nonneg_left T.property) ht)⟩
    have hrT : T ≤ r := by change (T : ℝ) ≤ _; linarith
    rw [show t = r + m • t₀ by ext; simp [r], φ.map_add, φ.map_nsmul_eq_iterate]
    exact hT r hrT (mem_image_of_mem _ hm)

/-- The continuous-time basin of attraction of `⋂_{s ≥ 0} φ s '' D` is open. -/
theorem isOpen_setOf_tendsto_nonneg_nhdsSet_iInter [T2Space X] (hK : IsCompact D)
    (hinv : IsInvariant φ D) {t₀ : AddSubmonoid.nonneg ℝ} (ht₀ : (0 : ℝ) < t₀)
    (hD : IsAttractingBlock (φ t₀) D) :
    IsOpen {x | Tendsto (fun t : AddSubmonoid.nonneg ℝ ↦ φ t x) atTop
      (𝓝ˢ (⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D))} := by
  rw [φ.setOf_tendsto_nonneg_nhdsSet_eq_attractingBasin hK hinv ht₀ hD,
    φ.iInter_image_nonneg_eq_iInter_iterate hinv ht₀]
  exact hD.isOpen_attractingBasin hK (φ.continuous_toFun t₀)
end Semiflow

section RealFlow
variable (φ : Flow ℝ X) {D : Set X}

private theorem isInvariant_restrictNonneg (hinv : IsForwardInvariant φ D) :
    IsInvariant φ.restrictNonneg D := fun t _ hx ↦ hinv t.property hx
theorem biInter_image_nonneg_eq_iInter_restrictNonneg (D : Set X) :
    (⋂ (t : ℝ) (_ : 0 ≤ t), φ t '' D) = ⋂ t : AddSubmonoid.nonneg ℝ, φ.restrictNonneg t '' D := by
  ext x; simp only [mem_iInter, Subtype.forall]; rfl
theorem isCompact_biInter_image_nonneg [T2Space X] (hK : IsCompact D)
    (hinv : IsForwardInvariant φ D) {t₀ : ℝ} (ht₀ : 0 < t₀) (hD : IsAttractingBlock (φ t₀) D) :
    IsCompact (⋂ (t : ℝ) (_ : 0 ≤ t), φ t '' D) :=
  φ.biInter_image_nonneg_eq_iInter_restrictNonneg D ▸
    φ.restrictNonneg.isCompact_iInter_image_nonneg hK
      (φ.isInvariant_restrictNonneg hinv) (t₀ := ⟨t₀, ht₀.le⟩) ht₀ hD

/-- Every time map `φ t` (`t : ℝ`) carries `⋂_{s ≥ 0} φ s '' D` onto itself. -/
theorem image_biInter_image_nonneg [T2Space X] (hK : IsCompact D)
    (hinv : IsForwardInvariant φ D) {t₀ : ℝ} (ht₀ : 0 < t₀) (hD : IsAttractingBlock (φ t₀) D)
    (t : ℝ) :
    φ t '' (⋂ (s : ℝ) (_ : 0 ≤ s), φ s '' D) = ⋂ (s : ℝ) (_ : 0 ≤ s), φ s '' D := by
  set Λ := ⋂ (s : ℝ) (_ : 0 ≤ s), φ s '' D
  have hnonneg : ∀ s : ℝ, 0 ≤ s → φ s '' Λ = Λ := fun s hs ↦ by
    rw [show Λ = ⋂ r : AddSubmonoid.nonneg ℝ, φ.restrictNonneg r '' D from
      φ.biInter_image_nonneg_eq_iInter_restrictNonneg D]
    exact φ.restrictNonneg.image_iInter_image_nonneg hK
      (φ.isInvariant_restrictNonneg hinv) (t₀ := ⟨t₀, ht₀.le⟩) ht₀ hD ⟨s, hs⟩
  by_cases ht : 0 ≤ t
  · exact hnonneg t ht
  · calc φ t '' Λ = φ t '' (φ (-t) '' Λ) := by rw [hnonneg (-t) (neg_nonneg.mpr (le_of_not_ge ht))]
      _ = (fun x ↦ φ t (φ (-t) x)) '' Λ := (image_comp _ _ _).symm
      _ = Λ := by simp [← φ.map_add, Flow.map_zero]

theorem eventually_image_atTop_subset [T2Space X] (hK : IsCompact D)
    (hinv : IsForwardInvariant φ D) {t₀ : ℝ} (ht₀ : 0 < t₀) (hD : IsAttractingBlock (φ t₀) D)
    {O : Set X} (hO : IsOpen O) (hsub : (⋂ (s : ℝ) (_ : 0 ≤ s), φ s '' D) ⊆ O) :
    ∀ᶠ t : ℝ in atTop, φ t '' D ⊆ O := by
  rw [φ.biInter_image_nonneg_eq_iInter_restrictNonneg] at hsub
  obtain ⟨T, hT⟩ := eventually_atTop.mp (φ.restrictNonneg.eventually_image_nonneg_subset hK
    (φ.isInvariant_restrictNonneg hinv) (t₀ := ⟨t₀, ht₀.le⟩) ht₀ hD hO hsub)
  exact eventually_atTop.mpr ⟨T.val, fun t ht ↦ hT ⟨t, le_trans T.property ht⟩ ht⟩

/-- The continuous-time basin `{x | Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓝ˢ Λ)}` is open. -/
theorem isOpen_setOf_tendsto_atTop_nhdsSet_biInter [T2Space X] (hK : IsCompact D)
    (hinv : IsForwardInvariant φ D) {t₀ : ℝ} (ht₀ : 0 < t₀) (hD : IsAttractingBlock (φ t₀) D) :
    IsOpen {x | Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓝ˢ (⋂ (s : ℝ) (_ : 0 ≤ s), φ s '' D))} := by
  have heq : {x | Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓝ˢ (⋂ (s : ℝ) (_ : 0 ≤ s), φ s '' D))} =
      {x | Tendsto (fun t : AddSubmonoid.nonneg ℝ ↦ φ.restrictNonneg t x) atTop
        (𝓝ˢ (⋂ s : AddSubmonoid.nonneg ℝ, φ.restrictNonneg s '' D))} := by
    rw [φ.biInter_image_nonneg_eq_iInter_restrictNonneg]
    ext x; simp only [mem_ofPred_eq, tendsto_def, mem_atTop_sets, mem_preimage]
    refine forall₂_congr fun S _ ↦ ⟨fun ⟨T, hT⟩ ↦ ⟨⟨max T 0, le_max_right _ _⟩, fun t ht ↦
      hT t.val (le_trans (le_max_left _ _) ht)⟩, fun ⟨T, hT⟩ ↦ ⟨T.val, fun t ht ↦
      hT ⟨t, le_trans T.property ht⟩ ht⟩⟩
  rw [heq]
  exact φ.restrictNonneg.isOpen_setOf_tendsto_nonneg_nhdsSet_iInter hK
    (φ.isInvariant_restrictNonneg hinv) (t₀ := ⟨t₀, ht₀.le⟩) ht₀ hD
end RealFlow
end Flow

/-! ### Concrete checks and sharpness counterexamples -/

section Examples
open TauCeti

private theorem abs_eq_zero_of_le_inv_two_pow {y : ℝ} (h : ∀ n : ℕ, |y| ≤ 1 / 2 ^ n) : y = 0 := by
  by_contra hy0; obtain ⟨n, hn⟩ := exists_nat_gt (1 / |y|)
  have h1 : 1 / |y| < (2 : ℝ) ^ n := lt_trans hn (by exact_mod_cast Nat.lt_two_pow_self)
  have h2 : 1 / (2 : ℝ) ^ n < |y| := by
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (abs_pos.mpr hy0)).mp h1]
  linarith [h n]
private theorem not_isTrappingRegion_id_Ioo : ¬ IsTrappingRegion (id : ℝ → ℝ) (Ioo (-1) 1) := by
  intro h; rcases isTrappingRegion_id_iff_eq_empty_or_univ.mp h with h | h
  · exact Set.notMem_empty (0 : ℝ) (h ▸ ⟨by norm_num, by norm_num⟩)
  · linarith [(show (2 : ℝ) ∈ Ioo (-1 : ℝ) 1 from h.symm ▸ mem_univ 2).right]
private theorem closure_Ioo_neg_one_one : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 :=
  closure_Ioo (by norm_num)

/-- Check: `x / 2` traps `(-1, 1)` (not at `k = 0`), has attracting block `[-1, 1]` and Λ = {0}. -/
example : IsTrappingRegion (fun x : ℝ ↦ x / 2) (Ioo (-1) 1) ∧
    ¬ IsTrappingRegion (fun x : ℝ ↦ x / 2)^[0] (Ioo (-1) 1) ∧
    IsAttractingBlock (fun x : ℝ ↦ x / 2) (Icc (-1) 1) ∧
    (⋂ n : ℕ, (fun x : ℝ ↦ x / 2)^[n] '' Icc (-1) 1) = {0} := by
  have htrap : IsTrappingRegion (fun x : ℝ ↦ x / 2) (Ioo (-1) 1) :=
    ⟨isOpen_Ioo, by
      rw [closure_Ioo_neg_one_one]; rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩⟩
  refine ⟨htrap, by simpa using not_isTrappingRegion_id_Ioo,
    by simpa [closure_Ioo_neg_one_one] using htrap.isAttractingBlock_closure,
    Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (abs_eq_zero_of_le_inv_two_pow fun n ↦ ?_))
      (singleton_subset_iff.mpr (mem_iInter.mpr fun n ↦ ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩))⟩
  · have hiter : ∀ k : ℕ, ∀ x : ℝ, (fun z : ℝ ↦ z / 2)^[k] x = x / 2 ^ k := fun k x ↦ by
      induction k with | zero => simp | succ k ih => rw [iterate_succ_apply', ih]; ring
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := mem_iInter.mp hy n
    rw [hiter n x, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hx1, hx2⟩) (by positivity)
  · induction n with | zero => rfl | succ n ih => rw [iterate_succ_apply', ih]; norm_num

/-- Check: `(-1, 1)` is forward invariant for `id` on `ℝ`, but not a trapping region. -/
example : MapsTo (id : ℝ → ℝ) (Ioo (-1) 1) (Ioo (-1) 1) ∧
    ¬ IsTrappingRegion (id : ℝ → ℝ) (Ioo (-1) 1) := ⟨mapsTo_id _, not_isTrappingRegion_id_Ioo⟩

/-- Check: for `-x / 2` on `ℝ`, `(-1, 3)` is trapped by `f^[2]` but not by `f`. -/
example : IsTrappingRegion (fun x : ℝ ↦ -x / 2)^[2] (Ioo (-1) 3) ∧
    ¬ IsTrappingRegion (fun x : ℝ ↦ -x / 2) (Ioo (-1) 3) := by
  have hcl : closure (Ioo (-1 : ℝ) 3) = Icc (-1) 3 := closure_Ioo (by norm_num)
  refine ⟨⟨isOpen_Ioo, by rw [hcl]; rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; simp only [iterate_succ,
    iterate_zero, Function.comp_apply, id_eq]; exact ⟨by linarith, by linarith⟩⟩, fun h ↦ ?_⟩
  linarith [(h.image_closure_subset (mem_image_of_mem _
    (hcl.symm ▸ ⟨by norm_num, le_rfl⟩ : (3 : ℝ) ∈ closure (Ioo (-1) 3)))).left]

/-- Check: for `2 * x` on `ℝ`, `(-1, 1)` is a repelling region and not a trapping region. -/
example : IsRepellingRegion (fun x : ℝ ↦ 2 * x) (Ioo (-1) 1) ∧
    ¬ IsTrappingRegion (fun x : ℝ ↦ 2 * x) (Ioo (-1) 1) := by
  refine ⟨⟨isOpen_Ioo, ?_⟩, fun h ↦ ?_⟩
  · rw [closure_Ioo_neg_one_one]; rintro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · linarith [(h.image_closure_subset (mem_image_of_mem _ (closure_Ioo_neg_one_one.symm ▸
      ⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ closure (Ioo (-1) 1)))).right]

/-- Sharpness of `IsCompact D`: `[0, ∞)` is a nonempty attracting block of `x + 1`, with `Λ = ∅`. -/
example : IsAttractingBlock (fun x : ℝ ↦ x + 1) (Ici 0) ∧ (Ici (0 : ℝ)).Nonempty ∧
    (⋂ n : ℕ, (fun x : ℝ ↦ x + 1)^[n] '' Ici (0 : ℝ)) = ∅ := by
  refine ⟨⟨isClosed_Ici, ?_⟩, ⟨0, le_rfl⟩, eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
  · rw [interior_Ici]; rintro _ ⟨x, hx, rfl⟩
    change (0 : ℝ) < x + 1; linarith [show (0 : ℝ) ≤ x from hx]
  · obtain ⟨n, hn⟩ := exists_nat_gt y; obtain ⟨x, hx, hxy⟩ := mem_iInter.mp hy n
    have hiter : ∀ k : ℕ, (fun z : ℝ ↦ z + 1)^[k] x = x + k := fun k ↦ by
      induction k with | zero => simp | succ k ih => rw [iterate_succ_apply', ih]; push_cast; ring
    rw [hiter n] at hxy; linarith [show (0 : ℝ) ≤ x from hx]

/-- Sharpness of `ContinuousOn f D`: discontinuous map on `[0, 1]` with `Λ = ∅`. -/
example : let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 / 2 else x / 2
    IsAttractingBlock f (Icc 0 1) ∧ IsCompact (Icc (0 : ℝ) 1) ∧
      (⋂ n : ℕ, f^[n] '' Icc (0 : ℝ) 1) = ∅ := by
  intro f
  have hstep : ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1,
      0 < f^[n + 1] x ∧ f^[n + 1] x ≤ 1 / 2 ^ (n + 1) := fun n x ⟨hx0, hx1⟩ ↦ by
    induction n with
    | zero =>
      rw [zero_add, iterate_one]; by_cases h0 : x = 0
      · simp [f, h0]
      · rw [show f x = x / 2 from ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]
        exact ⟨by linarith [lt_of_le_of_ne hx0 (Ne.symm h0)], by linarith⟩
    | succ n ih =>
      rw [iterate_succ_apply', show f (f^[n + 1] x) = f^[n + 1] x / 2 from
        ite_eq_right_iff.mpr fun h ↦ (ih.left.ne' h).elim]
      exact ⟨half_pos ih.left, by calc f^[n + 1] x / 2 ≤ (1 / 2 ^ (n + 1)) / 2 := by linarith
        _ = 1 / 2 ^ (n + 2) := by ring⟩
  refine ⟨⟨isClosed_Icc, ?_⟩, isCompact_Icc, eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
  · rw [interior_Icc]; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := hstep 0 x hx
    exact ⟨by simpa using h1, by linarith [show f x ≤ 1 / 2 by simpa using h2]⟩
  · have hypos : 0 < y := by obtain ⟨x, hx, rfl⟩ := mem_iInter.mp hy 1; exact (hstep 0 x hx).left
    refine hypos.ne' (abs_eq_zero_of_le_inv_two_pow fun n ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := mem_iInter.mp hy (n + 1); rw [abs_of_pos hypos]
    exact (hstep n x hx).right.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_succ n)))

/-- Sharpness of `[T2Space X]`: indiscrete `ℕ` with `n ↦ n + 1` on `univ` gives `Λ = ∅`. -/
example : letI : TopologicalSpace ℕ := ⊤
    IsAttractingBlock (fun n : ℕ ↦ n + 1) univ ∧ IsCompact (univ : Set ℕ) ∧
      Continuous (fun n : ℕ ↦ n + 1) ∧
      (⋂ n : ℕ, (fun m : ℕ ↦ m + 1)^[n] '' (univ : Set ℕ)) = ∅ := by
  let _ : TopologicalSpace ℕ := ⊤
  refine ⟨isAttractingBlock_univ _, isCompact_iff_ultrafilter_le_nhds.mpr fun _ _ ↦
    ⟨0, mem_univ _, by simp [nhds_top]⟩, continuous_top,
    eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_⟩
  obtain ⟨m, -, hm⟩ := mem_iInter.mp hk (k + 1)
  have hiter : ∀ n : ℕ, (fun a : ℕ ↦ a + 1)^[n] m = m + n := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [iterate_succ_apply', ih]; omega
  rw [hiter] at hm; omega

/-- Sharpness of `IsAttractingBlock` for basin openness: for `2 * x` on `{0}`, basin is not open. -/
example : Continuous (fun x : ℝ ↦ 2 * x) ∧ MapsTo (fun x : ℝ ↦ 2 * x) {0} {0} ∧
    (⋂ n : ℕ, (fun x : ℝ ↦ 2 * x)^[n] '' ({0} : Set ℝ)) = {0} ∧
    ¬ IsOpen (attractingBasin (fun x : ℝ ↦ 2 * x) ({0} : Set ℝ)) := by
  have hiter : ∀ n : ℕ, ∀ x : ℝ, (fun z : ℝ ↦ 2 * z)^[n] x = 2 ^ n * x := fun n x ↦ by
    induction n with | zero => simp | succ n ih => rw [iterate_succ_apply', ih]; ring
  refine ⟨continuous_const.mul continuous_id, by simp [MapsTo], by ext y; simp [hiter], fun ho ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho 0 (mem_attractingBasin_iff_forall_isOpen.mpr
    fun O _ hsub ↦ Eventually.of_forall fun n ↦ by rw [hiter]; simpa using hsub (mem_singleton 0))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((mem_attractingBasin_iff_forall_isOpen.mp (hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith))
    (Ioo (-1) 1) isOpen_Ioo (by simp))
  have hzero : δ / 2 = 0 := abs_eq_zero_of_le_inv_two_pow fun n ↦ by
    have h1 : |2 ^ (N + n) * (δ / 2)| ≤ 1 := by
      rw [← hiter]; exact (abs_lt.mpr (hN (N + n) (Nat.le_add_right N n))).le
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (N + n))] at h1
    have hpow : (2 : ℝ) ^ n ≤ 2 ^ (N + n) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_add_left n N)
    rw [le_div_iff₀ (by positivity)]; nlinarith [abs_nonneg (δ / 2)]
  linarith
end Examples
