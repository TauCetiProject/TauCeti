/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.GroupTheory.IsPerfect
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Pairwise surjectivity for products of perfect groups

Surjections onto finitely many perfect groups are jointly surjective if they are
surjective in pairs. Intersect the other kernels one at a time. At each step a
commutator lies in both kernels and still maps onto the chosen perfect factor.

For groups whose proper normal subgroups are central, it suffices to separate the
inverse images of the centers. This applies to symplectic groups over infinite fields.
-/

public section

open Function Subgroup

namespace MonoidHom

variable {G : Type*} [Group G] {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]

/-- Killing finitely many other coordinates leaves the image in a perfect factor
unchanged if all the corresponding pairs of projections are surjective. -/
theorem map_iInf_ker_eq_top_of_surjective_prod {f : ∀ i, G →* H i} {i : ι}
    [Group.IsPerfect (H i)] (hi : Surjective (f i)) {s : Set ι} (hs : s.Finite)
    (hp : ∀ j ∈ s, Surjective ((f i).prod (f j))) :
    (⨅ j ∈ s, (f j).ker).map (f i) = ⊤ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [Subgroup.map_top, range_eq_top.mpr hi]
  | @insert j s _ _ ih =>
    have hj : ⊤ ≤ (f j).ker.map (f i) := by
      intro y _
      obtain ⟨x, hx⟩ := hp j (Set.mem_insert j s) (y, 1)
      simp only [prod_apply, Prod.mk.injEq] at hx
      exact ⟨x, mem_ker.mpr hx.2, hx.1⟩
    have hrest := ih (fun k hk ↦ hp k (Set.mem_insert_of_mem j hk))
    let N := ⨅ k ∈ s, (f k).ker
    have hN : N.Normal := normal_iInf_normal fun _ ↦ normal_iInf_normal fun _ ↦ normal_ker _
    have hle : (f j).ker ⊓ N ≤ ⨅ k ∈ insert j s, (f k).ker := by
      refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
      rcases Set.mem_insert_iff.mp hk with rfl | hk
      · exact inf_le_left
      exact inf_le_right.trans (iInf₂_le k hk)
    apply top_unique
    rw [← Group.IsPerfect.commutator_eq_top (G := H i)]
    exact (commutator_le_map_commutator hj hrest.ge).trans
      (Subgroup.map_mono ((commutator_le_inf _ N).trans hle))

/-- A tuple lifts if it can be lifted on the nonperfect factors and all projections
to pairs are surjective. Thus any constraints beyond pairs are confined to the
nonperfect factors. -/
theorem mem_range_pi_of_surjective_prod [Finite ι]
    {f : ∀ i, G →* H i} (hf : ∀ i, Surjective (f i))
    (hpair : Pairwise fun i j ↦ Surjective ((f i).prod (f j))) {y : ∀ i, H i} {x : G}
    (hx : ∀ i, ¬ Group.IsPerfect (H i) → f i x = y i) : y ∈ (MonoidHom.pi f).range := by
  classical
  let z := (MonoidHom.pi f x)⁻¹ * y
  suffices hz : z ∈ (MonoidHom.pi f).range by
    simpa [z] using (MonoidHom.pi f).range.mul_mem ⟨x, rfl⟩ hz
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  by_cases hp : Group.IsPerfect (H i)
  case neg =>
    have hy : z i = 1 := by simp [z, hx i hp]
    simp [hy]
  have he := map_iInf_ker_eq_top_of_surjective_prod (f := f) (hf i)
    (Set.toFinite {j | j ≠ i}) (fun _ hj ↦ hpair (Ne.symm hj))
  obtain ⟨x, hx, hxi⟩ := Subgroup.mem_map.mp (he ▸ Subgroup.mem_top (z i))
  refine ⟨x, funext fun j ↦ ?_⟩
  rw [pi_apply]
  by_cases hj : j = i
  · subst j
    rwa [Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne hj]
  exact mem_ker.mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx j) hj)

/-- A family of surjections onto finitely many perfect groups is jointly surjective
if every two distinct coordinates are jointly surjective. The single-coordinate
hypotheses also cover a singleton index type. -/
theorem surjective_pi_of_surjective_prod [Finite ι] [∀ i, Group.IsPerfect (H i)]
    {f : ∀ i, G →* H i} (hf : ∀ i, Surjective (f i))
    (hpair : Pairwise fun i j ↦ Surjective ((f i).prod (f j))) :
    Surjective (MonoidHom.pi f) := by
  intro y
  exact mem_range_pi_of_surjective_prod hf hpair (x := 1) (fun i h ↦ (h inferInstance).elim)

end MonoidHom

/-- A nonabelian group whose proper normal subgroups are central is perfect.
Otherwise every centralizer contains the commutator subgroup and is normal. -/
theorem Group.isPerfect_of_normal_le_center {B : Type*} [Group B]
    (hB : ∀ N : Subgroup B, N.Normal → N ≠ ⊤ → N ≤ center B)
    (hne : center B ≠ ⊤) : Group.IsPerfect B := by
  constructor
  by_contra h
  have hc := hB (_root_.commutator B) inferInstance h
  apply hne
  apply top_unique
  intro b _
  have hn := Subgroup.Normal.of_commutator_le B (hc.trans (center_le_centralizer {b}))
  by_cases he : centralizer {b} = ⊤
  · exact centralizer_eq_top_iff_subset.mp he (Set.mem_singleton b)
  exact hB _ hn he (mem_centralizer_singleton_iff.mpr (Commute.refl b))

namespace MonoidHom

variable {G : Type*} [Group G] {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]

/-- Two surjections are jointly surjective if the inverse image of the first center
contains an element with noncentral second coordinate, provided every proper normal
subgroup of the second factor is central. -/
theorem surjective_prod_of_not_comap_center_le {A B : Type*} [Group A] [Group B]
    {f : G →* A} {g : G →* B} (hf : Surjective f) (hg : Surjective g)
    (hB : ∀ N : Subgroup B, N.Normal → N ≠ ⊤ → N ≤ center B)
    (hne : ¬(center A).comap f ≤ (center B).comap g) : Surjective (f.prod g) := by
  have hp : Group.IsPerfect B := by
    apply Group.isPerfect_of_normal_le_center hB
    intro he
    exact hne (by simp [he])
  let M := (center A).comap f
  have hM : (M.map g) = ⊤ := by
    by_contra h
    have hnormal : M.Normal := inferInstance
    exact hne (Subgroup.map_le_iff_le_comap.mp (hB _ (hnormal.map g hg) h))
  -- Commutators remove the central first coordinate without shrinking the second image.
  have hker : ⁅M, M⁆ ≤ f.ker := by
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator]
    exact commutator_eq_bot_iff_le_centralizer.mpr
      ((map_le_iff_le_comap.mpr (le_refl M)).trans (center_le_centralizer _))
  have hs : (⁅M, M⁆ : Subgroup G).map g = ⊤ := by
    rw [Subgroup.map_commutator, hM]
    exact Group.IsPerfect.commutator_eq_top
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, hy, hgy⟩ := Subgroup.mem_map.mp (hs ▸ Subgroup.mem_top ((g x)⁻¹ * b))
  exact ⟨x * y, by simp [mem_ker.mp (hker hy), hgy]⟩

/-- For a finite family of groups with all proper normal subgroups central,
surjections are jointly surjective if the inverse images of their centers are distinct.
The source need not be a normal subgroup of the product. -/
theorem surjective_pi_of_injective_comap_center [Finite ι]
    {f : ∀ i, G →* H i} (hf : ∀ i, Surjective (f i))
    (hproper : ∀ i (N : Subgroup (H i)), N.Normal → N ≠ ⊤ → N ≤ center (H i))
    (hsep : Injective fun i ↦ (center (H i)).comap (f i)) :
    Surjective (MonoidHom.pi f) := by
  intro y
  have hx : ∃ x, ∀ i, ¬ Group.IsPerfect (H i) → f i x = y i := by
    by_cases h : ∀ i, Group.IsPerfect (H i)
    · exact ⟨1, fun i hi ↦ (hi (h i)).elim⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨x, hx⟩ := hf i (y i)
    refine ⟨x, fun j hj ↦ ?_⟩
    have hc (k : ι) (hk : ¬ Group.IsPerfect (H k)) : center (H k) = ⊤ :=
      Classical.byContradiction fun hn ↦ hk (Group.isPerfect_of_normal_le_center (hproper k) hn)
    have he : i = j := hsep (by simp [hc i hi, hc j hj])
    exact he ▸ hx
  obtain ⟨x, hx⟩ := hx
  refine mem_range_pi_of_surjective_prod hf ?_ hx
  intro i j hij
  by_cases h : (center (H i)).comap (f i) ≤ (center (H j)).comap (f j)
  · have hn := fun h' ↦ hij (hsep (le_antisymm h h'))
    have hs := surjective_prod_of_not_comap_center_le (hf j) (hf i) (hproper i) hn
    rintro ⟨x, y⟩
    obtain ⟨g, hg⟩ := hs (y, x)
    exact ⟨g, congrArg Prod.swap hg⟩
  exact surjective_prod_of_not_comap_center_le (hf i) (hf j) (hproper j) h

end MonoidHom
