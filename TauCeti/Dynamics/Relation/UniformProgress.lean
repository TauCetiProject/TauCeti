/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Rel
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Topology.Order.Compact

/-!
# Uniform progress under a correspondence

Suppose a correspondence preserves a region and moves a degree coordinate only upward.
A uniform positive gain at sources below a target threshold forces every sufficiently long
path starting in the region to reach that threshold. The bound applies to all branches of the
correspondence, and a finite set of coordinates can use the same iteration count.
Taking the invariant region to be a degree sublevel set gives nested closed bands with a common
upper endpoint. The product result also allows a common region cut out by several upper bounds.

For the degree dynamics of a Hecke correspondence this is the iteration argument in
Bijakowski–Pilloni–Stroh, *Classicité de formes modulaires surconvergentes*,
Proposition 3.2.1 and Corollary 3.2.2. The size of the one-step gain depends on the
region and the correspondence.
-/

public section

open Filter Function Set

namespace SetRel

variable {X A : Type*}

/-- If the degree never decreases along the correspondence, a path increases the lower bound
on the degree by one increment per step, capped at the target threshold. The gain condition
only concerns steps whose source has degree below the threshold. -/
theorem image_iterate_subset_inter_preimage_Ici [AddCommMonoid A] [LinearOrder A]
    [IsOrderedAddMonoid A] (R : SetRel X X) (δ : X → A) {s : Set X} {a b ε : A}
    (hs : R.image s ⊆ s)
    (hmono : ∀ ⦃x y⦄, x ∈ s → x ~[R] y → δ x ≤ δ y)
    (hstep : ∀ ⦃x y⦄, x ∈ s → δ x ∈ Ico a b → x ~[R] y → δ x + ε ≤ δ y)
    (n : ℕ) :
    R.image^[n] (s ∩ δ ⁻¹' Ici a) ⊆
      (s ∩ δ ⁻¹' Ici a) ∩ δ ⁻¹' Ici (min b (a + n • ε)) := by
  induction n with
  | zero =>
    simp only [iterate_zero, id_eq, zero_nsmul, add_zero]
    intro x hx
    exact ⟨hx, (min_le_right b a).trans (mem_Ici.mp hx.2)⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
    obtain ⟨⟨hxs, hxa⟩, hxn⟩ := ih hx
    have hle := hmono hxs hxy
    refine ⟨⟨hs (mem_image.mpr ⟨x, hxs, hxy⟩), (mem_Ici.mp hxa).trans hle⟩, ?_⟩
    refine Set.mem_preimage.mpr (mem_Ici.mpr ?_)
    by_cases hxb : b ≤ δ x
    · exact (min_le_left ..).trans (hxb.trans hle)
    · have hxlt := lt_of_not_ge hxb
      have hbound : a + n • ε ≤ δ x := (min_le_iff.mp (mem_Ici.mp hxn)).resolve_left hxb
      rw [succ_nsmul, ← add_assoc]
      exact (min_le_right ..).trans
        ((add_le_add hbound le_rfl).trans (hstep hxs ⟨mem_Ici.mp hxa, hxlt⟩ hxy))

/-- A positive uniform gain below the target threshold eventually puts all relational images of
the initial region above the threshold, provided that the degree is nondecreasing. -/
theorem eventually_image_iterate_subset_inter_preimage_Ici [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] [Archimedean A] (R : SetRel X X) (δ : X → A)
    {s : Set X} {a b ε : A} (hs : R.image s ⊆ s)
    (hmono : ∀ ⦃x y⦄, x ∈ s → x ~[R] y → δ x ≤ δ y)
    (hstep : ∀ ⦃x y⦄, x ∈ s → δ x ∈ Ico a b → x ~[R] y → δ x + ε ≤ δ y)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, R.image^[n] (s ∩ δ ⁻¹' Ici a) ⊆ s ∩ δ ⁻¹' Ici b := by
  obtain ⟨N, hN⟩ := Archimedean.arch (b - a) hε
  filter_upwards [eventually_ge_atTop N] with n hn
  have hbn : b ≤ a + n • ε := by
    rw [← sub_le_iff_le_add']
    exact hN.trans (nsmul_le_nsmul_left hε.le hn)
  intro x hx
  have h := R.image_iterate_subset_inter_preimage_Ici δ hs hmono hstep n hx
  exact ⟨h.1.1, by simpa only [min_eq_left hbn] using h.2⟩

/-- Strict progress on the closed source band implies eventual entry into the target interval
when the set of one-step gains on that band is compact. -/
theorem eventually_image_iterate_subset_inter_preimage_Ici_of_isCompact
    [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] [Archimedean A]
    [TopologicalSpace A] [ClosedIicTopology A] (R : SetRel X X) (δ : X → A)
    {s : Set X} {a b : A} (hs : R.image s ⊆ s)
    (hmono : ∀ ⦃x y⦄, x ∈ s → x ~[R] y → δ x ≤ δ y)
    (hstrict : ∀ ⦃x y⦄, x ∈ s → δ x ∈ Icc a b → x ~[R] y → δ x < δ y)
    (hcompact : IsCompact
      ((fun p : X × X ↦ δ p.2 - δ p.1) '' (R ∩ Prod.fst ⁻¹' (s ∩ δ ⁻¹' Icc a b)))) :
    ∀ᶠ n in atTop, R.image^[n] (s ∩ δ ⁻¹' Ici a) ⊆ s ∩ δ ⁻¹' Ici b := by
  rcases le_or_gt b a with hab | hab
  · refine Eventually.of_forall fun n x hx ↦ ?_
    have hstep : ∀ ⦃x y⦄, x ∈ s → δ x ∈ Ico a b → x ~[R] y → δ x + 0 ≤ δ y := by
      intro x y hxs _ hxy
      simpa only [add_zero] using hmono hxs hxy
    have h := R.image_iterate_subset_inter_preimage_Ici δ hs hmono hstep n hx
    exact ⟨h.1.1, hab.trans (mem_Ici.mp h.1.2)⟩
  let gains := (fun p : X × X ↦ δ p.2 - δ p.1) '' (R ∩ Prod.fst ⁻¹' (s ∩ δ ⁻¹' Icc a b))
  by_cases hne : gains.Nonempty
  · obtain ⟨_, ⟨⟨x, y⟩, ⟨hxy, hxs, hxab⟩, rfl⟩, hmin⟩ := hcompact.exists_isLeast hne
    refine R.eventually_image_iterate_subset_inter_preimage_Ici δ hs hmono ?_
      (sub_pos.mpr (hstrict hxs hxab hxy))
    intro z w hzs hzab hzw
    exact (le_sub_iff_add_le'.mp (hmin ⟨(z, w), ⟨hzw, hzs, hzab.1, hzab.2.le⟩, rfl⟩))
  · refine R.eventually_image_iterate_subset_inter_preimage_Ici δ hs hmono ?_ (sub_pos.mpr hab)
    intro x y hxs hxab hxy
    exact (hne ⟨δ y - δ x, ⟨(x, y), ⟨hxy, hxs, hxab.1, hxab.2.le⟩, rfl⟩⟩).elim

/-- A finite product of commuting correspondences eventually enters the intersection of the
target degree regions if each factor eventually reaches its own threshold and preserves the
starting bounds for the other coordinates. The input and output lie in the invariant region `s`. -/
theorem eventually_noncommProd_image_pow_subset {ι : Type*} [Preorder A]
    (R : ι → SetRel X X) (I : Finset ι) (δ : ι → X → A) {s : Set X} {a b : ι → A}
    (hcomm : (I : Set ι).Pairwise
      (@Commute (Function.End (Set X)) _ on fun i ↦ (R i).image))
    (hs : ∀ i ∈ I, (R i).image s ⊆ s)
    (hpres : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (R j).image (s ∩ δ i ⁻¹' Ici (a i)) ⊆ δ i ⁻¹' Ici (a i))
    (hprogress : ∀ i ∈ I, ∀ᶠ n in atTop,
      (R i).image^[n] (s ∩ δ i ⁻¹' Ici (a i)) ⊆ s ∩ δ i ⁻¹' Ici (b i)) :
    let U : ι → Function.End (Set X) := fun i ↦ (R i).image
    ∀ᶠ n in atTop, (I.noncommProd (β := Function.End (Set X)) U hcomm ^ n)
      (s ∩ ⋂ i ∈ I, δ i ⁻¹' Ici (a i)) ⊆ s ∩ ⋂ i ∈ I, δ i ⁻¹' Ici (b i) := by
  classical
  let U : ι → Function.End (Set X) := fun i ↦ (R i).image
  have hstable (J : Finset ι) (hJ : J ⊆ I) (t : Set X)
      (ht : ∀ j ∈ J, (R j).image t ⊆ t) :
      MapsTo (J.noncommProd (β := Function.End (Set X)) U (hcomm.mono hJ)) (Iic t) (Iic t) := by
    refine J.noncommProd_induction (β := Function.End (Set X)) U (hcomm.mono hJ)
      (fun f ↦ MapsTo f (Iic t) (Iic t)) (fun _ _ hf hg ↦ hf.comp hg) (fun _ hx ↦ hx) ?_
    intro j hj u hu
    exact (image_subset_image (mem_Iic.mp hu)).trans (ht j hj)
  filter_upwards [I.eventually_all.mpr hprogress] with n hn
  intro y hy
  have hsource : s ∩ (⋂ i ∈ I, δ i ⁻¹' Ici (a i)) ⊆ s := inter_subset_left
  refine ⟨(hstable I Subset.rfl s hs).iterate n hsource hy, mem_iInter₂.mpr ?_⟩
  intro i hi
  let t := s ∩ δ i ⁻¹' Ici (a i)
  have hsource' : s ∩ (⋂ j ∈ I, δ j ⁻¹' Ici (a j)) ⊆ t :=
    fun _ hx ↦ ⟨hx.1, mem_iInter₂.mp hx.2 i hi⟩
  have hrest (j) (hj : j ∈ I.erase i) : (R j).image t ⊆ t := by
    have hjI := Finset.mem_of_mem_erase hj
    exact subset_inter ((image_subset_image inter_subset_left).trans (hs j hjI))
      (hpres i hi j hjI (Finset.ne_of_mem_erase hj).symm)
  -- Move the selected factor to the end of the iteration. The other factors preserve its input.
  have hcomm' := (I.erase i).noncommProd_commute (β := Function.End (Set X)) U
    (hcomm.mono (Finset.erase_subset i I)) (U i)
    (fun j hj ↦ hcomm hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
  rw [← I.mul_noncommProd_erase (β := Function.End (Set X)) hi U hcomm, hcomm'.mul_pow] at hy
  exact (hn i hi (image_mono.iterate n
    ((hstable (I.erase i) (Finset.erase_subset i I) t hrest).iterate n hsource') hy)).2

end SetRel
