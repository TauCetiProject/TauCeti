/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Small.QuasiIso

/-!
# Excisive families and couples with local coefficients

Let `L` be a local coefficient system on a space `X`. A family `A` of subsets of `X` is *excisive*
for `L` when the twisted chains supported on the singular simplices lying in some `A i`, the complex
`smallTwistedChainComplex L A`, include into the twisted singular chains of `X` by a
quasi-isomorphism. Two subsets `A` and `B` with this property, for the family `Bool.rec A B`, form
an *excisive couple*. The small-chain theorem says that every open cover of `X` is excisive
(`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι`).

Subsets which are not open often have open neighbourhoods `U i ⊇ A i` covering `X` such that, for
every nonempty finite set `s` of indices, the inclusion `⋂_{i ∈ s} A i ⊆ ⋂_{i ∈ s} U i` induces
isomorphisms on homology with local coefficients, with `L` restricted to each subspace: subcomplexes
of a CW complex, and their preimages under a Serre fibration, are of this kind. Then the family `A`
is excisive for `L`
(`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι_of_nhds_family`). For two
subsets the hypotheses concern `A ⊆ U`, `B ⊆ V` and `A ∩ B ⊆ U ∩ V`
(`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι_of_nhds`); this is the
local-coefficient form of `TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_of_nhds`.

The theorem follows from a comparison of two families `A i ⊆ U i` of subsets of `X`, open or not. If
the inclusions of the finite intersections induce quasi-isomorphisms on twisted chains, then so does
the inclusion of the chains subordinate to `A` into those subordinate to `U`
(`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexInclusion_of_finset_iInter`), and
the chains subordinate to an open cover include into all chains by the small-chain theorem.

All finite intersections are needed, not only those of two members. Cut a closed disc into three
sectors, let `A i` be the sectors with a smaller open disc around the centre removed, and let `U i`
be small convex neighbourhoods of the full sectors. The sets `A i` and `A i ∩ A j` are contractible,
as are `U i` and `U i ∩ U j`, but `A 0 ∩ A 1 ∩ A 2` is empty and `U 0 ∩ U 1 ∩ U 2` is not. Both
families are excisive for their unions, which are an annulus and a disc.

A quasi-isomorphic inclusion of complexes of subordinate chains is one whose quotient has no
homology: every chain of the large complex with boundary in the small one is a chain of the small
complex plus a boundary. In this form the condition passes from `A₁ ⊆ U₁`, `A₂ ⊆ U₂` and
`A₁ ∩ A₂ ⊆ U₁ ∩ U₂` to the sums, which is the comparison of two Mayer–Vietoris sequences. Induction
on the number of members gives the result for finite families, since the intersections with one
member form a family of the same kind with one member less. A chain is a finite sum, so it is
subordinate to finitely many members, and the result holds for all families.

The hypotheses are stated on the twisted chains of the subspaces. They are transported to chains
of `X` supported in the subspaces by the identification
`TauCeti.LocalCoefficientSystem.subspaceTwistedChainComplexIso`, under which the map induced by an
inclusion of subspaces is the inclusion of supports
(`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexInclusion_iff`).

## Main results

* `TauCeti.LocalCoefficientSystem.smallTwistedChains_inf_smallTwistedChains`: the chains subordinate
  to two families are those subordinate to the intersections of their members.
* `TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexInclusion_of_finset_iInter`: the
  comparison of the chains subordinate to two families.
* `TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι_of_nhds_family`: subsets with
  open neighbourhoods covering `X` whose finite intersections are quasi-isomorphic on twisted chains
  form an excisive family for `L`.
* `TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι_of_nhds`: the case of two
  subsets.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1, Proposition 2.21,
  Section 2.2, the Mayer–Vietoris sequence for deformation retracts of open neighbourhoods, and
  Section 3.H, local coefficients.
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 4, Section 6, excisive couples.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- A twisted chain is subordinate to a family `U` and to a family `V` exactly when it is
subordinate to the family of the intersections `U i ∩ V j`. -/
lemma smallTwistedChains_inf_smallTwistedChains {ι κ : Type*} (U : ι → Set X) (V : κ → Set X)
    (n : ℕ) :
    smallTwistedChains L U n ⊓ smallTwistedChains L V n =
      smallTwistedChains L (fun p : ι × κ ↦ U p.1 ∩ V p.2) n := by
  ext c
  simp only [Submodule.mem_inf, mem_smallTwistedChains_iff, TopCat.mem_smallSingularSubcomplex_iff,
    Set.subset_inter_iff, Prod.exists, exists_and_left, exists_and_right]
  exact ⟨fun h σ hσ ↦ (not_and_or.1 hσ).elim (h.1 σ) (h.2 σ),
    fun h ↦ ⟨fun σ hσ ↦ h σ fun hσ' ↦ hσ hσ'.1, fun σ hσ ↦ h σ fun hσ' ↦ hσ hσ'.2⟩⟩

/-- Every chain subordinate to a family is subordinate to a finite subfamily. -/
lemma exists_finset_mem_smallTwistedChains {ι : Type*} {U : ι → Set X} {n : ℕ}
    {c : L.twistedChainComplex.X n} (hc : c ∈ smallTwistedChains L U n) :
    ∃ s : Finset ι, c ∈ smallTwistedChains L (fun i : s ↦ U i) n := by
  classical
  rw [smallTwistedChains_eq_iSup] at hc
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hc
  refine ⟨s, (iSup₂_le fun i hi ↦ ?_ : _ ≤ smallTwistedChains L (fun i : s ↦ U i) n) hs⟩
  exact smallTwistedChains_mono L _ (fun i : s ↦ U i) (fun _ ↦ ⟨i, hi⟩) (fun _ ↦ subset_rfl) n

/-- The chains subordinate to `U` modulo those subordinate to `A` have no homology: every chain
subordinate to `U` whose boundary is subordinate to `A` is the sum of a chain subordinate to `A` and
a boundary of a chain subordinate to `U`. -/
private def RelativelyAcyclic {ι κ : Type*} (A : ι → Set X) (U : κ → Set X) : Prop :=
  ∀ n m, (ComplexShape.down ℕ).next n = m → ∀ x ∈ smallTwistedChains L U n,
    L.twistedChainComplex.d n m x ∈ smallTwistedChains L A m →
      ∃ a ∈ smallTwistedChains L A n, ∃ t ∈ smallTwistedChains L U (n + 1),
        a + L.twistedChainComplex.d (n + 1) n t = x

variable {L}

/-- The boundary between any two degrees preserves subordinate chains. -/
private lemma d_mem_smallTwistedChains' {ι : Type*} {U : ι → Set X} {n m : ℕ}
    {c : L.twistedChainComplex.X n} (hc : c ∈ smallTwistedChains L U n) :
    L.twistedChainComplex.d n m c ∈ smallTwistedChains L U m := by
  by_cases h : m + 1 = n
  · subst h
    exact d_mem_smallTwistedChains L U hc
  · rw [L.twistedChainComplex.shape n m h]
    exact Submodule.zero_mem _

/-- The chains subordinate to `U` are those in the image of the small-chain inclusion. -/
private lemma mem_smallTwistedChains_iff_exists {ι : Type*} {U : ι → Set X} {n : ℕ}
    {c : L.twistedChainComplex.X n} :
    c ∈ smallTwistedChains L U n ↔ ∃ a, (smallTwistedChainComplexι L U).f n a = c := by
  rw [← range_smallTwistedChainComplexι_f]
  exact LinearMap.mem_range

/-- A quasi-isomorphic inclusion of complexes of subordinate chains, read inside the twisted chains
of `X`. -/
private lemma quasiIsoAt_smallTwistedChainComplexInclusion_iff {ι κ : Type*}
    {A : ι → Set X} {U : κ → Set X} (h : ∀ n, smallTwistedChains L A n ≤ smallTwistedChains L U n)
    {n m : ℕ} (hm : (ComplexShape.down ℕ).next n = m) :
    QuasiIsoAt (smallTwistedChainComplexInclusion h) n ↔
      (∀ y ∈ smallTwistedChains L U n, L.twistedChainComplex.d n m y = 0 →
        ∃ a ∈ smallTwistedChains L A n, L.twistedChainComplex.d n m a = 0 ∧
          ∃ t ∈ smallTwistedChains L U (n + 1), a + L.twistedChainComplex.d (n + 1) n t = y) ∧
      ∀ t ∈ smallTwistedChains L U (n + 1),
        L.twistedChainComplex.d (n + 1) n t ∈ smallTwistedChains L A n →
          ∃ a ∈ smallTwistedChains L A (n + 1),
            L.twistedChainComplex.d (n + 1) n a = L.twistedChainComplex.d (n + 1) n t := by
  have hι (n) (a : (smallTwistedChainComplex L A).X n) :
      (smallTwistedChainComplexι L U).f n ((smallTwistedChainComplexInclusion h).f n a) =
        (smallTwistedChainComplexι L A).f n a := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, smallTwistedChainComplexInclusion_ι]
  have hA (n) : Function.Injective ((smallTwistedChainComplexι L A).f n) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hU (n) : Function.Injective ((smallTwistedChainComplexι L U).f n) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n := n) (p := n + 1) (by simp) hm]
  simp only [mem_smallTwistedChains_iff_exists, forall_exists_index, forall_apply_eq_imp_iff,
    exists_exists_eq_and, HomologicalComplex.Hom.comm_apply]
  refine and_congr (forall_congr' fun y ↦ ?_) ⟨fun H t a ha ↦ ?_, fun H a _ t ht ↦ ?_⟩
  · rw [map_eq_zero_iff _ (hU _)]
    refine imp_congr_right fun _ ↦ exists_congr fun a ↦ ?_
    rw [map_eq_zero_iff _ (hA _)]
    refine and_congr_right fun _ ↦ exists_congr fun t ↦ ?_
    rw [← (hU n).eq_iff, map_sub, hι, eq_sub_iff_add_eq']
  · have hda : (smallTwistedChainComplex L A).d n m a = 0 := hA m <| by
      rw [← HomologicalComplex.Hom.comm_apply, ha, HomologicalComplex.Hom.comm_apply,
        HomologicalComplex.d_comp_d_apply, map_zero, map_zero]
    obtain ⟨b, hb⟩ := H a hda t (hU _ (by rw [hι, ha]))
    exact ⟨b, by rw [hb, ha]⟩
  · obtain ⟨b, hb⟩ := H t a (by rw [ht, hι])
    exact ⟨b, hA _ (by rw [hb, ht, hι])⟩

/-- An inclusion of complexes of subordinate chains is a quasi-isomorphism exactly when the quotient
has no homology. -/
private lemma quasiIso_smallTwistedChainComplexInclusion_iff_relativelyAcyclic {ι κ : Type*}
    {A : ι → Set X} {U : κ → Set X}
    (h : ∀ n, smallTwistedChains L A n ≤ smallTwistedChains L U n) :
    QuasiIso (smallTwistedChainComplexInclusion h) ↔ RelativelyAcyclic L A U := by
  rw [quasiIso_iff]
  refine ⟨fun H n m hm x hx hdx ↦ ?_, fun H n ↦
    (quasiIsoAt_smallTwistedChainComplexInclusion_iff h rfl).2
      ⟨fun y hy hdy ↦ ?_, fun t ht hdt ↦ ?_⟩⟩
  · -- First correct `x` by a chain subordinate to `A` with the same boundary.
    obtain ⟨a, ha, hda⟩ : ∃ a ∈ smallTwistedChains L A n,
        L.twistedChainComplex.d n m a = L.twistedChainComplex.d n m x := by
      by_cases hn : m + 1 = n
      · subst hn
        exact ((quasiIsoAt_smallTwistedChainComplexInclusion_iff h rfl).1 (H m)).2 x hx hdx
      · exact ⟨0, Submodule.zero_mem _, by simp [L.twistedChainComplex.shape n m hn]⟩
    obtain ⟨b, hb, -, t, ht, hbt⟩ :=
      ((quasiIsoAt_smallTwistedChainComplexInclusion_iff h hm).1 (H n)).1 (x - a)
        (Submodule.sub_mem _ hx (h n ha)) (by rw [map_sub, hda, sub_self])
    exact ⟨a + b, Submodule.add_mem _ ha hb, t, ht, by rw [add_assoc, hbt, add_sub_cancel]⟩
  · obtain ⟨a, ha, t, ht, rfl⟩ := H n _ rfl y hy (hdy ▸ Submodule.zero_mem _)
    exact ⟨a, ha, by rwa [map_add, HomologicalComplex.d_comp_d_apply, add_zero] at hdy, t, ht, rfl⟩
  · obtain ⟨a, ha, s, -, rfl⟩ := H (n + 1) n (by simp) t ht hdt
    exact ⟨a, ha, by rw [map_add, HomologicalComplex.d_comp_d_apply, add_zero]⟩

/-- **The gluing step.** Let the chains subordinate to `A` be the sums of chains subordinate to `A₁`
and to `A₂`, those subordinate to `U` the sums of chains subordinate to `U₁ ⊇ A₁` and to `U₂ ⊇ A₂`.
If the chains of `U₁` modulo `A₁`, of `U₂` modulo `A₂`, and of the intersections modulo the
intersections have no homology, then neither do those of `U` modulo `A`. -/
private lemma RelativelyAcyclic.sup {ι ι₁ ι₂ κ κ₁ κ₂ : Type*} {A : ι → Set X} {A₁ : ι₁ → Set X}
    {A₂ : ι₂ → Set X} {U : κ → Set X} {U₁ : κ₁ → Set X} {U₂ : κ₂ → Set X}
    (h₁ : RelativelyAcyclic L A₁ U₁) (h₂ : RelativelyAcyclic L A₂ U₂)
    (h₁₂ : RelativelyAcyclic L (fun p : ι₁ × ι₂ ↦ A₁ p.1 ∩ A₂ p.2)
      fun p : κ₁ × κ₂ ↦ U₁ p.1 ∩ U₂ p.2)
    (hA : ∀ n, smallTwistedChains L A n = smallTwistedChains L A₁ n ⊔ smallTwistedChains L A₂ n)
    (hU : ∀ n, smallTwistedChains L U n = smallTwistedChains L U₁ n ⊔ smallTwistedChains L U₂ n)
    (hAU₁ : ∀ n, smallTwistedChains L A₁ n ≤ smallTwistedChains L U₁ n)
    (hAU₂ : ∀ n, smallTwistedChains L A₂ n ≤ smallTwistedChains L U₂ n) :
    RelativelyAcyclic L A U := by
  intro n m hm x hx hdx
  simp only [hU, hA, Submodule.mem_sup] at hx hdx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
  -- It suffices to correct `x₁` and `x₂` by the same chain `t` of the intersection, with opposite
  -- signs, so that their boundaries become subordinate to `A₁` and `A₂`.
  suffices H : ∃ t ∈ smallTwistedChains L U₁ n ⊓ smallTwistedChains L U₂ n,
      L.twistedChainComplex.d n m (x₁ - t) ∈ smallTwistedChains L A₁ m ∧
        L.twistedChainComplex.d n m (x₂ + t) ∈ smallTwistedChains L A₂ m by
    obtain ⟨t, ⟨ht₁, ht₂⟩, hd₁, hd₂⟩ := H
    obtain ⟨b₁, hb₁, s₁, hs₁, e₁⟩ := h₁ n m hm _ (Submodule.sub_mem _ hx₁ ht₁) hd₁
    obtain ⟨b₂, hb₂, s₂, hs₂, e₂⟩ := h₂ n m hm _ (Submodule.add_mem _ hx₂ ht₂) hd₂
    rw [hA, hU]
    refine ⟨b₁ + b₂, Submodule.add_mem_sup hb₁ hb₂, s₁ + s₂, Submodule.add_mem_sup hs₁ hs₂, ?_⟩
    rw [map_add, add_add_add_comm, e₁, e₂]
    abel
  by_cases hn : m + 1 = n
  swap
  · exact ⟨0, Submodule.zero_mem _, by simp [L.twistedChainComplex.shape n m hn]⟩
  subst hn
  -- The boundaries of `x₁` and `x₂` differ from chains of `A₁` and `A₂` by the same chain `z`.
  obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := hdx
  obtain ⟨z, hz⟩ : ∃ z, z = L.twistedChainComplex.d (m + 1) m x₁ - a₁ := ⟨_, rfl⟩
  have hz' : z = a₂ - L.twistedChainComplex.d (m + 1) m x₂ := by
    rw [hz, sub_eq_sub_iff_add_eq_add, ← map_add, add_comm a₂, ha]
  have hzU : z ∈ smallTwistedChains L U₁ m ⊓ smallTwistedChains L U₂ m :=
    ⟨hz ▸ Submodule.sub_mem _ (d_mem_smallTwistedChains L U₁ hx₁) (hAU₁ m ha₁),
      hz' ▸ Submodule.sub_mem _ (hAU₂ m ha₂) (d_mem_smallTwistedChains L U₂ hx₂)⟩
  have hdz (k) : L.twistedChainComplex.d m k z ∈
      smallTwistedChains L A₁ k ⊓ smallTwistedChains L A₂ k := by
    constructor
    · rw [hz, map_sub, HomologicalComplex.d_comp_d_apply, zero_sub]
      exact Submodule.neg_mem _ (d_mem_smallTwistedChains' ha₁)
    · rw [hz', map_sub, HomologicalComplex.d_comp_d_apply, sub_zero]
      exact d_mem_smallTwistedChains' ha₂
  simp only [smallTwistedChains_inf_smallTwistedChains] at hzU hdz ⊢
  obtain ⟨b, hb, t, ht, hbt⟩ := h₁₂ m _ rfl z hzU (hdz _)
  rw [← smallTwistedChains_inf_smallTwistedChains] at hb
  refine ⟨t, ht, ?_, ?_⟩
  · convert Submodule.add_mem _ ha₁ hb.1 using 1
    rw [map_sub, ← sub_eq_iff_eq_add'.2 hbt.symm, hz]
    abel
  · convert Submodule.sub_mem _ ha₂ hb.2 using 1
    rw [map_add, ← sub_eq_iff_eq_add'.2 hbt.symm, hz']
    abel

/-- The chains subordinate to the members with index in `insert j s`. -/
private lemma smallTwistedChains_finset_insert {ι : Type*} [DecidableEq ι] (U : ι → Set X) (j : ι)
    (s : Finset ι) (n : ℕ) :
    smallTwistedChains L (fun i : ↥(insert j s) ↦ U i) n =
      smallTwistedChains L (fun _ : Unit ↦ U j) n ⊔ smallTwistedChains L (fun i : s ↦ U i) n := by
  rw [smallTwistedChains_eq_iSup, smallTwistedChains_eq_iSup L (fun i : s ↦ U i),
    iSup_subtype' (f := fun i _ ↦ smallTwistedChains L (fun _ : Unit ↦ U i) n) |>.symm,
    iSup_subtype' (f := fun i _ ↦ smallTwistedChains L (fun _ : Unit ↦ U i) n) |>.symm,
    Finset.iSup_insert]

/-- The case of a finite family of
`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexInclusion_of_finset_iInter`. -/
private lemma relativelyAcyclic_finset {ι : Type*} {A U : ι → Set X}
    (hAU : ∀ i, A i ⊆ U i)
    (h : ∀ s : Finset ι, s.Nonempty →
      RelativelyAcyclic L (fun _ : Unit ↦ ⋂ i ∈ s, A i) fun _ : Unit ↦ ⋂ i ∈ s, U i)
    (s : Finset ι) :
    RelativelyAcyclic L (fun i : s ↦ A i) fun i : s ↦ U i := by
  classical
  induction s using Finset.induction_on generalizing A U with
  | empty =>
    intro n m _ x hx _
    rw [smallTwistedChains_eq_iSup, iSup_of_empty, Submodule.mem_bot] at hx
    exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp [hx]⟩
  | insert j s _ ih =>
    refine .sup (A₁ := fun _ : Unit ↦ A j) (U₁ := fun _ : Unit ↦ U j) (by simpa using h {j})
      (ih hAU h) ?_ (smallTwistedChains_finset_insert A j s)
      (smallTwistedChains_finset_insert U j s)
      (smallTwistedChains_mono L _ _ id fun _ ↦ hAU j)
      (smallTwistedChains_mono L _ _ id fun i ↦ hAU i)
    -- The intersections with the member `j` form a family of the same kind.
    have hinter (V : ι → Set X) {t : Finset ι} (ht : t.Nonempty) :
        ⋂ i ∈ t, V j ∩ V i = ⋂ i ∈ insert j t, V i := by
      rw [Finset.set_biInter_insert]
      exact Set.inter_biInter (Finset.coe_nonempty.2 ht) V (V j)
    have key := ih (A := fun i ↦ A j ∩ A i) (U := fun i ↦ U j ∩ U i)
      (fun i ↦ Set.inter_subset_inter (hAU j) (hAU i)) fun t ht ↦ by
        rw [hinter A ht, hinter U ht]
        exact h _ (Finset.insert_nonempty j t)
    have hreindex (V : ι → Set X) (n) :
        smallTwistedChains L (fun p : Unit × s ↦ V j ∩ V p.2) n =
          smallTwistedChains L (fun i : s ↦ V j ∩ V i) n :=
      le_antisymm (smallTwistedChains_mono L _ (fun i : s ↦ V j ∩ V i) Prod.snd
        (fun _ ↦ subset_rfl) n) (smallTwistedChains_mono L _ (fun p : Unit × s ↦ V j ∩ V p.2)
          (fun i ↦ ((), i)) (fun _ ↦ subset_rfl) n)
    simpa only [RelativelyAcyclic, hreindex] using key

/-- **Comparison of the chains subordinate to two families.** Let `A i ⊆ U i` be two families of
subsets of `X`, open or not, such that for every nonempty finite set `s` of indices the inclusion
`⋂_{i ∈ s} A i ⊆ ⋂_{i ∈ s} U i` is a quasi-isomorphism on twisted singular chains, with `L`
restricted to each subspace. Then the twisted chains subordinate to `A` include into those
subordinate to `U` by a quasi-isomorphism. -/
theorem quasiIso_smallTwistedChainComplexInclusion_of_finset_iInter {ι : Type*} {A U : ι → Set X}
    (hAU : ∀ i, A i ⊆ U i)
    (h : ∀ s : Finset ι, s.Nonempty →
      QuasiIso (subsetTwistedChainComplexMap L (Set.iInter₂_mono fun i (_ : i ∈ s) ↦ hAU i))) :
    QuasiIso (smallTwistedChainComplexInclusion
      fun n ↦ smallTwistedChains_mono L A U id hAU n) := by
  classical
  rw [quasiIso_smallTwistedChainComplexInclusion_iff_relativelyAcyclic]
  have hfin := relativelyAcyclic_finset (L := L) hAU fun s hs ↦
    (quasiIso_smallTwistedChainComplexInclusion_iff_relativelyAcyclic _).1
      ((quasiIso_smallTwistedChainComplexInclusion_iff L _).2 (h s hs))
  -- A chain and its boundary are subordinate to a common finite subfamily.
  intro n m hm x hx hdx
  obtain ⟨s, hs⟩ := exists_finset_mem_smallTwistedChains L hx
  obtain ⟨t, ht⟩ := exists_finset_mem_smallTwistedChains L hdx
  have hmono (V : ι → Set X) {r r' : Finset ι} (hr : r ⊆ r') (k) :
      smallTwistedChains L (fun i : r ↦ V i) k ≤ smallTwistedChains L (fun i : r' ↦ V i) k :=
    smallTwistedChains_mono L (fun i : r ↦ V i) (fun i : r' ↦ V i) (fun i ↦ ⟨i, hr i.property⟩)
      (fun _ ↦ subset_rfl) k
  have hle (V : ι → Set X) (k) :
      smallTwistedChains L (fun i : ↥(s ∪ t) ↦ V i) k ≤ smallTwistedChains L V k :=
    smallTwistedChains_mono L (fun i : ↥(s ∪ t) ↦ V i) V (fun i ↦ i.val) (fun _ ↦ subset_rfl) k
  obtain ⟨a, ha, b, hb, hab⟩ := hfin (s ∪ t) n m hm x (hmono U Finset.subset_union_left n hs)
    (hmono A Finset.subset_union_right m ht)
  exact ⟨a, hle A n ha, b, hle U _ hb, hab⟩

/-- **Subsets with homologically equivalent open neighbourhoods form an excisive family for local
coefficients.** Let `A i ⊆ U i` be subsets of `X` with the `U i` open and covering `X`, such that
for every nonempty finite set `s` of indices the inclusion `⋂_{i ∈ s} A i ⊆ ⋂_{i ∈ s} U i` is a
quasi-isomorphism on twisted singular chains, with `L` restricted to each subspace. Then the twisted
chains supported on the singular simplices lying in some `A i` include into the twisted singular
chains of `X` by a quasi-isomorphism. For two subsets this is
`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι_of_nhds`. -/
theorem quasiIso_smallTwistedChainComplexι_of_nhds_family {ι : Type*} {A U : ι → Set X}
    (hAU : ∀ i, A i ⊆ U i) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
    (h : ∀ s : Finset ι, s.Nonempty →
      QuasiIso (subsetTwistedChainComplexMap L (Set.iInter₂_mono fun i (_ : i ∈ s) ↦ hAU i))) :
    QuasiIso (smallTwistedChainComplexι L A) := by
  have := quasiIso_smallTwistedChainComplexInclusion_of_finset_iInter hAU h
  have := quasiIso_smallTwistedChainComplexι L U hU hcov
  rw [← smallTwistedChainComplexInclusion_ι fun n ↦ smallTwistedChains_mono L A U id hAU n]
  infer_instance

/-- **Subsets with homologically equivalent open neighbourhoods form an excisive couple for local
coefficients.** Let `A ⊆ U` and `B ⊆ V` be subsets of `X` with `U` and `V` open and covering
`X`, such that the inclusions `A ⊆ U`, `B ⊆ V` and `A ∩ B ⊆ U ∩ V` are quasi-isomorphisms on
twisted singular chains, with `L` restricted to each subspace. Then the twisted chains supported
on the singular simplices lying in `A` or in `B` include into the twisted singular chains of `X`
by a quasi-isomorphism. This is the case of two members of
`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι_of_nhds_family`. -/
theorem quasiIso_smallTwistedChainComplexι_of_nhds {A B U V : Set X} (hAU : A ⊆ U) (hBV : B ⊆ V)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [h₁ : QuasiIso (subsetTwistedChainComplexMap L hAU)]
    [h₂ : QuasiIso (subsetTwistedChainComplexMap L hBV)]
    [h₁₂ : QuasiIso (subsetTwistedChainComplexMap L (Set.inter_subset_inter hAU hBV))] :
    QuasiIso (smallTwistedChainComplexι L (Bool.rec A B)) := by
  refine quasiIso_smallTwistedChainComplexι_of_nhds_family (L := L) (A := Bool.rec A B)
    (U := Bool.rec U V) (Bool.forall_bool.2 ⟨hAU, hBV⟩) (Bool.forall_bool.2 ⟨hU, hV⟩)
    (by rw [← hUV]; ext; simp) fun s hs ↦ ?_
  have key {S S' T T' : Set X} (hST : S ⊆ T) (hS : S = S') (hT : T = T') (hST' : S' ⊆ T')
      (h : QuasiIso (subsetTwistedChainComplexMap L hST')) :
      QuasiIso (subsetTwistedChainComplexMap L hST) := by
    subst hS hT
    exact h
  -- The nonempty sets of indices are `{false}`, `{true}` and `{false, true}`.
  obtain rfl | rfl | rfl : s = {false} ∨ s = {true} ∨ s = {false, true} := by
    revert s; decide
  · exact key _ (by simp) (by simp) hAU h₁
  · exact key _ (by simp) (by simp) hBV h₂
  · exact key _ (by ext; simp) (by ext; simp) _ h₁₂

end TauCeti.LocalCoefficientSystem
