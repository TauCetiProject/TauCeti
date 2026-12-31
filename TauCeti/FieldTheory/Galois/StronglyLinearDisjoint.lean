/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.SimpleComposita
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.KrullTopology

/-!
# Strongly linearly disjoint families of normal extensions

A family `K i` of normal subextensions of `Ω / k` is *strongly linearly disjoint* over `k` when
restriction `Gal((⨆ i, K i) / k) → ∏ i, Gal(K i / k)` is an isomorphism, that is, when
automorphisms of the members may be prescribed independently. Restriction is always injective
(`IntermediateField.restrictNormalHomISupPi_injective`), so the condition is its surjectivity.

This is stronger than pairwise disjointness: the three quadratic subfields of a biquadratic
extension meet pairwise in `k`, but each lies in the compositum of the other two, so the
compositum has degree `4` rather than `2 ^ 3`. Strong linear disjointness is the independence
condition used to prescribe Frobenius elements in several abelian extensions at once in
Galois-theoretic lifting arguments, for example for the fields cut out by Galois cohomology
classes in the lifting method of Fakhruddin, Khare and Patrikis.

## Main definitions

* `IntermediateField.StronglyLinearDisjoint`: restriction from the compositum of a family of
  normal subextensions to its members is bijective.
* `IntermediateField.StronglyLinearDisjoint.mulEquiv`: the resulting isomorphism
  `Gal((⨆ i, K i) / k) ≃* ∏ i, Gal(K i / k)`.

## Main results

* `IntermediateField.stronglyLinearDisjoint_iff_surjective`: strong linear disjointness is
  surjectivity of restriction.
* `IntermediateField.stronglyLinearDisjoint_iff_forall_exists_restrictNormalHom_eq`: inside a
  normal extension `Ω / k`, a family is strongly linearly disjoint iff every family of
  automorphisms of the members is restricted from one automorphism of `Ω`.
* `IntermediateField.StronglyLinearDisjoint.subtype`: every subfamily of a strongly linearly
  disjoint family is strongly linearly disjoint.
* `IntermediateField.stronglyLinearDisjoint_iff_forall_finset`: a family, possibly infinite, is
  strongly linearly disjoint iff every finite subfamily is. The proof uses compactness of the
  Krull topology.
* `IntermediateField.StronglyLinearDisjoint.inf_biSup_eq_bot`: a Galois member meets the
  compositum of members with other indices only in `k`; in particular the members are pairwise
  disjoint (`IntermediateField.StronglyLinearDisjoint.inf_eq_bot`), and a nontrivial Galois member
  never lies in the compositum of the others
  (`IntermediateField.StronglyLinearDisjoint.eq_bot_of_le_biSup`).
* `IntermediateField.StronglyLinearDisjoint.linearDisjoint_biSup`: for finitely many finite Galois
  members, the composita of disjoint subfamilies are linearly disjoint.
* `IntermediateField.stronglyLinearDisjoint_iff_finrank_eq`: finitely many finite Galois
  extensions are strongly linearly disjoint iff the degree of their compositum is the product of
  their degrees.
* `IntermediateField.stronglyLinearDisjoint_iff_forall_inf_biSup_eq_bot`: finite Galois
  extensions are strongly linearly disjoint iff each meets the compositum of the others in `k`.
* `IntermediateField.inf_iSup_eq_bot_of_forall_inf_sup_biSup_eq_bot`: if each finite Galois member
  meets the compositum of a fixed extension `B` and the other members in `k`, then `B` meets the
  compositum of all the members in `k`.

## References

* [N. Fakhruddin, C. Khare, S. Patrikis, *Lifting and automorphy of reducible mod p Galois
  representations over global fields*, Invent. Math. 228 (2022), 415–492], §1.3 and Lemma 3.7.
-/

public section

namespace IntermediateField

variable {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω]

section Normal

variable (K : ι → IntermediateField k Ω) [∀ i, Normal k (K i)]

/-- A family `K i` of normal subextensions of `Ω / k` is **strongly linearly disjoint** over `k`
when restriction `Gal((⨆ i, K i) / k) → ∏ i, Gal(K i / k)` is bijective: every family of
automorphisms of the members comes from exactly one automorphism of the compositum. For an
infinite family this is equivalent to strong linear disjointness of every finite subfamily
(`IntermediateField.stronglyLinearDisjoint_iff_forall_finset`). -/
def StronglyLinearDisjoint : Prop :=
  Function.Bijective (restrictNormalHomISupPi K)

/-- Unfolding `IntermediateField.StronglyLinearDisjoint`. -/
theorem stronglyLinearDisjoint_iff_bijective :
    StronglyLinearDisjoint K ↔ Function.Bijective (restrictNormalHomISupPi K) :=
  Iff.rfl

/-- Since restriction to the members is always injective, strong linear disjointness is its
surjectivity. -/
theorem stronglyLinearDisjoint_iff_surjective :
    StronglyLinearDisjoint K ↔ Function.Surjective (restrictNormalHomISupPi K) :=
  and_iff_right (restrictNormalHomISupPi_injective K)

variable {K}

namespace StronglyLinearDisjoint

/-- Restriction from the compositum to the members of a strongly linearly disjoint family is
surjective. -/
theorem surjective (h : StronglyLinearDisjoint K) :
    Function.Surjective (restrictNormalHomISupPi K) :=
  (stronglyLinearDisjoint_iff_surjective K).1 h

/-- The isomorphism `Gal((⨆ i, K i) / k) ≃* ∏ i, Gal(K i / k)` given by restriction to the members
of a strongly linearly disjoint family. -/
noncomputable def mulEquiv (h : StronglyLinearDisjoint K) :
    Gal(↥(⨆ i, K i)/k) ≃* ((i : ι) → Gal(K i/k)) :=
  MulEquiv.ofBijective _ ((stronglyLinearDisjoint_iff_bijective K).1 h)

/-- `StronglyLinearDisjoint.mulEquiv` is restriction to the members. -/
@[simp]
theorem mulEquiv_apply (h : StronglyLinearDisjoint K) (σ : Gal(↥(⨆ i, K i)/k)) :
    h.mulEquiv σ = restrictNormalHomISupPi K σ := by
  rw [mulEquiv, MulEquiv.ofBijective_apply]

/-- The inverse of `StronglyLinearDisjoint.mulEquiv` sends a family of automorphisms of the members
to the automorphism of the compositum restricting to it. -/
@[simp]
theorem restrictNormalHomISupPi_mulEquiv_symm_apply (h : StronglyLinearDisjoint K)
    (σ : (i : ι) → Gal(K i/k)) : restrictNormalHomISupPi K (h.mulEquiv.symm σ) = σ :=
  h.mulEquiv.apply_symm_apply σ

/-- **Subfamilies of a strongly linearly disjoint family are strongly linearly disjoint.** -/
theorem subtype (h : StronglyLinearDisjoint K) (s : Set ι) :
    StronglyLinearDisjoint fun i : s ↦ K i := by
  classical
  refine (stronglyLinearDisjoint_iff_surjective _).2 fun σ ↦ ?_
  -- Extend `σ` by the identity outside `s`, lift to the whole compositum, and restrict back.
  obtain ⟨τ, hτ⟩ := h.surjective fun i ↦ if hi : i ∈ s then σ ⟨i, hi⟩ else 1
  refine ⟨(inclusion (iSup_comp_le K ((↑) : s → ι))).restrictNormalHom τ, funext fun i ↦ ?_⟩
  simp [hτ]

/-- **Members of a strongly linearly disjoint family meet the compositum of the others in `k`.**
If `K j` is Galois over `k` and `j ∉ I`, then `K j ⊓ ⨆ i ∈ I, K i = k`. No finiteness is
assumed. -/
theorem inf_biSup_eq_bot (h : StronglyLinearDisjoint K) {j : ι} [IsGalois k (K j)] {I : Set ι}
    (hj : j ∉ I) : K j ⊓ ⨆ i ∈ I, K i = ⊥ := by
  classical
  refine eq_bot_iff.2 fun x hx ↦ ?_
  -- Every automorphism `g` of `K j` fixes `x`: lift `g`, extended by the identity on the other
  -- members, to the compositum; that lift fixes `⨆ i ∈ I, K i`, which contains `x`.
  have hfix (g : Gal(K j/k)) : g ⟨x, hx.1⟩ = ⟨x, hx.1⟩ := by
    obtain ⟨τ, hτ⟩ := h.surjective (Pi.mulSingle j g)
    have hτx : τ (inclusion (le_iSup K j) ⟨x, hx.1⟩) = inclusion (le_iSup K j) ⟨x, hx.1⟩ :=
      apply_eq_self_of_restrictNormalHomISupPi_eq_one
        (fun i hi ↦ by rw [hτ, Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hi hj)]) hx.2
    have hgx := coe_restrictNormalHomISupPi_apply_apply K τ j ⟨x, hx.1⟩
    rw [hτ, Pi.mulSingle_eq_same] at hgx
    exact Subtype.ext (hgx.trans (congrArg Subtype.val hτx))
  obtain ⟨c, hc⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed _).2 hfix)
  exact mem_bot.2 ⟨c, congrArg Subtype.val hc⟩

/-- **The members of a strongly linearly disjoint family are pairwise disjoint**: a Galois member
`K i` meets every member `K j` with `j ≠ i` only in `k`. -/
theorem inf_eq_bot (h : StronglyLinearDisjoint K) {i j : ι} [IsGalois k (K i)] (hij : i ≠ j) :
    K i ⊓ K j = ⊥ := by
  simpa using h.inf_biSup_eq_bot (I := {j}) hij

/-- **A nontrivial Galois member of a strongly linearly disjoint family is not contained in the
compositum of members with other indices.** This is what fails for the three quadratic subfields
of a biquadratic extension, although they are pairwise disjoint. -/
theorem eq_bot_of_le_biSup (h : StronglyLinearDisjoint K) {j : ι} [IsGalois k (K j)]
    {I : Set ι} (hj : j ∉ I) (hle : K j ≤ ⨆ i ∈ I, K i) : K j = ⊥ := by
  simpa [inf_eq_left.2 hle] using h.inf_biSup_eq_bot hj

end StronglyLinearDisjoint

/-- **Strong linear disjointness inside a normal extension.** If `Ω / k` is normal, the family
`K i` is strongly linearly disjoint iff every family of automorphisms `σ i` of the `K i` is the
family of restrictions of a single automorphism of `Ω`. -/
theorem stronglyLinearDisjoint_iff_forall_exists_restrictNormalHom_eq [Normal k Ω] :
    StronglyLinearDisjoint K ↔ ∀ σ : (i : ι) → Gal(K i/k),
      ∃ τ : Gal(Ω/k), ∀ i, AlgEquiv.restrictNormalHom (K i) τ = σ i := by
  rw [stronglyLinearDisjoint_iff_surjective]
  refine ⟨fun h σ ↦ ?_, fun h σ ↦ ?_⟩
  · obtain ⟨τ, hτ⟩ := h σ
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := ↥(⨆ i, K i)) (E := Ω) τ
    exact ⟨τ, fun i ↦ by rw [← restrictNormalHomISupPi_restrictNormalHom, hτ]⟩
  · obtain ⟨τ, hτ⟩ := h σ
    exact ⟨AlgEquiv.restrictNormalHom ↥(⨆ i, K i) τ, funext fun i ↦ by simp [hτ]⟩

/-- **Prescribing automorphisms of the members of a strongly linearly disjoint family.** Inside a
normal extension `Ω / k`, automorphisms `σ i` of the members `K i` of a strongly linearly
disjoint family are the restrictions of a single automorphism of `Ω`. -/
theorem StronglyLinearDisjoint.exists_restrictNormalHom_eq [Normal k Ω]
    (h : StronglyLinearDisjoint K) (σ : (i : ι) → Gal(K i/k)) :
    ∃ τ : Gal(Ω/k), ∀ i, AlgEquiv.restrictNormalHom (K i) τ = σ i :=
  stronglyLinearDisjoint_iff_forall_exists_restrictNormalHom_eq.1 h σ

/-- **Strong linear disjointness is a finitary condition.** A family `K i` of normal
subextensions, possibly infinite, is strongly linearly disjoint iff each of its finite
subfamilies is. -/
theorem stronglyLinearDisjoint_iff_forall_finset :
    StronglyLinearDisjoint K ↔
      ∀ s : Finset ι, StronglyLinearDisjoint fun i : (s : Set ι) ↦ K i := by
  classical
  refine ⟨fun h s ↦ h.subtype s, fun h ↦ (stronglyLinearDisjoint_iff_surjective K).2 fun σ ↦ ?_⟩
  -- The automorphisms of the compositum restricting to `σ i` on `K i` for each `i ∈ s` form a
  -- nonempty closed set, decreasing in `s`; by compactness of the Krull topology, these sets
  -- have a common point.
  let A (s : Finset ι) : Set Gal(↥(⨆ i, K i)/k) :=
    {τ | ∀ i ∈ s, restrictNormalHomISupPi K τ i = σ i}
  have hA_closed (s : Finset ι) : IsClosed (A s) := by
    have hA : A s = ⋂ i ∈ s, ⋂ x : K i, {τ : Gal(↥(⨆ i, K i)/k) |
        τ (inclusion (le_iSup K i) x) = inclusion (le_iSup K i) (σ i x)} := by
      ext τ
      simp [A, restrictNormalHomISupPi_apply, AlgHom.restrictNormalHom_eq_iff]
    rw [hA]
    exact isClosed_biInter fun i _ ↦ isClosed_iInter fun x ↦
      (Algebra.IsIntegral.isIntegral _).isLocallyConstant_apply.isClosed_fiber _
  have hA_nonempty (s : Finset ι) : (A s).Nonempty := by
    obtain ⟨τ, hτ⟩ := (h s).surjective fun i ↦ σ i
    obtain ⟨τ, rfl⟩ := AlgHom.restrictNormalHom_surjective
      (inclusion (iSup_comp_le K ((↑) : ↥(s : Set ι) → ι))) τ
    exact ⟨τ, fun i hi ↦ by
      rw [← restrictNormalHomISupPi_restrictNormalHom_inclusion (s := (s : Set ι)) K τ ⟨i, hi⟩,
        hτ]⟩
  have hA_directed : Directed (· ⊇ ·) A := fun s t ↦
    ⟨s ∪ t, fun _ hτ i hi ↦ hτ i (Finset.mem_union_left t hi),
      fun _ hτ i hi ↦ hτ i (Finset.mem_union_right s hi)⟩
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
    hA_directed hA_nonempty (fun s ↦ (hA_closed s).isCompact) hA_closed
  exact ⟨τ, funext fun i ↦ Set.mem_iInter.1 hτ {i} i (Finset.mem_singleton_self i)⟩

end Normal

section Galois

variable {K : ι → IntermediateField k Ω} [∀ i, IsGalois k (K i)]

/-- **Composita of disjoint parts of a strongly linearly disjoint family are linearly
disjoint.** For finitely many finite Galois members `K i` and disjoint sets of indices `I` and
`I'`, the composita `⨆ i ∈ I, K i` and `⨆ i ∈ I', K i` are linearly disjoint over `k`. -/
theorem StronglyLinearDisjoint.linearDisjoint_biSup [Finite ι] [∀ i, FiniteDimensional k (K i)]
    (h : StronglyLinearDisjoint K) {I I' : Set ι} (hII' : Disjoint I I') :
    (⨆ i ∈ I, K i : IntermediateField k Ω).LinearDisjoint
      (⨆ i ∈ I', K i : IntermediateField k Ω) := by
  refine linearDisjoint_biSup_of_surjective (J := Set.univ) (fun σ ↦ ?_)
    (Set.subset_univ I) (Set.subset_univ I') hII'
  obtain ⟨τ, hτ⟩ := h.surjective fun i ↦ σ ⟨i, Set.mem_univ i⟩
  exact ⟨τ, funext fun j ↦ by rw [restrictNormalHomBiSupPi_apply, hτ]⟩

/-- **The degree criterion for strong linear disjointness.** Finitely many finite Galois
subextensions `K i` of `Ω / k` are strongly linearly disjoint iff the degree of their compositum
is the product of their degrees. -/
theorem stronglyLinearDisjoint_iff_finrank_eq [Fintype ι] [∀ i, FiniteDimensional k (K i)] :
    StronglyLinearDisjoint K ↔
      Module.finrank k ↥(⨆ i, K i : IntermediateField k Ω) = ∏ i, Module.finrank k (K i) := by
  have : IsGalois k ↥(⨆ i, K i : IntermediateField k Ω) := ⟨⟩
  simp_rw [stronglyLinearDisjoint_iff_bijective, Nat.bijective_iff_injective_and_card,
    Nat.card_pi, IsGalois.card_aut_eq_finrank]
  exact and_iff_right (restrictNormalHomISupPi_injective K)

/-- The degree of `B ⊔ ⨆ i ∈ s, K i` is `[B : k] * ∏ i ∈ s, [K i : k]` when every member meets
`B` and the other members only in `k`. -/
private theorem finrank_sup_biSup_eq [∀ i, FiniteDimensional k (K i)] {B : IntermediateField k Ω}
    [FiniteDimensional k B] (h : ∀ i, K i ⊓ (B ⊔ ⨆ j ∈ ({i}ᶜ : Set ι), K j) = ⊥)
    (s : Finset ι) :
    Module.finrank k ↥(B ⊔ ⨆ i ∈ s, K i) =
      Module.finrank k B * ∏ i ∈ s, Module.finrank k (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show ⨆ i ∈ (∅ : Finset ι), K i = ⊥ by simp, sup_bot_eq, Finset.prod_empty, mul_one]
  | insert a s ha ih =>
    have hbot : K a ⊓ (B ⊔ ⨆ j ∈ s, K j) = ⊥ :=
      eq_bot_mono (inf_le_inf_left _ <| sup_le_sup_left (biSup_mono fun j hj ↦
        Set.mem_compl_singleton_iff.2 (ne_of_mem_of_not_mem hj ha)) _) (h a)
    rw [Finset.iSup_insert, sup_left_comm, (LinearDisjoint.of_inf_eq_bot hbot).finrank_sup, ih,
      Finset.prod_insert ha, mul_left_comm]

/-- **Strong linear disjointness from trivial intersections.** A family of finite Galois
subextensions `K i` of `Ω / k`, possibly infinite, is strongly linearly disjoint iff each member
meets the compositum of the others only in `k`. Pairwise trivial intersections do not suffice: the
three quadratic subfields of a biquadratic extension meet pairwise in `k`. -/
theorem stronglyLinearDisjoint_iff_forall_inf_biSup_eq_bot [∀ i, FiniteDimensional k (K i)] :
    StronglyLinearDisjoint K ↔ ∀ i, K i ⊓ ⨆ j ∈ ({i}ᶜ : Set ι), K j = ⊥ := by
  refine ⟨fun h i ↦ h.inf_biSup_eq_bot (Set.notMem_compl_iff.2 rfl), fun h ↦ ?_⟩
  refine stronglyLinearDisjoint_iff_forall_finset.2 fun s ↦ ?_
  have hs := finrank_sup_biSup_eq (B := ⊥) (by simpa using h) s
  rw [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at hs
  rw [stronglyLinearDisjoint_iff_finrank_eq, iSup_subtype'' (s : Set ι) K, Finset.iSup_coe, hs]
  exact (Finset.prod_coe_sort s fun i ↦ Module.finrank k (K i)).symm

/-- **Disjointness of a compositum from a fixed extension.** If each member of a family of finite
Galois subextensions `K i` of `Ω / k` meets the compositum of `B` with the other members only in
`k`, then `B` meets the compositum of all the members only in `k`. Neither `B` nor the family need
be finite. -/
theorem inf_iSup_eq_bot_of_forall_inf_sup_biSup_eq_bot [∀ i, FiniteDimensional k (K i)]
    {B : IntermediateField k Ω} (h : ∀ i, K i ⊓ (B ⊔ ⨆ j ∈ ({i}ᶜ : Set ι), K j) = ⊥) :
    B ⊓ ⨆ i, K i = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_of_mem_iSup (mem_inf.1 hx).2
  -- Replace `B` by its finite intersection `B'` with the compositum `M` of the `K i`, `i ∈ s`;
  -- the degree formula gives `[M : k] = [B' : k] * [M : k]`.
  set M : IntermediateField k Ω := ⨆ i ∈ s, K i
  have hB' : B ⊓ M = ⊥ := by
    have hle (B' : IntermediateField k Ω) (hB' : B' ≤ B) :
        ∀ i, K i ⊓ (B' ⊔ ⨆ j ∈ ({i}ᶜ : Set ι), K j) = ⊥ := fun i ↦
      eq_bot_mono (inf_le_inf_left _ <| sup_le_sup_right hB' _) (h i)
    have : FiniteDimensional k ↥(B ⊓ M) := .of_injective
      (inclusion (inf_le_right : B ⊓ M ≤ M)).toLinearMap (inclusion_injective inf_le_right)
    have h₁ := finrank_sup_biSup_eq (B := B ⊓ M) (hle _ inf_le_left) s
    have h₀ := finrank_sup_biSup_eq (B := ⊥) (hle _ bot_le) s
    rw [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at h₀
    rw [sup_eq_right.2 inf_le_right, ← h₀] at h₁
    exact IntermediateField.finrank_eq_one_iff.1
      (Nat.eq_of_mul_eq_mul_right Module.finrank_pos (by rw [one_mul]; exact h₁.symm))
  exact hB' ▸ mem_inf.2 ⟨(mem_inf.1 hx).1, hs⟩

end Galois

end IntermediateField
