/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule
public import TauCeti.RingTheory.Nilpotent.Annihilator

import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Order.OrderIsoNat
import TauCeti.CategoryTheory.Preadditive.ModCat.Noetherian
import TauCeti.CategoryTheory.Subobject.Equivalence

/-!
# Nil subsets of endomorphism rings of Artinian and Noetherian modules

Let `F : ModCat C` be a module over a preadditive category `C`, and let `I` be a subset of the
endomorphism ring `End F` that is closed under multiplication and consists of nilpotent elements.
If `F` is Artinian or Noetherian, then `I` is nilpotent: all products of some fixed number of
members of `I` vanish (`TauCeti.ModCat.exists_prod_eq_zero_of_isNilpotent`). For a nil subring
`I` this is Fisher's theorem for Artinian modules and Small's theorem for Noetherian modules
[Fisher 1972, Thms. 1.5 and 2.1]; it covers nil one-sided ideals of `End F` [AF, Thm. 29.2].

The proof splits into a ring-theoretic and a module-theoretic half. For the ring-theoretic half,
see `TauCeti.IsLeftTNilpotent.exists_prod_eq_zero` and
`TauCeti.exists_seq_of_not_isLeftTNilpotent`, which need the ascending chain condition on left
annihilators of the ring. Here we supply that chain condition and rule out the sequences of
Fisher's selection lemma:

* If `F` is Artinian, the left annihilators of `End F` satisfy the ascending chain condition, since
  a left annihilator `L` is determined by the submodule `⋂_{a ∈ L} ker a`
  [Fisher 1972, Lemma 1.1]. A sequence `x` as in the selection lemma cannot exist: writing
  `sₙ = x 0 * ⋯ * x (n - 1)`, the images `sₙ F` stabilize from some `k` on, so
  `ker sᵢ ⊔ x i F = F` for `i ≥ k`, while `x i F ⊆ ker sₙ` for `n > i`. By the modular law the
  intersections `ker s_k ∩ ⋯ ∩ ker s_j` then decrease strictly, contradicting the descending chain
  condition [Fisher 1972, proof of Thm. 1.5]. Hence `I` is left T-nilpotent.
* If `F` is Noetherian, the right annihilators of `End F` satisfy the ascending chain condition,
  since a right annihilator `R` consists of the endomorphisms with image in `⨆_{y ∈ R} y F`. A
  sequence as in the selection lemma for the opposite ring, with `pₙ = x (n - 1) * ⋯ * x 0` and
  `x i * pₙ = 0` for `i < n`, cannot exist: once the kernels of the `pₙ` stabilize, each `x i` is
  injective on `pᵢ F` and kills the later `pₙ F`, so the images `pᵢ F` form an independent family
  of nonzero submodules, contradicting the ascending chain condition. Formally this is the order
  dual of the lattice argument for the Artinian case. Hence `I` is right T-nilpotent, and the
  ring-theoretic half applies in `(End F)ᵐᵒᵖ`.

Fisher states his theorems for nil subrings; the selection lemma and both module arguments only
multiply members of `I`, so they apply to multiplicatively closed nil subsets.

## Main results

* `TauCeti.ModCat.isArtinianObject_iff_wellFoundedLT_submodule`: a module is Artinian exactly when
  its concrete submodules satisfy the descending chain condition.
* `TauCeti.ModCat.wellFoundedGT_leftAnnihilator_end`: the left annihilators of `End F` satisfy
  the ascending chain condition when `F` is Artinian.
* `TauCeti.ModCat.wellFoundedGT_leftAnnihilator_end_mulOpposite`: the right annihilators of
  `End F`, that is, the left annihilators of `(End F)ᵐᵒᵖ`, satisfy the ascending chain condition
  when `F` is Noetherian.
* `TauCeti.ModCat.exists_prod_eq_zero_of_isNilpotent`: multiplicatively closed nil subsets of the
  endomorphism ring of an Artinian or Noetherian module are nilpotent.

## References

* J. W. Fisher, *Nil subrings of endomorphism rings of modules*, Proc. Amer. Math. Soc. 34
  (1972), 75–78, Lemma 1.1, Theorems 1.5 and 2.1.
* [AF] F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics 13, Springer (1992), §29, Theorem 29.2.
-/

public section

open CategoryTheory

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A module is Artinian exactly when its concrete submodules satisfy the descending chain
condition. -/
theorem isArtinianObject_iff_wellFoundedLT_submodule (F : ModCat.{w} C) :
    IsArtinianObject F ↔ WellFoundedLT (Submodule F) :=
  isArtinianObject_iff_of_orderIso (Submodule.orderIsoSubobject F).symm

variable {F : ModCat.{w} C}

open _root_.TauCeti.ModCat.Submodule (range ker)

/-- A product `a * b` of endomorphisms vanishes exactly when the range of `b` lies in the kernel
of `a`. -/
private theorem mul_eq_zero_iff_range_le_ker {a b : End F} :
    a * b = 0 ↔ range b.asHom ≤ ker a.asHom := by
  rw [Submodule.range_le_ker_iff, End.ext_iff, End.mul_asHom]
  rfl

/-- **The left annihilators of the endomorphism ring of an Artinian module satisfy the ascending
chain condition** [Fisher 1972, Lemma 1.1]: a left annihilator `L` consists of the endomorphisms
whose kernel contains `⋂_{a ∈ L} ker a`, and this intersection shrinks strictly as `L` grows. -/
theorem wellFoundedGT_leftAnnihilator_end [IsArtinianObject F] :
    WellFoundedGT (Set.range (leftAnnihilator (S := End F))) := by
  have := (isArtinianObject_iff_wellFoundedLT_submodule F).1 inferInstance
  let K (L : Set.range (leftAnnihilator (S := End F))) : Submodule F :=
    ⨅ a ∈ (L : Set (End F)), ker a.asHom
  have hK (L : Set.range (leftAnnihilator (S := End F))) (a : End F) :
      a ∈ (L : Set (End F)) ↔ K L ≤ ker a.asHom := by
    obtain ⟨_, X, rfl⟩ := L
    refine ⟨fun ha ↦ iInf₂_le a ha, fun h ↦ mem_leftAnnihilator.2 fun x hx ↦ ?_⟩
    rw [mul_eq_zero_iff_range_le_ker]
    exact le_trans
      (le_iInf₂ fun b hb ↦ mul_eq_zero_iff_range_le_ker.1 (mem_leftAnnihilator.1 hb x hx)) h
  refine StrictAnti.wellFoundedGT (f := K) fun L₁ L₂ hlt ↦ ?_
  refine lt_of_le_of_ne (le_iInf₂ fun a ha ↦ iInf₂_le a (hlt.le ha)) fun heq ↦ hlt.ne ?_
  ext a
  rw [hK, hK, heq]

/-- **The right annihilators of the endomorphism ring of a Noetherian module satisfy the ascending
chain condition**, stated for the left annihilators of the opposite ring: a right annihilator `R`
consists of the endomorphisms whose range lies in `⨆_{y ∈ R} y F`, and this supremum grows
strictly with `R`. -/
theorem wellFoundedGT_leftAnnihilator_end_mulOpposite [IsNoetherianObject F] :
    WellFoundedGT (Set.range (leftAnnihilator (S := (End F)ᵐᵒᵖ))) := by
  have := (isNoetherianObject_iff_wellFoundedGT_submodule F).1 inferInstance
  let W (L : Set.range (leftAnnihilator (S := (End F)ᵐᵒᵖ))) : Submodule F :=
    ⨆ y ∈ (L : Set (End F)ᵐᵒᵖ), range y.unop.asHom
  have hW (L : Set.range (leftAnnihilator (S := (End F)ᵐᵒᵖ))) (a : (End F)ᵐᵒᵖ) :
      a ∈ (L : Set (End F)ᵐᵒᵖ) ↔ range a.unop.asHom ≤ W L := by
    obtain ⟨_, X, rfl⟩ := L
    refine ⟨fun ha ↦ le_iSup₂ (f := fun y _ ↦ range y.unop.asHom) a ha,
      fun h ↦ mem_leftAnnihilator.2 fun x hx ↦ ?_⟩
    rw [← MulOpposite.unop_inj, MulOpposite.unop_mul, MulOpposite.unop_zero,
      mul_eq_zero_iff_range_le_ker]
    refine h.trans (iSup₂_le fun b hb ↦ mul_eq_zero_iff_range_le_ker.1 ?_)
    rw [← MulOpposite.unop_mul, mem_leftAnnihilator.1 hb x hx, MulOpposite.unop_zero]
  refine StrictMono.wellFoundedGT (f := W) fun L₁ L₂ hlt ↦ ?_
  refine lt_of_le_of_ne (iSup₂_le fun a ha ↦ le_iSup₂ (f := fun y _ ↦ range y.unop.asHom) a
    (hlt.le ha)) fun heq ↦ hlt.ne ?_
  ext a
  rw [hW, hW, heq]

/-- **Fisher's descending chain**, in lattice form [Fisher 1972, proof of Thm. 1.5]. In a complete
modular lattice with the descending chain condition, let `a b : ℕ → L` satisfy `a i ⊔ b i = ⊤` for
`i ≥ k` and `b i ≤ a n` for `i < n`. Then some `a j` is `⊤`: the meets `a k ⊓ ⋯ ⊓ a (j - 1)`
stabilize, so they lie below `a j` for some `j ≥ k`, and the modular law moves the lower end of
the meet up to `j`. -/
private theorem exists_eq_top_of_sup_eq_top {L : Type*} [CompleteLattice L] [IsModularLattice L]
    [WellFoundedLT L] (a b : ℕ → L) (k : ℕ) (hsup : ∀ i, k ≤ i → a i ⊔ b i = ⊤)
    (hle : ∀ i n, i < n → b i ≤ a n) : ∃ j, a j = ⊤ := by
  let H (i j : ℕ) : L := ⨅ l ∈ Finset.Ico i j, a l
  obtain ⟨j₀, hj₀⟩ := WellFoundedLT.antitone_chain_condition (f := H k)
    fun _ _ hab ↦ biInf_mono fun _ hl ↦ Finset.Ico_subset_Ico_right hab hl
  set j := max j₀ k
  have hHj : H k j ≤ a j := by
    rw [(hj₀ j (le_max_left _ _)).symm.trans (hj₀ (j + 1) (by omega))]
    exact iInf₂_le j (Finset.mem_Ico.2 ⟨le_max_right _ _, by omega⟩)
  -- By the modular law, `H i j ≤ a j` propagates from `i = k` up to `i = j`.
  have key (d : ℕ) (hd : k + d ≤ j) : H (k + d) j ≤ a j := by
    induction d with
    | zero => simpa using hHj
    | succ d ih =>
      have hlt : k + d < j := by omega
      have h := ih (by omega)
      rw [show H (k + d) j = a (k + d) ⊓ H (k + d + 1) j by
        simp only [H, ← Finset.insert_Ico_add_one_left_eq_Ico hlt, Finset.iInf_insert]] at h
      have hb : b (k + d) ≤ H (k + d + 1) j :=
        le_iInf₂ fun l hl ↦ hle _ _ (by rw [Finset.mem_Ico] at hl; omega)
      rw [← add_assoc]
      calc H (k + d + 1) j
          = (b (k + d) ⊔ a (k + d)) ⊓ H (k + d + 1) j := by
            rw [sup_comm, hsup _ (by omega), top_inf_eq]
        _ = b (k + d) ⊔ a (k + d) ⊓ H (k + d + 1) j := sup_inf_assoc_of_le _ hb
        _ ≤ a j := sup_le (hle _ _ hlt) h
  have htop := key (j - k) (by omega)
  rw [Nat.add_sub_cancel' (le_max_right _ _), show H j j = ⊤ by simp [H], top_le_iff] at htop
  exact ⟨j, htop⟩

/-- **Fisher's descending chain** [Fisher 1972, proof of Thm. 1.5]. Over a module with the
descending chain condition on submodules, no sequence of endomorphisms `x` has nonzero initial
products `sₙ = x 0 * ⋯ * x (n - 1)` with `sₙ * x i = 0` for all `i < n`. -/
private theorem false_of_seq_of_wellFoundedLT [WellFoundedLT (Submodule F)] (x : ℕ → End F)
    (hne : ∀ n, ((List.range n).map x).prod ≠ 0)
    (hx : ∀ i n, i < n → ((List.range n).map x).prod * x i = 0) : False := by
  let s (n : ℕ) : End F := ((List.range n).map x).prod
  have hs (n : ℕ) : s (n + 1) = s n * x n := List.prod_range_succ _ _
  -- The images `sₙ F` decrease, so they are constant from some `k` on.
  obtain ⟨k, hk⟩ := WellFoundedLT.antitone_chain_condition (f := fun n ↦ range (s n).asHom)
    (antitone_nat_of_succ_le fun n ↦ by
      simp only [hs, End.mul_asHom]
      exact Submodule.range_comp_le _ _)
  have hk' (m : ℕ) (hm : k ≤ m) : range (s m).asHom = range (s k).asHom := (hk m hm).symm
  -- Hence `ker sᵢ ⊔ x i F = F` for `i ≥ k`.
  have hsup (i : ℕ) (hi : k ≤ i) : ker (s i).asHom ⊔ range (x i).asHom = ⊤ := by
    refine eq_top_iff.2 (Submodule.le_def.2 fun X m _ ↦ ?_)
    obtain ⟨m', hm'⟩ := (Submodule.mem_range _).1 <|
      show (s i).asHom.hom.app X m ∈ (range (s (i + 1)).asHom).carrier X by
        rw [hk' (i + 1) (by omega), ← hk' i hi]
        exact (Submodule.mem_range _).2 ⟨m, rfl⟩
    refine Submodule.mem_sup.2 ⟨m - (x i).asHom.hom.app X m', ?_, _,
      (Submodule.mem_range _).2 ⟨m', rfl⟩, sub_add_cancel _ _⟩
    rw [Submodule.mem_ker, map_sub, ← hm', sub_eq_zero, hs]
    rfl
  obtain ⟨j, hj⟩ := exists_eq_top_of_sup_eq_top (fun n ↦ ker (s n).asHom)
    (fun i ↦ range (x i).asHom) k hsup fun i n h ↦ mul_eq_zero_iff_range_le_ker.1 (hx i n h)
  exact hne j (End.ext (by rw [(Submodule.ker_eq_top_iff _).1 hj, End.zero_asHom]))

/-- **The dual of Fisher's descending chain**, for Small's theorem. Over a module with the
ascending chain condition on submodules, no sequence of endomorphisms `x i` has nonzero products
`pₙ = x (n - 1) * ⋯ * x 0` with `x i * pₙ = 0` for all `i < n`. The sequence is given in the
opposite ring, where `pₙ` is an initial product. -/
private theorem false_of_seq_of_wellFoundedGT [WellFoundedGT (Submodule F)] (x : ℕ → (End F)ᵐᵒᵖ)
    (hne : ∀ n, ((List.range n).map x).prod ≠ 0)
    (hx : ∀ i n, i < n → ((List.range n).map x).prod * x i = 0) : False := by
  let p (n : ℕ) : End F := (((List.range n).map x).prod).unop
  have hp (n : ℕ) : p (n + 1) = (x n).unop * p n := by
    simp only [p, List.prod_range_succ, MulOpposite.unop_mul]
  have hkill (i n : ℕ) (h : i < n) : range (p n).asHom ≤ ker (x i).unop.asHom := by
    rw [← mul_eq_zero_iff_range_le_ker, ← MulOpposite.unop_mul, hx i n h, MulOpposite.unop_zero]
  -- The kernels of the `pₙ` increase, so they are constant from some `k` on.
  obtain ⟨k, hk⟩ := WellFoundedGT.monotone_chain_condition
    ⟨fun n ↦ ker (p n).asHom, monotone_nat_of_le_succ fun n ↦ Submodule.le_def.2 fun X m hm ↦ by
      rw [Submodule.mem_ker] at hm ⊢
      rw [hp, End.mul_asHom]
      simp [hm]⟩
  have hk' (m : ℕ) (hm : k ≤ m) : ker (p m).asHom = ker (p k).asHom := (hk m hm).symm
  -- Hence `x i` is injective on `pᵢ F` for `i ≥ k`.
  have hinj (i : ℕ) (hi : k ≤ i) : range (p i).asHom ⊓ ker (x i).unop.asHom = ⊥ := by
    refine eq_bot_iff.2 (Submodule.le_def.2 fun X y hy ↦ ?_)
    rw [Submodule.carrier_inf, AddSubgroup.mem_inf] at hy
    obtain ⟨hy, hm⟩ := hy
    obtain ⟨m, rfl⟩ := (Submodule.mem_range _).1 hy
    have hm' : m ∈ (ker (p (i + 1)).asHom).carrier X := by
      rw [Submodule.mem_ker] at hm ⊢
      rw [hp, End.mul_asHom]
      exact hm
    rw [hk' (i + 1) (by omega), ← hk' i hi, Submodule.mem_ker] at hm'
    rw [hm']
    exact zero_mem _
  -- In the order dual of the submodule lattice, `exists_eq_top_of_sup_eq_top` finds `p_j F = 0`.
  obtain ⟨j, hj⟩ := exists_eq_top_of_sup_eq_top (L := (Submodule F)ᵒᵈ)
    (fun n ↦ OrderDual.toDual (range (p n).asHom))
    (fun i ↦ OrderDual.toDual (ker (x i).unop.asHom)) k hinj hkill
  refine hne j (MulOpposite.unop_injective ?_)
  exact End.ext (by rw [MulOpposite.unop_zero, End.zero_asHom]; exact
    (Submodule.range_eq_bot_iff _).1 hj)

/-- **Multiplicatively closed nil sets of endomorphisms of an Artinian or Noetherian module are
nilpotent.** If `F` is Artinian or Noetherian and `I ⊆ End F` is closed under multiplication and
consists of nilpotent elements, then all products of some fixed number of members of `I` vanish.
For nil subrings this is due to Fisher (Artinian case) and Small (Noetherian case)
[Fisher 1972, Thms. 1.5 and 2.1]. -/
theorem exists_prod_eq_zero_of_isNilpotent (hF : IsArtinianObject F ∨ IsNoetherianObject F)
    (I : Set (End F)) (hI : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I) (hnil : ∀ a ∈ I, IsNilpotent a) :
    ∃ n : ℕ, ∀ a : Fin n → End F, (∀ i, a i ∈ I) → (List.ofFn a).prod = 0 := by
  rcases hF with hF | hF
  · have := wellFoundedGT_leftAnnihilator_end (F := F)
    have := (isArtinianObject_iff_wellFoundedLT_submodule F).1 hF
    refine IsLeftTNilpotent.exists_prod_eq_zero (by_contra fun h ↦ ?_)
    obtain ⟨x, -, hne, hx⟩ := exists_seq_of_not_isLeftTNilpotent hI hnil h
    exact false_of_seq_of_wellFoundedLT x hne hx
  · have := wellFoundedGT_leftAnnihilator_end_mulOpposite (F := F)
    have := (isNoetherianObject_iff_wellFoundedGT_submodule F).1 hF
    -- In the opposite ring, the same set is multiplicatively closed and nil.
    let I' : Set (End F)ᵐᵒᵖ := MulOpposite.unop ⁻¹' I
    have hI' : ∀ a ∈ I', ∀ b ∈ I', a * b ∈ I' := fun a ha b hb ↦ hI _ hb _ ha
    have hnil' : ∀ a ∈ I', IsNilpotent a := fun a ha ↦ isNilpotent_unop.1 (hnil _ ha)
    obtain ⟨n, hn⟩ := IsLeftTNilpotent.exists_prod_eq_zero (I := I') (by_contra fun h ↦ by
      obtain ⟨x, -, hne, hx⟩ := exists_seq_of_not_isLeftTNilpotent hI' hnil' h
      exact false_of_seq_of_wellFoundedGT x hne hx)
    refine ⟨n, fun a ha ↦ MulOpposite.op_injective ?_⟩
    rw [MulOpposite.op_list_prod, MulOpposite.op_zero,
      ← hn (fun i ↦ MulOpposite.op (a i.rev)) fun i ↦ ha _]
    congr 1
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_ofFn, List.length_map,
      List.length_ofFn, Fin.rev]
    exact congrArg _ (congrArg a (Fin.ext (by simp; omega)))

end TauCeti.ModCat
