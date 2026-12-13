/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.Isomorphism
public import TauCeti.ModelTheory.Scott.Stabilization
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.ModelTheory.RelationalConfiguration.LanguageMap

/-!
# Nonmeasurability of the zero stratum of internal stabilization

The countability assumption on the vocabulary in the Borel strata theorem matters even at
level zero. On a nontrivial carrier, if uncountably many symbols have the same arity at least
two, no countable sublanguage detects stabilization at zero. The configuration with all relations
empty is fixed by all permutations and stabilizes at zero. Outside the sublanguage we can
make just one atom true, on a tuple containing two distinct elements. The elements still
agree on all atomic tests in one variable, but only the first can start such a tuple.

This concerns the product σ-algebra on configurations, which can be strictly smaller than
the Borel σ-algebra of the product topology.
-/

public section

namespace TauCeti.RelationalConfiguration

open FirstOrder FirstOrder.Language

variable {L : Language} [L.IsRelational] {V : Type*}

/-- A configuration fixed by every permutation has internal stabilization ordinal zero. -/
theorem selfStabilizationOrdinal_eq_zero_of_forall_smul_eq
    {c : RelationalConfiguration L V} (hc : ∀ σ : Equiv.Perm V, σ • c = c) :
    @selfStabilizationOrdinal L _ V c.toStructure = 0 := by
  let _ := c.toStructure
  apply le_antisymm _ bot_le
  rw [selfStabilizationOrdinal_le_iff, selfStabilizesCompletely_def]
  intro n a b
  refine ⟨fun h => ?_, fun h => h.mono le_self_add⟩
  obtain ⟨σ, -, hσ⟩ := exists_perm_apply_eq_of_eq_iff (fun _ : V => ())
    (BFEquiv.zero.mp h).eq_iff fun _ => rfl
  let e : V ≃[L] V :=
    { toEquiv := σ
      map_fun' := fun f => isEmptyElim f
      map_rel' := (mem_stabilizer_iff c σ).mp (MulAction.mem_stabilizer_iff.mpr (hc σ)) }
  have he : e ∘ a = b := funext hσ
  rw [← he]
  exact e.bfEquiv _ a

-- The first two arguments of the unique true atom distinguish its entries at level one.
private theorem not_selfStabilizationOrdinal_le_zero_of_single_atom
    {n : ℕ} (R : L.Relations (n + 2)) {x y : V} (hxy : x ≠ y)
    (f : Fin (n + 2) → Fin 2) (hf : f 0 = 0) (hf' : f 1 = Fin.last 1)
    {c : RelationalConfiguration L V}
    (hc : ∀ a, c.eval a = true ↔ a = atom R (Fin.snoc (fun _ : Fin 1 => x) y ∘ f)) :
    ¬ @selfStabilizationOrdinal L _ V c.toStructure ≤ 0 := by
  let _ := c.toStructure
  -- No constant tuple realizes the unique true atom.
  have hdiag {k : ℕ} (S : L.Relations k) (v : V) :
      ¬ Structure.RelMap S (fun _ => v) := by
    rw [toStructure_relMap, hc, atom_eq_atom_iff]
    rintro ⟨h, ht⟩
    cases h
    have h₀ := congrFun (eq_of_heq ht) 0
    have h₁ := congrFun (eq_of_heq ht) 1
    simp only [Function.comp_apply, hf, hf', Fin.snoc_apply_zero, Fin.snoc_last] at h₀ h₁
    exact hxy (h₀.symm.trans h₁)
  let a : Fin 1 → V := fun _ => x
  let b : Fin 1 → V := fun _ => y
  have hab : SameAtomicType (L := L) a b :=
    (sameAtomicType_iff _ _).mpr ⟨fun _ _ => iff_of_true rfl rfl,
      fun S _ => iff_of_false (hdiag S x) (hdiag S y)⟩
  rw [selfStabilizationOrdinal_le_iff, selfStabilizesCompletely_def]
  intro h
  have hstep := (h 1 a b).mp (BFEquiv.zero.mpr hab)
  rw [zero_add, BFEquiv.one] at hstep
  obtain ⟨z, hz⟩ := hstep.2.1 y
  have hrel := hz.rel_iff R f
  simp only [toStructure_relMap, hc] at hrel
  have heq := atom_injective R (hrel.mp rfl)
  exact hxy (by simpa [hf, a, b] using congrFun heq.symm 0)

/-- If uncountably many relation symbols have a common arity at least two, the zero stratum
of the internal stabilization ordinal is not product-measurable on any nontrivial carrier. -/
theorem not_measurableSet_setOf_selfStabilizationOrdinal_le_zero [Nontrivial V]
    (n : ℕ) [Uncountable (L.Relations (n + 2))] :
    ¬ MeasurableSet {c : RelationalConfiguration L V |
      @selfStabilizationOrdinal L _ V c.toStructure ≤ 0} := by
  classical
  intro h
  obtain ⟨S, hS, D, -, hD⟩ := exists_countable_sublanguage_of_measurableSet h
  obtain ⟨R, hR⟩ : ∃ R : L.Relations (n + 2), Sigma.mk (n + 2) R ∉ S := by
    by_contra! hall
    exact Set.not_countable_univ ((hS.preimage sigma_mk_injective).mono fun R _ => hall R)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  let f : Fin (n + 2) → Fin 2 := fun i => if i = 0 then 0 else Fin.last 1
  let t := Fin.snoc (fun _ : Fin 1 => x) y ∘ f
  let c : RelationalConfiguration L V := mk fun _ => false
  let d : RelationalConfiguration L V := mk fun a => decide (a = atom R t)
  have hc : @selfStabilizationOrdinal L _ V c.toStructure = 0 :=
    selfStabilizationOrdinal_eq_zero_of_forall_smul_eq fun σ =>
      ext fun a => by simp [eval_perm_smul, c]
  have hd := not_selfStabilizationOrdinal_le_zero_of_single_atom R hxy f
    (by simp [f]) (by simp [f]) (c := d) (by simp [d, t])
  -- The two codes have exactly the same reduct to the proposed support.
  have heq : (symbSublangIncl ∅ S).reductConfiguration d =
      (symbSublangIncl ∅ S).reductConfiguration c := by
    apply ext
    intro a
    induction a using Atom.induction_atom with
    | h Q v =>
      have hne : atom Q.val v ≠ atom R t := fun he =>
        hR ((atom_eq_atom_iff.mp he).1 ▸ Q.property)
      simp [LHom.eval_reductConfiguration, symbSublangIncl_onRelation, d, c, hne]
  apply hd
  rw [Set.ext_iff] at hD
  apply (hD d).mpr
  rw [Set.mem_preimage, heq]
  exact (hD c).mp hc.le

end TauCeti.RelationalConfiguration
