/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.ZFC.Embedding.DirectLimit
import Mathlib.SetTheory.Ordinal.Family

/-!
# Examples: direct limits of elementary embeddings between transitive classes

* The constant directed system on a transitive class `M` with identity transition maps is
  well-founded, collapses back to `M`, and has the identity as each stage embedding.
* For a chain of elementary embeddings `e n : M n ↪ₑ[Language.set] M (n + 1)` between transitive
  classes such that each `e n` has critical point `κ n` with `e n (κ n) = κ (n + 1)`, if the
  direct limit is well-founded then the collapsed image of every `κ n` is `⨆ m, κ m`.
-/

public section

universe u v

open FirstOrder FirstOrder.Language

namespace TauCeti.Examples.DirectLimit

/-! ### The constant system on a transitive class -/

local instance instDirectedSystemConst {ι : Type v} [Preorder ι] {M : ZFClass.{u}} :
    DirectedSystem (fun _ : ι ↦ M) (fun _ _ _ ↦ ⇑(Embedding.refl Language.set M)) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

section Constant

variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [Small.{u} ι]
  {M : ZFClass.{u}}

omit [Small.{u} ι] in
/-- The constant directed system on a class with identity transition maps has well-founded
membership in its direct limit. -/
theorem wellFounded_const :
    WellFounded fun x y :
      Language.DirectLimit (fun _ : ι ↦ M) (fun _ _ _ ↦ Embedding.refl Language.set M) ↦
      Structure.RelMap Language.mem ![x, y] :=
  Language.DirectLimit.wellFounded_relMap_mem_of_lift
    (hwf := by simpa only [ZFClass.relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one] using
      ZFClass.wellFounded_mem M)
    (k := fun _ ↦ Embedding.refl Language.set M)
    (hk := fun _ _ _ _ ↦ rfl)

/-- The constant directed system on a transitive class collapses to the class itself. -/
theorem collapseClass_const (hM : M.IsTransitive)
    (hwf : WellFounded fun x y :
      Language.DirectLimit (fun _ : ι ↦ M) (fun _ _ _ ↦ Embedding.refl Language.set M) ↦
      Structure.RelMap Language.mem ![x, y]) :
    Language.DirectLimit.collapseClass (fun _ : ι ↦ M)
      (fun _ _ _ ↦ Embedding.refl Language.set M) hwf = M :=
  Language.DirectLimit.collapseClass_eq_of_surjective (fun _ ↦ hM) hM
    (fun _ ↦ Embedding.refl Language.set M) (fun _ _ _ _ ↦ rfl)
    (fun z ↦ ⟨Classical.arbitrary ι, z, rfl⟩) hwf

/-- Each stage embedding of the constant directed system on a transitive class is the identity on
elements. -/
theorem coe_collapseOf_const (hM : M.IsTransitive)
    (hwf : WellFounded fun x y :
      Language.DirectLimit (fun _ : ι ↦ M) (fun _ _ _ ↦ Embedding.refl Language.set M) ↦
      Structure.RelMap Language.mem ![x, y]) (i : ι) (x : M) :
    (Language.DirectLimit.collapseOf (M := fun _ : ι ↦ M)
      (f := fun _ _ _ ↦ Embedding.refl Language.set M)
      (fun _ ↦ hM) (fun _ _ _ _ _ _ ↦ by simp [Function.comp_def])
      hwf i x : ZFSet.{u}) = (x : ZFSet.{u}) := by
  rw [Language.DirectLimit.collapseOf_apply]
  exact Language.DirectLimit.coe_collapseEquiv_of_eq_of_surjective (fun _ ↦ hM) hM
    (fun _ ↦ Embedding.refl Language.set M) (fun _ _ _ _ ↦ rfl)
    (fun z ↦ ⟨Classical.arbitrary ι, z, rfl⟩) hwf i x

end Constant

/-! ### An `ℕ`-chain of critical points -/

section CriticalChain

variable {M : ℕ → ZFClass.{u}} (hM : ∀ n, (M n).IsTransitive)
  (e : ∀ n, M n ↪ₑ[Language.set] M (n + 1))
  (κ : ℕ → Ordinal.{u})
  (hκ_mem : ∀ n, (κ n).toZFSet ∈ M n)
  (hκ_step : ∀ n, (e n ⟨(κ n).toZFSet, hκ_mem n⟩ : ZFSet.{u}) = (κ (n + 1)).toZFSet)
  (hκ_ne : ∀ n, κ n ≠ κ (n + 1))
  (hκ_fix : ∀ n, ∀ α < κ n, ∀ hα : α.toZFSet ∈ M n,
    (e n ⟨α.toZFSet, hα⟩ : ZFSet.{u}) = α.toZFSet)

include hM hκ_mem hκ_step hκ_ne hκ_fix in
private theorem lt_succ_of_critical (n : ℕ) : κ n < κ (n + 1) := by
  by_contra! hle
  obtain hlt | heq := lt_or_eq_of_le hle
  · have hmem : (κ (n + 1)).toZFSet ∈ M n :=
      (hM n).mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 hlt) (hκ_mem n)
    have hfix := hκ_fix n (κ (n + 1)) hlt hmem
    have heq := (e n).injective (Subtype.ext (hfix.trans (hκ_step n).symm))
    exact hκ_ne n (Ordinal.toZFSet_injective (congrArg Subtype.val heq)).symm
  · exact hκ_ne n heq.symm

include hM hκ_mem hκ_step hκ_ne hκ_fix in
private theorem strictMono_critical : StrictMono κ :=
  strictMono_nat_of_lt_succ (lt_succ_of_critical hM e κ hκ_mem hκ_step hκ_ne hκ_fix)

include hκ_step in
private theorem natLERec_apply_critical {m n : ℕ} (h : m ≤ n) :
    (DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) m n h ⟨(κ m).toZFSet, hκ_mem m⟩ :
      ZFSet.{u}) = (κ n).toZFSet := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [DirectedSystem.natLERec_succ _ h, Embedding.comp_apply]
    have hsub : DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) m n h
        ⟨(κ m).toZFSet, hκ_mem m⟩ = ⟨(κ n).toZFSet, hκ_mem n⟩ := Subtype.ext ih
    rw [hsub]
    exact hκ_step n

include hM hκ_mem hκ_step hκ_ne hκ_fix in
private theorem natLERec_apply_of_lt_critical {m n : ℕ} (h : m ≤ n) {α : Ordinal.{u}}
    (hα : α < κ m) (hα_mem : α.toZFSet ∈ M m) :
    (DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) m n h ⟨α.toZFSet, hα_mem⟩ :
      ZFSet.{u}) = α.toZFSet := by
  have hmono := (strictMono_critical hM e κ hκ_mem hκ_step hκ_ne hκ_fix).monotone
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [DirectedSystem.natLERec_succ _ h, Embedding.comp_apply]
    have hlt_n : α < κ n := hα.trans_le (hmono h)
    have hmem_n : α.toZFSet ∈ M n :=
      (hM n).mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 hlt_n) (hκ_mem n)
    have hsub : DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) m n h
        ⟨α.toZFSet, hα_mem⟩ = ⟨α.toZFSet, hmem_n⟩ := Subtype.ext ih
    rw [hsub]
    exact hκ_fix n α hlt_n hmem_n

private theorem coe_collapseOf_eq_of_isLeast_rank
    (hwf : WellFounded fun x y :
      Language.DirectLimit (fun n ↦ M n) (DirectedSystem.natLERec fun n ↦ (e n).toEmbedding) ↦
      Structure.RelMap Language.mem ![x, y])
    {k : ℕ} {α β : Ordinal.{u}} (hα : α.toZFSet ∈ M k)
    (hset : {μ : Ordinal.{u} | ∀ (m : ℕ) (hkm : k ≤ m) (δ : Ordinal.{u})
        (hδ : δ < (DirectedSystem.natLERec (fun j ↦ (e j).toEmbedding) k m hkm
          ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank),
        (Language.DirectLimit.collapseOf hM
          (fun _ _ h _ φ x ↦ DirectedSystem.realize_natLERec e h φ x) hwf m
          ⟨δ.toZFSet, Language.DirectLimit.mem_of_lt_rank_f hM
            (fun _ _ h _ φ x ↦ DirectedSystem.realize_natLERec e h φ x) hkm hα hδ⟩ :
          ZFSet.{u}).rank < μ} = {μ : Ordinal.{u} | β ≤ μ}) :
    (Language.DirectLimit.collapseOf hM
      (fun _ _ h _ φ x ↦ DirectedSystem.realize_natLERec e h φ x) hwf k
      ⟨α.toZFSet, hα⟩ : ZFSet.{u}) = β.toZFSet := by
  have hf : ∀ i j hij ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (DirectedSystem.natLERec (fun j ↦ (e j).toEmbedding) i j hij ∘ x) ↔
        φ.Realize x := fun _ _ h _ φ x ↦ DirectedSystem.realize_natLERec e h φ x
  have hord := (Language.DirectLimit.isOrdinal_collapseOf_iff hM hf hwf k ⟨α.toZFSet, hα⟩).2
    (ZFSet.isOrdinal_toZFSet α)
  have hleast := Language.DirectLimit.isLeast_rank_collapseOf_toZFSet hM hf hwf hα
  rw [hset] at hleast
  rw [← hord.toZFSet_rank_eq, hleast.unique ⟨by rw [Set.mem_ofPred_eq], fun _ h ↦ h⟩]

include hκ_step hκ_ne hκ_fix in
private theorem collapseOf_toZFSet_eq_of_lt
    (hwf : WellFounded fun x y :
      Language.DirectLimit (fun n ↦ M n) (DirectedSystem.natLERec fun n ↦ (e n).toEmbedding) ↦
      Structure.RelMap Language.mem ![x, y]) :
    ∀ γ : Ordinal.{u}, ∀ k : ℕ, (hγ : γ < κ k) →
      (Language.DirectLimit.collapseOf hM
        (fun _ _ h _ φ x ↦ DirectedSystem.realize_natLERec e h φ x) hwf k
        ⟨γ.toZFSet, (hM k).mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 hγ) (hκ_mem k)⟩ :
        ZFSet.{u}) = γ.toZFSet := by
  have hmono := (strictMono_critical hM e κ hκ_mem hκ_step hκ_ne hκ_fix).monotone
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro k hγ
    have hγ_mem : γ.toZFSet ∈ M k :=
      (hM k).mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 hγ) (hκ_mem k)
    refine coe_collapseOf_eq_of_isLeast_rank hM e hwf hγ_mem ?_
    ext μ
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hμ ↦ ?_, fun hμ m hkm δ hδ ↦ ?_⟩
    · by_contra! hlt
      have hlt_r : μ < (DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) k k le_rfl
          ⟨γ.toZFSet, hγ_mem⟩ : ZFSet.{u}).rank := by
        rw [DirectedSystem.natLERec_self, Embedding.refl_apply, Ordinal.rank_toZFSet]
        exact hlt
      have h := hμ k le_rfl μ hlt_r
      rw [ih μ hlt k (hlt.trans hγ), Ordinal.rank_toZFSet] at h
      exact lt_irrefl μ h
    · have hfix := natLERec_apply_of_lt_critical hM e κ hκ_mem hκ_step hκ_ne hκ_fix hkm hγ hγ_mem
      have hδγ : δ < γ := by rwa [hfix, Ordinal.rank_toZFSet] at hδ
      rw [ih δ hδγ m (hδγ.trans (hγ.trans_le (hmono hkm))), Ordinal.rank_toZFSet]
      exact hδγ.trans_le hμ

include hκ_step hκ_ne hκ_fix in
/-- For a well-founded direct limit of an `ℕ`-chain of elementary embeddings whose consecutive
critical points satisfy `e n (κ n) = κ (n + 1)`, the collapsed image of every `κ n` is
`⨆ m, κ m`. -/
theorem collapseOf_critical_eq_iSup
    (hwf : WellFounded fun x y :
      Language.DirectLimit (fun n ↦ M n) (DirectedSystem.natLERec fun n ↦ (e n).toEmbedding) ↦
      Structure.RelMap Language.mem ![x, y])
    (n : ℕ) :
    (Language.DirectLimit.collapseOf hM
      (fun _ _ h _ φ x ↦ DirectedSystem.realize_natLERec e h φ x) hwf n
      ⟨(κ n).toZFSet, hκ_mem n⟩ : ZFSet.{u}) = (⨆ m, κ m).toZFSet := by
  have hmono := (strictMono_critical hM e κ hκ_mem hκ_step hκ_ne hκ_fix).monotone
  refine coe_collapseOf_eq_of_isLeast_rank hM e hwf (hκ_mem n) ?_
  ext μ
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hμ ↦ ciSup_le fun m ↦ ?_, fun hμ m hnm γ hγ ↦ ?_⟩
  · by_contra! hlt
    have hle : n ≤ max n m := le_max_left n m
    have hμlt : μ < κ (max n m) := hlt.trans_le (hmono (le_max_right n m))
    have hstep := natLERec_apply_critical e κ hκ_mem hκ_step hle
    have hlt_r : μ < (DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) n (max n m) hle
        ⟨(κ n).toZFSet, hκ_mem n⟩ : ZFSet.{u}).rank := by
      rwa [hstep, Ordinal.rank_toZFSet]
    have h := hμ (max n m) hle μ hlt_r
    rw [collapseOf_toZFSet_eq_of_lt hM e κ hκ_mem hκ_step hκ_ne hκ_fix hwf μ (max n m) hμlt,
      Ordinal.rank_toZFSet] at h
    exact lt_irrefl μ h
  · have hstep := natLERec_apply_critical e κ hκ_mem hκ_step hnm
    have hγ_lt : γ < κ m := by rwa [hstep, Ordinal.rank_toZFSet] at hγ
    rw [collapseOf_toZFSet_eq_of_lt hM e κ hκ_mem hκ_step hκ_ne hκ_fix hwf γ m hγ_lt,
      Ordinal.rank_toZFSet]
    exact (hγ_lt.trans_le (le_ciSup Ordinal.bddAbove_of_small m)).trans_le hμ

end CriticalChain

end TauCeti.Examples.DirectLimit
