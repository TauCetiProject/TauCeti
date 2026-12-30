/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.ZFC.Embedding.DirectLimit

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
  Language.DirectLimit.collapseClass_eq_of_surjective hM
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

private theorem natLERec_apply_of_step {m : ℕ} (x : ∀ k, m ≤ k → M k)
    (hx : ∀ k (h : m ≤ k), e k (x k h) = x (k + 1) (h.trans k.le_succ))
    {n : ℕ} (h : m ≤ n) :
    DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) m n h (x m le_rfl) = x n h := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [DirectedSystem.natLERec_succ _ h, Embedding.comp_apply, ih]
    exact hx n h

include hκ_step in
private theorem natLERec_apply_critical {m n : ℕ} (h : m ≤ n) :
    (DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) m n h ⟨(κ m).toZFSet, hκ_mem m⟩ :
      ZFSet.{u}) = (κ n).toZFSet :=
  congrArg Subtype.val <|
    natLERec_apply_of_step e (fun k _ ↦ ⟨(κ k).toZFSet, hκ_mem k⟩)
      (fun k _ ↦ Subtype.ext (hκ_step k)) h

include hM hκ_mem hκ_step hκ_ne hκ_fix in
private theorem natLERec_apply_of_lt_critical {m n : ℕ} (h : m ≤ n) {α : Ordinal.{u}}
    (hα : α < κ m) (hα_mem : α.toZFSet ∈ M m) :
    (DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) m n h ⟨α.toZFSet, hα_mem⟩ :
      ZFSet.{u}) = α.toZFSet := by
  have hmono := (strictMono_critical hM e κ hκ_mem hκ_step hκ_ne hκ_fix).monotone
  have hlt (k : ℕ) (hk : m ≤ k) : α < κ k := hα.trans_le (hmono hk)
  have hmem (k : ℕ) (hk : m ≤ k) : α.toZFSet ∈ M k :=
    (hM k).mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 (hlt k hk)) (hκ_mem k)
  exact congrArg Subtype.val <|
    natLERec_apply_of_step e (fun k hk ↦ ⟨α.toZFSet, hmem k hk⟩)
      (fun k hk ↦ Subtype.ext (hκ_fix k α (hlt k hk) (hmem k hk))) h

private theorem coe_collapseOf_eq_of_isLeast_rank
    (hwf : WellFounded fun x y :
      Language.DirectLimit (fun n ↦ M n) (DirectedSystem.natLERec fun n ↦ (e n).toEmbedding) ↦
      Structure.RelMap Language.mem ![x, y])
    {k : ℕ} {α β : Ordinal.{u}} (hα : α.toZFSet ∈ M k)
    (hfix : ∀ (m : ℕ) (hkm : k ≤ m) (δ : Ordinal.{u}),
      δ < (DirectedSystem.natLERec (fun j ↦ (e j).toEmbedding) k m hkm
        ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank →
      ∀ (hδ_mem : δ.toZFSet ∈ M m),
        (Language.DirectLimit.collapseOf hM
          (fun _ _ h _ φ x ↦ DirectedSystem.realize_natLERec e h φ x) hwf m
          ⟨δ.toZFSet, hδ_mem⟩ : ZFSet.{u}) = δ.toZFSet)
    (hbound : ∀ μ : Ordinal.{u},
      (∀ (m : ℕ) (hkm : k ≤ m),
        (DirectedSystem.natLERec (fun j ↦ (e j).toEmbedding) k m hkm
          ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank ≤ μ) ↔ β ≤ μ) :
    (Language.DirectLimit.collapseOf hM
      (fun _ _ h _ φ x ↦ DirectedSystem.realize_natLERec e h φ x) hwf k
      ⟨α.toZFSet, hα⟩ : ZFSet.{u}) = β.toZFSet := by
  have hf : ∀ i j hij ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (DirectedSystem.natLERec (fun j ↦ (e j).toEmbedding) i j hij ∘ x) ↔
        φ.Realize x := fun _ _ h _ φ x ↦ DirectedSystem.realize_natLERec e h φ x
  have hord := (Language.DirectLimit.isOrdinal_collapseOf_iff hM hf hwf k ⟨α.toZFSet, hα⟩).2
    (ZFSet.isOrdinal_toZFSet α)
  have hleast := Language.DirectLimit.isLeast_rank_collapseOf_toZFSet hM hf hwf hα
  have hset : {μ : Ordinal.{u} | ∀ (m : ℕ) (hkm : k ≤ m) (δ : Ordinal.{u}),
      δ < (DirectedSystem.natLERec (fun j ↦ (e j).toEmbedding) k m hkm
        ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank →
      ∀ (hδ_mem : δ.toZFSet ∈ M m),
        (Language.DirectLimit.collapseOf hM hf hwf m ⟨δ.toZFSet, hδ_mem⟩ : ZFSet.{u}).rank < μ} =
      Set.Ici β := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun hμ ↦ (hbound μ).1 fun m hkm ↦ ?_, fun hβ m hkm δ hδ hδ_mem ↦ ?_⟩
    · by_contra! hlt
      have hord_m : (DirectedSystem.natLERec (fun j ↦ (e j).toEmbedding) k m hkm
          ⟨α.toZFSet, hα⟩ : ZFSet.{u}).IsOrdinal :=
        ((hM k).isOrdinal_apply_iff (hM m)
          (fun z ↦ hf k m hkm set.isOrdinalFormula ![z]) ⟨α.toZFSet, hα⟩).2
          (ZFSet.isOrdinal_toZFSet α)
      have hμ_mem : μ.toZFSet ∈ M m :=
        (hM m).toZFSet_mem_of_lt_rank
          (DirectedSystem.natLERec (fun j ↦ (e j).toEmbedding) k m hkm ⟨α.toZFSet, hα⟩).prop
          hord_m hlt
      have h := hμ m hkm μ hlt hμ_mem
      rw [hfix m hkm μ hlt hμ_mem, Ordinal.rank_toZFSet] at h
      exact lt_irrefl μ h
    · rw [hfix m hkm δ hδ hδ_mem, Ordinal.rank_toZFSet]
      exact hδ.trans_le ((hbound μ).2 hβ m hkm)
  rw [hset] at hleast
  rw [← hord.toZFSet_rank_eq, hleast.unique isLeast_Ici]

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
    refine coe_collapseOf_eq_of_isLeast_rank hM e hwf hγ_mem ?_ fun μ ↦ ?_
    · intro m hkm δ hδ _
      have hfix := natLERec_apply_of_lt_critical hM e κ hκ_mem hκ_step hκ_ne hκ_fix hkm hγ hγ_mem
      have hδγ : δ < γ := by rwa [hfix, Ordinal.rank_toZFSet] at hδ
      exact ih δ hδγ m (hδγ.trans (hγ.trans_le (hmono hkm)))
    · constructor
      · intro hμ
        simpa only [DirectedSystem.natLERec_self, Embedding.refl_apply, Ordinal.rank_toZFSet] using
          hμ k le_rfl
      · intro hγμ m hkm
        rwa [natLERec_apply_of_lt_critical hM e κ hκ_mem hκ_step hκ_ne hκ_fix hkm hγ hγ_mem,
          Ordinal.rank_toZFSet]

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
  refine coe_collapseOf_eq_of_isLeast_rank hM e hwf (hκ_mem n) ?_ fun μ ↦ ?_
  · intro m hnm δ hδ _
    have hδ_lt : δ < κ m := by
      rwa [natLERec_apply_critical e κ hκ_mem hκ_step hnm, Ordinal.rank_toZFSet] at hδ
    exact collapseOf_toZFSet_eq_of_lt hM e κ hκ_mem hκ_step hκ_ne hκ_fix hwf δ m hδ_lt
  · constructor
    · intro hμ
      refine ciSup_le fun m ↦ (hmono (le_max_right n m)).trans ?_
      simpa only [natLERec_apply_critical e κ hκ_mem hκ_step (le_max_left n m),
        Ordinal.rank_toZFSet] using hμ (max n m) (le_max_left n m)
    · intro hμ m hnm
      rw [natLERec_apply_critical e κ hκ_mem hκ_step hnm, Ordinal.rank_toZFSet]
      exact (le_ciSup Ordinal.bddAbove_of_small m).trans hμ

end CriticalChain

end TauCeti.Examples.DirectLimit
