/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.Hanf.Approximation
public import TauCeti.ModelTheory.Infinitary.EM.TermModel

/-!
# Extracting Ehrenfeucht–Mostowski sources from approximations

The approximating structures need only agree on finitely many formulas at a time.
An infinite homogeneous set suffices to compare an instance with any increasing
reindexing of it, and to realize finitely many instances simultaneously.
Together with the two countable witness conditions this gives
`EMTemplate.isSkolemTemplate_of_approximated`.

`IsCofinallyApproximated.exists_isSkolemTemplate` supplies those conditions by deciding
the substitution instances themselves. Thus the original fragment need not be closed
under substitution. The resulting term model supplies the indiscernibles, which need
not occur in any one of the approximating structures.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, proof of Theorem 5.2, for the
  construction of indiscernibles by successive decisions and witness choices.
* C. Freer, `cameronfreer/infinitary-logic` (Apache-2.0), commit
  `518a366cba97b1ae8c4dc64a297a396939bc3e0b`, `InfinitaryLogic/Methods/SchemaLocalEMSource.lean`,
  for the analogous extraction step. Here we use a single term model directly on the
  completed template. The proofs below are independent.
-/

public section

universe u v w

namespace FirstOrder.Language

open Cardinal Ordinal Set BoundedFormulaInf Fragment

variable {L : Language.{u, v}} {Γ : L.Fragment} {wit : L.WitnessAssignment Γ}
  {σ : L.Sentenceω} {Φ : L.EMTemplate} {pos neg Δ : Set (Σ n, L.BoundedFormulaω Empty n)}

/-- An infinite approximation of the two parts of a template on `Δ` gives an injective
sequence realizing the template there, in a model of the ambient sentence. -/
theorem EMTemplate.exists_realizesOn_of_approximated
    (h : IsApproximatedAt σ {p ∈ Δ | p.2 ∈ Φ.formulas p.1}
      {p ∈ Δ | p.2 ∉ Φ.formulas p.1} (ℵ₀ : Cardinal.{w})) :
    ∃ (N : Type w) (_ : L.Structure N) (I : Type w) (_ : LinearOrder I) (_ : Infinite I)
      (a : I → N), SentenceInf.Realize σ N ∧ Function.Injective a ∧ Φ.RealizesOn a Δ := by
  obtain ⟨N, _, _, H, hσ, hH, ha⟩ := isApproximatedAt_iff.mp h
  refine ⟨N, _, H, inferInstance, infinite_iff.2 hH, Subtype.val, hσ, Subtype.val_injective, ?_⟩
  apply realizesOn_def.mpr
  intro p hp t
  obtain ⟨ht, hf⟩ := isApproximatedOn_iff.mp ha p
    (t.trans (OrderEmbedding.subtype (· ∈ H))) fun i ↦ (t i).property
  exact ⟨fun hr ↦ Classical.byContradiction fun hn ↦ hf ⟨hp, hn⟩ hr, fun hm ↦ ht ⟨hp, hm⟩⟩

/-- A template with countable witnesses on instances is Skolem if each finite part on
instances is approximated at `ℵ₀` in models obeying the given witness assignment. -/
theorem EMTemplate.isSkolemTemplate_of_approximated
    (hob : ∀ (N : Type w) [L.Structure N], SentenceInf.Realize σ N →
      ObeysWitnesses (L := L) Γ wit N)
    (hfin : ∀ Δ ⊆ Γ.substInstances, Δ.Finite →
      IsApproximatedAt σ {p ∈ Δ | p.2 ∈ Φ.formulas p.1} {p ∈ Δ | p.2 ∉ Φ.formulas p.1}
        (ℵ₀ : Cardinal.{w}))
    (hs : ∀ n (ψs : ℕ → L.BoundedFormulaω Empty n), ⟨n, .iSup ψs⟩ ∈ Γ.substInstances →
      BoundedFormulaInf.iSup ψs ∈ Φ.formulas n → ∃ i, ψs i ∈ Φ.formulas n)
    (hi : ∀ n (ψs : ℕ → L.BoundedFormulaω Empty n), ⟨n, .iInf ψs⟩ ∈ Γ.substInstances →
      BoundedFormulaInf.iInf ψs ∉ Φ.formulas n → ∃ i, ψs i ∉ Φ.formulas n) :
    EMTemplate.IsSkolemTemplate.{u, v, w} Γ wit Φ := by
  constructor
  · apply isCoherentOn_def.mpr
    intro p hp m r
    have hr := mapBound_mem_substInstances hp r
    obtain ⟨N, _, I, _, _, a, -, -, ha⟩ := exists_realizesOn_of_approximated
      (hfin {p, ⟨m, p.2.mapBound r⟩} (insert_subset hp (singleton_subset_iff.2 hr)) (by simp))
    exact ha.mapBound_mem_iff (by simp) (by simp)
  · intro m D hD hsub
    obtain ⟨N, _, I, _, _, a, hσ, -, ha⟩ := exists_realizesOn_of_approximated
      (hfin (Sigma.mk m '' D) (image_subset_iff.2 hsub) (hD.image _))
    obtain ⟨t⟩ := nonempty_orderEmbedding_of_finite_infinite (Fin m) I
    exact ⟨N, _, hob N hσ, a ∘ t, fun φ hφ ↦ ha.realize_iff (mem_image_of_mem _ hφ) t⟩
  · intro n ψs hψ m τ ht
    have hm := substBounds_mem_substInstances hψ τ
    rw [substBounds_iSup] at hm ht
    exact hs m _ hm ht
  · intro n ψs hψ m τ ht
    have hm := substBounds_mem_substInstances hψ τ
    rw [substBounds_iInf] at hm ht
    exact hi m _ hm ht

/-- Extend a cofinally approximated condition to a Skolem template. Only the set of
substitution instances has to be countable. The initial decisions are preserved even
for formulas outside that set. -/
theorem IsCofinallyApproximated.exists_isSkolemTemplate
    (h : IsCofinallyApproximated.{u, v, w} σ pos neg) (hc : Γ.substInstances.Countable)
    (hob : ∀ (N : Type w) [L.Structure N], SentenceInf.Realize σ N →
      ObeysWitnesses (L := L) Γ wit N) :
    ∃ Φ : L.EMTemplate, EMTemplate.IsSkolemTemplate.{u, v, w} Γ wit Φ ∧
      (∀ p ∈ pos, p.2 ∈ Φ.formulas p.1) ∧ (∀ p ∈ neg, p.2 ∉ Φ.formulas p.1) := by
  obtain ⟨P, Q, hp, hn, htot, hd, hs, hi, hf⟩ := h.exists_total hc
  let Φ : L.EMTemplate := ⟨fun n ↦ {φ | ⟨n, φ⟩ ∈ P}⟩
  have hnot (p) (hq : p ∈ Q) : p.2 ∉ Φ.formulas p.1 :=
    fun ht ↦ Set.disjoint_left.1 hd ht hq
  have hneg (p) (hm : p ∈ Γ.substInstances) (ht : p.2 ∉ Φ.formulas p.1) : p ∈ Q :=
    (htot p hm).resolve_left ht
  refine ⟨Φ, EMTemplate.isSkolemTemplate_of_approximated hob ?_ hs ?_,
    fun _ hmem ↦ hp hmem, fun p hmem ↦ hnot p (hn hmem)⟩
  · intro D hD hfin
    have ha := hf {p ∈ D | p.2 ∈ Φ.formulas p.1} (fun _ hp ↦ hp.2) (hfin.sep _)
      {p ∈ D | p.2 ∉ Φ.formulas p.1} (fun p hp ↦ hneg p (hD hp.1) hp.2) (hfin.sep _)
    exact (isCofinallyApproximated_iff.mp ha 0 (omega_pos 1)).mono
      subset_union_right subset_union_right (aleph0_le_beth _)
  · intro n ψs hm ht
    obtain ⟨i, hi⟩ := hi n ψs hm (hneg _ hm ht)
    exact ⟨i, hnot _ hi⟩

open EMTemplate Term

/-- Extract an injective Ehrenfeucht–Mostowski source in a language already equipped
with witnesses. The ambient sentence enforces the witnesses in the approximating
models. The distinguished sentence `ψ` need only be a substitution instance. -/
theorem exists_isEMSource_of_forall_beth_of_obeysWitnesses {ψ : L.Sentenceω}
    (hc : Γ.substInstances.Countable)
    (hEq : (⟨2, equal (var (Sum.inr 0)) (var (Sum.inr 1))⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Γ)
    (hR : ∀ ⦃l : ℕ⦄ (R : L.Relations l),
      (⟨l, rel R fun i ↦ var (Sum.inr i)⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Γ)
    (hψ : ⟨0, ψ⟩ ∈ Γ.substInstances)
    (hob : ∀ (N : Type w) [L.Structure N], SentenceInf.Realize σ N →
      ObeysWitnesses (L := L) Γ wit N)
    (h : ∀ α : Ordinal.{w}, α < ω₁ → ∃ (N : Type w) (_ : L.Structure N),
      SentenceInf.Realize σ N ∧ SentenceInf.Realize ψ N ∧ ℶ_ α ≤ #N) :
    ∃ (M : Type u) (_ : L.Structure M) (a : ℕ → M),
      IsEMSource Γ a ∧ Function.Injective a ∧ SentenceInf.Realize ψ M := by
  -- Record equality negatively so the fragment need not contain its negation.
  let eq : L.BoundedFormulaω Empty 2 := equal (var (Sum.inr 0)) (var (Sum.inr 1))
  have start : IsCofinallyApproximated.{u, v, w} σ (morleySeed ψ) (insert ⟨2, eq⟩ ∅) := by
    apply isCofinallyApproximated_iff.mpr
    intro α hα
    obtain ⟨N, _, _, H, hσ, hH, ha⟩ := isApproximatedAt_iff.mp
      (isCofinallyApproximated_iff.mp (isCofinallyApproximated_start h) α hα)
    refine isApproximatedAt_iff.mpr ⟨N, _, _, H, hσ, hH, ha.insert_neg (ψ := eq) ?_⟩
    intro t _
    simp [eq, t.injective.ne (by decide : (0 : Fin 2) ≠ 1)]
  obtain ⟨Φ, hΦ, hp, hn⟩ := start.exists_isSkolemTemplate hc hob
  have ha := EMModel.realizesOn_skeleton (J := ℕ) hΦ hEq hR
  exact ⟨Φ.EMModel ℕ, inferInstance, EMModel.skeleton Φ, EMModel.isEMSource_skeleton hΦ hEq hR,
    EMModel.skeleton_injective hΦ hEq (hn _ (mem_insert _ _)),
    (ha.realize_sentence_iff hψ).2 (hp ⟨0, ψ⟩ (by simp))⟩

end FirstOrder.Language
