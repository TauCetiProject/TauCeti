/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Submodule.Flag.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule
import TauCeti.RepresentationTheory.BaseChange.AbsoluteSimplicity
import TauCeti.RepresentationTheory.BaseChange.Endomorphism
import TauCeti.RepresentationTheory.Irreducible.Absolute.RankOne
import TauCeti.RepresentationTheory.Subrepresentation.Flag

/-!
# Descent of stable subspaces for representations with upper triangular image

Let `K / k` be an extension of fields, and let `V` be a finite-dimensional representation of a
monoid `G` over `k`. A stable subspace of `K ⊗[k] V` is usually not defined over `k`. This file
shows that it is if the image of `K[G]` in the endomorphisms of `K ⊗[k] V` contains all
endomorphisms that are upper triangular for some `K`-basis of `K ⊗[k] V`. The basis need not be
related to `V`. No hypothesis on the extension is needed. In particular it may be inseparable.

The stable subspaces of `K ⊗[k] V` are then terms of the flag of the basis
(`Subrepresentation.exists_flag_eq`), so they form a chain. Let `X` be one of them, let `W` be a
maximal subrepresentation of `V` with `K ⊗ W ≤ X`, and suppose that `K ⊗ W ≠ X`. Let `W'` cover `W`.
Then `K ⊗ W < X < K ⊗ W'`, because the stable subspaces form a chain. The quotient `W' / W` is
irreducible. Some upper triangular operator projects `K ⊗ W'` onto the line of its last basis
vector, and this vector generates `K ⊗ W'`. So the endomorphisms of `W' / W` are scalars, and `K ⊗
(W' / W)` is still irreducible. This contradicts the position of `X`.

The result applies to parabolic subgroups of `GL_n` over an arbitrary field: over the algebraic
closure they contain a conjugate of the upper triangular group.

## Main results

* `Subrepresentation.exists_toSubmodule_baseChange_eq`: if the image of `K[G]` contains the
  operators that are upper triangular for a `K`-basis of `K ⊗[k] V`, then every stable subspace of
  `K ⊗[k] V` is the base change of a stable subspace of `V`.
* `Subrepresentation.exists_basis_forall_flag_baseChange_eq`: in this case there is a basis of `V`
  whose flag has the same stable terms over `K`.

## References

* A. Borel, *Linear Algebraic Groups*, second edition, Graduate Texts in Mathematics 126, Springer,
  1991, §20 (rational conjugacy theorems, which this descent gives for `GL_n`).
-/

public section

open Module Representation
open scoped TensorProduct MonoidAlgebra

namespace Representation

variable {k K G V : Type*} [Field k] [Field K] [Algebra k K] [Monoid G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V} {n : ℕ}
  {b : Basis (Fin n) K (K ⊗[k] V)}

/-- Suppose that the image of `K[G]` contains the operators that are upper triangular for the basis
`b` of `K ⊗[k] V`. Let `τ` be an irreducible quotient of a subrepresentation `σ` of `ρ`. If the base
change of `σ` is the term of the flag of `b` ending with `b l`, then `τ` stays irreducible over `K`:
the projection to the line of `b l` induces an operator of rank one on `τ`, and `b l` generates. -/
private theorem isIrreducible_baseChange_of_subquotient {U S : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup S] [Module k S] {σ : Representation k G U} {τ : Representation k G S}
    (ι : IntertwiningMap σ ρ) (q : IntertwiningMap σ τ)
    (hι : Function.Injective ι) (hq : Function.Surjective q)
    (hτ : τ.IsIrreducible)
    (hb : ∀ i j, j ≤ i → (b.coord i).smulRight (b j) ∈ (ρ.baseChange K).asAlgebraHom.range)
    {l : Fin n} (hl : (ι.baseChange K).range.toSubmodule = b.flag l.succ) :
    (τ.baseChange K).IsIrreducible := by
  have hιK : Function.Injective (ι.baseChange K) := by
    rw [IntertwiningMap.coe_baseChange]
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := K) ι.toLinearMap hι
  have hqK := IntertwiningMap.baseChange_surjective hq K
  obtain ⟨v, hv⟩ : ∃ v, ι.baseChange K v = b l :=
    (IntertwiningMap.mem_range _ _ _ _).mp (Subrepresentation.mem_toSubmodule.mp
      (hl ▸ b.self_mem_flag (by simp)))
  obtain ⟨a, ha⟩ := (AlgHom.mem_range _).mp (hb l l le_rfl)
  have ha (y : K ⊗[k] U) : (σ.baseChange K).asAlgebraHom a y = b.coord l (ι.baseChange K y) • v :=
    hιK <| by
      rw [IntertwiningMap.apply_asAlgebraHom, map_smul]
      exact (LinearMap.congr_fun ha _).trans (congrArg _ hv.symm)
  have hcyc : (τ.baseChange K).cyclicSubrepresentation (q.baseChange K v) = ⊤ := by
    refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨y, rfl⟩ := hqK x
    have hle : (ι.baseChange K).range.toSubmodule ≤
        (((ρ.baseChange K).cyclicSubrepresentation (b l)).toSubmodule) := by
      rw [hl, b.flag_le_iff]
      intro j hj
      obtain ⟨c, hc⟩ := (AlgHom.mem_range _).mp (hb l j (Fin.castSucc_lt_succ_iff.mp hj))
      exact mem_cyclicSubrepresentation_iff_exists_asAlgebraHom.mpr
        ⟨c, (LinearMap.congr_fun hc _).trans (by simp)⟩
    obtain ⟨c, hc⟩ := mem_cyclicSubrepresentation_iff_exists_asAlgebraHom.mp (hle ⟨y, rfl⟩)
    refine mem_cyclicSubrepresentation_iff_exists_asAlgebraHom.mpr ⟨c, ?_⟩
    rw [← IntertwiningMap.apply_asAlgebraHom]
    refine congrArg _ (hιK ?_)
    rw [IntertwiningMap.apply_asAlgebraHom, hv]
    exact hc
  have hqv : q.baseChange K v ≠ 0 := fun h ↦ by
    have := hτ.nontrivial
    exact top_ne_bot (hcyc ▸ le_bot_iff.mp (cyclicSubrepresentation_le_iff.mpr (by simp [h])))
  -- the operator of `a` on `K ⊗ S` has the line of the generator `q v` as its image
  have haq (y : K ⊗[k] U) : (τ.baseChange K).asAlgebraHom a (q.baseChange K y) =
      b.coord l (ι.baseChange K y) • q.baseChange K v := by
    rw [← IntertwiningMap.apply_asAlgebraHom, ha, map_smul]
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  refine hτ.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective
    (algebraMap_intertwiningMap_surjective_of_baseChange
      (φ := φ) (by simpa using LinearMap.congr_fun hφ 1)
      (algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul hcyc (a := a)
        (hqK.forall.mpr fun y ↦ ⟨_, haq y⟩) fun h ↦ hqv ?_).2)
  simpa [h, hv] using (haq v).symm

/-- **Descent of stable subspaces.** Let `K / k` be an extension of fields, let `ρ` be a
representation on `V` over `k`, and let `b` be a finite `K`-basis of `K ⊗[k] V` such that the image
of `K[G]` contains the operators that are upper triangular for `b`. Then every subrepresentation of
the base change of `ρ` to `K` is the base change of a subrepresentation of `ρ`. -/
theorem _root_.Subrepresentation.exists_toSubmodule_baseChange_eq
    (hb : ∀ i j, j ≤ i → (b.coord i).smulRight (b j) ∈ (ρ.baseChange K).asAlgebraHom.range)
    (X : Subrepresentation (ρ.baseChange K)) :
    ∃ W : Subrepresentation ρ, W.toSubmodule.baseChange K = X.toSubmodule := by
  have := Module.Finite.of_basis b
  have : FiniteDimensional k V := .of_finite_tensorProduct_of_faithfullyFlat K
  have hmono : StrictMono (Subrepresentation.toSubmodule (ρ := ρ)) := fun _ _ h ↦
    Subrepresentation.toSubmodule_lt_toSubmodule.mpr h
  have := hmono.wellFoundedLT
  have := hmono.wellFoundedGT
  -- `W` is maximal among the subrepresentations whose base change lies in `X`
  obtain ⟨W, hWX, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun W : Subrepresentation ρ ↦ W.toSubmodule.baseChange K ≤ X.toSubmodule) ⟨⊥, by simp⟩
  refine ⟨W, by_contra fun hne ↦ ?_⟩
  have hWtop : W ≠ ⊤ := fun h ↦ hne (le_antisymm hWX (by simp [h]))
  obtain ⟨W', hWW'⟩ := exists_covBy_of_wellFoundedLT (a := W) (by simpa [isMax_iff_eq_top])
  have hW'X : ¬ W'.toSubmodule.baseChange K ≤ X.toSubmodule := fun h ↦
    hWW'.lt.not_ge (hmax h hWW'.le)
  let ι := W'.subtype
  let q := (W.comap W'.subtype).mkQ
  have hιr : (ι.baseChange K).range.toSubmodule = W'.toSubmodule.baseChange K := by
    rw [IntertwiningMap.range_toSubmodule, IntertwiningMap.toLinearMap_baseChange]
    simp [ι, Submodule.baseChange]
  -- the stable subspaces are terms of the flag of `b`, so they form a chain
  obtain ⟨i, hi⟩ := Subrepresentation.exists_flag_eq hb (ι.baseChange K).range
  obtain ⟨j, hj⟩ := X.exists_flag_eq hb
  have hji : j < i := lt_of_not_ge fun h ↦ hW'X (by
    rw [← hιr, ← hi, ← hj]; exact b.flag_mono h)
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hji)
  have hirr := isIrreducible_baseChange_of_subquotient ι q W'.subtype_injective
    (Subrepresentation.mkQ_surjective _)
    (Subrepresentation.isSimpleOrder_quotient_comap_subtype_of_covBy hWW') hb hi.symm
  -- a vector of the base change of `W'` that dies in the quotient `W' / W` lies in `X`
  have hker {y} (hy : q.baseChange K y = 0) : ι.baseChange K y ∈ W.toSubmodule.baseChange K := by
    rw [IntertwiningMap.coe_baseChange] at hy ⊢
    exact Submodule.baseChange_apply_mem_baseChange (P := q.toLinearMap.ker) (fun w hw ↦ by
      simpa [ι] using (Subrepresentation.mkQ_comap_subtype_eq_zero_iff w).mp hw)
      (by rwa [← LinearMap.ker_baseChange_of_flat, LinearMap.mem_ker])
  -- a vector `x` of `X` outside the base change of `W` has nonzero image in `W' / W`, so it
  -- generates the base change of `W'` modulo that of `W`
  obtain ⟨x, hx, hxW⟩ := exists_mem_notMem_of_lt (hWX.lt_of_ne hne)
  obtain ⟨y, rfl⟩ : x ∈ (ι.baseChange K).range.toSubmodule := hi ▸ b.flag_mono hji.le (hj ▸ hx)
  have hgen : (Representation.baseChange K _).cyclicSubrepresentation (q.baseChange K y) = ⊤ :=
    (hirr.eq_bot_or_eq_top _).resolve_left fun h ↦ hxW <| hker <|
      Subrepresentation.mem_bot.mp (h ▸ mem_cyclicSubrepresentation_self _)
  refine hW'X (hιr ▸ ?_)
  rintro _ ⟨z, rfl⟩
  obtain ⟨a, ha⟩ := mem_cyclicSubrepresentation_iff_exists_asAlgebraHom.mp
    (hgen ▸ Subrepresentation.mem_top : q.baseChange K z ∈ _)
  have hz := hWX (hker (y := z - (Representation.baseChange K _).asAlgebraHom a y)
    (by rw [map_sub, IntertwiningMap.apply_asAlgebraHom, ha, sub_self]))
  rw [map_sub, IntertwiningMap.apply_asAlgebraHom] at hz
  exact (Submodule.sub_mem_iff_left _
    (asAlgebraHom_mem_of_forall_mem _ X.toSubmodule X.apply_mem_toSubmodule _ hx a)).mp hz

/-- **Descent of a flag.** In the situation of `Subrepresentation.exists_toSubmodule_baseChange_eq`,
there is a basis `c` of `V` over `k` such that the flags of `b` and of the base change of `c` have
the same terms in all degrees in which the term of the flag of `b` is stable. -/
theorem _root_.Subrepresentation.exists_basis_forall_flag_baseChange_eq
    (hb : ∀ i j, j ≤ i → (b.coord i).smulRight (b j) ∈ (ρ.baseChange K).asAlgebraHom.range) :
    ∃ c : Basis (Fin n) k V, ∀ (X : Subrepresentation (ρ.baseChange K)) (i : Fin (n + 1)),
      b.flag i = X.toSubmodule → (c.baseChange K).flag i = X.toSubmodule := by
  have := Module.Finite.of_basis b
  have : FiniteDimensional k V := .of_finite_tensorProduct_of_faithfullyFlat K
  have hn : finrank k V = n := by
    rw [← finrank_baseChange (R := K), finrank_eq_card_basis b, Fintype.card_fin]
  -- the subrepresentations of `ρ` form a chain, because their base changes are terms of a flag
  have hchain : IsChain (· ≤ ·) (Set.range (Subrepresentation.toSubmodule (ρ := ρ))) := by
    rintro _ ⟨W, rfl⟩ _ ⟨W', rfl⟩ -
    have hflag (W : Subrepresentation ρ) : ∃ i, b.flag i = W.toSubmodule.baseChange K :=
      Subrepresentation.exists_flag_eq hb ⟨W.toSubmodule.baseChange K, fun g x hx ↦ by
        rw [baseChange_apply]
        exact Submodule.baseChange_apply_mem_baseChange
          (fun _ hv ↦ W.apply_mem_toSubmodule g hv) hx⟩
    obtain ⟨i, hi⟩ := hflag W
    obtain ⟨j, hj⟩ := hflag W'
    rcases le_total i j with h | h
    · exact .inl (Submodule.baseChange_le_iff.mp (hi ▸ hj ▸ b.flag_mono h))
    · exact .inr (Submodule.baseChange_le_iff.mp (hi ▸ hj ▸ b.flag_mono h))
  obtain ⟨c, hc⟩ := hchain.exists_basis_forall_exists_flag_eq hn
  refine ⟨c, fun X i hi ↦ ?_⟩
  obtain ⟨W, hW⟩ := X.exists_toSubmodule_baseChange_eq hb
  obtain ⟨j, hj⟩ := hc _ ⟨W, rfl⟩
  have hjX : (c.baseChange K).flag j = X.toSubmodule := by
    rw [c.flag_baseChange K, hj, hW]
  have : (j : ℕ) = i := by
    rw [← (c.baseChange K).finrank_flag j, hjX, ← hi, b.finrank_flag]
  rwa [← Fin.ext this]

end Representation
