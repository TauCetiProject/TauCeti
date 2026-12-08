/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.Homology.DieudonneComplex.Completion

/-!
# Strict Dieudonné complexes

A Dieudonné complex `M` is *strict* (Bhatt–Lurie–Mathew) if it is saturated and the canonical
map `ρ_M : M ⟶ W(M)` to its completion `W(M) = lim_r M / (im Vʳ + im d Vʳ)` is an isomorphism of
Dieudonné complexes. In the work of Bhatt–Lurie–Mathew the saturated de Rham–Witt complex of an
`𝔽_p`-algebra is a strict Dieudonné complex, and strict Dieudonné complexes are equivalent to
strict Dieudonné towers via `M ↦ (W_r(M))_r`.

Since a morphism of Dieudonné complexes is an isomorphism iff it is bijective in every degree,
strictness is a degreewise condition. In degree `n` the kernel of `ρ_M` is `⋂_r Nʳ Mⁿ`, where
`Nʳ Mⁿ = im Vʳ + im d Vʳ` is the Verschiebung filtration, and `ρ_M` is surjective iff every
sequence `(x_r)_r` with `x_r - x_{r+1} ∈ Nʳ Mⁿ` has a limit `y` with `x_r - y ∈ Nʳ Mⁿ` for all
`r`. So `M` is strict iff every `Mⁿ` is separated and complete for its Verschiebung filtration.

For a Dieudonné complex concentrated in degree `0`, given by an abelian group `A` with an
endomorphism `F`, the Verschiebung filtration of a saturated complex is the `p`-adic filtration
`pʳ A`. Such a complex is saturated iff `A` is `p`-torsion-free and `F` is bijective, and then
it is strict iff `A` is moreover `p`-adically complete.

## Main definitions

* `TauCeti.DieudonneComplex.IsStrict`: strictness of a Dieudonné complex.

## Main results

* `TauCeti.DieudonneComplex.IsSaturated.isStrict_iff`: a saturated Dieudonné complex is strict
  iff `ρ_M` is an isomorphism.
* `TauCeti.DieudonneComplex.IsSaturated.isStrict_iff_bijective`: a saturated Dieudonné complex
  is strict iff `ρ_M` is bijective in every degree.
* `TauCeti.DieudonneComplex.IsSaturated.ker_toCompletion_f`: the kernel of `ρ_M` in degree `n`
  is `⋂_r Nʳ Mⁿ`.
* `TauCeti.DieudonneComplex.IsSaturated.toCompletion_f_surjective_iff`: `ρ_M` is surjective in
  degree `n` iff `Mⁿ` is complete for the Verschiebung filtration.
* `TauCeti.DieudonneComplex.IsSaturated.isStrict_iff_separated_complete`: a saturated
  Dieudonné complex is strict iff every `Mⁿ` is separated and complete for the Verschiebung
  filtration.
* `TauCeti.DieudonneComplex.IsStrict.of_iso`: strictness is invariant under isomorphism.
* `TauCeti.DieudonneComplex.isSaturated_iff_of_isZero` and
  `TauCeti.DieudonneComplex.isStrict_iff_of_isZero`: a Dieudonné complex concentrated in
  degree `0` is saturated iff its degree-`0` term is `p`-torsion-free and its Frobenius is
  bijective, and strict iff moreover that term is `p`-adically complete.

## References

* B. Bhatt, J. Lurie, A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque 424 (2021),
  arXiv:1805.05501, Definition 2.5.4 and Example 2.5.6.
-/

public section

open CategoryTheory Limits CochainComplex

universe u

namespace TauCeti

namespace DieudonneComplex

variable {p : ℕ} {M N : DieudonneComplex.{u} p}

variable (M) in
/-- A Dieudonné complex is *strict* if it is saturated and the canonical morphism
`ρ_M : M ⟶ W(M)` to its completion is an isomorphism. -/
structure IsStrict : Prop where
  /-- A strict Dieudonné complex is saturated. -/
  isSaturated : M.IsSaturated
  /-- The canonical morphism to the completion is an isomorphism. -/
  isIso_toCompletion : IsIso isSaturated.toCompletion

namespace IsSaturated

variable (hM : M.IsSaturated)
include hM

/-- A saturated Dieudonné complex is strict iff `ρ_M : M ⟶ W(M)` is an isomorphism. -/
lemma isStrict_iff : M.IsStrict ↔ IsIso hM.toCompletion :=
  ⟨fun h ↦ h.isIso_toCompletion, fun h ↦ ⟨hM, h⟩⟩

/-- A saturated Dieudonné complex is strict iff `ρ_M : M ⟶ W(M)` is bijective in every
degree. -/
lemma isStrict_iff_bijective :
    M.IsStrict ↔ ∀ n, Function.Bijective (hM.toCompletion.hom.f n).hom := by
  rw [hM.isStrict_iff, isIso_iff_bijective]

/-- The kernel of `ρ_M` in degree `n` is `⋂_r Nʳ Mⁿ`. -/
lemma ker_toCompletion_f (n : ℤ) :
    (hM.toCompletion.hom.f n).hom.ker = ⨅ r, hM.verschiebungFiltration r n := by
  ext x
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_iInf, toCompletion_f_apply_eq_zero_iff]

/-- `ρ_M` is injective in degree `n` iff `Mⁿ` is separated for the Verschiebung filtration:
`⋂_r Nʳ Mⁿ = 0`. -/
lemma toCompletion_f_injective_iff (n : ℤ) :
    Function.Injective (hM.toCompletion.hom.f n).hom ↔
      ∀ x : M.X n, (∀ r, x ∈ hM.verschiebungFiltration r n) → x = 0 := by
  rw [injective_iff_map_eq_zero]
  exact forall_congr' fun x ↦ by rw [toCompletion_f_apply_eq_zero_iff]

/-- `ρ_M` is surjective in degree `n` iff `Mⁿ` is complete for the Verschiebung filtration:
every sequence `(x_r)_r` with `x_r - x_{r+1} ∈ Nʳ Mⁿ` has a limit `y`, with `x_r - y ∈ Nʳ Mⁿ`
for every `r`. -/
lemma toCompletion_f_surjective_iff (n : ℤ) :
    Function.Surjective (hM.toCompletion.hom.f n).hom ↔
      ∀ x : ℕ → M.X n, (∀ r, x r - x (r + 1) ∈ hM.verschiebungFiltration r n) →
        ∃ y, ∀ r, x r - y ∈ hM.verschiebungFiltration r n := by
  refine ⟨fun h x hx ↦ ?_, fun h z ↦ ?_⟩
  · -- The classes `[x_r]_r` form a compatible family; a preimage under `ρ_M` is a limit.
    obtain ⟨y, hy⟩ := h <| hM.completionMk n (fun r ↦ ((hM.toVerschiebungQuotient r).f n).hom (x r))
      fun r ↦ by
        rw [verschiebungQuotientRestriction_f_apply, toVerschiebungQuotient_f_apply_eq_iff,
          ← neg_mem_iff, neg_sub]
        exact hx r
    refine ⟨y, fun r ↦ ?_⟩
    rw [← toVerschiebungQuotient_f_apply_eq_iff, ← hM.completionEval_f_toCompletion_f_apply r y, hy,
      completionEval_f_completionMk]
  · -- Representatives `x_r` of the terms of `z` form a Cauchy sequence; its limit maps to `z`.
    choose x hx using fun r ↦
      hM.toVerschiebungQuotient_f_surjective r n (((hM.completionEval r).f n).hom z)
    obtain ⟨y, hy⟩ := h x fun r ↦ by
      rw [← toVerschiebungQuotient_f_apply_eq_iff,
        ← hM.verschiebungQuotientRestriction_f_apply r (x (r + 1)), hx, hx,
        verschiebungQuotientRestriction_f_completionEval_f_apply]
    refine ⟨y, hM.completion_ext fun r ↦ ?_⟩
    rw [completionEval_f_toCompletion_f_apply, ← hx r, toVerschiebungQuotient_f_apply_eq_iff,
      ← neg_mem_iff, neg_sub]
    exact hy r

/-- A saturated Dieudonné complex is strict iff every term `Mⁿ` is separated and complete for
its Verschiebung filtration `Nʳ Mⁿ = im Vʳ + im d Vʳ`. -/
theorem isStrict_iff_separated_complete :
    M.IsStrict ↔ ∀ n,
      (∀ x : M.X n, (∀ r, x ∈ hM.verschiebungFiltration r n) → x = 0) ∧
      ∀ x : ℕ → M.X n, (∀ r, x r - x (r + 1) ∈ hM.verschiebungFiltration r n) →
        ∃ y, ∀ r, x r - y ∈ hM.verschiebungFiltration r n := by
  rw [hM.isStrict_iff_bijective]
  exact forall_congr' fun n ↦ by
    rw [Function.Bijective, toCompletion_f_injective_iff, toCompletion_f_surjective_iff]

end IsSaturated

/-- Strictness is invariant under isomorphisms of Dieudonné complexes. -/
lemma IsStrict.of_iso (hM : M.IsStrict) (e : M ≅ N) : N.IsStrict := by
  have hN := hM.isSaturated.of_iso e
  have := hM.isIso_toCompletion
  have : IsIso (hM.isSaturated.completionMap hN e.hom) :=
    ⟨hN.completionMap hM.isSaturated e.inv,
      by rw [← IsSaturated.completionMap_comp, e.hom_inv_id, IsSaturated.completionMap_id],
      by rw [← IsSaturated.completionMap_comp, e.inv_hom_id, IsSaturated.completionMap_id]⟩
  -- `ρ_N = e⁻¹ ≫ ρ_M ≫ W(e)`, by naturality of `ρ`.
  have h : hN.toCompletion =
      e.inv ≫ hM.isSaturated.toCompletion ≫ hM.isSaturated.completionMap hN e.hom := by
    rw [IsSaturated.toCompletion_comp_completionMap, Iso.inv_hom_id_assoc]
  rw [hN.isStrict_iff, h]
  infer_instance

section DegreeZero

/-! ### Dieudonné complexes concentrated in degree zero -/

variable (hM0 : ∀ n ≠ 0, IsZero (M.X n))
include hM0

/-- A Dieudonné complex concentrated in degree `0` is saturated iff its degree-`0` term is
`p`-torsion-free and its Frobenius is bijective. -/
lemma isSaturated_iff_of_isZero :
    M.IsSaturated ↔ IsSMulRegular (M.X 0) p ∧ Function.Bijective (M.F 0).hom := by
  have hs (n : ℤ) (hn : n ≠ 0) : Subsingleton (M.X n) :=
    AddCommGrpCat.subsingleton_of_isZero (hM0 n hn)
  have hd : M.d 0 1 = 0 := (hM0 _ one_ne_zero).eq_of_tgt _ _
  refine ⟨fun h ↦ ⟨h.isSMulRegular 0, h.injective_F 0, fun x ↦ ?_⟩, fun ⟨hp, hF⟩ ↦ ?_⟩
  · exact h.decalageAddSubgroup_le_range 0 ((mem_decalageAddSubgroup_iff _ _).2 ⟨0, by simp [hd]⟩)
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n x _ ↦ ?_⟩ <;> obtain rfl | hn := eq_or_ne n 0
  · exact hp
  · exact fun _ _ _ ↦ (hs n hn).elim _ _
  · exact hF.injective
  · exact fun _ _ _ ↦ (hs n hn).elim _ _
  · exact hF.surjective x
  · exact ⟨x, (hs n hn).elim _ _⟩

/-- A Dieudonné complex concentrated in degree `0` is strict iff its degree-`0` term `A` is
`p`-torsion-free and `p`-adically complete and its Frobenius is bijective. -/
theorem isStrict_iff_of_isZero :
    M.IsStrict ↔ IsSMulRegular (M.X 0) p ∧ Function.Bijective (M.F 0).hom ∧
      IsAdicComplete (Ideal.span {(p : ℤ)}) (M.X 0) := by
  have hs (n : ℤ) (hn : n ≠ 0) : Subsingleton (M.X n) :=
    AddCommGrpCat.subsingleton_of_isZero (hM0 n hn)
  have hd₁ : M.d (0 - 1) 0 = 0 := (hM0 _ (by norm_num)).eq_of_src _ _
  have hd₂ : M.d 0 (0 + 1) = 0 := (hM0 _ (by norm_num)).eq_of_tgt _ _
  -- On `M⁰` the Verschiebung filtration is the `p`-adic filtration `(p)ʳ • ⊤` of a `ℤ`-module.
  have hmem (hM : M.IsSaturated) (r : ℕ) (x : M.X 0) :
      x ∈ hM.verschiebungFiltration r 0 ↔
        x ∈ (Ideal.span {(p : ℤ)} ^ r • ⊤ : Submodule ℤ (M.X 0)) := by
    rw [hM.mem_verschiebungFiltration_iff_of_d_eq_zero hd₁ hd₂, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, ← Nat.cast_pow, natCast_zsmul]
  refine ⟨fun h ↦ ?_, fun ⟨hp, hF, hc⟩ ↦ ?_⟩
  · obtain ⟨hp, hF⟩ := (isSaturated_iff_of_isZero hM0).1 h.isSaturated
    obtain ⟨hsep, hcomp⟩ := (h.isSaturated.isStrict_iff_separated_complete).1 h 0
    refine ⟨hp, hF, (isAdicComplete_iff _ _).2 ⟨⟨fun x hx ↦ hsep x fun r ↦ ?_⟩,
      ⟨fun x hx ↦ ?_⟩⟩⟩
    · simpa [hmem, SModEq.sub_mem] using hx r
    · obtain ⟨y, hy⟩ := hcomp x fun r ↦ (hmem _ r _).2 (SModEq.sub_mem.1 (hx r.le_succ))
      exact ⟨y, fun r ↦ SModEq.sub_mem.2 ((hmem _ r _).1 (hy r))⟩
  · have hM := (isSaturated_iff_of_isZero hM0).2 ⟨hp, hF⟩
    refine (hM.isStrict_iff_separated_complete).2 fun n ↦ ?_
    obtain rfl | hn := eq_or_ne n 0
    · refine ⟨fun x hx ↦ hc.haus' x fun r ↦ ?_, fun x hx ↦ ?_⟩
      · simpa [SModEq.sub_mem, hmem] using hx r
      · -- The successive Cauchy condition implies the `I`-adic one.
        have hx' : AdicCompletion.IsAdicCauchy (Ideal.span {(p : ℤ)}) (M.X 0) x :=
          (AdicCompletion.isAdicCauchy_iff _ _ x).2 fun r ↦
            SModEq.sub_mem.2 ((hmem hM r _).1 (hx r))
        obtain ⟨y, hy⟩ := hc.prec' x hx'
        exact ⟨y, fun r ↦ (hmem hM r _).2 (SModEq.sub_mem.1 (hy r))⟩
    · exact ⟨fun _ _ ↦ (hs n hn).elim _ _, fun x _ ↦ ⟨0, fun r ↦ by
        rw [(hs n hn).elim (x r - 0) 0]; exact zero_mem _⟩⟩

end DegreeZero

end DieudonneComplex

end TauCeti
