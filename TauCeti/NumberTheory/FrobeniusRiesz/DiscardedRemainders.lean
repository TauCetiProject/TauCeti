/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz
public import TauCeti.NumberTheory.FrobeniusRiesz.TwistFamily
import TauCeti.Algebra.Order.BigOperators.Sum.Union
import TauCeti.NumberTheory.MulChar.Lemmas

/-!
# Discarded characters in a cyclic Frobenius average

Averaging over the common kernel leaves the cyclic family and its three auxiliary twists.
Bounds at the two prime searches apply to the discarded characters over the entire common
window. Summing a nonnegative cost over discarded characters costs at most the sum over the
three twists of the cyclic family, regardless of the host degree.

The analytic inputs to the comparison are those of Levent Alpöge's `UpperTheory.Top.GChi`,
and the sum over discarded characters is the term in `UpperTheory.Comparison₂.sigA_le` in
[`SigALe.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/PrimitiveCosets/SigALe.lean
-/

public section

open DirichletCharacter Finset TauCeti
open scoped NNReal

namespace MonoidHom

variable {N q d : ℕ} [NeZero N] [Fact q.Prime] [Fact d.Prime] {G : Type*}

/-- Transfer the estimates of the two auxiliary prime searches to a surviving character
outside the kept cyclic family. The second search tests the original family and its first twists.
The logarithmic-derivative bound at the search scale `Y` then also holds at `x` in the window. -/
theorem norm_rieszRemainder_and_logDeriv_le_of_legendreTwists
    [Group G] (f : (ZMod N)ˣ →* G) (ψ α β χ : G →* ℂˣ)
    (hqN : q ∣ N) (hdN : d ∣ N)
    (hα : MulChar.ofUnitHom (α.comp f) =
      changeLevel hqN ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)))
    (hβ : MulChar.ofUnitHom (β.comp f) =
      changeLevel hdN ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)))
    (hχ : ψ.ker ⊓ α.ker ⊓ β.ker ≤ χ.ker)
    (hnot : PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f)) ∉
      (PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily)
    {Y J x θ : ℝ} (hY : 0 < Y) (hx : x ∈ Set.Icc Y (Y ^ J))
    (hfirst : ∀ κ ∈ (PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily,
      (∀ y ∈ Set.Icc Y (Y ^ J), ‖(κ.legendreTwist (Fact.out : q.Prime)).rieszRemainder y‖ ≤
          y ^ θ) ∧
        ‖logDeriv (κ.legendreTwist (Fact.out : q.Prime)).character.LFunction 1‖ ≤
          4 * Real.log Y)
    (hsecond : ∀ κ ∈ (PrimitiveDirichletCharacter.of
        (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily.adjoinLegendreTwists (Fact.out : q.Prime),
      (∀ y ∈ Set.Icc Y (Y ^ J), ‖(κ.legendreTwist (Fact.out : d.Prime)).rieszRemainder y‖ ≤
          y ^ θ) ∧
        ‖logDeriv (κ.legendreTwist (Fact.out : d.Prime)).character.LFunction 1‖ ≤
          4 * Real.log Y) :
    ‖(PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))).rieszRemainder x‖ ≤ x ^ θ ∧
      ‖logDeriv (PrimitiveDirichletCharacter.of
        (MulChar.ofUnitHom (χ.comp f))).character.LFunction 1‖ ≤ 4 * Real.log x := by
  let F (ξ : G →* ℂˣ) := PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ξ.comp f))
  let Good (κ : PrimitiveDirichletCharacter) :=
    (∀ y ∈ Set.Icc Y (Y ^ J), ‖κ.rieszRemainder y‖ ≤ y ^ θ) ∧
      ‖logDeriv κ.character.LFunction 1‖ ≤ 4 * Real.log Y
  have hpull : (ψ.comp f).ker ⊓ (α.comp f).ker ⊓ (β.comp f).ker ≤ (χ.comp f).ker := by
    intro u hu
    exact hχ hu
  obtain ⟨κ, hκ, heq⟩ :=
    f.exists_mem_cyclicFamily_of_ofUnitHom_comp_eq_legendreTwist ψ α β χ hqN hdN hα hβ hpull hnot
  have hboth := (forall_mem_adjoinLegendreTwists_iff (Fact.out : q.Prime)
    (Fact.out : d.Prime) Good).mp hsecond κ hκ
  have hgood : Good (F χ) := by
    rcases heq with heq | heq | heq
    · exact (congrArg Good heq).mpr (hfirst κ hκ)
    · exact (congrArg Good heq).mpr hboth.1
    · exact (congrArg Good heq).mpr hboth.2
  exact ⟨hgood.1 x hx, hgood.2.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hY hx.1) (by norm_num))⟩

/-- The sum of a nonnegative cost over any selected non-kept survivors is bounded by the cost
of the three nonempty Legendre twists of the cyclic family. In particular a bound on each twist's
Riesz remainder yields a total bound with a factor of three times the size of the cyclic family.
The twist families need not be disjoint. -/
theorem sum_discarded_le_sum_legendreTwists
    [Group G] (f : (ZMod N)ˣ →* G) (hf : Function.Surjective f) (ψ α β : G →* ℂˣ)
    (hqN : q ∣ N) (hdN : d ∣ N)
    (hα : MulChar.ofUnitHom (α.comp f) =
      changeLevel hqN ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)))
    (hβ : MulChar.ofUnitHom (β.comp f) =
      changeLevel hdN ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)))
    (D : Finset (G →* ℂˣ)) (R : PrimitiveDirichletCharacter → ℝ≥0)
    (hD : ∀ χ ∈ D, ψ.ker ⊓ α.ker ⊓ β.ker ≤ χ.ker ∧
      PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f)) ∉
        (PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily) :
    ∑ χ ∈ D, R (PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))) ≤
      ∑ κ ∈ (PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily,
        (R (κ.legendreTwist (Fact.out : q.Prime)) + R (κ.legendreTwist (Fact.out : d.Prime)) +
          R ((κ.legendreTwist (Fact.out : q.Prime)).legendreTwist (Fact.out : d.Prime))) := by
  classical
  let F (ξ : G →* ℂˣ) := PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ξ.comp f))
  let S := (F ψ).cyclicFamily
  let tq := fun κ : PrimitiveDirichletCharacter ↦ κ.legendreTwist (Fact.out : q.Prime)
  let td := fun κ : PrimitiveDirichletCharacter ↦ κ.legendreTwist (Fact.out : d.Prime)
  let Tq := S.image tq
  let Td := S.image td
  let Tqd := S.image (td ∘ tq)
  have hsub : D.image F ⊆ Tq ∪ Td ∪ Tqd := by
    intro η hη
    obtain ⟨χ, hχ, rfl⟩ := mem_image.mp hη
    obtain ⟨hker, hnot⟩ := hD χ hχ
    have hpull : (ψ.comp f).ker ⊓ (α.comp f).ker ⊓ (β.comp f).ker ≤ (χ.comp f).ker :=
      fun _ hu ↦ hker hu
    obtain ⟨κ, hκ, h | h | h⟩ :=
      f.exists_mem_cyclicFamily_of_ofUnitHom_comp_eq_legendreTwist ψ α β χ hqN hdN hα hβ hpull hnot
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨κ, hκ, h.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨κ, hκ, h.symm⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨κ, hκ, h.symm⟩)
  have hFinj : Function.Injective F := PrimitiveDirichletCharacter.of_injective.comp
    (MulChar.ofUnitHom_comp_injective hf)
  have hqinj : Function.Injective tq := PrimitiveDirichletCharacter.legendreTwist_injective _
  have hdinj : Function.Injective td := PrimitiveDirichletCharacter.legendreTwist_injective _
  calc
    _ = ∑ η ∈ D.image F, R η := (sum_image hFinj.injOn).symm
    _ ≤ ∑ η ∈ Tq ∪ Td ∪ Tqd, R η := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le
    _ ≤ (∑ η ∈ Tq, R η) + (∑ η ∈ Td, R η) + ∑ η ∈ Tqd, R η := by
      refine (sum_union_le fun _ _ ↦ zero_le).trans (add_le_add ?_ le_rfl)
      exact sum_union_le fun _ _ ↦ zero_le
    _ = _ := by
      simp only [S, F, Tq, Td, Tqd, sum_image hqinj.injOn, sum_image hdinj.injOn,
        sum_image (hdinj.comp hqinj).injOn, sum_add_distrib, Function.comp_apply, tq, td]

/-- If each of the two prime searches gives the individual remainder bound `B` at `x`, then
all discarded terms together cost at most `3 * #S * B`, where `S` is the kept cyclic family.
Only the Riesz estimates are needed for this sum; no logarithmic-derivative bound is required. -/
theorem sum_norm_rieszRemainder_discarded_le
    [Group G] (f : (ZMod N)ˣ →* G) (hf : Function.Surjective f) (ψ α β : G →* ℂˣ)
    (hqN : q ∣ N) (hdN : d ∣ N)
    (hα : MulChar.ofUnitHom (α.comp f) =
      changeLevel hqN ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)))
    (hβ : MulChar.ofUnitHom (β.comp f) =
      changeLevel hdN ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)))
    (D : Finset (G →* ℂˣ))
    (hD : ∀ χ ∈ D, ψ.ker ⊓ α.ker ⊓ β.ker ≤ χ.ker ∧
      PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f)) ∉
        (PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily)
    {x B : ℝ}
    (hfirst : ∀ κ ∈ (PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily,
      ‖(κ.legendreTwist (Fact.out : q.Prime)).rieszRemainder x‖ ≤ B)
    (hsecond : ∀ κ ∈ (PrimitiveDirichletCharacter.of
        (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily.adjoinLegendreTwists (Fact.out : q.Prime),
      ‖(κ.legendreTwist (Fact.out : d.Prime)).rieszRemainder x‖ ≤ B) :
    ∑ χ ∈ D, ‖(PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))).rieszRemainder x‖ ≤
      3 * ((PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily.card : ℝ) *
        B := by
  let S := (PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily
  let R (κ : PrimitiveDirichletCharacter) := ‖κ.rieszRemainder x‖₊
  have hsum := f.sum_discarded_le_sum_legendreTwists hf ψ α β hqN hdN hα hβ D R hD
  have hle := NNReal.coe_le_coe.mpr hsum
  simp only [NNReal.coe_sum, NNReal.coe_add, R, coe_nnNorm] at hle
  refine hle.trans ?_
  have hboth := (forall_mem_adjoinLegendreTwists_iff (Fact.out : q.Prime)
    (Fact.out : d.Prime) (fun κ ↦ ‖κ.rieszRemainder x‖ ≤ B)).mp hsecond
  calc
    _ ≤ ∑ _κ ∈ S, (B + B + B) := sum_le_sum fun κ hκ ↦
      add_le_add (add_le_add (hfirst κ hκ) (hboth κ hκ).1) (hboth κ hκ).2
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

end MonoidHom
