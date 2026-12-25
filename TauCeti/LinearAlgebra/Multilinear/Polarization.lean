/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Perm
import TauCeti.Algebra.Group.Basic
import TauCeti.Data.Finset.Basic
import TauCeti.Logic.Equiv.BitFlip

/-!
# Polarization for multilinear maps

The diagonal values of a multilinear map of `ι` arguments already determine its symmetrizations.
This file proves the classical polarization identity, an inclusion-exclusion over the subsets of
`ι`: for a multilinear map `f` of `ι` arguments and a family `m` of arguments,
`∑_{S ⊆ ι} (-1)^{#S} f (∑_{i ∉ S} m i, …, ∑_{i ∉ S} m i) = ∑_{σ} f (m (σ ·))`.
Only the diagonal values of `f` appear on the left, and the right side is the full symmetrization
of `f` at `m`.

Expanding each argument by multilinearity turns the left side into a sum over all functions
`g : ι → ι`, weighted by `∑_{S ⊆ (range g)ᶜ} (-1)^{#S}`, which vanishes unless `g` is onto; the
surviving terms are the permutations. Nothing is inverted along the way, so the identity holds
over an arbitrary ring, commutative or not. This combinatorial step is recorded on its own
(`TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl`), since it applies equally to a function of
`ι` arguments in a commutative additive monoid that is only additive in each argument, where no
ring acts: such a function is multilinear over `ℕ`, and the expansion still holds. For a symmetric
such function the identity reads `(#ι)! • ρ h = ∑_{I ⊆ ι} (-1)^(#ι + #I) • ρ (∑_{i ∈ I} h i, …)`,
the form in which mixed volumes are polarized.

Over an arbitrary ring there is also a form with signs. For a sign vector `δ : ι → Bool` write
`ε true = 1` and `ε false = -1`. The sum over all `δ` of `(-1) ^ #{k | δ k = false}` times the
value of `f` on the constant family `∑ j, ε (δ j) • m j` is `2 ^ #ι` times the full symmetrization
of `f` at `m`, and fixing one sign at `1` gives `2 ^ (#ι - 1)` times it. Expanding by
multilinearity over the integers gives each `φ : ι → ι` the integer weight
`∏ i, ε (δ i) * ε (δ (φ i))`, which is one for a permutation. If `φ` misses an index `j`,
reversing the sign at `j` negates the weight. When `j` is the fixed index, reverse all the other
signs instead. This has the same effect, since each factor involves two signs, and
it changes the sign at `φ j ≠ j`. So the sign vectors form disjoint pairs whose weights cancel,
and nothing is divided by two. For nonempty `ι` the two halves of the full sum are equal by
reversing all signs.

The instance of the identity over the subsets of `ι` for the tensor power `⨂[R] (_ : ι), M`, with
`R` a commutative ring, is recorded here too: there the diagonal values are the pure powers
`⨂ₜ i, x`, the tensors with the same vector in every slot.

## Main results

* `MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl`: the polarization identity for a
  multilinear map.
* `MultilinearMap.eq_zero_of_apply_const_eq_zero`: a symmetric multilinear map into a
  torsion-free group that vanishes on the diagonal is zero.
* `MultilinearMap.sum_filter_neg_one_pow_card_smul_apply_sum_ite_smul`: signed polarization over
  any ring, with the sign at one index fixed at `1`.
* `MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_ite_smul`: signed polarization over any
  ring, with all signs.
* `PiTensorProduct.sum_neg_one_pow_card_smul_tprod_sum_compl`: the tensor-power instance of
  `MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl`, writing the full symmetrization of a
  pure tensor as an alternating sum of pure powers.
* `TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl`: the signed sum of a function `F` over
  the maps into the complements `Sᶜ` of the subsets `S ⊆ ι` reduces to its sum over the
  permutations of `ι`.
* `TauCeti.factorial_nsmul_eq_sum_neg_one_pow_zsmul`: polarization for a function of `ι`
  arguments in a commutative additive monoid, additive in each argument and symmetric at `h`.
* `TauCeti.map_add_add_sub_map_add_of_map_add`: the explicit three-variable polarization identity
  for an unbundled map `V → V → V → W` additive in each argument, requiring only `[Add V]` and
  `[AddCommGroup W]`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Appendix B.1, for the
  polarization argument.
* U. Chabaud, A. Deshpande and S. Mehraban, *Quantum-inspired permanent identities*,
  arXiv:2208.00327v3, §5.1, equations (33)–(34), p. 9, for the signed form in the case of the
  permanent, divided by the number of sign vectors.
-/

public section

open scoped Finset TensorProduct

universe u v w z

namespace TauCeti

/-- **Three-variable polarization.** For a map `F : V → V → V → W` into an additive commutative
group that is additive in each argument, the alternating combination of its diagonal values on
subsums of `u₁, u₂, u₃` equals the sum of `F` over all six permutations of `(u₁, u₂, u₃)`. -/
theorem map_add_add_sub_map_add_of_map_add {V W : Type*} [Add V] [AddCommGroup W]
    (F : V → V → V → W)
    (h₁ : ∀ a₁ a₂ b c, F (a₁ + a₂) b c = F a₁ b c + F a₂ b c)
    (h₂ : ∀ a b₁ b₂ c, F a (b₁ + b₂) c = F a b₁ c + F a b₂ c)
    (h₃ : ∀ a b c₁ c₂, F a b (c₁ + c₂) = F a b c₁ + F a b c₂) (u₁ u₂ u₃ : V) :
    F (u₁ + u₂ + u₃) (u₁ + u₂ + u₃) (u₁ + u₂ + u₃) -
      F (u₁ + u₂) (u₁ + u₂) (u₁ + u₂) - F (u₁ + u₃) (u₁ + u₃) (u₁ + u₃) -
      F (u₂ + u₃) (u₂ + u₃) (u₂ + u₃) + F u₁ u₁ u₁ + F u₂ u₂ u₂ + F u₃ u₃ u₃ =
      F u₁ u₂ u₃ + F u₁ u₃ u₂ + F u₂ u₁ u₃ + F u₂ u₃ u₁ + F u₃ u₁ u₂ + F u₃ u₂ u₁ := by
  simp only [h₁, h₂, h₃]
  abel

variable {ι : Type w} [DecidableEq ι]

/-- The functions into a fixed finset, as a filter on all functions. -/
private theorem piFinset_const [Fintype ι] (T : Finset ι) :
    (Fintype.piFinset fun _ : ι => T) =
      {g ∈ (Finset.univ : Finset (ι → ι)) | Finset.image g Finset.univ ⊆ T} := by
  ext g
  simp [Fintype.mem_piFinset, Finset.image_subset_iff]

/-- The subsets whose complement contains a fixed finset are the subsets of its complement. -/
private theorem filter_subset_compl [Fintype ι] (A : Finset ι) :
    {S ∈ (Finset.univ : Finset (Finset ι)) | A ⊆ Sᶜ} = Aᶜ.powerset := by
  ext S
  simp [Finset.mem_powerset, Finset.subset_compl_comm]

/-- **The combinatorial core of polarization.** Summing a function `F` of the maps `g : ι → ι`
over the maps into `Sᶜ`, with the sign `(-1)^{#S}`, and then over all `S ⊆ ι`, leaves exactly
the sum of `F` over the permutations of `ι`: a map `g` is counted with the weight
`∑_{S ⊆ (range g)ᶜ} (-1)^{#S}`, which is `1` if `g` is onto and `0` otherwise. -/
theorem sum_neg_one_pow_card_smul_sum_piFinset_compl {R N : Type*} [Ring R] [AddCommMonoid N]
    [Module R N] [Fintype ι] (F : (ι → ι) → N) :
    ∑ S : Finset ι, (-1 : R) ^ #S • ∑ g ∈ Fintype.piFinset (fun _ : ι => Sᶜ), F g =
      ∑ σ : Equiv.Perm ι, F σ := by
  classical
  have expand : ∀ S : Finset ι,
      (-1 : R) ^ #S • ∑ g ∈ Fintype.piFinset (fun _ : ι => Sᶜ), F g =
        ∑ g : ι → ι, if Finset.image g Finset.univ ⊆ Sᶜ then (-1 : R) ^ #S • F g else 0 := by
    intro S
    rw [Finset.smul_sum, piFinset_const, Finset.sum_filter]
  have collapse : ∀ g : ι → ι, (∑ S : Finset ι, if Finset.image g Finset.univ ⊆ Sᶜ then
      (-1 : R) ^ #S • F g else 0) = (if Function.Bijective g then (1 : R) else 0) • F g := by
    intro g
    have hiff : (Finset.image g Finset.univ)ᶜ = ∅ ↔ Function.Bijective g := by
      rw [Finset.compl_eq_empty_iff]
      refine Iff.trans ?_ (Finite.surjective_iff_bijective (f := g))
      simp [Finset.eq_univ_iff_forall, Finset.mem_image, Function.Surjective]
    rw [← Finset.sum_filter, filter_subset_compl, ← Finset.sum_smul,
      Finset.sum_powerset_neg_one_pow_card_of_ring]
    exact congrArg (fun r : R => r • F g) (if_congr hiff rfl rfl)
  have unweight : ∀ g : ι → ι, (if Function.Bijective g then (1 : R) else 0) • F g =
      if Function.Bijective g then F g else 0 := by
    intro g
    split <;> simp
  rw [Finset.sum_congr rfl fun S _ => expand S, Finset.sum_comm,
    Finset.sum_congr rfl fun g _ => (collapse g).trans (unweight g),
    Fintype.sum_eq_sum_perm _ fun g hg => ite_eq_right hg]
  exact Finset.sum_congr rfl fun σ _ => ite_eq_left σ.bijective

/-- **Polarization for maps additive in each argument.** Let `ρ` be a function of `ι` arguments in
a commutative additive monoid `K`, with values in an additive commutative group, that is additive
in each argument. If `ρ` is invariant under the permutations of the family `h`, then
`(#ι)! • ρ h` is the alternating sum over the subsets `I ⊆ ι` of the diagonal values of `ρ` at
the partial sums `∑_{i ∈ I} h i`, the empty sum included. Since `K` is only a monoid, `ρ` is
multilinear over `ℕ` rather than over a ring. -/
theorem factorial_nsmul_eq_sum_neg_one_pow_zsmul [Fintype ι] {K N : Type*} [AddCommMonoid K]
    [AddCommGroup N] (ρ : (ι → K) → N)
    (hadd : ∀ (h : ι → K) (j : ι) (f g : K),
      ρ (Function.update h j (f + g)) = ρ (Function.update h j f) + ρ (Function.update h j g))
    (h : ι → K) (hsymm : ∀ σ : Equiv.Perm ι, ρ (h ∘ σ) = ρ h) :
    (Fintype.card ι).factorial • ρ h =
      ∑ I : Finset ι, (-1 : ℤ) ^ (Fintype.card ι + #I) • ρ (fun _ => ∑ i ∈ I, h i) := by
  -- `ρ` is additive in each argument, hence `ℕ`-multilinear.
  have hsmul : ∀ (h : ι → K) (j : ι) (c : ℕ) (x : K),
      ρ (Function.update h j (c • x)) = c • ρ (Function.update h j x) := by
    intro h j c x
    induction c with
    | zero => simpa using hadd h j 0 0
    | succ c ih => rw [succ_nsmul, hadd, ih, succ_nsmul]
  -- The structure fields bind their own `DecidableEq ι` instance; `convert` only identifies it
  -- with the section instance used in `hadd` and `hsmul`.
  let F : MultilinearMap (RingHom.id ℕ) (fun _ : ι => K) N :=
    { toFun := ρ
      map_update_add' := fun h j f g => by convert hadd h j f g
      map_update_smul' := fun h j c x => by convert hsmul h j c x }
  have hF : ∀ x, F x = ρ x := fun _ => rfl
  have hsign : ∀ S : Finset ι, (-1 : ℤ) ^ (Fintype.card ι + #Sᶜ) = (-1) ^ #S := fun S => by
    have hS := S.card_le_univ
    rw [Finset.card_compl, show Fintype.card ι + (Fintype.card ι - #S) =
      #S + 2 * (Fintype.card ι - #S) by omega, pow_add, pow_mul]
    simp
  calc (Fintype.card ι).factorial • ρ h = ∑ σ : Equiv.Perm ι, ρ (h ∘ σ) := by
        rw [Finset.sum_congr rfl fun σ _ => hsymm σ, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm]
    _ = ∑ S : Finset ι, (-1 : ℤ) ^ #S • ρ (fun _ => ∑ i ∈ Sᶜ, h i) := by
        rw [← sum_neg_one_pow_card_smul_sum_piFinset_compl (R := ℤ) fun g => ρ (h ∘ g)]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← hF, F.map_sum_finset (fun (_ i : ι) => h i) fun _ => Sᶜ]
        simp only [hF, Function.comp_def]
    _ = _ := Fintype.sum_equiv (compl_involutive.toPerm _) _ _ fun S => by simp [hsign]

end TauCeti

namespace MultilinearMap

variable {R : Type u} {M : Type v} {N : Type z} {ι : Type w}
variable [Ring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [Fintype ι] [DecidableEq ι]

/-- **Polarization.** For a multilinear map of `ι` arguments, the alternating sum over the subsets
`S ⊆ ι` of its value on the constant family `∑_{i ∉ S} m i` is the full symmetrization of its value
on `m`. Only the diagonal values of `f` appear on the left, so they already determine every
symmetrization; over a ring in which `(#ι)!` is invertible they therefore determine `f` on all
symmetric arguments. -/
theorem sum_neg_one_pow_card_smul_apply_sum_compl
    (f : MultilinearMap (RingHom.id R) (fun _ : ι => M) N) (m : ι → M) :
    ∑ S : Finset ι, (-1 : R) ^ #S • f (fun _ => ∑ i ∈ Sᶜ, m i) =
      ∑ σ : Equiv.Perm ι, f fun i => m (σ i) := by
  rw [← TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl (R := R) fun g => f fun i => m (g i)]
  exact Finset.sum_congr rfl fun S _ => by
    rw [f.map_sum_finset (fun (_ i : ι) => m i) fun _ => Sᶜ]

omit [Fintype ι] [DecidableEq ι] in
/-- **A symmetric multilinear map vanishing on the diagonal is zero**, when its target has no
additive torsion. By polarization, the full symmetrization `(#ι)! • f m` of a symmetric `f` is an
alternating sum of diagonal values. -/
theorem eq_zero_of_apply_const_eq_zero [Finite ι] [HasUniqueDiv N]
    {f : MultilinearMap (RingHom.id R) (fun _ : ι => M) N}
    (hsymm : ∀ (m : ι → M) (σ : Equiv.Perm ι), f (m ∘ σ) = f m)
    (hdiag : ∀ x : M, f (fun _ => x) = 0) : f = 0 := by
  classical
  have := Fintype.ofFinite ι
  ext m
  have h := f.sum_neg_one_pow_card_smul_apply_sum_compl m
  have hperm : ∑ σ : Equiv.Perm ι, f (fun i => m (σ i)) = ∑ _σ : Equiv.Perm ι, f m :=
    Finset.sum_congr rfl fun σ _ => hsymm m σ
  simp only [hdiag, smul_zero, Finset.sum_const_zero, hperm, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm] at h
  rw [zero_apply, ← nsmul_right_inj (Nat.factorial_ne_zero (Fintype.card ι)), ← h, smul_zero]

end MultilinearMap

/-! ### Signed polarization -/

section Signed

open Finset TauCeti

variable {ι : Type*} [Fintype ι]

namespace TauCeti

section Weight

variable {M : Type*} [CommMonoid M]

-- Pair the sign at each index with the sign at its image under `φ`. In this form reversing
-- every sign leaves each factor unchanged.
private def glynnWeight (M : Type*) [CommMonoid M] [Neg M] (φ : ι → ι) (δ : ι → Bool) : M :=
  ∏ i, if δ i = δ (φ i) then 1 else -1

private theorem glynnWeight_apply [Neg M] (φ : ι → ι) (δ : ι → Bool) :
    glynnWeight M φ δ = ∏ i, if δ i = δ (φ i) then 1 else -1 :=
  (rfl)

private theorem glynnWeight_not [Neg M] (φ : ι → ι) (δ : ι → Bool) :
    glynnWeight M φ (fun i ↦ !δ i) = glynnWeight M φ δ := by
  simp [glynnWeight_apply]

variable [HasDistribNeg M]

private theorem glynnWeight_eq_prod_mul (φ : ι → ι) (δ : ι → Bool) :
    glynnWeight M φ δ =
      ∏ i, (if δ i then 1 else -1) * if δ (φ i) then 1 else -1 := by
  rw [glynnWeight_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  have h := ite_mul_ite_of_mul_self (t := (-1 : M)) (by simp) (¬δ i = true) (¬δ (φ i) = true)
  simpa only [ite_not, xor_iff_not_iff, not_iff_not, ← Bool.eq_iff_iff] using h.symm

private theorem _root_.Equiv.Perm.glynnWeight_perm_eq_one (σ : Equiv.Perm ι) (δ : ι → Bool) :
    glynnWeight M σ δ = 1 := by
  rw [glynnWeight_eq_prod_mul]
  refine σ.prod_mul_eq_one_of_mul_self_eq_one (fun i ↦ if δ i then 1 else -1) fun i ↦ ?_
  split <;> simp

end Weight

variable [DecidableEq ι]

-- Each index except i₀ has two choices. Count them before casting into R.
private theorem _root_.Equiv.Perm.sum_glynnWeight_perm {R : Type*} [CommSemiring R]
    [HasDistribNeg R] (σ : Equiv.Perm ι) (i₀ : ι) :
    ∑ δ : ι → Bool with δ i₀ = true, glynnWeight R σ δ =
      2 ^ (Fintype.card ι - 1) := by
  have hcard := Fintype.card_filter_piFinset_const_eq_of_mem univ i₀ (mem_univ true)
  rw [Fintype.piFinset_univ, card_univ, Fintype.card_bool] at hcard
  simp [σ.glynnWeight_perm_eq_one, hcard]

-- The missed index occurs only as the first member of the pair indexed by j.
private theorem glynnWeight_bitFlip {M : Type*} [CommMonoid M] [HasDistribNeg M]
    {φ : ι → ι} {j : ι} (hj : ∀ i, φ i ≠ j) (δ : ι → Bool) :
    glynnWeight M φ (bitFlip j δ) = -glynnWeight M φ δ := by
  rw [← neg_one_mul, ← Fintype.prod_ite_eq' j (fun _ ↦ (-1 : M))]
  simp only [glynnWeight_eq_prod_mul, bitFlip_apply_of_ne (hj _), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i = j
  · subst i
    rw [bitFlip_apply_self]
    cases δ j <;> simp
  · simp [hi]

section Flip

omit [Fintype ι]

-- If the missed index is the fixed one, follow the single flip by a global reversal.
private def glynnFlip (i₀ j : ι) (δ : ι → Bool) : ι → Bool :=
  if i₀ = j then fun i ↦ !bitFlip j δ i else bitFlip j δ

private theorem glynnFlip_apply (i₀ j : ι) (δ : ι → Bool) (i : ι) :
    glynnFlip i₀ j δ i =
      if i₀ = j then !bitFlip j δ i else bitFlip j δ i := by
  simp only [glynnFlip, ite_apply]

private theorem glynnFlip_fixed (i₀ j : ι) (δ : ι → Bool) :
    glynnFlip i₀ j δ i₀ = δ i₀ := by
  by_cases h : i₀ = j <;> simp [glynnFlip_apply, h]

private theorem glynnFlip_involutive (i₀ j : ι) :
    Function.Involutive (glynnFlip i₀ j) := by
  intro δ
  by_cases h : i₀ = j
  · funext i
    by_cases hi : i = j <;> simp [glynnFlip_apply, h, hi]
  · simp [glynnFlip, h]

-- Even when j is fixed there is another bit to flip, namely the one at φ j.
private theorem _root_.Ne.glynnFlip_ne_self {j k : ι} (hk : k ≠ j) (i₀ : ι) (δ : ι → Bool) :
    glynnFlip i₀ j δ ≠ δ := by
  intro h
  by_cases h₀ : i₀ = j
  · apply Bool.not_ne_self (δ k)
    simpa [glynnFlip_apply, h₀, hk] using congrFun h k
  · apply Bool.not_ne_self (δ j)
    simpa [glynnFlip_apply, h₀] using congrFun h j

end Flip

private theorem glynnWeight_glynnFlip {M : Type*} [CommMonoid M] [HasDistribNeg M]
    {φ : ι → ι} {j : ι} (hj : ∀ i, φ i ≠ j) (i₀ : ι) (δ : ι → Bool) :
    glynnWeight M φ (glynnFlip i₀ j δ) = -glynnWeight M φ δ := by
  rw [glynnFlip]
  split
  · rw [glynnWeight_not, glynnWeight_bitFlip hj]
  · exact glynnWeight_bitFlip hj δ

private theorem _root_.Not.sum_glynnWeight_eq_zero {R : Type*} [CommRing R] {φ : ι → ι}
    (hφ : ¬Function.Bijective φ) (i₀ : ι) :
    ∑ δ : ι → Bool with δ i₀ = true, glynnWeight R φ δ = 0 := by
  -- Find one missed index for this φ. The same involution then pairs all
  -- sign vectors in the filtered sum, including in characteristic two.
  rw [← Finite.surjective_iff_bijective, Function.Surjective] at hφ
  obtain ⟨j, hj⟩ := not_forall.mp hφ
  have hmiss : ∀ i, φ i ≠ j := not_exists.mp hj
  refine sum_involution (fun δ _ ↦ glynnFlip i₀ j δ) ?_ ?_ ?_ ?_
  · intro δ _
    rw [glynnWeight_glynnFlip hmiss, add_neg_cancel]
  · exact fun δ _ _ ↦ (hmiss j).glynnFlip_ne_self i₀ δ
  · intro δ hδ
    simpa only [mem_filter, mem_univ, glynnFlip_fixed] using hδ
  · exact fun δ _ ↦ glynnFlip_involutive i₀ j δ

end TauCeti

namespace MultilinearMap

variable [DecidableEq ι] {R M N : Type*} [Ring R]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

-- For each argument i the expansion chooses one vector m (φ i). Keep the values of f
-- separate from their weight, which depends only on φ and the signs. The weight is an integer,
-- so f is used as a multilinear map over ℤ and the multiplication of R need not commute.
private theorem neg_one_pow_card_smul_apply_sum_ite_smul
    (f : MultilinearMap (RingHom.id R) (fun _ : ι => M) N) (m : ι → M) (δ : ι → Bool) :
    (-1 : R) ^ #{k | δ k = false} • f (fun _ => ∑ j, (if δ j then 1 else -1 : R) • m j) =
      ∑ φ : ι → ι, (glynnWeight ℤ φ δ : R) • f fun i => m (φ i) := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  have hsign (j : ι) :
      (if δ j then 1 else -1 : R) • m j = (if δ j then 1 else -1 : ℤ) • m j := by
    split <;> simp
  have hprod : (-1 : R) ^ #{k | δ k = false} = ((∏ k, if δ k then 1 else -1 : ℤ) : R) := by
    simp [prod_ite]
  simp only [hsign, hprod]
  rw [f.map_sum, smul_sum]
  refine sum_congr rfl fun φ _ ↦ ?_
  have h := (f.restrictScalars ℤ).map_smul_univ (fun i ↦ if δ (φ i) then 1 else -1)
    fun i ↦ m (φ i)
  simp only [coe_restrictScalars, RingHom.id_apply] at h
  rw [h, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, smul_smul, glynnWeight_eq_prod_mul,
    prod_mul_distrib]

/-- **Signed polarization** with a fixed sign. Let `f` be a multilinear map of `ι` arguments over
a ring, commutative or not, `m` a family of arguments and `i₀ : ι`. Write `ε true = 1` and
`ε false = -1`. Summing, over the sign vectors `δ` with `δ i₀ = true`, the sign
`(-1) ^ #{k | δ k = false}` times the value of `f` on the constant family `∑ j, ε (δ j) • m j`
gives `2 ^ (Fintype.card ι - 1)` times the full symmetrization of `f` at `m`. -/
theorem sum_filter_neg_one_pow_card_smul_apply_sum_ite_smul
    (f : MultilinearMap (RingHom.id R) (fun _ : ι => M) N) (m : ι → M) (i₀ : ι) :
    ∑ δ : ι → Bool with δ i₀ = true, (-1 : R) ^ #{k | δ k = false} •
        f (fun _ => ∑ j, (if δ j then 1 else -1 : R) • m j) =
      (2 : R) ^ (Fintype.card ι - 1) • ∑ σ : Equiv.Perm ι, f fun i => m (σ i) := by
  simp only [neg_one_pow_card_smul_apply_sum_ite_smul]
  rw [sum_comm]
  simp only [← sum_smul, ← Int.cast_sum]
  -- Only the bijective choices of arguments contribute.
  rw [Fintype.sum_eq_sum_perm _ fun φ hφ ↦ by
    rw [hφ.sum_glynnWeight_eq_zero, Int.cast_zero, zero_smul], smul_sum]
  simp only [Equiv.Perm.sum_glynnWeight_perm, Int.cast_pow, Int.cast_ofNat]

/-- **Signed polarization** with all signs. Let `f` be a multilinear map of `ι` arguments over a
ring, commutative or not, and `m` a family of arguments. Write `ε true = 1` and `ε false = -1`.
Summing, over all sign vectors `δ`, the sign `(-1) ^ #{k | δ k = false}` times the value of `f` on
the constant family `∑ j, ε (δ j) • m j` gives `2 ^ Fintype.card ι` times the full symmetrization
of `f` at `m`. The index type may be empty. -/
theorem sum_neg_one_pow_card_smul_apply_sum_ite_smul
    (f : MultilinearMap (RingHom.id R) (fun _ : ι => M) N) (m : ι → M) :
    ∑ δ : ι → Bool, (-1 : R) ^ #{k | δ k = false} •
        f (fun _ => ∑ j, (if δ j then 1 else -1 : R) • m j) =
      (2 : R) ^ Fintype.card ι • ∑ σ : Equiv.Perm ι, f fun i => m (σ i) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp [Subsingleton.elim m 0]
  | inr h =>
    obtain ⟨i₀⟩ := h
    have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hhalf := f.sum_filter_neg_one_pow_card_smul_apply_sum_ite_smul m i₀
    simp only [neg_one_pow_card_smul_apply_sum_ite_smul] at hhalf ⊢
    -- Global reversal interchanges the two halves and preserves the weights.
    have hneg : ∑ δ : ι → Bool with ¬δ i₀ = true,
        ∑ φ : ι → ι, (glynnWeight ℤ φ δ : R) • f (fun i => m (φ i)) =
          ∑ δ : ι → Bool with δ i₀ = true,
            ∑ φ : ι → ι, (glynnWeight ℤ φ δ : R) • f fun i => m (φ i) :=
      sum_bijective _ Bool.involutive_not.bijective.comp_left (by simp)
        fun δ _ ↦ by simp only [Function.comp_def, glynnWeight_not]
    rw [← sum_filter_add_sum_filter_not univ (fun δ : ι → Bool ↦ δ i₀ = true), hneg, hhalf,
      ← add_smul, ← two_mul, ← pow_succ', Nat.sub_add_cancel hn]

end MultilinearMap

end Signed

namespace PiTensorProduct

variable {R : Type u} {M : Type v} {ι : Type w}
variable [CommRing R] [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- **Polarization for tensor powers.** The full symmetrization of a pure tensor is an alternating
sum of pure powers `⨂ₜ i, x`. -/
theorem sum_neg_one_pow_card_smul_tprod_sum_compl (m : ι → M) :
    ∑ S : Finset ι, (-1 : R) ^ #S • (⨂ₜ[R] (_ : ι), ∑ i ∈ Sᶜ, m i) =
      ∑ σ : Equiv.Perm ι, ⨂ₜ[R] i, m (σ i) :=
  MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl (tprod R) m

end PiTensorProduct
