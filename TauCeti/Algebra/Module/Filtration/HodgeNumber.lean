/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Int.LeastGreatest
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.Filtration.Finrank
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Module.Submodule.FilteredIntersection
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Data.Fintype.Fin
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Dimension.Intersection
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.Order.Monotone.FiberCard
import TauCeti.Order.WellFounded.Set

/-!
# The Hodge number and the type of a filtration

Let `V` be a finite-dimensional vector space with a decreasing filtration `Fil` indexed by `ℤ`. Its
*Hodge number* is `t_H(V) = ∑ᵢ i dim (Filⁱ / Filⁱ⁺¹)`. The filtration has *type* `w`, for a finite
family `w` of integers with `dim V` members, if `dim Filⁱ` is the number of members of `w` that are
at least `i`; equivalently, `w` lists the jumps of `Fil`, each `i` occurring `dim (Filⁱ / Filⁱ⁺¹)`
times. Then `t_H(V) = ∑ⱼ wⱼ`.

The main result bounds the Hodge number of the filtration induced on a subspace `U` of dimension
`r`. If the type is listed in decreasing order, `w₀ ≥ ⋯ ≥ wₙ₋₁`, then `t_H(U)` is at least the sum
`wₙ₋ᵣ + ⋯ + wₙ₋₁` of the `r` smallest jumps. Equality holds if `U` is in general position to the
filtration, that is, if some complement of `U` is comparable with every `Filⁱ`.

## Main definitions

* `TauCeti.hodgeNumber Fil`: the Hodge number of a filtration.
* `TauCeti.HasFiltrationType Fil w`: the filtration `Fil` is of type `w`.

## Main results

* `TauCeti.hodgeNumber_eq_mul_finrank_add_sum`: if `Filᵃ = V` and `Filᵇ = 0`, then
  `t_H(V) = a dim V + ∑_{a < i ≤ b} dim Filⁱ`. A more general formula without these two conditions
  is `TauCeti.hodgeNumber_eq_mul_finrank_add_sum_sub`.
* `TauCeti.hodgeNumber_mono`: the Hodge number is monotone in the filtration.
* `TauCeti.hodgeNumber_comap_subtype_eq`: the Hodge number of the filtration induced on a subspace.
* `TauCeti.hodgeNumber_comap_add_le`: for a filtered map `f`, the Hodge numbers of subspaces `P` and
  `Q` of its source and target add up to at most those of `P ∩ f⁻¹(Q)` and `Q + f(P)`.
* `TauCeti.hodgeNumber_comap_baseChange_add_le`: the same for filtrations of `K ⊗ N` and subspaces
  of `N`, where `N` is a vector space over a subfield of `K`.
* `TauCeti.exists_antitone_hasFiltrationType_iff`: a filtration has a type exactly when it is
  decreasing, exhaustive and separated.
* `TauCeti.HasFiltrationType.eq_top_iff`: a step of a filtration of type `w` is everything exactly
  when its index is at most every member of `w`.
* `TauCeti.HasFiltrationType.eq_bot_iff`: a step of a filtration of type `w` vanishes exactly when
  its index is greater than every member of `w`.
* `TauCeti.HasFiltrationType.hodgeNumber_eq`: the Hodge number of a filtration of type `w` is the
  sum of `w`.
* `TauCeti.HasFiltrationType.finrank_gradedPiece`: the multiplicity of `i` in the type is the
  dimension of `Filⁱ / Filⁱ⁺¹`.
* `TauCeti.HasFiltrationType.eq_of_antitone`: the type listed in decreasing order is unique.
* `Module.Basis.hasFiltrationType_flag`: the members of the flag of a basis can be indexed so as to
  form a filtration of any given type.
* `Module.Basis.hasFiltrationType_span`: the basis vectors of weight at least `i`, for given
  integral weights `w`, span the members of a filtration of type `w`.
* `Module.Basis.hodgeNumber_comap_span_le`: an upper bound for the Hodge number of the filtration
  induced on a subspace by the weights of a basis.
* `TauCeti.hodgeNumber_comap_of_surjective`: the filtration induced along a surjective map has the
  same Hodge number.
* `TauCeti.hodgeNumber_comap_linearEquiv`, `TauCeti.HasFiltrationType.comap_linearEquiv`: the
  Hodge number and the type are invariant under linear equivalences.
* `TauCeti.HasFiltrationType.sum_sub_prefixSum_le_hodgeNumber_comap`,
  `TauCeti.HasFiltrationType.hodgeNumber_comap_eq`: the lower bound for the Hodge number of the
  induced filtration on a subspace, and its value in general position.

## References

* J.-M. Fontaine and M. Rapoport, *Existence de filtrations admissibles sur des isocristaux*,
  Bull. Soc. Math. France 133 (2005), 73–86.
-/

public section

open Finset Module
open scoped TensorProduct

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The **Hodge number** `t_H = ∑ᵢ i dim (Filⁱ / Filⁱ⁺¹)` of a decreasing filtration. The sum is
finite if `V` is finite-dimensional and the filtration is exhaustive and separated. -/
noncomputable def hodgeNumber (Fil : ℤ → Submodule K V) : ℤ :=
  ∑ᶠ i : ℤ, i * finrank K (Fil i ⧸ (Fil (i + 1)).comap (Fil i).subtype)

/-- The defining formula of the Hodge number. -/
theorem hodgeNumber_def (Fil : ℤ → Submodule K V) :
    hodgeNumber Fil = ∑ᶠ i : ℤ, i * finrank K (Fil i ⧸ (Fil (i + 1)).comap (Fil i).subtype) := by
  rw [hodgeNumber]

/-- The filtration induced along a surjective map has the same Hodge number. -/
theorem hodgeNumber_comap_of_surjective {V' : Type*} [AddCommGroup V'] [Module K V']
    {g : V' →ₗ[K] V} (hg : Function.Surjective g) (Fil : ℤ → Submodule K V) :
    hodgeNumber (fun i ↦ (Fil i).comap g) = hodgeNumber Fil := by
  rw [hodgeNumber_def, hodgeNumber_def]
  refine finsum_congr fun i ↦ ?_
  have hbij : Function.Bijective (Submodule.Subquotient.map (p := (Fil i).comap g)
      (q := (Fil (i + 1)).comap g) g le_rfl le_rfl) :=
    ⟨(Submodule.Subquotient.map_injective_iff _ _ _).2 inf_le_right,
      (Submodule.Subquotient.map_surjective_iff _ _ _).2
        ((Submodule.map_comap_eq_of_surjective hg (Fil i)).ge.trans le_sup_left)⟩
  rw [(LinearEquiv.ofBijective _ hbij).finrank_eq]

/-- The Hodge number is invariant under linear equivalences. -/
@[simp]
theorem hodgeNumber_comap_linearEquiv {V' : Type*} [AddCommGroup V'] [Module K V']
    (g : V' ≃ₗ[K] V) (Fil : ℤ → Submodule K V) :
    hodgeNumber (fun i ↦ (Fil i).comap g.toLinearMap) = hodgeNumber Fil :=
  hodgeNumber_comap_of_surjective g.surjective Fil

/-- The filtrations induced on the range of a linear map and along the map itself have the same
Hodge number. -/
theorem hodgeNumber_comap_range_subtype {U : Type*} [AddCommGroup U] [Module K U] (g : U →ₗ[K] V)
    (Fil : ℤ → Submodule K V) :
    hodgeNumber (fun i ↦ (Fil i).comap (LinearMap.range g).subtype) =
      hodgeNumber (fun i ↦ (Fil i).comap g) := by
  rw [← hodgeNumber_comap_of_surjective g.surjective_rangeRestrict]
  simp only [← Submodule.comap_comp, LinearMap.subtype_comp_codRestrict, LinearMap.rangeRestrict]

section

variable [FiniteDimensional K V] {Fil : ℤ → Submodule K V}

/-- **The Hodge number from the dimensions of the members.** If the decreasing filtration is
constant in degrees at most `a` and in degrees at least `b`, where `a ≤ b`, then
`t_H = a dim Filᵃ + ∑_{a < i ≤ b} dim Filⁱ - b dim Filᵇ`. -/
theorem hodgeNumber_eq_mul_finrank_add_sum_sub (hFil : Antitone Fil) {a b : ℤ} (hab : a ≤ b)
    (ha : ∀ i ≤ a, Fil i = Fil a) (hb : ∀ i, b ≤ i → Fil i = Fil b) :
    hodgeNumber Fil = a * finrank K (Fil a) + ∑ i ∈ Ioc a b, (finrank K (Fil i) : ℤ) -
      b * finrank K (Fil b) := by
  have hgr (i : ℤ) : (finrank K (Fil i ⧸ (Fil (i + 1)).comap (Fil i).subtype) : ℤ) =
      finrank K (Fil i) - finrank K (Fil (i + 1)) := by
    rw [← finrank_gradedPiece_add_finrank hFil i]
    simp
  simp_rw [hodgeNumber_def, hgr]
  rw [finsum_eq_sum_of_support_subset (s := Ico a b)]
  · have key := sum_Ico_zsmul_sub_add_one (fun i ↦ (finrank K (Fil i) : ℤ)) hab
    simp only [smul_eq_mul] at key
    rw [key]
  · intro i hi
    simp only [Function.mem_support] at hi
    rw [coe_Ico, Set.mem_Ico]
    refine ⟨not_lt.1 fun h ↦ hi ?_, not_le.1 fun h ↦ hi ?_⟩
    · rw [ha i h.le, ha _ (Int.add_one_le_of_lt h), sub_self, mul_zero]
    · rw [hb i h, hb _ (h.trans (Int.le_add_one le_rfl)), sub_self, mul_zero]

/-- If `Filᵃ = V` and `Filᵇ = 0`, then `t_H = a dim V + ∑_{a < i ≤ b} dim Filⁱ`. -/
theorem hodgeNumber_eq_mul_finrank_add_sum (hFil : Antitone Fil) {a b : ℤ} (ha : Fil a = ⊤)
    (hb : Fil b = ⊥) :
    hodgeNumber Fil = a * finrank K V + ∑ i ∈ Ioc a b, (finrank K (Fil i) : ℤ) := by
  have ha' (i) (hi : i ≤ a) : Fil i = ⊤ := top_le_iff.1 (ha.ge.trans (hFil hi))
  have hb' (i) (hi : b ≤ i) : Fil i = ⊥ := le_bot_iff.1 ((hFil hi).trans hb.le)
  rcases le_total b a with hba | hab
  · -- then `V = 0`
    have : Subsingleton V := (Submodule.subsingleton_iff K).1
      (subsingleton_of_bot_eq_top ((hb' a hba).symm.trans ha))
    simp [hodgeNumber_def, finrank_zero_of_subsingleton]
  rw [hodgeNumber_eq_mul_finrank_add_sum_sub hFil hab (fun i hi ↦ by rw [ha' i hi, ha])
    fun i hi ↦ by rw [hb' i hi, hb], ha, hb, finrank_top, finrank_bot]
  simp

/-- **The Hodge number is monotone.** Let `Fil` and `Fil'` be decreasing filtrations such that some
member of `Fil` is `V` and some member of `Fil'` is `0`. If every member of `Fil` lies in the
corresponding member of `Fil'`, then the Hodge number of `Fil` is at most that of `Fil'`. -/
theorem hodgeNumber_mono {Fil' : ℤ → Submodule K V} (hFil : Antitone Fil) (hFil' : Antitone Fil')
    (h : ∀ i, Fil i ≤ Fil' i) (ha : ∃ a, Fil a = ⊤) (hb : ∃ b, Fil' b = ⊥) :
    hodgeNumber Fil ≤ hodgeNumber Fil' := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  rw [hodgeNumber_eq_mul_finrank_add_sum hFil ha (le_bot_iff.1 ((h b).trans hb.le)),
    hodgeNumber_eq_mul_finrank_add_sum hFil' (top_le_iff.1 (ha.ge.trans (h a))) hb]
  gcongr with i
  exact Submodule.finrank_mono (h i)

/-- The Hodge number of the filtration induced on a subspace `W`, from the dimensions of the
intersections of `W` with the members. -/
theorem hodgeNumber_comap_subtype_eq (hFil : Antitone Fil) {a b : ℤ} (hab : a ≤ b)
    (ha : ∀ i ≤ a, Fil i = Fil a) (hb : ∀ i, b ≤ i → Fil i = Fil b) (W : Submodule K V) :
    hodgeNumber (fun i ↦ (Fil i).comap W.subtype) = a * finrank K ↥(W ⊓ Fil a) +
      ∑ i ∈ Ioc a b, (finrank K ↥(W ⊓ Fil i) : ℤ) - b * finrank K ↥(W ⊓ Fil b) := by
  have h (i) : finrank K ((Fil i).comap W.subtype) = finrank K ↥(W ⊓ Fil i) := by
    rw [Submodule.finrank_comap_subtype, inf_comm]
  rw [hodgeNumber_eq_mul_finrank_add_sum_sub (fun _ _ h ↦ Submodule.comap_mono (hFil h)) hab
    (fun i hi ↦ by rw [ha i hi]) (fun i hi ↦ by rw [hb i hi])]
  simp only [h]

/-- **The Hodge numbers of subspaces are supermodular along filtered maps.** Let `f : V → V'` map
`Filⁱ` into `Fil'ⁱ`, where both filtrations are decreasing, `Fil` is exhaustive and `Fil'` is
separated, and let `P` and `Q` be subspaces of `V` and `V'`. The Hodge numbers of the filtrations
induced on `P` and `Q` add up to at most those for `P ∩ f⁻¹(Q)` and `Q + f(P)`. -/
theorem hodgeNumber_comap_add_le {V' : Type*} [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V'] {Fil' : ℤ → Submodule K V'} (hFil : Antitone Fil)
    (hFil' : Antitone Fil') (htop : ∃ a, Fil a = ⊤) (hbot : ∃ b, Fil' b = ⊥) {f : V →ₗ[K] V'}
    (hf : ∀ i, Fil i ≤ (Fil' i).comap f) (P : Submodule K V) (Q : Submodule K V') :
    hodgeNumber (fun i ↦ (Fil i).comap P.subtype) +
        hodgeNumber (fun i ↦ (Fil' i).comap Q.subtype) ≤
      hodgeNumber (fun i ↦ (Fil i).comap (P ⊓ Q.comap f).subtype) +
        hodgeNumber (fun i ↦ (Fil' i).comap (Q ⊔ P.map f).subtype) := by
  obtain ⟨a₀, ha₀⟩ := htop
  obtain ⟨b₀, hb₀⟩ := hbot
  obtain ⟨b₁, hb₁⟩ := Submodule.exists_forall_inf_eq_inf_iInf_of_antitone ⊤ Fil hFil
  obtain ⟨a₁, ha₁⟩ := hFil'.exists_forall_le_eq
  -- common bounds `a ≤ b` for the jumps of the two filtrations
  obtain ⟨a, haa₀, haa₁⟩ : ∃ a, a ≤ a₀ ∧ a ≤ a₁ := ⟨_, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨b, hb₀b, hb₁b, hab⟩ : ∃ b, b₀ ≤ b ∧ b₁ ≤ b ∧ a ≤ b :=
    ⟨max (max b₀ b₁) a, by simp, by simp, by simp⟩
  have htop (i) (hi : i ≤ a) : Fil i = ⊤ := top_le_iff.1 (ha₀.ge.trans (hFil (hi.trans haa₀)))
  have hbot (i) (hi : b ≤ i) : Fil' i = ⊥ := le_bot_iff.1 ((hFil' (hb₀b.trans hi)).trans hb₀.le)
  have ha (i) (hi : i ≤ a) : Fil i = Fil a := by rw [htop i hi, htop a le_rfl]
  have ha' (i) (hi : i ≤ a) : Fil' i = Fil' a := by rw [ha₁ i (hi.trans haa₁), ha₁ a haa₁]
  have hb (i) (hi : b ≤ i) : Fil i = Fil b := by
    simpa using (hb₁ i (hb₁b.trans hi)).trans (hb₁ b hb₁b).symm
  have hb' (i) (hi : b ≤ i) : Fil' i = Fil' b := by rw [hbot i hi, hbot b le_rfl]
  have hdima := Submodule.finrank_inf_add_finrank_inf_eq_inf_comap_add_sup_map (hf a) (P := P)
    (Q := Q) (.inl ((htop a le_rfl).symm ▸ le_top))
  have hdimb := Submodule.finrank_inf_add_finrank_inf_eq_inf_comap_add_sup_map (hf b) (P := P)
    (Q := Q) (.inr ((hbot b le_rfl).symm ▸ bot_le))
  have hsum := sum_le_sum fun i (_ : i ∈ Ioc a b) ↦
    Submodule.finrank_inf_add_finrank_inf_le_inf_comap_add_sup_map (hf i) (P := P) (Q := Q)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  rw [hodgeNumber_comap_subtype_eq hFil hab ha hb, hodgeNumber_comap_subtype_eq hFil hab ha hb,
    hodgeNumber_comap_subtype_eq hFil' hab ha' hb', hodgeNumber_comap_subtype_eq hFil' hab ha' hb']
  zify at hdima hdimb hsum
  linear_combination hsum + a * hdima - b * hdimb

end

/-- Let `L` be a subfield of `K` and `W` an `L`-subspace of `N`. A filtration of `K ⊗ N` induces
filtrations with the same Hodge number on the image of `K ⊗ W` and on `K ⊗ W` itself. -/
theorem hodgeNumber_comap_baseChange_subtype {L K N : Type*} [Field L] [Field K] [Algebra L K]
    [AddCommGroup N] [Module L N] (Fil : ℤ → Submodule K (K ⊗[L] N)) (W : Submodule L N) :
    hodgeNumber (V := ↥(W.baseChange K)) (fun i ↦ (Fil i).comap (W.baseChange K).subtype) =
      hodgeNumber (fun i ↦ (Fil i).comap (W.subtype.baseChange K)) := by
  rw [← hodgeNumber_comap_range_subtype (W.subtype.baseChange K), LinearMap.range_baseChange,
    Submodule.range_subtype]

/-- **Supermodularity for subspaces of a smaller field.** Let `L` be a subfield of `K`, and let
`Fil` and `Fil'` be filtrations of `K ⊗ N` and `K ⊗ N'` as in `TauCeti.hodgeNumber_comap_add_le`,
for the base change of an `L`-linear map `f : N → N'`. Let `P` and `Q` be `L`-subspaces of `N` and
`N'`. The Hodge numbers of the filtrations induced on `K ⊗ P` and `K ⊗ Q` add up to at most those
for `P ∩ f⁻¹(Q)` and `Q + f(P)`. -/
theorem hodgeNumber_comap_baseChange_add_le {L K N N' : Type*} [Field L] [Field K] [Algebra L K]
    [AddCommGroup N] [Module L N] [FiniteDimensional L N] [AddCommGroup N'] [Module L N']
    [FiniteDimensional L N'] {Fil : ℤ → Submodule K (K ⊗[L] N)} {Fil' : ℤ → Submodule K (K ⊗[L] N')}
    (hFil : Antitone Fil) (hFil' : Antitone Fil') (htop : ∃ a, Fil a = ⊤) (hbot : ∃ b, Fil' b = ⊥)
    {f : N →ₗ[L] N'} (hf : ∀ i, Fil i ≤ (Fil' i).comap (f.baseChange K)) (P : Submodule L N)
    (Q : Submodule L N') :
    hodgeNumber (fun i ↦ (Fil i).comap (P.subtype.baseChange K)) +
        hodgeNumber (fun i ↦ (Fil' i).comap (Q.subtype.baseChange K)) ≤
      hodgeNumber (fun i ↦ (Fil i).comap ((P ⊓ Q.comap f).subtype.baseChange K)) +
        hodgeNumber (fun i ↦ (Fil' i).comap ((Q ⊔ P.map f).subtype.baseChange K)) := by
  have key := hodgeNumber_comap_add_le hFil hFil' htop hbot hf (P.baseChange K) (Q.baseChange K)
  rw [← Submodule.baseChange_comap, ← Submodule.baseChange_inf_of_flat, ← Submodule.baseChange_map,
    ← Submodule.baseChange_sup] at key
  simpa only [hodgeNumber_comap_baseChange_subtype] using key

/-- The decreasing filtration `Fil` is of **type** `w`, for a family `w` of integers indexed by a
finite type with `dim V` elements: the dimension of `Filⁱ` is the number of members of `w` that are
at least `i`. So `w` lists the jumps of the filtration with their multiplicities, in any order. -/
structure HasFiltrationType {ι : Type*} [Fintype ι] (Fil : ℤ → Submodule K V) (w : ι → ℤ) :
    Prop where
  /-- The filtration is decreasing. -/
  antitone : Antitone Fil
  /-- The type has `dim V` members. -/
  finrank_eq_card : finrank K V = Fintype.card ι
  /-- `Filⁱ` has as many dimensions as there are members of the type that are at least `i`. -/
  finrank_eq (i : ℤ) : finrank K (Fil i) = #{j | i ≤ w j}

/-- Any prescribed type is realised by members of the flag of a basis. -/
theorem _root_.Module.Basis.hasFiltrationType_flag {n : ℕ} (b : Basis (Fin n) K V)
    (w : Fin n → ℤ) :
    HasFiltrationType (fun i : ℤ ↦ b.flag ⟨#{j | i ≤ w j},
      Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩) w where
  antitone i i' h := b.flag_mono <| Fin.mk_le_mk.2 <|
    card_le_card fun j ↦ by simpa using h.trans
  finrank_eq_card := finrank_eq_card_basis b
  finrank_eq i := by simp [b.finrank_flag]

/-- **The filtration by the weights of a basis.** If the vectors of a basis are given integral
weights `w`, the spans of the basis vectors of weight at least `i` form a filtration of type `w`. -/
theorem _root_.Module.Basis.hasFiltrationType_span {ι : Type*} [Fintype ι] (b : Basis ι K V)
    (w : ι → ℤ) : HasFiltrationType (fun i ↦ Submodule.span K (b '' {j | i ≤ w j})) w where
  antitone _ _ h := Submodule.span_mono (Set.image_mono fun _ ↦ h.trans)
  finrank_eq_card := finrank_eq_card_basis b
  finrank_eq i := by
    rw [b.linearIndependent.finrank_span_image, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

namespace HasFiltrationType

/-- The type of a filtration is invariant under linear equivalences. -/
theorem comap_linearEquiv {ι : Type*} [Fintype ι] {w : ι → ℤ} {Fil : ℤ → Submodule K V}
    (h : HasFiltrationType Fil w) {V' : Type*} [AddCommGroup V'] [Module K V']
    (g : V' ≃ₗ[K] V) : HasFiltrationType (fun i ↦ (Fil i).comap g.toLinearMap) w where
  antitone _ _ hij := Submodule.comap_mono (h.antitone hij)
  finrank_eq_card := g.finrank_eq.trans h.finrank_eq_card
  finrank_eq i := (g.ofSubmodule' (Fil i)).finrank_eq.trans (h.finrank_eq i)

/-- The members of the type of a filtration may be listed in any order. -/
theorem comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → ℤ} {Fil : ℤ → Submodule K V}
    (h : HasFiltrationType Fil w) (ε : κ ≃ ι) : HasFiltrationType Fil (w ∘ ε) where
  antitone := h.antitone
  finrank_eq_card := h.finrank_eq_card.trans (Fintype.card_congr ε).symm
  finrank_eq i := (h.finrank_eq i).trans
    (card_equiv ε fun j ↦ by simp only [mem_filter_univ, Function.comp_apply]).symm

variable [FiniteDimensional K V] {Fil : ℤ → Submodule K V}

section

variable {ι : Type*} [Fintype ι] {w : ι → ℤ}

/-- A filtration is everything up to the smallest member of its type. -/
theorem eq_top (h : HasFiltrationType Fil w) {a : ℤ} (ha : ∀ j, a ≤ w j) : Fil a = ⊤ :=
  Submodule.eq_top_of_finrank_eq <| by
    rw [h.finrank_eq, h.finrank_eq_card, filter_true_of_mem fun j _ ↦ ha j, card_univ]

/-- A step of a filtration is everything exactly when its index is at most every member of the
type. -/
theorem eq_top_iff (h : HasFiltrationType Fil w) {a : ℤ} : Fil a = ⊤ ↔ ∀ j, a ≤ w j := by
  refine ⟨fun ha ↦ ?_, h.eq_top⟩
  have := h.finrank_eq a
  rw [ha, finrank_top, h.finrank_eq_card, eq_comm, ← card_univ, card_filter_eq_iff] at this
  simpa using this

/-- A filtration vanishes beyond the largest member of its type. -/
theorem eq_bot (h : HasFiltrationType Fil w) {b : ℤ} (hb : ∀ j, w j < b) : Fil b = ⊥ :=
  Submodule.finrank_eq_zero.1 <| by
    rw [h.finrank_eq, filter_false_of_mem fun j _ ↦ (hb j).not_ge, card_empty]

/-- A step of a filtration vanishes exactly when its index is greater than every member of the
type. -/
theorem eq_bot_iff (h : HasFiltrationType Fil w) {b : ℤ} : Fil b = ⊥ ↔ ∀ j, w j < b := by
  rw [← Submodule.finrank_eq_zero, h.finrank_eq, card_eq_zero, filter_eq_empty_iff]
  simp

/-- A filtration with a type is exhaustive. -/
theorem iSup_eq_top (h : HasFiltrationType Fil w) : ⨆ i, Fil i = ⊤ := by
  obtain ⟨a, ha⟩ := (Set.finite_range w).bddBelow
  exact top_le_iff.1 ((h.eq_top fun j ↦ ha ⟨j, rfl⟩).ge.trans (le_iSup Fil a))

/-- A filtration with a type is separated. -/
theorem iInf_eq_bot (h : HasFiltrationType Fil w) : ⨅ i, Fil i = ⊥ := by
  obtain ⟨b, hb⟩ := (Set.finite_range w).bddAbove
  exact le_bot_iff.1 ((iInf_le Fil (b + 1)).trans
    (h.eq_bot fun j ↦ Int.lt_add_one_of_le (hb ⟨j, rfl⟩)).le)

/-- The multiplicity of `i` in the type of a filtration is the dimension of `Filⁱ / Filⁱ⁺¹`. -/
theorem finrank_gradedPiece (h : HasFiltrationType Fil w) (i : ℤ) :
    finrank K (Fil i ⧸ (Fil (i + 1)).comap (Fil i).subtype) = #{j | w j = i} := by
  have h₁ := finrank_gradedPiece_add_finrank h.antitone i
  have h₂ := card_filter_add_card_filter_not (s := {j | i ≤ w j}) (fun j ↦ w j = i)
  rw [filter_filter, filter_filter, filter_congr fun j _ ↦ (show i ≤ w j ∧ w j = i ↔ w j = i by
    omega), filter_congr fun j _ ↦ (show i ≤ w j ∧ ¬w j = i ↔ i + 1 ≤ w j by omega)] at h₂
  rw [h.finrank_eq, h.finrank_eq] at h₁
  omega

omit [FiniteDimensional K V] in
/-- **Uniqueness of the type.** Two types of a filtration that are listed in decreasing order are
equal. -/
theorem eq_of_antitone [LinearOrder ι] {w' : ι → ℤ} (h : HasFiltrationType Fil w)
    (h' : HasFiltrationType Fil w') (hw : Antitone w) (hw' : Antitone w') : w = w' := by
  cases isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  have : FiniteDimensional K V := .of_finrank_pos (h.finrank_eq_card ▸ Fintype.card_pos)
  exact hw.eq_of_card_filter_eq hw' fun i ↦ by
    rw [← h.finrank_gradedPiece, ← h'.finrank_gradedPiece]

/-- The Hodge number of a filtration of type `w` is the sum of `w`. -/
theorem hodgeNumber_eq (h : HasFiltrationType Fil w) : hodgeNumber Fil = ∑ j, w j := by
  obtain ⟨a, ha⟩ := (Set.finite_range w).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range w).bddAbove
  replace ha (j) : a ≤ w j := ha ⟨j, rfl⟩
  replace hb (j) : w j ≤ b := hb ⟨j, rfl⟩
  rw [hodgeNumber_eq_mul_finrank_add_sum h.antitone (h.eq_top ha)
    (h.eq_bot fun j ↦ Int.lt_add_one_of_le (hb j))]
  simp_rw [h.finrank_eq]
  rw [sum_Ioc_card_filter_le univ (fun j _ ↦ ha j) fun j _ ↦ (hb j).trans (by omega),
    sum_sub_distrib, h.finrank_eq_card]
  simp [mul_comm]

end

omit [FiniteDimensional K V] in
/-- **Upper bound for the Hodge number of an induced filtration.** Let `V` be filtered by the
weights `w` of a basis `e`, let `U` be finite-dimensional and let `f : U → V` be linear. If the
coordinates of `x` in some basis of `U` are the `e`-coordinates of `f x` at the indices `g j`, then
the Hodge number of the filtration induced on `U` is at most the sum of the weights `w (g j)`. -/
theorem _root_.Module.Basis.hodgeNumber_comap_span_le {ι κ U : Type*} [Fintype κ]
    [AddCommGroup U] [Module K U] {f : U →ₗ[K] V} {g : κ → ι} (e : Basis ι K V) (b : Basis κ K U)
    (hb : ∀ x j, b.repr x j = e.repr (f x) (g j)) (w : ι → ℤ) :
    hodgeNumber (fun i ↦ (Submodule.span K (e '' {j | i ≤ w j})).comap f) ≤ ∑ j, w (g j) := by
  have := Module.Finite.of_basis b
  have hT := b.hasFiltrationType_span fun j ↦ w (g j)
  rw [← hT.hodgeNumber_eq]
  refine hodgeNumber_mono (fun i i' h ↦ Submodule.comap_mono <| Submodule.span_mono <|
    Set.image_mono fun _ ↦ h.trans) hT.antitone (fun i x hx ↦ ?_) ?_ ?_
  · rw [Submodule.mem_comap, Basis.mem_span_image] at hx
    refine (Basis.mem_span_image _).2 fun j hj ↦ hx ?_
    rwa [SetLike.mem_coe, Finsupp.mem_support_iff, ← hb, ← Finsupp.mem_support_iff]
  · -- The images of the basis vectors of `U` involve only finitely many members of `e`.
    obtain ⟨a, ha⟩ := ((Set.finite_iUnion fun j ↦
      (e.repr (f (b j))).support.finite_toSet).image w).bddBelow
    refine ⟨a, top_le_iff.1 ?_⟩
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact e.mem_span_image.2 fun i hi ↦ ha ⟨i, Set.mem_iUnion.2 ⟨j, hi⟩, rfl⟩
  · obtain ⟨c, hc⟩ := (Set.finite_range fun j ↦ w (g j)).bddAbove
    exact ⟨c + 1, hT.eq_bot fun j ↦ Int.lt_add_one_of_le (hc ⟨j, rfl⟩)⟩

section Comap

variable {U : Type*} [AddCommGroup U] [Module K U] {n : ℕ} {w : Fin n → ℤ} {f : U →ₗ[K] V}

/-- The Hodge number of an induced filtration minus the sum of the smallest jumps, as a sum of
dimensions. -/
private theorem exists_hodgeNumber_comap_sub_eq (h : HasFiltrationType Fil w) (hw : Antitone w)
    (hf : Function.Injective f) :
    ∃ s : Finset ℤ, hodgeNumber (fun i ↦ (Fil i).comap f) -
        (∑ j, w j - prefixSum (n - finrank K U) w) =
      ∑ i ∈ s, ((finrank K ((Fil i).comap f) : ℤ) -
        (finrank K (Fil i) - (n - finrank K U) : ℕ)) := by
  have := Module.Finite.of_injective f hf
  have hU : finrank K U ≤ n := by
    simpa [h.finrank_eq_card] using LinearMap.finrank_le_finrank_of_injective hf
  obtain ⟨a, ha⟩ := (Set.finite_range w).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range w).bddAbove
  replace ha (j) : a ≤ w j := ha ⟨j, rfl⟩
  replace hb (j) : w j ≤ b := hb ⟨j, rfl⟩
  refine ⟨Ioc a (b + 1), ?_⟩
  -- The sum of the smallest jumps, by layer-cake counting.
  let S : Finset (Fin n) := {j | n - finrank K U ≤ j.val}
  have hS : #S = finrank K U := by rw [Fin.card_filter_le_val, Nat.sub_sub_self hU]
  have hsum : ∑ j, w j - prefixSum (n - finrank K U) w = ∑ j ∈ S, w j :=
    (prefixSum_comp_rev_eq_sum_sub _ w).symm.trans (prefixSum_comp_rev hU w)
  have hcake := sum_Ioc_card_filter_le S (w := w) (a := a) (b := b + 1) (fun j _ ↦ ha j)
    fun j _ ↦ (hb j).trans (by omega)
  have hcard (i : ℤ) : #{j ∈ S | i ≤ w j} = finrank K (Fil i) - (n - finrank K U) := by
    rw [h.finrank_eq, ← Fin.card_filter_le_val_and_eq_sub fun j j' hj hi ↦ hi.trans (hw hj),
      filter_filter]
  simp_rw [hcard, sum_sub_distrib, sum_const, hS, nsmul_eq_mul] at hcake
  rw [hodgeNumber_eq_mul_finrank_add_sum (fun i j hij ↦ Submodule.comap_mono (h.antitone hij))
      (a := a) (b := b + 1) (by rw [h.eq_top ha, Submodule.comap_top])
      (by rw [h.eq_bot fun j ↦ Int.lt_add_one_of_le (hb j), Submodule.comap_bot,
        LinearMap.ker_eq_bot.2 hf]), hsum, sum_sub_distrib, hcake]
  ring

/-- **Lower bound for the Hodge number of a subspace.** Let `V` have a filtration of type
`w₀ ≥ ⋯ ≥ wₙ₋₁` and let `U` be a subspace of dimension `r`. The Hodge number of the filtration
induced on `U` is at least the sum `wₙ₋ᵣ + ⋯ + wₙ₋₁` of the `r` smallest jumps. -/
theorem sum_sub_prefixSum_le_hodgeNumber_comap (h : HasFiltrationType Fil w) (hw : Antitone w)
    (hf : Function.Injective f) :
    ∑ j, w j - prefixSum (n - finrank K U) w ≤ hodgeNumber fun i ↦ (Fil i).comap f := by
  have := Module.Finite.of_injective f hf
  obtain ⟨s, hs⟩ := h.exists_hodgeNumber_comap_sub_eq hw hf
  rw [← sub_nonneg, hs]
  refine sum_nonneg fun i _ ↦ sub_nonneg.2 (Nat.cast_le.2 ?_)
  have := Submodule.finrank_add_finrank_le_finrank_comap_add_finrank f (Fil i)
  rw [h.finrank_eq_card, Fintype.card_fin] at this
  omega

/-- **The Hodge number of a subspace in general position.** Let `V` have a filtration of type
`w₀ ≥ ⋯ ≥ wₙ₋₁` and let `U` be a subspace of dimension `r` with a complement `F` that is comparable
with every member of the filtration. Then the Hodge number of the filtration induced on `U` is the
sum `wₙ₋ᵣ + ⋯ + wₙ₋₁` of the `r` smallest jumps. -/
theorem hodgeNumber_comap_eq (h : HasFiltrationType Fil w) (hw : Antitone w)
    (hf : Function.Injective f) {F : Submodule K V} (hF : IsCompl F (LinearMap.range f))
    (hcomp : ∀ i, Fil i ≤ F ∨ F ≤ Fil i) :
    hodgeNumber (fun i ↦ (Fil i).comap f) = ∑ j, w j - prefixSum (n - finrank K U) w := by
  obtain ⟨s, hs⟩ := h.exists_hodgeNumber_comap_sub_eq hw hf
  rw [← sub_eq_zero, hs]
  refine sum_eq_zero fun i _ ↦ sub_eq_zero.2 (Nat.cast_inj.2 ?_)
  have hr : finrank K (LinearMap.range f) = finrank K U := LinearMap.finrank_range_of_inj hf
  have hFr := Submodule.finrank_add_eq_of_isCompl hF
  rw [h.finrank_eq_card, Fintype.card_fin, hr] at hFr
  have hinf : finrank K ((Fil i).comap f) =
      finrank K (Fil i ⊓ LinearMap.range f : Submodule K V) := by
    have := Module.Finite.of_injective f hf
    rw [LinearMap.finrank_comap, LinearMap.ker_eq_bot.2 hf, finrank_bot, add_zero, inf_comm]
  rw [hinf]
  rcases hcomp i with hi | hi
  · rw [(hF.disjoint.mono_left hi).eq_bot, finrank_bot]
    have := Submodule.finrank_mono hi
    omega
  · have := Submodule.finrank_sup_add_finrank_inf_eq (Fil i) (LinearMap.range f)
    rw [_root_.eq_top_iff.2 (hF.sup_eq_top.ge.trans (sup_le_sup_right hi _)), finrank_top,
      h.finrank_eq_card, Fintype.card_fin, hr] at this
    omega

end Comap

end HasFiltrationType

/-- Reordering a family of integers does not change whether it is the type of a filtration. -/
theorem hasFiltrationType_comp_equiv_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → ℤ}
    {Fil : ℤ → Submodule K V} (ε : κ ≃ ι) :
    HasFiltrationType Fil (w ∘ ε) ↔ HasFiltrationType Fil w :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_equiv ε.symm, fun h ↦ h.comp_equiv ε⟩

/-- **Existence of the type.** A filtration of a finite-dimensional space has a type, which can be
listed in decreasing order, exactly when it is decreasing, exhaustive and separated. -/
theorem exists_antitone_hasFiltrationType_iff [FiniteDimensional K V] {Fil : ℤ → Submodule K V} :
    (∃ w : Fin (finrank K V) → ℤ, Antitone w ∧ HasFiltrationType Fil w) ↔
      Antitone Fil ∧ ⨆ i, Fil i = ⊤ ∧ ⨅ i, Fil i = ⊥ := by
  refine ⟨fun ⟨w, _, h⟩ ↦ ⟨h.antitone, h.iSup_eq_top, h.iInf_eq_bot⟩, fun ⟨hFil, htop, hbot⟩ ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_top_of_antitone_iSup_eq_top hFil htop
  obtain ⟨b, hb⟩ := Submodule.exists_forall_inf_eq_bot_of_antitone ⊤ Fil hFil hbot
  have hb₀ (i : ℤ) (hi : b ≤ i) : finrank K (Fil i) = 0 := by
    rw [← top_inf_eq (Fil i), hb i hi, finrank_bot]
  -- The `j`-th jump is the last index `i` with `j < dim Filⁱ`.
  have hw (j : Fin (finrank K V)) : ∃ m : ℤ, ∀ i, i ≤ m ↔ j.val < finrank K (Fil i) := by
    obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i ↦ j.val < finrank K (Fil i))
      ⟨b, fun i hi ↦ not_lt.1 fun hbi ↦ (hb₀ i hbi.le ▸ hi).not_ge j.val.zero_le⟩
      ⟨a, by rw [ha, finrank_top]; exact j.isLt⟩
    exact ⟨m, fun i ↦ ⟨fun h ↦ hm.trans_le (Submodule.finrank_mono (hFil h)), hmax i⟩⟩
  choose w hw using hw
  refine ⟨w, fun j j' hj ↦ (hw j _).2 ((Fin.le_def.1 hj).trans_lt ((hw j' _).1 le_rfl)), hFil,
    by simp, fun i ↦ ?_⟩
  simp_rw [hw]
  rw [Fin.card_filter_val_lt, min_eq_right (Fil i).finrank_le]

end TauCeti
