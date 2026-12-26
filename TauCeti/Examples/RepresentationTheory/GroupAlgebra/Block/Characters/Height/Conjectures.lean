/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Characters.Height
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Height
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.Height.Conjectures
import TauCeti.RepresentationTheory.CharacterTable.BaseChange
import TauCeti.RepresentationTheory.GroupAlgebra.Block.PGroup
import TauCeti.RepresentationTheory.GroupAlgebra.Split.RootsOfUnity

/-!
# Checks of the height zero property and the Alperin-McKay property

* `S₃` at `p = 2`, over `ℤ₂` and `ℚ₂`. The block `b₀ = (1 + ρ + ρ²)/3`, with `ρ` a `3`-cycle, has
  defect groups `D` of order `2`, abelian, and its characters are the trivial and the sign
  character, both of height `0`. The normalizer of `D` is `D`, whose single block has the two
  characters of the cyclic group of order `2`: `|Irr₀(b₀)| = 2 = |Irr₀(b')|`. The block
  `b₁ = (2 - ρ - ρ²)/3` has defect group `1`. So both blocks have both properties.
* The trivial group: its block has defect zero, so has both properties.
-/

public section

open CategoryTheory Module _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples
  TauCeti.BlockCharactersExamples TauCeti.Examples.DefectZeroOrdinary
  TauCeti.Examples.BlockHeight
open _root_.IsLocalRing (ResidueField residue)

namespace TauCeti.Examples.HeightConjectures

/-! ### The characters of the block `b₀` of `S₃` -/

section Characters

variable {O K : Type*} [CommRing O] [Invertible (3 : O)] [Field K] [CharZero K] [Algebra O K]

omit [CharZero K] in
/-- The `3`-cycle `ρ` acts trivially on a representation on which `b₀` acts as the identity, since
`ρ b₀ = b₀`. -/
theorem apply_ρ_eq_one_of_asAlgebraHom_b₀_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    {ψ : Representation K S₃ V}
    (h : ψ.asAlgebraHom (mapRingHom S₃ (algebraMap O K) (b₀ O : MonoidAlgebra O S₃)) = 1) :
    ψ ρ = 1 := by
  have hρ : ρ * ρ ^ 2 = 1 := by decide
  have hb : of O S₃ ρ * (b₀ O : MonoidAlgebra O S₃) = b₀ O := by
    rw [coe_b₀, mul_smul_comm, mul_add, mul_add, mul_one, ← map_mul, ← map_mul, ← pow_two, hρ,
      map_one]
    congr 1
    abel
  have h' := congrArg (fun x ↦ ψ.asAlgebraHom (mapRingHom S₃ (algebraMap O K) x)) hb
  simpa [h, of_apply] using h'

/-- The characters of the block `b₀ = (1 + ρ + ρ²)/3` of `S₃` are the trivial character and the sign
character. -/
theorem blockCharacters_b₀ : blockCharacters K (b₀ O : MonoidAlgebra O S₃) =
    {fun _ ↦ 1, fun g ↦ (signCharacter K g : K)} := by
  refine Set.Subset.antisymm (fun χ hχ ↦ ?_) (Set.pair_subset one_mem_blockCharacters_b₀
    sign_mem_blockCharacters_b₀)
  obtain ⟨n, ψ, hψ, rfl, h⟩ := mem_blockCharacters_iff.1 hχ
  have := hψ.nontrivial
  have hρ := apply_ρ_eq_one_of_asAlgebraHom_b₀_eq_one h
  have hs : ψ s * ψ s = 1 := by rw [← map_mul, show s * s = 1 by decide, map_one]
  -- every element of `S₃` acts as `1` or as the transposition `s`, according to its sign
  have hcases (g : S₃) : (ψ g = 1 ∧ Equiv.Perm.sign g = 1) ∨
      (ψ g = ψ s ∧ Equiv.Perm.sign g = -1) := by
    have hg : ∀ g : S₃, (g = 1 ∨ g = ρ ∨ g = ρ * ρ) ∨ g = s ∨ g = s * ρ ∨ g = s * (ρ * ρ) := by
      decide
    rcases hg g with (rfl | rfl | rfl) | rfl | rfl | rfl
    · exact .inl ⟨map_one ψ, by decide⟩
    · exact .inl ⟨hρ, by decide⟩
    · exact .inl ⟨by rw [map_mul, hρ, one_mul], by decide⟩
    · exact .inr ⟨rfl, by decide⟩
    · exact .inr ⟨by rw [map_mul, hρ, mul_one], by decide⟩
    · exact .inr ⟨by rw [map_mul, map_mul, hρ, one_mul, mul_one], by decide⟩
  -- `ψ s` has an eigenvector `v` with eigenvalue `c = ±1`
  obtain ⟨c, hc, v, hv0, hv⟩ : ∃ c : K, (c = 1 ∨ c = -1) ∧ ∃ v, v ≠ 0 ∧ ψ s v = c • v := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → K)
    by_cases h0 : ψ s v + v = 0
    · exact ⟨-1, .inr rfl, v, hv, by rw [neg_one_smul, eq_neg_of_add_eq_zero_left h0]⟩
    · refine ⟨1, .inl rfl, _, h0, ?_⟩
      have := LinearMap.congr_fun hs v
      rw [mul_apply_eq_comp, one_apply_eq_self] at this
      rw [map_add, this, one_smul, add_comm]
  -- so the representation is a line, on which `s` acts as `c`
  have h1 : finrank K (Fin n → K) = 1 :=
    hψ.finrank_eq_one_of_forall_exists_apply_eq_smul hv0 fun g ↦ by
      rcases hcases g with ⟨hg, -⟩ | ⟨hg, -⟩
      · exact ⟨1, by rw [hg, one_apply_eq_self, one_smul]⟩
      · exact ⟨c, by rw [hg, hv]⟩
  have hsc : ψ s = c • 1 := by
    refine LinearMap.ext fun w ↦ ?_
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv0).1 h1 w
    simp [map_smul, hv, smul_comm a c]
  have hchar (g : S₃) : ψ.character g = if Equiv.Perm.sign g = 1 then 1 else c := by
    rcases hcases g with ⟨hg, hsg⟩ | ⟨hg, hsg⟩
    · rw [Representation.character, hg, LinearMap.trace_one, h1, Nat.cast_one, ite_eq_left hsg]
    · rw [Representation.character, hg, hsc, map_smul, LinearMap.trace_one, h1, Nat.cast_one,
        smul_eq_mul, mul_one, ite_eq_right (by rw [hsg]; decide)]
  rcases hc with rfl | rfl
  · exact .inl (funext fun g ↦ by rw [hchar, ite_self])
  · refine .inr (funext fun g ↦ ?_)
    rw [hchar]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;> simp [hg]

/-- The two characters of the block `b₀` of `S₃` have height zero. -/
theorem heightZeroCharacters_b₀ {k : Type*} [CommSemiring k] (p : ℕ) (π : O →+* k) :
    heightZeroCharacters K p π (b₀ O : MonoidAlgebra O S₃) =
      blockCharacters K (b₀ O : MonoidAlgebra O S₃) := by
  refine (heightZeroCharacters_subset_blockCharacters K p π _).antisymm fun χ hχ ↦
    mem_heightZeroCharacters_iff.2 ⟨hχ, ?_⟩
  rw [blockCharacters_b₀] at hχ
  rcases hχ with rfl | rfl
  · exact characterHeight_const_one p _
  · exact characterHeight_linear p _ _

/-- The block `b₀` of `S₃` has two characters. -/
theorem ncard_blockCharacters_b₀ : (blockCharacters K (b₀ O : MonoidAlgebra O S₃)).ncard = 2 := by
  rw [blockCharacters_b₀]
  refine Set.ncard_pair fun h ↦ ?_
  have := congrFun h s
  norm_num [show Equiv.Perm.sign s = -1 by decide] at this

end Characters

/-! ### `S₃` at `p = 2` -/

/-- **Check.** The block `b₀` of `ℤ₂[S₃]`, with abelian defect groups of order `2`, has the height
zero property: both its characters have height zero. -/
theorem blockHeightZeroProperty_b₀ : BlockHeightZeroProperty ℚ_[2] 2 (b₀ ℤ_[2]) :=
  blockHeightZeroProperty_of_forall_isMulCommutative (heightZeroCharacters_b₀ 2 _) fun D hD ↦ by
    have hcard : Nat.card D = 2 := card_eq_two_of_isDefectGroup_b₀ hD
    have := isCyclic_of_prime_card hcard
    infer_instance

/-- **Check.** The block `b₁` of `ℤ₂[S₃]`, with defect group `1`, has the height zero property: its
character, the standard one, has height zero. -/
theorem blockHeightZeroProperty_b₁ : BlockHeightZeroProperty ℚ_[2] 2 (b₁ ℤ_[2]) := by
  rw [isBlockIdempotent_b₁.blockHeightZeroProperty_iff isDefectGroup_b₁_bot]
  refine iff_of_true ?_ inferInstance
  refine (heightZeroCharacters_subset_blockCharacters ℚ_[2] 2 _ _).antisymm fun χ hχ ↦
    mem_heightZeroCharacters_iff.2 ⟨hχ, ?_⟩
  rw [blockCharacters_b₁_eq_singleton, Set.mem_singleton_iff] at hχ
  subst hχ
  refine characterHeight_eq_zero_of_blockDefect_eq_zero ?_ ?_
  · rw [← coe_centerMapRingHom]
    exact (((isBlockIdempotent_centerMapRingHom_iff (IsLocalRing.maximalIdeal ℤ_[2])
      IsLocalRing.residue_surjective IsLocalRing.ker_residue
      isBlockIdempotent_b₁.isIdempotentElem).2 isBlockIdempotent_b₁).blockDefect_eq_zero_iff).2
        isDefectGroup_b₁_bot
  · rw [CharacterHeight.degreeValuation_two_standard,
      PrincipalBlockDefectExamples.factorization_card_two]

/-- **Check.** The block `b₁` of `ℤ₂[S₃]`, with defect group `1`, has the Alperin-McKay property. -/
theorem blockAlperinMcKayProperty_b₁ : BlockAlperinMcKayProperty ℚ_[2] 2 (b₁ ℤ_[2]) :=
  isBlockIdempotent_b₁.blockAlperinMcKayProperty_of_normal isDefectGroup_b₁_bot

/-- The normalizer in `S₃` of a subgroup of order `2` has order `2`: the subgroup is not normal, as
no transposition is central. -/
theorem card_normalizer_eq_two {D : Subgroup S₃} (hD : Nat.card D = 2) :
    Nat.card (Subgroup.normalizer (D : Set S₃)) = 2 := by
  have hdvd : 2 ∣ Nat.card (Subgroup.normalizer (D : Set S₃)) :=
    hD ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer
  have hdvd' : Nat.card (Subgroup.normalizer (D : Set S₃)) ∣ 6 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial] using
      Subgroup.card_subgroup_dvd_card (Subgroup.normalizer (D : Set S₃))
  have hne : Nat.card (Subgroup.normalizer (D : Set S₃)) ≠ 6 := fun h ↦ by
    have htop : Subgroup.normalizer (D : Set S₃) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
      simpa [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial] using h)
    obtain ⟨t, ht, huniv⟩ := (Nat.card_eq_two_iff' (1 : D)).1 hD
    have hconj (g : S₃) : g * t * g⁻¹ = t := by
      have hgN : g ∈ Subgroup.normalizer (D : Set S₃) := htop ▸ Subgroup.mem_top g
      have hg : g * t * g⁻¹ ∈ D := (Subgroup.mem_normalizer_iff.1 hgN t).1 t.property
      refine congrArg Subtype.val (huniv ⟨_, hg⟩ fun h1 ↦ ht (Subtype.ext ?_))
      simpa using congrArg Subtype.val h1
    have hno : ∀ t : S₃, (∀ g, g * t * g⁻¹ = t) → t = 1 := by decide
    exact ht (Subtype.ext (hno t hconj))
  have : Nat.card (Subgroup.normalizer (D : Set S₃)) ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd'
  interval_cases Nat.card (Subgroup.normalizer (D : Set S₃)) <;> omega

/-- A group of order `2` has two irreducible characters over `ℚ₂`, both of height zero in its single
block. -/
theorem ncard_heightZeroCharacters_of_card_eq_two {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 2) {k : Type*} [CommSemiring k] (π : ℤ_[2] →+* k) :
    (heightZeroCharacters ℚ_[2] 2 π (1 : MonoidAlgebra ℤ_[2] N)).ncard = 2 := by
  have := isCyclic_of_prime_card hN
  have : HasEnoughRootsOfUnity ℚ_[2] 2 := ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩,
    inferInstance⟩
  have hK (V : FDRep ℚ_[2] N) (_ : Simple V) : finrank ℚ_[2] (V ⟶ V) = 1 :=
    finrank_end_eq_one_of_hasEnoughRootsOfUnity (m := 2) (fun g ↦ hN ▸ pow_card_eq_one') V
  rw [heightZeroCharacters_eq_blockCharacters_of_isMulCommutative hK, blockCharacters_one,
    ← Set.ncard_image_of_injective _
      (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).injective.comp_left,
    (bijOn_algebraMap_comp_irreducibleCharacters (AlgebraicClosure ℚ_[2]) hK).image_eq,
    ← Nat.card_coe_set_eq, card_irreducibleCharacters]
  have hcomm : ∀ a b : N, IsConj a b → a = b := fun a b h ↦ by
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    rw [← hc, mul_comm' c a, mul_inv_cancel_right]
  rw [← hN]
  exact (Nat.card_congr (Equiv.ofBijective ConjClasses.mk ⟨fun a b h ↦
    hcomm a b (ConjClasses.mk_eq_mk_iff_isConj.1 h), ConjClasses.mk_surjective⟩)).symm

/-- **Check.** The block `b₀` of `ℤ₂[S₃]` has the Alperin-McKay property: a defect group `D` has
order `2` and is its own normalizer, and `|Irr₀(b₀)| = 2 = |Irr₀(b')|` for the single block `b'` of
`ℤ₂[D]`. -/
theorem blockAlperinMcKayProperty_b₀ : BlockAlperinMcKayProperty ℚ_[2] 2 (b₀ ℤ_[2]) := by
  rw [blockAlperinMcKayProperty_def]
  intro D hD b' hb' _
  have hN := card_normalizer_eq_two (card_eq_two_of_isDefectGroup_b₀ hD)
  have hp : ¬IsUnit ((2 : ℕ) : ℤ_[2]) := PadicInt.prime_p.not_isUnit
  rw [heightZeroCharacters_b₀, ncard_blockCharacters_b₀,
    (isBlockIdempotent_iff_eq_one_of_isPGroup hp (IsPGroup.of_card (n := 1) (by simpa using hN))).1
      hb', OneMemClass.coe_one, ncard_heightZeroCharacters_of_card_eq_two hN]

/-! ### The trivial group -/

-- The block of the trivial group has the Alperin-McKay property and the height zero property.
example {b : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] (Multiplicative Unit))}
    (hb : IsBlockIdempotent b) :
    BlockHeightZeroProperty ℚ_[2] 2 b ∧ BlockAlperinMcKayProperty ℚ_[2] 2 b := by
  have : HasEnoughRootsOfUnity ℚ_[2] 1 := ⟨⟨1, IsPrimitiveRoot.one⟩, inferInstance⟩
  exact hb.blockHeightZeroProperty_and_blockAlperinMcKayProperty_of_not_dvd
    (fun V _ ↦ finrank_end_eq_one_of_hasEnoughRootsOfUnity (m := 1) (fun _ ↦ Subsingleton.elim _ _)
      V) (by simp)

end TauCeti.Examples.HeightConjectures
