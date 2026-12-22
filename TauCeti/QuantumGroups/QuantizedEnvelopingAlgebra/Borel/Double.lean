/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.Double
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Borel.Pairing

/-!
# The double of the Borel pairing

Let `φ` be the Borel pairing of `B₊ = U⁺U⁰` and `B₋ = U⁻U⁰` with norms `γᵢ` and toral bicharacter
`β` (`TauCeti.QuantizedEnvelopingAlgebra.borelSkewHopfPairing`). Its Drinfeld double
`D_φ(B₊, B₋)` contains two copies of the torus, one in each Borel subalgebra. This file describes
the algebra maps out of the double by relations on generators, and constructs the algebra map from
the double onto `U` that identifies the two copies of the torus.

By the universal property of the double (`TauCeti.SkewHopfPairing.Double.lift`), algebra maps out
of `D_φ(B₊, B₋)` are pairs of algebra maps `f₊ : B₊ → C`, `f₋ : B₋ → C` satisfying the cross rule.
For the Borel pairing the cross rule reduces to four families of relations between the images of
the generators `Eᵢ`, `K_y` of `B₊` and `Fⱼ`, `K_z` of `B₋`:

* `f₊(Eᵢ) f₋(Fⱼ) - f₋(Fⱼ) f₊(Eᵢ) = δᵢⱼ γᵢ (f₋(Kᵢ⁻¹) - f₊(Kᵢ))`;
* `f₋(K_z) f₊(Eᵢ) = q^⟨αᵢ, z⟩ f₊(Eᵢ) f₋(K_z)`;
* `f₋(Fⱼ) f₊(K_y) = q^⟨αⱼ, y⟩ f₊(K_y) f₋(Fⱼ)`;
* `f₋(K_z) f₊(K_y) = f₊(K_y) f₋(K_z)`.

These are Heckenberger's relations for the double of the two Borel halves (Proposition 4.6 there,
for the root-lattice torus and with his normalization of the pairing), here on the full lattice
`Y`. For the norms `γᵢ = (qᵢ⁻¹ - qᵢ)⁻¹` the two inclusions of `B₊` and `B₋` in `U` satisfy them:
the first relation is then the commutator relation `EᵢFᵢ - FᵢEᵢ = (Kᵢ - Kᵢ⁻¹)/(qᵢ - qᵢ⁻¹)` of `U`.
So they induce an algebra map `D_φ(B₊, B₋) → U`, which is surjective and sends both copies of
`K_y` to `K_y`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isCompatible_borelSkewHopfPairing_iff`: a pair of algebra
  maps out of `B₊` and `B₋` is compatible with the Borel pairing exactly when it satisfies the four
  families of relations above.
* `TauCeti.QuantizedEnvelopingAlgebra.borelDouble_e_mul_f_sub_f_mul_e`,
  `borelDouble_k_mul_e`, `borelDouble_f_mul_k`, `borelDouble_k_mul_k`: these relations in the
  double itself.
* `TauCeti.QuantizedEnvelopingAlgebra.borelDoubleHom`: the algebra map from the double of the Borel
  pairing with norms `γᵢ = (qᵢ⁻¹ - qᵢ)⁻¹` to `U`, restricting to the inclusions of `B₊` and `B₋`.
* `TauCeti.QuantizedEnvelopingAlgebra.borelDoubleHom_surjective`: this map is surjective.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4, Definition 4.5 and
  Proposition 4.6.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  §6.12.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

open SkewHopfPairing

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hq : q ≠ 0) (γ : ι → K) (β : AddChar Y (AddChar Y K))
  (hβl : ∀ i y, β (D.simpleTorus i) y = q ^ (-D.pairing (D.root i) y))
  (hβr : ∀ i y, β y (D.simpleTorus i) = q ^ (-D.pairing (D.root i) y))

/-! ### Generators of the Borel subalgebras and their coproducts -/

/-- The generators `Eᵢ` (`Sum.inl i`) and `K_y` (`Sum.inr y`) of `B₊`. -/
private def positiveGen : ι ⊕ Y → positiveBorel D q :=
  Sum.elim (fun i ↦ ⟨e D q i, e_mem_positiveBorel D q i⟩)
    fun y ↦ ⟨k D q y, k_mem_positiveBorel D q y⟩

/-- The generators `Fᵢ` (`Sum.inl i`) and `K_y` (`Sum.inr y`) of `B₋`. -/
private def negativeGen : ι ⊕ Y → negativeBorel D q :=
  Sum.elim (fun i ↦ ⟨f D q i, f_mem_negativeBorel D q i⟩)
    fun y ↦ ⟨k D q y, k_mem_negativeBorel D q y⟩

private theorem adjoin_range_positiveGen :
    Algebra.adjoin K (Set.range (positiveGen (D := D) (q := q))) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : (x : QuantizedEnvelopingAlgebra D q) ∈ (Algebra.adjoin K (Set.range
      (positiveGen (D := D) (q := q)))).map (positiveBorel D q).val := by
    refine (positiveBorel_le_iff D q).mpr ⟨fun i ↦ ?_, fun y ↦ ?_⟩ x.property
    · exact ⟨_, Algebra.subset_adjoin ⟨.inl i, rfl⟩, rfl⟩
    · exact ⟨_, Algebra.subset_adjoin ⟨.inr y, rfl⟩, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hx
  rwa [← Subtype.val_injective hxy]

private theorem adjoin_range_negativeGen :
    Algebra.adjoin K (Set.range (negativeGen (D := D) (q := q))) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : (x : QuantizedEnvelopingAlgebra D q) ∈ (Algebra.adjoin K (Set.range
      (negativeGen (D := D) (q := q)))).map (negativeBorel D q).val := by
    refine (negativeBorel_le_iff D q).mpr ⟨fun i ↦ ?_, fun y ↦ ?_⟩ x.property
    · exact ⟨_, Algebra.subset_adjoin ⟨.inl i, rfl⟩, rfl⟩
    · exact ⟨_, Algebra.subset_adjoin ⟨.inr y, rfl⟩, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hx
  rwa [← Subtype.val_injective hxy]

/-- The representations `Δ Eᵢ = Eᵢ ⊗ 1 + Kᵢ ⊗ Eᵢ` and `Δ K_y = K_y ⊗ K_y` in `B₊ ⊗ B₊`. -/
private def positiveRepr : ∀ x : ι ⊕ Y, Coalgebra.Repr K (positiveGen (D := D) (q := q) x) (Fin 2)
  | .inl i =>
    { index := Finset.univ
      left := ![⟨e D q i, e_mem_positiveBorel D q i⟩,
        ⟨k D q (D.simpleTorus i), k_mem_positiveBorel D q _⟩]
      right := ![1, ⟨e D q i, e_mem_positiveBorel D q i⟩]
      eq := by
        rw [positiveGen, Sum.elim_inl, comul_positiveBorel_e, Fin.sum_univ_two]
        rfl }
  | .inr y =>
    { index := {0}
      left := ![⟨k D q y, k_mem_positiveBorel D q y⟩, 0]
      right := ![⟨k D q y, k_mem_positiveBorel D q y⟩, 0]
      eq := by
        rw [positiveGen, Sum.elim_inr, comul_positiveBorel_k, Finset.sum_singleton]
        rfl }

/-- The representations `Δ Fᵢ = Fᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ Fᵢ` and `Δ K_y = K_y ⊗ K_y` in `B₋ ⊗ B₋`. -/
private def negativeRepr : ∀ x : ι ⊕ Y, Coalgebra.Repr K (negativeGen (D := D) (q := q) x) (Fin 2)
  | .inl i =>
    { index := Finset.univ
      left := ![⟨f D q i, f_mem_negativeBorel D q i⟩, 1]
      right := ![⟨k D q (-D.simpleTorus i), k_mem_negativeBorel D q _⟩,
        ⟨f D q i, f_mem_negativeBorel D q i⟩]
      eq := by
        rw [negativeGen, Sum.elim_inl, comul_negativeBorel_f, Fin.sum_univ_two]
        rfl }
  | .inr y =>
    { index := {0}
      left := ![⟨k D q y, k_mem_negativeBorel D q y⟩, 0]
      right := ![⟨k D q y, k_mem_negativeBorel D q y⟩, 0]
      eq := by
        rw [negativeGen, Sum.elim_inr, comul_negativeBorel_k, Finset.sum_singleton]
        rfl }

private theorem positiveRepr_mem (x : ι ⊕ Y) :
    ∀ i ∈ (positiveRepr (D := D) (q := q) x).index,
      (positiveRepr (D := D) (q := q) x).left i ∈ Submodule.span K (Set.range positiveGen) ∧
        (positiveRepr (D := D) (q := q) x).right i ∈ Submodule.span K (Set.range positiveGen) := by
  have hk (y : Y) : (⟨k D q y, k_mem_positiveBorel D q y⟩ : positiveBorel D q) ∈
      Submodule.span K (Set.range positiveGen) := Submodule.subset_span ⟨.inr y, rfl⟩
  have he (i : ι) : (⟨e D q i, e_mem_positiveBorel D q i⟩ : positiveBorel D q) ∈
      Submodule.span K (Set.range positiveGen) := Submodule.subset_span ⟨.inl i, rfl⟩
  have h1 : (1 : positiveBorel D q) ∈ Submodule.span K (Set.range positiveGen) :=
    Submodule.subset_span ⟨.inr 0, Subtype.ext (k_zero D q)⟩
  rcases x with i | y <;> intro j _ <;> fin_cases j <;>
    simp [positiveRepr, hk, he, h1]

private theorem negativeRepr_mem (x : ι ⊕ Y) :
    ∀ i ∈ (negativeRepr (D := D) (q := q) x).index,
      (negativeRepr (D := D) (q := q) x).left i ∈ Submodule.span K (Set.range negativeGen) ∧
        (negativeRepr (D := D) (q := q) x).right i ∈ Submodule.span K (Set.range negativeGen) := by
  have hk (y : Y) : (⟨k D q y, k_mem_negativeBorel D q y⟩ : negativeBorel D q) ∈
      Submodule.span K (Set.range negativeGen) := Submodule.subset_span ⟨.inr y, rfl⟩
  have hf (i : ι) : (⟨f D q i, f_mem_negativeBorel D q i⟩ : negativeBorel D q) ∈
      Submodule.span K (Set.range negativeGen) := Submodule.subset_span ⟨.inl i, rfl⟩
  have h1 : (1 : negativeBorel D q) ∈ Submodule.span K (Set.range negativeGen) :=
    Submodule.subset_span ⟨.inr 0, Subtype.ext (k_zero D q)⟩
  rcases x with i | y <;> intro j _ <;> fin_cases j <;>
    simp [negativeRepr, hf, hk, h1]

/-! ### The cross rule on generators -/

section Cross

variable {C : Type*} [Ring C] [Algebra K C] (fA : positiveBorel D q →ₐ[K] C)
  (fB : negativeBorel D q →ₐ[K] C)

/-- The left side `Σ φ(a₁, b₁) f₋(b₂) f₊(a₂)` of the cross rule at a pair of generators. -/
private def crossLeft (x y : ι ⊕ Y) : C :=
  ∑ a ∈ (positiveRepr (D := D) (q := q) x).index, ∑ b ∈ (negativeRepr (D := D) (q := q) y).index,
    borelPairing D hq γ β ((positiveRepr x).left a) ((negativeRepr y).left b) •
      (fB ((negativeRepr y).right b) * fA ((positiveRepr x).right a))

/-- The right side `Σ f₊(a₁) f₋(b₁) φ(a₂, b₂)` of the cross rule at a pair of generators. -/
private def crossRight (x y : ι ⊕ Y) : C :=
  ∑ a ∈ (positiveRepr (D := D) (q := q) x).index, ∑ b ∈ (negativeRepr (D := D) (q := q) y).index,
    borelPairing D hq γ β ((positiveRepr x).right a) ((negativeRepr y).right b) •
      (fA ((positiveRepr x).left a) * fB ((negativeRepr y).left b))

private theorem counit_positiveBorel_e (i : ι) :
    Coalgebra.counit (R := K) (⟨e D q i, e_mem_positiveBorel D q i⟩ : positiveBorel D q) = 0 := by
  rw [(isHopfSubalgebra_positiveBorel D q).counit_apply]
  simp

private theorem counit_positiveBorel_k (y : Y) :
    Coalgebra.counit (R := K) (⟨k D q y, k_mem_positiveBorel D q y⟩ : positiveBorel D q) = 1 := by
  rw [(isHopfSubalgebra_positiveBorel D q).counit_apply]
  simp

private theorem counit_negativeBorel_f (i : ι) :
    Coalgebra.counit (R := K) (⟨f D q i, f_mem_negativeBorel D q i⟩ : negativeBorel D q) = 0 := by
  rw [(isHopfSubalgebra_negativeBorel D q).counit_apply]
  simp

private theorem counit_negativeBorel_k (y : Y) :
    Coalgebra.counit (R := K) (⟨k D q y, k_mem_negativeBorel D q y⟩ : negativeBorel D q) = 1 := by
  rw [(isHopfSubalgebra_negativeBorel D q).counit_apply]
  simp

/-- The cross rule at `(Eᵢ, Fⱼ)` is the commutator relation. -/
private theorem crossLeft_eq_crossRight_e_f_iff (i j : ι) :
    crossLeft hq γ β fA fB (.inl i) (.inl j) = crossRight hq γ β fA fB (.inl i) (.inl j) ↔
      fA ⟨e D q i, e_mem_positiveBorel D q i⟩ * fB ⟨f D q j, f_mem_negativeBorel D q j⟩ -
          fB ⟨f D q j, f_mem_negativeBorel D q j⟩ * fA ⟨e D q i, e_mem_positiveBorel D q i⟩ =
        if i = j then γ i • (fB ⟨k D q (-D.simpleTorus i), k_mem_negativeBorel D q _⟩ -
          fA ⟨k D q (D.simpleTorus i), k_mem_positiveBorel D q _⟩) else 0 := by
  simp only [crossLeft, crossRight, positiveRepr, negativeRepr, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, borelPairing_e_f, borelPairing_k_f,
    borelPairing_e_k, borelPairing_one_left, borelPairing_one_right, counit_positiveBorel_e,
    counit_positiveBorel_k, counit_negativeBorel_f, counit_negativeBorel_k, map_one, mul_one,
    zero_smul, one_smul, add_zero, zero_add]
  split_ifs with hij
  · subst hij
    rw [smul_sub, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm, eq_comm]
  · simp only [zero_smul, zero_add, add_zero]
    rw [sub_eq_zero, eq_comm]

include hβl in
/-- The cross rule at `(Eᵢ, K_z)` is the toral conjugation of `Eᵢ`. -/
private theorem crossLeft_eq_crossRight_e_k_iff (i : ι) (z : Y) :
    crossLeft hq γ β fA fB (.inl i) (.inr z) = crossRight hq γ β fA fB (.inl i) (.inr z) ↔
      fB ⟨k D q z, k_mem_negativeBorel D q z⟩ * fA ⟨e D q i, e_mem_positiveBorel D q i⟩ =
        q ^ D.pairing (D.root i) z •
          (fA ⟨e D q i, e_mem_positiveBorel D q i⟩ * fB ⟨k D q z, k_mem_negativeBorel D q z⟩) := by
  simp only [crossLeft, crossRight, positiveRepr, negativeRepr, Fin.sum_univ_two,
    Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, borelPairing_e_k,
    borelPairing_k_k, borelPairing_one_left, counit_negativeBorel_k, map_one, mul_one, zero_smul,
    one_smul, zero_add, add_zero, hβl]
  rw [eq_comm, ← inv_smul_eq_iff₀ (zpow_ne_zero _ hq), ← zpow_neg, eq_comm, neg_neg]

include hβr in
/-- The cross rule at `(K_y, Fⱼ)` is the toral conjugation of `Fⱼ`. -/
private theorem crossLeft_eq_crossRight_k_f_iff (y : Y) (j : ι) :
    crossLeft hq γ β fA fB (.inr y) (.inl j) = crossRight hq γ β fA fB (.inr y) (.inl j) ↔
      fB ⟨f D q j, f_mem_negativeBorel D q j⟩ * fA ⟨k D q y, k_mem_positiveBorel D q y⟩ =
        q ^ D.pairing (D.root j) y •
          (fA ⟨k D q y, k_mem_positiveBorel D q y⟩ * fB ⟨f D q j, f_mem_negativeBorel D q j⟩) := by
  simp only [crossLeft, crossRight, positiveRepr, negativeRepr, Fin.sum_univ_two,
    Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, borelPairing_k_f,
    borelPairing_k_k, borelPairing_one_right, counit_positiveBorel_k, map_one, mul_one, zero_smul,
    one_smul, zero_add, add_zero, AddChar.map_neg_eq_inv, hβr, zpow_neg, inv_inv]

/-- The cross rule at `(K_y, K_z)` says that the two tori commute. -/
private theorem crossLeft_eq_crossRight_k_k_iff (y z : Y) :
    crossLeft hq γ β fA fB (.inr y) (.inr z) = crossRight hq γ β fA fB (.inr y) (.inr z) ↔
      fB ⟨k D q z, k_mem_negativeBorel D q z⟩ * fA ⟨k D q y, k_mem_positiveBorel D q y⟩ =
        fA ⟨k D q y, k_mem_positiveBorel D q y⟩ * fB ⟨k D q z, k_mem_negativeBorel D q z⟩ := by
  simp only [crossLeft, crossRight, positiveRepr, negativeRepr, Finset.sum_singleton,
    Matrix.cons_val_zero, borelPairing_k_k]
  refine smul_right_inj (left_ne_zero_of_mul_eq_one (b := β y (-z)) ?_)
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

end Cross

/-! ### Algebra maps out of the double -/

variable {C : Type*} [Ring C] [Algebra K C]

include hβl hβr in
/-- **Algebra maps out of the double of the Borel pairing.** A pair of algebra maps
`f₊ : B₊ → C` and `f₋ : B₋ → C` is compatible with the Borel pairing, that is, extends to an
algebra map out of the double, exactly when

* `f₊(Eᵢ) f₋(Fⱼ) - f₋(Fⱼ) f₊(Eᵢ) = δᵢⱼ γᵢ (f₋(Kᵢ⁻¹) - f₊(Kᵢ))`,
* `f₋(K_z) f₊(Eᵢ) = q^⟨αᵢ, z⟩ f₊(Eᵢ) f₋(K_z)`,
* `f₋(Fⱼ) f₊(K_y) = q^⟨αⱼ, y⟩ f₊(K_y) f₋(Fⱼ)`, and
* `f₋(K_z) f₊(K_y) = f₊(K_y) f₋(K_z)`,

where `Kᵢ = K_(dᵢhᵢ)`. -/
theorem isCompatible_borelSkewHopfPairing_iff {fA : positiveBorel D q →ₐ[K] C}
    {fB : negativeBorel D q →ₐ[K] C} :
    (borelSkewHopfPairing hq γ β hβl hβr).IsCompatible fA fB ↔
      (∀ i j, fA ⟨e D q i, e_mem_positiveBorel D q i⟩ * fB ⟨f D q j, f_mem_negativeBorel D q j⟩ -
          fB ⟨f D q j, f_mem_negativeBorel D q j⟩ * fA ⟨e D q i, e_mem_positiveBorel D q i⟩ =
        if i = j then γ i • (fB ⟨k D q (-D.simpleTorus i), k_mem_negativeBorel D q _⟩ -
          fA ⟨k D q (D.simpleTorus i), k_mem_positiveBorel D q _⟩) else 0) ∧
      (∀ i z, fB ⟨k D q z, k_mem_negativeBorel D q z⟩ * fA ⟨e D q i, e_mem_positiveBorel D q i⟩ =
        q ^ D.pairing (D.root i) z •
          (fA ⟨e D q i, e_mem_positiveBorel D q i⟩ * fB ⟨k D q z, k_mem_negativeBorel D q z⟩)) ∧
      (∀ y j, fB ⟨f D q j, f_mem_negativeBorel D q j⟩ * fA ⟨k D q y, k_mem_positiveBorel D q y⟩ =
        q ^ D.pairing (D.root j) y •
          (fA ⟨k D q y, k_mem_positiveBorel D q y⟩ * fB ⟨f D q j, f_mem_negativeBorel D q j⟩)) ∧
      (∀ y z, fB ⟨k D q z, k_mem_negativeBorel D q z⟩ * fA ⟨k D q y, k_mem_positiveBorel D q y⟩ =
        fA ⟨k D q y, k_mem_positiveBorel D q y⟩ * fB ⟨k D q z, k_mem_negativeBorel D q z⟩) := by
  -- The cross rule at a pair of generators, computed in `positiveRepr` and `negativeRepr`.
  have hcross (hc : (borelSkewHopfPairing hq γ β hβl hβr).IsCompatible fA fB) (x y : ι ⊕ Y) :
      crossLeft hq γ β fA fB x y = crossRight hq γ β fA fB x y :=
    by simpa only [crossLeft, crossRight, borelSkewHopfPairing_apply] using
      hc.cross (positiveRepr x) (negativeRepr y)
  refine ⟨fun hc ↦ ⟨fun i j ↦ ?_, fun i z ↦ ?_, fun y j ↦ ?_, fun y z ↦ ?_⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦
    isCompatible_of_adjoin_eq_top adjoin_range_positiveGen adjoin_range_negativeGen positiveRepr
      negativeRepr positiveRepr_mem negativeRepr_mem fun x y ↦ ?_⟩
  · exact (crossLeft_eq_crossRight_e_f_iff hq γ β fA fB i j).mp (hcross hc _ _)
  · exact (crossLeft_eq_crossRight_e_k_iff hq γ β hβl fA fB i z).mp (hcross hc _ _)
  · exact (crossLeft_eq_crossRight_k_f_iff hq γ β hβr fA fB y j).mp (hcross hc _ _)
  · exact (crossLeft_eq_crossRight_k_k_iff hq γ β fA fB y z).mp (hcross hc _ _)
  · simp only [borelSkewHopfPairing_apply]
    -- The two sides are `crossLeft` and `crossRight` unfolded.
    change crossLeft hq γ β fA fB x y = crossRight hq γ β fA fB x y
    rcases x with i | w <;> rcases y with j | z
    · exact (crossLeft_eq_crossRight_e_f_iff hq γ β fA fB i j).mpr (h₁ i j)
    · exact (crossLeft_eq_crossRight_e_k_iff hq γ β hβl fA fB i z).mpr (h₂ i z)
    · exact (crossLeft_eq_crossRight_k_f_iff hq γ β hβr fA fB w j).mpr (h₃ w j)
    · exact (crossLeft_eq_crossRight_k_k_iff hq γ β fA fB w z).mpr (h₄ w z)

/-! ### The relations in the double -/

section Relations

variable {hq γ β hβl hβr}

/-- The commutator relation in the double, `EᵢFⱼ - FⱼEᵢ = δᵢⱼ γᵢ (Kᵢ⁻¹ - Kᵢ)`, with `Eᵢ` and
`Kᵢ = K_(dᵢhᵢ)` in the copy of `B₊` and `Fⱼ` and `Kᵢ⁻¹ = K_(-dᵢhᵢ)` in the copy of `B₋`. -/
theorem borelDouble_e_mul_f_sub_f_mul_e (i j : ι) :
    Double.includeA (φ := borelSkewHopfPairing hq γ β hβl hβr)
            ⟨e D q i, e_mem_positiveBorel D q i⟩ *
          Double.includeB ⟨f D q j, f_mem_negativeBorel D q j⟩ -
        Double.includeB ⟨f D q j, f_mem_negativeBorel D q j⟩ *
          Double.includeA ⟨e D q i, e_mem_positiveBorel D q i⟩ =
      if i = j then γ i • (Double.includeB ⟨k D q (-D.simpleTorus i), k_mem_negativeBorel D q _⟩ -
        Double.includeA ⟨k D q (D.simpleTorus i), k_mem_positiveBorel D q _⟩) else 0 :=
  (isCompatible_borelSkewHopfPairing_iff hq γ β hβl hβr).mp
    Double.isCompatible_includeA_includeB |>.1 i j

/-- `K_z Eᵢ = q^⟨αᵢ, z⟩ Eᵢ K_z` in the double, with `Eᵢ` in the copy of `B₊` and `K_z` in that
of `B₋`. -/
theorem borelDouble_k_mul_e (i : ι) (z : Y) :
    Double.includeB (φ := borelSkewHopfPairing hq γ β hβl hβr)
          ⟨k D q z, k_mem_negativeBorel D q z⟩ *
        Double.includeA ⟨e D q i, e_mem_positiveBorel D q i⟩ =
      q ^ D.pairing (D.root i) z • (Double.includeA ⟨e D q i, e_mem_positiveBorel D q i⟩ *
        Double.includeB ⟨k D q z, k_mem_negativeBorel D q z⟩) :=
  (isCompatible_borelSkewHopfPairing_iff hq γ β hβl hβr).mp
    Double.isCompatible_includeA_includeB |>.2.1 i z

/-- `Fⱼ K_y = q^⟨αⱼ, y⟩ K_y Fⱼ` in the double, with `K_y` in the copy of `B₊` and `Fⱼ` in that
of `B₋`. -/
theorem borelDouble_f_mul_k (y : Y) (j : ι) :
    Double.includeB (φ := borelSkewHopfPairing hq γ β hβl hβr)
          ⟨f D q j, f_mem_negativeBorel D q j⟩ *
        Double.includeA ⟨k D q y, k_mem_positiveBorel D q y⟩ =
      q ^ D.pairing (D.root j) y • (Double.includeA ⟨k D q y, k_mem_positiveBorel D q y⟩ *
        Double.includeB ⟨f D q j, f_mem_negativeBorel D q j⟩) :=
  (isCompatible_borelSkewHopfPairing_iff hq γ β hβl hβr).mp
    Double.isCompatible_includeA_includeB |>.2.2.1 y j

/-- The two copies of the torus in the double commute. -/
theorem borelDouble_k_mul_k (y z : Y) :
    Double.includeB (φ := borelSkewHopfPairing hq γ β hβl hβr)
          ⟨k D q z, k_mem_negativeBorel D q z⟩ *
        Double.includeA ⟨k D q y, k_mem_positiveBorel D q y⟩ =
      Double.includeA ⟨k D q y, k_mem_positiveBorel D q y⟩ *
        Double.includeB ⟨k D q z, k_mem_negativeBorel D q z⟩ :=
  (isCompatible_borelSkewHopfPairing_iff hq γ β hβl hβr).mp
    Double.isCompatible_includeA_includeB |>.2.2.2 y z

end Relations

/-! ### The map from the double to `U` -/

local notation "γ₀" => fun i ↦ ((q ^ D.symmetrizer i)⁻¹ - q ^ D.symmetrizer i)⁻¹

include hβl hβr in
/-- For the norms `γᵢ = (qᵢ⁻¹ - qᵢ)⁻¹`, the inclusions of `B₊` and `B₋` in `U` are compatible
with the Borel pairing: they satisfy the relations of `isCompatible_borelSkewHopfPairing_iff`. -/
theorem isCompatible_borelSkewHopfPairing_val :
    (borelSkewHopfPairing hq γ₀ β hβl hβr).IsCompatible (positiveBorel D q).val
      (negativeBorel D q).val := by
  refine (isCompatible_borelSkewHopfPairing_iff hq _ β hβl hβr).mpr
    ⟨fun i j ↦ ?_, fun i z ↦ ?_, fun y j ↦ ?_, fun y z ↦ ?_⟩
  · simp only [Subalgebra.coe_val]
    rw [e_mul_f_sub_f_mul_e]
    split_ifs with hij
    · subst hij
      rw [simpleK_def, simpleKInv_def, ← neg_sub (k D q (D.simpleTorus i)), smul_neg, ← neg_smul,
        ← inv_neg, neg_sub]
    · rfl
  · exact k_mul_e D q z i
  · exact f_mul_k D q y j
  · exact (commute_k_k D q z y).eq

/-- **The generator map from the double to `U`.** The algebra map from the double of the Borel
pairing with norms `γᵢ = (qᵢ⁻¹ - qᵢ)⁻¹` to `U` that restricts to the inclusions of `B₊` and
`B₋`. It sends `Eᵢ` to `Eᵢ`, `Fᵢ` to `Fᵢ`, and both copies of `K_y` to `K_y`. -/
def borelDoubleHom :
    (borelSkewHopfPairing hq γ₀ β hβl hβr).Double →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  Double.lift _ _ (isCompatible_borelSkewHopfPairing_val hq β hβl hβr)

/-- The generator map restricts to the inclusion of `B₊` in `U`. -/
@[simp]
theorem borelDoubleHom_includeA (a : positiveBorel D q) :
    borelDoubleHom hq β hβl hβr (Double.includeA a) = a :=
  Double.lift_includeA _ a

/-- The generator map restricts to the inclusion of `B₋` in `U`. -/
@[simp]
theorem borelDoubleHom_includeB (b : negativeBorel D q) :
    borelDoubleHom hq β hβl hβr (Double.includeB b) = b :=
  Double.lift_includeB _ b

/-- **The generator map from the double to `U` is surjective.** -/
theorem borelDoubleHom_surjective : Function.Surjective (borelDoubleHom hq β hβl hβr) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_generator D q, Algebra.adjoin_le_iff]
  rintro _ ⟨i | i | y, rfl⟩
  · exact ⟨Double.includeA ⟨e D q i, e_mem_positiveBorel D q i⟩, by simp⟩
  · exact ⟨Double.includeB ⟨f D q i, f_mem_negativeBorel D q i⟩, by simp⟩
  · exact ⟨Double.includeA ⟨k D q y, k_mem_positiveBorel D q y⟩, by simp⟩

end TauCeti.QuantizedEnvelopingAlgebra
