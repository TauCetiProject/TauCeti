/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Tactic.LinearCombination
public import TauCeti.GroupTheory.CoprimeAction.FixedPoints

/-!
# Fixed classes under a coprime action of a nonsolvable group

The comparison of the conjugacy classes of `C = C_Γ(S)` with the `S`-invariant conjugacy classes of
`Γ` (`TauCeti.natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime`)
and the fixed point in an invariant coset
(`TauCeti.exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime`) need `S` or `Γ` solvable, not
both. Here `S = A₅`, which is not solvable, permutes the coordinates of `Γ = 𝔽₇⁵`, written
multiplicatively, of order `7⁵` coprime to `|A₅| = 60`.

* `C` is the line of constant vectors, of `7` elements, since `A₅` is transitive on five points;
  the classes of the abelian `Γ` are its elements, and `Γ` has `7` invariant classes.
* The `S`-invariant subgroup `H = {v | ∑ v_i = 0}` has the `S`-invariant cosets `{∑ v_i = c}`,
  each containing a constant vector, the one with entries `3 c = c / 5`.
* Over `𝔽₅`, where `5 ∣ |A₅|`, the coset `{∑ v_i = 1}` contains no constant vector, since
  `5 c = 0`.
-/

public section

open MulAction Equiv

namespace TauCeti.Examples.GroupTheory.CoprimeActionAlternating

/-- `A₅ = alternatingGroup (Fin 5)`. -/
abbrev A₅ : Type := alternatingGroup (Fin 5)

/-- `(ZMod n)⁵`, written multiplicatively. -/
abbrev Vec (n : ℕ) : Type := Multiplicative (Fin 5 → ZMod n)

/-- `A₅` permutes the coordinates: `(σ • v)_i = v_{σ⁻¹ i}`. -/
instance instMulDistribMulActionVec (n : ℕ) : MulDistribMulAction A₅ (Vec n) where
  smul σ v := Multiplicative.ofAdd fun i ↦ v.toAdd ((σ : Perm (Fin 5))⁻¹ i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

/-- `(σ • v)_i = v_{σ⁻¹ i}`. -/
theorem smul_apply {n : ℕ} (σ : A₅) (v : Vec n) (i : Fin 5) :
    (σ • v).toAdd i = v.toAdd ((σ : Perm (Fin 5))⁻¹ i) :=
  rfl

/-- `C_Γ(A₅)` is the line of constant vectors: a vector fixed by the `3`-cycles `(0 1 2)` and
`(2 3 4)` is constant. -/
theorem mem_fixedPoints_subgroup_iff {n : ℕ} (v : Vec n) :
    v ∈ FixedPoints.subgroup A₅ (Vec n) ↔ ∀ i, v.toAdd i = v.toAdd 0 := by
  rw [FixedPoints.mem_subgroup]
  refine ⟨fun h ↦ ?_, fun h σ ↦ ?_⟩
  · let c₁ : Perm (Fin 5) := swap 0 1 * swap 1 2
    let c₂ : Perm (Fin 5) := swap 2 3 * swap 3 4
    have hc₁ : c₁ ∈ alternatingGroup (Fin 5) := Perm.mem_alternatingGroup.2 (by decide)
    have hc₂ : c₂ ∈ alternatingGroup (Fin 5) := Perm.mem_alternatingGroup.2 (by decide)
    have e₁ (i : Fin 5) : v.toAdd (c₁⁻¹ i) = v.toAdd i :=
      congrFun (congrArg Multiplicative.toAdd (h ⟨c₁, hc₁⟩)) i
    have e₂ (i : Fin 5) : v.toAdd (c₂⁻¹ i) = v.toAdd i :=
      congrFun (congrArg Multiplicative.toAdd (h ⟨c₂, hc₂⟩)) i
    have h1 := e₁ 1
    have h2 := e₁ 2
    have h3 := e₂ 3
    have h4 := e₂ 4
    rw [show c₁⁻¹ 1 = 0 by decide] at h1
    rw [show c₁⁻¹ 2 = 1 by decide] at h2
    rw [show c₂⁻¹ 3 = 2 by decide] at h3
    rw [show c₂⁻¹ 4 = 3 by decide] at h4
    intro i
    fin_cases i
    · rfl
    · exact h1.symm
    · exact (h1.trans h2).symm
    · exact (h1.trans (h2.trans h3)).symm
    · exact (h1.trans (h2.trans (h3.trans h4))).symm
  · ext i
    simp only [smul_apply]
    rw [h ((σ : Perm (Fin 5))⁻¹ i), h i]

/-- The sum of the coordinates, `(ZMod n)⁵ → ZMod n`. -/
def sumHom (n : ℕ) : (Fin 5 → ZMod n) →+ ZMod n where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

/-- The `A₅`-invariant subgroup `H = {v | ∑ v_i = 0}` of `(ZMod n)⁵`. -/
def sumZero (n : ℕ) : Subgroup (Vec n) :=
  (AddMonoidHom.toMultiplicative (sumHom n)).ker

/-- `v ∈ H` exactly when the coordinates of `v` sum to `0`. -/
theorem mem_sumZero {n : ℕ} (v : Vec n) : v ∈ sumZero n ↔ ∑ i, v.toAdd i = 0 := by
  rw [sumZero, MonoidHom.mem_ker, AddMonoidHom.toMultiplicative_apply_apply, ofAdd_eq_one]
  rfl

/-- `H` is `A₅`-invariant. -/
theorem smul_mem_sumZero {n : ℕ} (σ : A₅) {v : Vec n} (hv : v ∈ sumZero n) :
    σ • v ∈ sumZero n := by
  rw [mem_sumZero] at hv ⊢
  simp only [smul_apply]
  rw [Equiv.sum_comp ((σ : Perm (Fin 5))⁻¹) v.toAdd, hv]

/-- Every coset of `H` is `A₅`-invariant: `g⁻¹ (σ • g) ∈ H`. -/
theorem inv_mul_smul_mem_sumZero {n : ℕ} (σ : A₅) (g : Vec n) : g⁻¹ * (σ • g) ∈ sumZero n := by
  rw [mem_sumZero]
  change ∑ i, (-g.toAdd i + g.toAdd ((σ : Perm (Fin 5))⁻¹ i)) = 0
  rw [Finset.sum_add_distrib, Equiv.sum_comp ((σ : Perm (Fin 5))⁻¹) g.toAdd, Finset.sum_neg_distrib,
    neg_add_cancel]

/-! ### Over `𝔽₇`: `|A₅| = 60` is coprime to `|𝔽₇⁵| = 7⁵` -/

/-- `|A₅| = 60` is coprime to `|𝔽₇⁵| = 7⁵`. -/
theorem coprime_card : Nat.Coprime (Nat.card A₅) (Nat.card (Vec 7)) := by
  rw [nat_card_alternatingGroup, Nat.card_fin,
    Nat.card_congr (Multiplicative.toAdd : Vec 7 ≃ (Fin 5 → ZMod 7)), Nat.card_fun, Nat.card_zmod,
    Nat.card_fin]
  decide

/-- The constant vectors of `𝔽₇⁵` are in bijection with `𝔽₇`. -/
def fixedPointsEquiv : FixedPoints.subgroup A₅ (Vec 7) ≃ ZMod 7 where
  toFun v := (v : Vec 7).toAdd 0
  invFun c := ⟨Multiplicative.ofAdd fun _ ↦ c, (mem_fixedPoints_subgroup_iff _).2 fun _ ↦ rfl⟩
  left_inv v := Subtype.ext <| funext fun i ↦ ((mem_fixedPoints_subgroup_iff _).1 v.property i).symm
  right_inv _ := rfl

/-- **`𝔽₇⁵` has `7` invariant conjugacy classes under `A₅`**, as many as the `7` classes of the
line `C` of constant vectors, although `A₅` is not solvable: `𝔽₇⁵` is abelian. -/
example : Nat.card {K : ConjClasses (Vec 7) //
    ∀ s : A₅, MulDistribMulAction.toMulAut A₅ (Vec 7) s • K = K} = 7 := by
  rw [← natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime
    coprime_card (Or.inr (Group.isSolvable_of_comm mul_comm))]
  refine ((Nat.card_congr (Equiv.ofBijective ConjClasses.mk ⟨fun x y hxy ↦ ?_,
    ConjClasses.mk_surjective⟩)).symm.trans (Nat.card_congr fixedPointsEquiv)).trans
    (Nat.card_zmod 7)
  exact isConj_iff_eq.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hxy)

/-- **Each invariant coset of `H = {∑ v_i = 0}` meets `C`**, by the coprime theorem (`H` is
abelian, hence solvable). -/
example (g : Vec 7) : ∃ c ∈ FixedPoints.subgroup A₅ (Vec 7), g⁻¹ * c ∈ sumZero 7 :=
  exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime coprime_card
    (Or.inr (Group.isSolvable_of_comm mul_comm)) (fun σ _ hv ↦ smul_mem_sumZero σ hv)
    fun σ ↦ inv_mul_smul_mem_sumZero σ g

/-- **The constant vector in the coset `{∑ v_i = c}` has entries `3 c = c / 5`.** -/
example (g : Vec 7) :
    g⁻¹ * Multiplicative.ofAdd (fun _ ↦ 3 * ∑ i, g.toAdd i) ∈ sumZero 7 := by
  rw [mem_sumZero]
  change ∑ i, (-g.toAdd i + 3 * ∑ j, g.toAdd j) = 0
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h14 : (14 : ZMod 7) = 0 := by decide
  push_cast
  linear_combination (∑ j, g.toAdd j) * h14

/-! ### Over `𝔽₅`, where `5` divides `|A₅|` -/

/-- **Over `𝔽₅` the invariant coset `{∑ v_i = 1}` contains no constant vector**, since the
coordinates of a constant vector sum to `5 c = 0`; the coset is invariant like every coset of `H`,
but `5` divides `|A₅| = 60`. -/
example : ¬ ∃ c ∈ FixedPoints.subgroup A₅ (Vec 5),
    (Multiplicative.ofAdd (Pi.single 0 1) : Vec 5)⁻¹ * c ∈ sumZero 5 := by
  rintro ⟨c, hc, h⟩
  rw [mem_fixedPoints_subgroup_iff] at hc
  rw [mem_sumZero] at h
  change ∑ i, (-(Pi.single 0 1 : Fin 5 → ZMod 5) i + c.toAdd i) = 0 at h
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_pi_single'] at h
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mem_univ,
    ite_true] at h
  revert h
  generalize c.toAdd 0 = x
  revert x
  decide

end TauCeti.Examples.GroupTheory.CoprimeActionAlternating
