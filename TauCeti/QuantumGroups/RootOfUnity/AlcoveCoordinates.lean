/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.Alcove
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Recognition
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo.Transport
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Rational

/-!
# The level-`ℓ` alcove in fundamental-weight coordinates

For the pinned simply connected root system of a Dynkin type, a weight is the vector `x` of its
values on the simple coroots, and `⟨x + ρ, β^∨⟩ = ∑ₖ (xₖ + 1) cₖ` for a coroot `β^∨ = ∑ₖ cₖ αₖ^∨`.
So the alcove `C_ℓ` is cut out of the vectors of natural numbers by one linear inequality, with the
coefficients of the highest coroot involved: `θ^∨` if the lacing number divides `ℓ`, and `θ_s^∨` if
not.

## Main results

* `TauCeti.DynkinType.mem_levelAlcove_rationalBase_iff`: the alcove in coordinates, for every type.
* `TauCeti.DynkinType.levelAlcove_B_two_seven`, `ncard_levelAlcove_B_two_seven`: for `B₂` at
  `ℓ = 7`, which the lacing number `2` does not divide, `C_ℓ` is `2 a + b ≤ 3`, with `6` weights.
* `TauCeti.DynkinType.levelAlcove_F4_twentySix`: for `F₄` at `ℓ = 26 = 2 (4 + 9)`, the alcove is
  that of level `k = 4`, namely `2 x₀ + 3 x₁ + 2 x₂ + x₃ ≤ 4`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plates II and VIII.
-/

public section

namespace TauCeti.DynkinType

open _root_.Matrix

section General

variable (t : DynkinType) (ht : t.Valid)

/-- A coroot of the pinned rational root system is evaluated by the dot product. -/
theorem coroot'_rationalRootSystem_apply (i : Fin t.numRoots) (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).coroot' i x =
      ∑ k, x k * ((t.simplyConnectedRootDatum ht).coroot i k : ℚ) := by
  rw [LinearMap.flip_apply, toLinearMap_rationalRootSystem, dotProduct]
  simp only [coroot_rationalRootSystem]

/-- A simple coroot of the pinned rational root system reads off a coordinate. -/
theorem coroot'_rationalRootSystem_simpleIndex (k : Fin t.rank) (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).coroot' (t.simpleIndex ht k) x = x k := by
  rw [LinearMap.flip_apply, toLinearMap_rationalRootSystem, coroot_rationalRootSystem_simpleIndex,
    dotProduct_single, mul_one]

/-- The Weyl vector of the pinned rational root system has every coordinate `1`. -/
theorem weylVector_rationalRootSystem :
    weylVector (t.rationalRootSystem ht) (t.rationalBase ht) = fun _ ↦ 1 := by
  ext k
  exact (coroot'_rationalRootSystem_simpleIndex t ht k _).symm.trans
    (coroot'_weylVector _ _ (simpleIndex_mem_support k))

variable [Nonempty (Fin t.numRoots)]

/-- **The level-`ℓ` alcove in fundamental-weight coordinates**: for the pinned simply connected
root system of a valid Dynkin type, `C_ℓ` consists of the vectors `x` of natural numbers with
`m ∑ₖ (xₖ + 1) cₖ < ℓ` if the lacing number `m` divides `ℓ`, where `cₖ` are the coefficients of
the coroot of the highest root, and with `∑ₖ (xₖ + 1) cₖ < ℓ` otherwise, where `cₖ` are those of the
coroot of the highest short root. -/
theorem mem_levelAlcove_rationalBase_iff {ℓ : ℕ} {x : Fin t.rank → ℚ} :
    x ∈ (t.rationalBase ht).levelAlcove ℓ ↔ (∀ k, ∃ n : ℕ, x k = n) ∧
      if (t.rationalBase ht).lacingNumber ∣ (ℓ : ℤ) then
        ((t.rationalBase ht).lacingNumber : ℚ) * ∑ k, (x k + 1) *
          ((t.simplyConnectedRootDatum ht).coroot (t.rationalBase ht).highestRoot k : ℚ) < ℓ
      else ∑ k, (x k + 1) *
        ((t.simplyConnectedRootDatum ht).coroot (t.rationalBase ht).highestShortRoot k : ℚ) <
          ℓ := by
  rw [RootPairing.Base.mem_levelAlcove_iff]
  simp only [weylVector_rationalRootSystem, coroot'_rationalRootSystem_apply, Pi.add_apply]
  refine and_congr_left fun _ ↦ ⟨fun h k ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa only [← coroot'_rationalRootSystem_apply, coroot'_rationalRootSystem_simpleIndex] using
      h _ (simpleIndex_mem_support k)
  · obtain ⟨k, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
    simpa only [← coroot'_rationalRootSystem_apply, coroot'_rationalRootSystem_simpleIndex] using
      h k

/-- **Recognizing the highest root in coordinates**: for the pinned root system of a valid Dynkin
type, let `c` solve `∑ₘ aₖₘ cₘ = 1` for every row `k` of the Cartan matrix. If `∑ₘ βₘ cₘ` is
largest, among the roots `β` in fundamental-weight coordinates, at the root of index `j`, then that
is the highest root. -/
theorem highestRoot_rationalBase_eq {j : Fin t.numRoots} (c : Fin t.rank → ℚ)
    (hc : ∀ k, ∑ m, (t.cartanMatrix k m : ℚ) * c m = 1)
    (hj : ∀ i, ∑ m, ((t.simplyConnectedRootDatum ht).root i m : ℚ) * c m ≤
      ∑ m, ((t.simplyConnectedRootDatum ht).root j m : ℚ) * c m) :
    (t.rationalBase ht).highestRoot = j := by
  let f : (Fin t.rank → ℚ) →ₗ[ℚ] ℚ := ∑ m, c m • LinearMap.proj m
  have hf (i : Fin t.numRoots) : f ((t.rationalRootSystem ht).root i) =
      ∑ m, ((t.simplyConnectedRootDatum ht).root i m : ℚ) * c m := by
    simp [f, mul_comm]
  refine RootPairing.Base.highestRoot_eq_of_forall_apply_le f (fun i hi ↦ ?_) fun i ↦ ?_
  · obtain ⟨k, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
    rw [hf, ← hc k]
    simp only [root_simpleIndex]
  · rw [hf, hf]
    exact hj i

/-- **Recognizing the highest short root in coordinates**: for the pinned root system of a valid
Dynkin type, if the sum of the coefficients on the simple coroots is largest at the coroot of index
`j`, then `j` is the highest short root. -/
theorem highestShortRoot_rationalBase_eq {j : Fin t.numRoots}
    (hj : ∀ i, ∑ m, (t.simplyConnectedRootDatum ht).coroot i m ≤
      ∑ m, (t.simplyConnectedRootDatum ht).coroot j m) :
    (t.rationalBase ht).highestShortRoot = j := by
  let f : (Fin t.rank → ℚ) →ₗ[ℚ] ℚ := ∑ m, LinearMap.proj m
  refine RootPairing.Base.highestShortRoot_eq_of_forall_apply_le f (fun i hi ↦ ?_) fun i ↦ ?_
  · obtain ⟨k, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
    simp [f]
  · simpa [f] using (Int.cast_le (R := ℚ)).mpr (hj i)

end General

/-! ### `B₂` at `ℓ = 7`

The rank of `B 2` reduces to `2`. The `change` steps below replace sums and quantifiers over
`Fin (B 2).rank` by those over `Fin 2`. -/

section B2

variable (ht : (B 2).Valid)

/-- `B₂` has a root, so that its highest root is defined. -/
instance : Nonempty (Fin (B 2).numRoots) := ⟨b2RootIndex 0⟩

/-- The highest root of `B₂` is `α₀ + 2 α₁`, for the long simple root `α₀` and the short simple root
`α₁`. -/
theorem highestRoot_rationalBase_B_two : ((B 2).rationalBase ht).highestRoot = b2RootIndex 3 := by
  refine highestRoot_rationalBase_eq _ ht ![2, 3 / 2] (fun k ↦ ?_) fun i ↦ ?_
  · change Fin 2 at k
    have h (k m : Fin 2) : CartanMatrix.B 2 k m = !![2, -2; -1, 2] k m := by
      fin_cases k <;> fin_cases m <;> rfl
    refine (Finset.sum_congr rfl fun m _ ↦
      congrArg (fun z : ℤ ↦ (z : ℚ) * (![2, 3 / 2] : Fin 2 → ℚ) m)
        ((congrFun₂ (cartanMatrix_B 2) k m).trans (h k m))).trans ?_
    change ∑ m : Fin 2, _ = _
    fin_cases k <;> norm_num [Fin.sum_univ_two]
  · obtain ⟨a, rfl⟩ := b2RootIndex_surjective i
    rw [root_b2RootIndex, root_b2RootIndex]
    change ∑ m : Fin 2, _ ≤ ∑ m : Fin 2, _
    fin_cases a <;> norm_num [Fin.sum_univ_two, b2Root]

/-- The highest short root of `B₂` is `α₀ + α₁`, for the long simple root `α₀` and the short simple
root `α₁`. -/
theorem highestShortRoot_rationalBase_B_two :
    ((B 2).rationalBase ht).highestShortRoot = b2RootIndex 2 := by
  refine highestShortRoot_rationalBase_eq _ ht fun i ↦ ?_
  obtain ⟨a, rfl⟩ := b2RootIndex_surjective i
  rw [coroot_b2RootIndex, coroot_b2RootIndex]
  change ∑ m : Fin 2, _ ≤ ∑ m : Fin 2, _
  revert a
  decide

/-- The lacing number of `B₂` is `2`. -/
theorem lacingNumber_rationalBase_B_two : ((B 2).rationalBase ht).lacingNumber = 2 := by
  have h (a c : Fin 8) : ((B 2).rationalRootSystem ht).pairingIn ℤ (b2RootIndex a) (b2RootIndex c) =
      b2Root a ⬝ᵥ b2Coroot c := by
    rw [pairingIn_rationalRootSystem, ← pairing_b2RootIndex ht]
    exact RootPairing.algebraMap_pairingIn _ ℤ _ _
  apply RootPairing.Base.lacingNumber_eq_of_pairingIn_eq_mul <;>
    rw [highestRoot_rationalBase_B_two, highestShortRoot_rationalBase_B_two, h]
  · decide
  · rw [h]; decide

/-- **The alcove of `B₂` at `ℓ = 7`** in fundamental-weight coordinates, with the long simple root
first: the lacing number `2` does not divide `7` and `θ_s^∨ = 2 α₀^∨ + α₁^∨`, so the condition is
`2 (a + 1) + (b + 1) < 7`. -/
theorem levelAlcove_B_two_seven :
    ((B 2).rationalBase ht).levelAlcove 7 =
      {x : Fin 2 → ℚ | ∃ a b : ℕ, 2 * a + b ≤ 3 ∧ x = ![(a : ℚ), (b : ℚ)]} := by
  ext x
  rw [mem_levelAlcove_rationalBase_iff, lacingNumber_rationalBase_B_two,
    ite_eq_right (by decide), highestShortRoot_rationalBase_B_two, coroot_b2RootIndex]
  change ((∀ k : Fin 2, _) ∧ ∑ k : Fin 2, _ < _) ↔ _
  rw [Fin.forall_fin_two, Fin.sum_univ_two]
  change _ ↔ ∃ a b : ℕ, 2 * a + b ≤ 3 ∧ x = ![(a : ℚ), (b : ℚ)]
  have h (a b : ℕ) : ((a : ℚ) + 1) * 2 + ((b : ℚ) + 1) * 1 < (7 : ℕ) ↔ 2 * a + b ≤ 3 := by
    rw [← Nat.lt_succ_iff, ← Nat.cast_lt (α := ℚ)]
    push_cast
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨⟨⟨a, ha⟩, b, hb⟩, hx⟩
    refine ⟨a, b, (h a b).mp ?_, ?_⟩
    · simpa [ha, hb, b2Coroot] using hx
    · ext k; fin_cases k <;> simp [ha, hb]
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨⟨⟨a, by simp⟩, b, by simp⟩, by simpa [b2Coroot] using (h a b).mpr hab⟩

/-- **The alcove of `B₂` at `ℓ = 7` has `6` weights.** -/
theorem ncard_levelAlcove_B_two_seven :
    (((B 2).rationalBase ht).levelAlcove 7).ncard = 6 := by
  let f : ℕ × ℕ → Fin 2 → ℚ := fun p ↦ ![(p.1 : ℚ), (p.2 : ℚ)]
  have hf : Function.Injective f := fun p q h ↦ by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [f, cons_val_zero, cons_val_one, Nat.cast_inj] at h0 h1
    exact Prod.ext h0 h1
  have hS : ((B 2).rationalBase ht).levelAlcove 7 =
      f '' ((Finset.range 4 ×ˢ Finset.range 4).filter fun p ↦ 2 * p.1 + p.2 ≤ 3 : Finset _) := by
    rw [levelAlcove_B_two_seven]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Prod.exists, f]
    exact ⟨fun ⟨a, b, h, hx⟩ ↦ ⟨a, b, ⟨⟨by omega, by omega⟩, h⟩, hx.symm⟩,
      fun ⟨a, b, h, hx⟩ ↦ ⟨a, b, h.2, hx.symm⟩⟩
  rw [hS]
  refine (Set.ncard_image_of_injective _ hf).trans ?_
  rw [Set.ncard_coe_finset]
  decide

end B2

/-! ### `F₄` at `ℓ = 26`

The rank of `F4` reduces to `4` and its number of roots to `48`. The `change` steps below replace
sums and quantifiers over `Fin F4.rank` and `Fin F4.numRoots` by those over `Fin 4` and `Fin 48`. -/

section F4

variable (ht : F4.Valid)

/-- `F₄` has a root, so that its highest root is defined. -/
instance : Nonempty (Fin F4.numRoots) := ⟨(0 : Fin 48)⟩

/-- The highest root of `F₄` is the first fundamental weight, of index `23` in the pinned table. -/
theorem highestRoot_rationalBase_F4 :
    (F4.rationalBase ht).highestRoot = ⟨23, by decide⟩ := by
  by_contra h
  have h1 := (F4.rationalBase ht).height_lt_height_highestRoot (Ne.symm h)
  rw [height_rationalBase_F4, height_rationalBase_F4] at h1
  exact (by decide +kernel : ∀ i : Fin 48, ¬ (11 * f4Root 23 0 + 21 * f4Root 23 1 +
    15 * f4Root 23 2 + 8 * f4Root 23 3 < 11 * f4Root i 0 + 21 * f4Root i 1 + 15 * f4Root i 2 +
    8 * f4Root i 3)) _ h1

/-- The highest short root of `F₄` is the fourth fundamental weight, of index `20` in the pinned
table. -/
theorem highestShortRoot_rationalBase_F4 :
    (F4.rationalBase ht).highestShortRoot = ⟨20, by decide⟩ := by
  refine highestShortRoot_rationalBase_eq _ ht ?_
  rw [simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_coroot]
  change ∀ i : Fin 48, ∑ m : Fin 4, f4Coroot i m ≤ ∑ m : Fin 4, f4Coroot 20 m
  decide +kernel

/-- The lacing number of `F₄` is `2`. -/
theorem lacingNumber_rationalBase_F4 : (F4.rationalBase ht).lacingNumber = 2 := by
  have h (i j : Fin F4.numRoots) : (F4.rationalRootSystem ht).pairingIn ℤ i j =
      f4Root i ⬝ᵥ f4Coroot j := by
    rw [pairingIn_rationalRootSystem, simplyConnectedRootDatum_F4]
    exact (RootPairing.algebraMap_pairingIn f4SimplyConnectedRootDatum ℤ i j).trans
      (f4SimplyConnectedRootDatum_pairing i j)
  apply RootPairing.Base.lacingNumber_eq_of_pairingIn_eq_mul <;>
    rw [highestRoot_rationalBase_F4, highestShortRoot_rationalBase_F4, h]
  · decide
  · rw [h]; decide

/-- **The dual Coxeter number of `F₄` is `9`.** -/
theorem dualCoxeterNumber_rationalBase_F4 : (F4.rationalBase ht).dualCoxeterNumber = 9 := by
  have h := (F4.rationalBase ht).coroot'_highestRoot_weylVector
  rw [highestRoot_rationalBase_F4, weylVector_rationalRootSystem, coroot'_rationalRootSystem_apply,
    simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_coroot] at h
  have h8 : ∑ k : Fin 4, (1 : ℚ) * (f4Coroot 23 k : ℚ) = 8 := by
    simp only [one_mul, ← Int.cast_sum]
    exact_mod_cast (by decide : ∑ k : Fin 4, f4Coroot 23 k = 8)
  change ∑ k : Fin 4, (1 : ℚ) * (f4Coroot 23 k : ℚ) = _ at h
  rw [h8] at h
  have h9 : ((F4.rationalBase ht).dualCoxeterNumber : ℚ) = 9 := by linarith
  exact_mod_cast h9

/-- **The alcove of `F₄` at `ℓ = 26` is the one of level `k = 4`**: `26 = 2 (4 + 9)` for the lacing
number `2` and the dual Coxeter number `9`, and `θ^∨ = 2 α₀^∨ + 3 α₁^∨ + 2 α₂^∨ + α₃^∨`. -/
theorem levelAlcove_F4_twentySix :
    (F4.rationalBase ht).levelAlcove 26 = {x : Fin 4 → ℚ | (∀ k, ∃ n : ℕ, x k = n) ∧
      2 * x 0 + 3 * x 1 + 2 * x 2 + x 3 ≤ 4} := by
  refine ((F4.rationalBase ht).levelAlcove_eq_setOf_coroot'_highestRoot_le (k := 4)
    (by rw [lacingNumber_rationalBase_F4, dualCoxeterNumber_rationalBase_F4]; norm_num)).trans ?_
  ext x
  refine and_congr ⟨fun h (k : Fin F4.rank) ↦ ?_, fun h i hi ↦ ?_⟩ ?_
  · obtain ⟨n, hn⟩ := h _ (simpleIndex_mem_support k)
    exact ⟨n, (coroot'_rationalRootSystem_simpleIndex F4 ht k x).symm.trans hn⟩
  · obtain ⟨k, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
    obtain ⟨n, hn⟩ := h k
    exact ⟨n, (coroot'_rationalRootSystem_simpleIndex F4 ht k x).trans hn⟩
  · rw [highestRoot_rationalBase_F4, coroot'_rationalRootSystem_apply, simplyConnectedRootDatum_F4,
      f4SimplyConnectedRootDatum_coroot]
    have h23 : f4Coroot 23 = ![2, 3, 2, 1] := by decide
    change ∑ k : Fin 4, x k * (f4Coroot 23 k : ℚ) ≤ _ ↔ _
    rw [h23, Fin.sum_univ_four]
    simp [mul_comm]

end F4

end TauCeti.DynkinType
