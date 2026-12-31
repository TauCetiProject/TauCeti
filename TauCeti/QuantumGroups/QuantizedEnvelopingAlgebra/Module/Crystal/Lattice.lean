/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Operators
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
public import TauCeti.RepresentationTheory.Crystal.Basis.ResidueClass

/-!
# Kashiwara's lattice `L(λ)` of `V(λ)` and the set `B(λ)`

Let `q` be generic in a field `K`, and let `O` be a commutative ring with a map to `K`; in the
theory of crystal bases, `K` is the field of rational functions in `q` and `O` is the ring of those
regular at `q = 0`. Kashiwara's lattice `L(λ)` (`crystalLattice`) is the `O`-span of the vectors
`𝐟_(i₁) ⋯ 𝐟_(iₗ) u_λ` of `V(λ)`, where the `𝐟ᵢ` are Kashiwara's lowering operators (`kashiwaraF`,
usually written as `fᵢ` with a tilde). It is the smallest `O`-submodule of `V(λ)` that contains the
highest vector `u_λ` and is stable under every `𝐟ᵢ`, and it is the sum of its intersections with the
weight spaces, which are finitely generated. If `O` is a valuation ring contained in `K`, then
`L(λ)` is a free `O`-module.

If `O` is a local ring with maximal ideal `𝔪`, then `B(λ)` (`crystalClasses`) is the set of the
nonzero classes of the vectors `𝐟_(i₁) ⋯ 𝐟_(iₗ) u_λ` in `L(λ) / 𝔪 L(λ)`. It spans this quotient, and
each `𝐟ᵢ` maps it to itself, up to zero.

For `O` the ring of rational functions regular at `q = 0`, Kashiwara proved, by his grand loop,
that `L(λ)` is a crystal lattice of `V(λ)`, and that `B(λ)` is a crystal basis: it is a basis of
`L(λ) / q L(λ)`, and it is stable up to zero under the raising operators too. These two statements
are not proved here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.crystalLattice`: the lattice `L(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.crystalClasses`: the set `B(λ)` in `L(λ) / 𝔪 L(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.highestVector_mem_crystalLattice`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraF_mem_crystalLattice`: `u_λ ∈ L(λ)`, and `L(λ)` is
  stable under the `𝐟ᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.crystalLattice_le`: `L(λ)` is the smallest such submodule.
* `quantumDividedPower_normalizedF_smul_highestVector_mem_crystalLattice`, in the same namespace:
  `fᵢ^(n) u_λ ∈ L(λ)`, where `fᵢ = Fᵢ Kᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.crystalLattice_le_iSup_inf_weightSpace`: `L(λ)` is the sum of
  the `L(λ) ∩ V(λ)_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.fg_crystalLattice_inf_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.crystalLattice_inf_weightSpace_self`: the `L(λ) ∩ V(λ)_μ` are
  finitely generated, and `L(λ) ∩ V(λ)_λ = O u_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.free_crystalLattice`: `L(λ)` is free over a valuation ring
  that embeds into `K`.
* `TauCeti.QuantizedEnvelopingAlgebra.span_crystalClasses`,
  `TauCeti.QuantizedEnvelopingAlgebra.mk_highestVector_mem_crystalClasses`,
  `TauCeti.QuantizedEnvelopingAlgebra.mk_kashiwaraF_mem_crystalClasses`: `B(λ)` spans
  `L(λ) / 𝔪 L(λ)`, contains the class of `u_λ` for `λ` dominant, and is stable under the `𝐟ᵢ` up to
  zero.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), (3.3.1).
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.4.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

section Lattice

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} (hq : IsGenericQuantumParameter q)
  (O : Type*) [CommSemiring O] [Algebra O K] (lam : X)

/-- Kashiwara's lowering operators `𝐟ⱼ` on `V(λ)`, for generic `q`. -/
local notation "𝐟" => fun j => kashiwaraF D q (IrreducibleIntegrable D q lam) j
  (IsIntegrable.isIntegrableAlong (isIntegrable_irreducibleIntegrable hq) (singleton j))
  (hq.pow (D.symmetrizer_pos j))

/-- **Kashiwara's lattice `L(λ)`**: the `O`-span of the vectors `𝐟_(i₁) ⋯ 𝐟_(iₗ) u_λ` of `V(λ)`,
where the `𝐟ᵢ` are Kashiwara's lowering operators (`kashiwaraF`) and `u_λ` is the highest vector.
-/
noncomputable def crystalLattice : Submodule O (IrreducibleIntegrable D q lam) :=
  wordLattice O 𝐟 (highestVector D q lam)

theorem crystalLattice_def :
    crystalLattice D hq O lam = wordLattice O 𝐟 (highestVector D q lam) := (rfl)

variable {D O lam}

include hq in
/-- The divided powers of `fᵢ` on the highest vector of `V(λ)` are nonzero precisely through
degree `⟨λ, hᵢ⟩`. -/
@[simp] theorem quantumDividedPower_normalizedF_smul_highestVector_ne_zero_iff
    (hlam : D.IsDominant lam) (i : ι) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n •
      highestVector D q lam ≠ 0 ↔ (n : ℤ) ≤ D.coweight lam i := by
  have hlen := Int.toNat_of_nonneg (D.isDominant_iff.mp hlam i)
  have hs := ((isIntegrable_irreducibleIntegrable (lam := lam) hq).isIntegrableAlong {i})
    |>.isOperatorString_kashiwara (hq.pow (D.symmetrizer_pos i)) highestVector_mem_weightSpace
      (e_smul_highestVector i) (by rw [← D.coweight_def]; exact hlen.symm :
        D.pairing lam (D.coroot i) = (D.coweight lam i).toNat)
  have hz := hs.pow_left_apply_mem_iff (S := {0}) (k := n) (n := 0) rfl
    (by simp [Set.MapsTo]) (by simp [highestVector_ne_zero hq.ne_zero hlam])
  rw [hs.pow_left_apply_zero, Set.mem_singleton_iff, zero_add] at hz
  rw [ne_eq, hz, not_lt]
  omega

@[simp]
theorem highestVector_mem_crystalLattice : highestVector D q lam ∈ crystalLattice D hq O lam :=
  mem_wordLattice_self

/-- `L(λ)` is stable under Kashiwara's lowering operators. -/
theorem kashiwaraF_mem_crystalLattice (i : ι) {x : IrreducibleIntegrable D q lam}
    (hx : x ∈ crystalLattice D hq O lam) :
    kashiwaraF D q (IrreducibleIntegrable D q lam) i
        ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {i})
        (hq.pow (D.symmetrizer_pos i)) x ∈ crystalLattice D hq O lam :=
  apply_mem_wordLattice (F := 𝐟) i hx

/-- `L(λ)` is contained in every `O`-submodule which contains `u_λ` and is stable under
Kashiwara's lowering operators. -/
theorem crystalLattice_le {N : Submodule O (IrreducibleIntegrable D q lam)}
    (hu : highestVector D q lam ∈ N)
    (hN : ∀ i, ∀ x ∈ N, kashiwaraF D q (IrreducibleIntegrable D q lam) i
      ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {i})
      (hq.pow (D.symmetrizer_pos i)) x ∈ N) :
    crystalLattice D hq O lam ≤ N :=
  wordLattice_le hu hN

/-- The vectors `fᵢ^(n) u_λ = 𝐟ᵢⁿ u_λ`, where `fᵢ = Fᵢ Kᵢ`, lie in `L(λ)`. -/
theorem quantumDividedPower_normalizedF_smul_highestVector_mem_crystalLattice (i : ι) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • highestVector D q lam ∈
      crystalLattice D hq O lam := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← kashiwaraF_quantumDividedPower_smul _ _ (e_smul_highestVector i)]
    exact kashiwaraF_mem_crystalLattice hq i ih

/-- `L(λ)` is the sum of its intersections with the weight spaces of `V(λ)`. -/
theorem crystalLattice_le_iSup_inf_weightSpace :
    crystalLattice D hq O lam ≤ ⨆ μ, crystalLattice D hq O lam ⊓
      (weightSpace D q (IrreducibleIntegrable D q lam) μ).restrictScalars O :=
  wordLattice_le_iSup_inf highestVector_mem_weightSpace fun i μ =>
    ⟨μ - D.root i, fun _ hx => kashiwaraF_mem_weightSpace _ _ hx⟩

section Ring

variable {O : Type*} [CommRing O] [Algebra O K]

/-- For a commutative ring `O`, the intersection of `L(λ)` with a weight space of `V(λ)` is a
finitely generated `O`-module. -/
theorem fg_crystalLattice_inf_weightSpace (μ : X) : (crystalLattice D hq O lam ⊓
    (weightSpace D q (IrreducibleIntegrable D q lam) μ).restrictScalars O).FG := by
  rw [crystalLattice_def]
  exact fg_wordLattice_inf (F := 𝐟) (α := fun i => -D.root i) (iSupIndep_weightSpace hq)
    D.linearIndependent_root.neg (fun _ => isHomogeneous_kashiwaraF _ _)
    highestVector_mem_weightSpace μ

/-- For a commutative ring `O`, `L(λ) ∩ V(λ)_λ = O u_λ`. -/
theorem crystalLattice_inf_weightSpace_self : crystalLattice D hq O lam ⊓
    (weightSpace D q (IrreducibleIntegrable D q lam) lam).restrictScalars O =
      Submodule.span O {highestVector D q lam} := by
  rw [crystalLattice_def]
  exact wordLattice_inf_eq_span_singleton (F := 𝐟) (α := fun i => -D.root i)
    (iSupIndep_weightSpace hq) D.linearIndependent_root.neg
    (fun _ => isHomogeneous_kashiwaraF _ _)
    highestVector_mem_weightSpace

/-- If `O` is a valuation ring that embeds into `K`, then `L(λ)` is a free `O`-module. -/
theorem free_crystalLattice [IsDomain O] [ValuationRing O] [FaithfulSMul O K] :
    Module.Free O (crystalLattice D hq O lam) := by
  have : Module.IsTorsionFree O (IrreducibleIntegrable D q lam) := .trans_faithfulSMul O K _
  rw [crystalLattice_def]
  exact free_wordLattice (F := 𝐟) (α := fun i => -D.root i) (iSupIndep_weightSpace hq)
    D.linearIndependent_root.neg (fun _ => isHomogeneous_kashiwaraF _ _)
    highestVector_mem_weightSpace

end Ring

end Lattice

/-! ### The set `B(λ)` -/

section Classes

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} (hq : IsGenericQuantumParameter q)
  (O : Type*) [CommRing O] [IsLocalRing O] [Algebra O K] (lam : X)

/-- Kashiwara's lowering operators `𝐟ⱼ` on `V(λ)`, for generic `q`. -/
local notation "𝐟" => fun j => kashiwaraF D q (IrreducibleIntegrable D q lam) j
  (IsIntegrable.isIntegrableAlong (isIntegrable_irreducibleIntegrable hq) (singleton j))
  (hq.pow (D.symmetrizer_pos j))

/-- **Kashiwara's set `B(λ)`**: the nonzero classes in `L(λ) / 𝔪 L(λ)` of the vectors
`𝐟_(i₁) ⋯ 𝐟_(iₗ) u_λ`, where `𝔪` is the maximal ideal of the local ring `O` and the `𝐟ᵢ` are
Kashiwara's lowering operators (`kashiwaraF`). -/
noncomputable def crystalClasses : Set (crystalLattice D hq O lam ⧸
    (IsLocalRing.maximalIdeal O • ⊤ : Submodule O (crystalLattice D hq O lam))) :=
  wordResidueClasses 𝐟 (highestVector D q lam) (crystalLattice D hq O lam)

theorem crystalClasses_def : crystalClasses D hq O lam =
    wordResidueClasses 𝐟 (highestVector D q lam) (crystalLattice D hq O lam) := (rfl)

variable {D lam O}

theorem mem_crystalClasses {b : crystalLattice D hq O lam ⧸
    (IsLocalRing.maximalIdeal O • ⊤ : Submodule O (crystalLattice D hq O lam))} :
    b ∈ crystalClasses D hq O lam ↔ b ≠ 0 ∧
      ∃ (w : List ι) (h : (w.map 𝐟).prod (highestVector D q lam) ∈ crystalLattice D hq O lam),
        Submodule.Quotient.mk ⟨_, h⟩ = b := by
  rw [crystalClasses_def]
  exact mem_wordResidueClasses

@[simp]
theorem zero_notMem_crystalClasses : 0 ∉ crystalClasses D hq O lam := by
  rw [crystalClasses_def]
  exact zero_notMem_wordResidueClasses

/-- `B(λ)` spans `L(λ) / 𝔪 L(λ)`. -/
theorem span_crystalClasses :
    Submodule.span (O ⧸ IsLocalRing.maximalIdeal O) (crystalClasses D hq O lam) = ⊤ := by
  rw [crystalClasses_def]
  exact span_wordResidueClasses (crystalLattice_def ..)

/-- For `λ` dominant, the class of `u_λ` lies in `B(λ)`. -/
@[simp]
theorem mk_highestVector_mem_crystalClasses (hlam : D.IsDominant lam) :
    Submodule.Quotient.mk ⟨_, highestVector_mem_crystalLattice hq⟩ ∈ crystalClasses D hq O lam := by
  rw [crystalClasses_def]
  exact iSupIndep.mk_self_mem_wordResidueClasses (F := 𝐟) (α := fun i => -D.root i)
    (iSupIndep_weightSpace hq) D.linearIndependent_root.neg
    (fun _ => isHomogeneous_kashiwaraF _ _)
    highestVector_mem_weightSpace (highestVector_ne_zero hq.ne_zero hlam) (crystalLattice_def ..)

/-- If the class of `x ∈ L(λ)` lies in `B(λ)`, then so does the class of `𝐟ᵢ x`, unless
`𝐟ᵢ x ∈ 𝔪 L(λ)`. -/
theorem mk_kashiwaraF_mem_crystalClasses (i : ι) {x : IrreducibleIntegrable D q lam}
    (hx : x ∈ crystalLattice D hq O lam)
    (h : Submodule.Quotient.mk ⟨x, hx⟩ ∈ crystalClasses D hq O lam)
    (hi : kashiwaraF D q (IrreducibleIntegrable D q lam) i
        ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {i})
        (hq.pow (D.symmetrizer_pos i)) x ∉
      IsLocalRing.maximalIdeal O • crystalLattice D hq O lam) :
    Submodule.Quotient.mk ⟨_, kashiwaraF_mem_crystalLattice hq i hx⟩ ∈
      crystalClasses D hq O lam := by
  rw [crystalClasses_def] at h ⊢
  exact mk_apply_mem_wordResidueClasses (F := 𝐟)
    (fun j _ hy => kashiwaraF_mem_crystalLattice hq j hy) i hx h hi

/-- The highest weight part of `B(λ)` consists exactly of the class of `u_λ`. -/
theorem mk_mem_crystalClasses_iff_of_mem_weightSpace_self (hlam : D.IsDominant lam)
    {x : IrreducibleIntegrable D q lam} (hx : x ∈ crystalLattice D hq O lam)
    (hxlam : x ∈ weightSpace D q (IrreducibleIntegrable D q lam) lam) :
    Submodule.Quotient.mk ⟨x, hx⟩ ∈ crystalClasses D hq O lam ↔
      (Submodule.Quotient.mk ⟨x, hx⟩ : crystalLattice D hq O lam ⧸
        (IsLocalRing.maximalIdeal O • ⊤ : Submodule O (crystalLattice D hq O lam))) =
      Submodule.Quotient.mk ⟨_, highestVector_mem_crystalLattice hq⟩ := by
  rw [crystalClasses_def]
  exact iSupIndep.mk_mem_wordResidueClasses_iff_of_mem_self (F := 𝐟) (iSupIndep_weightSpace hq)
    D.linearIndependent_root.neg (fun _ => isHomogeneous_kashiwaraF _ _)
    highestVector_mem_weightSpace (highestVector_ne_zero hq.ne_zero hlam)
    (crystalLattice_def ..) hx hxlam

/-- In weight `λ - n αᵢ`, the only possible member of `B(λ)` is the class of
`fᵢ^(n) u_λ`, and it occurs exactly for `n ≤ ⟨λ, hᵢ⟩`. -/
theorem mk_mem_crystalClasses_iff_of_mem_weightSpace_sub_nsmul_root
    (hlam : D.IsDominant lam) (i : ι) (n : ℕ) {x : IrreducibleIntegrable D q lam}
    (hx : x ∈ crystalLattice D hq O lam)
    (hxμ : x ∈ weightSpace D q (IrreducibleIntegrable D q lam) (lam - n • D.root i)) :
    Submodule.Quotient.mk ⟨x, hx⟩ ∈ crystalClasses D hq O lam ↔
      (n : ℤ) ≤ D.coweight lam i ∧
      (Submodule.Quotient.mk ⟨x, hx⟩ : crystalLattice D hq O lam ⧸
        (IsLocalRing.maximalIdeal O • ⊤ : Submodule O (crystalLattice D hq O lam))) =
      Submodule.Quotient.mk
        ⟨_, quantumDividedPower_normalizedF_smul_highestVector_mem_crystalLattice hq i n⟩ := by
  rw [crystalClasses_def, iSupIndep.mk_mem_wordResidueClasses_iff_of_mem_add_nsmul
    (u := fun m => quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) m •
      highestVector D q lam)
    (iSupIndep_weightSpace hq) D.linearIndependent_root.neg
    (fun _ => isHomogeneous_kashiwaraF _ _) highestVector_mem_weightSpace
    (crystalLattice_def ..) i (by simp)
    (kashiwaraF_quantumDividedPower_smul _ _ (e_smul_highestVector i)) n hx
    (by simpa [sub_eq_add_neg] using hxμ),
    quantumDividedPower_normalizedF_smul_highestVector_ne_zero_iff hq hlam,
    eq_comm, Submodule.Quotient.eq, Submodule.mem_smul_top_iff]
  simp

/-- The class of `fᵢ^(n) u_λ` survives precisely along the highest weight string. -/
@[simp]
theorem mk_quantumDividedPower_normalizedF_smul_highestVector_mem_crystalClasses_iff
    (hlam : D.IsDominant lam) (i : ι) (n : ℕ) :
    Submodule.Quotient.mk
      ⟨_, quantumDividedPower_normalizedF_smul_highestVector_mem_crystalLattice hq i n⟩ ∈
        crystalClasses D hq O lam ↔ (n : ℤ) ≤ D.coweight lam i := by
  rw [mk_mem_crystalClasses_iff_of_mem_weightSpace_sub_nsmul_root hq hlam i n _ ?_]
  · simp
  · rw [quantumDividedPower_normalizedF_smul i highestVector_mem_weightSpace]
    exact Submodule.smul_mem _ _ (quantumDividedPower_f_smul_mem_weightSpace
      highestVector_mem_weightSpace i n _)

end Classes

end TauCeti.QuantizedEnvelopingAlgebra
