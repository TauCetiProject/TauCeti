/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.MassFormula.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.NumberTheory.LocalField.EtaleMassFormula.SubfieldCount
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Discriminant weights of Galois actions

For an action of `Gal(SeparableClosure K / K)`, `TauCeti.orbitDiscriminantExponent` adds the
discriminant exponents of the fields fixed by point stabilizers, one per orbit. Conjugate
stabilizers have isomorphic fixed fields, so the summands do not depend on the representatives.
This is the discriminant weight used to count finite étale algebras by their Galois sets.

The weight is invariant under equivariant bijections and additive on disjoint unions with
finitely many orbits. On a finite set it is a sum over points, each weighted by the inverse size of
its orbit (`TauCeti.orbitDiscriminantExponent_eq_sum_div`). For a transitive nonempty action it is
the discriminant exponent of any point's fixed field; for a trivial action it is zero. No continuity
is required for the definition or for these results: the subextension discriminant exponent is
already totalized to zero on infinite extensions. The finite-support sum is likewise zero if
infinitely many orbits have nonzero weight.

The exception is the tower bound `TauCeti.mul_orbitDiscriminantExponent_le`: along an equivariant
map of finite sets whose source has open point stabilizers and whose fibres have at least `m`
points, the weight grows by a factor of at least `m`, by the tower law for discriminants.

`TauCeti.subgroupOrbitDiscriminantExponent` is the same weight for an action of a subgroup of
`Gal(SeparableClosure K / K)`, still measured over `K`; it weighs Galois sets over an intermediate
field.

## References

* M. Bhargava, *Mass formulae for extensions of local fields, and conjectures on the density of
  number field discriminants*, IMRN **2007**, rnm052, §2.
* K. S. Kedlaya, *Mass formulas for local Galois representations*, IMRN **2007**, rnm021.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MulAction

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {X Y : Type*} [MulAction Gal(SeparableClosure K/K) X]
  [MulAction Gal(SeparableClosure K/K) Y]

/-- Translating a point does not change the discriminant exponent of its stabilizer's fixed
field, since the two fixed fields are conjugate. -/
@[simp]
theorem discriminantExponent_fixedField_stabilizer_smul
    (σ : Gal(SeparableClosure K/K)) (x : X) :
    (IntermediateField.fixedField
      (stabilizer Gal(SeparableClosure K/K) (σ • x))).discriminantExponent =
        (IntermediateField.fixedField
          (stabilizer Gal(SeparableClosure K/K) x)).discriminantExponent :=
  IntermediateField.discriminantExponent_eq_of_algEquiv (fixedFieldStabilizerSmulEquiv K σ x)

/-- The summand of an orbit can be computed at any point in that orbit. -/
theorem discriminantExponent_fixedField_stabilizer_out
    {ω : orbitRel.Quotient Gal(SeparableClosure K/K) X} {x : X}
    (hx : (Quotient.mk'' x : orbitRel.Quotient Gal(SeparableClosure K/K) X) = ω) :
    (IntermediateField.fixedField
      (stabilizer Gal(SeparableClosure K/K) ω.out)).discriminantExponent =
        (IntermediateField.fixedField
          (stabilizer Gal(SeparableClosure K/K) x)).discriminantExponent :=
  apply_fixedField_stabilizer_out K IntermediateField.discriminantExponent_eq_of_algEquiv hx

private theorem discriminantExponent_fixedField_stabilizer_out_of_injective
    (f : X → Y) (hf : Function.Injective f)
    (he : ∀ (σ : Gal(SeparableClosure K/K)) (x : X), f (σ • x) = σ • f x)
    {ω : orbitRel.Quotient Gal(SeparableClosure K/K) Y} {x : X}
    (hx : (Quotient.mk'' (f x) : orbitRel.Quotient Gal(SeparableClosure K/K) Y) = ω) :
    (IntermediateField.fixedField
      (stabilizer Gal(SeparableClosure K/K) ω.out)).discriminantExponent =
        (IntermediateField.fixedField
          (stabilizer Gal(SeparableClosure K/K) x)).discriminantExponent :=
  apply_fixedField_stabilizer_out_of_injective K
    IntermediateField.discriminantExponent_eq_of_algEquiv f hf he hx

/-- The sum of the discriminant exponents of the fixed fields of point stabilizers, one per
orbit. An infinite fixed field contributes zero; infinitely many nonzero summands give a total
of zero. -/
def orbitDiscriminantExponent (X : Type*) [MulAction Gal(SeparableClosure K/K) X] : ℕ :=
  ∑ᶠ ω : orbitRel.Quotient Gal(SeparableClosure K/K) X,
    (IntermediateField.fixedField (stabilizer Gal(SeparableClosure K/K) ω.out)).discriminantExponent

/-- The defining finite-support sum for the orbit discriminant exponent. -/
theorem orbitDiscriminantExponent_def :
    orbitDiscriminantExponent K X =
      ∑ᶠ ω : orbitRel.Quotient Gal(SeparableClosure K/K) X,
        (IntermediateField.fixedField
          (stabilizer Gal(SeparableClosure K/K) ω.out)).discriminantExponent :=
  (rfl)

/-- Any choice of one point per orbit gives the same discriminant weight. -/
theorem orbitDiscriminantExponent_eq_finsum
    (s : orbitRel.Quotient Gal(SeparableClosure K/K) X → X)
    (hs : ∀ ω, (Quotient.mk'' (s ω) : orbitRel.Quotient Gal(SeparableClosure K/K) X) = ω) :
    orbitDiscriminantExponent K X =
      ∑ᶠ ω, (IntermediateField.fixedField
        (stabilizer Gal(SeparableClosure K/K) (s ω))).discriminantExponent := by
  exact finsum_congr fun ω ↦ discriminantExponent_fixedField_stabilizer_out K (hs ω)

/-- An equivariant bijection preserves the orbit discriminant exponent. -/
theorem orbitDiscriminantExponent_eq_of_equiv (e : X ≃ Y)
    (he : ∀ (σ : Gal(SeparableClosure K/K)) (x : X), e (σ • x) = σ • e x) :
    orbitDiscriminantExponent K X = orbitDiscriminantExponent K Y := by
  let E := MulAction.orbitRelQuotientCongr (MulEquiv.refl Gal(SeparableClosure K/K)) e he
  rw [orbitDiscriminantExponent_def, orbitDiscriminantExponent_def, ← finsum_comp_equiv E]
  apply finsum_congr
  intro ω
  have hE : (Quotient.mk'' (e ω.out) : orbitRel.Quotient Gal(SeparableClosure K/K) Y) = E ω := by
    rw [← MulAction.orbitRelQuotientCongr_mk (MulEquiv.refl _) e he, Quotient.out_eq']
  exact (discriminantExponent_fixedField_stabilizer_out_of_injective K e e.injective he hE).symm

/-- A transitive action has the discriminant exponent of the fixed field of any point
stabilizer. The point supplies nonemptiness. -/
theorem orbitDiscriminantExponent_of_isPretransitive
    [MulAction.IsPretransitive Gal(SeparableClosure K/K) X] (x : X) :
    orbitDiscriminantExponent K X =
      (IntermediateField.fixedField
        (stabilizer Gal(SeparableClosure K/K) x)).discriminantExponent := by
  have : Nonempty X := ⟨x⟩
  let := ((MulAction.pretransitive_iff_unique_quotient_of_nonempty
    Gal(SeparableClosure K/K) X).mp inferInstance).some
  rw [orbitDiscriminantExponent_def, finsum_eq_single _ (Quotient.mk'' x)
    (fun ω hω ↦ (hω (Subsingleton.elim _ _)).elim)]
  exact discriminantExponent_fixedField_stabilizer_out K rfl

/-- The coset action has the discriminant exponent of the subgroup's fixed field. In particular,
this computes the weight of a transitive Galois set presented by an open subgroup. -/
@[simp]
theorem orbitDiscriminantExponent_quotient (H : Subgroup Gal(SeparableClosure K/K)) :
    orbitDiscriminantExponent K (Gal(SeparableClosure K/K) ⧸ H) =
      (IntermediateField.fixedField H).discriminantExponent := by
  rw [orbitDiscriminantExponent_of_isPretransitive K
    ((1 : Gal(SeparableClosure K/K)) : Gal(SeparableClosure K/K) ⧸ H), stabilizer_quotient]

/-- Every trivial action has zero discriminant weight, including actions on empty or infinite
sets. -/
theorem orbitDiscriminantExponent_of_trivial
    (htriv : ∀ (σ : Gal(SeparableClosure K/K)) (x : X), σ • x = x) :
    orbitDiscriminantExponent K X = 0 := by
  have hstab (x : X) : stabilizer Gal(SeparableClosure K/K) x = ⊤ := by
    ext σ
    simp [mem_stabilizer_iff, htriv]
  simp [orbitDiscriminantExponent_def, hstab, InfiniteGalois.fixedField_bot]

/-- Actions on an empty or one-point set have zero weight. -/
@[simp]
theorem orbitDiscriminantExponent_of_subsingleton [Subsingleton X] :
    orbitDiscriminantExponent K X = 0 :=
  orbitDiscriminantExponent_of_trivial K fun _ _ ↦ Subsingleton.elim _ _

/-- Discriminant weight is additive on disjoint unions with finitely many orbits. Finiteness
prevents the infinite-support junk value from interfering with additivity. -/
@[simp]
theorem orbitDiscriminantExponent_sum
    [Finite (orbitRel.Quotient Gal(SeparableClosure K/K) X)]
    [Finite (orbitRel.Quotient Gal(SeparableClosure K/K) Y)] :
    orbitDiscriminantExponent K (X ⊕ Y) =
      orbitDiscriminantExponent K X + orbitDiscriminantExponent K Y := by
  classical
  let := Fintype.ofFinite (orbitRel.Quotient Gal(SeparableClosure K/K) X)
  let := Fintype.ofFinite (orbitRel.Quotient Gal(SeparableClosure K/K) Y)
  let E := MulAction.orbitRelQuotientSumEquiv
    (G := Gal(SeparableClosure K/K)) (X := X) (Y := Y)
  rw [orbitDiscriminantExponent_def, ← finsum_comp_equiv E.symm,
    finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [orbitDiscriminantExponent_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun ω _ ↦
      discriminantExponent_fixedField_stabilizer_out_of_injective K
        Sum.inl Sum.inl_injective (fun _ _ ↦ rfl) ?_
    apply E.injective
    simp [E]
  · rw [orbitDiscriminantExponent_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun ω _ ↦
      discriminantExponent_fixedField_stabilizer_out_of_injective K
        Sum.inr Sum.inr_injective (fun _ _ ↦ rfl) ?_
    apply E.injective
    simp [E]

/-- Discriminant weight is additive over a finite family of actions with finitely many orbits.
The group acts within each fibre of the disjoint union. -/
@[simp]
theorem orbitDiscriminantExponent_sigma {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MulAction Gal(SeparableClosure K/K) (Y i)]
    [∀ i, Finite (orbitRel.Quotient Gal(SeparableClosure K/K) (Y i))] :
    orbitDiscriminantExponent K (Σ i, Y i) = ∑ i, orbitDiscriminantExponent K (Y i) := by
  classical
  let (i : ι) := Fintype.ofFinite (orbitRel.Quotient Gal(SeparableClosure K/K) (Y i))
  let E := MulAction.orbitRelQuotientSigmaEquiv
    (G := Gal(SeparableClosure K/K)) (Y := Y)
  rw [orbitDiscriminantExponent_def, ← finsum_comp_equiv E.symm,
    finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orbitDiscriminantExponent_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [discriminantExponent_fixedField_stabilizer_out K
    (x := Sigma.mk i ω.out) (by simp [E, ← MulAction.orbitRelQuotientSigmaEquiv_symm_mk]),
    MulAction.stabilizer_sigma_mk]

/-- On a finite set, the discriminant weight is a sum over points: each point contributes the
discriminant exponent of its fixed field divided by the size of its orbit. -/
theorem orbitDiscriminantExponent_eq_sum_div [Fintype X] :
    (orbitDiscriminantExponent K X : ℚ) =
      ∑ x : X, ((IntermediateField.fixedField
        (stabilizer Gal(SeparableClosure K/K) x)).discriminantExponent : ℚ) /
          Nat.card (orbit Gal(SeparableClosure K/K) x) := by
  classical
  let := Fintype.ofFinite (orbitRel.Quotient Gal(SeparableClosure K/K) X)
  symm
  refine (MulAction.sum_eq_sum_natCard_orbit_nsmul (G := Gal(SeparableClosure K/K)) _
    fun σ x ↦ ?_).trans ?_
  · rw [discriminantExponent_fixedField_stabilizer_smul, MulAction.orbit_smul]
  rw [orbitDiscriminantExponent_def, finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have : Nonempty (orbit Gal(SeparableClosure K/K) ω.out) := ⟨⟨_, mem_orbit_self _⟩⟩
  rw [nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- A point `x` with open stabilizer weighs at least any point `y` whose stabilizer contains that
of `x`, where a point weighs the discriminant exponent of its fixed field over the size of its
orbit. -/
private theorem discriminantExponent_div_card_orbit_le [Finite X] [Finite Y] {x : X} {y : Y}
    (hxy : stabilizer Gal(SeparableClosure K/K) x ≤ stabilizer Gal(SeparableClosure K/K) y)
    (hx : IsOpen (stabilizer Gal(SeparableClosure K/K) x : Set Gal(SeparableClosure K/K))) :
    ((IntermediateField.fixedField
        (stabilizer Gal(SeparableClosure K/K) y)).discriminantExponent : ℚ) /
        Nat.card (orbit Gal(SeparableClosure K/K) y) ≤
      ((IntermediateField.fixedField
        (stabilizer Gal(SeparableClosure K/K) x)).discriminantExponent : ℚ) /
        Nat.card (orbit Gal(SeparableClosure K/K) x) := by
  have : Nonempty (orbit Gal(SeparableClosure K/K) x) := ⟨⟨_, mem_orbit_self _⟩⟩
  have : Nonempty (orbit Gal(SeparableClosure K/K) y) := ⟨⟨_, mem_orbit_self _⟩⟩
  -- The field fixed by the stabilizer of `x` contains the field fixed by that of `y`.
  have h := IntermediateField.finrank_mul_discriminantExponent_le_of_le
    (IntermediateField.fixedField_le hxy)
  rw [IntermediateField.finrank_fixedField_stabilizer_of_isOpen hx,
    IntermediateField.finrank_fixedField_stabilizer_of_isOpen (Subgroup.isOpen_mono hxy hx),
    mul_comm, mul_comm (Nat.card _)] at h
  rw [div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)]
  exact_mod_cast h

/-- **The discriminant weight grows along an equivariant map with large fibres**: if
`π : X → Y` is an equivariant map of finite sets with open point stabilizers on `X`, and every
fibre of `π` has at least `m` points, then `m · d(Y) ≤ d(X)`. For the Galois sets of a tower
`M / L / K` of étale algebras with `[M : L] = m`, this is `m · d(L / K) ≤ d(M / K)`. -/
theorem mul_orbitDiscriminantExponent_le [Finite X] [Finite Y] (π : X → Y)
    (hπ : ∀ (σ : Gal(SeparableClosure K/K)) (x : X), π (σ • x) = σ • π x)
    (hX : ∀ x : X, IsOpen (stabilizer Gal(SeparableClosure K/K) x : Set Gal(SeparableClosure K/K)))
    {m : ℕ} (hm : ∀ y, m ≤ Nat.card {x // π x = y}) :
    m * orbitDiscriminantExponent K Y ≤ orbitDiscriminantExponent K X := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hstab (x : X) : stabilizer Gal(SeparableClosure K/K) x ≤
      stabilizer Gal(SeparableClosure K/K) (π x) := fun σ hσ ↦ by
    rw [mem_stabilizer_iff] at hσ ⊢
    rw [← hπ, hσ]
  have key : (m : ℚ) * orbitDiscriminantExponent K Y ≤ orbitDiscriminantExponent K X := by
    rw [orbitDiscriminantExponent_eq_sum_div, orbitDiscriminantExponent_eq_sum_div, Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_fiberwise Finset.univ π]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hy := hm y
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hy
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hy) (by positivity)).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x hx ↦ (Finset.mem_filter.1 hx).2 ▸
      discriminantExponent_div_card_orbit_le K (hstab x) (hX x)
  exact_mod_cast key

/-- The **subgroup orbit discriminant exponent**: for an action of a subgroup `H` of
`Gal(SeparableClosure K / K)`, the sum over the `H`-orbits of the discriminant exponents over `K`
of the fields fixed by point stabilizers, each stabilizer read as a subgroup of
`Gal(SeparableClosure K / K)`. For `H` the fixing subgroup of an intermediate field `L`, this is
the discriminant weight over `K` of a Galois set over `L`. -/
def subgroupOrbitDiscriminantExponent (H : Subgroup Gal(SeparableClosure K/K)) (X : Type*)
    [MulAction H X] : ℕ :=
  ∑ᶠ ω : orbitRel.Quotient H X,
    (IntermediateField.fixedField ((stabilizer H ω.out).map H.subtype)).discriminantExponent

/-- The defining finite-support sum for the subgroup orbit discriminant exponent. -/
theorem subgroupOrbitDiscriminantExponent_def (H : Subgroup Gal(SeparableClosure K/K))
    (X : Type*) [MulAction H X] :
    subgroupOrbitDiscriminantExponent K H X =
      ∑ᶠ ω : orbitRel.Quotient H X,
        (IntermediateField.fixedField ((stabilizer H ω.out).map H.subtype)).discriminantExponent :=
  (rfl)

end TauCeti
