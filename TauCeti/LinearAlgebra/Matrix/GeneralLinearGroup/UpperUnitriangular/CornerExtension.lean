/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Of.Surjective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Center

/-!
# The corner extension of the upper-unitriangular group

Index the rows and columns of `U = Uₙ₊₁(R)` by `0, …, n`, with `n ≥ 1`, and let `Z` be its
centre. For every ring `R` the corner transvections `t ↦ e₀ₙ(t)` form an injective homomorphism
from the additive group of `R` onto `Z` (`TauCeti.UpperUnitriangularGroup.cornerHom`,
`TauCeti.UpperUnitriangularGroup.range_cornerHom`). This gives the central extension

```text
1 → R → U → U/Z → 1,
```

the *corner extension* (`TauCeti.UpperUnitriangularGroup.cornerExtension`). Every class modulo `Z`
has exactly one representative whose corner entry `(0, n)` vanishes; this is the normalized
section `s` of the extension (`TauCeti.UpperUnitriangularGroup.cornerSection`), and its factor set
is

```text
s(x) s(y) s(xy)⁻¹ = e₀ₙ( ∑_{0 < m < n} x₀ₘ y_{mn} ),
```

with a plus sign, where `x₀ₘ` and `y_{mn}` are entries of arbitrary representatives of `x` and
`y`: they are away from the corner, so well defined modulo `Z`. For `R : Type` the class `u` of
this factor set in `H²(U/Z, R)`, for the trivial action, classifies the corner extension
(`TauCeti.UpperUnitriangularGroup.nonempty_equiv_cornerExtension_iff`). Over a nontrivial ring it
vanishes exactly when `n = 1`, where `U/Z` is trivial: for `n ≥ 2` the factor set takes different
values on the commuting classes of `e₀₁(1)` and `e₁ₙ(1)` in the two orders, which a coboundary
cannot do. The factor set is natural under ring homomorphisms between commutative rings.

The corner extension is the lifting problem behind Massey products. Defining systems of an
`n`-fold Massey product correspond to homomorphisms `β : Γ → U/Z` with prescribed adjacent
entries, and the Massey product contains zero exactly when some such `β` lifts to `U` (Dwyer's
criteria). The value of a defining system is minus the pullback of the factor set along its
homomorphism `β`
(`TauCeti.ContCohomology.DefiningSystem.value_eq_neg_toAdd_cornerFactorSet`).

## Main declarations

* `TauCeti.UpperUnitriangularGroup.cornerHom`: the corner transvections `R → U`, injective with
  image the centre.
* `TauCeti.UpperUnitriangularGroup.cornerExtension`: the central extension of `U/Z` by `R`.
* `TauCeti.UpperUnitriangularGroup.cornerSection`: its section with corner entry zero,
  characterized by `TauCeti.UpperUnitriangularGroup.eq_cornerSection_iff`.
* `TauCeti.UpperUnitriangularGroup.cornerSection_mul_cornerSection`: the multiplication rule of
  the section.
* `TauCeti.UpperUnitriangularGroup.cornerFactorSet`, with
  `TauCeti.UpperUnitriangularGroup.cornerFactorSet_mk`: its factor set and the formula above.
* `TauCeti.UpperUnitriangularGroup.cornerExtensionClass`: the class `u ∈ H²(U/Z, R)`, which
  classifies the extension and vanishes exactly when `n = 1`
  (`TauCeti.UpperUnitriangularGroup.cornerExtensionClass_eq_zero_iff`).
* `TauCeti.UpperUnitriangularGroup.toAdd_cornerFactorSet_map`: naturality in the ring.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §2, pp. 4–5.
* W. G. Dwyer, *Homology, Massey products and maps between groups*, J. Pure Appl. Algebra 6
  (1975).
-/

public section

open Matrix

namespace TauCeti.UpperUnitriangularGroup

variable {R : Type*} [Ring R] {n : ℕ} [NeZero n]

/-! ### The corner subgroup -/

/-- The corner transvections `t ↦ e₀ₙ(t)` of `Uₙ₊₁(R)`, `n ≥ 1`, as a homomorphism from the
additive group of `R`. It is injective (`TauCeti.UpperUnitriangularGroup.cornerHom_injective`)
with image the centre (`TauCeti.UpperUnitriangularGroup.range_cornerHom`). -/
def cornerHom : Multiplicative R →* upperUnitriangularGroup (Fin (n + 1)) R where
  toFun t := transvection Fin.last_pos' t.toAdd
  map_one' := transvection_zero _
  map_mul' s t := transvection_add _ s.toAdd t.toAdd

@[simp]
theorem cornerHom_apply (t : Multiplicative R) :
    (cornerHom t : upperUnitriangularGroup (Fin (n + 1)) R) =
      transvection Fin.last_pos' t.toAdd :=
  (rfl)

/-- Distinct elements of `R` give distinct corner transvections. -/
theorem cornerHom_injective :
    Function.Injective (cornerHom : Multiplicative R →* upperUnitriangularGroup (Fin (n + 1)) R) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (transvection_injective _ h)

/-- The corner transvections are exactly the central elements of `Uₙ₊₁(R)`. -/
theorem range_cornerHom :
    (cornerHom : Multiplicative R →* upperUnitriangularGroup (Fin (n + 1)) R).range =
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) := by
  refine le_antisymm ?_ fun z hz ↦
    ⟨Multiplicative.ofAdd ((z : GL (Fin (n + 1)) R) 0 (Fin.last n)),
      ext fun i j hij ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact transvection_zero_last_mem_center _ _
  · by_cases hc : i = 0 ∧ j = Fin.last n
    · obtain ⟨rfl, rfl⟩ := hc
      rw [cornerHom_apply, coe_transvection_apply_same, toAdd_ofAdd]
    · rw [cornerHom_apply, coe_transvection_apply_of_ne _ _ fun h ↦ hc ⟨h.1.symm, h.2.symm⟩,
        mem_center_iff.1 hz i j hij hc, one_apply_ne hij.ne]

/-- The corner transvections are central. -/
theorem cornerHom_mem_center (t : Multiplicative R) :
    (cornerHom t : upperUnitriangularGroup (Fin (n + 1)) R) ∈
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) :=
  range_cornerHom (R := R) (n := n) ▸ ⟨t, rfl⟩

/-- Right multiplication by `e₀ₙ(t)` adds `t` to the corner entry. -/
theorem coe_mul_cornerHom_apply_zero_last (u : upperUnitriangularGroup (Fin (n + 1)) R)
    (t : Multiplicative R) :
    ((u * cornerHom t : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) 0
        (Fin.last n) =
      (u : GL (Fin (n + 1)) R) 0 (Fin.last n) + t.toAdd := by
  rw [cornerHom_apply, coe_mul_transvection_apply, ite_eq_left rfl, apply_diag, one_mul]

/-! ### The corner extension and its section -/

/-- **The corner extension** `1 → R → Uₙ₊₁(R) → Uₙ₊₁(R)/Z → 1`, `n ≥ 1`: the extension of the
quotient by the centre `Z` by the additive group of `R`, included through the corner
transvections `t ↦ e₀ₙ(t)`. It is central. -/
noncomputable def cornerExtension :
    GroupExtension (Multiplicative R) (upperUnitriangularGroup (Fin (n + 1)) R)
      (upperUnitriangularGroup (Fin (n + 1)) R ⧸
        Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :=
  GroupExtension.ofMulEquivKer (QuotientGroup.mk'_surjective _)
    ((MonoidHom.ofInjective cornerHom_injective).trans
      (MulEquiv.subgroupCongr (range_cornerHom.trans (QuotientGroup.ker_mk' _).symm)))

@[simp]
theorem cornerExtension_inl : (cornerExtension (R := R) (n := n)).inl = cornerHom := by
  refine MonoidHom.ext fun t ↦ ?_
  rw [cornerExtension, GroupExtension.ofMulEquivKer_inl]
  simp [MonoidHom.ofInjective_apply, MulEquiv.subgroupCongr_apply]

@[simp]
theorem cornerExtension_rightHom :
    (cornerExtension (R := R) (n := n)).rightHom = QuotientGroup.mk' _ :=
  GroupExtension.ofMulEquivKer_rightHom _ _

/-- The section of the corner extension: the representative of a class modulo the centre whose
corner entry `(0, n)` vanishes. It is characterized by
`TauCeti.UpperUnitriangularGroup.eq_cornerSection_iff`. -/
noncomputable def cornerSection : (cornerExtension (R := R) (n := n)).Section where
  toFun q := q.out * cornerHom (Multiplicative.ofAdd
    (-(q.out : GL (Fin (n + 1)) R) 0 (Fin.last n)))
  rightInverse_rightHom q := by
    rw [cornerExtension_rightHom, QuotientGroup.mk'_apply,
      QuotientGroup.mk_mul_of_mem _ (cornerHom_mem_center _), QuotientGroup.out_eq']

private theorem cornerSection_apply
    (q : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    cornerSection q = q.out * cornerHom (Multiplicative.ofAdd
      (-(q.out : GL (Fin (n + 1)) R) 0 (Fin.last n))) :=
  (rfl)

/-- The class of `cornerSection q` modulo the centre is `q`. -/
@[simp]
theorem mk_cornerSection
    (q : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    (QuotientGroup.mk (cornerSection q) : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = q := by
  simpa using cornerSection.rightHom_section q

/-- The corner entry of `cornerSection q` is zero. -/
@[simp]
theorem cornerSection_apply_zero_last
    (q : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    ((cornerSection q : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) 0
      (Fin.last n) = 0 := by
  rw [cornerSection_apply, coe_mul_cornerHom_apply_zero_last, toAdd_ofAdd, add_neg_cancel]

/-- **`cornerSection q` is the unique representative of `q` whose corner entry vanishes.** -/
theorem eq_cornerSection_iff
    {q : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)}
    {u : upperUnitriangularGroup (Fin (n + 1)) R} :
    u = cornerSection q ↔ (QuotientGroup.mk u : upperUnitriangularGroup (Fin (n + 1)) R ⧸
        Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = q ∧
      (u : GL (Fin (n + 1)) R) 0 (Fin.last n) = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨mk_cornerSection q, cornerSection_apply_zero_last q⟩,
    fun ⟨hq, h0⟩ ↦ ext fun i j hij ↦ ?_⟩
  by_cases hc : i = 0 ∧ j = Fin.last n
  · obtain ⟨rfl, rfl⟩ := hc
    rw [h0, cornerSection_apply_zero_last]
  · exact mk_eq_mk_iff.1 (hq.trans (mk_cornerSection q).symm) i j hij hc

/-- Away from the corner, the entries of the section at the class of `u` are those of `u`. -/
theorem cornerSection_mk_apply_of_not (u : upperUnitriangularGroup (Fin (n + 1)) R)
    {i j : Fin (n + 1)} (hc : ¬ (i = 0 ∧ j = Fin.last n)) :
    ((cornerSection (QuotientGroup.mk u : upperUnitriangularGroup (Fin (n + 1)) R ⧸
        Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
          upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) i j =
      (u : GL (Fin (n + 1)) R) i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact mk_eq_mk_iff.1 (mk_cornerSection _) i j hij hc
  · rw [apply_diag, apply_diag]
  · rw [isUpperTriangular _ hij, isUpperTriangular _ hij]

/-- The section is normalized. -/
@[simp]
theorem cornerSection_one :
    cornerSection (1 : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = 1 :=
  (eq_cornerSection_iff.2 ⟨QuotientGroup.mk_one _, by
    rw [OneMemClass.coe_one, Units.val_one, one_apply_ne Fin.last_pos'.ne]⟩).symm

/-- **The multiplication rule of the corner section**: the product of the sections at `x` and
`y` is the section at `x * y` times the corner transvection of `∑_{0 < m < n} x₀ₘ y_{mn}`. -/
theorem cornerSection_mul_cornerSection
    (x y : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    (cornerSection x * cornerSection y : upperUnitriangularGroup (Fin (n + 1)) R) =
      cornerSection (x * y) * cornerHom (Multiplicative.ofAdd
        (∑ m ∈ Finset.Ioo 0 (Fin.last n),
          (cornerSection x : GL (Fin (n + 1)) R) 0 m *
            (cornerSection y : GL (Fin (n + 1)) R) m (Fin.last n))) := by
  rw [← mul_inv_eq_iff_eq_mul, ← map_inv, ← ofAdd_neg, eq_cornerSection_iff]
  refine ⟨?_, ?_⟩
  · rw [QuotientGroup.mk_mul_of_mem _ (cornerHom_mem_center _), QuotientGroup.mk_mul,
      mk_cornerSection, mk_cornerSection]
  · -- The two corner entries vanish, so the corner of the product is the sum of the cross terms.
    rw [coe_mul_cornerHom_apply_zero_last, mul_apply_of_lt _ _ Fin.last_pos',
      cornerSection_apply_zero_last, cornerSection_apply_zero_last, toAdd_ofAdd, zero_add,
      zero_add, add_neg_cancel]

/-! ### The factor set -/

section FactorSet

attribute [local instance] trivialMulDistribMulAction

/-- The corner extension induces the trivial action of `Uₙ₊₁(R)/Z` on `R`, since it is
central. -/
theorem inducesAction_cornerExtension : (cornerExtension (R := R) (n := n)).InducesAction :=
  (GroupExtension.inducesAction_iff_smul_eq_self
    (by rw [cornerExtension_inl, range_cornerHom])).2 trivialMulDistribMulAction_smul

/-- **The factor set of the corner extension**, read off its section with corner entry zero, for
the trivial action of `Uₙ₊₁(R)/Z` on `R`. Its values are given by
`TauCeti.UpperUnitriangularGroup.cornerFactorSet_mk`. -/
noncomputable def cornerFactorSet :
    FactorSet (upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) (Multiplicative R) :=
  GroupExtension.factorSet cornerSection cornerSection_one inducesAction_cornerExtension

/-- The cocycle identity in additive coordinates, with the trivial action removed. -/
theorem toAdd_cornerFactorSet_cocycle
    (x y z : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    (cornerFactorSet (x * y, z)).toAdd + (cornerFactorSet (x, y)).toAdd =
      (cornerFactorSet (y, z)).toAdd + (cornerFactorSet (x, y * z)).toAdd := by
  simpa only [toAdd_mul, trivialMulDistribMulAction_smul] using
    congrArg Multiplicative.toAdd ((cornerFactorSet (R := R) (n := n)).isMulCocycle₂ x y z)

/-- The corner transvection of a value of the factor set is the failure of the section to be
multiplicative. -/
theorem cornerHom_cornerFactorSet
    (x y : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    cornerHom (cornerFactorSet (x, y)) =
      cornerSection x * cornerSection y * (cornerSection (x * y))⁻¹ := by
  rw [← cornerExtension_inl, cornerFactorSet, GroupExtension.inl_factorSet]

/-- The factor set of the corner extension at `x` and `y` is `∑_{0 < m < n} x₀ₘ y_{mn}`, read on
the representatives with corner entry zero. -/
theorem cornerFactorSet_apply
    (x y : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    cornerFactorSet (x, y) = Multiplicative.ofAdd
      (∑ m ∈ Finset.Ioo 0 (Fin.last n),
        (cornerSection x : GL (Fin (n + 1)) R) 0 m *
          (cornerSection y : GL (Fin (n + 1)) R) m (Fin.last n)) := by
  refine cornerHom_injective (n := n) ?_
  rw [cornerHom_cornerFactorSet, cornerSection_mul_cornerSection, mul_assoc,
    ← (Subgroup.mem_center_iff.1 (cornerHom_mem_center _) _), mul_inv_cancel_left]

/-- **The factor set of the corner extension** at the classes of `u` and `v` is
`∑_{0 < m < n} u₀ₘ v_{mn}`, with a plus sign. -/
@[simp]
theorem cornerFactorSet_mk (u v : upperUnitriangularGroup (Fin (n + 1)) R) :
    cornerFactorSet (QuotientGroup.mk u, QuotientGroup.mk v) = Multiplicative.ofAdd
      (∑ m ∈ Finset.Ioo 0 (Fin.last n),
        (u : GL (Fin (n + 1)) R) 0 m *
          (v : GL (Fin (n + 1)) R) m (Fin.last n)) := by
  rw [cornerFactorSet_apply]
  -- The intermediate entries are away from the corner.
  refine congrArg _ (Finset.sum_congr rfl fun m hm ↦ ?_)
  obtain ⟨h1, h2⟩ := not_corner_of_mem_Ioo hm
  rw [cornerSection_mk_apply_of_not u h1, cornerSection_mk_apply_of_not v h2]

end FactorSet

/-! ### The extension class -/

section Class

variable {R : Type} [Ring R]

attribute [local instance] trivialMulDistribMulAction

open groupCohomology

/-- **The class of the corner extension** `u ∈ H²(Uₙ₊₁(R)/Z, R)`, trivial action: the class of
the factor set `TauCeti.UpperUnitriangularGroup.cornerFactorSet`. It does not depend on the
normalized section
(`TauCeti.UpperUnitriangularGroup.cohomologyClass_factorSet_cornerExtension`) and classifies the
corner extension (`TauCeti.UpperUnitriangularGroup.nonempty_equiv_cornerExtension_iff`). -/
noncomputable def cornerExtensionClass :
    H2 (Rep.ofMulDistribMulAction (upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) (Multiplicative R)) :=
  (cornerFactorSet (R := R) (n := n)).cohomologyClass

/-- The class of the corner extension is the class of the factor set of its section with corner
entry zero. -/
theorem cornerExtensionClass_def :
    cornerExtensionClass (R := R) (n := n) = (cornerFactorSet (R := R) (n := n)).cohomologyClass :=
  (rfl)

/-- Every normalized section of the corner extension has a factor set of class
`TauCeti.UpperUnitriangularGroup.cornerExtensionClass`. -/
theorem cohomologyClass_factorSet_cornerExtension (σ : (cornerExtension (R := R) (n := n)).Section)
    (hσ : σ 1 = 1) :
    (GroupExtension.factorSet σ hσ inducesAction_cornerExtension).cohomologyClass =
      cornerExtensionClass :=
  GroupExtension.cohomologyClass_factorSet_eq _ _ _ _ _

/-- **The class `u` classifies the corner extension**: an extension of `Uₙ₊₁(R)/Z` by `R`
inducing the trivial action is equivalent to the corner extension exactly when the factor set of
one of its normalized sections has class `u`. -/
theorem nonempty_equiv_cornerExtension_iff {E : Type*} [Group E]
    {S : GroupExtension (Multiplicative R) E (upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))}
    (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction) :
    Nonempty (S.Equiv cornerExtension) ↔
      (GroupExtension.factorSet σ hσ hact).cohomologyClass = cornerExtensionClass :=
  GroupExtension.nonempty_equiv_iff_cohomologyClass_factorSet_eq _ _ _ _ _ _

/-- For `n ≥ 2`, the classes of `e₀₁(1)` and `e₁ₙ(1)` commute modulo the centre, but the factor
set of the corner extension takes the values `1` and `0` on them in the two orders. -/
private theorem cornerFactorSet_ne_swap [Nontrivial R] (hn : 2 ≤ n) :
    ∃ x y : upperUnitriangularGroup (Fin (n + 1)) R ⧸
        Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R),
      x * y = y * x ∧ cornerFactorSet (x, y) ≠ cornerFactorSet (y, x) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), (k : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have h01 : (0 : Fin (n + 1)) < k := Fin.lt_def.2 (by rw [hk, Fin.val_zero]; exact one_pos)
  have h1n : k < Fin.last n := Fin.lt_def.2 (by rw [hk, Fin.val_last]; omega)
  have h1 : k ∈ Finset.Ioo 0 (Fin.last n) := Finset.mem_Ioo.2 ⟨h01, h1n⟩
  refine ⟨QuotientGroup.mk (transvection h01 (1 : R)),
    QuotientGroup.mk (transvection h1n (1 : R)), ?_, ?_⟩
  · -- The commutator `e₀ₙ(1)` of the two transvections is central.
    rw [← commutatorElement_eq_one_iff_mul_comm, ← QuotientGroup.mk'_apply,
      ← QuotientGroup.mk'_apply, ← map_commutatorElement, commutatorElement_transvection]
    simpa using transvection_zero_last_mem_center _ _
  · rw [cornerFactorSet_mk, cornerFactorSet_mk, Ne, EmbeddingLike.apply_eq_iff_eq,
      Finset.sum_eq_single_of_mem k h1 fun m hm hm1 ↦ ?_, Finset.sum_eq_zero fun m hm ↦ ?_]
    · simp
    · -- Row `0` of `e₁ₙ(1)` is that of the identity.
      rw [coe_transvection_apply_of_ne _ _ fun h ↦ h01.ne' h.1,
        one_apply_ne (Finset.mem_Ioo.1 hm).1.ne, zero_mul]
    · -- Row `0` of `e₀₁(1)` vanishes beyond the diagonal except at `1`.
      rw [coe_transvection_apply_of_ne _ _ fun h ↦ hm1 h.2.symm,
        one_apply_ne (Finset.mem_Ioo.1 hm).1.ne, zero_mul]

/-- **The corner extension splits exactly when `n = 1`**: over a nontrivial ring its class
vanishes exactly when `n = 1`, where the quotient by the centre is trivial. -/
theorem cornerExtensionClass_eq_zero_iff [Nontrivial R] :
    cornerExtensionClass (R := R) (n := n) = 0 ↔ n = 1 := by
  rw [cornerExtensionClass, FactorSet.cohomologyClass_eq_zero_iff]
  constructor
  · -- A coboundary is symmetric on commuting pairs, while the factor set is not for `n ≥ 2`.
    rintro ⟨c, hc⟩
    by_contra hn
    obtain ⟨x, y, hxy, hne⟩ := cornerFactorSet_ne_swap (R := R)
      (by have := NeZero.pos n; omega : 2 ≤ n)
    refine hne ?_
    rw [← hc, ← hc, hxy, trivialMulDistribMulAction_smul, trivialMulDistribMulAction_smul]
    exact div_mul_comm _ _ _
  · -- For `n = 1` there is no index strictly between `0` and `n`.
    intro hn
    refine ⟨1, fun x y ↦ ?_⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
    rw [cornerFactorSet_mk, Finset.sum_eq_zero fun m hm ↦ ?_, ofAdd_zero]
    · simp
    · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hm
      rw [Fin.lt_def, Fin.val_zero] at h1
      rw [Fin.lt_def, Fin.val_last] at h2
      omega

end Class

/-! ### Naturality in the ring -/

section Naturality

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change carries the corner section to the corner section. -/
theorem map_cornerSection (f : R →+* S)
    (q : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    map f (cornerSection q) = cornerSection (centerQuotientMap f q) := by
  refine eq_cornerSection_iff.2 ⟨?_, ?_⟩
  · conv_rhs => rw [← mk_cornerSection q]
    rw [centerQuotientMap_mk]
  · rw [map_apply, cornerSection_apply_zero_last, map_zero]

/-- **The factor set of the corner extension is natural in the ring**: a ring homomorphism
`f : R → S` carries it to the pullback of the factor set over `S` along the induced map of the
quotients by the centres (`TauCeti.UpperUnitriangularGroup.centerQuotientMap`). -/
theorem toAdd_cornerFactorSet_map (f : R →+* S)
    (x y : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    (cornerFactorSet (centerQuotientMap f x, centerQuotientMap f y)).toAdd =
      f (cornerFactorSet (x, y)).toAdd := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  simp only [centerQuotientMap_mk, cornerFactorSet_mk, toAdd_ofAdd, map_sum, map_mul, map_apply]

end Naturality

end TauCeti.UpperUnitriangularGroup
