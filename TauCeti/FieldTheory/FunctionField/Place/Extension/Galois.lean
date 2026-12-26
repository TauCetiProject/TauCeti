/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import TauCeti.Algebra.Algebra.Tower
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.Separable.PrimeDegree
import TauCeti.RingTheory.Valuation.Surjective

/-!
# The Galois action on the places lying over a place

Let `F' / F` be an extension of fields and let `k` be a subfield of `F`. An `F`-automorphism `σ`
of `F'` transports the places of `F' / k`: the valuation `v_P ∘ σ⁻¹` is again normalized and
trivial on the constants, so `σ • P` is a place, and `v_{σ • P} (σ x) = v_P x`. Since `σ` fixes
`F` pointwise, `σ • P` lies over the same place of `F / k` as `P` does, with the same
ramification index and the same relative degree.

The main theorem is that when `F' / F` is a finite Galois extension this action is transitive on
each fibre: two places of `F' / k` lie over the same place of `F / k` exactly when one is carried
to the other by an automorphism (Stichtenoth, Theorem 3.7.1). The proof is the classical one:
weak approximation produces a function `z` with a zero at one of the two places and no zero or
pole anywhere on either orbit, and the norm `N_{F'/F} (z) = ∏ σ, σ z` — an element of `F` —
then has order `0` at one place of the fibre and order `> 0` at another, which is impossible
because on `F` the order at a place of `F'` is a positive multiple of the order at the place
below.

Consequently the ramification index and the relative degree are constant on a fibre, and the
fundamental identity of `TauCeti/FieldTheory/FunctionField/Place/Extension/Fundamental.lean` —
which applies because a Galois extension is separable — takes the product form
`r · e · f = [F' : F]` (Stichtenoth, Corollary 3.7.2). The stabilizer of a place is the
decomposition group, and is identified with Mathlib's `ValuationSubring.decompositionSubgroup`.

## Main definitions

* the `MulAction (F' ≃ₐ[F] F') (Place k F')` instance: the action of the automorphism group of
  `F' / F` on the places of `F' / k`, with `TauCeti.Place.valuation_smul` its defining property
  and `TauCeti.Place.integers_smul` the induced action on valuation rings.

## Main results

* `TauCeti.Place.equivOfRingEquiv_autCongr_smul`: transport of places along an isomorphism of
  fields intertwines the actions of the corresponding automorphism groups.
* `TauCeti.Place.restrictScalars_smul`: the automorphisms of `F'` over an intermediate field of
  `F' / F` act on the places of `F' / k` through the action of the automorphisms over `F`.
* `TauCeti.Place.valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one`: an automorphism fixing
  a rational place has the same residue on every regular function at that place.
* `TauCeti.Place.valuation_apply_sub_lt_one_of_mem_map_inertiaSubgroup`: an automorphism in the
  inertia group of a place has the same residue on every regular function at that place.
* `TauCeti.Place.finiteIndex_map_inertiaSubgroup`: the inertia group of a place with finite orbit
  and finite residue field has finite index in the automorphism group.
* `TauCeti.Place.degree_smul`: the action preserves the degree of a place over the constants.
* `TauCeti.Place.restrict_smul`, `TauCeti.Place.ramificationIdx_smul` and
  `TauCeti.Place.relativeDegree_smul`: the action preserves the fibres of
  `TauCeti.Place.restrict` and the two invariants attached to a place of a fibre.
* `TauCeti.Place.exists_smul_eq_of_restrict_eq` and the packaged
  `TauCeti.Place.restrict_eq_iff_exists_smul_eq`: **the Galois group acts transitively on the
  places over a place** (Stichtenoth, Theorem 3.7.1), with
  `TauCeti.Place.setOf_restrict_eq_eq_orbit` restating a fibre as an orbit.
* `TauCeti.Place.ramificationIdx_eq_of_restrict_eq` and
  `TauCeti.Place.relativeDegree_eq_of_restrict_eq`: `e` and `f` are constant on a fibre, whence
  `TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank`, the product form
  `r · e · f = [F' : F]` of the fundamental identity (Stichtenoth, Corollary 3.7.2).
* `TauCeti.Place.isSeparable_residueField_of_cast_finrank_ne_zero`: if the degree of a finite
  Galois extension is invertible in `k`, all its residue extensions are separable.
* `TauCeti.Place.ramificationIdxIn_eq_ramificationIdx`: for a finite Galois extension the places
  over a place `P` of `F` all share one ramification index, which is
  `TauCeti.Place.ramificationIdxIn` (defined for any algebraic extension in
  `TauCeti.FieldTheory.FunctionField.Place.Extension.Basic`), with
  `TauCeti.Place.ramificationIdxIn_mul_sum_fibre_eq` summing `e - 1` over a fibre:
  `∑_{P' ∣ P} (e(P' ∣ P) - 1) · deg P' = [F' : F] · (1 - 1/e) · deg P`, cleared of the division.
* `TauCeti.Place.stabilizer_eq_decompositionSubgroup`: the stabilizer of a place is the
  decomposition group of its valuation ring, and
  `TauCeti.Place.ncard_mul_card_stabilizer_eq_finrank` is the orbit--stabilizer count of a
  fibre.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.7.
-/

public section

open scoped Pointwise

namespace TauCeti

namespace Place

universe u v v'

variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']

section Action

/-- **The action of the automorphism group of `F' / F` on the places of `F' / k`**: an
`F`-automorphism `σ` carries a place `P` to the place `σ • P` whose valuation is `v_P ∘ σ⁻¹`.
Normalization is preserved because `σ` is bijective, and triviality on the constants because
`σ` fixes `F`, hence `k`, pointwise. -/
instance instMulActionAlgEquiv : MulAction (F' ≃ₐ[F] F') (Place k F') where
  smul σ P := P.map (σ.restrictScalars k)
  one_smul P :=
    (congrArg (Place.map · P)
      (AlgEquiv.ext fun _ ↦ rfl : (1 : F' ≃ₐ[F] F').restrictScalars k = AlgEquiv.refl)).trans
      (map_refl P)
  mul_smul σ τ P :=
    (congrArg (Place.map · P) (AlgEquiv.ext fun _ ↦ rfl :
      (σ * τ).restrictScalars k = (τ.restrictScalars k).trans (σ.restrictScalars k))).trans
      (map_map (τ.restrictScalars k) P (σ.restrictScalars k)).symm

variable (σ : F' ≃ₐ[F] F') (P : Place k F')

/-- **The action is transport along the automorphism**: `σ • P` is the place obtained from `P`
by transport along `σ`, viewed as a `k`-algebra isomorphism of `F'` with itself. -/
theorem smul_eq_map : σ • P = P.map (σ.restrictScalars k) := rfl

/-- A `k`-automorphism acts on places of `F' / k` by transport along itself. -/
theorem smul_eq_map_self (σ : F' ≃ₐ[k] F') (P : Place k F') : σ • P = P.map σ :=
  Place.ext (Valuation.ext fun _ ↦ rfl)

/-- **The defining property of the action**: the valuation of `σ • P` is the valuation of `P`
composed with `σ⁻¹`. -/
@[simp]
theorem valuation_smul (x : F') : (σ • P).valuation x = P.valuation (σ.symm x) := by
  rw [smul_eq_map, valuation_map, AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply]

/-- The action moves the valuation along `σ`. -/
theorem valuation_smul_apply (x : F') : (σ • P).valuation (σ x) = P.valuation x := by
  simp

/-- **An automorphism fixing a rational place has the same residue on regular functions**: if
`σ` fixes the place `P` of degree one, then `σ z` and `z` have the same residue at `P` for every
`z` regular at `P`, that is, `v_P (σ z - z) < 1`. -/
theorem valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one (hσ : σ • P = P)
    (hP : P.degree = 1) {z : F'} (hz : z ∈ P.integers) : P.valuation (σ z - z) < 1 := by
  obtain ⟨c, hc⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP z hz
  have hfix : σ (algebraMap k F' c) = algebraMap k F' c := by
    rw [IsScalarTower.algebraMap_apply k F F', AlgEquiv.commutes]
  have hval : P.valuation (σ (z - algebraMap k F' c)) = P.valuation (z - algebraMap k F' c) := by
    conv_lhs => rw [← hσ]
    exact valuation_smul_apply σ P _
  have hsub : σ z - z = σ (z - algebraMap k F' c) - (z - algebraMap k F' c) := by
    rw [map_sub, hfix, sub_sub_sub_cancel_right]
  rw [hsub]
  exact (P.valuation.map_sub _ _).trans_lt (max_lt (hval ▸ hc) hc)

/-- The order function of `σ • P` is the order function of `P` composed with `σ⁻¹`. -/
@[simp]
theorem ord_smul (x : F') : (σ • P).ord x = P.ord (σ.symm x) := by
  rw [ord_def, ord_def, valuation_smul]

/-- The action moves the order function along `σ`. -/
theorem ord_smul_apply (x : F') : (σ • P).ord (σ x) = P.ord x := by
  simp

/-- The involution `y ↦ -y` exchanges the orders of `y - c` and `y + c`, for a constant `c` of
the base field `F`. -/
theorem ord_smul_sub_eq_ord_add {y : F'} (hσ : σ y = -y) (c : F) :
    (σ • P).ord (y - algebraMap F F' c) = P.ord (y + algebraMap F F' c) := by
  have hσsymm : σ.symm y = -y := by rw [AlgEquiv.symm_apply_eq, map_neg, hσ, neg_neg]
  rw [ord_smul, map_sub, hσsymm, AlgEquiv.commutes, ← neg_add', ord_neg]

/-- Membership in the valuation ring of `σ • P`, read off at `P`. -/
theorem mem_integers_smul_iff {x : F'} : x ∈ (σ • P).integers ↔ σ.symm x ∈ P.integers := by
  simp

/-- The valuation ring of `σ • P` is the image of the valuation ring of `P` under `σ`, for
Mathlib's pointwise action on valuation subrings. -/
theorem integers_smul : (σ • P).integers = σ • P.integers := by
  ext x
  rw [mem_integers_smul_iff, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

/-- **Transport of places intertwines the actions**: transporting places along the inverse of an
`F`-isomorphism `e : L ≃ₐ[F] F'` carries the action of `e.autCongr τ` on the places of `F'` to
the action of `τ` on the places of `L`. -/
theorem equivOfRingEquiv_autCongr_smul {L : Type*} [Field L] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] (e : L ≃ₐ[F] F') (τ : L ≃ₐ[F] L) (Q : Place k F') :
    equivOfRingEquiv (RingEquiv.refl k) e.symm.toRingEquiv
        e.symm.toRingEquiv_algebraMap_of_tower (e.autCongr τ • Q) =
      τ • equivOfRingEquiv (RingEquiv.refl k) e.symm.toRingEquiv
        e.symm.toRingEquiv_algebraMap_of_tower Q :=
  Place.ext (Valuation.ext fun z ↦ by simp)

/-- **The two actions on places agree**: restricting the scalars of an automorphism of `F'` over
an intermediate field `E` down to `F` does not change the place it produces. -/
@[simp]
theorem restrictScalars_smul (E : IntermediateField F F') (τ : F' ≃ₐ[E] F') (Q : Place k F') :
    τ.restrictScalars F • Q = τ • Q := rfl

/-- **The stabilizer of a place is the decomposition group** of its valuation ring
(Stichtenoth, Definition 3.8.1). -/
theorem stabilizer_eq_decompositionSubgroup :
    MulAction.stabilizer (F' ≃ₐ[F] F') P = P.integers.decompositionSubgroup F := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← integers_smul]
  exact ⟨fun h ↦ by rw [h], fun h ↦ integers_injective h⟩

section Transport

variable (F) (g : P.integers.decompositionSubgroup F)

omit [Algebra k F] [IsScalarTower k F F'] in
/-- An automorphism fixing `P` leaves the valuation at `P` unchanged. -/
@[simp]
theorem valuation_decompositionSubgroup_apply (x : F') :
    P.valuation ((g : F' ≃ₐ[F] F') x) = P.valuation x := by
  -- the valuation `v_P ∘ σ` has the same valuation ring as `v_P`, and is normalized as `σ` is onto
  have hint (y : F') : P.valuation ((g : F' ≃ₐ[F] F') y) ≤ 1 ↔ P.valuation y ≤ 1 := by
    simpa only [mem_integers_iff] using
      ValuationSubring.decompositionSubgroup_apply_mem_iff P.integers g (x := y)
  have hsurj : Function.Surjective
      (P.valuation.comap (((g : F' ≃ₐ[F] F') : F' →+* F'))) := by
    intro w
    obtain ⟨y, rfl⟩ := P.valuation_surjective w
    exact ⟨(g : F' ≃ₐ[F] F').symm y, by simp⟩
  exact DFunLike.congr_fun (Valuation.eq_of_isEquiv_of_surjective hsurj P.valuation_surjective
    (Valuation.isEquiv_iff_val_le_one.mpr fun {y} ↦ hint y)) x

omit [Algebra k F] [IsScalarTower k F F'] in
/-- An automorphism fixing `P` leaves the order at `P` unchanged. -/
@[simp]
theorem ord_decompositionSubgroup_apply (x : F') :
    P.ord ((g : F' ≃ₐ[F] F') x) = P.ord x := by
  rw [ord_def, ord_def, valuation_decompositionSubgroup_apply]

omit [Algebra k F] [IsScalarTower k F F'] in
/-- An automorphism fixing `P` preserves the valuation ring of `P`. -/
theorem mem_integers_decompositionSubgroup_apply {x : F'} :
    (g : F' ≃ₐ[F] F') x ∈ P.integers ↔ x ∈ P.integers := by
  simp only [mem_integers_iff, valuation_decompositionSubgroup_apply]

end Transport

omit [Algebra k F] [IsScalarTower k F F'] in
/-- **An automorphism in the inertia group of a place acts trivially on residues**: it moves every
function regular at `P` by an element of the maximal ideal, `v_P(τ z - z) < 1`. -/
theorem valuation_apply_sub_lt_one_of_mem_map_inertiaSubgroup {τ : F' ≃ₐ[F] F'}
    (hτ : τ ∈ (P.integers.inertiaSubgroup F).map (P.integers.decompositionSubgroup F).subtype)
    {z : F'} (hz : z ∈ P.integers) : P.valuation (τ z - z) < 1 := by
  obtain ⟨g, hg, rfl⟩ := hτ
  have h := (ValuationSubring.mem_inertiaSubgroup_iff_sub_mem_maximalIdeal _ g).mp hg ⟨z, hz⟩
  rw [mem_maximalIdeal_iff_valuation_lt_one] at h
  simpa using h

/-- **The inertia group of a place with finite orbit and finite residue field has finite index**
in `Aut(F' / F)`: the stabilizer of `P` has index the size of its orbit, and the inertia group is
the kernel of the action of the stabilizer on the finite residue field. -/
theorem finiteIndex_map_inertiaSubgroup (horb : (MulAction.orbit (F' ≃ₐ[F] F') P).Finite)
    [Finite P.ResidueField] :
    ((P.integers.inertiaSubgroup F).map
      (P.integers.decompositionSubgroup F).subtype).FiniteIndex := by
  have hD : (P.integers.decompositionSubgroup F).index ≠ 0 := by
    rw [← stabilizer_eq_decompositionSubgroup, MulAction.index_stabilizer]
    exact ((Set.ncard_pos horb).mpr ⟨P, MulAction.mem_orbit_self P⟩).ne'
  have hI : (P.integers.inertiaSubgroup F).FiniteIndex := by
    have : Finite (P.ResidueField ≃+* P.ResidueField) :=
      Finite.of_injective (fun e ↦ (e : P.ResidueField → P.ResidueField)) DFunLike.coe_injective
    rw [ValuationSubring.inertiaSubgroup]
    infer_instance
  exact ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hI.index_ne_zero hD⟩

/-- Two equal places have the same valuation ring; the isomorphism between the two carriers is
the identity on representatives. -/
private def integersEquivOfEq {P Q : Place k F} (h : P = Q) : P.integers ≃+* Q.integers where
  toFun x := ⟨(x : F), by rw [← h]; exact x.property⟩
  invFun x := ⟨(x : F), by rw [h]; exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
private theorem coe_integersEquivOfEq {P Q : Place k F} (h : P = Q) (x : P.integers) :
    ((integersEquivOfEq h x : Q.integers) : F) = (x : F) := rfl

/-- **The action preserves the degree of a place**: it is transport along `σ`, which identifies
the residue fields of `P` and `σ • P` as `k`-algebras. -/
@[simp]
theorem degree_smul : (σ • P).degree = P.degree := by
  rw [smul_eq_map, degree_map]

end Action

section Restrict

/-- **The action preserves the fibres of restriction**: `σ • P` lies over the same place of
`F / k` as `P` does, because `σ` fixes `F` pointwise. -/
@[simp]
theorem restrict_smul [Algebra.IsIntegral F F'] (σ : F' ≃ₐ[F] F') (P : Place k F') :
    (σ • P).restrict k F = P.restrict k F :=
  restrict_map_restrictScalars P σ

/-- The ramification index is invariant under the action. -/
@[simp]
theorem ramificationIdx_smul (σ : F' ≃ₐ[F] F') (P : Place k F') :
    ramificationIdx F (σ • P) = ramificationIdx F P := by
  rw [ramificationIdx_def, ramificationIdx_def]
  congr 1
  exact Valuation.ext fun f ↦ by simp [valuation_smul, AlgEquiv.commutes]

/-- The relative degree is invariant under the action: `σ⁻¹` induces an isomorphism of the
residue field of `σ • P` with the residue field of `P` over the residue field of the place
below, which is the same for both. -/
@[simp]
theorem relativeDegree_smul [Algebra.IsIntegral F F'] (σ : F' ≃ₐ[F] F') (P : Place k F') :
    relativeDegree k F (σ • P) = relativeDegree k F P := by
  rw [relativeDegree_def k F (σ • P), relativeDegree_def k F P]
  refine Algebra.finrank_eq_of_equiv_equiv
    (IsLocalRing.ResidueField.mapEquiv (integersEquivOfEq (restrict_smul σ P)))
    (IsLocalRing.ResidueField.mapEquiv (integersEquivMap (σ.restrictScalars k) P).symm)
    (RingHom.ext fun z ↦ ?_)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := ((σ • P).restrict k F).integers) z
  have hAB : algebraMap (P.restrict k F).integers P.integers
        (integersEquivOfEq (restrict_smul σ P) x) =
      (integersEquivMap (σ.restrictScalars k) P).symm
        (algebraMap ((σ • P).restrict k F).integers (σ • P).integers x) :=
    Subtype.ext (by simp)
  simpa [IsLocalRing.ResidueField.map_residue] using congrArg (IsLocalRing.residue _) hAB

end Restrict

section Quadratic

variable [FiniteDimensional F F']

/-- A place of a quadratic extension `F' / F` over a place `Q` of degree one which is not fixed by
an automorphism of `F' / F` has degree one: it and its conjugate are two places over `Q`, so by the
fundamental inequality each has ramification index and relative degree one. -/
theorem degree_eq_one_of_smul_ne (hrank : Module.finrank F F' = 2) {Q : Place k F}
    (hQ : Q.degree = 1) (σ : F' ≃ₐ[F] F') {P : Place k F'} (hP : P.restrict k F = Q)
    (hne : σ • P ≠ P) : P.degree = 1 := by
  classical
  have hsum := sum_ramificationIdx_mul_relativeDegree_le_finrank k F Q {P, σ • P}
    (by simp [hP])
  rw [Finset.sum_pair hne.symm, ramificationIdx_smul, relativeDegree_smul, hrank] at hsum
  have he := ramificationIdx_pos (F := F) P
  have hf := one_le_relativeDegree k F P
  have : relativeDegree k F P ≤ 1 := by nlinarith
  rw [degree_eq_degree_restrict_mul_relativeDegree k F P, hP, hQ]
  omega

end Quadratic

section Galois

variable [FiniteDimensional F F'] [IsGalois F F']

/-- **The Galois group acts transitively on the places over a place** (Stichtenoth,
Theorem 3.7.1): if two places of `F' / k` lie over the same place of `F / k`, then some
`F`-automorphism of `F'` carries one to the other. -/
theorem exists_smul_eq_of_restrict_eq {P Q : Place k F'} (h : P.restrict k F = Q.restrict k F) :
    ∃ σ : F' ≃ₐ[F] F', σ • P = Q := by
  classical
  by_contra hcon
  have hcon' : ∀ σ : F' ≃ₐ[F] F', σ • P ≠ Q := fun σ hσ ↦ hcon ⟨σ, hσ⟩
  set s : Finset (Place k F') :=
    (Finset.univ.image fun σ : F' ≃ₐ[F] F' ↦ σ • P) ∪
      (Finset.univ.image fun σ : F' ≃ₐ[F] F' ↦ σ • Q)
  obtain ⟨z, hz⟩ := exists_forall_mem_ord_eq s fun X ↦ if X = Q then 1 else 0
  have hQmem : Q ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ Q⟩)
  have hQz : Q.ord z = 1 := by simpa using hz Q hQmem
  have hz0 : z ≠ 0 := by rintro rfl; simp at hQz
  have hσz : ∀ σ : F' ≃ₐ[F] F', σ z ≠ 0 := fun σ ↦ by simpa using hz0
  -- the norm of `z`, an element of `F`, is the product of the conjugates of `z`
  have hprod : algebraMap F F' (Algebra.norm F z) = ∏ σ : F' ≃ₐ[F] F', σ z :=
    Algebra.norm_eq_prod_automorphisms F z
  -- at `P` every conjugate of `z` has order `0`, since no place of the orbit of `P` is `Q`
  have hPord : P.ord (algebraMap F F' (Algebra.norm F z)) = 0 := by
    rw [hprod, P.ord_prod Finset.univ fun σ _ ↦ hσz σ]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hmem : σ.symm • P ∈ s :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨σ.symm, Finset.mem_univ _, rfl⟩)
    have hval : (σ.symm • P).ord z = P.ord (σ z) := by simp
    rw [← hval, hz _ hmem]
    simp [hcon' σ.symm]
  -- hence the norm has order `0` at the place below
  have hbelow : (P.restrict k F).ord (Algebra.norm F z) = 0 := by
    rw [ord_algebraMap_restrict k F P] at hPord
    have := ramificationIdx_pos (F := F) P
    exact (mul_eq_zero.mp hPord).resolve_left (by exact_mod_cast this.ne')
  -- but at `Q` the conjugates of `z` have nonnegative orders, and the one at `σ = 1` is positive
  have hQord : 0 < Q.ord (algebraMap F F' (Algebra.norm F z)) := by
    rw [hprod, Q.ord_prod Finset.univ fun σ _ ↦ hσz σ]
    refine Finset.sum_pos' (fun σ _ ↦ ?_) ⟨1, Finset.mem_univ _, by simp [hQz]⟩
    have hmem : σ.symm • Q ∈ s :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ.symm, Finset.mem_univ _, rfl⟩)
    have hval : (σ.symm • Q).ord z = Q.ord (σ z) := by simp
    rw [← hval, hz _ hmem]
    split <;> norm_num
  rw [ord_algebraMap_restrict k F Q, ← h, hbelow, mul_zero] at hQord
  exact hQord.false

/-- **The fibres of restriction are the orbits of the Galois group** (Stichtenoth,
Theorem 3.7.1). -/
theorem restrict_eq_iff_exists_smul_eq {P Q : Place k F'} :
    P.restrict k F = Q.restrict k F ↔ ∃ σ : F' ≃ₐ[F] F', σ • P = Q :=
  ⟨exists_smul_eq_of_restrict_eq, by rintro ⟨σ, rfl⟩; rw [restrict_smul]⟩

/-- The places lying over the place below `P` are exactly the places in the orbit of `P`. -/
theorem setOf_restrict_eq_eq_orbit (P : Place k F') :
    {Q : Place k F' | Q.restrict k F = P.restrict k F} = MulAction.orbit (F' ≃ₐ[F] F') P := by
  ext Q
  refine ⟨fun hQ ↦ restrict_eq_iff_exists_smul_eq.mp hQ.symm, ?_⟩
  rintro ⟨σ, rfl⟩
  exact restrict_smul σ P

omit [FiniteDimensional F F'] in
/-- **Orbit--stabilizer for the places over a place**: the number of places of `F' / k` lying
over the place below `P`, times the order of the stabilizer of `P`, is `[F' : F]`. For an infinite
Galois extension both sides are `0` by convention: the fibre is infinite, or it is finite and the
stabilizer has finite index in an infinite group, hence is infinite. -/
theorem ncard_mul_card_stabilizer_eq_finrank (P : Place k F') :
    {Q : Place k F' | Q.restrict k F = P.restrict k F}.ncard *
      Nat.card (MulAction.stabilizer (F' ≃ₐ[F] F') P) = Module.finrank F F' := by
  by_cases hfd : FiniteDimensional F F'
  · rw [← Nat.card_coe_set_eq, setOf_restrict_eq_eq_orbit P, ← Nat.card_prod,
      Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup _ P), IsGalois.card_aut_eq_finrank]
  · have hinf : Infinite (F' ≃ₐ[F] F') :=
      not_finite_iff_infinite.mp fun h ↦ hfd (IsGalois.finiteDimensional_of_finite F F')
    rw [Module.finrank_of_not_finite hfd]
    by_cases hfib : {Q : Place k F' | Q.restrict k F = P.restrict k F}.Finite
    swap
    · rw [Set.Infinite.ncard hfib, zero_mul]
    have horb : Finite (MulAction.orbit (F' ≃ₐ[F] F') P) :=
      (hfib.subset (by rintro _ ⟨σ, rfl⟩; exact restrict_smul σ P)).to_subtype
    rw [mul_eq_zero]
    refine Or.inr ?_
    by_contra hstab
    have hs : Finite (MulAction.stabilizer (F' ≃ₐ[F] F') P) :=
      Nat.finite_of_card_ne_zero hstab
    have : Finite (F' ≃ₐ[F] F') :=
      Finite.of_equiv _ (MulAction.orbitProdStabilizerEquivGroup _ P)
    exact not_finite (F' ≃ₐ[F] F')

/-- **The ramification index is constant on a fibre** (Stichtenoth, Corollary 3.7.2). -/
theorem ramificationIdx_eq_of_restrict_eq {P Q : Place k F'}
    (h : P.restrict k F = Q.restrict k F) : ramificationIdx F P = ramificationIdx F Q := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_restrict_eq h
  rw [ramificationIdx_smul]

/-- **The relative degree is constant on a fibre** (Stichtenoth, Corollary 3.7.2). -/
theorem relativeDegree_eq_of_restrict_eq {P Q : Place k F'}
    (h : P.restrict k F = Q.restrict k F) : relativeDegree k F P = relativeDegree k F Q := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_restrict_eq h
  rw [relativeDegree_smul]

/-- **The fundamental identity in product form** (Stichtenoth, Corollary 3.7.2): for a finite
Galois extension the `r` places over a place all share one ramification index `e` and one relative
degree `f`, and `r · e · f = [F' : F]`.

A Galois extension is separable, so the fundamental identity applies with no further
hypothesis. -/
theorem ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (P : Place k F') :
    {Q : Place k F' | Q.restrict k F = P.restrict k F}.ncard *
        (ramificationIdx F P * relativeDegree k F P) = Module.finrank F F' := by
  have hfin := finite_setOf_restrict_eq (k' := k) (F' := F') k F (P.restrict k F)
  have heq := sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k F
    (P.restrict k F) (s := hfin.toFinset) fun Q ↦ hfin.mem_toFinset
  rw [Finset.sum_congr rfl fun Q hQ ↦ ?_] at heq
  · rwa [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin] at heq
  · rw [← ramificationIdx_eq_of_restrict_eq (hfin.mem_toFinset.mp hQ),
      ← relativeDegree_eq_of_restrict_eq (hfin.mem_toFinset.mp hQ)]

/-- **The residue extensions of a Galois extension of invertible degree are separable**: if
`F' / F` is finite Galois and `[F' : F]` is invertible in `k`, the residue field of every place `P`
of `F'` is separable over that of its restriction to `F`. No hypothesis on `k` is needed. -/
theorem isSeparable_residueField_of_cast_finrank_ne_zero (h : (Module.finrank F F' : k) ≠ 0)
    (P : Place k F') : Algebra.IsSeparable (P.restrict k F).ResidueField P.ResidueField := by
  -- The residue degree divides `[F' : F]`, which is nonzero in the residue field.
  have hκ : (Module.finrank F F' : (P.restrict k F).ResidueField) ≠ 0 := by
    rwa [← map_natCast (algebraMap k _), map_ne_zero]
  have hdvd : relativeDegree k F P ∣ Module.finrank F F' :=
    ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k) (F := F) P ▸
      dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact Algebra.isSeparable_of_cast_finrank_ne_zero
    (relativeDegree_def (k := k) (F := F) P ▸ ne_zero_of_dvd_ne_zero hκ (Nat.cast_dvd_cast hdvd))

/-- The ramification index of a place of the base is the ramification index of any place above
it. -/
theorem ramificationIdxIn_eq_ramificationIdx {P : Place k F} {P' : Place k F'}
    (hP' : P'.restrict k F = P) : P.ramificationIdxIn F' = ramificationIdx F P' := by
  have hex : ∃ Q : Place k F', Q.restrict k F = P := ⟨P', hP'⟩
  rw [ramificationIdxIn_of_exists hex]
  exact ramificationIdx_eq_of_restrict_eq (by rw [hex.choose_spec, hP'])

/-- **The branch contribution of a Galois fibre**: the places over a place `P` of `F` share one
ramification index `e` and one relative degree `f`, and there are `[F' : F] / (e f)` of them, so

`∑_{P' ∣ P} (e(P' ∣ P) - 1) · deg P' = [F' : F] · (1 - 1/e) · deg P`.

This is that identity multiplied by `e`, which clears the division.  Summed over the places of `F`
it turns the degree of the tame different into the branch data `(γ; e₁, …, e_r)` of `F' / F`, whose
deficit the Hurwitz bound is about. -/
theorem ramificationIdxIn_mul_sum_fibre_eq {P : Place k F} {P' : Place k F'}
    (hP' : P'.restrict k F = P) :
    (P.ramificationIdxIn F' : ℤ) *
        ∑ Q ∈ (finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
          ((ramificationIdx F Q : ℤ) - 1) * Q.degree =
      Module.finrank F F' * (((P.ramificationIdxIn F' : ℤ) - 1) * P.degree) := by
  classical
  have hfin := finite_setOf_restrict_eq (k' := k) (F' := F') k F P
  rw [ramificationIdxIn_eq_ramificationIdx hP']
  have hterm : ∀ Q ∈ hfin.toFinset, ((ramificationIdx F Q : ℤ) - 1) * Q.degree =
      ((ramificationIdx F P' : ℤ) - 1) * (relativeDegree k F P' * P.degree) := by
    intro Q hQ
    have hQP : Q.restrict k F = P := hfin.mem_toFinset.mp hQ
    have hres : Q.restrict k F = P'.restrict k F := by rw [hQP, hP']
    have hdeg : (Q.degree : ℤ) = P.degree * relativeDegree k F Q := by
      rw [← hQP]
      exact_mod_cast congrArg (Nat.cast : ℕ → ℤ)
        (degree_eq_degree_restrict_mul_relativeDegree k F Q)
    rw [ramificationIdx_eq_of_restrict_eq hres, hdeg, relativeDegree_eq_of_restrict_eq hres]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin]
  have hfund := ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k) (F := F) P'
  rw [hP'] at hfund
  rw [← hfund]
  push_cast
  ring

end Galois

end Place

end TauCeti
