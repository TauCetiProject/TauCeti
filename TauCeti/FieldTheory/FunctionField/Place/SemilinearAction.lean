/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Semilinear group actions on the places of a function field

Let a group `G` act by field automorphisms on a field `F` and on a subfield `k` of constants,
compatibly: `g (c x) = g c · g x` for `c ∈ k` and `x ∈ F`. The elements of `G` need not fix `k`
pointwise. The basic example is the Galois group of `k / k₀` acting on the function field
`F = F₀ · k` of a curve over `k₀` after extension of constants. Then `G` permutes the places of
`F / k`: the valuation of `g • P` is `v_P ∘ g⁻¹`, the transport of places along a semilinear
isomorphism (`TauCeti.Place.equivOfRingEquiv`). Residue degrees over `k` are preserved, although
`g` identifies the residue fields of `P` and `g • P` only semilinearly.

If `G` is a topological group and every function has an open stabilizer, then so has every place,
because a place of an algebraic function field is the only pole of some function.

When `G` fixes an intermediate field pointwise, the action is that of the automorphism group of
`F` over this field (`TauCeti.Place.semilinear_smul_eq_toAlgAut_smul`).

## Main definitions

* `TauCeti.Place.instMulActionSemilinear`: the action of `G` on `Place k F`.

## Main results

* `TauCeti.Place.valuation_semilinear_smul`, `TauCeti.Place.ord_semilinear_smul`: the valuation and
  the order function of `g • P`.
* `TauCeti.Place.degree_semilinear_smul`: the action preserves the degree of a place.
* `TauCeti.Place.exists_semilinear_smul_ne`: an element that moves a constant moves a
  place.
* `TauCeti.Place.isOpen_stabilizer_of_forall_isOpen_stabilizer`: the stabilizer of a place is open
  when the stabilizers of the functions are.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections III.5 and III.6.
-/

public section

namespace TauCeti.Place

variable {k F G : Type*} [Field k] [Field F] [Algebra k F] [Group G] [MulSemiringAction G k]
  [MulSemiringAction G F] [SMulDistribClass G k F]

variable (k F) in
/-- The automorphisms of `F` and `k` given by an element of `G` are compatible. -/
theorem toRingEquiv_algebraMap (g : G) (c : k) :
    MulSemiringAction.toRingEquiv G F g (algebraMap k F c) =
      algebraMap k F (MulSemiringAction.toRingEquiv G k g c) :=
  (algebraMap.smul' g c F).symm

/-- **A semilinear group action on a function field permutes its places**: the valuation of `g • P`
is `v_P ∘ g⁻¹`. -/
noncomputable instance instMulActionSemilinear : MulAction G (Place k F) where
  smul g := equivOfRingEquiv (MulSemiringAction.toRingEquiv G k g)
    (MulSemiringAction.toRingEquiv G F g) (toRingEquiv_algebraMap k F g)
  one_smul P := Place.ext (Valuation.ext fun x ↦
    (valuation_equivOfRingEquiv _ _ _ P x).trans (congrArg P.valuation (by simp [-map_one])))
  mul_smul g h P := Place.ext (Valuation.ext fun x ↦ by
    refine (valuation_equivOfRingEquiv _ _ _ P x).trans (.symm ?_)
    refine (valuation_equivOfRingEquiv _ _ _ _ x).trans ?_
    refine (valuation_equivOfRingEquiv _ _ _ P _).trans (congrArg P.valuation ?_)
    simp [-map_mul, mul_smul])

/-- The action on places is transport along the semilinear automorphism given by `g`. -/
theorem semilinear_smul_def (g : G) (P : Place k F) :
    g • P = equivOfRingEquiv (MulSemiringAction.toRingEquiv G k g)
      (MulSemiringAction.toRingEquiv G F g) (toRingEquiv_algebraMap k F g) P :=
  (rfl)

variable (g : G) (P : Place k F)

/-- The valuation of `g • P` is the valuation of `P` composed with `g⁻¹`. -/
@[simp]
theorem valuation_semilinear_smul (x : F) : (g • P).valuation x = P.valuation (g⁻¹ • x) := by
  simp [semilinear_smul_def]

/-- The action moves the valuation along `g`. -/
theorem valuation_semilinear_smul_smul (x : F) : (g • P).valuation (g • x) = P.valuation x := by
  simp

/-- The order at `g • P` is the order at `P` composed with `g⁻¹`. -/
@[simp]
theorem ord_semilinear_smul (x : F) : (g • P).ord x = P.ord (g⁻¹ • x) := by
  simp [semilinear_smul_def]

/-- The action moves the order function along `g`. -/
theorem ord_semilinear_smul_smul (x : F) : (g • P).ord (g • x) = P.ord x := by
  simp

/-- A function is regular at `g • P` exactly when its translate by `g⁻¹` is regular at `P`. -/
theorem mem_integers_semilinear_smul_iff {x : F} :
    x ∈ (g • P).integers ↔ g⁻¹ • x ∈ P.integers := by
  simp

/-- **A semilinear action preserves the degree of a place**, although it need not fix the
constants. -/
@[simp]
theorem degree_semilinear_smul : (g • P).degree = P.degree := by
  rw [semilinear_smul_def, degree_equivOfRingEquiv]

/-- If `G` fixes pointwise a field `F₀` between the constants and `F`, then `G` acts on the places
through the automorphism group of `F / F₀`. -/
theorem semilinear_smul_eq_toAlgAut_smul (F₀ : Type*) [Field F₀] [Algebra k F₀] [Algebra F₀ F]
    [IsScalarTower k F₀ F] [SMulCommClass G F₀ F] :
    g • P = MulSemiringAction.toAlgAut G F₀ F g • P :=
  Place.ext (Valuation.ext fun x ↦ by
    rw [valuation_semilinear_smul, valuation_smul, ← AlgEquiv.aut_inv, ← map_inv]
    simp)

omit P in
variable {g} in
/-- **The action on places is as faithful as the action on the constants**: on an algebraic function
field, an element that moves a constant moves a place. If `g` fixed every place, then `g z` and `z`
would have the same divisor, hence an algebraic ratio, for every `z ≠ 0`. Comparing the ratios for a
transcendental `x` and for `x - c` shows that `g` fixes `c`. -/
theorem exists_semilinear_smul_ne (hF : IsFunctionField k F) {c : k} (hc : g • c ≠ c) :
    ∃ P : Place k F, g • P ≠ P := by
  by_contra! h
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have halg (z : F) (hz : z ≠ 0) : IsAlgebraic k (g • z / z) := by
    by_contra ht
    obtain ⟨P, hP⟩ := exists_ord_pos hF ht
    have hP' := ord_semilinear_smul_smul g P z
    rw [h P] at hP'
    rw [P.ord_div ((smul_ne_zero_iff_ne g).mpr hz) hz, hP', sub_self] at hP
    exact hP.false
  -- The ratio of `g x` and `x` is `g d / d` for every constant `d`.
  have key (d : k) : algebraMap k F (g • d) = g • x / x * algebraMap k F d := by
    have hxd : x - algebraMap k F d ≠ 0 := fun h₀ ↦
      hx (sub_eq_zero.mp h₀ ▸ isAlgebraic_algebraMap d)
    have ha := halg x hx.ne_zero
    have hb := halg _ hxd
    have e : (g • x / x - g • (x - algebraMap k F d) / (x - algebraMap k F d)) * x =
        algebraMap k F (g • d) -
          g • (x - algebraMap k F d) / (x - algebraMap k F d) * algebraMap k F d := by
      have := hx.ne_zero
      rw [smul_sub, ← algebraMap.smul']
      field_simp
      ring
    by_cases hab : g • x / x = g • (x - algebraMap k F d) / (x - algebraMap k F d)
    · rw [← hab, sub_self, zero_mul] at e
      exact sub_eq_zero.mp e.symm
    · refine absurd ?_ hx
      rw [eq_div_of_mul_eq (sub_ne_zero.mpr hab) ((mul_comm _ _).trans e), div_eq_mul_inv]
      exact ((isAlgebraic_algebraMap _).sub (hb.mul (isAlgebraic_algebraMap d))).mul (ha.sub hb).inv
  have h₁ := key 1
  rw [smul_one, map_one, mul_one] at h₁
  exact hc ((algebraMap k F).injective (by rw [key, ← h₁, one_mul]))

/-- **The stabilizer of a place is open** if a topological group acts semilinearly on an algebraic
function field and every function has an open stabilizer: a place is the only pole of some function,
and an element of the group fixing that function fixes the place. -/
theorem isOpen_stabilizer_of_forall_isOpen_stabilizer [TopologicalSpace G]
    [SeparatelyContinuousMul G] (hF : IsFunctionField k F)
    (hopen : ∀ x : F, IsOpen (MulAction.stabilizer G x : Set G)) (P : Place k F) :
    IsOpen (MulAction.stabilizer G P : Set G) := by
  obtain ⟨z, hz, hz'⟩ := P.exists_ord_neg_and_forall_ne_ord_nonneg hF
  refine Subgroup.isOpen_mono (fun g hg ↦ ?_) (hopen z)
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  by_contra hne
  have h := hz' _ hne
  rw [← hg, ord_semilinear_smul_smul] at h
  exact hz.not_ge h

end TauCeti.Place
