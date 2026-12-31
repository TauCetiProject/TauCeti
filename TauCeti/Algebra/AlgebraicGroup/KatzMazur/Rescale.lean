/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.KatzMazur.Extension
import TauCeti.Algebra.Algebra.Hom

/-!
# The Katz–Mazur group scheme only depends on the unit modulo `n`-th powers

Let `R` be a commutative ring, `n` a nonzero natural number and `ε`, `u` units of `R`. The
Katz–Mazur group schemes `T_ε` and `T_{ε u ^ n}` are isomorphic, through the map

```text
  T_ε → T_{ε u ^ n},  (i, s) ↦ (i, u ^ i s),
```

which respects the inclusions of `μ_n` and the projections to `ℤ/n`. Thus the class of the extension
`0 → μ_n → T_ε → ℤ/n → 0` only depends on the class of `ε` in `Rˣ / (Rˣ) ^ n`.

## Main declarations

* `TauCeti.KatzMazurGroup.rescalePair`: the homomorphism `(m, s) ↦ (m, u ^ m s)` on pairs.
* `TauCeti.KatzMazurGroup.rescaleEquiv`: the isomorphism of the coordinate rings of `T_{ε u ^ n}`
  and `T_ε`.
* `TauCeti.KatzMazurGroup.rescaleEquiv_projection`, `TauCeti.KatzMazurGroup.inclusion_rescaleEquiv`:
  it is an isomorphism of extensions of `ℤ/n` by `μ_n`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Interlude 8.7.
* R. Schoof, *Abelian varieties over cyclotomic fields with good reduction everywhere*,
  Math. Ann. 325 (2003), §2.
-/

public section

namespace TauCeti.KatzMazurGroup

universe u

noncomputable section

section Pairs

variable {R : Type*} [CommSemiring R] {n : ℕ} {ε ε' u : Rˣ}
variable (A : Type*) [CommSemiring A] [Algebra R A]

/-- For `ε' = ε u ^ n`, the homomorphism `(m, s) ↦ (m, u ^ m s)` from pairs with `s ^ n = ε ^ m` to
pairs with `s ^ n = ε' ^ m`. -/
def rescalePair (h : ε' = ε * u ^ n) : pairSubgroup n ε A →* pairSubgroup n ε' A :=
  (((MonoidHom.fst _ _).prod
    ((zpowersHom Aˣ (Units.map (algebraMap R A : R →* A) u)).comp (MonoidHom.fst _ _) *
      MonoidHom.snd _ _)).comp (Subgroup.subtype _)).codRestrict _ fun x ↦ by
    have hx := (mem_pairSubgroup n ε).1 x.property
    rw [mem_pairSubgroup, h]
    simp only [MonoidHom.comp_apply, MonoidHom.prod_apply, mul_apply, Subgroup.subtype_apply,
      MonoidHom.coe_fst, MonoidHom.coe_snd, zpowersHom_apply, mul_pow, hx, map_mul, map_pow,
      mul_zpow]
    rw [mul_comm, ← zpow_natCast, ← zpow_natCast, zpow_comm]

variable {A}

@[simp]
theorem coe_rescalePair (h : ε' = ε * u ^ n) (x : pairSubgroup n ε A) :
    (rescalePair A h x : Multiplicative ℤ × Aˣ) =
      (x.val.1, Units.map (algebraMap R A : R →* A) u ^ x.val.1.toAdd * x.val.2) :=
  (rfl)

@[simp]
theorem rescalePair_shift (h : ε' = ε * u ^ n) : rescalePair A h (shift n ε A) = shift n ε' A :=
  Subtype.ext <| by simp [h, mul_comm]

theorem pairMap_rescalePair {B : Type*} [CommSemiring B] [Algebra R B] (h : ε' = ε * u ^ n)
    (φ : A →ₐ[R] B) (x : pairSubgroup n ε A) :
    pairMap n ε' φ (rescalePair A h x) = rescalePair B h (pairMap n ε φ x) :=
  Subtype.ext <| by
    simp only [coe_pairMap, coe_rescalePair, map_mul, map_zpow,
      AlgHom.units_map_units_map_algebraMap]

end Pairs

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {ε ε' u : Rˣ}
variable {A : Type*} [CommRing A] [Algebra R A]

/-- The algebra homomorphism underlying `rescaleEquiv`. -/
private def rescaleAlgHom (h : ε' = ε * u ^ n) : coordinateRing n ε' →ₐ[R] coordinateRing n ε :=
  (equivPi n ε).symm.toAlgHom.comp <| AlgHom.pi fun i ↦ point (rescalePair _ h (rootPair ε i))

private theorem point_comp_rescaleAlgHom (h : ε' = ε * u ^ n) (x : pairSubgroup n ε A) :
    (point x).comp (rescaleAlgHom h) = point (rescalePair A h x) := by
  induction x using pairSubgroup_induction with
  | mul_shift_zpow x k hx =>
    rw [point_mul_shift_zpow, hx, map_mul, map_zpow, rescalePair_shift, point_mul_shift_zpow]
  | pairMap_rootPair i g =>
    rw [← comp_point, point_rootPair, ← pairMap_rescalePair, ← comp_point, AlgHom.comp_assoc]
    congr 1
    exact AlgHom.ext fun _ ↦ component_equivPi_symm n ε _ i

/-- The bialgebra homomorphism underlying `rescaleEquiv`. -/
private def rescaleHom (h : ε' = ε * u ^ n) : coordinateRing n ε' →ₐc[R] coordinateRing n ε :=
  bialgHomOfPoint (rescaleAlgHom h)
    (by rw [point_comp_rescaleAlgHom, map_one, counitAlgHom_eq, counit_eq_point_one])
    fun x y ↦ by
      rw [point_comp_rescaleAlgHom, point_comp_rescaleAlgHom, point_comp_rescaleAlgHom,
        comulAlgHom_eq, productMap_point_comp_comul, map_mul]

private theorem point_comp_rescaleHom (h : ε' = ε * u ^ n) (x : pairSubgroup n ε A) :
    (point x).comp (rescaleHom h : _ →ₐ[R] _) = point (rescalePair A h x) := by
  rw [rescaleHom, toAlgHom_bialgHomOfPoint, point_comp_rescaleAlgHom]

private theorem rescaleHom_rescaleHom {v : Rˣ} (h : ε' = ε * u ^ n) (h' : ε = ε' * v ^ n)
    (huv : u * v = 1) (x : coordinateRing n ε) : rescaleHom h (rescaleHom h' x) = x := by
  ext i
  have hx (y : pairSubgroup n ε (AdjoinRoot (relation n ε i))) :
      rescalePair _ h' (rescalePair _ h y) = y := by
    refine Subtype.ext (Prod.ext rfl ?_)
    simp [← mul_assoc, ← mul_zpow, ← map_mul, mul_comm v, huv]
  have key := DFunLike.congr_fun (point_comp_rescaleHom h (rootPair ε i)) (rescaleHom h' x)
  have key' := DFunLike.congr_fun (point_comp_rescaleHom h' (rescalePair _ h (rootPair ε i))) x
  rw [hx, point_rootPair] at key'
  rw [point_rootPair] at key
  exact key.trans key'

/-- **The Katz–Mazur group scheme only depends on `ε` modulo `n`-th powers.** For `ε' = ε u ^ n`,
this is the isomorphism of coordinate rings corresponding to the isomorphism of group schemes
`T_ε ≃ T_ε'`, `(i, s) ↦ (i, u ^ i s)`. -/
def rescaleEquiv (h : ε' = ε * u ^ n) : coordinateRing n ε' ≃ₐc[R] coordinateRing n ε :=
  have h' : ε = ε' * u⁻¹ ^ n := by rw [h, inv_pow, mul_inv_cancel_right]
  .ofBialgHom (rescaleHom h) (rescaleHom h')
    (BialgHom.ext (rescaleHom_rescaleHom h h' (mul_inv_cancel u)))
    (BialgHom.ext (rescaleHom_rescaleHom h' h (inv_mul_cancel u)))

/-- The isomorphism `T_ε ≃ T_ε'` takes the point given by a pair `(m, s)` to the point given by
`(m, u ^ m s)`. -/
@[simp]
theorem point_rescaleEquiv (h : ε' = ε * u ^ n) (x : pairSubgroup n ε A)
    (y : coordinateRing n ε') :
    point x (rescaleEquiv h y) = point (rescalePair A h x) y :=
  DFunLike.congr_fun (point_comp_rescaleHom h x) y

/-- The isomorphism `T_ε ≃ T_ε'` is compatible with the projections to `ℤ/n`. -/
@[simp]
theorem rescaleEquiv_projection (h : ε' = ε * u ^ n)
    (f : ConstantGroup.coordinateRing R (Multiplicative (ZMod n))) :
    rescaleEquiv h (projection n ε' f) = projection n ε f := by
  ext i
  simp [← point_rootPair]

/-- The isomorphism `T_ε ≃ T_ε'` is compatible with the inclusions of `μ_n`. -/
@[simp]
theorem inclusion_rescaleEquiv (h : ε' = ε * u ^ n) (x : coordinateRing n ε') :
    inclusion n ε (rescaleEquiv h x) = inclusion n ε' x := by
  have hg : rescalePair _ h (generatorPair n ε) = generatorPair n ε' := by ext <;> simp
  rw [inclusion_apply, point_rescaleEquiv, hg, inclusion_apply]

end

end TauCeti.KatzMazurGroup
