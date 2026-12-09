/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Frobenius

/-!
# Frobenius-fixed points of a Chevalley datum

Let `D` be a Chevalley datum and `A` a commutative ring of exponential characteristic `p`. The
points of `D` over `A` fixed by the `p ^ k`-power Frobenius `D.frobenius p k A` are the points
whose matrix entries are fixed by `x ↦ x ^ p ^ k`. This file identifies them with the points of
`D` over the fixed ring: if `f : B →+* A` is injective with range the Frobenius-fixed subring
of `A`, then `f` induces an isomorphism from the points of `D` over `B` onto the Frobenius-fixed
points over `A`. For `A` an algebraic closure of `ZMod p` and `B` a field with `q = p ^ k`
elements this is the identification `G(𝔽_q) ≃* G(A)^F` of the finite group of rational points
with the fixed points of the Frobenius, for every isogeny type at once.

The isomorphism is compatible with the root subgroups and the torus. A root element `x_γ(u)` is
Frobenius-fixed exactly when `u ^ p ^ k = u`, so the fixed points of the root subgroup `x_γ(A)`
are the root subgroup `x_γ(B)` of the points over `B`: the finite root groups of an untwisted
group of Lie type are the `x_γ(𝔽_q)`. In the same way the fixed points of the torus are the torus
of the points over `B`.

No generation theorem for the points over a field is used, and none is asserted: the statements
concern the whole point group of the group scheme, not its elementary subgroup.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.pointsMulEquivFixedSubgroupFrobenius`: the isomorphism
  from the points over `B` onto the Frobenius-fixed points over `A`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mem_fixedSubgroup_frobenius_iff`: a point is Frobenius-fixed
  exactly when its matrix entries are.
* `TauCeti.DynkinType.ChevalleyDatum.fixedSubgroup_frobenius_le_of_dvd`: the Frobenius-fixed
  subgroups grow along divisibility of the exponent.
* `TauCeti.DynkinType.ChevalleyDatum.rootSubgroupPoints_mem_fixedSubgroup_frobenius_iff` and
  `TauCeti.DynkinType.ChevalleyDatum.torusPoints_mem_fixedSubgroup_frobenius_iff`: a root element
  or a torus element is Frobenius-fixed exactly when its parameter is.
* `TauCeti.DynkinType.ChevalleyDatum.map_mem_fixedSubgroup_frobenius`,
  `TauCeti.DynkinType.ChevalleyDatum.fixedSubgroup_frobenius_le_range_map` and
  `TauCeti.DynkinType.ChevalleyDatum.range_map_eq_fixedSubgroup_frobenius`: the points over `B`
  map to Frobenius-fixed points, every Frobenius-fixed point comes from `B`, and so the image is
  the whole Frobenius-fixed subgroup.
* `TauCeti.DynkinType.ChevalleyDatum.map_range_rootSubgroupPoints_eq_inf_fixedSubgroup_frobenius`
  and `TauCeti.DynkinType.ChevalleyDatum.map_range_torusPoints_eq_inf_fixedSubgroup_frobenius`:
  the root subgroups and the torus over `B` are the Frobenius-fixed points of those over `A`.
* `TauCeti.DynkinType.ChevalleyDatum.finite_fixedSubgroup_frobenius` and
  `TauCeti.DynkinType.ChevalleyDatum.finite_fixedSubgroup_frobenius_of_charP`: the Frobenius-fixed
  subgroup is finite when the Frobenius-fixed subring is, in particular over a domain of prime
  characteristic `p` for `k ≠ 0`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 10–11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]

/-! ## Frobenius-fixed points -/

/-- A point of a Chevalley datum is fixed by the `p ^ k`-Frobenius exactly when each of its
matrix entries is fixed by `x ↦ x ^ p ^ k`. -/
theorem mem_fixedSubgroup_frobenius_iff {g : D.points A} :
    g ∈ fixedSubgroup (D.frobenius p k A) ↔
      ∀ i j, ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A) i j ^ p ^ k =
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) i j := by
  rw [frobenius_def,
    GeneralLinear.IntegralPointsPresentation.mem_fixedSubgroup_map_iterateFrobenius_iff]
  simp only [mem_frobeniusFixedSubring]

/-- The Frobenius-fixed subgroups grow along divisibility of the exponent. In the motivating
case this is the inclusion `G(𝔽_{p ^ m}) ⊆ G(𝔽_{p ^ l})`. -/
theorem fixedSubgroup_frobenius_le_of_dvd {m l : ℕ} (hml : m ∣ l) :
    fixedSubgroup (D.frobenius p m A) ≤ fixedSubgroup (D.frobenius p l A) := by
  rw [frobenius_def, frobenius_def]
  exact (D.pointsPresentation A).fixedSubgroup_map_iterateFrobenius_le_of_dvd p hml

/-- **A root element is Frobenius-fixed exactly when its parameter is**: `x_γ(u)` is fixed by
the `p ^ k`-Frobenius if and only if `u ^ p ^ k = u`. -/
theorem rootSubgroupPoints_mem_fixedSubgroup_frobenius_iff (γ : Fin t.numRoots) {u : A} :
    D.rootSubgroupPoints γ A (Multiplicative.ofAdd u) ∈ fixedSubgroup (D.frobenius p k A) ↔
      u ^ p ^ k = u := by
  rw [mem_fixedSubgroup, frobenius_rootSubgroupPoints,
    (D.rootSubgroupPoints_injective γ A).eq_iff, Multiplicative.ofAdd.apply_eq_iff_eq]

/-- **A torus element is Frobenius-fixed exactly when its parameter is**: the torus point with
parameter `s` is fixed by the `p ^ k`-Frobenius if and only if `s ^ p ^ k = s`. -/
theorem torusPoints_mem_fixedSubgroup_frobenius_iff {s : Fin t.rank → Aˣ} :
    D.torusPoints A s ∈ fixedSubgroup (D.frobenius p k A) ↔ s ^ p ^ k = s := by
  rw [mem_fixedSubgroup, frobenius_torusPoints, (D.torusPoints_injective A).eq_iff]

/-- The Frobenius-fixed subgroup of the points of a Chevalley datum is finite when the
Frobenius-fixed subring of the value ring is. -/
theorem finite_fixedSubgroup_frobenius [Finite ↥(frobeniusFixedSubring A p k)] :
    Finite ↥(fixedSubgroup (D.frobenius p k A)) := by
  rw [frobenius_def]
  exact (D.pointsPresentation A).finite_fixedSubgroup_map_iterateFrobenius p k

/-- **The Frobenius-fixed points of a Chevalley datum over a domain form a finite group**, in
prime characteristic `p` and for a nontrivial power `p ^ k` of the Frobenius. For an algebraic
closure of `ZMod p` this is the finiteness of the untwisted group of Lie type of the datum over
the field with `p ^ k` elements. -/
theorem finite_fixedSubgroup_frobenius_of_charP [IsDomain A] [Fact p.Prime] [CharP A p]
    (hk : k ≠ 0) : Finite ↥(fixedSubgroup (D.frobenius p k A)) :=
  have := finite_frobeniusFixedSubring A p k hk
  D.finite_fixedSubgroup_frobenius p k A

/-! ## The points over the fixed ring -/

variable {p k A} {B : Type w} [CommRing B] {f : B →+* A}

/-- A point of a Chevalley datum over a value ring that maps into the Frobenius-fixed subring
of `A` is Frobenius-fixed over `A`. -/
theorem map_mem_fixedSubgroup_frobenius (hf : f.range ≤ frobeniusFixedSubring A p k)
    (g : D.points B) :
    (D.pointsPresentation B).map (D.pointsPresentation A) f g ∈
      fixedSubgroup (D.frobenius p k A) := by
  rw [frobenius_def]
  exact (D.pointsPresentation A).map_mem_fixedSubgroup_map_iterateFrobenius
    (D.pointsPresentation B) hf g

/-- **Every Frobenius-fixed point comes from the smaller ring.** If `f : B →+* A` is injective
and its range contains the Frobenius-fixed subring of `A`, every point of a Chevalley datum over
`A` fixed by the `p ^ k`-Frobenius is the image of a point over `B`. -/
theorem fixedSubgroup_frobenius_le_range_map (hinj : Function.Injective f)
    (hf : frobeniusFixedSubring A p k ≤ f.range) :
    fixedSubgroup (D.frobenius p k A) ≤
      ((D.pointsPresentation B).map (D.pointsPresentation A) f).range := by
  rw [frobenius_def]
  exact (D.pointsPresentation A).fixedSubgroup_map_iterateFrobenius_le_range_map
    (D.pointsPresentation B) hinj hf

/-- If `f : B →+* A` is injective with range the Frobenius-fixed subring of `A`, the image of
the points of a Chevalley datum over `B` is the Frobenius-fixed subgroup of its points
over `A`. -/
theorem range_map_eq_fixedSubgroup_frobenius (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) :
    ((D.pointsPresentation B).map (D.pointsPresentation A) f).range =
      fixedSubgroup (D.frobenius p k A) := by
  rw [frobenius_def]
  exact (D.pointsPresentation A).range_map_eq_fixedSubgroup_map_iterateFrobenius
    (D.pointsPresentation B) hinj hf

/-- **The points over the fixed ring are the Frobenius-fixed points.** If `f : B →+* A` is
injective with range the Frobenius-fixed subring of `A`, the points of a Chevalley datum over `B`
are isomorphic, through `f`, to its points over `A` fixed by the `p ^ k`-Frobenius. For `A` an
algebraic closure of `ZMod p` and `B` a field with `q = p ^ k` elements this is
`G(𝔽_q) ≃* G(A)^F`. -/
def pointsMulEquivFixedSubgroupFrobenius (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) :
    D.points B ≃* ↥(fixedSubgroup (D.frobenius p k A)) :=
  ((D.pointsPresentation A).frobeniusFixedMulEquiv (D.pointsPresentation B) hinj hf).trans
    (MulEquiv.subgroupCongr (congrArg fixedSubgroup (D.frobenius_def p k A).symm))

/-- The isomorphism onto the Frobenius-fixed points is the map of points induced by `f`. -/
@[simp]
theorem coe_pointsMulEquivFixedSubgroupFrobenius_apply (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) (g : D.points B) :
    (D.pointsMulEquivFixedSubgroupFrobenius (p := p) (k := k) hinj hf g : D.points A) =
      (D.pointsPresentation B).map (D.pointsPresentation A) f g := by
  rw [pointsMulEquivFixedSubgroupFrobenius, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    GeneralLinear.IntegralPointsPresentation.coe_frobeniusFixedMulEquiv_apply]

/-- The inverse of the isomorphism reads a Frobenius-fixed point as a point over `B`: mapping
it back along `f` returns the point one started from. -/
@[simp]
theorem map_pointsMulEquivFixedSubgroupFrobenius_symm_apply (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) (x : ↥(fixedSubgroup (D.frobenius p k A))) :
    (D.pointsPresentation B).map (D.pointsPresentation A) f
        ((D.pointsMulEquivFixedSubgroupFrobenius hinj hf).symm x) = (x : D.points A) := by
  rw [← D.coe_pointsMulEquivFixedSubgroupFrobenius_apply hinj hf, MulEquiv.apply_symm_apply]

/-- **The finite root groups are the root groups over the fixed ring.** If the range of
`f : B →+* A` is the Frobenius-fixed subring of `A`, the image of the root subgroup `x_γ(B)` is
the group of Frobenius-fixed points of the root subgroup `x_γ(A)`. -/
theorem map_range_rootSubgroupPoints_eq_inf_fixedSubgroup_frobenius
    (hf : f.range = frobeniusFixedSubring A p k) (γ : Fin t.numRoots) :
    (D.rootSubgroupPoints γ B).range.map
        ((D.pointsPresentation B).map (D.pointsPresentation A) f) =
      (D.rootSubgroupPoints γ A).range ⊓ fixedSubgroup (D.frobenius p k A) := by
  ext x
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨⟨_, (D.map_rootSubgroupPoints f γ b).symm⟩, D.map_mem_fixedSubgroup_frobenius hf.le _⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨b, rfl⟩ := hf.ge (mem_frobeniusFixedSubring.mpr
      ((D.rootSubgroupPoints_mem_fixedSubgroup_frobenius_iff p k A γ).mp hu))
    exact ⟨_, ⟨Multiplicative.ofAdd b, rfl⟩, D.map_rootSubgroupPoints f γ _⟩

/-- **The finite torus is the torus over the fixed ring.** If `f : B →+* A` is injective with
range the Frobenius-fixed subring of `A`, the image of the torus of the points over `B` is the
group of Frobenius-fixed points of the torus of the points over `A`. -/
theorem map_range_torusPoints_eq_inf_fixedSubgroup_frobenius (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) :
    (D.torusPoints B).range.map ((D.pointsPresentation B).map (D.pointsPresentation A) f) =
      (D.torusPoints A).range ⊓ fixedSubgroup (D.frobenius p k A) := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨⟨_, (D.map_torusPoints f s).symm⟩, D.map_mem_fixedSubgroup_frobenius hf.le _⟩
  · rintro ⟨⟨s, rfl⟩, hs⟩
    have hs' : s ^ p ^ k = s := (D.torusPoints_mem_fixedSubgroup_frobenius_iff p k A).mp hs
    -- A Frobenius-fixed unit and its inverse both come from `B`, hence so does the unit.
    have hfix : ∀ u : Aˣ, u ^ p ^ k = u → ∃ b : B, f b = u := fun u hu =>
      hf.ge (mem_frobeniusFixedSubring.mpr (by rw [← Units.val_pow_eq_pow_val, hu]))
    have hlift : ∀ i, ∃ b : Bˣ, Units.map f.toMonoidHom b = s i := fun i => by
      have hi : s i ^ p ^ k = s i := congrFun hs' i
      obtain ⟨b, hb⟩ := hfix (s i) hi
      obtain ⟨c, hc⟩ := hfix (s i)⁻¹ (by rw [inv_pow, hi])
      refine ⟨⟨b, c, hinj ?_, hinj ?_⟩, Units.ext hb⟩
      · rw [map_mul, hb, hc, Units.mul_inv, map_one]
      · rw [map_mul, hb, hc, Units.inv_mul, map_one]
    choose b hb using hlift
    exact ⟨_, ⟨b, rfl⟩, (D.map_torusPoints f b).trans (congrArg (D.torusPoints A) (funext hb))⟩

end

end TauCeti.DynkinType.ChevalleyDatum
