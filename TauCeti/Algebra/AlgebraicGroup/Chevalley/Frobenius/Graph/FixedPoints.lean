/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Graph.Automorphism

/-!
# Fixed points of graph–Frobenius maps on the simply connected Chevalley group

Let `σ` be a symmetry of the Dynkin diagram of a valid type `t`, with pinned graph automorphism
`γ_σ` of the simply connected Chevalley group `G_sc(t)`, and let `A` be a commutative ring of
exponential characteristic `p`. This file studies the fixed points of the **graph–Frobenius map**
`γ_σ ∘ Frob_q`, for `q = p ^ k`. When `p` is prime, `k ≠ 0` and `A` is an algebraic closure of
`ZMod p`, it is the Steinberg endomorphism whose fixed points are the twisted groups `²A_n(q)`,
`²D_n(q)`, `³D₄(q)` and `²E₆(q)`; for `σ = 1` it is the Frobenius itself. In characteristic zero
or for `k = 0` the Frobenius is the identity and the map is `γ_σ`.

The two factors commute, so if `σ ^ r = 1` the `r`-th power of the graph–Frobenius map is the
`q ^ r`-Frobenius (`TauCeti.DynkinType.chevalleyGraphAut_comp_frobenius_pow`). Its fixed points
are therefore fixed by the `q ^ r`-Frobenius, and so are points over the subring of `A` fixed by
`x ↦ x ^ q ^ r`. Consequently the fixed points do not change when `A` is replaced by a smaller
ring containing that subring: if `f : B →+* A` is injective and its range contains the elements
fixed by `x ↦ x ^ q ^ r`, then `f` induces an isomorphism from the fixed points of the
graph–Frobenius map of `G_sc(t)(B)` onto those of `G_sc(t)(A)`.

These statements hold for all `p`, `k` and `r`, and assert no finiteness. The fixed points form
a finite group when the subring of `A` fixed by `x ↦ x ^ q ^ r` is finite for some `r` with
`σ ^ r = 1`; this holds when `A` is a domain, `p` is prime and `k ≠ 0`, with `r` the order of
`σ`. When `p` is prime, `k ≠ 0`, `r ≠ 0` and `A` is an algebraic closure of `ZMod p`, taking
`B` the field with `q ^ r` elements presents the twisted group as a subgroup of the finite group
`G_sc(t)(𝔽_{q ^ r})`, in the way `SU_n(q)` sits in `SL_n(𝔽_{q²})`.

## Main definitions

* `TauCeti.DynkinType.graphFrobeniusFixedMulEquiv`: the isomorphism from the fixed points of
  the graph–Frobenius map over `B` onto its fixed points over `A`.

## Main results

* `TauCeti.DynkinType.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius`:
  if `σ ^ r = 1`, the fixed points of `γ_σ ∘ Frob_{p ^ k}` are fixed by `Frob_{p ^ (k * r)}`.
* `TauCeti.DynkinType.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_range_map`: every fixed
  point is the image of a point over the smaller ring.
* `TauCeti.DynkinType.map_fixedSubgroup_chevalleyGraphAut_comp_frobenius`: the descent to a
  smaller ring, as an equality of subgroups.
* `TauCeti.DynkinType.finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius`: the fixed points
  form a finite group when the subring fixed by `x ↦ x ^ p ^ (k * r)` is finite.
* `TauCeti.DynkinType.finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius_of_isDomain`: over a
  domain of prime characteristic `p` and for `k ≠ 0`, the fixed points form a finite group.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*,
  §§1.17–1.19.
-/

public section

namespace TauCeti.DynkinType

universe v w

noncomputable section

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
variable (hσ : σ ∈ t.diagramSymmetry) (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]

/-- If `σ ^ r = 1`, every fixed point of the graph–Frobenius map `γ_σ ∘ Frob_{p ^ k}` is fixed
by the Frobenius `Frob_{p ^ (k * r)}`. -/
theorem fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius {r : ℕ}
    (hr : σ ^ r = 1) :
    fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k A)) ≤
      fixedSubgroup ((t.scChevalleyDatum ht).frobenius p (k * r) A) := by
  -- Read the composite as an element of the monoid of endomorphisms under composition.
  have h := fixedSubgroup_le_fixedSubgroup_pow
    (show _root_.Monoid.End ((t.scChevalleyDatum ht).points A) from
      (t.chevalleyGraphAut ht hσ A : _ →* _).comp ((t.scChevalleyDatum ht).frobenius p k A)) r
  rwa [t.chevalleyGraphAut_comp_frobenius_pow ht hσ p k A hr] at h

/-- **The fixed points of a graph–Frobenius map form a finite group when the relevant
Frobenius-fixed subring is finite.** If `σ ^ r = 1` and the subring of `A` fixed by
`x ↦ x ^ p ^ (k * r)` is finite, the fixed points of `γ_σ ∘ Frob_{p ^ k}` form a finite group.
The value ring need not be a domain. -/
theorem finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius {r : ℕ} (hr : σ ^ r = 1)
    [Finite ↥(frobeniusFixedSubring A p (k * r))] :
    Finite ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k A))) :=
  have := (t.scChevalleyDatum ht).finite_fixedSubgroup_frobenius p (k * r) A
  Finite.of_injective _ (Subgroup.inclusion_injective
    (t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius ht hσ p k A hr))

/-- **The fixed points of a graph–Frobenius map over a domain form a finite group**, in prime
characteristic `p`, stated as `p ≠ 1` for the exponential characteristic, and for a nontrivial
power `p ^ k` of the Frobenius. For an algebraic closure of `ZMod p` these are the fixed points
of the Steinberg endomorphism of an ordinary or graph-twisted group of Lie type. In
characteristic zero or for `k = 0` the map is the graph automorphism itself, whose fixed points
need not form a finite group. -/
theorem finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius_of_isDomain [IsDomain A]
    (hp : p ≠ 1) (hk : k ≠ 0) :
    Finite ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k A))) :=
  have := finite_frobeniusFixedSubring_of_ne_one A p hp (k * orderOf σ)
    (mul_ne_zero hk (orderOf_pos σ).ne')
  t.finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius ht hσ p k A (pow_orderOf_eq_one σ)

/-! ## Descent to a smaller ring -/

variable {p k A} {B : Type w} [CommRing B] {f : B →+* A}

/-- **Every fixed point of a graph–Frobenius map comes from the smaller ring.** Let `σ ^ r = 1`
and let `f : B →+* A` be injective with range containing every element of `A` fixed by
`x ↦ x ^ p ^ (k * r)`. Then every fixed point of `γ_σ ∘ Frob_{p ^ k}` on `G_sc(t)(A)` is the
image of a point of `G_sc(t)(B)`. -/
theorem fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_range_map
    (hinj : Function.Injective f) {r : ℕ} (hr : σ ^ r = 1)
    (hf : frobeniusFixedSubring A p (k * r) ≤ f.range) :
    fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k A)) ≤
      (((t.scChevalleyDatum ht).pointsPresentation B).map
        ((t.scChevalleyDatum ht).pointsPresentation A) f).range :=
  (t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius ht hσ p k A
      hr).trans
    ((t.scChevalleyDatum ht).fixedSubgroup_frobenius_le_range_map hinj hf)

variable [ExpChar B p]

/-- **Descent of the fixed points of a graph–Frobenius map.** Let `σ ^ r = 1` and let
`f : B →+* A` be injective with range containing every element of `A` fixed by
`x ↦ x ^ p ^ (k * r)`. Then `f` maps the fixed points of `γ_σ ∘ Frob_{p ^ k}` on `G_sc(t)(B)`
onto its fixed points on `G_sc(t)(A)`. -/
theorem map_fixedSubgroup_chevalleyGraphAut_comp_frobenius (hinj : Function.Injective f)
    {r : ℕ} (hr : σ ^ r = 1) (hf : frobeniusFixedSubring A p (k * r) ≤ f.range) :
    (fixedSubgroup ((t.chevalleyGraphAut ht hσ B : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k B))).map
      (((t.scChevalleyDatum ht).pointsPresentation B).map
        ((t.scChevalleyDatum ht).pointsPresentation A) f) =
    fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k A)) :=
  MonoidHom.map_fixedSubgroup_eq_of_injective _
    (t.map_comp_chevalleyGraphAut_comp_frobenius ht hσ f)
    (((t.scChevalleyDatum ht).pointsPresentation B).map_injective _ hinj)
    (t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_range_map ht hσ hinj hr hf)

/-- **The fixed points of a graph–Frobenius map descend to a smaller ring.** Let `σ ^ r = 1` and
let `f : B →+* A` be an injective ring homomorphism whose range contains every element of `A`
fixed by `x ↦ x ^ p ^ (k * r)`. Then `f` induces an isomorphism from the fixed points of
`γ_σ ∘ Frob_{p ^ k}` on `G_sc(t)(B)` onto its fixed points on `G_sc(t)(A)`. Here `A` and `B`
are any commutative rings of exponential characteristic `p`; no condition is imposed on `k` or
`r`.

The finite-field case is the specialization to `p` prime, `k ≠ 0`, `r ≠ 0`, `A` an algebraic
closure of `ZMod p` and `B` a field with `p ^ (k * r)` elements: then the fixed points over the
algebraic closure are the fixed points on the finite group `G_sc(t)(B)`. -/
def graphFrobeniusFixedMulEquiv (hinj : Function.Injective f) {r : ℕ} (hr : σ ^ r = 1)
    (hf : frobeniusFixedSubring A p (k * r) ≤ f.range) :
    ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ B : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k B))) ≃*
      ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k A))) :=
  MonoidHom.fixedSubgroupCongrOfInjective _
    (t.map_comp_chevalleyGraphAut_comp_frobenius ht hσ f)
    (((t.scChevalleyDatum ht).pointsPresentation B).map_injective _ hinj)
    (t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_range_map ht hσ hinj hr hf)

/-- The descent isomorphism is the map of points induced by `f`. -/
@[simp]
theorem coe_graphFrobeniusFixedMulEquiv_apply (hinj : Function.Injective f) {r : ℕ}
    (hr : σ ^ r = 1) (hf : frobeniusFixedSubring A p (k * r) ≤ f.range)
    (x : ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ B : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k B)))) :
    (t.graphFrobeniusFixedMulEquiv ht hσ hinj hr hf x : (t.scChevalleyDatum ht).points A) =
      ((t.scChevalleyDatum ht).pointsPresentation B).map
        ((t.scChevalleyDatum ht).pointsPresentation A) f x := by
  rw [graphFrobeniusFixedMulEquiv, MonoidHom.coe_fixedSubgroupCongrOfInjective_apply]

/-- The inverse of the descent isomorphism reads a fixed point over `A` as a point over `B`:
mapping it back along `f` returns the point one started from. -/
@[simp]
theorem map_graphFrobeniusFixedMulEquiv_symm_apply (hinj : Function.Injective f) {r : ℕ}
    (hr : σ ^ r = 1) (hf : frobeniusFixedSubring A p (k * r) ≤ f.range)
    (y : ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k A)))) :
    ((t.scChevalleyDatum ht).pointsPresentation B).map
        ((t.scChevalleyDatum ht).pointsPresentation A) f
        ((t.graphFrobeniusFixedMulEquiv ht hσ hinj hr hf).symm y :
          (t.scChevalleyDatum ht).points B) =
      (y : (t.scChevalleyDatum ht).points A) := by
  rw [graphFrobeniusFixedMulEquiv, MonoidHom.map_fixedSubgroupCongrOfInjective_symm_apply]

end

end TauCeti.DynkinType
