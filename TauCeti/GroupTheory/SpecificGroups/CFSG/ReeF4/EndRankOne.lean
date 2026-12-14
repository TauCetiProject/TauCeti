/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.RankOne.Product
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.Weyl
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.RankOne

/-!
# The rank-one subgroup `SL₂(q)` of the Ree F₄ fixed-point group

For `q = 2^(2m+1)` put `θ = 2^m`, so that `2θ² = q`. The Steinberg endomorphism `F` of the Ree
group `²F₄(q)` reverses the four nodes `0 — 1 ⇒ 2 — 3` of the Dynkin diagram, so on the simple
roots it has the two orbits `{α₀, α₃}` and `{α₁, α₂}`. This file treats the first orbit, whose two
roots are orthogonal.

The two rank-one subgroups `L₀` and `S₃` of the ambient group at the end nodes, the images of
`TauCeti.F4ShortRoot.PrimeField.longRankOnePoints` and
`TauCeti.F4ShortRoot.PrimeField.shortRankOnePoints`, are copies of `SL₂` over the algebraic
closure that commute and meet trivially. The Steinberg endomorphism exchanges them: for a matrix
`g`, with `φ` the Frobenius `x ↦ x²` applied to the entries,

```text
F(L₀(g)) = S₃(φ^m g),      F(S₃(g)) = L₀(φ^(m+1) g).
```

Hence a product `L₀(g) S₃(h)` is fixed exactly when `g` has entries in the field with `q` elements
and `h = φ^m g`. The fixed points of `F` in `L₀ S₃` are therefore the image of the embedding

```text
fixedEndRankOne : SL₂(q) → ²F₄(q),      g ↦ L₀(g) S₃(φ^m g),
```

a copy of `SL₂(q)` in the Ree group: the rank-one subgroup attached to the orbit `{α₀, α₃}`.
Its upper and lower unitriangular matrices give the two twisted root groups of that orbit,

```text
x₀(t) x₃(t^θ)      and      x₋₀(t) x₋₃(t^θ),      t ∈ 𝔽_q,
```

which are the fixed points of `F` in the products of the two positive and of the two negative
root subgroups at the end nodes. Its diagonal matrices are the torus elements `h(a, 1)` of
`TauCeti.ReeF4LieIndex.fixedTorus`, and it contains the Weyl representative
`TauCeti.ReeF4LieIndex.fixedEndWeylRepresentative`.

The twisted root groups of the other orbit `{α₁, α₂}`, which are not abelian, the unipotent
radical, and the Bruhat decomposition of the fixed-point group are not constructed here.

## Main declarations

* `TauCeti.ReeF4LieIndex.steinberg_longRankOnePoints` and
  `TauCeti.ReeF4LieIndex.steinberg_shortRankOnePoints`: the Steinberg endomorphism on the rank-one
  subgroups of the ambient group.
* `TauCeti.ReeF4LieIndex.longRankOnePoints_mul_shortRankOnePoints_mem_fixedSubgroup_steinberg_iff`:
  the fixed points in the product of the two end-node rank-one subgroups.
* `TauCeti.ReeF4LieIndex.fixedEndRankOne`: the embedding of `SL₂(q)`.
* `TauCeti.ReeF4LieIndex.mem_range_fixedEndRankOne_iff`: its image is the intersection of the
  fixed-point group with the product of the two end-node rank-one subgroups.
* `longRankOnePoints_mul_shortRankOnePoints_transvection_mem_fixedSubgroup_steinberg_iff`, in the
  namespace `TauCeti.ReeF4LieIndex`: the fixed points in the product of two end-node root
  subgroups of the same sign, the twisted root group, with its two forms on the numbered root
  subgroups.
* `TauCeti.ReeF4LieIndex.fixedEndRankOne_diag2nUnit` and
  `TauCeti.ReeF4LieIndex.fixedEndWeylRepresentative_eq_fixedEndRankOne`: the diagonal matrices
  give torus elements and the standard Weyl element of `SL₂` gives the end-node Weyl
  representative.
* `TauCeti.ReeF4LieIndex.fixedTorus_conj_fixedEndRankOne_upper_transvection` and
  `TauCeti.ReeF4LieIndex.fixedTorus_conj_fixedEndRankOne_lower_transvection`: the torus element
  of parameters `(a, b)` scales the twisted root group at the orbit `{α₀, α₃}` by `a² / b` and
  the negative one by `b / a²`.
* `TauCeti.ReeF4LieIndex.fixedTorus_conj_fixedEndRankOne`: the torus element of parameters
  `(a, b)` acts on the whole rank-one subgroup as conjugation by the diagonal matrix
  `diag(1, b / a²)`.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§13.5, 13.6 and 14.1.
* R. Steinberg, *Lectures on Chevalley Groups*, §11.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (F₄)*,
  Amer. J. Math. **83** (1961), 401–420.
-/

public section

noncomputable section

namespace TauCeti.ReeF4LieIndex

open F4ShortRoot.PrimeField Matrix.SpecialLinearGroup

open scoped MatrixGroups

variable (d : ReeF4LieIndex)

/-! ### The Steinberg endomorphism on the rank-one subgroups of the ambient group -/

/-- **The Ree Steinberg map on a long-node rank-one subgroup.** It carries the copy of `SL₂` at
the long node `i` to the copy at the short node `3 - i`, applying the `m`-th power of the
Frobenius to the entries, for the parameter `q = 2^(2m+1)`. -/
@[simp]
theorem steinberg_longRankOnePoints (i : Fin 2) (g : SL(2, d.val.Closure)) :
    d.steinberg (longRankOnePoints d.val.Closure i g) =
      shortRankOnePoints d.val.Closure i.rev
        (map (iterateFrobenius d.val.Closure 2 d.toSuzukiReeIndex.halfExponent) g) := by
  refine DFunLike.congr_fun (MonoidHom.sl2_ext
    (f := d.steinberg.comp (longRankOnePoints d.val.Closure i))
    (g := (shortRankOnePoints d.val.Closure i.rev).comp
      (map (iterateFrobenius d.val.Closure 2 d.toSuzukiReeIndex.halfExponent)))
    (fun t ↦ ?_) (fun t ↦ ?_)) g <;>
  simp [F4ShortRoot.isogenyExponent_inr, Fin.rev_castAdd, iterateFrobenius_def]

/-- **The Ree Steinberg map on a short-node rank-one subgroup.** It carries the copy of `SL₂` at
the short node `2 + i` to the copy at the long node `1 - i`, applying the `(m+1)`-st power of the
Frobenius to the entries, for the parameter `q = 2^(2m+1)`. -/
@[simp]
theorem steinberg_shortRankOnePoints (i : Fin 2) (g : SL(2, d.val.Closure)) :
    d.steinberg (shortRankOnePoints d.val.Closure i g) =
      longRankOnePoints d.val.Closure i.rev
        (map (iterateFrobenius d.val.Closure 2 (d.toSuzukiReeIndex.halfExponent + 1)) g) := by
  refine DFunLike.congr_fun (MonoidHom.sl2_ext
    (f := d.steinberg.comp (shortRankOnePoints d.val.Closure i))
    (g := (longRankOnePoints d.val.Closure i.rev).comp
      (map (iterateFrobenius d.val.Closure 2 (d.toSuzukiReeIndex.halfExponent + 1))))
    (fun t ↦ ?_) (fun t ↦ ?_)) g <;>
  simp [F4ShortRoot.isogenyExponent_inr, Fin.rev_addNat, iterateFrobenius_def, pow_succ]

/-! ### The fixed points in the product of the two end-node rank-one subgroups -/

/-- The two end nodes of the `F₄` diagram are not joined. -/
private theorem cartanMatrix_end_nodes :
    CartanMatrix.F₄ ((0 : Fin 2).castAdd 2) ((1 : Fin 2).natAdd 2) = 0 := by
  decide

/-- The node label of the first long node, as `longRankOnePoints` writes it, is the numeral `0`
of the carrier's own node labels. -/
private theorem castAdd_two_zero : (0 : Fin 2).castAdd 2 = (0 : Fin 4) := by
  decide

/-- The node label of the second short node, as `shortRankOnePoints` writes it, is the numeral `3`
of the carrier's own node labels. -/
private theorem natAdd_two_one : (1 : Fin 2).natAdd 2 = (3 : Fin 4) := by
  decide

/-- **The fixed points of the Steinberg map in the product of the two end-node rank-one
subgroups.** A product of an element of the copy of `SL₂` at the node `0` and an element of the
copy at the node `3` is fixed precisely when the first matrix has its entries in the field with
`q = 2^(2m+1)` elements and the second is its image under the `m`-th power of the Frobenius. -/
theorem longRankOnePoints_mul_shortRankOnePoints_mem_fixedSubgroup_steinberg_iff
    (g h : SL(2, d.val.Closure)) :
    longRankOnePoints d.val.Closure 0 g * shortRankOnePoints d.val.Closure 1 h ∈
        fixedSubgroup d.steinberg ↔
      g ∈ (map (n := Fin 2) d.val.fixedField.subtype).range ∧
        h = map (iterateFrobenius d.val.Closure 2 d.toSuzukiReeIndex.halfExponent) g := by
  have hL : d.steinberg (longRankOnePoints d.val.Closure 0 g) = shortRankOnePoints d.val.Closure 1
      (map (iterateFrobenius d.val.Closure 2 d.toSuzukiReeIndex.halfExponent) g) :=
    d.steinberg_longRankOnePoints 0 g
  have hS : d.steinberg (shortRankOnePoints d.val.Closure 1 h) = longRankOnePoints d.val.Closure 0
      (map (iterateFrobenius d.val.Closure 2 (d.toSuzukiReeIndex.halfExponent + 1)) h) :=
    d.steinberg_shortRankOnePoints 1 h
  rw [mem_fixedSubgroup, map_mul, hL, hS,
    ← (commute_longRankOnePoints_shortRankOnePoints d.val.Closure cartanMatrix_end_nodes _ _).eq,
    longRankOnePoints_mul_shortRankOnePoints_inj d.val.Closure cartanMatrix_end_nodes]
  constructor
  · rintro ⟨hg, hh⟩
    refine ⟨(mem_range_map_iff d.val.fixedField.subtype_injective g).mpr fun a b ↦ ?_, hh.symm⟩
    have hab : (g a b ^ 2 ^ d.toSuzukiReeIndex.halfExponent) ^
        2 ^ (d.toSuzukiReeIndex.halfExponent + 1) = g a b := by
      rw [← hh] at hg
      simpa only [map_apply_coe, Matrix.map_apply, iterateFrobenius_def] using
        congrArg (fun x : SL(2, d.val.Closure) ↦ x a b) hg
    refine ⟨⟨g a b, d.val.mem_fixedField.mpr ?_⟩, rfl⟩
    rw [← d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one, pow_mul, hab]
  · rintro ⟨⟨g, rfl⟩, rfl⟩
    refine ⟨?_, rfl⟩
    ext a b
    simp only [map_apply_coe, Matrix.map_apply, iterateFrobenius_def, Subfield.coe_subtype]
    rw [← pow_mul, d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one]
    exact d.val.mem_fixedField.mp (g a b).property

/-! ### The embedding of `SL₂(q)` -/

/-- **The rank-one subgroup `SL₂(q)` of the Ree fixed-point group** attached to the orbit
`{α₀, α₃}` of simple roots: a matrix `g` over the field with `q = 2^(2m+1)` elements goes to the
product of its image in the copy of `SL₂` at the node `0` and the image of its `2^m`-th Frobenius
twist in the copy at the node `3`. -/
def fixedEndRankOne : SL(2, d.val.fixedField) →* d.FixedPoints :=
  (((longRankOnePoints d.val.Closure 0).noncommCoprod (shortRankOnePoints d.val.Closure 1)
    (commute_longRankOnePoints_shortRankOnePoints d.val.Closure cartanMatrix_end_nodes)).comp
      ((map d.val.fixedField.subtype).prod
        ((map (iterateFrobenius d.val.Closure 2 d.toSuzukiReeIndex.halfExponent)).comp
          (map d.val.fixedField.subtype)))).codRestrict (fixedSubgroup d.steinberg) fun g ↦
    (d.longRankOnePoints_mul_shortRankOnePoints_mem_fixedSubgroup_steinberg_iff _ _).mpr
      ⟨⟨g, rfl⟩, rfl⟩

/-- The rank-one embedding in the ambient group: the product of the two end-node rank-one
elements, the second twisted by the `m`-th power of the Frobenius. -/
@[simp]
theorem coe_fixedEndRankOne (g : SL(2, d.val.fixedField)) :
    (d.fixedEndRankOne g : d.AmbientGroup) =
      longRankOnePoints d.val.Closure 0 (map d.val.fixedField.subtype g) *
        shortRankOnePoints d.val.Closure 1
          (map (iterateFrobenius d.val.Closure 2 d.toSuzukiReeIndex.halfExponent)
            (map d.val.fixedField.subtype g)) :=
  (rfl)

/-- Distinct matrices give distinct elements of the rank-one subgroup of the Ree group. -/
theorem fixedEndRankOne_injective : Function.Injective d.fixedEndRankOne := by
  intro g g' h
  have hc := (d.coe_fixedEndRankOne g).symm.trans
    ((congrArg (fun x : d.FixedPoints ↦ (x : d.AmbientGroup)) h).trans (d.coe_fixedEndRankOne g'))
  exact map_injective d.val.fixedField.subtype_injective
    ((longRankOnePoints_mul_shortRankOnePoints_inj d.val.Closure cartanMatrix_end_nodes).mp hc).1

/-- **The rank-one subgroup of the Ree group is exactly the intersection of the Steinberg fixed
points with the product of the two end-node rank-one subgroups of the ambient group.** -/
theorem mem_range_fixedEndRankOne_iff (x : d.FixedPoints) :
    x ∈ d.fixedEndRankOne.range ↔
      (x : d.AmbientGroup) ∈ (longRankOnePoints d.val.Closure 0).range ⊔
        (shortRankOnePoints d.val.Closure 1).range := by
  rw [← MonoidHom.noncommCoprod_range _ _
    (commute_longRankOnePoints_shortRankOnePoints d.val.Closure cartanMatrix_end_nodes)]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(_, _), (d.coe_fixedEndRankOne g).symm⟩
  · rintro ⟨⟨g, h⟩, hx⟩
    rw [MonoidHom.noncommCoprod_apply] at hx
    have hmem : longRankOnePoints d.val.Closure 0 g * shortRankOnePoints d.val.Closure 1 h ∈
        fixedSubgroup d.steinberg := by
      rw [hx]
      exact x.property
    obtain ⟨⟨g, rfl⟩, rfl⟩ :=
      (d.longRankOnePoints_mul_shortRankOnePoints_mem_fixedSubgroup_steinberg_iff g h).mp hmem
    exact ⟨g, Subtype.ext ((d.coe_fixedEndRankOne g).trans hx)⟩

/-! ### The twisted root groups -/

/-- **The fixed points of the Steinberg map in the product of two end-node root subgroups of the
same sign**, in matrix form: a product of the two transvections of parameters `s` and `t` is fixed
precisely when `s` lies in the field with `q = 2^(2m+1)` elements and `t = s^(2^m)`. -/
theorem longRankOnePoints_mul_shortRankOnePoints_transvection_mem_fixedSubgroup_steinberg_iff
    {a b : Fin 2} (hab : a ≠ b) (s t : d.val.Closure) :
    longRankOnePoints d.val.Closure 0 (transvection hab s) *
        shortRankOnePoints d.val.Closure 1 (transvection hab t) ∈ fixedSubgroup d.steinberg ↔
      s ^ d.val.fieldOrder = s ∧ t = s ^ 2 ^ d.toSuzukiReeIndex.halfExponent := by
  rw [longRankOnePoints_mul_shortRankOnePoints_mem_fixedSubgroup_steinberg_iff, map_transvection,
    transvection_inj, iterateFrobenius_def, ← d.val.mem_fixedField]
  refine and_congr_left fun _ ↦ ⟨?_, fun hs ↦ ⟨transvection hab ⟨s, hs⟩, map_transvection _ _ _⟩⟩
  rintro ⟨g, hg⟩
  have hs : (g a b : d.val.Closure) = s := by
    simpa [map_apply_coe, transvection_coe, hab] using
      congrArg (fun x : SL(2, d.val.Closure) ↦ x a b) hg
  exact hs ▸ (g a b).property

/-- **The positive twisted root group of the orbit `{α₀, α₃}`.** A product of an element of the
positive root subgroup at the node `0` and an element of the positive root subgroup at the node
`3` is fixed by the Steinberg map precisely when its parameters are `s` and `s^(2^m)` for an
element `s` of the field with `q = 2^(2m+1)` elements. -/
theorem rootSubgroupPoints_inl_mul_rootSubgroupPoints_inl_mem_fixedSubgroup_steinberg_iff
    (s t : d.val.Closure) :
    rootSubgroupPoints (.inl 0) d.val.Closure (Multiplicative.ofAdd s) *
        rootSubgroupPoints (.inl 3) d.val.Closure (Multiplicative.ofAdd t) ∈
          fixedSubgroup d.steinberg ↔
      s ^ d.val.fieldOrder = s ∧ t = s ^ 2 ^ d.toSuzukiReeIndex.halfExponent := by
  rw [← d.longRankOnePoints_mul_shortRankOnePoints_transvection_mem_fixedSubgroup_steinberg_iff
    (by decide : (0 : Fin 2) ≠ 1), longRankOnePoints_upper_transvection,
    shortRankOnePoints_upper_transvection, castAdd_two_zero, natAdd_two_one]

/-- **The negative twisted root group of the orbit `{α₀, α₃}`.** A product of an element of the
negative root subgroup at the node `0` and an element of the negative root subgroup at the node
`3` is fixed by the Steinberg map precisely when its parameters are `s` and `s^(2^m)` for an
element `s` of the field with `q = 2^(2m+1)` elements. -/
theorem rootSubgroupPoints_inr_mul_rootSubgroupPoints_inr_mem_fixedSubgroup_steinberg_iff
    (s t : d.val.Closure) :
    rootSubgroupPoints (.inr 0) d.val.Closure (Multiplicative.ofAdd s) *
        rootSubgroupPoints (.inr 3) d.val.Closure (Multiplicative.ofAdd t) ∈
          fixedSubgroup d.steinberg ↔
      s ^ d.val.fieldOrder = s ∧ t = s ^ 2 ^ d.toSuzukiReeIndex.halfExponent := by
  rw [← d.longRankOnePoints_mul_shortRankOnePoints_transvection_mem_fixedSubgroup_steinberg_iff
    (by decide : (1 : Fin 2) ≠ 0), longRankOnePoints_lower_transvection,
    shortRankOnePoints_lower_transvection, castAdd_two_zero, natAdd_two_one]

/-- The upper unitriangular matrices of the rank-one subgroup are the elements `x₀(t) x₃(t^(2^m))`
of the positive twisted root group.

This is not a `simp` lemma: `coe_fixedEndRankOne` already rewrites the left-hand side. -/
theorem coe_fixedEndRankOne_upper_transvection (t : d.val.fixedField) :
    (d.fixedEndRankOne (transvection (by decide : (0 : Fin 2) ≠ 1) t) : d.AmbientGroup) =
      rootSubgroupPoints (.inl 0) d.val.Closure (Multiplicative.ofAdd (t : d.val.Closure)) *
        rootSubgroupPoints (.inl 3) d.val.Closure
          (Multiplicative.ofAdd ((t : d.val.Closure) ^ 2 ^ d.toSuzukiReeIndex.halfExponent)) := by
  rw [coe_fixedEndRankOne, map_transvection, map_transvection,
    longRankOnePoints_upper_transvection, shortRankOnePoints_upper_transvection,
    iterateFrobenius_def, castAdd_two_zero, natAdd_two_one, Subfield.coe_subtype]

/-- The lower unitriangular matrices of the rank-one subgroup are the elements
`x₋₀(t) x₋₃(t^(2^m))` of the negative twisted root group.

This is not a `simp` lemma: `coe_fixedEndRankOne` already rewrites the left-hand side. -/
theorem coe_fixedEndRankOne_lower_transvection (t : d.val.fixedField) :
    (d.fixedEndRankOne (transvection (by decide : (1 : Fin 2) ≠ 0) t) : d.AmbientGroup) =
      rootSubgroupPoints (.inr 0) d.val.Closure (Multiplicative.ofAdd (t : d.val.Closure)) *
        rootSubgroupPoints (.inr 3) d.val.Closure
          (Multiplicative.ofAdd ((t : d.val.Closure) ^ 2 ^ d.toSuzukiReeIndex.halfExponent)) := by
  rw [coe_fixedEndRankOne, map_transvection, map_transvection,
    longRankOnePoints_lower_transvection, shortRankOnePoints_lower_transvection,
    iterateFrobenius_def, castAdd_two_zero, natAdd_two_one, Subfield.coe_subtype]

/-! ### The torus and the Weyl representative -/

/-- **The diagonal matrices of the rank-one subgroup are torus elements of the Ree group**: the
diagonal matrix with entries `u` and `u⁻¹` is the torus element of parameters `(u, 1)`. -/
@[simp]
theorem fixedEndRankOne_diag2nUnit (u : d.val.fixedFieldˣ) :
    d.fixedEndRankOne (diag2nUnit (by decide : (0 : Fin 2) ≠ 1) u) = d.fixedTorus (u, 1) := by
  apply Subtype.ext
  rw [coe_fixedEndRankOne, coe_fixedTorus, map_diag2nUnit, map_diag2nUnit,
    longRankOnePoints_diag2nUnit, shortRankOnePoints_diag2nUnit, ← map_mul]
  apply congrArg (weightTorusPoints d.val.Closure)
  funext i
  fin_cases i <;> simp [Units.ext_iff, iterateFrobenius_def]

/-- **The torus of the Ree group `²F₄(q)` acts on the twisted root group at the orbit
`{α₀, α₃}`**: the torus element of parameters `(a, b)` sends the upper unitriangular matrix of
entry `t` of the rank-one subgroup to the one of entry `a² / b · t`, the value of the root `α₀`
times `t`. -/
@[simp]
theorem fixedTorus_conj_fixedEndRankOne_upper_transvection
    (h : d.val.fixedFieldˣ × d.val.fixedFieldˣ) (t : d.val.fixedField) :
    d.fixedTorus h * d.fixedEndRankOne (transvection (by decide : (0 : Fin 2) ≠ 1) t) *
        (d.fixedTorus h)⁻¹ =
      d.fixedEndRankOne (transvection (by decide : (0 : Fin 2) ≠ 1) (↑(h.1 ^ 2 / h.2) * t)) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_fixedTorus,
    coe_fixedEndRankOne_upper_transvection]
  -- Conjugation distributes over the two commuting root elements.
  rw [← conj_mul, weightTorusPoints_conj_rootSubgroupPoints_inl,
    weightTorusPoints_conj_rootSubgroupPoints_inl]
  simp [mul_pow, div_pow, ← pow_mul, mul_comm]

/-- The torus element of parameters `(a, b)` of the Ree group `²F₄(q)` sends the lower
unitriangular matrix of entry `t` of the rank-one subgroup to the one of entry `b / a² · t`: it
scales the negative twisted root group at the orbit `{α₀, α₃}` by the inverse factor. -/
@[simp]
theorem fixedTorus_conj_fixedEndRankOne_lower_transvection
    (h : d.val.fixedFieldˣ × d.val.fixedFieldˣ) (t : d.val.fixedField) :
    d.fixedTorus h * d.fixedEndRankOne (transvection (by decide : (1 : Fin 2) ≠ 0) t) *
        (d.fixedTorus h)⁻¹ =
      d.fixedEndRankOne (transvection (by decide : (1 : Fin 2) ≠ 0) (↑(h.2 / h.1 ^ 2) * t)) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_fixedTorus,
    coe_fixedEndRankOne_lower_transvection]
  -- Conjugation distributes over the two commuting root elements.
  rw [← conj_mul, weightTorusPoints_conj_rootSubgroupPoints_inr,
    weightTorusPoints_conj_rootSubgroupPoints_inr]
  simp [mul_pow, div_pow, ← pow_mul, mul_comm]

/-- **The torus of the Ree group `²F₄(q)` acts on the rank-one subgroup at the orbit `{α₀, α₃}`
by diagonal conjugation**: the torus element of parameters `(a, b)` conjugates the image of a
matrix `g` of `SL₂(q)` to the image of `diag(1, b / a²) g diag(1, b / a²)⁻¹`.

This is not a `simp` lemma: on the unitriangular matrices
`fixedTorus_conj_fixedEndRankOne_upper_transvection` and
`fixedTorus_conj_fixedEndRankOne_lower_transvection` rewrite the same left-hand side, to the
unitriangular matrix with the scaled entry. -/
theorem fixedTorus_conj_fixedEndRankOne (h : d.val.fixedFieldˣ × d.val.fixedFieldˣ)
    (g : SL(2, d.val.fixedField)) :
    d.fixedTorus h * d.fixedEndRankOne g * (d.fixedTorus h)⁻¹ =
      d.fixedEndRankOne (conjDiagonal (h.2 / h.1 ^ 2) g) := by
  -- Both sides are homomorphisms in `g`, and `SL₂` of a field is generated by transvections.
  have key : (MulAut.conj (d.fixedTorus h)).toMonoidHom.comp d.fixedEndRankOne =
      d.fixedEndRankOne.comp (conjDiagonal (h.2 / h.1 ^ 2)) := by
    refine MonoidHom.sl2_ext (fun t ↦ ?_) fun t ↦ ?_
    · have hc : conjDiagonal (h.2 / h.1 ^ 2) (transvection (by decide : (0 : Fin 2) ≠ 1) t) =
          transvection (by decide : (0 : Fin 2) ≠ 1) (↑(h.1 ^ 2 / h.2) * t) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [transvection_coe, mul_comm]
      simp [hc]
    · have hc : conjDiagonal (h.2 / h.1 ^ 2) (transvection (by decide : (1 : Fin 2) ≠ 0) t) =
          transvection (by decide : (1 : Fin 2) ≠ 0) (↑(h.2 / h.1 ^ 2) * t) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [transvection_coe]
      simp [hc]
  exact DFunLike.congr_fun key g

/-- **The end-node Weyl representative of the Ree group is the image of the standard Weyl element
of `SL₂`**, the product of an upper, a lower and an upper elementary matrix with entries `1`,
`-1` and `1`. -/
theorem fixedEndWeylRepresentative_eq_fixedEndRankOne :
    d.fixedEndWeylRepresentative =
      d.fixedEndRankOne (transvection (by decide : (0 : Fin 2) ≠ 1) 1 *
        transvection (by decide : (1 : Fin 2) ≠ 0) (-1) *
        transvection (by decide : (0 : Fin 2) ≠ 1) 1) := by
  apply Subtype.ext
  rw [coe_fixedEndRankOne, coe_fixedEndWeylRepresentative, endNodesWeylPoint_def,
    weylWordPoint_cons, weylWordPoint_cons, weylWordPoint_nil, mul_one, simpleWeylPoint_def,
    simpleWeylPoint_def]
  simp only [map_mul, map_transvection, map_neg, map_one, longRankOnePoints_upper_transvection,
    longRankOnePoints_lower_transvection, shortRankOnePoints_upper_transvection,
    shortRankOnePoints_lower_transvection, castAdd_two_zero, natAdd_two_one]

/-- The end-node Weyl representative lies in the rank-one subgroup of the Ree group. -/
theorem fixedEndWeylRepresentative_mem_range_fixedEndRankOne :
    d.fixedEndWeylRepresentative ∈ d.fixedEndRankOne.range :=
  ⟨_, d.fixedEndWeylRepresentative_eq_fixedEndRankOne.symm⟩

end TauCeti.ReeF4LieIndex
