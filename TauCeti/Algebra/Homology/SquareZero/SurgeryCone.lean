/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import TauCeti.Algebra.Homology.SquareZero.Quotient
public import TauCeti.Algebra.Homology.SquareZero.Triangular
import Mathlib.Data.Int.Interval
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Truncation of the integer surgery mapping cone

The integer surgery formula of Ozsváth and Szabó computes the Heegaard Floer homology of the
`n`-surgery on a knot as the homology of the mapping cone of a map

`𝔻 = ∏ v_s + ∏ h_s : ∏_{s ∈ ℤ} A_s → ∏_{s ∈ ℤ} B_s`,

where `v_s : A_s → B_s` and `h_s : A_s → B_{s + n}` are chain maps. In the completed version of
Manolescu and Ozsváth, which works over power series, the cone is formed from direct products, as
here. This file develops the algebra of this mapping cone for arbitrary families of differential
modules `(A s, dA s)` and `(B s, dB s)` over a ring: the map `𝔻`
(`TauCeti.surgeryConeMap`), with `(𝔻 a)_{s + n} = v_{s + n} (a_{s + n}) + h_s (a_s)`, and its
mapping cone `LinearMap.mappingCone`, whose differential is
`(a, b) ↦ (-dA a, 𝔻 a + dB b)`.

For the knot complexes, `v_s` is a quasi-isomorphism for all large `s` and `h_s` for all small
`s`. The cone then **truncates**: for `n > 0`, if `v_s` is a quasi-isomorphism for every `s > q`
and `h_s` for every `s < p`, where `p + n ≤ q + 1`, then the mapping cone has the homology of its
quotient by the far components (`TauCeti.surgeryConeTail`), the elements whose coordinates `a_s`
with `p ≤ s ≤ q` and `b_t` with `p + n ≤ t ≤ q` vanish
(`TauCeti.toQuotientHomology_surgeryConeTail_bijective`,
`TauCeti.surgeryConeTruncationEquiv`). The quotient is the finite mapping cone of
`∏_{p ≤ s ≤ q} A_s → ∏_{p + n ≤ t ≤ q} B_t`. Such `p` and `q` exist as soon as `v_s` is a
quasi-isomorphism for all large `s` and `h_s` for all small `s`
(`TauCeti.exists_toQuotientHomology_surgeryConeTail_bijective`).

The far components split into an upper part, the coordinates above `q`, and a lower part, the
coordinates of `A` below `p` and of `B` below `p + n`, both subcomplexes. On the upper part `𝔻` is
triangular for `<`, with the `v_s` as diagonal blocks, since `h_s` raises the index by `n > 0`;
on the lower part, after reindexing `B` by `s ↦ s + n`, it is triangular for `>`, with the `h_s`
as diagonal blocks. Both index sets are well-founded for the relevant order, so both parts are
acyclic
(`TauCeti.exists_mappingCone_surgeryConeMap_eq_of_upper`,
`TauCeti.exists_mappingCone_surgeryConeMap_eq_of_lower`), by the exactness of triangular
differentials on products (`LinearMap.IsTriangular.exists_mappingCone_eq`). This is where the
direct products matter: the inverse of `𝔻` on the upper part is an infinite series in `h`, which
converges coordinatewise on a product but not on a direct sum. The inequality `p + n ≤ q + 1`
keeps the two parts disjoint; without it the conclusion fails, for instance when every `A_s` and
`B_s` is the ring itself with zero differential, `v_s` and `h_s` are identities, `p = q = 0` and
`n = 2`, where the homology of the mapping cone is free of rank `2` but that of the quotient is
free of rank `1`.

## Main definitions

* `TauCeti.surgeryConeMap v h`: the map `∏ v_s + ∏ h_s : ∏ A_s → ∏ B_s`.
* `TauCeti.surgeryConeTail S A B n p q`: the far components of the mapping cone of `𝔻`, a
  subcomplex.
* `TauCeti.surgeryConeTruncationEquiv`: the isomorphism between the homology of the mapping cone
  and the homology of its quotient by the far components.

## Main results

* `TauCeti.exists_mappingCone_surgeryConeMap_eq_of_upper`: the upper part of the far components is
  acyclic when the `v_s` are quasi-isomorphisms there.
* `TauCeti.exists_mappingCone_surgeryConeMap_eq_of_lower`: the lower part is acyclic when the
  `h_s` are quasi-isomorphisms there.
* `TauCeti.toQuotientHomology_surgeryConeTail_bijective`: the truncation of the mapping cone is a
  quasi-isomorphism.
* `TauCeti.exists_toQuotientHomology_surgeryConeTail_bijective`: a truncation exists when the
  `v_s` are quasi-isomorphisms for large `s` and the `h_s` for small `s`.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300), Section 4 (the
  mapping cone and its truncation).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the completed mapping cone over power
  series, built from direct products).
-/

public section

namespace TauCeti

open LinearMap

variable {S : Type*} [Ring S] {A B : ℤ → Type*} [∀ s, AddCommGroup (A s)] [∀ s, Module S (A s)]
  [∀ s, AddCommGroup (B s)] [∀ s, Module S (B s)] {n : ℤ}

section Map

variable (v : ∀ s, A s →ₗ[S] B s) (h : ∀ s, A s →ₗ[S] B (s + n))

/-- The map `𝔻 = ∏ v_s + ∏ h_s : ∏_s A_s → ∏_s B_s` of the integer surgery mapping cone, for maps
`v_s : A_s → B_s` and `h_s : A_s → B_{s + n}`: the coordinate of `𝔻 a` at `s + n` is
`v_{s + n} (a_{s + n}) + h_s (a_s)` (`TauCeti.surgeryConeMap_apply_add`). -/
noncomputable def surgeryConeMap : (Π s, A s) →ₗ[S] Π s, B s :=
  piMap v + (LinearEquiv.piCongrLeft S B (Equiv.addRight n)).toLinearMap ∘ₗ piMap h

/-- The coordinate of `𝔻 a` at `s + n` is `v_{s + n} (a_{s + n}) + h_s (a_s)`. -/
theorem surgeryConeMap_apply_add (a : Π s, A s) (s : ℤ) :
    surgeryConeMap v h a (s + n) = v (s + n) (a (s + n)) + h s (a s) := by
  simp only [surgeryConeMap, LinearMap.add_apply, Pi.add_apply, coe_piMap, Pi.map_apply,
    add_right_inj]
  -- The second summand is the reindexing `e` applied to `piMap h a`, read at `e s = s + n`.
  exact LinearEquiv.piCongrLeft_apply_apply (R := S) B (Equiv.addRight n) (piMap h a) s

/-- Every index is of the form `s + n`. -/
private theorem exists_eq_add (t : ℤ) : ∃ s, t = s + n := ⟨t - n, by ring⟩

variable {v h} in
/-- `𝔻` is a chain map when every `v_s` and `h_s` is one. -/
theorem surgeryConeMap_comp_piMap {dA : ∀ s, A s →ₗ[S] A s} {dB : ∀ s, B s →ₗ[S] B s}
    (hv : ∀ s, v s ∘ₗ dA s = dB s ∘ₗ v s) (hh : ∀ s, h s ∘ₗ dA s = dB (s + n) ∘ₗ h s) :
    surgeryConeMap v h ∘ₗ piMap dA = piMap dB ∘ₗ surgeryConeMap v h := by
  refine LinearMap.ext fun a ↦ funext fun t ↦ ?_
  obtain ⟨s, rfl⟩ := exists_eq_add (n := n) t
  simp only [comp_apply, surgeryConeMap_apply_add, coe_piMap, Pi.map_apply, map_add]
  rw [← comp_apply (v (s + n)), hv, ← comp_apply (h s), hh, comp_apply, comp_apply]

/-- For `n ≥ 0`, `𝔻` is lower triangular: its coordinate at `t` only depends on the coordinates
at the indices `s ≤ t`. -/
theorem isTriangular_surgeryConeMap (hn : 0 ≤ n) :
    (surgeryConeMap v h).IsTriangular (· < ·) := by
  refine (isTriangular_iff _).mpr fun a t ha hat ↦ ?_
  obtain ⟨s, rfl⟩ := exists_eq_add (n := n) t
  have has : a s = 0 := by
    rcases hn.lt_or_eq with hn | rfl
    · exact ha s (by omega)
    · rwa [add_zero] at hat
  rw [surgeryConeMap_apply_add, hat, has, map_zero, map_zero, add_zero]

/-- For `n ≠ 0`, the diagonal block of `𝔻` at `t` is `v_t`. -/
theorem diagonalBlock_surgeryConeMap (hn : n ≠ 0) (t : ℤ) :
    (surgeryConeMap v h).diagonalBlock t = v t := by
  ext m
  obtain ⟨s, rfl⟩ := exists_eq_add (n := n) t
  rw [diagonalBlock_apply, surgeryConeMap_apply_add, Pi.single_eq_same,
    Pi.single_eq_of_ne (by omega), map_zero, add_zero]

/-- The map `𝔻` read with the target reindexed by `s ↦ s + n`: its coordinate at `s` is
`h_s (a_s) + v_{s + n} (a_{s + n})`. Its diagonal blocks are the `h_s`. -/
private noncomputable def surgeryConeMapShift : (Π s, A s) →ₗ[S] Π s, B (s + n) :=
  (LinearEquiv.piCongrLeft S B (Equiv.addRight n)).symm.toLinearMap ∘ₗ surgeryConeMap v h

private theorem surgeryConeMapShift_apply (a : Π s, A s) (s : ℤ) :
    surgeryConeMapShift v h a s = h s (a s) + v (s + n) (a (s + n)) := by
  -- `surgeryConeMapShift v h a` is `e.symm (surgeryConeMap v h a)` for the reindexing `e`, whose
  -- coordinate at `s` is the coordinate of `surgeryConeMap v h a` at `s + n`.
  rw [add_comm (h s (a s)), ← surgeryConeMap_apply_add]
  exact LinearEquiv.piCongrLeft_symm_apply B (Equiv.addRight n) (surgeryConeMap v h a) s

variable {v h} in
private theorem surgeryConeMapShift_comp_piMap {dA : ∀ s, A s →ₗ[S] A s}
    {dB : ∀ s, B s →ₗ[S] B s} (hv : ∀ s, v s ∘ₗ dA s = dB s ∘ₗ v s)
    (hh : ∀ s, h s ∘ₗ dA s = dB (s + n) ∘ₗ h s) :
    surgeryConeMapShift v h ∘ₗ piMap dA =
      piMap (fun s ↦ dB (s + n)) ∘ₗ surgeryConeMapShift v h := by
  refine LinearMap.ext fun a ↦ funext fun s ↦ ?_
  simp only [LinearMap.comp_apply, surgeryConeMapShift_apply, coe_piMap, Pi.map_apply, map_add]
  rw [← LinearMap.comp_apply (h s), hh, ← LinearMap.comp_apply (v (s + n)), hv,
    LinearMap.comp_apply, LinearMap.comp_apply]

/-- For `n ≥ 0`, the reindexed map is triangular for the reverse order of `ℤ`. -/
private theorem isTriangular_surgeryConeMapShift (hn : 0 ≤ n) :
    (surgeryConeMapShift v h).IsTriangular (· > ·) := by
  refine (isTriangular_iff _).mpr fun a t ha hat ↦ ?_
  have has : a (t + n) = 0 := by
    rcases hn.lt_or_eq with hn | rfl
    · exact ha (t + n) (show t + n > t by omega)
    · rwa [add_zero]
  rw [surgeryConeMapShift_apply, hat, has, map_zero, map_zero, add_zero]

private theorem diagonalBlock_surgeryConeMapShift (hn : n ≠ 0) (t : ℤ) :
    (surgeryConeMapShift v h).diagonalBlock t = h t := by
  refine LinearMap.ext fun m ↦ ?_
  rw [diagonalBlock_apply, surgeryConeMapShift_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (show t + n ≠ t by omega), map_zero, add_zero]

end Map

section Cone

variable {dA : ∀ s, A s →ₗ[S] A s} {dB : ∀ s, B s →ₗ[S] B s}
  {v : ∀ s, A s →ₗ[S] B s} {h : ∀ s, A s →ₗ[S] B (s + n)}

/-- The coordinate of the first factor of the mapping cone of `𝔻` at `s` is `-dA_s (a_s)`. -/
theorem mappingCone_surgeryConeMap_fst_apply (x : (Π s, A s) × Π s, B s) (s : ℤ) :
    (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) x).1 s = -dA s (x.1 s) := by
  simp

/-- The coordinate of the second factor of the mapping cone of `𝔻` at `s + n` is
`v_{s + n} (a_{s + n}) + h_s (a_s) + dB_{s + n} (b_{s + n})`. -/
theorem mappingCone_surgeryConeMap_snd_apply_add (x : (Π s, A s) × Π s, B s) (s : ℤ) :
    (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) x).2 (s + n) =
      v (s + n) (x.1 (s + n)) + h s (x.1 s) + dB (s + n) (x.2 (s + n)) := by
  simp [surgeryConeMap_apply_add]

variable (hdA : ∀ s, dA s ∘ₗ dA s = 0) (hdB : ∀ s, dB s ∘ₗ dB s = 0)
  (hv : ∀ s, v s ∘ₗ dA s = dB s ∘ₗ v s) (hh : ∀ s, h s ∘ₗ dA s = dB (s + n) ∘ₗ h s)

include hdA hdB hv hh in
/-- The mapping cone of `𝔻` squares to zero. -/
theorem mappingCone_surgeryConeMap_comp_self :
    mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) ∘ₗ
      mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) = 0 :=
  mappingCone_comp_self _ (piMap_comp_piMap_eq_zero hdA) (piMap_comp_piMap_eq_zero hdB)
    (surgeryConeMap_comp_piMap hv hh)

include hdA hdB hv hh in
/-- **The upper part of the surgery mapping cone is acyclic.** For `n > 0`, if `v_s` is a
quasi-isomorphism for every `s > q`, then every cycle of the mapping cone of `𝔻` whose coordinates
at the indices `s ≤ q` vanish is the boundary of an element whose coordinates at these indices
vanish. -/
theorem exists_mappingCone_surgeryConeMap_eq_of_upper (hn : 0 < n) (q : ℤ)
    (hvq : ∀ s, q < s → Function.Bijective (homologyMap (v s) (hdA s) (hdB s) (hv s)))
    {x : (Π s, A s) × Π s, B s}
    (hx : mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) x = 0)
    (hxq : ∀ s ≤ q, x.1 s = 0 ∧ x.2 s = 0) :
    ∃ y : (Π s, A s) × Π s, B s, (∀ s ≤ q, y.1 s = 0 ∧ y.2 s = 0) ∧
      mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) y = x := by
  obtain ⟨y, hyq, hy⟩ := (isTriangular_piMap (· < ·) dA).exists_mappingCone_eq
    (isTriangular_piMap _ dB) (isTriangular_surgeryConeMap v h hn.le)
    (piMap_comp_piMap_eq_zero hdA) (piMap_comp_piMap_eq_zero hdB) (surgeryConeMap_comp_piMap hv hh)
    (T := Set.Ioi q) (fun _ _ hst hs ↦ lt_trans hs hst) bddBelow_Ioi.wellFoundedOn_lt
    (fun t ht ↦ by
      rw [diagonalBlock_piMap, diagonalBlock_piMap, diagonalBlock_surgeryConeMap v h hn.ne']
      exact (ker_le_range_mappingCone_iff (v t) (hdA t) (hdB t) (hv t)).mpr (hvq t ht))
    hx (fun s hs ↦ hxq s (not_lt.mp hs))
  exact ⟨y, fun s hs ↦ hyq s (not_lt.mpr hs), hy⟩

include hdA hdB hv hh in
/-- **The lower part of the surgery mapping cone is acyclic.** For `n > 0`, if `h_s` is a
quasi-isomorphism for every `s < p`, then every cycle of the mapping cone of `𝔻` whose coordinates
`a_s` with `p ≤ s` and `b_t` with `p + n ≤ t` vanish is the boundary of an element whose
coordinates at these indices vanish. -/
theorem exists_mappingCone_surgeryConeMap_eq_of_lower (hn : 0 < n) (p : ℤ)
    (hhp : ∀ s, s < p → Function.Bijective (homologyMap (h s) (hdA s) (hdB (s + n)) (hh s)))
    {x : (Π s, A s) × Π s, B s}
    (hx : mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) x = 0)
    (hxp : ∀ s, p ≤ s → x.1 s = 0 ∧ x.2 (s + n) = 0) :
    ∃ y : (Π s, A s) × Π s, B s, (∀ s, p ≤ s → y.1 s = 0 ∧ y.2 (s + n) = 0) ∧
      mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) y = x := by
  -- Reindex `B` by `s ↦ s + n`, so that the diagonal blocks become the `h_s`; the reindexed map is
  -- triangular for the reverse order of `ℤ`.
  let e := LinearEquiv.piCongrLeft S B (Equiv.addRight n)
  let D' := surgeryConeMapShift v h
  let dB' : ∀ s, B (s + n) →ₗ[S] B (s + n) := fun s ↦ dB (s + n)
  -- The two mapping cones correspond under `e` on the second factor.
  have hcone (z : (Π s, A s) × Π s, B s) :
      mappingCone (piMap dA) (piMap dB') D' (z.1, e.symm z.2) =
        ((mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) z).1,
          e.symm (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) z).2) := by
    refine Prod.ext (by simp) (funext fun s ↦ ?_)
    simp only [mappingCone_apply, Pi.add_apply, D', dB', e, map_add]
    rw [surgeryConeMapShift_apply, add_comm (h s _), ← surgeryConeMap_apply_add]
    simp only [LinearEquiv.piCongrLeft_symm_apply, coe_piMap]
    -- What remains is the coordinate of `e.symm z.2` at `s`, which is that of `z.2` at `s + n`.
    exact congrArg (surgeryConeMap v h z.1 (s + n) + ·)
      (congrArg (dB (s + n)) (LinearEquiv.piCongrLeft_symm_apply B (Equiv.addRight n) z.2 s))
  obtain ⟨y', hy'p, hy'⟩ := (isTriangular_piMap (· > ·) dA).exists_mappingCone_eq
    (isTriangular_piMap _ dB') (isTriangular_surgeryConeMapShift v h hn.le)
    (piMap_comp_piMap_eq_zero hdA) (piMap_comp_piMap_eq_zero (g := dB') fun s ↦ hdB (s + n))
    (surgeryConeMapShift_comp_piMap hv hh)
    (T := Set.Iio p) (fun _ _ hst hs ↦ lt_trans hst hs) bddAbove_Iio.wellFoundedOn_gt
    (fun t ht ↦ by
      rw [diagonalBlock_piMap, diagonalBlock_piMap, diagonalBlock_surgeryConeMapShift v h hn.ne']
      exact (ker_le_range_mappingCone_iff (h t) (hdA t) (hdB (t + n)) (hh t)).mpr (hhp t ht))
    (x := (x.1, e.symm x.2)) (by rw [hcone, hx]; exact Prod.ext rfl (map_zero e.symm))
    (fun s hs ↦ hxp s (not_lt.mp hs))
  refine ⟨(y'.1, e y'.2), fun s hs ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hy'p s (not_lt.mpr hs)
    exact ⟨h1, (LinearEquiv.piCongrLeft_apply_apply B (Equiv.addRight n) y'.2 s).trans h2⟩
  · have := hcone (y'.1, e y'.2)
    dsimp only at this
    have he : e.symm (e y'.2) = y'.2 := e.symm_apply_apply y'.2
    rw [he, Prod.mk.eta, hy'] at this
    exact Prod.ext (congr($this.1).symm) (e.symm.injective (congr($this.2)).symm)

/-- The far components of the mapping cone of the surgery map: the elements of
`(∏_s A_s) × (∏_s B_s)` whose coordinates `a_s` with `p ≤ s ≤ q` and `b_t` with
`p + n ≤ t ≤ q` vanish. -/
def surgeryConeTail (S : Type*) [Ring S] (A B : ℤ → Type*) [∀ s, AddCommGroup (A s)]
    [∀ s, Module S (A s)] [∀ s, AddCommGroup (B s)] [∀ s, Module S (B s)] (n p q : ℤ) :
    Submodule S ((Π s, A s) × Π s, B s) where
  carrier := {x | (∀ s, p ≤ s → s ≤ q → x.1 s = 0) ∧ ∀ t, p + n ≤ t → t ≤ q → x.2 t = 0}
  add_mem' hx hy := ⟨fun s hs hs' ↦ by simp [hx.1 s hs hs', hy.1 s hs hs'],
    fun t ht ht' ↦ by simp [hx.2 t ht ht', hy.2 t ht ht']⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  smul_mem' c x hx := ⟨fun s hs hs' ↦ by simp [hx.1 s hs hs'],
    fun t ht ht' ↦ by simp [hx.2 t ht ht']⟩

@[simp]
theorem mem_surgeryConeTail {p q : ℤ} {x : (Π s, A s) × Π s, B s} :
    x ∈ surgeryConeTail S A B n p q ↔
      (∀ s, p ≤ s → s ≤ q → x.1 s = 0) ∧ ∀ t, p + n ≤ t → t ≤ q → x.2 t = 0 :=
  Iff.rfl

/-- For `n ≥ 0`, the far components form a subcomplex of the mapping cone of `𝔻`. -/
theorem surgeryConeTail_le_comap (hn : 0 ≤ n) (p q : ℤ) :
    surgeryConeTail S A B n p q ≤ (surgeryConeTail S A B n p q).comap
      (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h)) := by
  intro x hx
  rw [Submodule.mem_comap, mem_surgeryConeTail]
  refine ⟨fun s hs hs' ↦ ?_, fun t ht ht' ↦ ?_⟩
  · rw [mappingCone_surgeryConeMap_fst_apply, hx.1 s hs hs', map_zero, neg_zero]
  · obtain ⟨s, rfl⟩ := exists_eq_add (n := n) t
    rw [mappingCone_surgeryConeMap_snd_apply_add, hx.1 _ (by omega) ht', hx.1 s (by omega)
      (by omega), hx.2 _ ht ht', map_zero, map_zero, map_zero, add_zero, add_zero]

/-- The coordinates of `x` above `q`. -/
private def upperPart (q : ℤ) (x : (Π s, A s) × Π s, B s) : (Π s, A s) × Π s, B s :=
  (fun s ↦ if q < s then x.1 s else 0, fun t ↦ if q < t then x.2 t else 0)

/-- For `n ≥ 0`, the boundary of the coordinates above `q` vanishes at or below `q`. -/
private theorem mappingCone_upperPart_of_le (hn : 0 ≤ n) {q : ℤ} (x : (Π s, A s) × Π s, B s)
    {s : ℤ} (hs : s ≤ q) :
    (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) (upperPart q x)).1 s = 0 ∧
      (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) (upperPart q x)).2 s = 0 := by
  obtain ⟨r, rfl⟩ := exists_eq_add (n := n) s
  refine ⟨?_, ?_⟩
  · rw [mappingCone_surgeryConeMap_fst_apply]
    simp [upperPart, not_lt.mpr hs]
  · rw [mappingCone_surgeryConeMap_snd_apply_add]
    simp [upperPart, not_lt.mpr hs, not_lt.mpr (show r ≤ q by omega)]

/-- For `p + n ≤ q + 1`, the boundary of an element whose coordinates `a_s` with `p ≤ s` and `b_t`
with `p + n ≤ t` vanish also vanishes above `q`. -/
private theorem mappingCone_apply_of_lt (hn : 0 ≤ n) {p q : ℤ} (hpq : p + n ≤ q + 1)
    {x : (Π s, A s) × Π s, B s} (hx₁ : ∀ s, p ≤ s → x.1 s = 0)
    (hx₂ : ∀ t, p + n ≤ t → x.2 t = 0) {s : ℤ} (hs : q < s) :
    (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) x).1 s = 0 ∧
      (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h) x).2 s = 0 := by
  obtain ⟨r, rfl⟩ := exists_eq_add (n := n) s
  refine ⟨?_, ?_⟩
  · rw [mappingCone_surgeryConeMap_fst_apply, hx₁ _ (by omega), map_zero, neg_zero]
  · rw [mappingCone_surgeryConeMap_snd_apply_add, hx₁ _ (by omega), hx₁ r (by omega),
      hx₂ _ (by omega), map_zero, map_zero, map_zero, add_zero, add_zero]

include hdA hdB hv hh in
/-- **Truncation of the surgery mapping cone.** For `n > 0` and `p + n ≤ q + 1`, if `v_s` is a
quasi-isomorphism for every `s > q` and `h_s` for every `s < p`, then the quotient of the mapping
cone of `𝔻` by its far components `TauCeti.surgeryConeTail` induces a bijection on homology. -/
theorem toQuotientHomology_surgeryConeTail_bijective (hn : 0 < n) {p q : ℤ} (hpq : p + n ≤ q + 1)
    (hvq : ∀ s, q < s → Function.Bijective (homologyMap (v s) (hdA s) (hdB s) (hv s)))
    (hhp : ∀ s, s < p → Function.Bijective (homologyMap (h s) (hdA s) (hdB (s + n)) (hh s))) :
    Function.Bijective (toQuotientHomology (mappingCone_surgeryConeMap_comp_self hdA hdB hv hh)
      (surgeryConeTail_le_comap (dA := dA) (dB := dB) (v := v) (h := h) hn.le p q)) := by
  refine toQuotientHomology_bijective _ fun x hx hcx ↦ ?_
  set c := mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h)
  -- Split `x` into its coordinates above `q` and the rest; their boundaries live above `q` and
  -- at or below `q` respectively, so both vanish.
  let xu := upperPart q x
  let xl := x - xu
  have hxl1 (s : ℤ) (hs : p ≤ s) : xl.1 s = 0 := by
    by_cases hqs : q < s
    · simp [xl, xu, upperPart, hqs]
    · simp [xl, xu, upperPart, hqs, hx.1 s hs (not_lt.mp hqs)]
  have hxl2 (t : ℤ) (ht : p + n ≤ t) : xl.2 t = 0 := by
    by_cases hqt : q < t
    · simp [xl, xu, upperPart, hqt]
    · simp [xl, xu, upperPart, hqt, hx.2 t ht (not_lt.mp hqt)]
  have hsum : c xu + c xl = 0 := by
    rw [← map_add, show xu + xl = x by simp [xl], hcx]
  have hcu0 : c xu = 0 := by
    refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_) <;> rcases le_or_gt s q with hs | hs
    · exact (mappingCone_upperPart_of_le hn.le x hs).1
    · have h1 : (c xl).1 s = 0 := (mappingCone_apply_of_lt hn.le hpq hxl1 hxl2 hs).1
      simpa [h1] using congr($hsum.1 s)
    · exact (mappingCone_upperPart_of_le hn.le x hs).2
    · have h2 : (c xl).2 s = 0 := (mappingCone_apply_of_lt hn.le hpq hxl1 hxl2 hs).2
      simpa [h2] using congr($hsum.2 s)
  have hcl0 : c xl = 0 := by rwa [hcu0, zero_add] at hsum
  obtain ⟨yu, hyu, hcyu⟩ := exists_mappingCone_surgeryConeMap_eq_of_upper hdA hdB hv hh hn q hvq
    hcu0 fun s hs ↦ by simp [xu, upperPart, not_lt.mpr hs]
  obtain ⟨yl, hyl, hcyl⟩ := exists_mappingCone_surgeryConeMap_eq_of_lower hdA hdB hv hh hn p hhp
    hcl0 fun s hs ↦ ⟨hxl1 s hs, hxl2 _ (by omega)⟩
  refine ⟨yu + yl, ⟨fun s hs hs' ↦ ?_, fun t ht ht' ↦ ?_⟩, ?_⟩
  · simp [(hyu s hs').1, (hyl s hs).1]
  · obtain ⟨r, rfl⟩ := exists_eq_add (n := n) t
    simp [(hyu _ ht').2, (hyl r (by omega)).2]
  · rw [map_add, hcyu, hcyl, show xu + xl = x by simp [xl]]

include hdA hdB hv hh in
/-- **The surgery mapping cone has the homology of a finite cone.** For `n > 0`, if `v_s` is a
quasi-isomorphism for all large `s` and `h_s` for all small `s`, then there are `p + n ≤ q + 1`
such that the quotient of the mapping cone of `𝔻` by its far components `TauCeti.surgeryConeTail`
induces a bijection on homology. -/
theorem exists_toQuotientHomology_surgeryConeTail_bijective (hn : 0 < n)
    (hvq : ∃ q, ∀ s, q < s → Function.Bijective (homologyMap (v s) (hdA s) (hdB s) (hv s)))
    (hhp : ∃ p, ∀ s, s < p → Function.Bijective (homologyMap (h s) (hdA s) (hdB (s + n)) (hh s))) :
    ∃ p q : ℤ, p + n ≤ q + 1 ∧
      Function.Bijective (toQuotientHomology (mappingCone_surgeryConeMap_comp_self hdA hdB hv hh)
        (surgeryConeTail_le_comap (dA := dA) (dB := dB) (v := v) (h := h) hn.le p q)) := by
  obtain ⟨q, hq⟩ := hvq
  obtain ⟨p, hp⟩ := hhp
  exact ⟨p, max q (p + n - 1), by omega, toQuotientHomology_surgeryConeTail_bijective hdA hdB hv hh
    hn (by omega) (fun s hs => hq s (lt_of_le_of_lt (le_max_left _ _) hs)) hp⟩

/-- **Truncation of the surgery mapping cone**, as an isomorphism: for `n > 0` and
`p + n ≤ q + 1`, if `v_s` is a quasi-isomorphism for every `s > q` and `h_s` for every `s < p`,
the homology of the mapping cone of `𝔻` is the homology of its quotient by the far components
`TauCeti.surgeryConeTail`, the finite mapping cone of `∏_{p ≤ s ≤ q} A_s → ∏_{p + n ≤ t ≤ q} B_t`.
-/
noncomputable def surgeryConeTruncationEquiv (hn : 0 < n) {p q : ℤ} (hpq : p + n ≤ q + 1)
    (hvq : ∀ s, q < s → Function.Bijective (homologyMap (v s) (hdA s) (hdB s) (hv s)))
    (hhp : ∀ s, s < p → Function.Bijective (homologyMap (h s) (hdA s) (hdB (s + n)) (hh s))) :
    (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h)).homology
        (mappingCone_surgeryConeMap_comp_self hdA hdB hv hh) ≃ₗ[S]
      (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h)).quotientHomology
        (mappingCone_surgeryConeMap_comp_self hdA hdB hv hh) (surgeryConeTail S A B n p q)
        (surgeryConeTail_le_comap hn.le p q) :=
  LinearEquiv.ofBijective _ (toQuotientHomology_surgeryConeTail_bijective hdA hdB hv hh hn hpq hvq
    hhp)

/-- `TauCeti.surgeryConeTruncationEquiv` sends the class of a cycle to its class modulo the far
components. -/
@[simp]
theorem surgeryConeTruncationEquiv_mk (hn : 0 < n) {p q : ℤ} (hpq : p + n ≤ q + 1)
    (hvq : ∀ s, q < s → Function.Bijective (homologyMap (v s) (hdA s) (hdB s) (hv s)))
    (hhp : ∀ s, s < p → Function.Bijective (homologyMap (h s) (hdA s) (hdB (s + n)) (hh s)))
    (z : ker (mappingCone (piMap dA) (piMap dB) (surgeryConeMap v h))) :
    surgeryConeTruncationEquiv hdA hdB hv hh hn hpq hvq hhp (Submodule.Quotient.mk z) =
      quotientHomologyClass (mappingCone_surgeryConeMap_comp_self hdA hdB hv hh)
        (surgeryConeTail_le_comap hn.le p q) z (by simp [mem_ker.mp z.property]) :=
  (LinearEquiv.ofBijective_apply _ _).trans (toQuotientHomology_mk _ z)

end Cone

end TauCeti
