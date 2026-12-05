/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Fin
public import TauCeti.LinearAlgebra.Orientation.Basis
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Ray

/-!
# The orientation of a hyperplane transverse to a vector

Let `V` be a vector space of dimension `k + 1` over a linearly ordered field, oriented by `o`, and
let `W` be a subspace of dimension `k` with a vector `v ∉ W`. Then `o` and `v` orient `W`
(`Orientation.transverse`): a basis `b` of `W` is positive exactly when `v, b 0, …, b (k - 1)` is
a positive basis of `V` (`Orientation.transverse_eq_orientation_iff`). This is how an orientation
of a manifold together with a transverse vector field orients a codimension-one subbundle of the
tangent bundle, such as the tangent field of a transversely oriented codimension-one foliation.
Placing `v` first follows the outward-normal-first convention for boundaries; placing it last
instead multiplies the induced orientation by `(-1)ᵏ`.

The orientation can also be tested against an arbitrary basis `e` of `V`: `b` is positive exactly
when the sign of the determinant `e.det (v, b 0, …, b (k - 1))` matches whether `o` is the
orientation of `e` (`Orientation.transverse_eq_orientation_iff_det`). This is the form in which
continuity of induced orientations is checked in local trivializations. The induced orientation
depends only on the class of `v` modulo `W` (`Orientation.transverse_congr`).

When `W` is the boundary hyperplane of a half-space and `v` points out of it, this is the
outward-first boundary orientation, and the second half of the file computes it for the two
constructions that orient fibre products. For a short exact sequence `0 → U → V → W → 0` oriented
subspace first, `[V] = [U][W]`, cutting `U` and `V` down to compatible hyperplanes `U'` and `V'`
gives the subspace-first orientation of `0 → U' → V' → W → 0`: informally,
`[v][U'] = [U]` implies `[f v][U'][W] = [U][W]` (`Orientation.transverse_shortExact`). For a product
`E × F`, the boundary of the first factor gives `[E][F] = [v][∂E][F]`
(`Orientation.transverse_prod_left`), while the boundary of the second factor costs the sign
`(-1) ^ dim E` of moving the outward vector past `E` (`Orientation.transverse_prod_right`).
Cutting the quotient of the short exact sequence instead, a hyperplane `W'` of `W` with
`[g v][W'] = [W]` gives the orientation `(-1) ^ dim U [U][W']` of the hyperplane `g⁻¹ W'` of `V`
with the vector `v`: informally
`[U][W] = [U][v][W'] = (-1) ^ dim U [v][U][W']` (`Orientation.transverse_shortExact_right`). When
the quotient is the line `K`, the subspace `U` itself is the hyperplane, and receives
`(-1) ^ dim U [U]` from a vector `v` with `g v > 0` (`Orientation.transverse_shortExact_singleton`)
and `(-1) ^ (dim U + 1) [U]` from one with `g v < 0`
(`Orientation.transverse_shortExact_singleton_of_neg`), since reversing the vector reverses the
induced orientation (`Orientation.transverse_neg_vector`).
Transported along a linear equivalence `L : K × F ≃ W`, the hyperplane `0 × F` of the second factor
of `K × F`, with the transverse vector `L (1, 0)`, receives the orientation of `F`: informally
`L_*([1][F]) = [L (1, 0)] L_*[F]` (`Orientation.transverse_reindex_map_prod_singleton`). This is how
the orientation of a mapping torus and its suspension vector field orient the tangent spaces of its
fibres.

## Main definitions

* `Orientation.transverse`: the orientation of `W` induced by an orientation of `V` and a vector
  `v ∉ W`.

## Main results

* `Orientation.transverse_eq_orientation_iff`: a basis `b` of `W` is positive exactly when the
  basis `v, b 0, …, b (k - 1)` of `V` is.
* `Orientation.transverse_eq_orientation_iff_det`: the same, read through the determinant with
  respect to any basis of `V`.
* `Orientation.transverse_neg`: reversing the orientation of `V` reverses the induced
  orientation.
* `Orientation.transverse_congr`: the induced orientation depends only on `v` modulo `W`.
* `Orientation.transverse_neg_vector`: reversing the vector reverses the induced orientation.
* `Orientation.transverse_shortExact`: outward-first boundary orientations commute with
  subspace-first orientations of short exact sequences.
* `Orientation.transverse_shortExact_right`: the same for a hyperplane cut out of the quotient,
  with the sign `(-1) ^ dim U`.
* `Orientation.transverse_shortExact_singleton`,
  `Orientation.transverse_shortExact_singleton_of_neg`: the subspace of a short exact sequence with
  the line as quotient.
* `Orientation.transverse_prod_left`, `Orientation.transverse_prod_right`: the boundary
  orientation of a product along a hyperplane in either factor.
* `Orientation.transverse_reindex_map_prod_singleton`: the hyperplane of the second factor of
  `K × F`, transported along a linear equivalence, with the image of `(1, 0)`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 15
  (orientations of hypersurfaces induced by a transverse vector field, Proposition 15.21).
-/

public section

noncomputable section

open Module

namespace Orientation

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V] {k : ℕ} {W : Submodule R V} {v : V}

/-- A basis of a subspace `W` of dimension `k` of a space `V` of dimension `k + 1`, the reference
basis against which `Orientation.transverse` is defined. -/
private def refBasis (hV : finrank R V = k + 1) (hW : finrank R W = k) : Basis (Fin k) R W :=
  haveI : FiniteDimensional R V := .of_finrank_eq_succ hV
  finBasisOfFinrankEq R W hW

variable [LinearOrder R] [IsStrictOrderedRing R] (o : Orientation R V (Fin (k + 1)))
  (hV : finrank R V = k + 1) (hW : finrank R W = k) (hv : v ∉ W)

open Classical in
/-- The orientation of a subspace `W` of dimension `k` of a space `V` of dimension `k + 1`
induced by an orientation `o` of `V` and a vector `v ∉ W`: a basis `b` of `W` is positive exactly
when `v, b 0, …, b (k - 1)` is a positive basis of `V`
(`Orientation.transverse_eq_orientation_iff`). -/
def transverse : Orientation R W (Fin k) :=
  if (Basis.mkFinConsOfNotMem v (refBasis hV hW) hv hV).orientation = o then
    (refBasis hV hW).orientation
  else -(refBasis hV hW).orientation

/-- **The transverse orientation is characterized by prepending the vector.** A basis `b` of `W`
is positive for the orientation induced by `o` and `v` exactly when the basis `c` of `V` with
`c = (v, b 0, …, b (k - 1))` is positive for `o`. -/
theorem transverse_eq_orientation_iff (b : Basis (Fin k) R W) (c : Basis (Fin (k + 1)) R V)
    (hc : ⇑c = Fin.cons v (W.subtype ∘ b)) :
    o.transverse hV hW hv = b.orientation ↔ c.orientation = o := by
  set b₀ := refBasis hV hW
  set c₀ := Basis.mkFinConsOfNotMem v b₀ hv hV
  -- `c` is positive for `c₀` exactly when `b` is positive for `b₀`.
  have hdet : c₀.det c = b₀.det b := by
    rw [hc]
    exact b₀.det_finCons_eq_det c₀ (Basis.coe_mkFinConsOfNotMem v b₀ hv hV) b
  have key : c₀.orientation = c.orientation ↔ b₀.orientation = b.orientation := by
    rw [c₀.orientation_eq_iff_det_pos, b₀.orientation_eq_iff_det_pos, hdet]
  rw [transverse]
  split_ifs with h
  · rw [← h, eq_comm (a := c.orientation), key]
  · obtain rfl : o = -c₀.orientation := (c₀.orientation_ne_iff_eq_neg o).1 (Ne.symm h)
    rw [eq_comm, ← b₀.orientation_ne_iff_eq_neg, ← c₀.orientation_ne_iff_eq_neg, ne_comm,
      ne_comm (a := c.orientation)]
    exact not_congr key.symm

/-- **The transverse orientation through determinants.** For any basis `e` of `V`, a basis `b` of
`W` is positive for the orientation induced by `o` and `v` exactly when the determinant
`e.det (v, b 0, …, b (k - 1))` is positive if `o` is the orientation of `e`, and negative
otherwise. -/
theorem transverse_eq_orientation_iff_det (b : Basis (Fin k) R W) (e : Basis (Fin (k + 1)) R V) :
    o.transverse hV hW hv = b.orientation ↔
      (o = e.orientation ↔ 0 < e.det (Fin.cons v (W.subtype ∘ b))) := by
  set c := Basis.mkFinConsOfNotMem v b hv hV
  have hc : ⇑c = Fin.cons v (W.subtype ∘ b) := Basis.coe_mkFinConsOfNotMem v b hv hV
  rw [transverse_eq_orientation_iff o hV hW hv b c hc, ← hc, ← e.orientation_eq_iff_det_pos]
  rcases e.orientation_eq_or_eq_neg o with rfl | rfl
  · simp only [true_iff]
    exact eq_comm
  · have hne : ¬(-e.orientation = e.orientation) := (Module.Ray.ne_neg_self _).symm
    simp only [hne, false_iff]
    rw [← e.orientation_ne_iff_eq_neg]
    exact ne_comm

/-- Reversing the orientation of `V` reverses the induced orientation of `W`. -/
@[simp]
theorem transverse_neg : (-o).transverse hV hW hv = -o.transverse hV hW hv := by
  set b := refBasis hV hW
  set c := Basis.mkFinConsOfNotMem v b hv hV
  have hc : ⇑c = Fin.cons v (W.subtype ∘ b) := Basis.coe_mkFinConsOfNotMem v b hv hV
  have hneg := transverse_eq_orientation_iff (-o) hV hW hv b c hc
  rcases b.orientation_eq_or_eq_neg (o.transverse hV hW hv) with h | h
  · -- `c` is positive for `o`, hence not for `-o`.
    have ho : c.orientation = o := (transverse_eq_orientation_iff o hV hW hv b c hc).1 h
    rw [h, ← b.orientation_ne_iff_eq_neg, ne_eq, hneg, ho]
    exact Module.Ray.ne_neg_self o
  · -- `c` is not positive for `o`, hence positive for `-o`.
    have ho : c.orientation ≠ o := fun ho ↦ Module.Ray.ne_neg_self b.orientation
      (((transverse_eq_orientation_iff o hV hW hv b c hc).2 ho).symm.trans h)
    have hc' : c.orientation = -o := by
      rcases c.orientation_eq_or_eq_neg o with h' | h'
      · exact absurd h'.symm ho
      · rw [h']
        exact (_root_.neg_neg c.orientation).symm
    rw [hneg.2 hc', h]
    exact (_root_.neg_neg b.orientation).symm

/-- Scaling the orientation of `V` by a unit scales the induced orientation of `W`. -/
@[simp]
theorem transverse_units_smul (u : Rˣ) :
    (u • o).transverse hV hW hv = u • o.transverse hV hW hv :=
  Module.Ray.units_smul_of_map_neg (F := (Orientation.transverse · hV hW hv))
    (transverse_neg · hV hW hv) u o

/-- The transverse orientation depends only on the class of the vector modulo `W`: two vectors
`v, v' ∉ W` with `v' - v ∈ W` induce the same orientation of `W`. -/
theorem transverse_congr {v' : V} (hv' : v' ∉ W) (hvv' : v' - v ∈ W) :
    o.transverse hV hW hv' = o.transverse hV hW hv := by
  have : FiniteDimensional R V := .of_finrank_eq_succ hV
  set b := finBasisOfFinrankEq R W hW
  set e := finBasisOfFinrankEq R V hV
  -- `v' - v` followed by a basis of `W` is linearly dependent, so `e.det` vanishes on it.
  have hzero : e.det (Fin.cons (v' - v) (W.subtype ∘ b)) = 0 := by
    refine e.det.map_linearDependent _ fun hli ↦ ?_
    refine (linearIndependent_finCons.1 hli).2 ?_
    rwa [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hdet : e.det (Fin.cons v' (W.subtype ∘ b)) = e.det (Fin.cons v (W.subtype ∘ b)) := by
    simpa only [AlternatingMap.coe_multilinearMap, add_sub_cancel, hzero, add_zero] using
      e.det.toMultilinearMap.cons_add (W.subtype ∘ b) v (v' - v)
  have key : o.transverse hV hW hv' = b.orientation ↔ o.transverse hV hW hv = b.orientation := by
    rw [transverse_eq_orientation_iff_det o hV hW hv' b e, hdet,
      ← transverse_eq_orientation_iff_det o hV hW hv b e]
  by_cases hb : o.transverse hV hW hv = b.orientation
  · rw [hb, key.2 hb]
  · rw [(b.orientation_ne_iff_eq_neg _).1 hb, (b.orientation_ne_iff_eq_neg _).1 (mt key.1 hb)]

/-- Reversing the vector reverses the induced orientation: `-v` and `v` lie on opposite sides of
`W`. -/
theorem transverse_neg_vector (hv' : -v ∉ W) :
    o.transverse hV hW hv' = -o.transverse hV hW hv := by
  have : FiniteDimensional R V := .of_finrank_eq_succ hV
  set b := finBasisOfFinrankEq R W hW
  set e := finBasisOfFinrankEq R V hV
  set d := e.det (Fin.cons v (W.subtype ∘ b))
  -- The determinant of `v, b 0, …` is nonzero, and negating `v` negates it.
  have hd : d ≠ 0 := by
    have h := e.isUnit_det (Basis.mkFinConsOfNotMem v b hv hV)
    rw [Basis.coe_mkFinConsOfNotMem] at h
    exact h.ne_zero
  have hdet : e.det (Fin.cons (-v) (W.subtype ∘ b)) = -d := by
    simpa only [AlternatingMap.coe_multilinearMap, RingHom.id_apply, neg_one_smul] using
      e.det.toMultilinearMap.cons_smul (W.subtype ∘ b) (-1 : R) v
  have hpos : 0 < -d ↔ ¬0 < d := by
    rw [neg_pos, not_lt]
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hd⟩
  have key : o.transverse hV hW hv' = b.orientation ↔ ¬o.transverse hV hW hv = b.orientation := by
    rw [transverse_eq_orientation_iff_det o hV hW hv' b e, hdet, hpos,
      transverse_eq_orientation_iff_det o hV hW hv b e]
    tauto
  by_cases hb : o.transverse hV hW hv = b.orientation
  · rw [hb, ← b.orientation_ne_iff_eq_neg, ne_eq, key, not_not, hb]
  · rw [(b.orientation_ne_iff_eq_neg _).1 hb, key.2 hb, Module.Ray.neg_neg]

end Orientation

namespace Orientation

/-! ### Short exact sequences -/

section ShortExact

variable {K U V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {f : U →ₗ[K] V} {g : V →ₗ[K] W} {a c : ℕ}
  [FiniteDimensional K U] [FiniteDimensional K W]
  {U' V' : Type*} [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
  [FiniteDimensional K U'] {f' : U' →ₗ[K] V'} {g' : V' →ₗ[K] W}

/-- **Outward-first boundary orientations of a short exact sequence.** Let
`0 → U → V → W → 0` and `0 → U' → V' → W → 0` be short exact sequences, and let `ι : U' → U`
and `J : V' → V` be injective maps commuting with them, whose images are hyperplanes. Let
`u ∈ U` lie outside the image of `ι`, and let `oU'` be the orientation of `U'` corresponding to
the orientation of the image of `ι` induced by `oU` and `u`. Then the orientation of the image of
`J` induced by the subspace-first orientation `[U][W]` of `V` and the vector `f u` corresponds to
the subspace-first orientation `[U'][W]` of `V'`. Informally, `[u][U'] = [U]` gives
`[f u][U'][W] = [U][W]`. -/
theorem transverse_shortExact (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hf' : Function.Injective f') (hfg' : Function.Exact f' g')
    (hg' : Function.Surjective g') {ι : U' →ₗ[K] U} {J : V' →ₗ[K] V} (hι : Function.Injective ι)
    (hJ : Function.Injective J) (hfι : f ∘ₗ ι = J ∘ₗ f') (hgJ : g ∘ₗ J = g') {u : U}
    (hu : u ∉ LinearMap.range ι) (hfu : f u ∉ LinearMap.range J)
    (oU : Orientation K U (Fin (a + 1))) (oU' : Orientation K U' (Fin a))
    (p : Orientation K W (Fin c)) (hU : finrank K U = a + 1) (hU' : finrank K U' = a)
    (hc : finrank K W = c) (hUι : finrank K (LinearMap.range ι) = a)
    (hV : finrank K V = a + c + 1) (hVJ : finrank K (LinearMap.range J) = a + c)
    (hoU : oU.transverse hU hUι hu = map (Fin a) (LinearEquiv.ofInjective ι hι) oU') :
    (reindex K V (finCongr (Nat.add_right_comm a 1 c)) (shortExact hf hfg hg oU p hU hc)).transverse
        hV hVJ hfu =
      map (Fin (a + c)) (LinearEquiv.ofInjective J hJ) (shortExact hf' hfg' hg' oU' p hU' hc) := by
  set b' := finBasisOfFinrankEq K U' hU'
  set e := finBasisOfFinrankEq K W hc
  -- It suffices to treat the case where `oU'` and `p` are the orientations of `b'` and `e`.
  suffices key : ∀ oU : Orientation K U (Fin (a + 1)),
      oU.transverse hU hUι hu = map (Fin a) (LinearEquiv.ofInjective ι hι) b'.orientation →
      (reindex K V (finCongr (Nat.add_right_comm a 1 c))
          (shortExact hf hfg hg oU e.orientation hU hc)).transverse hV hVJ hfu =
        map (Fin (a + c)) (LinearEquiv.ofInjective J hJ)
          (shortExact hf' hfg' hg' b'.orientation e.orientation hU' hc) by
    have hfin' : Nat.card (Fin a) = finrank K U' := by rw [Nat.card_fin, hU']
    rcases oU'.eq_or_eq_neg b'.orientation hfin' with rfl | rfl <;>
      rcases e.orientation_eq_or_eq_neg p with rfl | rfl
    · exact key oU hoU
    · rw [shortExact_neg_right, Orientation.reindex_neg, transverse_neg, key oU hoU,
        shortExact_neg_right, Orientation.map_neg]
    all_goals
      have hneg := key (-oU) (by rw [transverse_neg, hoU, Orientation.map_neg, Module.Ray.neg_neg])
      rw [shortExact_neg_left, Orientation.reindex_neg, transverse_neg] at hneg
      simp only [shortExact_neg_left, shortExact_neg_right, Orientation.reindex_neg, transverse_neg,
        Orientation.map_neg, ← hneg, Module.Ray.neg_neg]
  intro oU hoU
  set eι := LinearEquiv.ofInjective ι hι
  set eJ := LinearEquiv.ofInjective J hJ
  -- `oU` is the orientation of the basis `u, ι (b' 0), …, ι (b' (a - 1))` of `U`.
  set cU := Basis.mkFinConsOfNotMem u (b'.map eι) hu hU
  have hcU : ⇑cU = Fin.cons u ((LinearMap.range ι).subtype ∘ b'.map eι) :=
    Basis.coe_mkFinConsOfNotMem _ _ _ _
  obtain rfl : cU.orientation = oU :=
    (transverse_eq_orientation_iff oU hU hUι hu (b'.map eι) cU hcU).1
      (by rw [hoU, Basis.orientation_map])
  -- The subspace-first basis `B'` of `V'` built from `b'` and lifts `s` of `e`.
  choose s hs using fun j ↦ hg' (e j)
  set B' := (Basis.ofExactLift hf' hfg' b' e s hs).reindex finSumFinEquiv
  have hB'₁ (i : Fin a) : B' (Fin.castAdd c i) = f' (b' i) := by
    simp [B', Basis.ofExactLift_inl]
  have hB'₂ (j : Fin c) : g' (B' (Fin.natAdd a j)) = e j := by
    simp [B', Basis.ofExactLift_inr, hs]
  -- The basis `f u, J (B' 0), …` of `V` is subspace-first for the sequence through `U`.
  set B := Basis.mkFinConsOfNotMem (f u) (B'.map eJ) hfu hV
  have hB : ⇑B = Fin.cons (f u) ((LinearMap.range J).subtype ∘ B'.map eJ) :=
    Basis.coe_mkFinConsOfNotMem _ _ _ _
  have hB₁ (i : Fin (a + 1)) :
      B.reindex (finCongr (Nat.add_right_comm a c 1)) (Fin.castAdd c i) = f (cU i) := by
    induction i using Fin.cases with
    | zero =>
      have : (finCongr (Nat.add_right_comm a c 1)).symm (Fin.castAdd c 0) = 0 := Fin.ext (by simp)
      rw [Basis.reindex_apply, this, hB, hcU, Fin.cons_zero, Fin.cons_zero]
    | succ i =>
      have : (finCongr (Nat.add_right_comm a c 1)).symm (Fin.castAdd c i.succ) =
          (Fin.castAdd c i).succ := Fin.ext (by simp)
      rw [Basis.reindex_apply, this, hB, hcU, Fin.cons_succ, Fin.cons_succ]
      simpa [eJ, eι, hB'₁] using (LinearMap.congr_fun hfι (b' i)).symm
  have hB₂ (j : Fin c) :
      g (B.reindex (finCongr (Nat.add_right_comm a c 1)) (Fin.natAdd (a + 1) j)) = e j := by
    have : (finCongr (Nat.add_right_comm a c 1)).symm (Fin.natAdd (a + 1) j) =
        (Fin.natAdd a j).succ := Fin.ext (by simp; omega)
    rw [Basis.reindex_apply, this, hB]
    simpa [eJ, hB'₂] using LinearMap.congr_fun hgJ (B' (Fin.natAdd a j))
  have hreindex : (B.reindex (finCongr (Nat.add_right_comm a c 1))).reindex
      (finCongr (Nat.add_right_comm a 1 c)) = B :=
    Basis.eq_of_apply_eq fun i ↦ by simp
  rw [shortExact_basis_orientation hf hfg hg hU hc cU e _ hB₁ hB₂, ← Basis.orientation_reindex,
    hreindex, shortExact_basis_orientation hf' hfg' hg' hU' hc b' e B' hB'₁ hB'₂,
    ← Basis.orientation_map]
  exact (transverse_eq_orientation_iff _ hV hVJ hfu (B'.map eJ) B hB).2 rfl

end ShortExact

/-! ### Hyperplanes through the quotient of a short exact sequence -/

section Quotient

variable {K U V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {a c : ℕ}

/-- Moving the first vector of `v, y 0, …, y (a + c - 1)` to position `a` puts the first `a`
vectors of `y` in front: this is the entry of the family read through `cycleRange` at a position
before `a`. -/
private theorem cons_cycleRange_castAdd {X : Type*} (v : X) (y : Fin (a + c) → X) (i : Fin a) :
    (Fin.cons v y : Fin (a + c + 1) → X)
      ((⟨a, by omega⟩ : Fin (a + c + 1)).cycleRange (Fin.castAdd (c + 1) i)) =
      y (Fin.castAdd c i) := by
  have h : (⟨a, by omega⟩ : Fin (a + c + 1)).cycleRange (Fin.castAdd (c + 1) i) =
      (Fin.castAdd c i).succ :=
    Fin.ext (by rw [Fin.coe_cycleRange_of_lt (by simp [Fin.lt_def])]; simp)
  rw [h, Fin.cons_succ]

/-- Moving the first vector of `v, y 0, …` to position `a` puts `v` at position `a`. -/
private theorem cons_cycleRange_natAdd_zero {X : Type*} (v : X) (y : Fin (a + c) → X) :
    (Fin.cons v y : Fin (a + c + 1) → X)
      ((⟨a, by omega⟩ : Fin (a + c + 1)).cycleRange (Fin.natAdd a (0 : Fin (c + 1)))) = v := by
  rw [Fin.cycleRange_of_eq (Fin.ext (by simp)), Fin.cons_zero]

/-- Moving the first vector of `v, y 0, …` to position `a` leaves the vectors after position `a`
in place. -/
private theorem cons_cycleRange_natAdd_succ {X : Type*} (v : X) (y : Fin (a + c) → X) (j : Fin c) :
    (Fin.cons v y : Fin (a + c + 1) → X)
      ((⟨a, by omega⟩ : Fin (a + c + 1)).cycleRange (Fin.natAdd a j.succ)) =
      y (Fin.natAdd a j) := by
  have h : (Fin.natAdd a j.succ : Fin (a + c + 1)) = (Fin.natAdd a j).succ :=
    Fin.ext (by simp; omega)
  rw [Fin.cycleRange_of_gt (by simp [Fin.lt_def]), h, Fin.cons_succ]

/-- Moving the first vector of a basis to position `i` multiplies its orientation by
`(-1) ^ i`. -/
private theorem orientation_reindex_cycleRange_symm {n : ℕ} (B : Basis (Fin (n + 1)) K V)
    (i : Fin (n + 1)) :
    (B.reindex i.cycleRange.symm).orientation = (-1 : Kˣ) ^ (i : ℕ) • B.orientation := by
  rw [Basis.orientation_reindex, Orientation.reindex_perm, Equiv.Perm.sign_symm,
    Fin.sign_cycleRange]
  simp

/-- `Orientation.transverse_shortExact_right` when the orientations of `U` and `W'` are those of
bases `b` and `e'`. -/
private theorem transverse_shortExact_right_of_basis {V' W' : Type*} [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W'] [FiniteDimensional K U] [FiniteDimensional K W]
    [FiniteDimensional K W'] {f : U →ₗ[K] V} {g : V →ₗ[K] W} {f' : U →ₗ[K] V'}
    {g' : V' →ₗ[K] W'} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hf' : Function.Injective f') (hfg' : Function.Exact f' g')
    (hg' : Function.Surjective g') {J : V' →ₗ[K] V} {ι : W' →ₗ[K] W}
    (hJ : Function.Injective J) (hι : Function.Injective ι) (hfJ : J ∘ₗ f' = f)
    (hgJ : g ∘ₗ J = ι ∘ₗ g') {v : V} (hv : v ∉ LinearMap.range J)
    (hgv : g v ∉ LinearMap.range ι) (b : Basis (Fin a) K U) (e' : Basis (Fin c) K W')
    (oW : Orientation K W (Fin (c + 1)))
    (hU : finrank K U = a) (hW : finrank K W = c + 1) (hW' : finrank K W' = c)
    (hWι : finrank K (LinearMap.range ι) = c) (hV : finrank K V = a + c + 1)
    (hVJ : finrank K (LinearMap.range J) = a + c)
    (hoW : oW.transverse hW hWι hgv = map (Fin c) (LinearEquiv.ofInjective ι hι) e'.orientation) :
    (shortExact hf hfg hg b.orientation oW hU hW).transverse hV hVJ hv =
      (-1 : Kˣ) ^ a • map (Fin (a + c)) (LinearEquiv.ofInjective J hJ)
        (shortExact hf' hfg' hg' b.orientation e'.orientation hU hW') := by
  set eι := LinearEquiv.ofInjective ι hι
  set eJ := LinearEquiv.ofInjective J hJ
  -- `oW` is the orientation of the basis `g v, ι (e' 0), …, ι (e' (c - 1))` of `W`.
  set cW := Basis.mkFinConsOfNotMem (g v) (e'.map eι) hgv hW
  have hcW : ⇑cW = Fin.cons (g v) ((LinearMap.range ι).subtype ∘ e'.map eι) :=
    Basis.coe_mkFinConsOfNotMem _ _ _ _
  obtain rfl : cW.orientation = oW :=
    (transverse_eq_orientation_iff oW hW hWι hgv (e'.map eι) cW hcW).1
      (by rw [hoW, Basis.orientation_map])
  -- The subspace-first basis `B'` of `V'` built from `b` and lifts `s` of `e'`.
  choose s hs using fun j ↦ hg' (e' j)
  set B' := (Basis.ofExactLift hf' hfg' b e' s hs).reindex finSumFinEquiv
  have hB'₁ (i : Fin a) : B' (Fin.castAdd c i) = f' (b i) := by
    simp [B', Basis.ofExactLift_inl]
  have hB'₂ (j : Fin c) : g' (B' (Fin.natAdd a j)) = e' j := by
    simp [B', Basis.ofExactLift_inr, hs]
  -- The basis `v, J (B' 0), …` of `V`, and the basis `D` obtained by moving `v` to position `a`,
  -- which is subspace-first for the sequence through `W`.
  set B := Basis.mkFinConsOfNotMem v (B'.map eJ) hv hV
  have hB : ⇑B = Fin.cons v ((LinearMap.range J).subtype ∘ B'.map eJ) :=
    Basis.coe_mkFinConsOfNotMem _ _ _ _
  set i₀ : Fin (a + c + 1) := ⟨a, by omega⟩
  set D := B.reindex i₀.cycleRange.symm
  have hD₁ (i : Fin a) : D (Fin.castAdd (c + 1) i) = f (b i) := by
    rw [Basis.reindex_apply, Equiv.symm_symm, hB, cons_cycleRange_castAdd]
    simpa [eJ, hB'₁] using LinearMap.congr_fun hfJ (b i)
  have hD₂ (j : Fin (c + 1)) : g (D (Fin.natAdd a j)) = cW j := by
    rw [Basis.reindex_apply, Equiv.symm_symm, hB, hcW]
    induction j using Fin.cases with
    | zero => rw [cons_cycleRange_natAdd_zero, Fin.cons_zero]
    | succ j =>
      rw [cons_cycleRange_natAdd_succ, Fin.cons_succ]
      simpa [eJ, eι, hB'₂] using LinearMap.congr_fun hgJ (B' (Fin.natAdd a j))
  have hsq : ((-1 : Kˣ) ^ a) * (-1 : Kˣ) ^ a = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hDB : B.orientation = (-1 : Kˣ) ^ a • D.orientation := by
    rw [orientation_reindex_cycleRange_symm, smul_smul, hsq, one_smul]
  rw [shortExact_basis_orientation hf hfg hg hU hW b cW D hD₁ hD₂,
    shortExact_basis_orientation hf' hfg' hg' hU hW' b e' B' hB'₁ hB'₂, ← Basis.orientation_map,
    show D.orientation = (-1 : Kˣ) ^ a • B.orientation by
      rw [hDB, smul_smul, hsq, one_smul],
    transverse_units_smul]
  congr 1
  exact (transverse_eq_orientation_iff _ hV hVJ hv (B'.map eJ) B hB).2 rfl

/-- **Outward-first boundary orientations through the quotient of a short exact sequence.** Let
`0 → U → V → W → 0` and `0 → U → V' → W' → 0` be short exact sequences with the same subspace,
and let `J : V' → V` and `ι : W' → W` be injective maps commuting with them, whose images are
hyperplanes. Let `v ∈ V` lie outside the image of `J`, with `g v` outside the image of `ι`, and
let `oW'` be the orientation of `W'` corresponding to the orientation of the image of `ι` induced
by `oW` and `g v`. Then the orientation of the image of `J` induced by the subspace-first
orientation `[U][W]` of `V` and the vector `v` is `(-1) ^ dim U` times the subspace-first
orientation `[U][W']` of `V'`. Informally, `[g v][W'] = [W]` gives
`[U][W] = [U][v][W'] = (-1) ^ dim U [v][U][W']`. This is the counterpart of
`Orientation.transverse_shortExact` for a hyperplane cut out of the quotient rather than the
subspace. -/
theorem transverse_shortExact_right {V' W' : Type*} [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W'] [FiniteDimensional K U] [FiniteDimensional K W]
    [FiniteDimensional K W'] {f : U →ₗ[K] V} {g : V →ₗ[K] W} {f' : U →ₗ[K] V'}
    {g' : V' →ₗ[K] W'} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hf' : Function.Injective f') (hfg' : Function.Exact f' g')
    (hg' : Function.Surjective g') {J : V' →ₗ[K] V} {ι : W' →ₗ[K] W}
    (hJ : Function.Injective J) (hι : Function.Injective ι) (hfJ : J ∘ₗ f' = f)
    (hgJ : g ∘ₗ J = ι ∘ₗ g') {v : V} (hv : v ∉ LinearMap.range J)
    (hgv : g v ∉ LinearMap.range ι) (oU : Orientation K U (Fin a))
    (oW : Orientation K W (Fin (c + 1))) (oW' : Orientation K W' (Fin c))
    (hU : finrank K U = a) (hW : finrank K W = c + 1) (hW' : finrank K W' = c)
    (hWι : finrank K (LinearMap.range ι) = c) (hV : finrank K V = a + c + 1)
    (hVJ : finrank K (LinearMap.range J) = a + c)
    (hoW : oW.transverse hW hWι hgv = map (Fin c) (LinearEquiv.ofInjective ι hι) oW') :
    (shortExact hf hfg hg oU oW hU hW).transverse hV hVJ hv =
      (-1 : Kˣ) ^ a • map (Fin (a + c)) (LinearEquiv.ofInjective J hJ)
        (shortExact hf' hfg' hg' oU oW' hU hW') := by
  set b := finBasisOfFinrankEq K U hU
  set e' := finBasisOfFinrankEq K W' hW'
  -- It suffices to treat the case where `oU` and `oW'` are the orientations of `b` and `e'`.
  have key := transverse_shortExact_right_of_basis hf hfg hg hf' hfg' hg' hJ hι hfJ hgJ hv hgv b e'
    (hU := hU) (hW := hW) (hW' := hW') (hWι := hWι) (hV := hV) (hVJ := hVJ)
  rcases b.orientation_eq_or_eq_neg oU with rfl | rfl <;>
    rcases e'.orientation_eq_or_eq_neg oW' with rfl | rfl
  · exact key oW hoW
  · have hneg := key (-oW) (by rw [transverse_neg, hoW, Orientation.map_neg, Module.Ray.neg_neg])
    simp only [shortExact_neg_right, transverse_neg, Orientation.map_neg,
      Module.Ray.units_smul_neg] at hneg ⊢
    rw [← hneg, Module.Ray.neg_neg]
  · simp only [shortExact_neg_left, transverse_neg, Orientation.map_neg,
      Module.Ray.units_smul_neg, key oW hoW]
  · have hneg := key (-oW) (by rw [transverse_neg, hoW, Orientation.map_neg, Module.Ray.neg_neg])
    simp only [shortExact_neg_left, shortExact_neg_right, transverse_neg, Module.Ray.neg_neg]
      at hneg ⊢
    exact hneg

/-- **The subspace of a short exact sequence with the line as quotient.** Let
`0 → U → V → K → 0` be a short exact sequence, with `K` oriented by its standard basis, and let
`v ∈ V` with `0 < g v`. The orientation of the image of `f` induced by the subspace-first
orientation `[U][K]` of `V` and the vector `v` is `(-1) ^ dim U` times the image of the
orientation of `U`: informally `[U][K] = [U][v] = (-1) ^ dim U [v][U]`. -/
theorem transverse_shortExact_singleton [FiniteDimensional K U] {f : U →ₗ[K] V} {g : V →ₗ[K] K}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) {v : V}
    (hgv : 0 < g v) (hv : v ∉ LinearMap.range f) (oU : Orientation K U (Fin a))
    (hU : finrank K U = a) (hV : finrank K V = a + 1) (hUf : finrank K (LinearMap.range f) = a) :
    (shortExact hf hfg hg oU (Basis.singleton (Fin 1) K).orientation hU
        (finrank_self K)).transverse hV hUf hv =
      (-1 : Kˣ) ^ a • map (Fin a) (LinearEquiv.ofInjective f hf) oU := by
  set b := finBasisOfFinrankEq K U hU
  -- It suffices to treat the orientation of `b`.
  suffices key : (shortExact hf hfg hg b.orientation (Basis.singleton (Fin 1) K).orientation hU
      (finrank_self K)).transverse hV hUf hv =
        (-1 : Kˣ) ^ a • map (Fin a) (LinearEquiv.ofInjective f hf) b.orientation by
    rcases b.orientation_eq_or_eq_neg oU with rfl | rfl
    · exact key
    · rw [shortExact_neg_left, transverse_neg, key, Orientation.map_neg,
        Module.Ray.units_smul_neg]
  set ef := LinearEquiv.ofInjective f hf
  -- The basis `v, f (b 0), …` of `V`, and the basis `D` obtained by moving `v` to the end.
  set B := Basis.mkFinConsOfNotMem v (b.map ef) hv hV
  have hB : ⇑B = Fin.cons v ((LinearMap.range f).subtype ∘ b.map ef) :=
    Basis.coe_mkFinConsOfNotMem _ _ _ _
  set i₀ : Fin (a + 1) := ⟨a, by omega⟩
  set D := B.reindex i₀.cycleRange.symm
  -- `K` is also oriented by the basis `g v`, since `g v > 0`.
  set e := (Basis.singleton (Fin 1) K).unitsSMul fun _ ↦ Units.mk0 (g v) hgv.ne'
  have he : e.orientation = (Basis.singleton (Fin 1) K).orientation := by
    rw [Basis.orientation_unitsSMul]
    exact Module.Ray.units_smul_of_pos _ (by simpa using hgv) _
  have hD₁ (i : Fin a) : D (Fin.castAdd 1 i) = f (b i) := by
    rw [Basis.reindex_apply, Equiv.symm_symm, hB]
    refine (cons_cycleRange_castAdd (c := 0) v _ i).trans ?_
    simp [ef]
  have hD₂ (j : Fin 1) : g (D (Fin.natAdd a j)) = e j := by
    rw [Basis.reindex_apply, Equiv.symm_symm, hB, Fin.fin_one_eq_zero j]
    refine (congrArg g (cons_cycleRange_natAdd_zero (c := 0) v _)).trans ?_
    simp [e, Basis.unitsSMul_apply]
  rw [← he, shortExact_basis_orientation hf hfg hg hU (finrank_self K) b e D hD₁ hD₂,
    orientation_reindex_cycleRange_symm, transverse_units_smul, ← Basis.orientation_map]
  congr 1
  exact (transverse_eq_orientation_iff _ hV hUf hv (b.map ef) B hB).2 rfl

/-- **The subspace of a short exact sequence with the line as quotient, from the negative side.**
Let `0 → U → V → K → 0` be a short exact sequence, with `K` oriented by its standard basis, and
let `v ∈ V` with `g v < 0`. The orientation of the image of `f` induced by the subspace-first
orientation `[U][K]` of `V` and the vector `v` is `(-1) ^ (dim U + 1)` times the image of the
orientation of `U`. -/
theorem transverse_shortExact_singleton_of_neg [FiniteDimensional K U] {f : U →ₗ[K] V}
    {g : V →ₗ[K] K} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {v : V} (hgv : g v < 0) (hv : v ∉ LinearMap.range f)
    (oU : Orientation K U (Fin a)) (hU : finrank K U = a) (hV : finrank K V = a + 1)
    (hUf : finrank K (LinearMap.range f) = a) :
    (shortExact hf hfg hg oU (Basis.singleton (Fin 1) K).orientation hU
        (finrank_self K)).transverse hV hUf hv =
      (-1 : Kˣ) ^ (a + 1) • map (Fin a) (LinearEquiv.ofInjective f hf) oU := by
  have hv' : -v ∉ LinearMap.range f := fun h ↦ hv (by simpa using (LinearMap.range f).neg_mem h)
  have h := transverse_shortExact_singleton hf hfg hg (by simpa using hgv) hv' oU hU hV hUf
  rw [transverse_neg_vector _ hV hUf hv hv'] at h
  rw [pow_succ, mul_smul, Module.Ray.neg_units_smul, one_smul, Module.Ray.units_smul_neg, ← h,
    Module.Ray.neg_neg]

end Quotient

/-! ### Products -/

section Prod

variable {K E F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  [FiniteDimensional K E] [FiniteDimensional K F] {m n k : ℕ}

/-- **The boundary of the first factor of a product.** Let `p` be a hyperplane in `E` and
`v ∈ E × F` with `v.1 ∉ p`. The orientation of `p × F` induced by the product orientation `[E][F]`
and the vector `v` is the product of the orientation of `p` induced by `[E]` and `v.1` with
`[F]`: informally `[E][F] = [v.1][p][F]`. -/
theorem transverse_prod_left {p : Submodule K E} {v : E × F} (hv₁ : v.1 ∉ p)
    (o : Orientation K E (Fin (m + 1))) (o' : Orientation K F (Fin n)) (hE : finrank K E = m + 1)
    (hp : finrank K p = m) (hF : finrank K F = n) (hk : m + n = k)
    (hV : finrank K (E × F) = k + 1)
    (hW : finrank K (LinearMap.range (p.subtype.prodMap (LinearMap.id : F →ₗ[K] F))) = k)
    (hv : v ∉ LinearMap.range (p.subtype.prodMap (LinearMap.id : F →ₗ[K] F))) :
    (reindex K (E × F) (finCongr (by omega)) (prod o o' hE hF)).transverse hV hW hv =
      map (Fin k) (LinearEquiv.ofInjective _
          (p.injective_subtype.prodMap Function.injective_id :
            Function.Injective (p.subtype.prodMap (LinearMap.id : F →ₗ[K] F))))
        (reindex K (p × F) (finCongr hk) (prod (o.transverse hE hp hv₁) o' hp hF)) := by
  subst hk
  set J := p.subtype.prodMap (LinearMap.id : F →ₗ[K] F)
  have hJ : Function.Injective J := p.injective_subtype.prodMap Function.injective_id
  set eJ := LinearEquiv.ofInjective J hJ
  set eP := finBasisOfFinrankEq K p hp
  set cE := Basis.mkFinConsOfNotMem v.1 eP hv₁ hE
  have hcE : ⇑cE = Fin.cons v.1 (p.subtype ∘ eP) := Basis.coe_mkFinConsOfNotMem _ _ _ _
  set eF := finBasisOfFinrankEq K F hF
  -- It suffices to treat the orientations of `cE` and `eF`.
  suffices key : (reindex K (E × F) (finCongr (Nat.add_right_comm m 1 n))
      (prod cE.orientation eF.orientation hE hF)).transverse hV hW hv =
        map (Fin (m + n)) eJ (reindex K (p × F) (finCongr rfl)
          (prod (cE.orientation.transverse hE hp hv₁) eF.orientation hp hF)) by
    rcases cE.orientation_eq_or_eq_neg o with rfl | rfl <;>
      rcases eF.orientation_eq_or_eq_neg o' with rfl | rfl <;>
      simp only [prod_neg_left, prod_neg_right, Orientation.reindex_neg, transverse_neg,
        Orientation.map_neg, Module.Ray.neg_neg, key]
  -- The product basis, reindexed, is `(v.1, 0)` followed by `J` of the product basis of `p × F`.
  set P' := (eP.prod eF).reindex finSumFinEquiv
  set P := ((cE.prod eF).reindex finSumFinEquiv).reindex (finCongr (Nat.add_right_comm m 1 n))
  have hv₀ : (v.1, (0 : F)) ∉ LinearMap.range J := by simpa [J] using hv₁
  have hP : ⇑P = Fin.cons (v.1, 0) ((LinearMap.range J).subtype ∘ P'.map eJ) := by
    rw [Basis.coe_prod_reindex_finSumFinEquiv_finCongr, hcE]
    congr 1
    funext i
    induction i using Fin.addCases <;> simp [P', eJ, J]
  have hvv₀ : v - (v.1, 0) ∈ LinearMap.range J := ⟨(0, v.2), by ext <;> simp [J]⟩
  rw [(transverse_eq_orientation_iff cE.orientation hE hp hv₁ eP cE hcE).2 rfl,
    prod_basis_orientation, prod_basis_orientation, finCongr_refl, Orientation.reindex_refl,
    Equiv.refl_apply, ← Basis.orientation_reindex, transverse_congr _ hV hW hv₀ hv hvv₀,
    ← Basis.orientation_map]
  exact (transverse_eq_orientation_iff _ hV hW hv₀ (P'.map eJ) P hP).2 rfl

/-- **The boundary of the second factor of a product.** Let `p` be a hyperplane in `F` and
`v ∈ E × F` with `v.2 ∉ p`. The orientation of `E × p` induced by the product orientation `[E][F]`
and the vector `v` is `(-1) ^ dim E` times the product of `[E]` with the orientation of `p` induced
by `[F]` and `v.2`: informally `[E][F] = [E][v.2][p] = (-1) ^ dim E [v.2][E][p]`. -/
theorem transverse_prod_right {p : Submodule K F} {v : E × F} (hv₂ : v.2 ∉ p)
    (o : Orientation K E (Fin m)) (o' : Orientation K F (Fin (n + 1))) (hE : finrank K E = m)
    (hF : finrank K F = n + 1) (hp : finrank K p = n) (hk : m + n = k)
    (hV : finrank K (E × F) = k + 1)
    (hW : finrank K (LinearMap.range ((LinearMap.id : E →ₗ[K] E).prodMap p.subtype)) = k)
    (hv : v ∉ LinearMap.range ((LinearMap.id : E →ₗ[K] E).prodMap p.subtype)) :
    (reindex K (E × F) (finCongr (by omega)) (prod o o' hE hF)).transverse hV hW hv =
      (-1 : Kˣ) ^ m • map (Fin k) (LinearEquiv.ofInjective _
          (Function.injective_id.prodMap p.injective_subtype :
            Function.Injective ((LinearMap.id : E →ₗ[K] E).prodMap p.subtype)))
        (reindex K (E × p) (finCongr hk) (prod o (o'.transverse hF hp hv₂) hE hp)) := by
  subst hk
  set J := (LinearMap.id : E →ₗ[K] E).prodMap p.subtype
  have hJ : Function.Injective J := Function.injective_id.prodMap p.injective_subtype
  set eJ := LinearEquiv.ofInjective J hJ
  set eE := finBasisOfFinrankEq K E hE
  set eP := finBasisOfFinrankEq K p hp
  set cF := Basis.mkFinConsOfNotMem v.2 eP hv₂ hF
  have hcF : ⇑cF = Fin.cons v.2 (p.subtype ∘ eP) := Basis.coe_mkFinConsOfNotMem _ _ _ _
  -- Here `m + (n + 1)` and `m + n + 1` agree definitionally, so both reindexings are trivial.
  simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply]
  -- It suffices to treat the orientations of `eE` and `cF`.
  suffices key : (prod eE.orientation cF.orientation hE hF).transverse hV hW hv =
      (-1 : Kˣ) ^ m • map (Fin (m + n)) eJ
        (prod eE.orientation (cF.orientation.transverse hF hp hv₂) hE hp) by
    rcases eE.orientation_eq_or_eq_neg o with rfl | rfl <;>
      rcases cF.orientation_eq_or_eq_neg o' with rfl | rfl <;>
      simp only [prod_neg_left, prod_neg_right, transverse_neg, Orientation.map_neg,
        Module.Ray.units_smul_neg, Module.Ray.neg_neg, key]
  -- Moving `(0, v.2)` to the front of the product basis passes the `m` basis vectors of `E`.
  set P' := (eE.prod eP).reindex finSumFinEquiv
  set i₀ : Fin (m + n + 1) := ⟨m, by omega⟩
  set P := ((eE.prod cF).reindex finSumFinEquiv).reindex i₀.cycleRange
  have hv₀ : ((0 : E), v.2) ∉ LinearMap.range J := by simpa [J] using hv₂
  have hP : ⇑P = Fin.cons (0, v.2) ((LinearMap.range J).subtype ∘ P'.map eJ) := by
    rw [Basis.coe_prod_reindex_finSumFinEquiv_cycleRange, hcF]
    congr 1
    funext i
    induction i using Fin.addCases <;> simp [P', eJ, J]
  have hvv₀ : v - (0, v.2) ∈ LinearMap.range J := ⟨(v.1, 0), by ext <;> simp [J]⟩
  -- `P` is `(-1) ^ m` times the product basis.
  have hsign : P.orientation =
      (-1 : Kˣ) ^ m • ((eE.prod cF).reindex finSumFinEquiv).orientation := by
    rw [Basis.orientation_reindex, Orientation.reindex_perm, Fin.sign_cycleRange]
    simp [i₀]
  have hsq : ((-1 : Kˣ) ^ m) * (-1 : Kˣ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [(transverse_eq_orientation_iff cF.orientation hF hp hv₂ eP cF hcF).2 rfl,
    prod_basis_orientation, prod_basis_orientation,
    show ((eE.prod cF).reindex finSumFinEquiv).orientation = (-1 : Kˣ) ^ m • P.orientation by
      rw [hsign, smul_smul, hsq, one_smul],
    transverse_units_smul, transverse_congr _ hV hW hv₀ hv hvv₀, ← Basis.orientation_map]
  congr 1
  exact (transverse_eq_orientation_iff _ hV hW hv₀ (P'.map eJ) P hP).2 rfl

/-- **The hyperplane of the second factor of `K × F`, transported.** Let `L : K × F ≃ W` be a
linear equivalence and `f : F ≃ V` an isomorphism onto a hyperplane `V` of `W` with
`f u = L (0, u)`. The orientation of `V` induced by the image under `L` of the product orientation
`[K][F]`, for the standard orientation of `K`, and the vector `L (1, 0)` is the image under `f` of
the orientation of `F`: informally, `L_*([1][F]) = [L (1, 0)] f_*[F]`. -/
theorem transverse_reindex_map_prod_singleton {W : Type*} [AddCommGroup W] [Module K W]
    {V : Submodule K W} (L : (K × F) ≃ₗ[K] W) (f : F ≃ₗ[K] V) (hf : ∀ u, (f u : W) = L (0, u))
    (o : Orientation K F (Fin n)) (hF : finrank K F = n) (hW : finrank K W = n + 1)
    (hV : finrank K V = n) (hv : L (1, 0) ∉ V) :
    (reindex K W (finCongr (Nat.add_comm 1 n)) (map (Fin (1 + n)) L
        (prod (Basis.singleton (Fin 1) K).orientation o (finrank_self K) hF))).transverse
      hW hV hv = map (Fin n) f o := by
  set c := finBasisOfFinrankEq K F hF
  -- It suffices to treat the orientation of `c`.
  suffices key : (reindex K W (finCongr (Nat.add_comm 1 n)) (map (Fin (1 + n)) L
      (prod (Basis.singleton (Fin 1) K).orientation c.orientation (finrank_self K) hF))).transverse
        hW hV hv = map (Fin n) f c.orientation by
    rcases c.orientation_eq_or_eq_neg o with rfl | rfl
    · exact key
    · simp only [prod_neg_right, Orientation.map_neg, Orientation.reindex_neg, transverse_neg, key]
  -- The basis `L (1, 0), f (c 0), …` of `W` is the image under `L` of the product basis.
  set b := c.map f
  set C := Basis.mkFinConsOfNotMem (L (1, 0)) b hv hW
  have hC : ⇑C = Fin.cons (L (1, 0)) (V.subtype ∘ b) := Basis.coe_mkFinConsOfNotMem _ _ _ _
  have hCD : C = ((((Basis.singleton (Fin 1) K).prod c).reindex finSumFinEquiv).map L).reindex
      (finCongr (Nat.add_comm 1 n)) := by
    refine Basis.eq_of_apply_eq fun i ↦ ?_
    rw [hC, Basis.reindex_apply, Basis.map_apply, Basis.coe_prod_reindex_finSumFinEquiv,
      finCongr_symm, finCongr_apply]
    induction i using Fin.cases <;> simp [Fin.append_left_eq_cons, b, hf]
  rw [← Basis.orientation_map]
  refine (transverse_eq_orientation_iff _ hW hV hv b C hC).2 ?_
  rw [hCD, Basis.orientation_reindex, Basis.orientation_map, prod_basis_orientation]

end Prod

end Orientation
