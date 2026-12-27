/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Distance
public import TauCeti.Combinatorics.CombinatorialMap.LabelledTree
public import TauCeti.Combinatorics.CombinatorialMap.Opening.Basic
import Mathlib.Data.Fintype.Lattice
import TauCeti.Combinatorics.CombinatorialMap.Connectivity
import TauCeti.Dynamics.Ergodic.InducedMap.NextVisit

/-!
# The opening of a pointed quadrangulation is a tree

Let `Q` be a finite quadrangulation with integer labels on its darts that are constant around each
vertex and change by exactly `1` along each edge. A vertex is a local minimum if the labels go up
along all the edges at this vertex. This file shows that the vertices of the opening
`TauCeti.CombinatorialMap.cvsOpening` of `Q` are the vertices of `Q` that are not local minima, and
that its faces correspond to the local minima. Hence the opening has the Euler characteristic of
`Q`.

If the labels have only one local minimum `v`, then the opening has one face, and it is a tree iff
`Q` is planar. This is the case for the distances to a vertex `v` of a connected bipartite
quadrangulation. The opening of a planar quadrangulation labelled by these distances is a tree on
the vertices other than `v`, with labels that differ by at most `1` along its edges. This is the
labelled tree that the Cori–Vauquelin–Schaeffer bijection associates with the pointed
quadrangulation.

The proof for the faces follows the darts. From an ascending dart `x` that does not start at a local
minimum, go to the dart opposite to the first descending dart after `x` around its vertex. The label
decreases by `1`, so repeating this step leads to a local minimum. This vertex is the same for all
the darts in a face of the opening. Conversely, a function that is constant on the faces of the
opening does not change along these steps, and has the same value at the darts that start at one
local minimum.

## Main definitions

* `TauCeti.CombinatorialMap.IsLocalMinVertex`: a vertex is a local minimum of the labels.
* `TauCeti.CombinatorialMap.cvsOpeningVertexEquiv`: the vertices of the opening are the vertices of
  the quadrangulation that are not local minima.
* `TauCeti.CombinatorialMap.cvsOpeningFaceEquiv`: the faces of the opening are the local minima.

## Main statements

* `TauCeti.CombinatorialMap.eulerChar_cvsOpening`, `TauCeti.CombinatorialMap.genus_cvsOpening`: the
  opening has the Euler characteristic and the genus of the quadrangulation.
* `TauCeti.CombinatorialMap.IsBipartite.isLocalMinVertex_distLabel_iff`: in a bipartite map labelled
  by the distances to `v`, the only local minimum is `v`.

If the labels have only one local minimum:

* `TauCeti.CombinatorialMap.faceCount_cvsOpening`: the opening has one face.
* `TauCeti.CombinatorialMap.isTree_cvsOpening_iff`: the opening is a tree iff the quadrangulation is
  planar.
* `TauCeti.CombinatorialMap.IsPlanar.isLabelledTreeMap_cvsOpening`,
  `TauCeti.CombinatorialMap.IsPlanar.isLabelledTreeMap_cvsOpening_distLabel`: the opening of a
  planar quadrangulation, with its shifted labels, is a labelled tree map.

## References

* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian excursion*,
  Probab. Theory Related Fields 128 (2004), 161–212, §3.3, Proposition 1 (the opening of a planar
  quadrangulation is a spanning tree of the vertices other than `v`, for the mirror image of the
  rule used here).
* G. Chapuy, M. Marcus and G. Schaeffer, *A bijection for rooted maps on orientable surfaces*, SIAM
  J. Discrete Math. 23 (2009), 1587–1611 (bipartite quadrangulations of any genus and labelled maps
  with one face).
-/

public section

open Equiv Function Set

namespace TauCeti

namespace CombinatorialMap

/-! ### Local minima of the labels -/

section LocalMin

variable {D : Type*} {Q : CombinatorialMap D} {ℓ : D → ℤ}

variable (Q ℓ) in
/-- A vertex of a labelled map is a *local minimum* if all the darts that start at it are ascending:
the label goes up by `1` along each edge at this vertex. -/
def IsLocalMinVertex (u : Q.Vertex) : Prop := ∀ x, Q.vertexOf x = u → x ∈ openingDarts Q ℓ

/-- A vertex is a local minimum iff all the darts that start at it are ascending. -/
theorem isLocalMinVertex_iff {u : Q.Vertex} :
    Q.IsLocalMinVertex ℓ u ↔ ∀ x, Q.vertexOf x = u → x ∈ openingDarts Q ℓ := Iff.rfl

/-- The darts that start at a local minimum are ascending. -/
theorem IsLocalMinVertex.mem_openingDarts {u : Q.Vertex} (hu : Q.IsLocalMinVertex ℓ u) {x : D}
    (hx : Q.vertexOf x = u) : x ∈ openingDarts Q ℓ := hu x hx

/-- A vertex is not a local minimum iff some dart that starts at it is not ascending. -/
theorem not_isLocalMinVertex_iff {u : Q.Vertex} :
    ¬ Q.IsLocalMinVertex ℓ u ↔ ∃ x, Q.vertexOf x = u ∧ x ∉ openingDarts Q ℓ := by
  simp [isLocalMinVertex_iff]

/-- In a bipartite map labelled by the distances to `v`, the only local minimum is `v`. If the
map is not connected, then the labels are `0` outside the component of `v`, so there is no local
minimum there. -/
theorem IsBipartite.isLocalMinVertex_distLabel_iff (hB : Q.IsBipartite) {u v : Q.Vertex} :
    Q.IsLocalMinVertex (Q.distLabel v) u ↔ u = v := by
  obtain ⟨x, rfl⟩ := Q.vertexOf_surjective u
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hx
    by_cases hr : Q.graph.Reachable (Q.vertexOf x) v
    · obtain ⟨y, hyx, hy⟩ := exists_distLabel_α_lt hr hx
      have := (mem_openingDarts_iff _ _ _).1 (h.mem_openingDarts hyx)
      omega
    · have hr' : ¬ Q.graph.Reachable (Q.vertexOf (Q.α x)) v :=
        fun h' ↦ hr ((Q.reachable_vertexOf_α x).trans h')
      have := (mem_openingDarts_iff _ _ _).1 (h.mem_openingDarts rfl)
      simp [distLabel_apply, SimpleGraph.dist_eq_zero_of_not_reachable, hr, hr'] at this
  · rintro rfl
    refine isLocalMinVertex_iff.2 fun y hy ↦ ?_
    have h := (abs_eq zero_le_one).1
      (hB.abs_distLabel_α_sub (d := y) (by rw [hy]))
    rw [distLabel_apply _ _ y, hy, SimpleGraph.dist_self] at h
    rw [mem_openingDarts_iff, distLabel_apply _ _ y, hy, SimpleGraph.dist_self]
    rw [distLabel_apply] at h ⊢
    omega

/-- A finite labelled map with at least one dart has a local minimum. -/
theorem exists_isLocalMinVertex [Finite D] [Nonempty D] (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) : ∃ u, Q.IsLocalMinVertex ℓ u := by
  obtain ⟨m, hm⟩ := Finite.exists_min ℓ
  refine ⟨Q.vertexOf m, isLocalMinVertex_iff.2 fun x hx ↦ ?_⟩
  by_contra h
  have hxm : ℓ x = ℓ m := (Q.vertexOf_eq_vertexOf_iff.1 hx).apply_eq_of_apply_eq hσ
  rw [notMem_openingDarts_iff Q ℓ hα] at h
  have := hm (Q.α x)
  omega

end LocalMin

variable {D : Type*} [Finite D] {Q : CombinatorialMap D} {ℓ : D → ℤ}

section Invariant

/-! ### Functions constant on the faces of the opening

A function `f` on the darts of `Q` is invariant under the face permutation of the opening iff
`f (Q.α d) = f w` whenever `y` is ascending, `w` is the next ascending dart in the face of `y`, and
`d` is the next descending dart around the upper end of `y`. -/

variable {X : Type*} {f : D → X} (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
  (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)

/-- The functions on the darts of `Q` that are invariant under the face permutation of the opening,
in terms of the two first-return maps. -/
private theorem forall_apply_facePerm_cvsOpening_iff (hQ : Q.IsQuadrangulation) :
    (∀ x, f ((Q.cvsOpening ℓ hQ hσ hα).facePerm x) = f x) ↔
      ∀ y w d, y ∈ openingDarts Q ℓ → nextVisit Q.facePerm (openingDarts Q ℓ) y = some w →
        nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some d → f (Q.α d) = f w := by
  set T := Q.cvsOpening ℓ hQ hσ hα with hT
  -- The dart `w` is the image of `y` under the edge involution, and `Q.α d` under the rotation.
  have hw (y : {x // x ∈ openingDarts Q ℓ}) :
      nextVisit Q.facePerm (openingDarts Q ℓ) y = some (T.α y : D) := by
    rw [hT, coe_cvsOpening_α_apply]
    exact nextVisit_eq_some_inducedMap_of_mem_periodicPts
      (Q.facePerm.injective.mem_periodicPts _) y.property
  have hd (y : {x // x ∈ openingDarts Q ℓ}) :
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some (Q.α (T.σ y)) := by
    have hmem : Q.α y ∈ (openingDarts Q ℓ)ᶜ := fun h ↦
      (α_mem_openingDarts_iff Q ℓ hα y).1 h y.property
    rw [nextVisit_eq_some_inducedMap_of_mem_periodicPts (Q.σ.injective.mem_periodicPts _) hmem,
      hT, coe_cvsOpening_σ_apply, image_α_openingDarts Q ℓ hα, Q.α_α]
  constructor
  · intro hf y w d hy hyw hyd
    obtain rfl : (T.α ⟨y, hy⟩ : D) = w := Option.some.inj ((hw ⟨y, hy⟩).symm.trans hyw)
    obtain rfl : Q.α (T.σ ⟨y, hy⟩) = d := Option.some.inj ((hd ⟨y, hy⟩).symm.trans hyd)
    rw [Q.α_α, ← hf (T.α ⟨y, hy⟩), facePerm_apply, T.α_α]
  · intro hf x
    have h := hf _ _ _ (T.α x).property (hw (T.α x)) (hd (T.α x))
    rwa [T.α_α, Q.α_α, ← facePerm_apply] at h

/-- The face of a dart of the opening extends to a function on the darts of `Q`, to which the
results of this section apply. -/
private theorem exists_apply_eq_faceOf_cvsOpening (hQ : Q.IsQuadrangulation)
    (x : {x // x ∈ openingDarts Q ℓ}) :
    ∃ f : D → (Q.cvsOpening ℓ hQ hσ hα).Face,
      (∀ z : {x // x ∈ openingDarts Q ℓ}, f z = (Q.cvsOpening ℓ hQ hσ hα).faceOf z) ∧
      ∀ y w d, y ∈ openingDarts Q ℓ → nextVisit Q.facePerm (openingDarts Q ℓ) y = some w →
        nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some d → f (Q.α d) = f w := by
  have hext := Subtype.val_injective.extend_apply (Q.cvsOpening ℓ hQ hσ hα).faceOf
    fun _ ↦ (Q.cvsOpening ℓ hQ hσ hα).faceOf x
  exact ⟨_, hext, (forall_apply_facePerm_cvsOpening_iff hσ hα hQ).1 fun z ↦ by
    rw [hext, hext, faceOf_facePerm]⟩

omit [Finite D] in
/-- If the dart after `x` in its face is descending, then it is the first descending dart after
`α x` around its vertex. -/
private theorem nextVisit_σ_α_of_facePerm_notMem {x : D} (hx : Q.facePerm x ∉ openingDarts Q ℓ) :
    nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α x) = some (Q.facePerm x) := by
  rw [facePerm_apply] at hx ⊢
  exact nextVisit_of_apply_mem hx

omit [Finite D] in
/-- If `σ u` is ascending, then `u` and `σ u` have the same first descending dart. -/
private theorem nextVisit_apply_σ {u : D} (hu : Q.σ u ∈ openingDarts Q ℓ) :
    nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.σ u) = nextVisit Q.σ (openingDarts Q ℓ)ᶜ u := by
  refine nextVisit_iterate (n := 1) fun i hi hi' ↦ ?_
  rwa [Nat.le_antisymm hi' hi, iterate_one, notMem_compl_iff]

include hσ hα

omit [Finite D] in
/-- Let `d` be the first descending dart after `w` around its vertex. The label of `α d` is smaller
by `1` than the label of `w`. -/
private theorem apply_α_add_one_of_nextVisit {w d : D}
    (hd : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w = some d) : ℓ (Q.α d) + 1 = ℓ w := by
  rw [← (notMem_openingDarts_iff Q ℓ hα d).1 (mem_of_nextVisit_eq_some hd),
    ← inducedMap_eq_of_nextVisit_eq_some hd]
  exact apply_inducedMap_of_comp_eq hσ _ _

/-- Let `z` and `σ z` be ascending. If `f u = f (α d)` for all ascending `u` with a larger label,
where `d` is the first descending dart after `u` around its vertex, then `f z = f (σ z)`. -/
private theorem apply_eq_apply_σ
    (hf : ∀ y w d, y ∈ openingDarts Q ℓ → nextVisit Q.facePerm (openingDarts Q ℓ) y = some w →
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some d → f (Q.α d) = f w)
    {z : D} (hz : z ∈ openingDarts Q ℓ) (hσz : Q.σ z ∈ openingDarts Q ℓ)
    (ih : ∀ u ∈ openingDarts Q ℓ, ℓ z < ℓ u → ∀ d,
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ u = some d → f u = f (Q.α d)) :
    f z = f (Q.σ z) := by
  -- The proof goes along the face of `σ z` from the last ascending dart `y` before `σ z`.
  obtain ⟨y, hy, hyw⟩ :=
    (Perm.bijOn_inducedMap_of_finite Q.facePerm (openingDarts Q ℓ)).surjOn hσz
  have hnext : nextVisit Q.facePerm (openingDarts Q ℓ) y = some (Q.σ z) := by
    rw [← hyw]
    exact nextVisit_eq_some_inducedMap_of_mem_periodicPts
      (Q.facePerm.injective.mem_periodicPts y) hy
  obtain ⟨n, hn, hnw, -, hdesc⟩ := nextVisit_eq_some_iff.1 hnext
  have hlast {x : D} (hx : Q.facePerm x = Q.σ z) : Q.α x = z :=
    Q.σ.injective (by rw [← facePerm_apply, hx])
  -- The labels go up at the first step from `y`, and down at the other steps.
  have hlabel (i : ℕ) (hi : i < n) : ℓ (Q.facePerm^[i + 1] y) + i = ℓ y + 1 := by
    induction i with
    | zero => simpa [facePerm_apply, hσ] using hy
    | succ i IH =>
      have h := (notMem_openingDarts_iff Q ℓ hα _).1 (hdesc (i + 1) (by omega) hi)
      rw [iterate_succ_apply', facePerm_apply, hσ]
      have := IH (by omega)
      push_cast
      omega
  have hzn : ℓ z + (n - 1 : ℕ) = ℓ y + 1 := by
    have h := hlabel (n - 1) (by omega)
    rwa [Nat.sub_add_cancel hn, hnw, hσ] at h
  have key (i : ℕ) (hi : i + 1 < n) : f (Q.α (Q.facePerm^[i + 1] y)) = f (Q.σ z) := by
    induction i with
    | zero => exact hf y _ _ hy hnext (nextVisit_σ_α_of_facePerm_notMem (hdesc 1 one_pos hi))
    | succ i IH =>
      have hi' := hdesc (i + 1) (by omega) (by omega)
      have hu := (α_mem_openingDarts_iff Q ℓ hα _).2 hi'
      have h₁ := (notMem_openingDarts_iff Q ℓ hα _).1 hi'
      have h₂ := hlabel i (by omega)
      rw [← IH (by omega)]
      refine (ih _ hu (by omega) _ ?_).symm
      rw [iterate_succ_apply' _ (i + 1)]
      refine nextVisit_σ_α_of_facePerm_notMem ?_
      rw [← iterate_succ_apply' Q.facePerm]
      exact hdesc _ (by omega) hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  obtain _ | n := n
  · -- The dart `z` would be opposite to `y`.
    rw [zero_add, iterate_one] at hnw
    exact absurd hz (hlast hnw ▸ fun h ↦ (α_mem_openingDarts_iff Q ℓ hα y).1 h hy)
  · rw [iterate_succ_apply'] at hnw
    rw [← key n (by omega), hlast hnw]

/-- For every ascending dart `w` with a descending dart at its vertex, `f w = f (α d)`, where `d` is
the first descending dart after `w` around this vertex. -/
private theorem apply_eq_apply_α_of_nextVisit
    (hf : ∀ y w d, y ∈ openingDarts Q ℓ → nextVisit Q.facePerm (openingDarts Q ℓ) y = some w →
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some d → f (Q.α d) = f w)
    {w d : D} (hw : w ∈ openingDarts Q ℓ) (hd : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w = some d) :
    f w = f (Q.α d) := by
  induction w using (Finite.wellFounded_of_trans_of_irrefl
    (InvImage (· > ·) ℓ)).induction generalizing d with
  | _ w ih =>
  obtain ⟨n, -, hnd, hdA, -⟩ := nextVisit_eq_some_iff.1 hd
  have hiter (k : ℕ) (x : D) : ℓ (Q.σ^[k] x) = ℓ x := congrFun (iterate_invariant (funext hσ) k) x
  -- Go around the vertex from the descending dart `d` to `w`.
  have key (m : ℕ) (hm : Q.σ^[m] d ∈ openingDarts Q ℓ) {e : D}
      (he : nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.σ^[m] d) = some e) :
      f (Q.σ^[m] d) = f (Q.α e) := by
    induction m with
    | zero => exact absurd hm hdA
    | succ m IH =>
      have hℓ : ℓ (Q.σ^[m] d) = ℓ w := by rw [hiter, ← hnd, hiter]
      rw [iterate_succ_apply'] at hm he ⊢
      generalize Q.σ^[m] d = u at hm he hℓ IH ⊢
      have he' := (nextVisit_apply_σ hm).symm.trans he
      by_cases hu : u ∈ openingDarts Q ℓ
      · rw [← apply_eq_apply_σ hσ hα hf hu hm fun x hx hux c hc ↦ ih x (hℓ.symm.trans_lt hux) hx hc]
        exact IH hu he'
      · have hσu : Q.facePerm (Q.α u) = Q.σ u := by rw [facePerm_apply, Q.α_α]
        refine (hf (Q.α u) _ _ ((α_mem_openingDarts_iff Q ℓ hα u).2 hu) ?_ ?_).symm
        · rw [← hσu]
          exact nextVisit_of_apply_mem (hσu ▸ hm)
        · rwa [Q.α_α]
  have hcyc : Q.σ.SameCycle w d := ⟨n, by rw [zpow_natCast, Perm.coe_pow, hnd]⟩
  obtain ⟨m, rfl⟩ := hcyc.symm.exists_nat_pow_eq
  rw [Perm.coe_pow] at hw hd ⊢
  exact key m hw hd

/-- The function `f` has the same value at the ascending darts that start at one local minimum. -/
private theorem apply_eq_apply_of_isLocalMinVertex
    (hf : ∀ y w d, y ∈ openingDarts Q ℓ → nextVisit Q.facePerm (openingDarts Q ℓ) y = some w →
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some d → f (Q.α d) = f w)
    {a b : D} (ha : Q.IsLocalMinVertex ℓ (Q.vertexOf a)) (hab : Q.vertexOf a = Q.vertexOf b) :
    f a = f b := by
  obtain ⟨n, rfl⟩ := (Q.vertexOf_eq_vertexOf_iff.1 hab).exists_nat_pow_eq
  clear hab
  have hmem (k : ℕ) : (Q.σ ^ k) a ∈ openingDarts Q ℓ :=
    ha.mem_openingDarts (Q.vertexOf_eq_vertexOf_iff.2 (Perm.sameCycle_pow_left.2 (.refl _ _)))
  induction n with
  | zero => rfl
  | succ n IH =>
    rw [IH, pow_succ', Perm.mul_apply]
    exact apply_eq_apply_σ hσ hα hf (hmem n) (by simpa [pow_succ'] using hmem (n + 1))
      fun u hu _ d hd ↦ apply_eq_apply_α_of_nextVisit hσ hα hf hu hd

/-- Every value of `f` on the ascending darts is taken at a dart that starts at a local minimum. -/
private theorem exists_isLocalMinVertex_apply_eq
    (hf : ∀ y w d, y ∈ openingDarts Q ℓ → nextVisit Q.facePerm (openingDarts Q ℓ) y = some w →
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some d → f (Q.α d) = f w)
    {w : D} (hw : w ∈ openingDarts Q ℓ) :
    ∃ z, Q.IsLocalMinVertex ℓ (Q.vertexOf z) ∧ f z = f w := by
  induction w using (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) ℓ)).induction with
  | _ w ih =>
  cases hd : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w with
  | none =>
    refine ⟨w, fun x hx ↦ ?_, rfl⟩
    obtain ⟨n, hn, -, rfl⟩ := (Q.vertexOf_eq_vertexOf_iff.1 hx).symm.exists_pow_eq''
    exact notMem_compl_iff.1 (nextVisit_eq_none_iff.1 hd n hn)
  | some d =>
    have hlt : ℓ (Q.α d) < ℓ w := by
      have := apply_α_add_one_of_nextVisit hσ hα hd
      omega
    obtain ⟨z, hz, hzd⟩ := ih (Q.α d) hlt
      ((α_mem_openingDarts_iff Q ℓ hα d).2 (mem_of_nextVisit_eq_some hd))
    exact ⟨z, hz, hzd.trans (apply_eq_apply_α_of_nextVisit hσ hα hf hw hd).symm⟩

omit hσ hα in
variable (Q ℓ) in
/-- The vertex at which the descent from the dart `w` ends. The descent goes from `w` to `α d`,
where `d` is the first descending dart after `w` around its vertex, until there is none. -/
private noncomputable def descentVertex : D → Q.Vertex :=
  (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) ℓ)).fix fun w ih ↦
    (nextVisit Q.σ (openingDarts Q ℓ)ᶜ w).elim (Q.vertexOf w) fun d ↦
      open scoped Classical in
      if h : ℓ (Q.α d) < ℓ w then ih (Q.α d) h else Q.vertexOf w

omit hσ hα in
/-- The descent ends at `w` if no descending dart starts at the vertex of `w`. -/
private theorem descentVertex_of_eq_none {w : D}
    (hw : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w = none) :
    descentVertex Q ℓ w = Q.vertexOf w := by
  rw [descentVertex, WellFounded.fix_eq, hw, Option.elim_none]

/-- The first step of the descent. -/
private theorem descentVertex_of_eq_some {w d : D}
    (hw : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w = some d) :
    descentVertex Q ℓ w = descentVertex Q ℓ (Q.α d) := by
  have hlt : ℓ (Q.α d) < ℓ w := by
    have := apply_α_add_one_of_nextVisit hσ hα hw
    omega
  rw [descentVertex, WellFounded.fix_eq, hw, Option.elim_some, dite_eq_left hlt]

/-- If `σ u` is ascending, then the descents from `u` and `σ u` end at the same vertex. -/
private theorem descentVertex_apply_σ {u : D} (hu : Q.σ u ∈ openingDarts Q ℓ) :
    descentVertex Q ℓ (Q.σ u) = descentVertex Q ℓ u := by
  have h := nextVisit_apply_σ hu
  cases hd : nextVisit Q.σ (openingDarts Q ℓ)ᶜ u with
  | none => rw [descentVertex_of_eq_none hd, descentVertex_of_eq_none (h.trans hd), vertexOf_σ]
  | some d =>
    rw [descentVertex_of_eq_some hσ hα hd, descentVertex_of_eq_some hσ hα (h.trans hd)]

/-- The end of the descent is constant on the faces of the opening. -/
private theorem descentVertex_α_eq {y w d : D}
    (hw : nextVisit Q.facePerm (openingDarts Q ℓ) y = some w)
    (hd : nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some d) :
    descentVertex Q ℓ (Q.α d) = descentVertex Q ℓ w := by
  obtain ⟨n, hn, rfl, hwA, hdesc⟩ := nextVisit_eq_some_iff.1 hw
  rw [← descentVertex_of_eq_some hσ hα hd]
  -- Going along the face of `y`, the end of the descent from the opposite darts does not change.
  have key (i : ℕ) (hi : i < n) : descentVertex Q ℓ (Q.α (Q.facePerm^[i] y)) =
      descentVertex Q ℓ (Q.α y) := by
    induction i with
    | zero => rfl
    | succ i IH =>
      rw [← IH (by omega)]
      rw [iterate_succ_apply']
      refine (descentVertex_of_eq_some hσ hα (nextVisit_σ_α_of_facePerm_notMem ?_)).symm
      rw [← iterate_succ_apply' Q.facePerm]
      exact hdesc _ (by omega) hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [iterate_succ_apply', facePerm_apply] at hwA ⊢
  rw [descentVertex_apply_σ hσ hα hwA, key n (by omega)]

end Invariant

variable (hQ : Q.IsQuadrangulation) (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)

/-! ### The faces of the opening -/

/-- Two darts of the opening that start in `Q` at one local minimum lie in the same face. -/
theorem faceOf_cvsOpening_eq_of_isLocalMinVertex {x y : {x // x ∈ openingDarts Q ℓ}}
    (hx : Q.IsLocalMinVertex ℓ (Q.vertexOf x)) (hxy : Q.vertexOf x = Q.vertexOf y) :
    (Q.cvsOpening ℓ hQ hσ hα).faceOf x = (Q.cvsOpening ℓ hQ hσ hα).faceOf y := by
  obtain ⟨f, hf, hfT⟩ := exists_apply_eq_faceOf_cvsOpening hσ hα hQ x
  rw [← hf x, ← hf y]
  exact apply_eq_apply_of_isLocalMinVertex hσ hα hfT hx hxy

/-- Sending a local minimum of the labels to the face of the darts that start at it is a bijection
onto the faces of the opening. -/
private theorem bijective_faceOf_out :
    Bijective fun u : {u : Q.Vertex // Q.IsLocalMinVertex ℓ u} ↦
      (Q.cvsOpening ℓ hQ hσ hα).faceOf
        ⟨u.val.out, u.property.mem_openingDarts (Q.vertexOf_out u.val)⟩ := by
  set T := Q.cvsOpening ℓ hQ hσ hα
  refine ⟨fun u w h ↦ ?_, T.faceOf_surjective.forall.2 fun x ↦ ?_⟩
  · -- The end of the descent recovers the local minimum from the face.
    have hinv := (forall_apply_facePerm_cvsOpening_iff hσ hα hQ).2
      fun y w d _ hw hd ↦ descentVertex_α_eq hσ hα hw hd
    have hmin (u : {u : Q.Vertex // Q.IsLocalMinVertex ℓ u}) :
        descentVertex Q ℓ u.val.out = u := by
      rw [descentVertex_of_eq_none, vertexOf_out]
      refine nextVisit_eq_none_iff.2 fun n _ ↦ notMem_compl_iff.2 (u.property.mem_openingDarts ?_)
      exact (congrFun (iterate_invariant (funext Q.vertexOf_σ) n) _).trans (Q.vertexOf_out _)
    have := Perm.SameCycle.apply_eq_of_apply_eq
      (f := fun x : {x // x ∈ openingDarts Q ℓ} ↦ descentVertex Q ℓ x)
      (T.faceOf_eq_faceOf_iff.1 h) hinv
    exact Subtype.ext ((hmin u).symm.trans (this.trans (hmin w)))
  · obtain ⟨f, hf, hfT⟩ := exists_apply_eq_faceOf_cvsOpening hσ hα hQ x
    obtain ⟨z, hz, hzx⟩ := exists_isLocalMinVertex_apply_eq hσ hα hfT x.property
    refine ⟨⟨_, hz⟩, ?_⟩
    rw [hf, hf ⟨z, hz.mem_openingDarts rfl⟩] at hzx
    rw [← hzx]
    exact faceOf_cvsOpening_eq_of_isLocalMinVertex hQ hσ hα
      ((Q.vertexOf_out _).symm ▸ hz) (Q.vertexOf_out _)

/-- **The faces of the opening are the local minima of the labels.** The face that corresponds to a
local minimum is the face of the darts that start at it in `Q`. -/
noncomputable def cvsOpeningFaceEquiv :
    {u : Q.Vertex // Q.IsLocalMinVertex ℓ u} ≃ (Q.cvsOpening ℓ hQ hσ hα).Face :=
  Equiv.ofBijective _ (bijective_faceOf_out hQ hσ hα)

/-- The local minimum at which `x` starts in `Q` corresponds to the face of `x` in the opening. -/
@[simp]
theorem cvsOpeningFaceEquiv_vertexOf (x : {x // x ∈ openingDarts Q ℓ})
    (hx : Q.IsLocalMinVertex ℓ (Q.vertexOf x)) :
    cvsOpeningFaceEquiv hQ hσ hα ⟨Q.vertexOf x, hx⟩ = (Q.cvsOpening ℓ hQ hσ hα).faceOf x := by
  rw [cvsOpeningFaceEquiv, Equiv.ofBijective_apply]
  exact faceOf_cvsOpening_eq_of_isLocalMinVertex hQ hσ hα ((Q.vertexOf_out _).symm ▸ hx)
    (Q.vertexOf_out _)

/-! ### The vertices of the opening -/

include hα in
omit [Finite D] in
/-- A vertex is the upper end of an ascending dart iff it is not a local minimum. -/
private theorem exists_vertexOf_α_eq_iff {u : Q.Vertex} :
    (∃ x : {x // x ∈ openingDarts Q ℓ}, Q.vertexOf (Q.α x) = u) ↔ ¬ Q.IsLocalMinVertex ℓ u := by
  rw [not_isLocalMinVertex_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Q.α x, rfl, fun h ↦ (α_mem_openingDarts_iff Q ℓ hα x).1 h x.property⟩
  · rintro ⟨y, rfl, hy⟩
    exact ⟨⟨Q.α y, (α_mem_openingDarts_iff Q ℓ hα y).2 hy⟩, by rw [Q.α_α]⟩

/-- Sending the vertex of a dart `x` of the opening to the upper end of `x` is a bijection onto the
vertices of `Q` that are not local minima. -/
private theorem bijective_vertexOf_α_out :
    Bijective fun u : (Q.cvsOpening ℓ hQ hσ hα).Vertex ↦
      (⟨Q.vertexOf (Q.α u.out), (exists_vertexOf_α_eq_iff hα).1 ⟨u.out, rfl⟩⟩ :
        {u : Q.Vertex // ¬ Q.IsLocalMinVertex ℓ u}) := by
  refine ⟨fun u w h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rw [Subtype.mk.injEq] at h
    rw [← vertexOf_out _ u, ← vertexOf_out _ w, vertexOf_cvsOpening_eq_iff, h]
  · obtain ⟨x, rfl⟩ := (exists_vertexOf_α_eq_iff hα).2 hu
    refine ⟨(Q.cvsOpening ℓ hQ hσ hα).vertexOf x, ?_⟩
    rw [Subtype.mk.injEq, ← vertexOf_cvsOpening_eq_iff Q ℓ hQ hσ hα, vertexOf_out]

/-- **The vertices of the opening are the vertices of `Q` that are not local minima.** The vertex of
the opening at which the dart `x` starts is the upper end `Q.vertexOf (Q.α x)` of `x`. -/
noncomputable def cvsOpeningVertexEquiv :
    (Q.cvsOpening ℓ hQ hσ hα).Vertex ≃ {u : Q.Vertex // ¬ Q.IsLocalMinVertex ℓ u} :=
  Equiv.ofBijective _ (bijective_vertexOf_α_out hQ hσ hα)

/-- The vertex of the opening at which `x` starts corresponds to the upper end of `x`. -/
@[simp]
theorem coe_cvsOpeningVertexEquiv_vertexOf (x : {x // x ∈ openingDarts Q ℓ}) :
    (cvsOpeningVertexEquiv hQ hσ hα ((Q.cvsOpening ℓ hQ hσ hα).vertexOf x) : Q.Vertex) =
      Q.vertexOf (Q.α x) := by
  rw [cvsOpeningVertexEquiv, Equiv.ofBijective_apply,
    ← vertexOf_cvsOpening_eq_iff Q ℓ hQ hσ hα, vertexOf_out]

/-! ### The genus of the opening -/

/-- The vertices and the faces of the opening are together as many as the vertices of `Q`. -/
theorem vertexCount_cvsOpening_add_faceCount :
    (Q.cvsOpening ℓ hQ hσ hα).vertexCount + (Q.cvsOpening ℓ hQ hσ hα).faceCount =
      Q.vertexCount := by
  classical
  rw [← natCard_vertex, ← natCard_face, ← natCard_vertex,
    Nat.card_congr (cvsOpeningVertexEquiv hQ hσ hα),
    ← Nat.card_congr (cvsOpeningFaceEquiv hQ hσ hα), add_comm, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl _)]

/-- **The opening of a labelled quadrangulation has the Euler characteristic of the
quadrangulation.** -/
@[simp]
theorem eulerChar_cvsOpening : (Q.cvsOpening ℓ hQ hσ hα).eulerChar = Q.eulerChar := by
  have hV := vertexCount_cvsOpening_add_faceCount hQ hσ hα
  have hE := hQ.edgeCount_eq
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, edgeCount_cvsOpening,
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount]
  omega

/-- The opening of a labelled quadrangulation has the genus of the quadrangulation. If one of the
two maps is not connected, then this is the value `(2 - χ) / 2`, truncated to a natural number. -/
@[simp]
theorem genus_cvsOpening : (Q.cvsOpening ℓ hQ hσ hα).genus = Q.genus := by
  rw [genus_eq_toNat, genus_eq_toNat, eulerChar_cvsOpening]

/-! ### Labels with one local minimum -/

section Pointed

variable {v : Q.Vertex} (hv : ∀ u, Q.IsLocalMinVertex ℓ u → u = v)

include hv

/-- **The opening of a pointed quadrangulation has one face**, if `v` is the only local minimum of
the labels. The quadrangulation can have any genus. -/
theorem faceCount_cvsOpening : (Q.cvsOpening ℓ hQ hσ hα).faceCount = 1 := by
  obtain ⟨x, -⟩ := Q.vertexOf_surjective v
  have : Nonempty D := ⟨x⟩
  obtain ⟨u, hu⟩ := exists_isLocalMinVertex hσ hα
  rw [← natCard_face, ← Nat.card_congr (cvsOpeningFaceEquiv hQ hσ hα), Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b ↦ Subtype.ext ((hv _ a.property).trans (hv _ b.property).symm)⟩, ⟨⟨u, hu⟩⟩⟩

/-- If `v` is the only local minimum of the labels, then the opening is connected. -/
theorem isConnected_cvsOpening : (Q.cvsOpening ℓ hQ hσ hα).IsConnected :=
  isConnected_of_faceCount_eq_one (faceCount_cvsOpening hQ hσ hα hv)

/-- **The opening of a pointed quadrangulation is a tree iff the quadrangulation is planar.** Here
`v` is the only local minimum of the labels. -/
theorem isTree_cvsOpening_iff : (Q.cvsOpening ℓ hQ hσ hα).IsTree ↔ Q.IsPlanar := by
  have hconn : Q.IsConnected := by
    refine isConnected_of_forall_exists_apply_α_lt (v := v) hσ fun x hx ↦ ?_
    obtain ⟨y, hyx, hy⟩ := not_isLocalMinVertex_iff.1 (mt (hv _) hx)
    rw [notMem_openingDarts_iff Q ℓ hα] at hy
    exact ⟨y, hyx, by omega⟩
  simp only [isTree_iff, isPlanar_iff, isConnected_cvsOpening hQ hσ hα hv, hconn,
    eulerChar_cvsOpening, faceCount_cvsOpening hQ hσ hα hv, and_true]

/-- **The opening of a pointed planar quadrangulation is a labelled tree map.** Here `v` is the only
local minimum of the labels, and the labels of the opening are shifted to have the value `0` at a
given root `r`. -/
theorem IsPlanar.isLabelledTreeMap_cvsOpening (hP : Q.IsPlanar) (r : {x // x ∈ openingDarts Q ℓ}) :
    (Q.cvsOpening ℓ hQ hσ hα).IsLabelledTreeMap
      (fun x ↦ cvsOpeningLabel Q ℓ x - cvsOpeningLabel Q ℓ r) r where
  isTree := (isTree_cvsOpening_iff hQ hσ hα hv).2 hP
  apply_σ x := by rw [cvsOpeningLabel_σ]
  abs_apply_α_sub_le_one x := by
    simpa using abs_cvsOpeningLabel_α_sub_le_one Q ℓ hQ hσ hα x
  apply_root := sub_self _

end Pointed

omit hQ hσ hα in
/-- **A pointed planar quadrangulation opens to a labelled tree map.** Label the darts of a planar
quadrangulation by the distances to a vertex `v`. The opening is a tree map, and its labels, shifted
to have the value `0` at a given root `r`, differ by at most `1` along its edges. By
`TauCeti.CombinatorialMap.cvsOpeningVertexEquiv` and
`TauCeti.CombinatorialMap.IsBipartite.isLocalMinVertex_distLabel_iff`, its vertices are the vertices
of the quadrangulation other than `v`. -/
theorem IsPlanar.isLabelledTreeMap_cvsOpening_distLabel (hP : Q.IsPlanar) (hQ : Q.IsQuadrangulation)
    (v : Q.Vertex) (r : {x // x ∈ openingDarts Q (Q.distLabel v)}) :
    (Q.cvsOpening (Q.distLabel v) hQ (Q.distLabel_σ v)
      (hP.isConnected.abs_distLabel_α_sub
        (hP.isBipartite_of_isQuadrangulation hQ) v)).IsLabelledTreeMap
      (fun x ↦ cvsOpeningLabel Q (Q.distLabel v) x - cvsOpeningLabel Q (Q.distLabel v) r) r :=
  hP.isLabelledTreeMap_cvsOpening hQ _ _ (fun _ ↦
    (hP.isBipartite_of_isQuadrangulation hQ).isLocalMinVertex_distLabel_iff.1) r

end CombinatorialMap

end TauCeti
