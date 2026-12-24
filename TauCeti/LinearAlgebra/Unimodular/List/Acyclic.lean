/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.WordComplex
public import TauCeti.LinearAlgebra.Unimodular.List.Basic
public import TauCeti.RingTheory.StableRange
import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.LinearAlgebra.Unimodular

/-!
# Van der Kallen's acyclicity theorem for unimodular lists

Let `R` be a ring of Bass stable range at most `r` and let `M = Rⁿ × N`, for an arbitrary module
`N`. For `d` in `N` consider the unimodular lists of `M` whose vectors lie in the affine subspace
`Rⁿ + d`. They form a semi-simplicial set, a list being a simplex whose faces delete one vector.
Van der Kallen's theorem says that its reduced homology vanishes in degrees `≤ n - r - 1`, and that
the same holds, in degrees `≤ n - r - 1 - |w|`, for the lists `x` which a fixed list `w` completes
to a unimodular list `x, w`. In the indexing of `TauCeti.IsWordExactAt` by the length `p` of the
lists, both are the exactness in the degrees `p` with `p + |w| + r ≤ n`
(`TauCeti.HasStableRangeLE.isWordExactAt_unimodularListsIn`).

The proof is an induction on `n`, carried out together with the analogous statement for the union
of two parallel affine subspaces `Rⁿ + d` and `Rⁿ + d + e`, where `e` spans a complement of a
submodule containing `d`: there the range is better by one
(`TauCeti.HasStableRangeLE.isWordExactAt_unimodularListsIn_pair`). Both use van der Kallen's gluing
lemma (`TauCeti.IsWordExactAt.of_link`) to compare the lists in one alphabet `E` with those in a
smaller one `X`.

* If `w` is not empty and `r + 1 ≤ n`, the stable range condition provides a linear automorphism of
  `M` which preserves the alphabets and makes the first coordinate of the first vector `v` of `w`
  equal to `1`. For `X` take the vectors of `E` with first coordinate `0`. Splitting off `R v`
  identifies the lists in `X` completed by `w` with lists in rank `n - 1`, completed by one vector
  less.
* If `w` is not empty and `n ≤ r`, the only case in the range is that of two parallel affine
  subspaces with `n = r`, `w = [v]` and `p = 0`. There the stable range condition gives directly a
  vector of `Rⁿ + d + e` which completes `v`.
* If `w` is empty and `E = Rⁿ + d`, take for `X` the vectors of `E` with first coordinate `0` or
  `1`, a pair of parallel affine subspaces in rank `n - 1`.
* If `w` is empty and `E` is the union of `Rⁿ + d` and `Rⁿ + d + e`, take `X = Rⁿ + d`. The vector
  `d + e` can be appended to every unimodular list in `X`, and a vector of `E` outside `X` can be
  split off, its component along `e` being `1`.

## Main definitions

* `TauCeti.unimodularListsIn R E w`: the lists `x` of vectors in `E` for which `x, w` is unimodular.

## Main results

* `TauCeti.isWordExactAt_unimodularListsIn_of_equiv`: exactness for unimodular lists transfers along
  linear equivalences.
* `TauCeti.HasStableRangeLE.isWordExactAt_unimodularListsIn`: the lists in `Rⁿ + d` completed by
  `w` are exact in the degrees `p` with `p + |w| + r ≤ n`.
* `TauCeti.HasStableRangeLE.isWordExactAt_unimodularListsIn_pair`: the lists in the union of
  `Rⁿ + d` and `Rⁿ + d + e` completed by `w` are exact in the degrees `p` with
  `p + |w| + r ≤ n + 1`.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Theorem 2.6 and its proof.
-/

public section

universe u v

namespace TauCeti

section Defs

variable (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The lists `x` of vectors in `E` which the list `w` completes to a unimodular list `x, w`. -/
def unimodularListsIn (E : Set M) (w : List M) : Set (List M) :=
  {x | (∀ a ∈ x, a ∈ E) ∧ IsUnimodularList R (x ++ w)}

variable {R}

@[simp]
theorem mem_unimodularListsIn {E : Set M} {w x : List M} :
    x ∈ unimodularListsIn R E w ↔ (∀ a ∈ x, a ∈ E) ∧ IsUnimodularList R (x ++ w) :=
  Iff.rfl

/-- The lists completed by `w` are closed under passing to sublists. -/
theorem mem_unimodularListsIn_of_sublist {E : Set M} {w x y : List M}
    (hx : x ∈ unimodularListsIn R E w) (hy : y.Sublist x) : y ∈ unimodularListsIn R E w :=
  ⟨fun a ha ↦ hx.1 a (hy.subset ha), hx.2.sublist (hy.append_right w)⟩

/-- The lists completed by `w` do not depend on the order of `w`. -/
theorem unimodularListsIn_congr_perm (E : Set M) {w w' : List M} (h : w.Perm w') :
    unimodularListsIn R E w = unimodularListsIn R E w' :=
  Set.ext fun x ↦ and_congr_right fun _ ↦ isUnimodularList_perm (h.append_left x)

end Defs

section

variable {k : Type*} [Ring k] {R : Type*} [Ring R] {M M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {E X : Set M} {w : List M} {p : ℕ}

/-- Exactness for unimodular lists transfers along linear equivalences: if `e` identifies the
alphabet `E` with `E'`, then the lists in `E` completed by `w` are exact in degree `p` as soon as
the lists in `E'` completed by the image of `w` are. -/
theorem isWordExactAt_unimodularListsIn_of_equiv (e : M ≃ₗ[R] M') {E' : Set M'}
    (hE : ∀ x, e x ∈ E' ↔ x ∈ E)
    (h : IsWordExactAt k (unimodularListsIn R E' (w.map e)) p) :
    IsWordExactAt k (unimodularListsIn R E w) p := by
  refine h.of_map e e.symm (fun l hl ↦ ⟨by simpa [hE] using hl.1, ?_⟩) (fun l hl ↦ ⟨?_, ?_⟩)
    fun l _ ↦ by simp [Function.comp_def]
  · rw [← List.map_append, isUnimodularList_map_equiv]
    exact hl.2
  · simpa [← hE] using hl.1
  · rw [← isUnimodularList_map_equiv e, List.map_append]
    simpa [Function.comp_def] using hl.2

/-- There are no lists to consider when `w` itself is not unimodular. -/
private theorem isWordExactAt_of_not_isUnimodularList (hw : ¬ IsUnimodularList R w) :
    IsWordExactAt k (unimodularListsIn R E w) p := by
  have : unimodularListsIn R E w = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
    hw (hx.2.sublist (List.sublist_append_right x w))
  refine isWordExactAt_iff.2 fun z hz _ ↦ ⟨0, zero_mem _, ?_⟩
  simpa [this, eq_comm] using hz

private theorem link_eq (hXE : X ⊆ E) {u : List M} (hu : u ∈ unimodularListsIn R E w) :
    {x | (∀ a ∈ x, a ∈ X) ∧ x ++ u ∈ unimodularListsIn R E w} =
      unimodularListsIn R X (u ++ w) := by
  ext x
  simp only [mem_unimodularListsIn, Set.mem_ofPred_eq, List.append_assoc, List.mem_append]
  exact and_congr_right fun hx ↦ and_iff_right fun a ha ↦ ha.elim (fun h ↦ hXE (hx a h)) (hu.1 a)

/-- The first form of the gluing lemma, for unimodular lists. -/
private theorem isWordExactAt_of_subset (hXE : X ⊆ E)
    (hX : IsWordExactAt k (unimodularListsIn R X w) p)
    (hlink : ∀ v ∈ E, v ∉ X → ∀ t : List M, t.length < p →
      IsWordExactAt k (unimodularListsIn R X (v :: t ++ w)) (p - (t.length + 1))) :
    IsWordExactAt k (unimodularListsIn R E w) p := by
  refine .of_link (X := X) (fun l hl l' ↦ mem_unimodularListsIn_of_sublist hl) ?_
    fun v hv t ht htp ↦ ?_
  · convert hX using 1
    ext x
    simp only [mem_unimodularListsIn, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨fun a ha ↦ hXE (h.1 a ha), h.2⟩, h.1⟩⟩
  · rw [link_eq hXE ht]
    exact hlink v (ht.1 v (by simp)) hv t htp

/-- The second form of the gluing lemma, for unimodular lists. -/
private theorem isWordExactAt_of_append_singleton (hXE : X ⊆ E) {a : M} (haE : a ∈ E)
    (ha : ∀ x ∈ unimodularListsIn R X w, IsUnimodularList R (a :: (x ++ w)))
    (hlink : ∀ v ∈ E, v ∉ X → ∀ t : List M, t.length < p →
      IsWordExactAt k (unimodularListsIn R X (v :: t ++ w)) (p - (t.length + 1))) :
    IsWordExactAt k (unimodularListsIn R E w) p := by
  refine .of_link_of_append_singleton_mem (X := X) (a := a)
    (fun l hl l' ↦ mem_unimodularListsIn_of_sublist hl) (fun x hx hxX ↦ ⟨?_, ?_⟩)
    fun v hv t ht htp ↦ ?_
  · intro b hb
    obtain hb | hb := List.mem_append.1 hb
    · exact hx.1 b hb
    · rwa [List.mem_singleton.1 hb]
  · rw [List.append_assoc, List.singleton_append, isUnimodularList_perm List.perm_middle]
    exact ha x ⟨hxX, hx.2⟩
  · rw [link_eq hXE ht]
    exact hlink v (ht.1 v (by simp)) hv t htp

end

section Induction

variable {k : Type*} [Ring k] {R : Type*} [Ring R] {N : Type*} [AddCommGroup N] [Module R N]
  {n r c : ℕ} {D : Set N}

/-- **Splitting off a vector with first coordinate `1`.** Exactness for the lists in `Rⁿ × D`
completed by lists with one vector less gives exactness for the lists in `Rⁿ⁺¹ × D` of vectors with
first coordinate `0`. -/
private theorem isWordExactAt_of_apply_zero_eq_one {v : (Fin (n + 1) → R) × N} (hv : v.1 0 = 1)
    {t : List ((Fin (n + 1) → R) × N)} {p : ℕ}
    (h : ∀ w : List ((Fin n → R) × N), w.length = t.length →
      IsWordExactAt k (unimodularListsIn R {x | x.2 ∈ D} w) p) :
    IsWordExactAt k (unimodularListsIn R {x : (Fin (n + 1) → R) × N | x.1 0 = 0 ∧ x.2 ∈ D}
      (v :: t)) p := by
  -- the coordinates of `x - x₀ v` other than the first
  let h₀ : (Fin (n + 1) → R) × N →ₗ[R] R := LinearMap.proj 0 ∘ₗ LinearMap.fst R _ _
  let τ : (Fin (n + 1) → R) × N →ₗ[R] (Fin n → R) × N :=
    (LinearMap.funLeft R R Fin.succ).prodMap LinearMap.id
  let φ := τ - h₀.smulRight (τ v)
  let ι : (Fin n → R) × N →ₗ[R] (Fin (n + 1) → R) × N :=
    ((Fin.consLinearEquiv R fun _ ↦ R).toLinearMap ∘ₗ LinearMap.inr R R _).prodMap LinearMap.id
  have hh₀ (x : (Fin (n + 1) → R) × N) : h₀ x = x.1 0 := by simp [h₀]
  have hτ (x : (Fin (n + 1) → R) × N) : τ x = (Fin.tail x.1, x.2) :=
    Prod.ext (funext fun i ↦ by simp [τ, LinearMap.funLeft_apply, Fin.tail]) (by simp [τ])
  have hι (y : (Fin n → R) × N) : ι y = (Fin.cons 0 y.1, y.2) := by
    simp [ι, Fin.consLinearEquiv]
  have hφ (x : (Fin (n + 1) → R) × N) (hx : x.1 0 = 0) : φ x = (Fin.tail x.1, x.2) := by
    simp [φ, hh₀, hx, hτ]
  have hιφ (x : (Fin (n + 1) → R) × N) (hx : x.1 0 = 0) : ι (φ x) = x := by
    rw [hφ x hx, hι]
    exact Prod.ext (by simpa [hx] using Fin.cons_self_tail x.1) (by simp)
  have hsplit (l : List ((Fin (n + 1) → R) × N)) :
      IsUnimodularList R (l ++ v :: t) ↔ IsUnimodularList R (l.map φ ++ t.map φ) := by
    rw [isUnimodularList_perm List.perm_middle, ← List.map_append]
    refine isUnimodularList_cons_iff_map h₀ φ ι (by rw [hh₀, hv]) (by simp [φ, hh₀, hv])
      fun x ↦ Prod.ext (funext fun i ↦ ?_) (by simp [hι, φ, hh₀, hτ])
    cases i using Fin.cases <;> simp [hι, φ, hh₀, hτ, hv, Fin.tail]
  refine (h (t.map φ) (by simp)).of_map φ ι (fun l hl ↦ ⟨fun a ha ↦ ?_, (hsplit l).1 hl.2⟩)
    (fun l hl ↦ ⟨fun a ha ↦ ?_, (hsplit _).2 ?_⟩) fun l hl ↦ ?_
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [hφ b (hl.1 b hb).1]
    exact (hl.1 b hb).2
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨by simp [hι], hl.1 b hb⟩
  · have : (l.map ι).map φ = l := by
      rw [List.map_map]
      refine (List.map_congr_left fun y _ ↦ ?_).trans (List.map_id l)
      rw [Function.comp_apply, hφ _ (by simp [hι]), hι]
      simp
    rw [this]
    exact hl.2
  · rw [List.map_map]
    exact (List.map_congr_left fun x hx ↦ hιφ x (hl.1 x hx).1).trans (List.map_id l)

/-- **Shortening a unimodular vector.** In stable range at most `r ≤ n`, a unimodular vector `v` of
`Rⁿ × N` becomes unimodular in `Rⁿ`, with a functional given by `u`, after adding to its component
in `Rⁿ` a multiple `q v.2 • c` depending linearly on its component in `N`. -/
private theorem HasStableRangeLE.exists_sum_add_mul_mul_eq_one (hR : HasStableRangeLE R r)
    (hr : r ≤ n) {v : (Fin n → R) × N} (hv : Module.IsUnimodular R v) :
    ∃ (q : N →ₗ[R] R) (c u : Fin n → R), ∑ i, (v.1 i + q v.2 * c i) * u i = 1 := by
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.1 hv
  let q : N →ₗ[R] R := f ∘ₗ LinearMap.inr R _ N
  have hfq : ∑ i, v.1 i * f (fun j ↦ if i = j then 1 else 0, 0) + q v.2 = 1 := by
    have h := (f ∘ₗ LinearMap.inl R (Fin n → R) N).pi_apply_eq_sum_univ v.1
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul] at h
    rw [← h, LinearMap.comp_apply, LinearMap.inr_apply, ← map_add, Prod.fst_add_snd, hf]
  obtain ⟨c, hc⟩ := hR.exists_isUnimodular_add_mul (ι := Fin n) (by simpa using hr)
    (a := v.1) (d := q v.2) (Module.isUnimodular_pi_iff.2
      ⟨Sum.elim (fun i ↦ f (fun j ↦ if i = j then 1 else 0, 0)) 1, by simpa using hfq⟩)
  obtain ⟨u, hu⟩ := Module.isUnimodular_pi_iff.1 hc
  exact ⟨q, c, u, hu⟩

variable (R n N) in
/-- Moving the first coordinate of `Rⁿ⁺¹` to the complement: `Rⁿ⁺¹ × N ≃ Rⁿ × (R × N)`. -/
private def splitZero : ((Fin (n + 1) → R) × N) ≃ₗ[R] (Fin n → R) × (R × N) :=
  (((Fin.consLinearEquiv R fun _ ↦ R).symm.trans (LinearEquiv.prodComm R _ _)).prodCongr
    (LinearEquiv.refl R N)).trans (LinearEquiv.prodAssoc R _ _ _)

private theorem splitZero_apply (x : (Fin (n + 1) → R) × N) :
    splitZero R N n x = (Fin.tail x.1, (x.1 0, x.2)) := by
  simp [splitZero, Fin.consLinearEquiv]

/-- **Normalising a unimodular vector.** In stable range at most `r ≤ n`, a linear automorphism of
`Rⁿ⁺¹ × N` fixing the coordinate in `N` makes the first coordinate of a given unimodular vector
equal to `1`. -/
private theorem HasStableRangeLE.exists_equiv_apply_zero_eq_one (hR : HasStableRangeLE R r)
    (hr : r ≤ n) {v : (Fin (n + 1) → R) × N} (hv : Module.IsUnimodular R v) :
    ∃ e : ((Fin (n + 1) → R) × N) ≃ₗ[R] ((Fin (n + 1) → R) × N),
      (∀ x, (e x).2 = x.2) ∧ (e v).1 0 = 1 := by
  obtain ⟨q', c, u, hu⟩ := hR.exists_sum_add_mul_mul_eq_one hr
    ((splitZero R N n).isUnimodular_apply_iff.2 hv)
  -- a first transvection shortens the first coordinate and the component in `N` into the last `n`
  -- coordinates, on which the functional `u` then takes the value `1`; a second one corrects the
  -- first coordinate by a multiple of this functional
  let q : (Fin (n + 1) → R) × N →ₗ[R] R :=
    q' ∘ₗ LinearMap.snd R _ _ ∘ₗ (splitZero R N n).toLinearMap
  let s : (Fin (n + 1) → R) × N →ₗ[R] R :=
    (∑ i : Fin n, (LinearMap.proj i.succ ∘ₗ LinearMap.fst R _ N).smulRight (u i)).smulRight
      (1 - v.1 0)
  have hqa (x : (Fin (n + 1) → R) × N) : q x = q' (x.1 0, x.2) := by
    simp [q, splitZero_apply]
  have hsa (x : (Fin (n + 1) → R) × N) : s x = (∑ i, x.1 (Fin.succ i) * u i) * (1 - v.1 0) := by
    simp [s]
  have hq : q (Fin.cons 0 c, 0) = 0 := by
    simp [hqa, ← Prod.zero_eq_mk]
  have hs : s (Pi.single 0 1, 0) = 0 := by simp [hsa]
  refine ⟨(LinearEquiv.transvection hq).trans (LinearEquiv.transvection hs), fun x ↦ ?_, ?_⟩
  · simp [LinearMap.transvection.apply]
  · have hu' : ∑ i : Fin n, (v.1 i.succ + q' (v.1 0, v.2) * c i) * u i = 1 := by
      simpa [splitZero_apply, Fin.tail] using hu
    simp [LinearMap.transvection.apply, hsa, hqa, hu']

/-- The inductive step for lists completed by a nonempty list. -/
private theorem HasStableRangeLE.isWordExactAt_cons (hR : HasStableRangeLE R r) (hr : r ≤ n)
    (h : ∀ (w : List ((Fin n → R) × N)) (p : ℕ), p + w.length + r ≤ c →
      IsWordExactAt k (unimodularListsIn R {x | x.2 ∈ D} w) p)
    (v : (Fin (n + 1) → R) × N) (t : List ((Fin (n + 1) → R) × N)) {p : ℕ}
    (hp : p + (v :: t).length + r ≤ c + 1) :
    IsWordExactAt k (unimodularListsIn R {x | x.2 ∈ D} (v :: t)) p := by
  by_cases hw : IsUnimodularList R (v :: t)
  swap
  · exact isWordExactAt_of_not_isUnimodularList hw
  obtain ⟨e, he, hev⟩ := hR.exists_equiv_apply_zero_eq_one hr
    (isUnimodularList_singleton.1 (hw.sublist (List.singleton_sublist.2 List.mem_cons_self)))
  refine isWordExactAt_unimodularListsIn_of_equiv e (E' := {x | x.2 ∈ D}) (fun x ↦ by simp [he]) ?_
  rw [List.length_cons] at hp
  rw [List.map_cons]
  refine isWordExactAt_of_subset (X := {x | x.1 0 = 0 ∧ x.2 ∈ D}) (fun x hx ↦ hx.2)
    (isWordExactAt_of_apply_zero_eq_one hev fun w hw ↦ h w p ?_) fun u _ _ s hs ↦ ?_
  · rw [hw, List.length_map]
    omega
  · rw [unimodularListsIn_congr_perm _ (List.perm_middle (l₁ := u :: s))]
    refine isWordExactAt_of_apply_zero_eq_one hev fun w hw ↦ h w _ ?_
    rw [hw, List.length_append, List.length_cons, List.length_map]
    omega

/-- The lists in `Rⁿ⁺¹ + d`, from the lists in the union of two parallel affine subspaces in rank
`n`: those of the vectors with first coordinate `0` or `1`. -/
private theorem isWordExactAt_singleton_nil {d : N} {p : ℕ}
    (h : ∀ (w : List ((Fin n → R) × (R × N))) (q : ℕ), q + w.length ≤ p →
      IsWordExactAt k (unimodularListsIn R {x | x.2 ∈ ({(0, d), (0, d) + (1, 0)} : Set (R × N))} w)
        q) :
    IsWordExactAt k (unimodularListsIn R {x : (Fin (n + 1) → R) × N | x.2 ∈ ({d} : Set N)} [])
      p := by
  have hX (w : List ((Fin (n + 1) → R) × N)) (q : ℕ) (hq : q + w.length ≤ p) :
      IsWordExactAt k (unimodularListsIn R
        {x : (Fin (n + 1) → R) × N | (x.1 0 = 0 ∨ x.1 0 = 1) ∧ x.2 = d} w) q := by
    refine isWordExactAt_unimodularListsIn_of_equiv (splitZero R N n) (fun x ↦ ?_)
      (h _ q (by simpa using hq))
    simp [splitZero_apply, or_and_right]
  refine isWordExactAt_of_subset
    (X := {x : (Fin (n + 1) → R) × N | (x.1 0 = 0 ∨ x.1 0 = 1) ∧ x.2 = d})
    (fun x hx ↦ hx.2) (hX [] p (by simp)) fun v _ _ t ht ↦ hX _ _ ?_
  rw [List.append_nil, List.length_cons]
  omega

/-- The lists in the union of `Rⁿ + d` and `Rⁿ + d + e`, from the lists in `Rⁿ + d`. -/
private theorem isWordExactAt_pair_nil {d e : N} {f : N →ₗ[R] R} (hd : f d = 0) (he : f e = 1)
    {p : ℕ}
    (h : ∀ (w : List ((Fin n → R) × N)) (q : ℕ), q + w.length + 1 ≤ p →
      IsWordExactAt k (unimodularListsIn R {x | x.2 ∈ ({d} : Set N)} w) q) :
    IsWordExactAt k (unimodularListsIn R {x : (Fin n → R) × N | x.2 ∈ ({d, d + e} : Set N)} [])
      p := by
  let f' : (Fin n → R) × N →ₗ[R] R := f ∘ₗ LinearMap.snd R _ N
  -- a vector on which `f'` is `1` can be split off without changing the vectors in `Rⁿ + d`
  have hsplit (v : (Fin n → R) × N) (hv : f' v = 1) (l : List ((Fin n → R) × N)) :
      IsUnimodularList R (v :: l) ↔
        IsUnimodularList R (l.map (LinearMap.id - f'.smulRight v : _ →ₗ[R] _)) :=
    isUnimodularList_cons_iff_map f' _ LinearMap.id hv (by simp [hv]) (by simp)
  have hfix (v : (Fin n → R) × N) {x : List ((Fin n → R) × N)}
      (hx : ∀ a ∈ x, a.2 ∈ ({d} : Set N)) :
      x.map (LinearMap.id - f'.smulRight v : _ →ₗ[R] _) = x := by
    refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id x)
    simp [f', Set.mem_singleton_iff.1 (hx a ha), hd]
  refine isWordExactAt_of_append_singleton (X := {x | x.2 ∈ ({d} : Set N)}) (a := (0, d + e))
    (fun x hx ↦ Or.inl hx) (by simp) (fun x hx ↦ ?_) fun v hv hvX t ht ↦ ?_
  · rw [hsplit _ (by simp [f', hd, he]), List.append_nil, hfix _ hx.1]
    simpa using hx.2
  · have hv1 : f' v = 1 := by
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hv hvX
      rw [LinearMap.comp_apply, LinearMap.snd_apply, hv.resolve_left hvX, map_add, hd, he, zero_add]
    have heq : unimodularListsIn R {x : (Fin n → R) × N | x.2 ∈ ({d} : Set N)} (v :: t ++ []) =
        unimodularListsIn R {x | x.2 ∈ ({d} : Set N)}
          (t.map (LinearMap.id - f'.smulRight v : _ →ₗ[R] _)) := by
      ext x
      refine and_congr_right fun hx ↦ ?_
      rw [List.append_nil, isUnimodularList_perm List.perm_middle, hsplit v hv1, List.map_append,
        hfix v hx]
    rw [heq]
    refine h _ _ ?_
    rw [List.length_map]
    omega

/-- In rank `n ≥ r`, a unimodular vector is completed by a vector of the union of `Rⁿ + d` and
`Rⁿ + d + e`. -/
private theorem HasStableRangeLE.isWordExactAt_pair_singleton (hR : HasStableRangeLE R r)
    (hr : r ≤ n) {d e : N} {f : N →ₗ[R] R} (hd : f d = 0) (he : f e = 1)
    (v : (Fin n → R) × N) :
    IsWordExactAt k (unimodularListsIn R {x : (Fin n → R) × N | x.2 ∈ ({d, d + e} : Set N)} [v])
      0 := by
  by_cases hv : IsUnimodularList R [v]
  swap
  · exact isWordExactAt_of_not_isUnimodularList hv
  obtain ⟨q, c, u, hu⟩ := hR.exists_sum_add_mul_mul_eq_one hr (isUnimodularList_singleton.1 hv)
  -- `g` takes the value `1` at `v` and `0` at `(-q (d + e) • c, d + e)`
  let g : (Fin n → R) × N →ₗ[R] R := ∑ i,
    (LinearMap.proj i ∘ₗ LinearMap.fst R (Fin n → R) N +
      (q ∘ₗ LinearMap.snd R (Fin n → R) N).smulRight (c i) : _ →ₗ[R] R).smulRight (u i)
  have hg (x : (Fin n → R) × N) : g x = ∑ i, (x.1 i + q x.2 * c i) * u i := by simp [g]
  refine .zero_of_mem (v := (-(q (d + e) • c), d + e)) ⟨by simp, isUnimodularList_cons.2
    ⟨⟨f ∘ₗ LinearMap.snd R _ N - g.smulRight (f v.2), ?_, ?_⟩, hv⟩⟩
  · simp [hg, hd, he]
  · simp [hg, hu]

end Induction

section Main

variable {R : Type u} [Ring R] {r : ℕ} (k : Type*) [Ring k]

/-- The two acyclicity theorems in positive stable range, by a common induction on the rank. -/
private theorem HasStableRangeLE.isWordExactAt_aux (hR : HasStableRangeLE R r) (hr : 0 < r)
    (n : ℕ) : ∀ (N : Type (max u v)) [AddCommGroup N] [Module R N],
      (∀ (d : N) (w : List ((Fin n → R) × N)) (p : ℕ), p + w.length + r ≤ n →
        IsWordExactAt k (unimodularListsIn R {x | x.2 ∈ ({d} : Set N)} w) p) ∧
      ∀ (d e : N) (f : N →ₗ[R] R), f d = 0 → f e = 1 →
        ∀ (w : List ((Fin n → R) × N)) (p : ℕ), p + w.length + r ≤ n + 1 →
          IsWordExactAt k (unimodularListsIn R {x | x.2 ∈ ({d, d + e} : Set N)} w) p := by
  induction n with
  | zero =>
    intro N _ _
    refine ⟨fun d w p hp ↦ by omega, fun d e f hd he w p hp ↦ ?_⟩
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
    exact isWordExactAt_pair_nil hd he fun w q hq ↦ by omega
  | succ n ih =>
    intro N _ _
    have h₁ (d : N) (w : List ((Fin (n + 1) → R) × N)) (p : ℕ) (hp : p + w.length + r ≤ n + 1) :
        IsWordExactAt k (unimodularListsIn R {x | x.2 ∈ ({d} : Set N)} w) p := by
      cases w with
      | nil =>
        rw [List.length_nil] at hp
        exact isWordExactAt_singleton_nil fun w q hq ↦ (ih (R × N)).2 (0, d) (1, 0)
          (LinearMap.fst R R N) (by simp) (by simp) w q (by omega)
      | cons v t =>
        exact hR.isWordExactAt_cons (by rw [List.length_cons] at hp; omega) ((ih N).1 d) v t hp
    refine ⟨h₁, fun d e f hd he w p hp ↦ ?_⟩
    cases w with
    | nil =>
      rw [List.length_nil] at hp
      exact isWordExactAt_pair_nil hd he fun w q hq ↦ h₁ d w q (by omega)
    | cons v t =>
      by_cases hrn : r ≤ n
      · exact hR.isWordExactAt_cons hrn ((ih N).2 d e f hd he) v t hp
      · rw [List.length_cons] at hp
        obtain rfl : t = [] := List.length_eq_zero_iff.1 (by omega)
        obtain rfl : p = 0 := by omega
        exact hR.isWordExactAt_pair_singleton (by omega) hd he v

/-- Over the zero ring every vector can be appended to every list. -/
private theorem isWordExactAt_of_subsingleton [Subsingleton R] {M : Type*} [AddCommGroup M]
    [Module R M] {E : Set M} (hE : E.Nonempty) (w : List M) (p : ℕ) :
    IsWordExactAt k (unimodularListsIn R E w) p :=
  isWordExactAt_of_append_singleton subset_rfl hE.some_mem
    (fun _ _ ↦ isUnimodularList_of_subsingleton _) fun _ hv hv' ↦ (hv' hv).elim

variable {n : ℕ} {N : Type*} [AddCommGroup N] [Module R N]

/-- **Van der Kallen's acyclicity theorem.** Let `R` be a ring of Bass stable range at most `r`, let
`d` be a vector of a module `N`, and let `w` be a list of vectors of `Rⁿ × N`. The lists `x` of
vectors of the affine subspace `Rⁿ + d` for which `x, w` is unimodular form a semi-simplicial set
whose augmented chain complex is exact in every degree `p` with `p + |w| + r ≤ n`. In van der
Kallen's indexing by the dimension `p - 1`, its reduced homology vanishes in degrees
`≤ n - 1 - r - |w|`. -/
theorem HasStableRangeLE.isWordExactAt_unimodularListsIn (hR : HasStableRangeLE R r) (d : N)
    (w : List ((Fin n → R) × N)) {p : ℕ} (hp : p + w.length + r ≤ n) :
    IsWordExactAt k (unimodularListsIn R {x | x.2 = d} w) p := by
  obtain rfl | hr := r.eq_zero_or_pos
  · have := hasStableRangeLE_zero_iff.1 hR
    exact isWordExactAt_of_subsingleton k ⟨(0, d), rfl⟩ w p
  · -- the induction adds copies of `R` to `N`, so that it needs `N` in a universe above that of `R`
    refine isWordExactAt_unimodularListsIn_of_equiv
      ((LinearEquiv.refl R (Fin n → R)).prodCongr (ULift.moduleEquiv.{_, _, u} (M := N)).symm)
      (fun x ↦ ?_) ((hR.isWordExactAt_aux k hr n _).1 (.up d) _ p (by rwa [List.length_map]))
    simp [ULift.ext_iff]

/-- **Van der Kallen's acyclicity theorem for two parallel affine subspaces.** Let `d` and `e` be
vectors of `N` separated by a functional `f`, with `f d = 0` and `f e = 1`. For the lists of vectors
of the union of `Rⁿ + d` and `Rⁿ + d + e` which `w` completes to a unimodular list, the range of
exactness of `TauCeti.HasStableRangeLE.isWordExactAt_unimodularListsIn` improves by one. -/
theorem HasStableRangeLE.isWordExactAt_unimodularListsIn_pair (hR : HasStableRangeLE R r) {d e : N}
    {f : N →ₗ[R] R} (hd : f d = 0) (he : f e = 1) (w : List ((Fin n → R) × N)) {p : ℕ}
    (hp : p + w.length + r ≤ n + 1) :
    IsWordExactAt k (unimodularListsIn R {x | x.2 = d ∨ x.2 = d + e} w) p := by
  obtain rfl | hr := r.eq_zero_or_pos
  · have := hasStableRangeLE_zero_iff.1 hR
    exact isWordExactAt_of_subsingleton k ⟨(0, d), Or.inl rfl⟩ w p
  · have hf (x : N) : (f ∘ₗ (ULift.moduleEquiv.{_, _, u} (R := R)).toLinearMap) (.up x) = f x := by
      simp
    refine isWordExactAt_unimodularListsIn_of_equiv
      ((LinearEquiv.refl R (Fin n → R)).prodCongr (ULift.moduleEquiv.{_, _, u} (M := N)).symm)
      (fun x ↦ ?_) ((hR.isWordExactAt_aux k hr n _).2 (.up d) (.up e) _ ((hf d).trans hd)
        ((hf e).trans he) _ p (by rwa [List.length_map]))
    simp [ULift.ext_iff]

end Main

end TauCeti
