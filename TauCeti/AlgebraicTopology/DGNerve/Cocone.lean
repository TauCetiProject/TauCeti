/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.Nerve
public import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex
public import TauCeti.CategoryTheory.ComposableArrows.Basic
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Image
import TauCeti.Order.Interval.Finset.Fin

/-!
# Cocones of a simplex of the differential graded nerve

Let `x` be an `n`-simplex of the differential graded nerve `N_dg(C)` of a differential graded
category `C`, and `Y` an object of `C`. A cocone of `x` with apex `Y` is an `(n + 1)`-simplex whose
face opposite to the last vertex is `x` and whose last object is `Y`. What such a simplex adds to
`x` are its coherences into the last vertex: for every vertex `i` of `x` and every set `S` of
vertices of `x` after `i`, a morphism `c i S : x i ⟶ Y` of cohomological degree `-#S`, with

`d (c i S) = ∑_{t ∈ S} (-1) ^ #{s ∈ S | t ≤ s} • (c i (S \ {t}) - c t S₊ ∘ x i S₋ t)`,

where `S₋` and `S₊` are the vertices of `S` before and after `t`. The structure
`TauCeti.DGNerve.Cocone` consists of these morphisms. Its type mentions `x` and `Y` themselves, so
that no equation between objects enters, in contrast with the simplices of dimension `n + 1`
restricting to `x`; the two descriptions are compared by `TauCeti.DGNerve.Cocone.equiv`.

A monotone map `α : [m] → [n]` restricts a cocone of `x` to a cocone of the pullback of `x`, by
restricting the simplex of the cocone along the extension `[m] ⋆ [0] → [n] ⋆ [0]` of `α`
that preserves the last vertex.

## Main definitions

* `TauCeti.DGNerve.Cocone`: the cocones of a simplex with a given apex.
* `TauCeti.DGNerve.Cocone.toSimplex`: the simplex of dimension `n + 1` of a cocone.
* `TauCeti.DGNerve.Cocone.ofSimplex`: the cocone of a simplex of dimension `n + 1`.
* `TauCeti.DGNerve.Cocone.equiv`: the cocones of `x` with apex `Y` are the simplices of dimension
  `n + 1` that restrict to `x` and have last object `Y`.
* `TauCeti.DGNerve.Cocone.leg`, `TauCeti.DGNerve.Cocone.lastLeg`: the closed morphisms of degree
  zero from the vertices, and from the last vertex, to the apex.
* `TauCeti.DGNerve.Cocone.map`: the restriction of a cocone along a monotone map.
* `TauCeti.DGNerve.Cocone.ofComposableArrows`: the strict cocone of a string of closed morphisms of
  degree zero and a further closed morphism out of its last object.

## Main results

* `TauCeti.DGNerve.Simplex.ext_castSucc_last`: a simplex of dimension `n + 1` is determined by its
  restriction to the first `n + 1` vertices, its last object and its coherences into the last
  vertex.
* `TauCeti.DGNerve.Cocone.toSimplex_map`: the simplex of a restricted cocone is the restriction of
  its simplex along `SimplexCategory.joinVertex.map α`.
* `TauCeti.DGNerve.Cocone.map_id`, `TauCeti.DGNerve.Cocone.map_map`: restriction is functorial.
* `TauCeti.DGNerve.Cocone.leg_map`, `TauCeti.DGNerve.Cocone.lastLeg_map_heq`: the legs of a
  restricted cocone.
* `TauCeti.DGNerve.Cocone.map_ofComposableArrows`: the restriction of a strict cocone is strict.

## References

* J. Lurie, *Higher Algebra*, Construction 1.3.1.6.
-/

public section

open CategoryTheory Finset Simplicial

namespace TauCeti

universe v u

namespace DGNerve

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {n m : ℕ}

/-! ### Coherences into an apex -/

variable (R) in
/-- Coherence data from a string of objects `X 0, …, X n` to an object `Y`: for every vertex `i`
and every set `S` of later vertices, a morphism `X i ⟶ Y` of cohomological degree `d = -#S`. As
for `TauCeti.DGNerve.Coherences`, the degree is an argument constrained by the last hypothesis. -/
abbrev CoconeCoherences (X : Fin (n + 1) → C) (Y : C) : Type v :=
  ∀ (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ), S ⊆ Ioi i → d + #S = 0 →
    DGHom R d (X i) Y

/-- Coherences into an apex indexed by equal sets agree. -/
theorem CoconeCoherences.congr {X : Fin (n + 1) → C} {Y : C} (g : CoconeCoherences R X Y)
    {i : Fin (n + 1)} {S S' : Finset (Fin (n + 1))} {d : ℤ} (h : S = S') {hS : S ⊆ Ioi i}
    {hS' : S' ⊆ Ioi i} {hd : d + #S = 0} {hd' : d + #S' = 0} :
    g i S d hS hd = g i S' d hS' hd' := by
  subst h
  rfl

/-- The right-hand side of the equation defining the cocones of a simplex with coherences `f`. For
a vertex `i` and a set `S` of later vertices, writing `σ t = (-1) ^ #{s ∈ S | t ≤ s}`, it is
`∑_{t ∈ S} σ t • (g_{i, S \ {t}} - g_{t, S>t} ∘ f_{i, S<t, t})`, where
`g ∘ f = (-1) ^ (|f| * |g|) • dgComp f g` as in `TauCeti.DGNerve.boundary`. -/
noncomputable def coconeBoundary {X : Fin (n + 1) → C} {Y : C} (f : Coherences R X)
    (g : CoconeCoherences R X Y) (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ)
    (hS : S ⊆ Ioi i) (hd : d + #S = 0) : DGHom R (d + 1) (X i) Y :=
  ∑ t ∈ S.attach, (#{s ∈ S | t.val ≤ s} : ℤ).negOnePow •
    (g i (S.erase t) (d + 1) ((erase_subset _ _).trans hS)
        (add_one_add_card_erase_eq_zero t.property hd) -
      (#{s ∈ S | s < t.val} * #{s ∈ S | t.val < s} : ℤ).negOnePow •
        dgComp R
          (f i t {s ∈ S | s < t.val} _ (mem_Ioi.1 (hS t.property)).le
            (filter_lt_subset_Ioo_of_subset_Ioi hS) (neg_add_cancel _))
          (g t {s ∈ S | t.val < s} _ (filter_gt_subset_Ioi S _) (neg_add_cancel _))
          (neg_card_filter_lt_add_neg_card_filter_gt t.property hd))

/-- The defining formula of `TauCeti.DGNerve.coconeBoundary`. -/
-- The degree and subset proofs are `by` blocks because the lemmas they cite are not part of this
-- module's public interface.
theorem coconeBoundary_def {X : Fin (n + 1) → C} {Y : C} (f : Coherences R X)
    (g : CoconeCoherences R X Y) (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ)
    (hS : S ⊆ Ioi i) (hd : d + #S = 0) :
    coconeBoundary f g i S d hS hd =
      ∑ t ∈ S.attach, (#{s ∈ S | t.val ≤ s} : ℤ).negOnePow •
        (g i (S.erase t) (d + 1) ((erase_subset _ _).trans hS)
            (by exact add_one_add_card_erase_eq_zero t.property hd) -
          (#{s ∈ S | s < t.val} * #{s ∈ S | t.val < s} : ℤ).negOnePow •
            dgComp R
              (f i t {s ∈ S | s < t.val} _ (mem_Ioi.1 (hS t.property)).le
                (by exact filter_lt_subset_Ioo_of_subset_Ioi hS) (neg_add_cancel _))
              (g t {s ∈ S | t.val < s} _ (by exact filter_gt_subset_Ioi S _) (neg_add_cancel _))
              (by exact neg_card_filter_lt_add_neg_card_filter_gt t.property hd)) := by
  rw [coconeBoundary]

/-- The right-hand side of the equation of a cocone vanishes on the empty set, so a coherence into
the apex indexed by the empty set is closed. -/
@[simp]
theorem coconeBoundary_empty {X : Fin (n + 1) → C} {Y : C} (f : Coherences R X)
    (g : CoconeCoherences R X Y) (i : Fin (n + 1)) (d : ℤ) (hS : ∅ ⊆ Ioi i)
    (hd : d + #(∅ : Finset (Fin (n + 1))) = 0) : coconeBoundary f g i ∅ d hS hd = 0 := by
  simp [coconeBoundary]

/-! ### The last column of the coherences on a string -/

/-- The coherences into the last vertex of a string, as coherences from the other vertices to the
last object. -/
private def Coherences.lastColumn {X : Fin (n + 2) → C} (f : Coherences R X) :
    CoconeCoherences R (X ∘ Fin.castSucc) (X (Fin.last (n + 1))) := fun i S d hS hd ↦
  f i.castSucc (Fin.last (n + 1)) (S.image Fin.castSucc) d (Fin.le_last _)
    (Fin.image_castSucc_subset_Ioo_last_iff.2 hS)
    ((add_card_image_eq_zero_iff (Fin.castSucc_injective _)).2 hd)

private theorem Coherences.lastColumn_apply {X : Fin (n + 2) → C} (f : Coherences R X)
    {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ} (hS : S ⊆ Ioi i) (hd : d + #S = 0)
    (h₁ : i.castSucc ≤ Fin.last (n + 1))
    (h₂ : S.image Fin.castSucc ⊆ Ioo i.castSucc (Fin.last (n + 1)))
    (h₃ : d + #(S.image Fin.castSucc) = 0) :
    f.lastColumn i S d hS hd =
      f i.castSucc (Fin.last (n + 1)) (S.image Fin.castSucc) d h₁ h₂ h₃ :=
  rfl

/-- The equation of the differential graded nerve for a coherence into the last vertex is the
equation of a cocone. -/
private theorem boundary_image_castSucc_last {X : Fin (n + 2) → C} (f : Coherences R X)
    {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ} (hS : S ⊆ Ioi i) (hd : d + #S = 0)
    (h₁ : i.castSucc ≤ Fin.last (n + 1))
    (h₂ : S.image Fin.castSucc ⊆ Ioo i.castSucc (Fin.last (n + 1)))
    (h₃ : d + #(S.image Fin.castSucc) = 0) :
    boundary R f i.castSucc (Fin.last (n + 1)) (S.image Fin.castSucc) d h₁ h₂ h₃ =
      coconeBoundary (f.comap Fin.strictMono_castSucc) f.lastColumn i S d hS hd := by
  have hinj := Fin.castSucc_injective (n + 1)
  have himg (P : Fin (n + 2) → Prop) [DecidablePred P] :
      {s ∈ S.image Fin.castSucc | P s} = {s ∈ S | P s.castSucc}.image Fin.castSucc :=
    filter_image
  rw [boundary_def, coconeBoundary_def]
  symm
  refine sum_bij (fun t _ ↦ ⟨t.val.castSucc, mem_image_of_mem _ t.property⟩)
    (fun _ _ ↦ mem_attach _ _)
    (fun a _ b _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h))) (fun b _ ↦ ?_) fun t _ ↦ ?_
  · obtain ⟨a, ha, hab⟩ := mem_image.1 b.property
    exact ⟨⟨a, ha⟩, mem_attach _ _, Subtype.ext hab⟩
  have hle := himg (t.val.castSucc ≤ ·)
  have hlt := himg (· < t.val.castSucc)
  have hgt := himg (t.val.castSucc < ·)
  simp only [Fin.castSucc_le_castSucc_iff, Fin.castSucc_lt_castSucc_iff] at hle hlt hgt
  rw [show #{s ∈ S.image Fin.castSucc | t.val.castSucc ≤ s} = #{s ∈ S | t.val ≤ s} by
    rw [hle, card_image_of_injective _ hinj]]
  congr 1
  refine congrArg₂ (· - ·) (Coherences.congr f (image_erase hinj _ _)) ?_
  congr 1
  · rw [hlt, hgt, card_image_of_injective _ hinj, card_image_of_injective _ hinj]
  · rw [Coherences.comap_apply f _ _ _ _ (Fin.castSucc_le_castSucc_iff.2
      (mem_Ioi.1 (hS t.property)).le)
      (Fin.strictMono_castSucc.image_subset_Ioo (filter_lt_subset_Ioo_of_subset_Ioi hS))
      ((add_card_image_eq_zero_iff (Fin.castSucc_injective _)).2 (neg_add_cancel _))]
    exact Coherences.dgComp_congr f hlt.symm hgt.symm

/-- Coherences on the first `n + 1` objects of a string together with coherences from them to the
last object, assembled to coherences on the whole string. -/
private noncomputable def snocCoh {X : Fin (n + 2) → C} (f : Coherences R (X ∘ Fin.castSucc))
    (g : CoconeCoherences R (X ∘ Fin.castSucc) (X (Fin.last (n + 1)))) : Coherences R X :=
  fun i j S d _ _ _ ↦
    let T := S.preimage Fin.castSucc (Fin.castSucc_injective _).injOn
    Fin.lastCases (motive := fun j ↦ DGHom R d (X i) (X j))
      (Fin.lastCases (motive := fun i ↦ DGHom R d (X i) (X (Fin.last (n + 1))))
        (if h : d = 0 then castDeg R h.symm (dgId R _) else 0)
        (fun i ↦ if h : T ⊆ Ioi i ∧ d + #T = 0 then g i T d h.1 h.2 else 0) i)
      (fun j ↦ Fin.lastCases (motive := fun i ↦ DGHom R d (X i) (X j.castSucc)) 0
        (fun i ↦ if h : i ≤ j ∧ T ⊆ Ioo i j ∧ d + #T = 0 then f i j T d h.1 h.2.1 h.2.2 else 0) i)
      j

section snocCoh

variable {X : Fin (n + 2) → C} (f : Coherences R (X ∘ Fin.castSucc))
  (g : CoconeCoherences R (X ∘ Fin.castSucc) (X (Fin.last (n + 1))))

private theorem snocCoh_comap : (snocCoh f g).comap Fin.strictMono_castSucc = f := by
  funext i j S d hij hS hd
  rw [Coherences.comap_apply _ _ _ _ _ (Fin.castSucc_le_castSucc_iff.2 hij)
    (Fin.strictMono_castSucc.image_subset_Ioo hS)
    ((add_card_image_eq_zero_iff (Fin.castSucc_injective _)).2 hd)]
  simp only [snocCoh, Fin.lastCases_castSucc]
  rw [dite_eq_left ⟨hij, by rwa [preimage_image_eq _ (Fin.castSucc_injective _)],
    by rwa [preimage_image_eq _ (Fin.castSucc_injective _)]⟩]
  exact Coherences.congr f (preimage_image_eq S (Fin.castSucc_injective _))

private theorem snocCoh_lastColumn : (snocCoh f g).lastColumn = g := by
  funext i S d hS hd
  simp only [Coherences.lastColumn, snocCoh, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [dite_eq_left ⟨by rwa [preimage_image_eq _ (Fin.castSucc_injective _)],
    by rwa [preimage_image_eq _ (Fin.castSucc_injective _)]⟩]
  exact CoconeCoherences.congr g (preimage_image_eq S (Fin.castSucc_injective _))

private theorem snocCoh_last_last {S : Finset (Fin (n + 2))} {h₁ h₂ h₃} :
    snocCoh f g (Fin.last (n + 1)) (Fin.last (n + 1)) S 0 h₁ h₂ h₃ = dgId R _ := by
  simp only [snocCoh, Fin.lastCases_last, dite_true]
  exact castDeg_self R _ _

variable (hself : ∀ i, f i i ∅ 0 le_rfl (empty_subset _) (by simp) = dgId R (X i.castSucc))
  (hf : ∀ i j S d hij hS hd,
    dgDifferential R d (f i j S d hij hS hd) = boundary R f i j S d hij hS hd)
  (hg : ∀ i S d hS hd, dgDifferential R d (g i S d hS hd) = coconeBoundary f g i S d hS hd)

include hself in
private theorem snocCoh_self (i : Fin (n + 2)) :
    snocCoh f g i i ∅ 0 le_rfl (empty_subset _) (by simp) = dgId R (X i) := by
  cases i using Fin.lastCases with
  | last => exact snocCoh_last_last _ _
  | cast i =>
    have h := hself i
    rw [← snocCoh_comap f g, Coherences.comap_apply _ _ _ _ _ le_rfl (by simp) (by simp)] at h
    exact (Coherences.congr _ (image_empty _)).symm.trans h

include hf hg in
private theorem dgDifferential_snocCoh (i j : Fin (n + 2)) (S : Finset (Fin (n + 2))) (d : ℤ)
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    dgDifferential R d (snocCoh f g i j S d hij hS hd) =
      boundary R (snocCoh f g) i j S d hij hS hd := by
  cases j using Fin.lastCases with
  | last =>
    cases i using Fin.lastCases with
    | last =>
      obtain rfl : S = ∅ := by rwa [Ioo_self, subset_empty] at hS
      obtain rfl : d = 0 := by simpa using hd
      rw [snocCoh_last_last, boundary_empty, dgDifferential_dgId]
    | cast i =>
      obtain ⟨T, hT, rfl⟩ := subset_image_iff.1 (hS.trans_eq (Fin.finsetImage_castSucc_Ioi i).symm)
      have hd' : d + #T = 0 := (add_card_image_eq_zero_iff (Fin.castSucc_injective _)).1 hd
      rw [boundary_image_castSucc_last _ hT hd', snocCoh_comap,
        ← (snocCoh f g).lastColumn_apply hT hd', snocCoh_lastColumn, hg]
  | cast j =>
    obtain ⟨i, T, rfl, rfl, hij', hT⟩ := Fin.exists_image_castSucc_eq_of_subset_Ioo hij hS
    have hd' : d + #T = 0 := (add_card_image_eq_zero_iff (Fin.castSucc_injective _)).1 hd
    rw [← Coherences.comap_apply (snocCoh f g) Fin.strictMono_castSucc hij' hT hd',
      ← boundary_comap (snocCoh f g) Fin.strictMono_castSucc hij' hT hd', snocCoh_comap]
    exact hf i j T d hij' hT hd'

end snocCoh

/-- A simplex of dimension `n + 1` is determined by its restriction to the first `n + 1` vertices,
its last object and its coherences into the last vertex. -/
theorem Simplex.ext_castSucc_last {y y' : Simplex R C (n + 1)}
    (h : y.map Fin.castSuccOrderEmb.toOrderHom = y'.map Fin.castSuccOrderEmb.toOrderHom)
    (hlast : y.obj (Fin.last (n + 1)) = y'.obj (Fin.last (n + 1)))
    (hcoh : ∀ (i : Fin (n + 1)) S d hij hS hd,
      y.coh i.castSucc (Fin.last (n + 1)) S d hij hS hd ≍
        y'.coh i.castSucc (Fin.last (n + 1)) S d hij hS hd) : y = y' := by
  have hobj : y.obj = y'.obj := by
    funext i
    cases i using Fin.lastCases with
    | last => exact hlast
    | cast i => exact congrFun (congrArg Simplex.obj h) i
  refine Simplex.ext hobj fun i j S d hij hS hd ↦ ?_
  cases j using Fin.lastCases with
  | last =>
    cases i using Fin.lastCases with
    | last =>
      obtain rfl : S = ∅ := by rwa [Ioo_self, subset_empty] at hS
      obtain rfl : d = 0 := by simpa using hd
      rw [y.coh_self, y'.coh_self, hlast]
    | cast i => exact hcoh i S d hij hS hd
  | cast j =>
    obtain ⟨i, T, rfl, rfl, hij', hT⟩ := Fin.exists_image_castSucc_eq_of_subset_Ioo hij hS
    have hd' : d + #T = 0 := (add_card_image_eq_zero_iff (Fin.castSucc_injective _)).1 hd
    have key (z : Simplex R C (n + 1)) := z.map_coh_of_strictMono
      Fin.castSuccOrderEmb.toOrderHom Fin.strictMono_castSucc hij' hT hd' hS
    exact (heq_of_eq (key y).symm).trans ((congr_arg_heq
      (fun z : Simplex R C n ↦ z.coh i j T d hij' hT hd') h).trans (heq_of_eq (key y')))

/-! ### Cocones -/

/-- A cocone of a simplex `x` of the differential graded nerve with apex `Y`: for every vertex `i`
of `x` and every set `S` of later vertices, a morphism `x.obj i ⟶ Y` of cohomological degree `-#S`,
whose differential is given by the coherences on smaller sets and the coherences of `x`
(`TauCeti.DGNerve.coconeBoundary`). These are the coherences into the last vertex of a simplex of
dimension `n + 1` that restricts to `x` and has last object `Y` (`TauCeti.DGNerve.Cocone.equiv`). -/
@[ext]
structure Cocone (x : Simplex R C n) (Y : C) : Type v where
  /-- The coherences from the vertices of the simplex to the apex. -/
  coh : CoconeCoherences R x.obj Y
  /-- The differential of each coherence is given by the coherences on smaller sets. -/
  dgDifferential_coh (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ) (hS : S ⊆ Ioi i)
    (hd : d + #S = 0) :
    dgDifferential R d (coh i S d hS hd) = coconeBoundary x.coh coh i S d hS hd

namespace Cocone

variable {x : Simplex R C n} {Y : C}

/-- Transport of a cocone along equalities of simplices and of apices. -/
protected def cast {x' : Simplex R C n} {Y' : C} (c : Cocone x Y) (hx : x = x') (hY : Y = Y') :
    Cocone x' Y' :=
  hx ▸ hY ▸ c

/-- Transport along reflexivity does nothing. -/
@[simp]
theorem cast_rfl (c : Cocone x Y) : c.cast rfl rfl = c :=
  (rfl)

/-- The coherences of a transported cocone are those of the original one. -/
theorem cast_coh_heq {x' : Simplex R C n} {Y' : C} (c : Cocone x Y) (hx : x = x') (hY : Y = Y')
    {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ} (hS : S ⊆ Ioi i) (hd : d + #S = 0) :
    (c.cast hx hY).coh i S d hS hd ≍ c.coh i S d hS hd := by
  subst hx hY
  rfl

/-- Transporting a cocone twice is transporting it along the composite equalities. -/
@[simp]
theorem cast_cast {x' x'' : Simplex R C n} {Y' Y'' : C} (c : Cocone x Y) (hx : x = x')
    (hY : Y = Y') (hx' : x' = x'') (hY' : Y' = Y'') :
    (c.cast hx hY).cast hx' hY' = c.cast (hx.trans hx') (hY.trans hY') := by
  subst hx hY hx' hY'
  rfl

/-! ### The simplex of a cocone -/

/-- The simplex on a string of objects `X` assembled from the coherences `f` of a simplex on its
first `n + 1` objects and the coherences `g` of a cocone of that simplex with apex the last
object. -/
private noncomputable def snoc (X : Fin (n + 2) → C) (f : Coherences R (X ∘ Fin.castSucc))
    (g : CoconeCoherences R (X ∘ Fin.castSucc) (X (Fin.last (n + 1))))
    (hself : ∀ i, f i i ∅ 0 le_rfl (empty_subset _) (by simp) = dgId R (X i.castSucc))
    (hf : ∀ i j S d hij hS hd,
      dgDifferential R d (f i j S d hij hS hd) = boundary R f i j S d hij hS hd)
    (hg : ∀ i S d hS hd, dgDifferential R d (g i S d hS hd) = coconeBoundary f g i S d hS hd) :
    Simplex R C (n + 1) where
  obj := X
  coh := snocCoh f g
  coh_self := snocCoh_self f g hself
  dgDifferential_coh := dgDifferential_snocCoh f g hf hg

/-- The simplex of dimension `n + 1` of a cocone of an `n`-simplex `x` with apex `Y`: its
restriction to the first `n + 1` vertices is `x`, its last object is `Y`, and its coherences into
the last vertex are those of the cocone. -/
noncomputable def toSimplex (c : Cocone x Y) : Simplex R C (n + 1) :=
  let X : Fin (n + 2) → C := Fin.snoc (α := fun _ ↦ C) x.obj Y
  have hx : x.obj = X ∘ Fin.castSucc := (Fin.snoc_comp_castSucc (α := C)).symm
  let c' : Cocone (x.copy (X ∘ Fin.castSucc) hx) (X (Fin.last (n + 1))) :=
    c.cast (x.copy_eq _ hx).symm (Fin.snoc_last (α := fun _ ↦ C) Y x.obj).symm
  snoc X (x.copy _ hx).coh c'.coh (x.copy _ hx).coh_self (x.copy _ hx).dgDifferential_coh
    c'.dgDifferential_coh

/-- The coherences of the simplex of a cocone, on the string of objects `Fin.snoc x.obj Y`. -/
private theorem toSimplex_coh (c : Cocone x Y)
    (hx : x.obj = Fin.snoc (α := fun _ ↦ C) x.obj Y ∘ Fin.castSucc)
    (hY : Y = Fin.snoc (α := fun _ ↦ C) x.obj Y (Fin.last (n + 1))) :
    c.toSimplex.coh = snocCoh (X := Fin.snoc (α := fun _ ↦ C) x.obj Y) (x.copy _ hx).coh
      (c.cast (x.copy_eq _ hx).symm hY).coh :=
  rfl

/-- The last object of the simplex of a cocone is the apex. -/
@[simp]
theorem toSimplex_obj_last (c : Cocone x Y) : c.toSimplex.obj (Fin.last (n + 1)) = Y :=
  -- The objects of `c.toSimplex` are `Fin.snoc x.obj Y` by definition.
  Fin.snoc_last (α := fun _ ↦ C) Y x.obj

/-- The simplex of a cocone of `x` restricts to `x` on the first `n + 1` vertices. -/
@[simp]
theorem toSimplex_map_castSucc (c : Cocone x Y) :
    c.toSimplex.map Fin.castSuccOrderEmb.toOrderHom = x := by
  have hx : x.obj = Fin.snoc (α := fun _ ↦ C) x.obj Y ∘ Fin.castSucc :=
    (Fin.snoc_comp_castSucc (α := C)).symm
  refine Eq.trans ?_ (x.copy_eq _ hx)
  -- The objects of both sides are `Fin.snoc x.obj Y ∘ Fin.castSucc` by definition.
  refine Simplex.ext rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  refine (Simplex.map_coh_of_strictMono c.toSimplex Fin.castSuccOrderEmb.toOrderHom
    Fin.strictMono_castSucc hij hS hd (Fin.strictMono_castSucc.image_subset_Ioo hS)).trans ?_
  refine (Coherences.comap_apply c.toSimplex.coh Fin.strictMono_castSucc hij hS hd _ _ _).symm.trans
    ?_
  rw [c.toSimplex_coh hx (Fin.snoc_last (α := fun _ ↦ C) Y x.obj).symm]
  exact congrFun₂ (congrFun₂ (congrFun₂ (congrFun (snocCoh_comap _ _) i) j S) d hij) hS hd

/-- The face of the simplex of a cocone of `x` opposite to the last vertex is `x`. -/
@[simp]
theorem toSimplex_map_δ_last (c : Cocone x Y) :
    c.toSimplex.map (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom = x := by
  refine Eq.trans (congrArg c.toSimplex.map ?_) c.toSimplex_map_castSucc
  ext i : 2
  exact Fin.succAbove_last_apply i

/-- The objects of the simplex of a cocone of `x` at the vertices of `x` are those of `x`. -/
@[simp]
theorem toSimplex_obj_castSucc (c : Cocone x Y) (i : Fin (n + 1)) :
    c.toSimplex.obj i.castSucc = x.obj i :=
  congrFun (congrArg Simplex.obj c.toSimplex_map_castSucc) i

/-- The coherences of the simplex of a cocone into the last vertex are those of the cocone. -/
theorem toSimplex_coh_last_heq (c : Cocone x Y) {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ}
    (hS : S ⊆ Ioi i) (hd : d + #S = 0) (h₁ : i.castSucc ≤ Fin.last (n + 1))
    (h₂ : S.image Fin.castSucc ⊆ Ioo i.castSucc (Fin.last (n + 1)))
    (h₃ : d + #(S.image Fin.castSucc) = 0) :
    c.toSimplex.coh i.castSucc (Fin.last (n + 1)) (S.image Fin.castSucc) d h₁ h₂ h₃ ≍
      c.coh i S d hS hd := by
  have hx : x.obj = Fin.snoc (α := fun _ ↦ C) x.obj Y ∘ Fin.castSucc :=
    (Fin.snoc_comp_castSucc (α := C)).symm
  have hY : Y = Fin.snoc (α := fun _ ↦ C) x.obj Y (Fin.last (n + 1)) :=
    (Fin.snoc_last (α := fun _ ↦ C) Y x.obj).symm
  rw [c.toSimplex_coh hx hY]
  refine (heq_of_eq ?_).trans (c.cast_coh_heq (x.copy_eq _ hx).symm hY hS hd)
  exact ((snocCoh _ _).lastColumn_apply hS hd h₁ h₂ h₃).symm.trans
    (congrFun₂ (congrFun₂ (congrFun (snocCoh_lastColumn _ _) i) S d) hS hd)

/-- The coherences of the simplex of a cocone of `x` that do not end in the last vertex are those
of `x`. -/
theorem toSimplex_coh_castSucc_heq (c : Cocone x Y) {i j : Fin (n + 1)}
    {S : Finset (Fin (n + 1))} {d : ℤ} (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0)
    (h₁ : i.castSucc ≤ j.castSucc) (h₂ : S.image Fin.castSucc ⊆ Ioo i.castSucc j.castSucc)
    (h₃ : d + #(S.image Fin.castSucc) = 0) :
    c.toSimplex.coh i.castSucc j.castSucc (S.image Fin.castSucc) d h₁ h₂ h₃ ≍
      x.coh i j S d hij hS hd :=
  (heq_of_eq (Simplex.map_coh_of_strictMono c.toSimplex Fin.castSuccOrderEmb.toOrderHom
    Fin.strictMono_castSucc hij hS hd h₂).symm).trans
      (congr_arg_heq (fun y : Simplex R C n ↦ y.coh i j S d hij hS hd) c.toSimplex_map_castSucc)

/-- The simplex of a transported cocone is the simplex of the original one. -/
@[simp]
theorem toSimplex_cast {x' : Simplex R C n} {Y' : C} (c : Cocone x Y) (hx : x = x')
    (hY : Y = Y') : (c.cast hx hY).toSimplex = c.toSimplex := by
  subst hx hY
  rfl

/-! ### The cocone of a simplex -/

/-- The cocone formed by the coherences into the last vertex of a simplex `y` of dimension `n + 1`,
as a cocone of the restriction `x` of `y` to the first `n + 1` vertices with apex the last object
`Y` of `y`. -/
noncomputable def ofSimplex (y : Simplex R C (n + 1))
    (hx : y.map Fin.castSuccOrderEmb.toOrderHom = x) (hY : y.obj (Fin.last (n + 1)) = Y) :
    Cocone x Y :=
  Cocone.cast (x := y.map Fin.castSuccOrderEmb.toOrderHom)
    { coh := y.coh.lastColumn
      dgDifferential_coh := fun i S d hS hd ↦ by
        have hcoh : (y.map Fin.castSuccOrderEmb.toOrderHom).coh =
            y.coh.comap Fin.strictMono_castSucc := by
          funext i j S d hij hS hd
          exact (y.map_coh_of_strictMono Fin.castSuccOrderEmb.toOrderHom Fin.strictMono_castSucc
            hij hS hd (Fin.strictMono_castSucc.image_subset_Ioo hS)).trans
              (Coherences.comap_apply _ _ hij hS hd _ _ _).symm
        rw [hcoh]
        exact (y.dgDifferential_coh _ _ _ d _ _ _).trans
          (boundary_image_castSucc_last y.coh hS hd _ _ _) } hx hY

/-- The coherences of the cocone of a simplex are the coherences of the simplex into its last
vertex. -/
theorem ofSimplex_coh_heq (y : Simplex R C (n + 1))
    (hx : y.map Fin.castSuccOrderEmb.toOrderHom = x) (hY : y.obj (Fin.last (n + 1)) = Y)
    {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ} (hS : S ⊆ Ioi i) (hd : d + #S = 0)
    (h₁ : i.castSucc ≤ Fin.last (n + 1))
    (h₂ : S.image Fin.castSucc ⊆ Ioo i.castSucc (Fin.last (n + 1)))
    (h₃ : d + #(S.image Fin.castSucc) = 0) :
    (ofSimplex y hx hY).coh i S d hS hd ≍
      y.coh i.castSucc (Fin.last (n + 1)) (S.image Fin.castSucc) d h₁ h₂ h₃ :=
  (cast_coh_heq _ hx hY hS hd).trans (heq_of_eq (y.coh.lastColumn_apply hS hd h₁ h₂ h₃))

/-- A coherence of the cocone of a simplex vanishes if the corresponding coherence of the simplex
does. -/
private theorem ofSimplex_coh_eq_zero (y : Simplex R C (n + 1))
    (hx : y.map Fin.castSuccOrderEmb.toOrderHom = x) (hY : y.obj (Fin.last (n + 1)) = Y)
    {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ} (hS : S ⊆ Ioi i) (hd : d + #S = 0)
    {h₁ : i.castSucc ≤ Fin.last (n + 1)}
    {h₂ : S.image Fin.castSucc ⊆ Ioo i.castSucc (Fin.last (n + 1))}
    {h₃ : d + #(S.image Fin.castSucc) = 0}
    (h : y.coh i.castSucc (Fin.last (n + 1)) (S.image Fin.castSucc) d h₁ h₂ h₃ = 0) :
    (ofSimplex y hx hY).coh i S d hS hd = 0 := by
  subst hx hY
  exact (y.coh.lastColumn_apply hS hd h₁ h₂ h₃).trans h

/-- The cocone of the simplex of a cocone is the original one. -/
@[simp]
theorem ofSimplex_toSimplex (c : Cocone x Y) :
    ofSimplex c.toSimplex c.toSimplex_map_castSucc c.toSimplex_obj_last = c := by
  ext i S d hS hd
  exact eq_of_heq ((ofSimplex_coh_heq _ _ _ hS hd (Fin.le_last _)
    (Fin.image_castSucc_subset_Ioo_last_iff.2 hS)
    ((add_card_image_eq_zero_iff (Fin.castSucc_injective _)).2 hd)).trans
      (c.toSimplex_coh_last_heq hS hd _ _ _))

/-- The simplex of the cocone of a simplex is the original one. -/
@[simp]
theorem toSimplex_ofSimplex (y : Simplex R C (n + 1))
    (hx : y.map Fin.castSuccOrderEmb.toOrderHom = x) (hY : y.obj (Fin.last (n + 1)) = Y) :
    (ofSimplex y hx hY).toSimplex = y := by
  refine Simplex.ext_castSucc_last (by rw [toSimplex_map_castSucc, hx])
    (by rw [toSimplex_obj_last, hY]) fun i S d hij hS hd ↦ ?_
  obtain ⟨T, hT, rfl⟩ := subset_image_iff.1 (hS.trans_eq (Fin.finsetImage_castSucc_Ioi i).symm)
  have hd' : d + #T = 0 := (add_card_image_eq_zero_iff (Fin.castSucc_injective _)).1 hd
  exact (toSimplex_coh_last_heq _ hT hd' _ _ _).trans (ofSimplex_coh_heq y hx hY hT hd' _ _ _)

variable (x Y) in
/-- The cocones of an `n`-simplex `x` with apex `Y` are the simplices of dimension `n + 1` whose
restriction to the first `n + 1` vertices is `x` and whose last object is `Y`. -/
noncomputable def equiv : Cocone x Y ≃ {y : Simplex R C (n + 1) //
    y.map Fin.castSuccOrderEmb.toOrderHom = x ∧ y.obj (Fin.last (n + 1)) = Y} where
  toFun c := ⟨c.toSimplex, c.toSimplex_map_castSucc, c.toSimplex_obj_last⟩
  invFun y := ofSimplex y.val y.property.1 y.property.2
  left_inv := ofSimplex_toSimplex
  right_inv y := Subtype.ext (toSimplex_ofSimplex y.val y.property.1 y.property.2)

@[simp]
theorem equiv_apply_coe (c : Cocone x Y) : (equiv x Y c).val = c.toSimplex :=
  (rfl)

@[simp]
theorem equiv_symm_apply (y : {y : Simplex R C (n + 1) //
    y.map Fin.castSuccOrderEmb.toOrderHom = x ∧ y.obj (Fin.last (n + 1)) = Y}) :
    (equiv x Y).symm y = ofSimplex y.val y.property.1 y.property.2 :=
  (rfl)

/-- A cocone is determined by its simplex. -/
theorem toSimplex_injective : Function.Injective (toSimplex : Cocone x Y → Simplex R C (n + 1)) :=
  Subtype.val_injective.comp (equiv x Y).injective

/-! ### The legs of a cocone -/

/-- The leg of a cocone at a vertex `i`: the coherence from `i` to the apex indexed by the empty
set, a closed morphism of degree zero. -/
def leg (c : Cocone x Y) (i : Fin (n + 1)) : dgCycles R (x.obj i) Y :=
  ⟨c.coh i ∅ 0 (empty_subset _) (by simp), by
    rw [mem_dgCycles, c.dgDifferential_coh, coconeBoundary_empty]⟩

/-- The leg of a cocone at `i` is its coherence from `i` indexed by the empty set. -/
theorem leg_val (c : Cocone x Y) (i : Fin (n + 1)) :
    (c.leg i).val = c.coh i ∅ 0 (empty_subset _) (by simp) :=
  (rfl)

/-- The last leg of a cocone: the closed morphism of degree zero from the last object of the
simplex to the apex. -/
abbrev lastLeg (c : Cocone x Y) : dgCycles R (x.obj (Fin.last n)) Y :=
  c.leg (Fin.last n)

/-! ### Restriction along a monotone map -/

/-- The extension `SimplexCategory.joinVertex.map α` of a monotone map by the last vertex, as a
monotone map between the literal vertex sets `Fin (m + 2)` and `Fin (n + 2)`. -/
private def extendLast (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 1 + 1) →o Fin (n + 1 + 1) :=
  (SimplexCategory.joinVertex.map (SimplexCategory.Hom.mk α : ⦋m⦌ ⟶ ⦋n⦌)).toOrderHom

private theorem extendLast_castSucc (α : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    extendLast α i.castSucc = (α i).castSucc :=
  SimplexCategory.joinVertex_map_castSucc (SimplexCategory.Hom.mk α : ⦋m⦌ ⟶ ⦋n⦌) i

private theorem extendLast_last (α : Fin (m + 1) →o Fin (n + 1)) :
    extendLast α (Fin.last (m + 1)) = Fin.last (n + 1) :=
  SimplexCategory.joinVertex_map_last (SimplexCategory.Hom.mk α : ⦋m⦌ ⟶ ⦋n⦌)

private theorem extendLast_comp_castSucc (α : Fin (m + 1) →o Fin (n + 1)) :
    (extendLast α).comp Fin.castSuccOrderEmb.toOrderHom =
      Fin.castSuccOrderEmb.toOrderHom.comp α :=
  OrderHom.ext _ _ (funext fun i ↦ extendLast_castSucc α i)

/-- The restriction of a cocone of `x` along a monotone map `α : [m] → [n]`: the cocone of the
pullback of `x` along `α` whose simplex is the pullback of the simplex of the cocone along the
extension `SimplexCategory.joinVertex.map α : [m + 1] → [n + 1]` of `α` by the last vertex. -/
noncomputable def map (c : Cocone x Y) (α : Fin (m + 1) →o Fin (n + 1)) : Cocone (x.map α) Y :=
  ofSimplex (c.toSimplex.map (extendLast α))
    (by rw [Simplex.map_map, extendLast_comp_castSucc, ← Simplex.map_map, toSimplex_map_castSucc])
    ((congrArg c.toSimplex.obj (extendLast_last α)).trans c.toSimplex_obj_last)

/-- The simplex of a restricted cocone is the restriction of its simplex along the extension of the
monotone map by the last vertex. -/
@[simp]
theorem toSimplex_map (c : Cocone x Y) (α : Fin (m + 1) →o Fin (n + 1)) :
    (c.map α).toSimplex = c.toSimplex.map
      (SimplexCategory.joinVertex.map (SimplexCategory.Hom.mk α : ⦋m⦌ ⟶ ⦋n⦌)).toOrderHom :=
  toSimplex_ofSimplex _ _ _

/-- Restriction of a cocone along the identity does nothing. -/
@[simp]
theorem map_id (c : Cocone x Y) : c.map OrderHom.id = c.cast x.map_id.symm rfl := by
  apply toSimplex_injective
  rw [toSimplex_map, toSimplex_cast]
  exact (congrArg (fun f : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ ↦ c.toSimplex.map f.toOrderHom)
    (SimplexCategory.joinVertex.map_id ⦋n⦌)).trans c.toSimplex.map_id

/-- Restricting a cocone along `α` and then along `β` is restricting it along `α ∘ β`. -/
@[simp]
theorem map_map {k : ℕ} (c : Cocone x Y) (α : Fin (m + 1) →o Fin (n + 1))
    (β : Fin (k + 1) →o Fin (m + 1)) :
    (c.map α).map β = (c.map (α.comp β)).cast (x.map_map α β).symm rfl := by
  apply toSimplex_injective
  rw [toSimplex_cast]
  refine (toSimplex_map _ β).trans ((congrArg (Simplex.map · (extendLast β))
    (c.toSimplex_map α)).trans ((Simplex.map_map _ (extendLast α) (extendLast β)).trans ?_))
  exact ((c.toSimplex_map _).trans (congrArg (fun f : ⦋k + 1⦌ ⟶ ⦋n + 1⦌ ↦
    c.toSimplex.map f.toOrderHom) (SimplexCategory.joinVertex.map_comp
      (SimplexCategory.Hom.mk β : ⦋k⦌ ⟶ ⦋m⦌) (SimplexCategory.Hom.mk α : ⦋m⦌ ⟶ ⦋n⦌)))).symm

/-- Restricting a transported cocone is transporting the restricted cocone. -/
@[simp]
theorem map_cast {x' : Simplex R C n} {Y' : C} (c : Cocone x Y) (hx : x = x') (hY : Y = Y')
    (α : Fin (m + 1) →o Fin (n + 1)) :
    (c.cast hx hY).map α = (c.map α).cast (congrArg (Simplex.map · α) hx) hY := by
  subst hx hY
  rfl

private theorem image_extendLast (α : Fin (m + 1) →o Fin (n + 1)) (S : Finset (Fin (m + 1))) :
    (S.image Fin.castSucc).image (extendLast α) = (S.image α).image Fin.castSucc := by
  rw [image_image, image_image]
  exact image_congr fun i _ ↦ extendLast_castSucc α i

/-- The condition under which the pullback along the extension of `α` by the last vertex keeps a
coherence into the last vertex. -/
private theorem extendLast_condition_iff (α : Fin (m + 1) →o Fin (n + 1)) {i : Fin (m + 1)}
    {S : Finset (Fin (m + 1))} :
    (#((S.image Fin.castSucc).image (extendLast α)) = #(S.image Fin.castSucc) ∧
      (S.image Fin.castSucc).image (extendLast α) ⊆
        Ioo (extendLast α i.castSucc) (extendLast α (Fin.last (m + 1)))) ↔
      #(S.image α) = #S ∧ S.image α ⊆ Ioi (α i) := by
  have hinj := Fin.castSucc_injective
  rw [image_extendLast, card_image_of_injective _ (hinj _), card_image_of_injective _ (hinj _),
    extendLast_castSucc, extendLast_last, Fin.image_castSucc_subset_Ioo_last_iff]

/-- Where `α` is injective on `S` with image after `α i`, the coherence of the restricted cocone
from `i` indexed by `S` is the coherence of the images. -/
theorem map_coh_eq_coh (c : Cocone x Y) (α : Fin (m + 1) →o Fin (n + 1)) {i : Fin (m + 1)}
    {S : Finset (Fin (m + 1))} {d : ℤ} {hS : S ⊆ Ioi i} {hd : d + #S = 0}
    (h : #(S.image α) = #S ∧ S.image α ⊆ Ioi (α i)) :
    (c.map α).coh i S d hS hd = c.coh (α i) (S.image α) d h.2 (by rw [h.1]; exact hd) := by
  have hd' : d + #(S.image α) = 0 := by rw [h.1]; exact hd
  refine eq_of_heq ((ofSimplex_coh_heq _ _ _ hS hd (Fin.le_last _)
    (Fin.image_castSucc_subset_Ioo_last_iff.2 hS)
    ((add_card_image_eq_zero_iff (Fin.castSucc_injective _)).2 hd)).trans ?_)
  rw [Simplex.map_coh, Simplex.mapCoh_eq_coh _ _ ((extendLast_condition_iff α).2 h)]
  exact (c.toSimplex.coh_heq (extendLast_castSucc α i) (extendLast_last α)
    (image_extendLast α S) (h₁' := Fin.le_last _)
    (h₂' := Fin.image_castSucc_subset_Ioo_last_iff.2 h.2)
    (h₃' := (add_card_image_eq_zero_iff (Fin.castSucc_injective _)).2 hd')).trans
      (c.toSimplex_coh_last_heq h.2 hd' _ _ _)

/-- Where `α` is not injective on `S`, or its image is not after `α i`, the coherence of the
restricted cocone from `i` indexed by `S` is zero. -/
theorem map_coh_eq_zero (c : Cocone x Y) (α : Fin (m + 1) →o Fin (n + 1)) {i : Fin (m + 1)}
    {S : Finset (Fin (m + 1))} {d : ℤ} {hS : S ⊆ Ioi i} {hd : d + #S = 0}
    (h : ¬ (#(S.image α) = #S ∧ S.image α ⊆ Ioi (α i))) :
    (c.map α).coh i S d hS hd = 0 := by
  refine ofSimplex_coh_eq_zero _ _ _ hS hd (h₁ := Fin.le_last _)
    (h₂ := Fin.image_castSucc_subset_Ioo_last_iff.2 hS)
    (h₃ := (add_card_image_eq_zero_iff (Fin.castSucc_injective _)).2 hd) ?_
  rw [Simplex.map_coh]
  exact Simplex.mapCoh_eq_zero _ _ (mt (extendLast_condition_iff α).1 h)

/-- The leg of a restricted cocone at `i` is the leg of the cocone at `α i`. In particular its last
leg is the leg of the cocone at the image of the last vertex. -/
@[simp]
theorem leg_map (c : Cocone x Y) (α : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    (c.map α).leg i = c.leg (α i) := by
  refine Subtype.ext ?_
  rw [leg_val, c.map_coh_eq_coh α (by simp)]
  exact CoconeCoherences.congr _ (image_empty _)

/-- If `α` preserves the last vertex, the last leg of the restriction of a cocone along `α` is the
last leg of the cocone. -/
theorem lastLeg_map_heq (c : Cocone x Y) (α : Fin (m + 1) →o Fin (n + 1))
    (h : α (Fin.last m) = Fin.last n) : (c.map α).lastLeg ≍ c.lastLeg :=
  (heq_of_eq (c.leg_map α _)).trans (congr_arg_heq c.leg h)

/-! ### Strict cocones -/

/-- The strict cocone of a string `F` of composable closed morphisms of degree zero and a further
closed morphism `g` of degree zero from its last object to `Z`: the cocone of the simplex of `F`
whose simplex is that of the string `F` followed by `g`. -/
noncomputable def ofComposableArrows
    (F : ComposableArrows (ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C) n)
    {Z : ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C} (g : F.right ⟶ Z) :
    Cocone (Simplex.ofComposableArrows F)
      (ForgetEnrichment.to (CochainComplex (ModuleCat.{v} R) ℤ) Z) :=
  ofSimplex (Simplex.ofComposableArrows (F.postcomp g))
    ((Simplex.map_ofComposableArrows _ _).trans
      (congrArg Simplex.ofComposableArrows (F.postcomp_δlast g)))
    (congrArg (ForgetEnrichment.to _) (F.postcomp_obj_last g))

section ofComposableArrows

variable (F : ComposableArrows (ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C) n)
  {Z : ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C} (g : F.right ⟶ Z)

/-- The simplex of a strict cocone is the simplex of the string followed by the morphism to the
apex. -/
@[simp]
theorem toSimplex_ofComposableArrows :
    (ofComposableArrows F g).toSimplex = Simplex.ofComposableArrows (F.postcomp g) :=
  toSimplex_ofSimplex _ _ _

/-- The coherence of a strict cocone from `i` indexed by the empty set is the composite of the
morphism of the string from `i` to the last object with the morphism to the apex. -/
@[simp]
theorem ofComposableArrows_coh_empty (i : Fin (n + 1)) :
    (ofComposableArrows F g).coh i ∅ 0 (empty_subset _) (by simp) =
      dgClosedHom R (F.map (homOfLE (Fin.le_last i)) ≫ g) := by
  refine eq_of_heq ((ofSimplex_coh_heq _ _ _ (empty_subset _) (by simp) (Fin.le_last _)
    (by simp) (by simp)).trans ?_)
  refine (Simplex.coh_heq _ rfl rfl (image_empty _) (h₁' := Fin.le_last _)
    (h₂' := empty_subset _) (h₃' := by simp)).trans ?_
  rw [Simplex.ofComposableArrows_coh_empty]
  have key := F.totalArrow_postcomp_castSucc_last g i
  rw [ComposableArrows.totalArrow_def] at key
  exact congr_arg_heq (fun a : Quiver.Total _ ↦ dgClosedHom R a.hom) key

/-- The coherences of a strict cocone indexed by nonempty sets vanish. -/
@[simp]
theorem ofComposableArrows_coh_of_ne_empty {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ}
    {hS : S ⊆ Ioi i} {hd : d + #S = 0} (h : S ≠ ∅) :
    (ofComposableArrows F g).coh i S d hS hd = 0 :=
  ofSimplex_coh_eq_zero _ _ _ hS hd (h₁ := Fin.le_last _)
    (h₂ := Fin.image_castSucc_subset_Ioo_last_iff.2 hS)
    (h₃ := (add_card_image_eq_zero_iff (Fin.castSucc_injective _)).2 hd)
    (Simplex.ofComposableArrows_coh_of_ne_empty _ (by rwa [Ne, image_eq_empty]))

/-- The leg of a strict cocone at `i` is the composite of the morphism of the string from `i` to
the last object with the morphism to the apex. -/
@[simp]
theorem leg_ofComposableArrows_val (i : Fin (n + 1)) :
    ((ofComposableArrows F g).leg i).val =
      dgClosedHom R (F.map (homOfLE (Fin.le_last i)) ≫ g) :=
  ofComposableArrows_coh_empty F g i

/-- The last leg of a strict cocone is the morphism to the apex. -/
theorem lastLeg_ofComposableArrows_val :
    (ofComposableArrows F g).lastLeg.val = dgClosedHom R g := by
  refine (leg_ofComposableArrows_val F g (Fin.last n)).trans (congrArg _ ?_)
  exact (congrArg (· ≫ g) (F.map_id (Fin.last n))).trans (Category.id_comp g)

/-- Reindexing the string `F` followed by `g` along the extension of `α` by the last vertex gives
the reindexed string followed by the composite of `g` with the morphism from its last object to
that of `F`. -/
private theorem postcomp_extendLast (α : Fin (m + 1) →o Fin (n + 1)) :
    (extendLast α).monotone.functor ⋙ F.postcomp g =
      ComposableArrows.postcomp (α.monotone.functor ⋙ F)
        (F.map (homOfLE (Fin.le_last (α (Fin.last m)))) ≫ g) := by
  have hcongr {a a' b b' : Fin (n + 2)} (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
      (F.postcomp g).totalArrow a b h = (F.postcomp g).totalArrow a' b' h' := by
    subst ha hb
    rfl
  refine ComposableArrows.ext_of_totalArrow fun i j hij ↦ ?_
  refine (ComposableArrows.totalArrow_whiskerLeft (F.postcomp g) _ i j hij).trans ?_
  cases j using Fin.lastCases with
  | last =>
    cases i using Fin.lastCases with
    | last =>
      refine (hcongr (extendLast_last α) (extendLast_last α) _ le_rfl).trans ?_
      rw [ComposableArrows.totalArrow_self, ComposableArrows.totalArrow_self,
        ComposableArrows.postcomp_obj_last, ComposableArrows.postcomp_obj_last]
    | cast i =>
      refine (hcongr (extendLast_castSucc α i) (extendLast_last α) _ (Fin.le_last _)).trans ?_
      rw [ComposableArrows.totalArrow_postcomp_castSucc_last,
        ComposableArrows.totalArrow_postcomp_castSucc_last, Functor.comp_map, ← Category.assoc,
        ← F.map_comp]
      -- Both sides are now the morphism of `F` from `α i` to the last object followed by `g`, since
      -- morphisms of the preorder `Fin (n + 1)` are unique.
      rfl
  | cast j =>
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_lt (Fin.castSucc_lt_last j)).ne
    have hij' := Fin.castSucc_le_castSucc_iff.1 hij
    refine (hcongr (extendLast_castSucc α i) (extendLast_castSucc α j) _
      (Fin.castSucc_le_castSucc_iff.2 (α.monotone hij'))).trans ?_
    rw [ComposableArrows.totalArrow_postcomp_castSucc F g _ _ (α.monotone hij'),
      ComposableArrows.totalArrow_postcomp_castSucc _ _ _ _ hij']
    exact (ComposableArrows.totalArrow_whiskerLeft F α.monotone.functor i j hij').symm

/-- The restriction along `α` of the strict cocone of a string `F` and a morphism `g` to the apex
is the strict cocone of the restricted string and the composite of `g` with the morphism of `F` from
the image under `α` of the last vertex to the last object. -/
theorem map_ofComposableArrows (α : Fin (m + 1) →o Fin (n + 1)) :
    (ofComposableArrows F g).map α =
      (ofComposableArrows (α.monotone.functor ⋙ F)
        (F.map (homOfLE (Fin.le_last (α (Fin.last m)))) ≫ g)).cast
          (Simplex.map_ofComposableArrows F α).symm rfl := by
  apply toSimplex_injective
  rw [toSimplex_cast, toSimplex_ofComposableArrows]
  refine (toSimplex_map _ α).trans ((congrArg (Simplex.map · (extendLast α))
    (toSimplex_ofComposableArrows F g)).trans
      ((Simplex.map_ofComposableArrows _ (extendLast α)).trans
        (congrArg Simplex.ofComposableArrows (postcomp_extendLast F g α))))

end ofComposableArrows

end Cocone

end DGNerve

end TauCeti
