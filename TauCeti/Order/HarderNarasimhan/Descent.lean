/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.HarderNarasimhan.Basic
public import TauCeti.Order.Hom.Lattice
import TauCeti.Order.LTSeries

/-!
# Descent of Harder–Narasimhan series along an injective lattice homomorphism

Let `D` be a rank and degree on a lattice `M` and let `φ : L → M` be an injective lattice
homomorphism. Then `D` restricts to a rank and degree on `L`. This file compares semistable
intervals, maximal destabilizing elements and Harder–Narasimhan series of `L` and `M`, and gives the
order-theoretic step of Galois descent: a Harder–Narasimhan series of `M` whose ends are fixed by
automorphisms preserving rank and degree is fixed termwise, so it comes from `L` when the fixed
points of the automorphisms lie in the image of `φ`.

In the intended application `L` is the lattice of subspaces over a field `K`, `M` the lattice of
subspaces over a Galois extension, and `φ` is base change. For example, the lines of `ℚ(i)²` spanned
by `(1, i)` and `(1, -i)` are exchanged by complex conjugation, so if rank and degree are invariant
under conjugation and the ends are fixed, neither line is a term of a Harder–Narasimhan series.

## Main definitions

* `TauCeti.RankDegree.comap`: the rank and degree on `L` given by the rank and degree of the image
  under an injective lattice homomorphism `φ`. By `TauCeti.RankDegree.comap_id` and
  `TauCeti.RankDegree.comap_comp`, it is compatible with the identity and with composition.

## Main results

* `TauCeti.RankDegree.semistable_comap_iff`, `TauCeti.RankDegree.isMaxDestabilizing_comap_iff`: if
  the image of `φ` contains `(φ a, φ b]`, then semistability of `[a, b]` and being its maximal
  destabilizing element can be tested in `M`.
* `TauCeti.RankDegree.isHNSeries_comap_iff`: if the image of `φ` contains the interval between the
  images of the ends of `p`, then `p` is a Harder–Narasimhan series exactly when its image is.
* `TauCeti.RankDegree.IsHNSeries.orderIso_apply_eq`: an order automorphism that preserves rank and
  degree and fixes the ends of a Harder–Narasimhan series fixes each of its terms.
* `TauCeti.RankDegree.IsHNSeries.exists_map_eq`: a Harder–Narasimhan series of `M` with all terms in
  the image of `φ` is the image of a Harder–Narasimhan series of `L`.
* `TauCeti.RankDegree.IsHNSeries.exists_map_eq_of_forall_orderIso_apply_eq`: the descent statement.
  If a family of automorphisms preserves rank and degree, fixes the ends of a Harder–Narasimhan
  series of `M`, and fixes only elements in the image of `φ`, then the series comes from `L`.
* `TauCeti.RankDegree.IsHNSeries.isHNSeries_comap_iff_map_eq`: for a Harder–Narasimhan series `q`
  of `M` with all terms in the image of `φ`, a series `p` of `L` whose ends map to the ends of `q`
  is a Harder–Narasimhan series exactly when its image is `q`.

## References

* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres (d'après
  D. Masser et G. Wüstholz)*, Séminaire Bourbaki 795, Astérisque 237 (1996), 115–161,
  Prop. A.2, pp. 148–149: the source of the descent statement.
* G. Harder, M. S. Narasimhan, *On the cohomology groups of moduli spaces of vector bundles on
  curves*, Math. Ann. 212 (1975), 215–248.
* Y. André, *Slope filtrations*, Confluentes Math. 1 (2009), §1.
-/

public section

namespace TauCeti

namespace RankDegree

variable {L M 𝕜 : Type*} [Lattice L] [Lattice M]

section Comap

variable [Neg 𝕜] [Add 𝕜] [LE 𝕜]

/-- The rank and degree on `L` obtained from one on `M` along an injective lattice homomorphism. -/
def comap (D : RankDegree M 𝕜) (φ : LatticeHom L M) (hφ : Function.Injective φ) :
    RankDegree L 𝕜 where
  -- `rank` and `degree` are composites with `φ`, the form that the `comp` lemmas below prove.
  rank x := D.rank (φ x)
  degree x := D.degree (φ x)
  rank_strictMono := D.rank_strictMono.comp ((OrderHomClass.mono φ).strictMono_of_injective hφ)
  rank_sup_add_rank_inf a b := by
    rw [map_sup, map_inf]
    exact D.rank_sup_add_rank_inf _ _
  isSubmodular_neg_degree := D.isSubmodular_neg_degree.comp_latticeHom φ

variable (D : RankDegree M 𝕜) (φ : LatticeHom L M) (hφ : Function.Injective φ)

/-- The restricted rank of `x` is the rank of `φ x`. -/
@[simp]
theorem rank_comap (x : L) : (D.comap φ hφ).rank x = D.rank (φ x) :=
  (rfl)

/-- The restricted degree of `x` is the degree of `φ x`. -/
@[simp]
theorem degree_comap (x : L) : (D.comap φ hφ).degree x = D.degree (φ x) :=
  (rfl)

/-- Restricting along the identity changes nothing. -/
@[simp]
theorem comap_id (D : RankDegree M 𝕜) :
    D.comap (LatticeHom.id M) (by rw [LatticeHom.coe_id]; exact Function.injective_id) = D :=
  RankDegree.ext (funext fun x ↦ by simp) (funext fun x ↦ by simp)

/-- Restricting along a composite is restricting twice. -/
theorem comap_comp {N : Type*} [Lattice N] (D : RankDegree M 𝕜) (ψ : LatticeHom L M)
    (hψ : Function.Injective ψ) (φ : LatticeHom N L) (hφ : Function.Injective φ) :
    D.comap (ψ.comp φ) (by rw [LatticeHom.coe_comp]; exact hψ.comp hφ) =
      (D.comap ψ hψ).comap φ hφ :=
  RankDegree.ext (funext fun x ↦ by simp) (funext fun x ↦ by simp)

/-- An order automorphism leaves the rank and degree unchanged under restriction exactly when it
preserves the rank and the degree of each element. -/
theorem comap_orderIso_eq_self_iff (e : M ≃o M) :
    D.comap e.toLatticeHom
        (by rw [OrderIso.coe_toLatticeHom]; exact e.injective) = D ↔
      (∀ x, D.rank (e x) = D.rank x) ∧ ∀ x, D.degree (e x) = D.degree x := by
  simp only [RankDegree.ext_iff, funext_iff, rank_comap, degree_comap, OrderIso.coe_toLatticeHom]

end Comap

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {D : RankDegree M 𝕜} {φ : LatticeHom L M} {a b c : L}

omit [IsStrictOrderedRing 𝕜] in
/-- The restricted slope of `[a, b]` is the slope of `[φ a, φ b]`. -/
@[simp]
theorem slope_comap (D : RankDegree M 𝕜) (φ : LatticeHom L M) (hφ : Function.Injective φ)
    (a b : L) : (D.comap φ hφ).slope a b = D.slope (φ a) (φ b) := by
  simp [slope_def]

/-! ### Semistability and maximal destabilizing elements -/

omit [IsStrictOrderedRing 𝕜] in
/-- An interval whose image is semistable is semistable for the restricted rank and degree. -/
theorem Semistable.comap (h : D.Semistable (φ a) (φ b)) (hφ : Function.Injective φ) :
    (D.comap φ hφ).Semistable a b := by
  refine (semistable_iff _).2 fun c hac hcb ↦ ?_
  simpa using (semistable_iff _).1 h (φ c) ((OrderHomClass.mono φ).strictMono_of_injective hφ hac)
    (OrderHomClass.mono φ hcb)

omit [IsStrictOrderedRing 𝕜] in
/-- If the image of `φ` contains `(φ a, φ b]`, then semistability of `[a, b]` can be tested
in `M`. -/
theorem semistable_comap_iff (hφ : Function.Injective φ)
    (h : Set.Ioc (φ a) (φ b) ⊆ Set.range φ) :
    (D.comap φ hφ).Semistable a b ↔ D.Semistable (φ a) (φ b) := by
  refine ⟨fun hs ↦ (semistable_iff _).2 fun y hay hyb ↦ ?_, fun hs ↦ hs.comap hφ⟩
  obtain ⟨x, rfl⟩ := h ⟨hay, hyb⟩
  simpa using (semistable_iff _).1 hs x ((LatticeHom.apply_lt_apply_iff_of_injective hφ).1 hay)
    ((LatticeHom.apply_le_apply_iff_of_injective hφ).1 hyb)

omit [IsStrictOrderedRing 𝕜] in
/-- A maximal destabilizing element of the image of an interval, coming from `c : L`, makes `c`
a maximal destabilizing element for the restricted rank and degree. -/
theorem IsMaxDestabilizing.comap (h : D.IsMaxDestabilizing (φ a) (φ b) (φ c))
    (hφ : Function.Injective φ) : (D.comap φ hφ).IsMaxDestabilizing a b c := by
  have hle {x y : L} : φ x ≤ φ y ↔ x ≤ y := LatticeHom.apply_le_apply_iff_of_injective hφ
  have hlt {x y : L} : φ x < φ y ↔ x < y := LatticeHom.apply_lt_apply_iff_of_injective hφ
  refine ⟨hlt.1 h.left_lt, hle.1 h.le_right, fun x hax hxb ↦ ?_,
    fun x hax hxb hx ↦ hle.1 ?_⟩
  · simpa using h.slope_le (φ x) (hlt.2 hax) (hle.2 hxb)
  · exact h.le_of_slope_eq (φ x) (hlt.2 hax) (hle.2 hxb) (by simpa using hx)

omit [IsStrictOrderedRing 𝕜] in
/-- If the image of `φ` contains `(φ a, φ b]`, then the maximal destabilizing element of `[a, b]`
can be tested in `M`. -/
theorem isMaxDestabilizing_comap_iff (hφ : Function.Injective φ)
    (h : Set.Ioc (φ a) (φ b) ⊆ Set.range φ) :
    (D.comap φ hφ).IsMaxDestabilizing a b c ↔ D.IsMaxDestabilizing (φ a) (φ b) (φ c) := by
  have hle {x y : L} : φ x ≤ φ y ↔ x ≤ y := LatticeHom.apply_le_apply_iff_of_injective hφ
  have hlt {x y : L} : φ x < φ y ↔ x < y := LatticeHom.apply_lt_apply_iff_of_injective hφ
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.comap hφ⟩
  refine ⟨hlt.2 hc.left_lt, hle.2 hc.le_right, fun y hay hyb ↦ ?_, fun y hay hyb hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := h ⟨hay, hyb⟩
    simpa using hc.slope_le x (hlt.1 hay) (hle.1 hyb)
  · obtain ⟨x, rfl⟩ := h ⟨hay, hyb⟩
    exact hle.2 <| hc.le_of_slope_eq x (hlt.1 hay) (hle.1 hyb) (by simpa using hy)

omit [IsStrictOrderedRing 𝕜] in
/-- An order automorphism that preserves rank and degree and fixes `a` and `b` fixes the maximal
destabilizing element of `[a, b]`. -/
theorem IsMaxDestabilizing.orderIso_apply_eq {a b c : M} (hc : D.IsMaxDestabilizing a b c)
    (e : M ≃o M)
    (he : D.comap e.toLatticeHom (by rw [OrderIso.coe_toLatticeHom]; exact e.injective) = D)
    (ha : e a = a) (hb : e b = b) :
    e c = c := by
  have hinj : Function.Injective e.toLatticeHom := by
    rw [OrderIso.coe_toLatticeHom]; exact e.injective
  have h : (D.comap e.toLatticeHom hinj).IsMaxDestabilizing a b c := by rwa [he]
  rw [isMaxDestabilizing_comap_iff (φ := e.toLatticeHom) hinj
    fun y _ ↦ by simp] at h
  simp only [OrderIso.coe_toLatticeHom] at h
  rw [ha, hb] at h
  exact h.unique hc

/-! ### Harder–Narasimhan series -/

omit [IsStrictOrderedRing 𝕜] in
/-- A series whose image is a Harder–Narasimhan series is one for the restricted rank and
degree. -/
theorem IsHNSeries.comap {p : LTSeries L} {hφ : Function.Injective φ}
    (hp : D.IsHNSeries (p.map φ ((OrderHomClass.mono φ).strictMono_of_injective hφ))) :
    (D.comap φ hφ).IsHNSeries p := by
  have hm : StrictMono φ := (OrderHomClass.mono φ).strictMono_of_injective hφ
  -- Mathlib's `LTSeries.map_toFun`, restated on the coercion that `simp` sees in the goals.
  have hval : ∀ k : Fin ((p.map φ hm).length + 1), p.map φ hm k = φ (p k) :=
    fun k ↦ LTSeries.map_toFun p φ hm k
  -- `(p.map f hf).length` is `p.length` by definition, so `p` and its image share their indices.
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hs := hp.semistable i
    simp only [hval] at hs
    exact hs.comap hφ
  · simp only [slope_comap]
    have hslope := hp.strictAnti_slope hij
    simp only [hval] at hslope
    exact hslope

omit [IsStrictOrderedRing 𝕜] in
/-- If the image of `φ` contains the interval between the images of the ends of `p`, then `p` is
a Harder–Narasimhan series exactly when its image is one. -/
theorem isHNSeries_comap_iff {p : LTSeries L} (hφ : Function.Injective φ)
    (h : Set.Icc (φ p.head) (φ p.last) ⊆ Set.range φ) :
    (D.comap φ hφ).IsHNSeries p ↔
      D.IsHNSeries (p.map φ ((OrderHomClass.mono φ).strictMono_of_injective hφ)) := by
  have hm : StrictMono φ := (OrderHomClass.mono φ).strictMono_of_injective hφ
  -- Mathlib's `LTSeries.map_toFun`, restated on the coercion that `simp` sees in the goals.
  have hval : ∀ k : Fin ((p.map φ hm).length + 1), p.map φ hm k = φ (p k) :=
    fun k ↦ LTSeries.map_toFun p φ hm k
  -- `(p.map f hf).length` is `p.length` by definition, so `p` and its image share their indices.
  refine ⟨fun hp ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun hp ↦ hp.comap⟩
  · simp only [hval]
    refine (semistable_comap_iff hφ fun y hy ↦ h ⟨?_, ?_⟩).1 (hp.semistable i)
    · exact (OrderHomClass.mono φ (p.head_le _)).trans hy.1.le
    · exact hy.2.trans
        (OrderHomClass.mono φ ((p.monotone (Fin.le_last _)).trans_eq p.apply_last))
  · simp only [hval]
    have hslope := hp.strictAnti_slope hij
    simp only [slope_comap] at hslope
    exact hslope

namespace IsHNSeries

/-- An order automorphism that preserves rank and degree and fixes the ends of a
Harder–Narasimhan series fixes each of its terms. -/
theorem orderIso_apply_eq {p : LTSeries M} (hp : D.IsHNSeries p) (e : M ≃o M)
    (he : D.comap e.toLatticeHom
      (by rw [OrderIso.coe_toLatticeHom]; exact e.injective) = D) (hhead : e p.head = p.head)
    (hlast : e p.last = p.last) (i : Fin (p.length + 1)) : e (p i) = p i := by
  have hinj : Function.Injective e.toLatticeHom := by
    rw [OrderIso.coe_toLatticeHom]; exact e.injective
  have h : (D.comap e.toLatticeHom hinj).IsHNSeries p := by rwa [he]
  rw [isHNSeries_comap_iff (φ := e.toLatticeHom) hinj
    fun y _ ↦ by simp] at h
  have heq := h.eq hp (by simpa only [LTSeries.head_map, OrderIso.coe_toLatticeHom] using hhead)
    (by simpa only [LTSeries.last_map, OrderIso.coe_toLatticeHom] using hlast)
  have hmap := LTSeries.map_toFun p e.toLatticeHom
    ((OrderHomClass.mono e.toLatticeHom).strictMono_of_injective hinj) i
  -- `(p.map f hf).length` is `p.length` by definition, so `i` also indexes the image series.
  have key := hmap.symm.trans <| RelSeries.apply_eq_of_eq heq i.isLt i.isLt
  rwa [OrderIso.coe_toLatticeHom] at key

omit [IsStrictOrderedRing 𝕜] in
/-- A Harder–Narasimhan series of `M` with all terms in the image of `φ` is the image of a
Harder–Narasimhan series for the restricted rank and degree. -/
theorem exists_map_eq {q : LTSeries M} (hq : D.IsHNSeries q) (hφ : Function.Injective φ)
    (h : ∀ j, q j ∈ Set.range φ) :
    ∃ p : LTSeries L, p.map φ ((OrderHomClass.mono φ).strictMono_of_injective hφ) = q ∧
      (D.comap φ hφ).IsHNSeries p := by
  choose x hx using h
  let p : LTSeries L := LTSeries.mk q.length x fun i j hij ↦
    (LatticeHom.apply_lt_apply_iff_of_injective hφ).1 <| by simpa [hx] using q.strictMono hij
  have hp : p.map φ ((OrderHomClass.mono φ).strictMono_of_injective hφ) = q :=
    RelSeries.ext (by simp only [LTSeries.map_length]; exact LTSeries.mk_length ..)
      (funext fun j ↦ by
        refine (LTSeries.map_toFun p φ _ j).trans ?_
        refine (congrArg φ (LTSeries.mk_toFun _ x _ j)).trans ?_
        -- `(p.map f hf).length` is `q.length` by definition, so `Fin.cast` changes nothing here.
        exact hx j)
  exact ⟨p, hp, IsHNSeries.comap (hp.symm ▸ hq)⟩

/-- **Descent of a Harder–Narasimhan series.** Let `e` be a family of order automorphisms of `M`
that preserve rank and degree, such that every element of `M` fixed by the whole family lies in the
image of `φ`. Then a Harder–Narasimhan series of `M` whose ends are fixed by the family is the
image of a Harder–Narasimhan series for the restricted rank and degree. -/
theorem exists_map_eq_of_forall_orderIso_apply_eq {ι : Type*} {q : LTSeries M}
    (hq : D.IsHNSeries q) (hφ : Function.Injective φ) (e : ι → M ≃o M)
    (he : ∀ i, D.comap (e i).toLatticeHom
      (by rw [OrderIso.coe_toLatticeHom]; exact (e i).injective) = D)
    (hfix : ∀ x, (∀ i, e i x = x) → x ∈ Set.range φ) (hhead : ∀ i, e i q.head = q.head)
    (hlast : ∀ i, e i q.last = q.last) :
    ∃ p : LTSeries L, p.map φ ((OrderHomClass.mono φ).strictMono_of_injective hφ) = q ∧
      (D.comap φ hφ).IsHNSeries p :=
  hq.exists_map_eq hφ fun j ↦
    hfix _ fun i ↦ hq.orderIso_apply_eq (e i) (he i) (hhead i) (hlast i) j

/-- Let `q` be a Harder–Narasimhan series of `M` with all terms in the image of `φ`, and let the
ends of `p` map to the ends of `q`. Then `p` is a Harder–Narasimhan series for the restricted rank
and degree exactly when its image is `q`. -/
theorem isHNSeries_comap_iff_map_eq {p : LTSeries L} {q : LTSeries M} (hq : D.IsHNSeries q)
    (hφ : Function.Injective φ) (h : ∀ j, q j ∈ Set.range φ) (hhead : φ p.head = q.head)
    (hlast : φ p.last = q.last) :
    (D.comap φ hφ).IsHNSeries p ↔
      p.map φ ((OrderHomClass.mono φ).strictMono_of_injective hφ) = q := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ IsHNSeries.comap (hp.symm ▸ hq)⟩
  obtain ⟨p', rfl, hp'⟩ := hq.exists_map_eq hφ h
  rw [hp.eq hp' (hφ (by simpa using hhead)) (hφ (by simpa using hlast))]

end IsHNSeries

end RankDegree

end TauCeti
