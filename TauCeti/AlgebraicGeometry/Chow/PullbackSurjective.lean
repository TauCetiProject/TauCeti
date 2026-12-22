/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.RatEquivClosure
import TauCeti.AlgebraicGeometry.Chow.TopDimension
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.Topology.Sober

/-!
# Surjectivity of the pullback of cycles along fibrations with trivial Chow groups

Let `p : E ⟶ X` be a morphism of pure relative dimension `n` between schemes locally of finite type
over a field, with `E` quasi-compact. Suppose that every fibre `F` of `p` is integral and has
`CH_j(F) = 0` for `j < n`, for instance `F ≅ 𝔸ⁿ`. Then every class in `CH_{m+n}(E)` is the class of
the pullback of an `m`-cycle on `X` (`Chow.cycleClass_comp_cyclesPullback_surjective`). For `p` a
vector bundle this is the surjectivity of `p^*` of Fulton, *Intersection Theory*, Proposition 1.9.

The proof moves cycles towards the generic points of the fibres. Let `v` be a point of `E` over `y`.
If `v` is the generic point of the fibre `F` over `y`, then `[v] = p^*[y]`, as `F` is irreducible
and reduced. Otherwise `[v]` is rationally equivalent to zero in `F`, and the closure in `E` of this
rational equivalence (`Chow.RatEquivFamily.closure`) shows that `[v]` is rationally equivalent to a
cycle supported over proper specializations of `y`. The dimension of the image in `X` drops, and the
argument is repeated finitely many times. This replaces the Noetherian induction on `X` and the
localization sequence in the usual proof.

## Main result

* `Chow.cycleClass_comp_cyclesPullback_surjective`: surjectivity of pullback.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {E X : Scheme.{u}} [E.Over (Spec (.of k))]
  [X.Over (Spec (.of k))] [LocallyOfFiniteType (E ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- A subgroup containing the cycles `[x]` of the points of the support of a cycle on a
quasi-compact scheme contains the cycle. -/
private lemma mem_of_forall_single_mem [CompactSpace E] [DecidableEq E] {l : ℤ}
    (T : AddSubgroup (cyclesOfDimension E l)) (α : cyclesOfDimension E l)
    (h : ∀ x (hx : x ∈ pointsOfDimension E l), (α : AlgebraicCycle E ℤ) x ≠ 0 →
      ⟨Function.locallyFinsuppWithin.single x 1, single_mem_cyclesOfDimension hx 1⟩ ∈ T) :
    α ∈ T := by
  rw [← (cyclesOfDimensionBasis E l).linearCombination_repr α, Finsupp.linearCombination_apply]
  refine sum_mem fun x hx ↦ zsmul_mem ?_ _
  rw [Finsupp.mem_support_iff, cyclesOfDimensionBasis_repr_apply] at hx
  convert h x.val x.property hx
  exact coe_cyclesOfDimensionBasis _ _ x

section Fibration

variable (p : E ⟶ X) [p.IsOver (Spec (.of k))] (n : ℕ) [PureRelativeDimension n p]
  [∀ y, IsIntegral (p.fiber y)]

/-- For `v` generic in its integral fibre, `[v]` is the pullback of `[p v]`. -/
private lemma pullback_single_eq [IsLocallyNoetherian E] [DecidableEq E] [DecidableEq X] {v : E}
    (hv : p.IsFiberGenericPoint v) :
    AlgebraicCycle.pullback p (Function.locallyFinsuppWithin.single (p v) (1 : ℤ)) =
      Function.locallyFinsuppWithin.single v 1 := by
  ext w
  rw [AlgebraicCycle.pullback_apply, Function.locallyFinsuppWithin.single_apply,
    Function.locallyFinsuppWithin.single_apply]
  by_cases hwv : w = v
  · subst hwv
    simp [AlgebraicCycle.pullbackMultiplicity_eq_one_of_isIntegral_fiber p hv]
  rw [ite_eq_right hwv]
  by_cases hpw : p w = p v
  swap
  · rw [ite_eq_right hpw, zero_mul]
  rw [AlgebraicCycle.pullbackMultiplicity_of_not_isFiberGenericPoint, Nat.cast_zero, mul_zero]
  -- The irreducible fibre over `p v` has only one generic point.
  exact fun hw ↦ hwv <|
    (hw.eq_fiberι_genericPoint hpw).trans (hv.eq_fiberι_genericPoint rfl).symm

/-- A point that is not generic in its integral fibre has dimension less than `n` there. -/
private lemma exists_height_asFiber_eq_lt {v : E} (hv : ¬ p.IsFiberGenericPoint v) :
    ∃ j < n, height (p.asFiber v) = j := by
  have hgen : height (genericPoint (p.fiber (p v))) = n := by
    have hdim := isPureDimensional_iff_topologicalKrullDim_eq.mp
      (PureRelativeDimension.isPureDimensional_fiber (d := n) p (p v))
    rw [← (genericPoint_spec _).height_eq_topologicalKrullDim] at hdim
    exact_mod_cast hdim
  have hlt : p.asFiber v < genericPoint (p.fiber (p v)) := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (genericPoint_specializes _))
      fun hle ↦ hv ?_
    rw [p.isFiberGenericPoint_iff_asFiber_mem_genericPoints]
    exact TauCeti.mem_genericPoints_iff.mpr fun w hw ↦
      (hw.antisymm ((Scheme.le_iff_specializes.mp hle).trans (genericPoint_specializes w))).eq
  have hfin : height (p.asFiber v) ≠ ⊤ :=
    ne_top_of_le_ne_top (hgen ▸ ENat.natCast_ne_top n) (height_mono hlt.le)
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hfin
  have := height_strictMono hlt hfin.lt_top
  rw [← hj, hgen] at this
  exact ⟨j, by exact_mod_cast this, hj.symm⟩

include k in
/-- For `v` not generic in its integral fibre, `[v]` is rationally equivalent to a cycle supported
over points of smaller dimension than `p v`. -/
private lemma exists_mem_ratEquiv_forall_height_lt [CompactSpace E] [IsLocallyNoetherian E]
    [DecidableEq E] {l : ℤ} {v : E} (hvl : v ∈ pointsOfDimension E l)
    (hv : ¬ p.IsFiberGenericPoint v)
    (h : ∀ j : ℕ, j < n → Subsingleton (ChowGroup (p.fiber (p v)) j)) :
    ∃ γ ∈ RatEquiv E l, ∀ x, (γ : AlgebraicCycle E ℤ) x ≠
      Function.locallyFinsuppWithin.single v 1 x → height (p x) < height (p v) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let ι := p.fiberι (p v)
  let z := p.asFiber v
  have hz : ι z = v := p.fiberι_asFiber v
  have hfin (x : X) : height x ≠ ⊤ := by
    rw [height_eq_toNat_trdeg_residueField k]
    exact ENat.natCast_ne_top _
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hfin (p v))
  have hι (u : p.fiber (p v)) : height (ι u) = height u + d := by
    rw [height_fiberι_eq_height_add_height k p u, hd, add_comm]
  obtain ⟨e, he, hel⟩ := mem_pointsOfDimension.mp hvl
  obtain ⟨j, hjn, hj⟩ := exists_height_asFiber_eq_lt p n hv
  have hje : j + d = e := by
    have := hι z
    rw [hz, he, hj] at this
    exact_mod_cast this.symm
  -- `[v]` is rationally equivalent to zero in the fibre; take the closure of this equivalence.
  have := h j hjn
  obtain ⟨G, hG⟩ := mem_ratEquiv_iff.mp (cycleClass_eq_zero_iff.mp (Subsingleton.elim
    (cycleClass ⟨Function.locallyFinsuppWithin.single z 1, single_mem_cyclesOfDimension
      (mem_pointsOfDimension.mpr ⟨j, hj, rfl⟩) 1⟩) 0))
  have : IsNoetherian E := {}
  have : CompactSpace (p.fiber (p v)) := inferInstance
  have : IsNoetherian (p.fiber (p v)) := {}
  let G' : RatEquivFamily E l := G.closure ι hι (by rw [← hel, ← hje]; push_cast; ring)
  refine ⟨⟨G'.cycle, G'.cycle_mem_cyclesOfDimension k⟩, mem_ratEquiv_iff.mpr ⟨G', rfl⟩,
    fun x hx ↦ ?_⟩
  have hxι : x ∉ Set.range ι := by
    rintro ⟨u, rfl⟩
    refine hx ?_
    refine (G.cycle_closure_apply ι hι _ u).trans ?_
    rw [hG, Function.locallyFinsuppWithin.single_apply, Function.locallyFinsuppWithin.single_apply]
    simp only [← hz, ι.isEmbedding.injective.eq_iff]
  have hx0 : G'.cycle x ≠ 0 := by
    rwa [Function.locallyFinsuppWithin.single_apply,
      ite_eq_right fun h ↦ hxι ⟨z, hz.trans h.symm⟩] at hx
  have hxc := G.support_cycle_closure_subset ι hι _ hx0
  rw [p.range_fiberι] at hxc hxι
  have hpx : p v ⤳ p x := by
    rw [specializes_iff_mem_closure]
    exact closure_mono (Set.image_preimage_subset p _) (image_closure_subset_closure_image
      p.continuous (Set.mem_image_of_mem p hxc))
  exact height_strictMono (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hpx) fun hle ↦
    hxι (((Scheme.le_iff_specializes.mp hle).antisymm hpx).eq)) (hfin _).lt_top

/-- For `v` generic in its integral fibre, `[v]` is a pullback. -/
private lemma exists_cyclesPullback_eq_single [DecidableEq E] {m : ℤ} {v : E}
    (hvm : v ∈ pointsOfDimension E (m + n)) (hv : p.IsFiberGenericPoint v) :
    ∃ β : cyclesOfDimension X m, cyclesPullback k p n β =
      ⟨Function.locallyFinsuppWithin.single v 1, single_mem_cyclesOfDimension hvm 1⟩ := by
  classical
  have : IsLocallyNoetherian E := LocallyOfFiniteType.isLocallyNoetherian (E ↘ Spec (.of k))
  obtain ⟨e, he, hem⟩ := mem_pointsOfDimension.mp hvm
  have hdim := height_eq_height_add_of_isFiberGenericPoint k p n hv
  have hpv : p v ∈ pointsOfDimension X m := by
    obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (he ▸ ENat.natCast_ne_top e) (hdim ▸ le_self_add))
    refine mem_pointsOfDimension.mpr ⟨i, hi.symm, ?_⟩
    rw [he, ← hi] at hdim
    have : e = i + n := by exact_mod_cast hdim
    omega
  exact ⟨⟨_, single_mem_cyclesOfDimension hpv 1⟩,
    Subtype.ext ((coe_cyclesPullback p n _).trans (pullback_single_eq p hv))⟩

/-- **Surjectivity of pullback.** Let `p : E ⟶ X` be a morphism of pure relative dimension `n`
between schemes locally of finite type over a field, with `E` quasi-compact, all of whose fibres
`F` are integral with `CH_j(F) = 0` for `j < n`. Then every class in `CH_{m+n}(E)` is the class of
the pullback of an `m`-cycle on `X`. -/
theorem cycleClass_comp_cyclesPullback_surjective [CompactSpace E] [IsLocallyNoetherian E]
    (h : ∀ (y : X) (j : ℕ), j < n → Subsingleton (ChowGroup (p.fiber y) j)) {m : ℤ} :
    Function.Surjective
      ((cycleClass (X := E)).comp (cyclesPullback k p n (m := m))) := by
  classical
  rw [← AddMonoidHom.range_eq_top, eq_top_iff]
  let T := ((cycleClass (X := E)).comp (cyclesPullback k p n (m := m))).range.comap cycleClass
  -- Induction on a bound for the dimensions of the images in `X` of the points of the cycle.
  have key (d : ℕ) : ∀ α : cyclesOfDimension E (m + n),
      (∀ x, (α : AlgebraicCycle E ℤ) x ≠ 0 → height (p x) < d) → α ∈ T := by
    induction d with
    | zero =>
      intro α hα
      convert zero_mem T
      refine Subtype.ext (Function.locallyFinsuppWithin.ext fun x ↦ ?_)
      by_contra hx
      simpa using hα x hx
    | succ d ih =>
      intro α hα
      refine mem_of_forall_single_mem T α fun x hx hαx ↦ ?_
      have hxd : height (p x) ≤ d := Order.le_of_lt_add_one (by exact_mod_cast hα x hαx)
      by_cases hgen : p.IsFiberGenericPoint x
      · obtain ⟨β, hβ⟩ := exists_cyclesPullback_eq_single k p n hx hgen
        exact ⟨β, congrArg cycleClass hβ⟩
      · obtain ⟨γ, hγ, hγx⟩ := exists_mem_ratEquiv_forall_height_lt k p n hx hgen (h (p x))
        rw [← sub_sub_cancel γ ⟨Function.locallyFinsuppWithin.single x 1, _⟩]
        refine sub_mem (AddSubgroup.mem_comap.mpr ?_) (ih _ fun w hw ↦ ?_)
        · rw [cycleClass_eq_zero_iff.mpr hγ]
          exact zero_mem _
        · refine (hγx w fun heq ↦ hw ?_).trans_le hxd
          exact sub_eq_zero.mpr heq
  rintro a -
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  refine key ((m + n).toNat + 1) α fun x hx ↦ ?_
  obtain ⟨e, he, hem⟩ := mem_pointsOfDimension.mp (mem_cyclesOfDimension_iff.mp α.property hx)
  have hle : height (p x) ≤ e := by
    rw [← he, height_eq_height_add_height_asFiber k p x]
    exact le_self_add
  refine hle.trans_lt ?_
  norm_cast
  omega

end Fibration

end TauCeti.AlgebraicGeometry.Chow
