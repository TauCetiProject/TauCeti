/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.Localization
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Sober

/-!
# Flat pullback on cycles and Chow groups

Let `f` be a morphism over a field `k`, of pure relative dimension `n`, between schemes locally of
finite type over `k`. A generic point `x` of a fibre satisfies `dim {x}⁻ = dim {f x}⁻ + n`
(`TauCeti.AlgebraicGeometry.height_eq_height_add_of_isFiberGenericPoint`), so the pullback of
cycles `AlgebraicGeometry.AlgebraicCycle.pullback f`, whose coefficient at `x` is `n_{f x} · m_f(x)`
with `m_f(x)` supported on the generic points of the fibres, sends `m`-cycles to `(m + n)`-cycles.
When `f` is moreover flat, the generic points of the fibre over the generic point of `V` are those
of the components of `f⁻¹(V)`, all of dimension `dim V + n`, and this is the flat pullback
`f^*[V] = [f⁻¹(V)]_{dim V + n}` of
[Stacks, Section 42.14](https://stacks.math.columbia.edu/tag/02RA) and Fulton, *Intersection
Theory*, §1.7.

## Main definitions and results

* `Chow.cyclesPullback k f n`: for `f` over a field `k`, of pure relative dimension `n`,
  between schemes locally of finite type over `k`, the pullback `Z_m(Y) →+ Z_{m+n}(X)` of
  `m`-cycles. Flatness is not assumed; for `f` flat this is the flat pullback.
* `Chow.coe_cyclesPullback_eq_coe_cyclesRestrict`: along an open immersion, of pure relative
  dimension zero, the pullback is the restriction `Chow.cyclesRestrict`; in particular
  `Chow.coe_cyclesPullback_id`.
* `Chow.coe_cyclesPullback_comp`: functoriality `(g f)^* = f^* g^*` for `f` flat.
* `Chow.RatEquivFamily.flatPullbackDiv` and `Chow.RatEquivFamily.cycle_flatPullbackDiv`: for `f`
  flat of pure relative dimension `n` onto an integral scheme `W` of dimension `m + 1`, the flat
  pullback `f^* div(r)` of a principal cycle is the cycle of a rational equivalence in dimension
  `m + n`, supported on the reduced irreducible components of `X`.
* `Chow.RatEquivFamily.flatPullback` and `Chow.RatEquivFamily.cycle_flatPullback_apply`: a
  rational equivalence `F = (W_j, r_j)` on `Y` pulls back along `f` flat of pure relative dimension
  `n` to a rational equivalence on `X` whose cycle is `Σ_j (g'_j)_* (f'_j)^* div(r_j)`, where
  `f'_j : X ×_Y W_j ⟶ W_j` and `g'_j : X ×_Y W_j ⟶ X` are the base changes of `f` and of
  `W_j ⟶ Y`. By base change along the closed immersions `W_j ⟶ Y`
  (`AlgebraicGeometry.AlgebraicCycle.map_height_pullback_of_isClosedImmersion`), this is `f^*` of
  the cycle of `F` (`Chow.RatEquivFamily.cycle_flatPullback`).
* `Chow.cyclesPullback_mem_ratEquiv`: flat pullback preserves rational equivalence (Fulton,
  *Intersection Theory*, Theorem 1.7;
  [Stacks, Lemma 42.20.2](https://stacks.math.columbia.edu/tag/02S2)).
* `Chow.ChowGroup.flatPullback k f n`: the flat pullback `CH_m(Y) →+ CH_{m+n}(X)`, with
  `Chow.ChowGroup.flatPullback_eq_restrict` for open immersions,
  `Chow.ChowGroup.flatPullback_id` and `Chow.ChowGroup.flatPullback_comp`.
* `Chow.ChowGroup.flatPullback_pushforward`: flat pullback commutes with pushforward along closed
  immersions in cartesian squares (the case of closed immersions of Fulton, *Intersection Theory*,
  Proposition 1.7, and [Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG)).
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

namespace Chow

section OverField

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))]

omit [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] in
/-- Let `f` be a morphism that raises the dimension of the closure of a point by `n` at the generic
points of its fibres. If the points of a cycle `α` have dimension `m` and their closures satisfy
`P`, and `Q` holds for the subsets of the inverse images of sets satisfying `P`, then the points of
the pullback of `α` have dimension `m + n` and their closures satisfy `Q`. -/
lemma mem_pointsOfDimension_and_closure_of_mem_support_pullback [IsLocallyNoetherian X] (f : X ⟶ Y)
    {n : ℕ} (hdim : ∀ x, f.IsFiberGenericPoint x → height x = height (f x) + n)
    {P : Set Y → Prop} {Q : Set X → Prop} (hPQ : ∀ Z W, P Z → W ⊆ f ⁻¹' Z → Q W) {m : ℤ}
    {α : AlgebraicCycle Y ℤ} (hα : ∀ y ∈ α.support, y ∈ pointsOfDimension Y m ∧ P (closure {y}))
    {x : X} (hx : x ∈ (AlgebraicCycle.pullback f α).support) :
    x ∈ pointsOfDimension X (m + n) ∧ Q (closure {x}) := by
  rw [Function.mem_support, AlgebraicCycle.pullback_apply] at hx
  obtain ⟨hd, hP⟩ := hα _ (left_ne_zero_of_mul hx)
  obtain ⟨j, hj, rfl⟩ := mem_pointsOfDimension.mp hd
  have hg := AlgebraicCycle.isFiberGenericPoint_of_pullbackMultiplicity_ne_zero f
    (by exact_mod_cast right_ne_zero_of_mul hx)
  refine ⟨mem_pointsOfDimension.mpr ⟨j + n, ?_, by push_cast; ring⟩, hPQ _ _ hP ?_⟩
  · rw [hdim x hg, hj]
    norm_cast
  · exact (Set.mapsTo_singleton.mpr (Set.mem_singleton _)).closure f.continuous

/-- For a morphism `f` over a field `k`, of pure relative dimension `n`, between schemes locally of
finite type over `k`, the pullback sends `m`-cycles to `(m + n)`-cycles. -/
lemma pullback_mem_cyclesOfDimension [IsLocallyNoetherian X] (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] (n : ℕ) [PureRelativeDimension n f] {m : ℤ}
    {α : AlgebraicCycle Y ℤ} (hα : α ∈ cyclesOfDimension Y m) :
    AlgebraicCycle.pullback f α ∈ cyclesOfDimension X (m + n) := by
  -- A generic point of a fibre over a point of dimension `m` has dimension `m + n`.
  exact mem_cyclesOfDimension_iff.mpr fun x hx ↦
    (mem_pointsOfDimension_and_closure_of_mem_support_pullback f
      (fun _ ↦ height_eq_height_add_of_isFiberGenericPoint k f n) (P := fun _ ↦ True)
      (Q := fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
      (fun _ hy ↦ ⟨mem_cyclesOfDimension_iff.mp hα hy, trivial⟩) hx).1

/-- The pullback `Z_m(Y) →+ Z_{m+n}(X)` of `m`-cycles along a morphism `f` of pure relative
dimension `n` between schemes locally of finite type over a field `k`:
`f^*[V] = Σ_ξ m_f(ξ) [ξ]` over the generic points `ξ` of the fibre over the generic point of `V`.
For `f` flat this is the flat pullback `f^*[V] = [f⁻¹(V)]_{m+n}` of
[Stacks, Section 42.14](https://stacks.math.columbia.edu/tag/02RA) and Fulton, *Intersection
Theory*, §1.7. -/
noncomputable def cyclesPullback (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {m : ℤ} :
    cyclesOfDimension Y m →+ cyclesOfDimension X (m + n) :=
  letI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  AddMonoidHom.mk'
    (fun α ↦ ⟨AlgebraicCycle.pullback f α, pullback_mem_cyclesOfDimension k f n α.property⟩)
    fun _ _ ↦ Subtype.ext (map_add _ _ _)

variable {k}

/-- The coefficient of a pullback of `m`-cycles at `x` is the coefficient at `f x` times the
multiplicity. -/
@[simp]
lemma cyclesPullback_apply (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {m : ℤ} (α : cyclesOfDimension Y m) (x : X) :
    (cyclesPullback k f n α : AlgebraicCycle X ℤ) x =
      (α : AlgebraicCycle Y ℤ) (f x) * AlgebraicCycle.pullbackMultiplicity f x :=
  letI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  AlgebraicCycle.pullback_apply f _ x

/-- The pullback of `m`-cycles is the pullback of the underlying cycles. -/
lemma coe_cyclesPullback [IsLocallyNoetherian X] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    (n : ℕ) [PureRelativeDimension n f] {m : ℤ} (α : cyclesOfDimension Y m) :
    (cyclesPullback k f n α : AlgebraicCycle X ℤ) =
      AlgebraicCycle.pullback f (α : AlgebraicCycle Y ℤ) :=
  (rfl)

/-- The pullback on cycles of fixed dimension along a surjective morphism of pure relative
dimension is injective. In particular, this applies to the flat pullback along a vector
bundle projection. -/
lemma cyclesPullback_injective (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Surjective f]
    (n : ℕ) [PureRelativeDimension n f] {m : ℤ} :
    Function.Injective (cyclesPullback k f n (m := m)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  intro α β h
  exact Subtype.ext (AlgebraicCycle.pullback_injective f (congrArg Subtype.val h))

/-- Along an open immersion, of pure relative dimension zero, the pullback of `m`-cycles is the
restriction `Chow.cyclesRestrict`. -/
lemma coe_cyclesPullback_eq_coe_cyclesRestrict (j : X ⟶ Y) [IsOpenImmersion j]
    [j.IsOver (Spec (.of k))] {m : ℤ} (α : cyclesOfDimension Y m) :
    (cyclesPullback k j 0 α : AlgebraicCycle X ℤ) =
      (cyclesRestrict k j α : AlgebraicCycle X ℤ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  rw [coe_cyclesPullback, AlgebraicCycle.pullback_eq_comap_of_isOpenImmersion]
  refine Function.locallyFinsuppWithin.ext fun x ↦ ?_
  rw [cyclesRestrict_apply, Function.locallyFinsupp.comap_apply]

/-- Pulling back `m`-cycles along the identity does nothing. This is not a simp lemma: `simp`
rewrites the cast `((0 : ℕ) : ℤ)` in the dimension `m + 0` of its left-hand side. -/
lemma coe_cyclesPullback_id {m : ℤ} (α : cyclesOfDimension X m) :
    (cyclesPullback k (𝟙 X) 0 α : AlgebraicCycle X ℤ) = (α : AlgebraicCycle X ℤ) := by
  rw [coe_cyclesPullback_eq_coe_cyclesRestrict, cyclesRestrict_id, AddMonoidHom.id_apply]

/-- Pullback of cycles is functorial along flat morphisms: for `f : X ⟶ Y` flat of pure relative
dimension `n`, `g : Y ⟶ Z` of pure relative dimension `n'` and `f ≫ g` of pure relative dimension
`d` (necessarily `n + n'` when `X` is nonempty; `f ≫ g` has pure relative dimension `n + n'` by
`TauCeti.AlgebraicGeometry.PureRelativeDimension.comp_of_generalizingMap`),
`(g ∘ f)^* α = f^* (g^* α)` as cycles on `X`, for every `m`-cycle `α` on `Z`. This is the
functoriality `(g f)^* = f^* g^*` of flat pullback of
[Stacks, Section 42.14](https://stacks.math.columbia.edu/tag/02RA) and Fulton, *Intersection
Theory*, §1.7, at the level of cycles. -/
lemma coe_cyclesPullback_comp {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of k))]
    (g : Y ⟶ Z) [g.IsOver (Spec (.of k))] (n n' d : ℕ) [PureRelativeDimension n f]
    [PureRelativeDimension n' g] [PureRelativeDimension d (f ≫ g)] {m : ℤ}
    (α : cyclesOfDimension Z m) :
    (cyclesPullback k (f ≫ g) d α : AlgebraicCycle X ℤ) =
      (cyclesPullback k f n (cyclesPullback k g n' α) : AlgebraicCycle X ℤ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  rw [coe_cyclesPullback, coe_cyclesPullback, coe_cyclesPullback,
    AlgebraicCycle.pullback_comp, AddMonoidHom.comp_apply]

end OverField

section RatEquiv

open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.AlgebraicCycle (div)

variable (k : Type u) [Field k]

namespace RatEquivFamily

section Div

variable {X W : Scheme.{u}} [X.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
  [IsIntegral W]

include k in
/-- For `f : X ⟶ W` flat of pure relative dimension `n` onto an integral scheme of dimension
`m + 1`, the reduced closure of a generic point of `X` has dimension `m + n + 1`. -/
private lemma genericPoint_mem_pointsOfDimension (f : X ⟶ W) [Flat f]
    [f.IsOver (Spec (.of k))] (n : ℕ) [PureRelativeDimension n f] {m : ℤ}
    (hW : genericPoint W ∈ pointsOfDimension W (m + 1)) (ξ : genericPoints X) :
    genericPoint (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme ∈
      pointsOfDimension (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme
        (m + n + 1) := by
  obtain ⟨d, hd, hdm⟩ := mem_pointsOfDimension.mp hW
  refine mem_pointsOfDimension.mpr ⟨d + n, ?_, by push_cast; omega⟩
  -- A generic point of `X` is generic in its fibre, over the generic point of `W`.
  have hg := f.isFiberGenericPoint_of_mem_genericPoints ξ.property
  rw [← Scheme.Hom.height_apply_eq_height (vanishingIdeal _).subschemeι,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton,
    height_eq_height_add_of_isFiberGenericPoint k f n hg,
    (Flat.generalizingMap f).apply_eq_genericPoint_of_mem_genericPoints f.continuous ξ.property,
    hd]
  norm_cast

/-- The rational equivalence on `X` whose cycle is the flat pullback `f^* div(r)` of a principal
cycle (`RatEquivFamily.cycle_flatPullbackDiv`). Here `f : X ⟶ W` is flat of pure relative
dimension `n` between schemes locally of finite type over a field `k`, `W` is integral of
dimension `m + 1` and `r` is a nonzero rational function on `W`. The members are the reduced
closures `V_ξ` of the generic points `ξ` of `X`, each mapping dominantly to `W`, with the rational
functions `(f|_{V_ξ})^* r` raised to the lengths `ℓ(𝒪_{X,ξ})` of the generic local rings. -/
noncomputable def flatPullbackDiv (f : X ⟶ W) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {m : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (m + 1))
    (r : W.functionFieldˣ) : RatEquivFamily X (m + n) where
  ι := genericPoints X
  W ξ := (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme
  i ξ := (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
  genericPoint_mem ξ := genericPoint_mem_pointsOfDimension k f n hW ξ
  r ξ :=
    haveI := f.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp
      (Flat.generalizingMap f) ξ.property
    Units.map ((vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι ≫
      f).functionFieldMap.hom.toMonoidHom r ^
        (Module.length (X.presheaf.stalk ξ.val) (X.presheaf.stalk ξ.val)).toNat
  locallyFinite := by
    simp_rw [range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk]
    have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    exact Scheme.locallyFinite_closure_genericPoints

/-- **Flat pullback of a principal cycle is rationally equivalent to zero** (Fulton, *Intersection
Theory*, proof of Theorem 1.7). For `f : X ⟶ W` flat of pure relative dimension `n` between schemes
locally of finite type over a field `k`, with `W` integral of dimension `m + 1`, and a nonzero
rational function `r` on `W`, the cycle of `RatEquivFamily.flatPullbackDiv k f n hW r` is
`f^* div(r)`. -/
@[simp]
theorem cycle_flatPullbackDiv [IsLocallyNoetherian X] [IsLocallyNoetherian W] (f : X ⟶ W) [Flat f]
    [f.IsOver (Spec (.of k))] (n : ℕ) [PureRelativeDimension n f] {m : ℤ}
    (hW : genericPoint W ∈ pointsOfDimension W (m + 1)) (r : W.functionFieldˣ) :
    (flatPullbackDiv k f n hW r).cycle = AlgebraicCycle.pullback f (div r) := by
  ext x
  rw [cycle_apply, Scheme.Hom.pullback_div_apply k f n r x]
  refine finsum_congr fun ξ : genericPoints X ↦ ?_
  have : IsLocallyNoetherian (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian
      (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
  by_cases hx : x ∈ Set.range (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
  · obtain ⟨y, rfl⟩ := hx
    refine ((flatPullbackDiv k f n hW r).component_apply ξ y).trans ?_
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply]
    -- The rational function of the member at `ξ` is `r_ξ ^ ℓ(𝒪_{X,ξ})`, by definition.
    simp only [flatPullbackDiv, Units.val_pow_eq_pow_val]
    exact Scheme.ord_pow y _ _
  · rw [(flatPullbackDiv k f n hW r).component_apply_eq_zero_of_notMem_range ξ hx,
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx, mul_zero]

end Div

section BaseChange

/-! ### Flat pullback of a rational equivalence

For a family `F` on `Y` and `f : X ⟶ Y` flat of pure relative dimension `n`, the members `W j` of
`F` pull back to the closed subschemes `X ×_Y W j` of `X`, flat of pure relative dimension `n` over
`W j`. On each of them `flatPullbackDiv` gives a family whose cycle is the pullback of `div (r j)`;
pushed forward to `X` and glued, these form a family on `X`. -/

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  {m : ℤ} (F : RatEquivFamily Y m)

/-- A member `W j` of a family on a `k`-scheme `Y` is a `k`-scheme through `Y`. -/
private noncomputable abbrev overMember (j : F.ι) : (F.W j).Over (Spec (.of k)) :=
  ⟨F.i j ≫ Y ↘ Spec (.of k)⟩

attribute [local instance] overMember

omit [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] in
private lemma isOver_member (j : F.ι) : (F.i j).IsOver (Spec (.of k)) := ⟨rfl⟩

attribute [local instance] isOver_member

omit [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
private lemma locallyOfFiniteType_member (j : F.ι) :
    LocallyOfFiniteType (F.W j ↘ Spec (.of k)) :=
  (F.i j).locallyOfFiniteType_over_of_isOver _

attribute [local instance] locallyOfFiniteType_member

variable (f : X ⟶ Y) [f.IsOver (Spec (.of k))]

omit [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [f.IsOver (Spec (.of k))] in
/-- The base change `X ×_Y W j` of a member `W j` is a `k`-scheme through `X`. -/
private noncomputable abbrev overPullback (j : F.ι) : (pullback f (F.i j)).Over (Spec (.of k)) :=
  ⟨pullback.fst f (F.i j) ≫ X ↘ Spec (.of k)⟩

attribute [local instance] overPullback

omit [LocallyOfFiniteType (X ↘ Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [f.IsOver (Spec (.of k))] in
private lemma isOver_pullback_fst (j : F.ι) : (pullback.fst f (F.i j)).IsOver (Spec (.of k)) :=
  ⟨rfl⟩

attribute [local instance] isOver_pullback_fst

omit [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] [f.IsOver (Spec (.of k))] in
private lemma locallyOfFiniteType_pullback (j : F.ι) :
    LocallyOfFiniteType (pullback f (F.i j) ↘ Spec (.of k)) :=
  (pullback.fst f (F.i j)).locallyOfFiniteType_over_of_isOver _

omit [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] in
private lemma isOver_pullback_snd (j : F.ι) : (pullback.snd f (F.i j)).IsOver (Spec (.of k)) :=
  f.isOver_pullback_snd _ (F.i j)

attribute [local instance] locallyOfFiniteType_pullback isOver_pullback_snd

/-- On the base change `X ×_Y W j`, the family of `flatPullbackDiv` for `X ×_Y W j ⟶ W j`. -/
private noncomputable def baseChange [Flat f] (n : ℕ) [PureRelativeDimension n f] (j : F.ι) :
    RatEquivFamily (pullback f (F.i j)) (m + n) :=
  haveI := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  flatPullbackDiv k (pullback.snd f (F.i j)) n (F.genericPoint_mem j) (F.r j)

/-- The rational equivalence on `X` pulled back from a rational equivalence `F` on `Y`, along
`f : X ⟶ Y` flat of pure relative dimension `n` between schemes locally of finite type over a
field `k`. For each member `W j` of `F`, the base change `X ×_Y W j ⟶ W j` is flat of pure
relative dimension `n`, and the members over `W j` are the reduced closures of the generic points
of `X ×_Y W j`, as in `RatEquivFamily.flatPullbackDiv`. Its cycle is the sum over `j` of the
pushforwards to `X` of the flat pullbacks of `div (r j)` to `X ×_Y W j`
(`RatEquivFamily.cycle_flatPullback_apply`). -/
noncomputable def flatPullback [Flat f] (n : ℕ) [PureRelativeDimension n f] :
    RatEquivFamily X (m + n) :=
  glue (fun j ↦ (baseChange k F f n j).pushforward (pullback.fst f (F.i j)))
    (fun j ↦ f ⁻¹' Set.range (F.i j)) (F.locallyFinite.preimage_continuous f.continuous)
    fun j t ↦ by
      rintro _ ⟨w, rfl⟩
      rw [← Scheme.Pullback.range_fst]
      -- The members of the pushforward are those of `baseChange k F f n j` followed by `fst`.
      exact ⟨(baseChange k F f n j).i t w, (Scheme.Hom.comp_apply _ _ _).symm⟩

/-- The cycle of the pullback `RatEquivFamily.flatPullback k F f n` of a rational equivalence
`F = (W j, r j)` on `Y` along a flat morphism `f` of pure relative dimension `n` is
`Σ_j (g'_j)_* (f'_j)^* div (r j)`, where `f'_j : X ×_Y W j ⟶ W j` and `g'_j : X ×_Y W j ⟶ X` are
the base changes of `f` and of `W j ⟶ Y`. -/
theorem cycle_flatPullback_apply [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Flat f]
    (n : ℕ) [PureRelativeDimension n f] (x : X) :
    haveI (j : F.ι) := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f (F.i j))
    (F.flatPullback k f n).cycle x = ∑ᶠ j, AlgebraicCycle.map (pullback.fst f (F.i j))
      height height (AlgebraicCycle.pullback (pullback.snd f (F.i j)) (div (F.r j))) x := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  refine (cycle_glue_apply _ _ _ _ x).trans (finsum_congr fun j ↦ ?_)
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f (F.i j))
  rw [cycle_pushforward, baseChange, cycle_flatPullbackDiv]

/-- **The cycle of the flat pullback of a rational equivalence** is the flat pullback of its
cycle. -/
@[simp]
theorem cycle_flatPullback [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Flat f] (n : ℕ)
    [PureRelativeDimension n f] :
    (F.flatPullback k f n).cycle = AlgebraicCycle.pullback f F.cycle := by
  ext x
  rw [cycle_flatPullback_apply, AlgebraicCycle.pullback_apply, cycle_apply, finsum_mul]
  refine finsum_congr fun j ↦ ?_
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f (F.i j))
  rw [AlgebraicCycle.map_height_pullback_of_isClosedImmersion
    (IsPullback.of_hasPullback f (F.i j)), AlgebraicCycle.pullback_apply, component_def]

end BaseChange

end RatEquivFamily

section ChowGroup

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- **Flat pullback preserves rational equivalence** (Fulton, *Intersection Theory*, Theorem 1.7).
The pullback of a cycle rationally equivalent to zero, along a flat morphism of pure relative
dimension `n`, is rationally equivalent to zero. -/
theorem cyclesPullback_mem_ratEquiv (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {m : ℤ} {α : cyclesOfDimension Y m} (hα : α ∈ RatEquiv Y m) :
    cyclesPullback k f n α ∈ RatEquiv X (m + n) := by
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  exact mem_ratEquiv_iff.mpr ⟨F.flatPullback k f n, by
    rw [F.cycle_flatPullback k f n, hF, coe_cyclesPullback]⟩

namespace ChowGroup

/-- **Flat pullback on Chow groups** `f^* : CH_m(Y) →+ CH_{m+n}(X)`, along a flat morphism of pure
relative dimension `n` between schemes locally of finite type over a field. It is induced by
`Chow.cyclesPullback`, so `f^*[V] = [f⁻¹(V)]` with the multiplicities of the components. -/
noncomputable def flatPullback (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {m : ℤ} : ChowGroup Y m →+ ChowGroup X (m + n) :=
  lift (cycleClass.comp (cyclesPullback k f n)) fun _ hα ↦
    cycleClass_eq_zero_iff.mpr (cyclesPullback_mem_ratEquiv k f n hα)

/-- Flat pullback sends the class of a cycle to the class of its pullback. -/
@[simp]
lemma flatPullback_cycleClass (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {m : ℤ} (α : cyclesOfDimension Y m) :
    flatPullback k f n (cycleClass α) = cycleClass (cyclesPullback k f n α) :=
  lift_cycleClass _ _ α

/-- Flat pullback commutes with the identification of Chow groups in equal dimensions. -/
@[simp]
lemma flatPullback_congr (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {m m' : ℤ} (h : m = m') (a : ChowGroup Y m) :
    flatPullback k f n (congr h a) = congr (by rw [h]) (flatPullback k f n a) := by
  subst h
  simp

/-- Along an open immersion, flat pullback of Chow groups is restriction. -/
lemma flatPullback_eq_restrict (j : X ⟶ Y) [IsOpenImmersion j] [j.IsOver (Spec (.of k))] {m : ℤ}
    (a : ChowGroup Y m) :
    flatPullback k j 0 a = congr (by simp) (restrict k j a) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  rw [flatPullback_cycleClass, restrict_cycleClass]
  exact (congr_cycleClass _ (coe_cyclesPullback_eq_coe_cyclesRestrict j α).symm).symm

/-- Flat pullback along the identity is the identity. -/
lemma flatPullback_id {m : ℤ} (a : ChowGroup X m) :
    flatPullback k (𝟙 X) 0 a = congr (by simp) a := by
  rw [flatPullback_eq_restrict, restrict_id, AddMonoidHom.id_apply]

/-- **Flat pullback is functorial**: `(g f)^* = f^* g^*` for flat morphisms `f : X ⟶ Y` and
`g : Y ⟶ Z` of pure relative dimensions `n` and `n'`. The composite has pure relative dimension
`d = n + n'` by `TauCeti.AlgebraicGeometry.PureRelativeDimension.comp_of_generalizingMap`. -/
lemma flatPullback_comp {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [IsLocallyNoetherian Z] (f : X ⟶ Y) [Flat f]
    [f.IsOver (Spec (.of k))] (g : Y ⟶ Z) [Flat g] [g.IsOver (Spec (.of k))] {n n' d : ℕ}
    (hd : d = n + n') [PureRelativeDimension n f] [PureRelativeDimension n' g]
    [PureRelativeDimension d (f ≫ g)] {m : ℤ} (a : ChowGroup Z m) :
    flatPullback k (f ≫ g) d a =
      congr (by rw [hd]; push_cast; ring) (flatPullback k f n (flatPullback k g n' a)) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  simp only [flatPullback_cycleClass]
  exact (congr_cycleClass _ (coe_cyclesPullback_comp f g n n' d α).symm).symm

/-- **Flat pullback commutes with pushforward along closed immersions**: in a cartesian square
with `g : Y' ⟶ Y` a closed immersion, `f^* g_* = g'_* f'^*`. This is the case of closed immersions
of Fulton, *Intersection Theory*, Proposition 1.7, and
[Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG). -/
theorem flatPullback_pushforward {X' Y' : Scheme.{u}} [X'.Over (Spec (.of k))]
    [Y'.Over (Spec (.of k))] [LocallyOfFiniteType (X' ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y' ↘ Spec (.of k))] [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [IsClosedImmersion g]
    [IsClosedImmersion g'] [Flat f] [Flat f'] [f.IsOver (Spec (.of k))]
    [f'.IsOver (Spec (.of k))] (H : IsPullback g' f' f g) (n : ℕ) [PureRelativeDimension n f]
    [PureRelativeDimension n f'] {m : ℤ} (b : ChowGroup Y' m) :
    flatPullback k f n (pushforward g b) = pushforward g' (flatPullback k f' n b) := by
  obtain ⟨β, rfl⟩ := cycleClass_surjective b
  simp only [flatPullback_cycleClass, pushforward_cycleClass]
  refine congrArg cycleClass (Subtype.ext ?_)
  rw [coe_cyclesPullback, coe_cyclesPushforward, coe_cyclesPushforward, coe_cyclesPullback,
    AlgebraicCycle.map_height_pullback_of_isClosedImmersion H]

end ChowGroup

end ChowGroup

end RatEquiv

end Chow

end TauCeti.AlgebraicGeometry
