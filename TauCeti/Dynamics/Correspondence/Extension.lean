/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Logic.Function.DependsOn
public import TauCeti.Dynamics.Correspondence
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Fold
import Mathlib.Data.List.Perm.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Logic.Function.DependsOn

/-!
# Extension of simultaneous eigenfunctions along correspondences

An operator on sections of a family of fibres is local along a correspondence if its
value at a point depends only on the section at the possible successors. A sum of
transported values over a finite fibre has this property, even when several branches
have the same endpoint. We use `DependsOn` to express locality. A section on a subset
is represented by a function on the ambient space, with arbitrary values elsewhere.

The continuation argument of Bijakowski, Pilloni and Stroh, *Classicité de formes
modulaires surconvergentes*, Proposition 4.2.1, uses commuting operators divided by
their eigenvalues. On any region carried into the original domain by a word of
correspondences, that word of normalized operators computes the extension. The
correspondences act from left to right on sets, the operators from right to left on
sections. Different regions can use different words, even of different lengths.

* `TauCeti.foldr_apply_eq_foldr_apply_of_image_subset` gives independence on overlaps.
* `TauCeti.exists_eigenfunction_extension_of_foldl_image_subset` gives existence and
  uniqueness on a union of stable sets.
* `TauCeti.exists_eigenfunction_extension_of_isCompact` uses uniform progress on closed
  degree bands to extend up to arbitrary walls, with one normalized product formula
  on each closed box inside this region.
* `TauCeti.exists_eigenfunction_extension_of_eq_imp_intCast` specializes this to the
  first integral walls.

The conclusions concern pointwise sections. To deduce regularity one needs to know
that the pullbacks in the box formulas preserve regularity.
-/

public section

open Set
open scoped SetRel

variable {ι X : Type*} {V : X → Type*} {s t : Set X}

namespace TauCeti

section Fixed

variable {T : ι → (∀ x, V x) → (∀ x, V x)} {f g : ∀ x, V x}

/-- A word of local operators on a set depends only on the input values at the endpoints
of paths starting in that set, in the order specified by the word. -/
theorem dependsOn_domRestrict_foldr (R : ι → SetRel X X) (w : List ι) (b : Set X)
    (hloc : ∀ i ∈ w, ∀ x, DependsOn (fun u ↦ T i u x) {y | x ~[R i] y}) :
    DependsOn (fun u ↦ b.domRestrict (w.foldr T u))
      (w.foldl (fun a i ↦ (R i).image a) b) := by
  induction w generalizing b with
  | nil => exact b.dependsOn_domRestrict
  | cons i w ih =>
    intro u v huv
    have h := ih ((R i).image b) (fun j hj ↦ hloc j (by simp [hj])) huv
    funext x
    apply hloc i (by simp) x
    intro y hy
    exact congrFun h ⟨y, x, x.property, hy⟩

/-- On a stable set, any word of local operators leaves a simultaneous fixed section
unchanged. No commutation is required. -/
theorem foldr_apply_eq_of_image_subset (R : ι → SetRel X X) (w : List ι)
    (hloc : ∀ i ∈ w, ∀ x ∈ s, DependsOn (fun u ↦ T i u x) {y | x ~[R i] y})
    (hs : ∀ i ∈ w, (R i).image s ⊆ s) (hf : ∀ i ∈ w, ∀ x ∈ s, T i f x = f x) :
    ∀ x ∈ s, w.foldr T f x = f x := by
  induction w with
  | nil => exact fun _ _ ↦ rfl
  | cons i w ih =>
    have hw := ih (fun j hj ↦ hloc j (by simp [hj])) (fun j hj ↦ hs j (by simp [hj]))
      (fun j hj ↦ hf j (by simp [hj]))
    intro x hx
    refine Eq.trans (hloc i (by simp) x hx ?_) (hf i (by simp) x hx)
    exact fun y hy ↦ hw y (hs i (by simp) ⟨x, hx, hy⟩)

/-- For commuting local operators, continuation of a simultaneous fixed section is
independent of the word. If two words carry two regions into the original stable set,
the resulting sections agree on the overlap, even when the initial representatives
differ outside the stable set. -/
theorem foldr_apply_eq_foldr_apply_of_image_subset (R : ι → SetRel X X)
    (hloc : ∀ i x, DependsOn (fun u ↦ T i u x) {y | x ~[R i] y})
    (hcomm : LeftCommutative T) (hs : ∀ i, (R i).image s ⊆ s)
    (hf : ∀ i, ∀ x ∈ s, T i f x = f x) (hfg : ∀ x ∈ s, f x = g x)
    {b c : Set X} (w v : List ι)
    (hw : w.foldl (fun a i ↦ (R i).image a) b ⊆ s)
    (hv : v.foldl (fun a i ↦ (R i).image a) c ⊆ s)
    {x : X} (hb : x ∈ b) (hc : x ∈ c) :
    w.foldr T f x = v.foldr T g x := by
  have hfix := fun l ↦ foldr_apply_eq_of_image_subset R l (fun i _ x _ ↦ hloc i x)
    (fun i _ ↦ hs i) (fun i _ ↦ hf i)
  have heq : w.foldr T (v.foldr T f) = v.foldr T (w.foldr T f) := by
    rw [← List.foldr_append, ← List.foldr_append]
    exact List.perm_append_comm.foldr_eq f
  calc
    w.foldr T f x = w.foldr T (v.foldr T f) x :=
      congrFun (dependsOn_domRestrict_foldr R w b (fun i _ ↦ hloc i)
        (fun y hy ↦ (hfix v y (hw hy)).symm)) ⟨x, hb⟩
    _ = v.foldr T (w.foldr T f) x := congrFun heq x
    _ = v.foldr T g x :=
      congrFun (dependsOn_domRestrict_foldr R v c (fun i _ ↦ hloc i)
        (fun y hy ↦ (hfix w y (hv hy)).trans (hfg y (hv hy)))) ⟨x, hc⟩

/-- A simultaneous fixed section `f` for commuting local operators extends from a stable
set `s` to a region `t` covered by stable sets each carried into `s` by some word.
The extension agrees with `f` on all of `s` and is unique on `t`. Its values outside
`s ∪ t` are unrestricted. -/
theorem exists_extension_of_foldl_image_subset (R : ι → SetRel X X)
    (hloc : ∀ i x, DependsOn (fun u ↦ T i u x) {y | x ~[R i] y})
    (hcomm : LeftCommutative T) (hs : ∀ i, (R i).image s ⊆ s)
    (hf : ∀ i, ∀ x ∈ s, T i f x = f x)
    (hcover : ∀ x ∈ t, ∃ b : Set X, x ∈ b ∧ b ⊆ t ∧ (∀ i, (R i).image b ⊆ b) ∧
      ∃ w : List ι, w.foldl (fun a i ↦ (R i).image a) b ⊆ s) :
    ∃ g : ∀ x, V x, (∀ x ∈ s, g x = f x) ∧ (∀ i, ∀ x ∈ t, T i g x = g x) ∧
      ∀ h : ∀ x, V x, (∀ x ∈ s, h x = f x) → (∀ i, ∀ x ∈ t, T i h x = h x) →
        ∀ x ∈ t, h x = g x := by
  have glue (x : X) : ∃ z : V x, ∀ b : Set X, x ∈ b → ∀ w : List ι,
      w.foldl (fun a i ↦ (R i).image a) b ⊆ s → z = w.foldr T f x := by
    by_cases h : ∃ b : Set X, x ∈ b ∧
        ∃ w : List ι, w.foldl (fun a i ↦ (R i).image a) b ⊆ s
    · obtain ⟨b, hb, w, hw⟩ := h
      exact ⟨_, fun _ hc v hv ↦ foldr_apply_eq_foldr_apply_of_image_subset R hloc hcomm hs hf
        (fun _ _ ↦ rfl) w v hw hv hb hc⟩
    · exact ⟨f x, fun b hb w hw ↦ (h ⟨b, hb, w, hw⟩).elim⟩
  choose g hg using glue
  refine ⟨g, fun x hx ↦ hg x s hx [] Subset.rfl, ?_, ?_⟩
  · intro i x hx
    obtain ⟨b, hb, _, hstable, w, hw⟩ := hcover x hx
    calc
      T i g x = T i (w.foldr T f) x :=
        hloc i x fun y hy ↦ hg y b (hstable i ⟨x, hb, hy⟩) w hw
      _ = w.foldr T (T i f) x := congrFun (List.foldr_cons_eq_foldr_apply ..) x
      _ = w.foldr T f x := congrFun (dependsOn_domRestrict_foldr R w b (fun j _ ↦ hloc j)
        (fun y hy ↦ hf i y (hw hy))) ⟨x, hb⟩
      _ = g x := (hg x b hb w hw).symm
  · intro h hh hfix x hx
    obtain ⟨b, hb, hbt, hstable, w, hw⟩ := hcover x hx
    rw [hg x b hb w hw]
    have he := foldr_apply_eq_of_image_subset R w (fun i _ x _ ↦ hloc i x)
      (fun i _ ↦ hstable i)
      (fun i _ y hy ↦ hfix i y (hbt hy)) x hb
    exact he.symm.trans (congrFun (dependsOn_domRestrict_foldr R w b (fun i _ ↦ hloc i)
      (fun y hy ↦ hh y (hw hy))) ⟨x, hb⟩)

end Fixed

section Eigenfunctions

variable {K : Type*} [CommSemiring K] [∀ x, AddCommMonoid (V x)] [∀ x, Module K (V x)]
  {U : ι → Module.End K (∀ x, V x)} {f g : ∀ x, V x}

/-- **Continuation formula.** Consider a word of local linear operators on a stable set
`t`. Suppose `g` satisfies their eigenrelations on `t` and agrees with `f` at all endpoints
of the word starting in `b ⊆ t`. Applying the word to `f` recovers `g` on all of `b`,
multiplied by the product of the eigenvalues. This identity needs neither commutation
nor invertibility. -/
theorem list_prod_apply_eq_smul_of_foldl_image_subset (R : ι → SetRel X X) (w : List ι)
    {α : ι → K} (hloc : ∀ i ∈ w, ∀ x ∈ t, DependsOn (fun u ↦ U i u x) {y | x ~[R i] y})
    (ht : ∀ i ∈ w, (R i).image t ⊆ t) (hg : ∀ i ∈ w, ∀ x ∈ t, U i g x = α i • g x)
    {b : Set X} (hb : b ⊆ t)
    (hw : w.foldl (fun a i ↦ (R i).image a) b ⊆ {y | f y = g y}) :
    ∀ x ∈ b, (w.map U).prod f x = (w.map α).prod • g x := by
  induction w generalizing b with
  | nil =>
    intro x hx
    simpa using (hw hx : f x = g x)
  | cons i w ih =>
    have hbt : (R i).image b ⊆ t :=
      (SetRel.image_subset_image hb).trans (ht i (by simp))
    have h := ih (fun j hj ↦ hloc j (by simp [hj])) (fun j hj ↦ ht j (by simp [hj]))
      (fun j hj ↦ hg j (by simp [hj])) hbt hw
    intro x hx
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    calc
      U i ((w.map U).prod f) x = U i ((w.map α).prod • g) x := by
        apply hloc i (by simp) x (hb hx)
        intro y hy
        rw [Pi.smul_apply]
        exact h y ⟨x, hx, hy⟩
      _ = (w.map α).prod • α i • g x := by
        rw [map_smul, Pi.smul_apply, hg i (by simp) x (hb hx)]
      _ = _ := by rw [smul_smul, mul_comm]

/-- A simultaneous eigenfunction for commuting local operators with invertible eigenvalues
extends uniquely on a region covered by stable sets that can each be carried into the
original stable set. The covering words can vary across the region. -/
theorem exists_eigenfunction_extension_of_foldl_image_subset (R : ι → SetRel X X)
    {α : ι → Kˣ} (hloc : ∀ i x, DependsOn (fun u ↦ U i u x) {y | x ~[R i] y})
    (hcomm : ∀ i j, Commute (U i) (U j)) (hs : ∀ i, (R i).image s ⊆ s)
    (hf : ∀ i, ∀ x ∈ s, U i f x = α i • f x)
    (hcover : ∀ x ∈ t, ∃ b : Set X, x ∈ b ∧ b ⊆ t ∧ (∀ i, (R i).image b ⊆ b) ∧
      ∃ w : List ι, w.foldl (fun a i ↦ (R i).image a) b ⊆ s) :
    ∃ g : ∀ x, V x, (∀ x ∈ s, g x = f x) ∧ (∀ i, ∀ x ∈ t, U i g x = α i • g x) ∧
      ∀ h : ∀ x, V x, (∀ x ∈ s, h x = f x) → (∀ i, ∀ x ∈ t, U i h x = α i • h x) →
        ∀ x ∈ t, h x = g x := by
  let T (i : ι) (u : ∀ x, V x) := (α i)⁻¹ • U i u
  have htloc : ∀ i x, DependsOn (fun u ↦ T i u x) {y | x ~[R i] y} :=
    fun i x ↦ (hloc i x).smul (α i)⁻¹
  have htcomm : LeftCommutative T := by
    constructor
    intro i j u
    have h := DFunLike.congr_fun (hcomm i j).eq u
    simp only [mul_apply_eq_comp] at h
    simp only [T, Units.smul_def, map_smul, h]
    exact smul_comm ..
  have he (i : ι) (u : ∀ x, V x) (x : X) : T i u x = u x ↔ U i u x = α i • u x := by
    simp only [T, Pi.smul_apply, inv_smul_eq_iff]
  obtain ⟨g, hg, hfix, huniq⟩ := exists_extension_of_foldl_image_subset R htloc htcomm hs
    (fun i x hx ↦ (he i f x).mpr (hf i x hx)) hcover
  exact ⟨g, hg, fun i x hx ↦ (he i g x).mp (hfix i x hx), fun h hh heig ↦
    huniq h hh fun i x hx ↦ (he i h x).mpr (heig i x hx)⟩

end Eigenfunctions

section Degrees

variable [Finite ι] {A : Type*} [AddCommGroup A] [LinearOrder A]
  [IsOrderedAddMonoid A] [Archimedean A]
  {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
  (p : ∀ i, E i → X × X) (d : ι → X → A) (c b : ι → A)
  (hmono : ∀ i j e, d i (p j e).1 ≤ d i (p j e).2)

include hmono

variable {K : Type*} [CommSemiring K] [∀ x, AddCommMonoid (V x)] [∀ x, Module K (V x)]

/-- Suppose every step weakly increases every degree and the gain in `d i` under `i`
is positive on `(c i, b i]`. Assume compactness of the step spaces and lower
semicontinuity of the gains over closed bands `[a, b i]` with `c i < a`.
A simultaneous eigenfunction for commuting local operators with invertible eigenvalues
on a stable set containing the box `d i ≥ b i` extends uniquely to the region
`d i > c i` for all `i`. A single normalized product computes the extension on
each closed box with lower bounds strictly above the walls. -/
theorem exists_eigenfunction_extension_of_isCompact
    (hcompact : ∀ i a, c i < a →
      IsCompact {e | d i (p i e).1 ∈ Icc a (b i)})
    (hlsc : ∀ i a, c i < a →
      LowerSemicontinuousOn (fun e ↦ d i (p i e).2 - d i (p i e).1)
        {e | d i (p i e).1 ∈ Icc a (b i)})
    (hstrict : ∀ i e, d i (p i e).1 ∈ Ioc (c i) (b i) → d i (p i e).1 < d i (p i e).2)
    {U : ι → Module.End K (∀ x, V x)} {α : ι → Kˣ} {f : ∀ x, V x}
    (hloc : ∀ i x, DependsOn (fun u ↦ U i u x) {y | x ~[range (p i)] y})
    (hcomm : ∀ i j, Commute (U i) (U j))
    (hs : ∀ i, SetRel.image (range (p i)) s ⊆ s)
    (hbox : {x | ∀ i, b i ≤ d i x} ⊆ s)
    (hf : ∀ i, ∀ x ∈ s, U i f x = α i • f x) :
    let t := {x | ∀ i, c i < d i x}
    ∃ g : ∀ x, V x, (∀ x ∈ s, g x = f x) ∧ (∀ i, ∀ x ∈ t, U i g x = α i • g x) ∧
      (∀ h : ∀ x, V x, (∀ x ∈ s, h x = f x) → (∀ i, ∀ x ∈ t, U i h x = α i • h x) →
        ∀ x ∈ t, h x = g x) ∧
      ∀ a : ι → A, (∀ i, c i < a i) →
        let box := {x | ∀ i, a i ≤ d i x}
        ∃ w : List ι, w.foldl (fun c i ↦ SetRel.image (range (p i)) c) box ⊆ s ∧
          ∀ x ∈ box, g x = (w.map α).prod⁻¹ • (w.map U).prod f x := by
  let R (i : ι) : SetRel X X := range (p i)
  have stable (a : ι → A) (j : ι) :
      (R j).image {x | ∀ i, a i ≤ d i x} ⊆ {y | ∀ i, a i ≤ d i y} := by
    rintro y ⟨z, hz, e, he⟩ i
    have h := hmono i j e
    rw [he] at h
    exact (hz i).trans h
  have reach (a : ι → A) (ha : ∀ i, c i < a i) :
      ∃ w : List ι, w.foldl (fun b i ↦ (R i).image b) {x | ∀ i, a i ≤ d i x} ⊆ s := by
    obtain ⟨w, hw⟩ := exists_foldl_image_subset_of_isCompact p d a b hmono
      (fun i ↦ hcompact i _ (ha i)) (fun i ↦ hlsc i _ (ha i))
      (fun i e he ↦ hstrict i e (Icc_subset_Ioc_left (ha i) he))
    exact ⟨w, hw.trans hbox⟩
  let t := {x | ∀ i, c i < d i x}
  obtain ⟨g, hg, heig, huniq⟩ := exists_eigenfunction_extension_of_foldl_image_subset
    (t := t) R hloc hcomm hs hf fun x hx ↦
      ⟨{y | ∀ i, d i x ≤ d i y}, fun _ ↦ le_rfl, fun y hy i ↦ (hx i).trans_le (hy i),
        stable (fun i ↦ d i x), reach (fun i ↦ d i x) hx⟩
  refine ⟨g, hg, heig, huniq, fun a ha ↦ ?_⟩
  obtain ⟨w, hw⟩ := reach a ha
  refine ⟨w, hw, fun x hx ↦ ?_⟩
  have h := list_prod_apply_eq_smul_of_foldl_image_subset (U := U) (f := f) (g := g)
    (α := fun i ↦ (α i : K)) R w (fun i _ y _ ↦ hloc i y) (fun i _ ↦ stable a i)
    (fun i _ y hy ↦ heig i y fun j ↦ (ha j).trans_le (hy j)) Subset.rfl
    (fun y hy ↦ (hg y (hw hy)).symm) x hx
  have hcoe : ((w.map α).prod : K) = (w.map fun i ↦ (α i : K)).prod := by
    simpa only [Units.coeHom_apply, List.map_map, Function.comp_def] using
      map_list_prod (Units.coeHom K) (w.map α)
  rw [eq_inv_smul_iff, Units.smul_def, hcoe]
  exact h.symm

end Degrees

section IntegralDegrees

variable [Finite ι] {A : Type*} [AddCommGroupWithOne A] [LinearOrder A]
  [IsOrderedAddMonoid A] [Archimedean A]
  {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
  (p : ∀ i, E i → X × X) (d : ι → X → A) (m : ι → ℤ) (η : ι → A)
  (hη : ∀ i, 0 < η i)
  (hmono : ∀ i j e, d i (p j e).1 ≤ d i (p j e).2)
  (hrigid : ∀ i e, d i (p i e).1 = d i (p i e).2 → ∃ k : ℤ, d i (p i e).1 = k)

include hη hmono hrigid

variable {K : Type*} [CommSemiring K] [∀ x, AddCommMonoid (V x)] [∀ x, Module K (V x)]

/-- **First extension up to the integral walls.** Suppose each correspondence in a finite
family weakly increases every degree, with equality in its own degree only at integers.
For each `i`, let `0 < η i`. For every `a > m i - 1`, assume the space of `i`-steps
starting with `d i` in `[a, m i - η i]` is compact and the gain in `d i` is lower
semicontinuous on it.

A simultaneous eigenfunction for commuting local operators with invertible eigenvalues
on any stable set containing the box `d i ≥ m i - η i` for all `i` extends uniquely to
the region `d i > m i - 1` for all `i`. No slope inequality is used.

For each choice of lower bounds strictly above the walls, a single word carries
the corresponding box into the initial domain and computes the extension on that
box by dividing the product of the operators by the product of the eigenvalues. -/
theorem exists_eigenfunction_extension_of_eq_imp_intCast
    (hcompact : ∀ i a, (m i : A) - 1 < a →
      IsCompact {e | d i (p i e).1 ∈ Icc a (m i - η i)})
    (hlsc : ∀ i a, (m i : A) - 1 < a →
      LowerSemicontinuousOn (fun e ↦ d i (p i e).2 - d i (p i e).1)
        {e | d i (p i e).1 ∈ Icc a (m i - η i)})
    {U : ι → Module.End K (∀ x, V x)} {α : ι → Kˣ} {f : ∀ x, V x}
    (hloc : ∀ i x, DependsOn (fun u ↦ U i u x) {y | x ~[range (p i)] y})
    (hcomm : ∀ i j, Commute (U i) (U j))
    (hs : ∀ i, SetRel.image (range (p i)) s ⊆ s)
    (hbox : {x | ∀ i, (m i : A) - η i ≤ d i x} ⊆ s)
    (hf : ∀ i, ∀ x ∈ s, U i f x = α i • f x) :
    let t := {x | ∀ i, (m i : A) - 1 < d i x}
    ∃ g : ∀ x, V x, (∀ x ∈ s, g x = f x) ∧ (∀ i, ∀ x ∈ t, U i g x = α i • g x) ∧
      (∀ h : ∀ x, V x, (∀ x ∈ s, h x = f x) → (∀ i, ∀ x ∈ t, U i h x = α i • h x) →
        ∀ x ∈ t, h x = g x) ∧
      ∀ a : ι → A, (∀ i, (m i : A) - 1 < a i) →
        let b := {x | ∀ i, a i ≤ d i x}
        ∃ w : List ι, w.foldl (fun c i ↦ SetRel.image (range (p i)) c) b ⊆ s ∧
          ∀ x ∈ b, g x = (w.map α).prod⁻¹ • (w.map U).prod f x := by
  refine exists_eigenfunction_extension_of_isCompact p d (fun i ↦ (m i : A) - 1)
    (fun i ↦ m i - η i) hmono hcompact hlsc ?_ hloc hcomm hs hbox hf
  intro i e he
  exact lt_of_eq_imp_intCast_of_mem_Ioo (hmono i i e) (hrigid i e)
    (Ioc_subset_Ioo_right (sub_lt_self _ (hη i)) he)

end IntegralDegrees

end TauCeti
