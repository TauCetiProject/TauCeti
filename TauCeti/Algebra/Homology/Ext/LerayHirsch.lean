/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Homology.Ext.Coproduct
import TauCeti.CategoryTheory.Abelian.Devissage

/-!
# Leray–Hirsch bases

Let `Φ : C ⥤ D` be an exact functor between abelian categories, `L` an object of `C`, `F` an object
of `D`, and `θᵢ` a family of total Ext classes of `Φ L` with values in `F`. For an object `S` of
`C`, the Leray–Hirsch map `CategoryTheory.Abelian.TotalExt.lerayHirsch`

`⨁ᵢ H*(S, L) ⟶ H*(Φ S, F)`, `(wᵢ) ↦ ∑ᵢ Φ(wᵢ) · θᵢ`,

with `H*` the total Ext groups and `·` the Yoneda product, is defined in
`TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch`. The classes `θᵢ` form a *Leray–Hirsch basis at*
`S` (`CategoryTheory.Abelian.TotalExt.IsLerayHirschBasis`) if this map is bijective. The main
example is restriction `Φ = φ*` from functors `A ⥤ AddCommGrpCat` to functors `C ⥤ AddCommGrpCat`
along a functor `φ : C ⥤ A`, with classes `θᵢ ∈ Ext^{dᵢ}(φ ⋙ L, F)`. There a Leray–Hirsch basis at
`S` says that `H*(φ ⋙ S, F)` is the direct sum of copies of `H*(S, L)`, shifted by the degrees
`dᵢ`, through the classes `θᵢ`; the projective bundle formula is of this shape.

For homogeneous classes `θᵢ ∈ Ext^{dᵢ}(Φ L, F)` the Leray–Hirsch map splits by total degree, and
this file studies it degree by degree.

## Main results

* `CategoryTheory.Abelian.TotalExt.lerayHirschDeg`: the degree-`n` part of the Leray–Hirsch map,
  from the summands `Extᵐ(S, L)` of the `i`-th copy with `m + dᵢ = n` (indexed by
  `TauCeti.LerayHirschIndex`) to `Extⁿ(Φ S, F)`;
  `lerayHirsch_apply_eq_lerayHirschDeg_lerayHirschRegroup` recovers the Leray–Hirsch map from
  these parts, and `lerayHirschDeg_lerayHirschDegPrecomp` and
  `lerayHirschDeg_lerayHirschDegConnecting` are their compatibilities with pull-backs and with the
  connecting maps of short exact sequences. The pull-backs `lerayHirschDegPrecomp` act summand by
  summand, so their kernels and ranges are computed summand by summand
  (`lerayHirschDegPrecomp_eq_zero_iff`, `mem_range_lerayHirschDegPrecomp_iff`), and the summands
  of the connecting maps `lerayHirschDegConnecting` are given by
  `lerayHirschDegConnecting_apply_shift` and `lerayHirschDegConnecting_apply_zero`.
* `CategoryTheory.Abelian.TotalExt.isLerayHirschBasis_iff_forall_bijective_lerayHirschDeg`: the
  `θᵢ` form a Leray–Hirsch basis at `S` exactly when every degree-`n` part is bijective.
* `CategoryTheory.Abelian.TotalExt.lerayHirschDeg_injective_X₃` and
  `CategoryTheory.Abelian.TotalExt.lerayHirschDeg_surjective_X₃`: along short exact sequences, the
  degree-`n` parts satisfy the two halves of the four-lemma step of the dévissage
  `CategoryTheory.Abelian.bijective_of_exists_shortExact`.
* `CategoryTheory.Abelian.TotalExt.isLerayHirschBasis_of_forall_exists_epi`: if every object is a
  quotient of an object at which the `θᵢ` form a Leray–Hirsch basis, they form one at every object.
* `CategoryTheory.Abelian.TotalExt.isLerayHirschBasis_of_isColimit`: if `I` is finite and both
  categories have enough injectives, Leray–Hirsch bases pass to coproducts that `Φ` preserves.

The two halves of the step come from the long exact sequences of `Ext(-, L)` and `Ext(Φ -, F)`
along a short exact sequence, which the degree-`n` parts respect, and the four lemma.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 4D.1 (the
  Leray–Hirsch theorem).
* *Cohomologie `ℓ`-adique et fonctions `L`* (SGA 5), Lecture Notes in Math. 589, Springer, 1977,
  Exposé VII (the projective bundle formula).
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/LerayHirsch.lean` (declarations `New.Variety.IsLerayHirschBasis`,
  `New.Variety.isLerayHirschBasis_of_reprBy`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  definitions are adapted from these declarations and stated for an exact functor between abelian
  categories.
-/

public section

open CategoryTheory Limits DirectSum Function

universe w w' v u v' u'

namespace TauCeti

variable {I : Type*}

/-- The pairs `(i, m)` with `m + dᵢ = n`. They index the summands `Extᵐ(S, L)` of total degree `n`
in the source `⨁ᵢ H*(S, L)` of the Leray–Hirsch map of classes `θᵢ` of degree `dᵢ`, that is, the
source of its degree-`n` part `CategoryTheory.Abelian.TotalExt.lerayHirschDeg`. -/
abbrev LerayHirschIndex (d : I → ℕ) (n : ℕ) : Type _ := {q : (_ : I) × ℕ // q.snd + d q.fst = n}

namespace LerayHirschIndex

variable {d : I → ℕ}

/-- The summand `(i, m + 1)` of total degree `n + 1` above the summand `(i, m)` of total degree
`n`. -/
abbrev shift {n : ℕ} (p : LerayHirschIndex d n) : LerayHirschIndex d (n + 1) :=
  ⟨⟨p.val.fst, p.val.snd + 1⟩, by have := p.property; lia⟩

private lemma shift_injective (n : ℕ) : Function.Injective (shift (d := d) (n := n)) := by
  rintro ⟨⟨i, m⟩, hp⟩ ⟨⟨i', m'⟩, hp'⟩ h
  simp only [shift, Subtype.mk.injEq, Sigma.mk.injEq, heq_eq_eq, Nat.add_right_cancel_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- For finitely many indices `i`, there are finitely many summands `(i, m)` of total degree `n`:
the index `i` determines `m = n - dᵢ`. -/
instance [Finite I] {n : ℕ} : Finite (LerayHirschIndex d n) :=
  Finite.of_injective (fun p : LerayHirschIndex d n ↦ p.val.fst) fun p p' h ↦ by
    obtain ⟨⟨i, m⟩, hp⟩ := p
    obtain ⟨⟨i', m'⟩, hp'⟩ := p'
    obtain rfl : i = i' := h
    obtain rfl : m = m' := by simp only at hp hp'; lia
    rfl

end LerayHirschIndex

end TauCeti

open TauCeti

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {L : C} {F : D} {I : Type*}

section Basis

variable (θ : I → TotalExt.{w'} (Φ.obj L) F)

/-- The classes `θᵢ` form a *Leray–Hirsch basis at* `S` if the Leray–Hirsch map
`⨁ᵢ H*(S, L) ⟶ H*(Φ S, F)` is bijective. -/
def IsLerayHirschBasis (S : C) : Prop :=
  Bijective (lerayHirsch Φ θ S)

/-- The classes `θᵢ` form a Leray–Hirsch basis at `S` exactly when the Leray–Hirsch map at `S` is
bijective. -/
lemma isLerayHirschBasis_iff (S : C) :
    IsLerayHirschBasis Φ θ S ↔ Bijective (lerayHirsch Φ θ S) :=
  Iff.rfl

/-- The finite Leray–Hirsch property at `S` is a Leray–Hirsch basis at `S` together with finiteness
of `H*(S, L)`. -/
lemma isFiniteLerayHirsch_iff_isLerayHirschBasis_and_finite (S : C) :
    IsFiniteLerayHirsch Φ θ S ↔ IsLerayHirschBasis Φ θ S ∧ Finite (TotalExt.{w} S L) :=
  isFiniteLerayHirsch_iff Φ θ S

end Basis

/-! ### The Leray–Hirsch map degree by degree -/

section Degree

variable {d : I → ℕ} [DecidableEq I] (θ : ∀ i, Ext.{w'} (Φ.obj L) F (d i))

/-- On a homogeneous class of degree `m` in the summand of `i`, the Leray–Hirsch map of homogeneous
classes `θᵢ` of degree `dᵢ` is the image of the class under `Φ` composed with `θᵢ`, a class of
degree `m + dᵢ`. -/
lemma lerayHirsch_of_of (S : C) (i : I) {m : ℕ} (x : Ext.{w} S L m) :
    lerayHirsch Φ (fun i ↦ of _ (d i) (θ i)) S (of _ i (of _ m x)) =
      of _ (m + d i) ((x.mapExactFunctor Φ).comp (θ i) rfl) := by
  rw [lerayHirsch_of, map_of, comp_of_of]

/-- The degree-`n` part `⨁_{m + dᵢ = n} Extᵐ(S, L) ⟶ Extⁿ(Φ S, F)` of the Leray–Hirsch map, on the
summands `(i, m)` of total degree `n`. The Leray–Hirsch map is bijective exactly when all these
parts are
(`CategoryTheory.Abelian.TotalExt.isLerayHirschBasis_iff_forall_bijective_lerayHirschDeg`). -/
noncomputable def lerayHirschDeg (S : C) (n : ℕ) :
    (⨁ p : LerayHirschIndex d n, Ext.{w} S L p.val.snd) →+ Ext.{w'} (Φ.obj S) F n :=
  toAddMonoid fun p ↦ ((θ p.val.fst).postcomp (Φ.obj S) p.property).comp
    (Φ.mapExtAddHom S L p.val.snd)

/-- On the summand `(i, m)` with `m + dᵢ = n`, the degree-`n` part of the Leray–Hirsch map sends a
class `x ∈ Extᵐ(S, L)` to its image under `Φ` composed with `θᵢ`. -/
@[simp]
lemma lerayHirschDeg_of (S : C) (n : ℕ) (p : LerayHirschIndex d n)
    (x : Ext.{w} S L p.val.snd) :
    lerayHirschDeg Φ θ S n (of _ p x) = (x.mapExactFunctor Φ).comp (θ p.val.fst) p.property := by
  simp [lerayHirschDeg]

/-- Pull-back along `α : X ⟶ Y` on the source of the degree-`n` part of the Leray–Hirsch map,
summand by summand: on the summand `(i, m)` it is `Ext.mk₀ α` composed with `Extᵐ(Y, L)`. -/
noncomputable def lerayHirschDegPrecomp (d : I → ℕ) {X Y : C} (α : X ⟶ Y) (n : ℕ) :
    (⨁ p : LerayHirschIndex d n, Ext.{w} Y L p.val.snd) →+
      ⨁ p : LerayHirschIndex d n, Ext.{w} X L p.val.snd :=
  DirectSum.map fun p ↦ (Ext.mk₀ α).precomp L (zero_add p.val.snd)

/-- Pull-back along `α` sends the class `x ∈ Extᵐ(Y, L)` in the summand `(i, m)` to the class
`Ext.mk₀ α` composed with `x` in the same summand. -/
@[simp]
lemma lerayHirschDegPrecomp_of (d : I → ℕ) {X Y : C} (α : X ⟶ Y) (n : ℕ)
    (p : LerayHirschIndex d n) (x : Ext.{w} Y L p.val.snd) :
    lerayHirschDegPrecomp d α n (of _ p x) = of _ p ((Ext.mk₀ α).comp x (zero_add _)) :=
  DirectSum.map_of _ _ _

omit [DecidableEq I] in
/-- The summand `(i, m)` of the pull-back of `a` along `α` is the pull-back of the summand `(i, m)`
of `a`. -/
@[simp]
lemma lerayHirschDegPrecomp_apply (d : I → ℕ) {X Y : C} (α : X ⟶ Y) (n : ℕ)
    (a : ⨁ p : LerayHirschIndex d n, Ext.{w} Y L p.val.snd) (p : LerayHirschIndex d n) :
    lerayHirschDegPrecomp d α n a p = (Ext.mk₀ α).comp (a p) (zero_add _) :=
  DirectSum.map_apply _ _ _

omit [DecidableEq I] in
/-- The pull-back of `a` along `α` vanishes exactly when the pull-back of every summand of `a`
does. -/
lemma lerayHirschDegPrecomp_eq_zero_iff {X Y : C} (α : X ⟶ Y) (n : ℕ)
    (a : ⨁ p : LerayHirschIndex d n, Ext.{w} Y L p.val.snd) :
    lerayHirschDegPrecomp d α n a = 0 ↔ ∀ p, (Ext.mk₀ α).comp (a p) (zero_add _) = 0 := by
  simp [DirectSum.ext_iff]

omit [DecidableEq I] in
/-- A family `a` of classes at `X` is a pull-back along `α : X ⟶ Y` exactly when each of its
summands is: every summand `a p ∈ Extᵐ(X, L)` is `Ext.mk₀ α` composed with some class in
`Extᵐ(Y, L)`. -/
lemma mem_range_lerayHirschDegPrecomp_iff {X Y : C} (α : X ⟶ Y) (n : ℕ)
    (a : ⨁ p : LerayHirschIndex d n, Ext.{w} X L p.val.snd) :
    a ∈ Set.range (lerayHirschDegPrecomp d α n) ↔
      ∀ p, ∃ x, (Ext.mk₀ α).comp x (zero_add _) = a p := by
  rw [← AddMonoidHom.coe_range, SetLike.mem_coe, lerayHirschDegPrecomp, DirectSum.range_map]
  simp [AddSubgroup.mem_pi, Ext.bilinearComp_apply_apply]

/-- The degree-`n` part of the Leray–Hirsch map is natural: for `α : X ⟶ Y`, the part at `X` after
pulling back along `α` is the part at `Y` followed by pulling back along `Φ α`. -/
lemma lerayHirschDeg_lerayHirschDegPrecomp {X Y : C} (α : X ⟶ Y) (n : ℕ)
    (a : ⨁ p : LerayHirschIndex d n, Ext.{w} Y L p.val.snd) :
    lerayHirschDeg Φ θ X n (lerayHirschDegPrecomp d α n a) =
      (Ext.mk₀ (Φ.map α)).comp (lerayHirschDeg Φ θ Y n a) (zero_add n) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Ext.comp_add]
  | of p x =>
    rw [lerayHirschDegPrecomp_of, lerayHirschDeg_of, lerayHirschDeg_of, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc _ _ _ (zero_add _) p.property (by lia)]

/-- The connecting maps `Extᵐ(X₁, L) ⟶ Extᵐ⁺¹(X₃, L)` of a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, from the summands of total degree `n` of the source of the degree-`n` part
of the Leray–Hirsch map at `X₁` to the summands of total degree `n + 1` at `X₃`: the summand
`(i, m)` goes to the summand `(i, m + 1)`. -/
noncomputable def lerayHirschDegConnecting {S : ShortComplex C} (hS : S.ShortExact) (d : I → ℕ)
    (n : ℕ) :
    (⨁ p : LerayHirschIndex d n, Ext.{w} S.X₁ L p.val.snd) →+
      ⨁ p : LerayHirschIndex d (n + 1), Ext.{w} S.X₃ L p.val.snd :=
  toAddMonoid fun p ↦
    (of (fun p : LerayHirschIndex d (n + 1) ↦ Ext.{w} S.X₃ L p.val.snd)
      (LerayHirschIndex.shift p)).comp
      (hS.extClass.precomp L (add_comm 1 p.val.snd))

/-- On the summand `(i, m)`, the connecting map is the product with the extension class of the
short exact sequence, landing in the summand `(i, m + 1)`. -/
@[simp]
lemma lerayHirschDegConnecting_of {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (p : LerayHirschIndex d n) (x : Ext.{w} S.X₁ L p.val.snd) :
    lerayHirschDegConnecting hS d n (of _ p x) =
      of _ (LerayHirschIndex.shift p) (hS.extClass.comp x (add_comm 1 p.val.snd)) := by
  simp [lerayHirschDegConnecting, Ext.bilinearComp_apply_apply]

/-- The summand `(i, m + 1)` of the connecting map applied to `a` is the product of the extension
class of the short exact sequence with the summand `(i, m)` of `a`. -/
@[simp]
lemma lerayHirschDegConnecting_apply_shift {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (a : ⨁ p : LerayHirschIndex d n, Ext.{w} S.X₁ L p.val.snd) (p : LerayHirschIndex d n) :
    lerayHirschDegConnecting hS d n a (LerayHirschIndex.shift p) =
      hS.extClass.comp (a p) (add_comm 1 p.val.snd) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Ext.comp_add]
  | of p' x =>
    rw [lerayHirschDegConnecting_of]
    by_cases h : p' = p
    · subst h
      simp
    · rw [of_eq_of_ne _ _ _ ((LerayHirschIndex.shift_injective n).ne (Ne.symm h)),
        of_eq_of_ne _ _ _ (Ne.symm h), Ext.comp_zero]

/-- The summands `(i, 0)` of total degree `n + 1` of the connecting map applied to `a` vanish: the
connecting maps raise the degree `m` of `Extᵐ(-, L)`. -/
@[simp]
lemma lerayHirschDegConnecting_apply_zero {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (a : ⨁ p : LerayHirschIndex d n, Ext.{w} S.X₁ L p.val.snd) (i : I) (h : 0 + d i = n + 1) :
    lerayHirschDegConnecting hS d n a ⟨⟨i, 0⟩, h⟩ = 0 := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | of p' x =>
    rw [lerayHirschDegConnecting_of, of_eq_of_ne]
    intro h'
    have := congrArg (fun q : LerayHirschIndex d (n + 1) ↦ q.val.snd) h'
    simp at this

/-- The degree-`n` part of the Leray–Hirsch map commutes with the connecting maps: along a short
exact sequence, the part of degree `n + 1` at `X₃` after the connecting map is the part of degree
`n` at `X₁` followed by the product with the extension class of the image of the sequence under
`Φ`. -/
lemma lerayHirschDeg_lerayHirschDegConnecting {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (a : ⨁ p : LerayHirschIndex d n, Ext.{w} S.X₁ L p.val.snd) :
    lerayHirschDeg Φ θ S.X₃ (n + 1) (lerayHirschDegConnecting hS d n a) =
      (hS.map_of_exact Φ).extClass.comp (lerayHirschDeg Φ θ S.X₁ n a) (add_comm 1 n) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Ext.comp_add]
  | of p x =>
    rw [lerayHirschDegConnecting_of, lerayHirschDeg_of, lerayHirschDeg_of, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass,
      Ext.comp_assoc _ _ _ (add_comm 1 p.val.snd) p.property (by have := p.property; lia)]

omit [DecidableEq I] in
/-- Exactness of `Ext(S.X₃, -) ⟶ Ext(S.X₂, -) ⟶ Ext(S.X₁, -)` on the summands of total degree
`n`. -/
private lemma exact_degPrecomp_degPrecomp {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (lerayHirschDegPrecomp (L := L) d S.g n) (lerayHirschDegPrecomp d S.f n) := by
  intro y
  rw [lerayHirschDegPrecomp_eq_zero_iff, mem_range_lerayHirschDegPrecomp_iff]
  refine ⟨fun hy p ↦ Ext.contravariant_sequence_exact₂ hS L (y p) (hy p), fun h p ↦ ?_⟩
  obtain ⟨x, hx⟩ := h p
  rw [← hx, Ext.mk₀_comp_mk₀_assoc, S.zero, Ext.mk₀_zero, Ext.zero_comp]

/-- Exactness of the long exact sequence at `Ext(S.X₁, -)`, on the summands of total degree `n`. -/
private lemma exact_degPrecomp_degConnecting {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (lerayHirschDegPrecomp (L := L) d S.f n) (lerayHirschDegConnecting hS d n) := by
  intro y
  rw [DirectSum.ext_iff, mem_range_lerayHirschDegPrecomp_iff]
  simp only [DirectSum.zero_apply]
  refine ⟨fun hy p ↦ ?_, fun h p' ↦ ?_⟩
  · have := hy (LerayHirschIndex.shift p)
    rw [lerayHirschDegConnecting_apply_shift] at this
    exact Ext.contravariant_sequence_exact₁ hS L (y p) _ this
  · obtain ⟨⟨i, _ | m⟩, hp⟩ := p'
    · exact lerayHirschDegConnecting_apply_zero hS n y i hp
    · obtain ⟨x, hx⟩ := h ⟨⟨i, m⟩, by simp only at hp; lia⟩
      exact (lerayHirschDegConnecting_apply_shift hS n y ⟨⟨i, m⟩, _⟩).trans
        (by rw [← hx, hS.extClass_comp_assoc])

/-- Exactness of the long exact sequence at `Ext(S.X₃, -)`, on the summands of total degree
`n + 1`. -/
private lemma exact_degConnecting_degPrecomp {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (lerayHirschDegConnecting (L := L) hS d n)
      (lerayHirschDegPrecomp d S.g (n + 1)) := by
  have := hS.epi_g
  intro y
  rw [lerayHirschDegPrecomp_eq_zero_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · -- The components of positive degree of `y` come from the connecting map, and those of
    -- degree `0` vanish.
    obtain ⟨x, hx⟩ : DFinsupp.comapDomain _ (LerayHirschIndex.shift_injective n) y ∈
        (DirectSum.map fun p : LerayHirschIndex d n ↦
          hS.extClass.precomp L (add_comm 1 p.val.snd)).range := by
      rw [DirectSum.range_map]
      exact fun p _ ↦
        Ext.contravariant_sequence_exact₃ hS L _ (hy (LerayHirschIndex.shift p)) (add_comm 1 _)
    refine ⟨x, ?_⟩
    ext ⟨⟨i, _ | m⟩, hp⟩
    · rw [lerayHirschDegConnecting_apply_zero]
      exact (Ext.precomp_mk₀_injective_of_epi L S.g
        ((hy ⟨⟨i, 0⟩, hp⟩).trans (Ext.comp_zero (Ext.mk₀ S.g) L 0 0 (zero_add 0)).symm)).symm
    · have := DFunLike.congr_fun hx ⟨⟨i, m⟩, by simp only at hp; lia⟩
      rw [DirectSum.map_apply, DFinsupp.comapDomain_apply, Ext.bilinearComp_apply_apply] at this
      exact (lerayHirschDegConnecting_apply_shift hS n x _).trans this
  · rintro ⟨x, rfl⟩ ⟨⟨i, _ | m⟩, hp⟩
    · rw [lerayHirschDegConnecting_apply_zero]
      exact Ext.comp_zero _ _ _ _ (zero_add 0)
    · rw [lerayHirschDegConnecting_apply_shift hS n x ⟨⟨i, m⟩, by simp only at hp; lia⟩,
        hS.comp_extClass_assoc]

omit [DecidableEq I] in
/-- In total degree `0`, pull-back along the epimorphism of a short exact sequence is injective. -/
private lemma degPrecomp_injective_zero {S : ShortComplex C} (hS : S.ShortExact) :
    Function.Injective (lerayHirschDegPrecomp (L := L) d S.g 0) := by
  have := hS.epi_g
  refine (DirectSum.map_injective _).2 fun p ↦ ?_
  obtain ⟨⟨i, m⟩, hp⟩ := p
  obtain rfl : m = 0 := by simp only at hp; lia
  exact Ext.precomp_mk₀_injective_of_epi L S.g

/-- The injectivity half of the dévissage step for the degree-`n` parts of the Leray–Hirsch map, in
the form of the hypothesis `hinj` of `TauCeti.bijectiveUpTo_succ_of_injective_of_surjective`: for a
short exact
sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, if the parts of degree `m < n` are bijective at `X₁` and `X₂` and
the part of degree `n` is injective at `X₂`, then the part of degree `n` is injective at `X₃`. -/
lemma lerayHirschDeg_injective_X₃ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (h₁ : ∀ m < n, Bijective (lerayHirschDeg Φ θ S.X₁ m))
    (h₂ : ∀ m < n, Bijective (lerayHirschDeg Φ θ S.X₂ m))
    (hi : Function.Injective (lerayHirschDeg Φ θ S.X₂ n)) :
    Function.Injective (lerayHirschDeg Φ θ S.X₃ n) := by
  cases n with
  | zero =>
    have hc : (Ext.mk₀ (Φ.map S.g)).precomp F (zero_add 0) ∘ lerayHirschDeg Φ θ S.X₃ 0 =
        lerayHirschDeg Φ θ S.X₂ 0 ∘ lerayHirschDegPrecomp d S.g 0 :=
      funext fun a ↦ (lerayHirschDeg_lerayHirschDegPrecomp Φ θ S.g 0 a).symm
    exact Function.Injective.of_comp (hc ▸ hi.comp (degPrecomp_injective_zero hS))
  | succ n =>
    exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
      (lerayHirschDegPrecomp d S.f n) (lerayHirschDegConnecting hS d n)
      (lerayHirschDegPrecomp d S.g (n + 1))
      ((Ext.mk₀ (Φ.map S.f)).precomp F (zero_add n))
      ((hS.map_of_exact Φ).extClass.precomp F (add_comm 1 n))
      ((Ext.mk₀ (Φ.map S.g)).precomp F (zero_add (n + 1)))
      (lerayHirschDeg Φ θ S.X₂ n) (lerayHirschDeg Φ θ S.X₁ n) (lerayHirschDeg Φ θ S.X₃ (n + 1))
      (lerayHirschDeg Φ θ S.X₂ (n + 1))
      (AddMonoidHom.ext fun a ↦ (lerayHirschDeg_lerayHirschDegPrecomp Φ θ S.f n a).symm)
      (AddMonoidHom.ext fun a ↦ (lerayHirschDeg_lerayHirschDegConnecting Φ θ hS n a).symm)
      (AddMonoidHom.ext fun a ↦ (lerayHirschDeg_lerayHirschDegPrecomp Φ θ S.g (n + 1) a).symm)
      (exact_degPrecomp_degConnecting hS n) (exact_degConnecting_degPrecomp hS n)
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' (hS.map_of_exact Φ) F n (n + 1) (add_comm 1 n)))
      (h₂ n (by lia)).2 (h₁ n (by lia)).1 hi

/-- The surjectivity half of the dévissage step for the degree-`n` parts of the Leray–Hirsch map, in
the form of the hypothesis `hsurj` of `TauCeti.bijectiveUpTo_succ_of_injective_of_surjective`: for a
short exact
sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, if the parts of degree `m < n` are bijective at `X₁`, the part of
degree `n` is injective at `X₁`, and the parts of degree `m ≤ n` are bijective at `X₂`, then the
part of degree `n` is surjective at `X₃`. -/
lemma lerayHirschDeg_surjective_X₃ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (h₁ : ∀ m < n, Bijective (lerayHirschDeg Φ θ S.X₁ m))
    (hi : Function.Injective (lerayHirschDeg Φ θ S.X₁ n))
    (h₂ : ∀ m ≤ n, Bijective (lerayHirschDeg Φ θ S.X₂ m)) :
    Surjective (lerayHirschDeg Φ θ S.X₃ n) := by
  cases n with
  | zero =>
    have : Epi (Φ.map S.g) := (hS.map_of_exact Φ).epi_g
    intro y
    obtain ⟨a, ha⟩ := (h₂ 0 le_rfl).2 ((Ext.mk₀ (Φ.map S.g)).comp y (zero_add 0))
    have hf : lerayHirschDegPrecomp d S.f 0 a = 0 := hi (by
      rw [lerayHirschDeg_lerayHirschDegPrecomp, ha, Ext.mk₀_comp_mk₀_assoc, ← Φ.map_comp, S.zero,
        Φ.map_zero, Ext.mk₀_zero, Ext.zero_comp, map_zero])
    obtain ⟨b, rfl⟩ := (exact_degPrecomp_degPrecomp hS 0 a).1 hf
    exact ⟨b, Ext.precomp_mk₀_injective_of_epi F (Φ.map S.g)
      ((lerayHirschDeg_lerayHirschDegPrecomp Φ θ S.g 0 b).symm.trans ha)⟩
  | succ n =>
    exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
      (lerayHirschDegConnecting hS d n) (lerayHirschDegPrecomp d S.g (n + 1))
      (lerayHirschDegPrecomp d S.f (n + 1))
      ((hS.map_of_exact Φ).extClass.precomp F (add_comm 1 n))
      ((Ext.mk₀ (Φ.map S.g)).precomp F (zero_add (n + 1)))
      ((Ext.mk₀ (Φ.map S.f)).precomp F (zero_add (n + 1)))
      (lerayHirschDeg Φ θ S.X₁ n) (lerayHirschDeg Φ θ S.X₃ (n + 1))
      (lerayHirschDeg Φ θ S.X₂ (n + 1)) (lerayHirschDeg Φ θ S.X₁ (n + 1))
      (AddMonoidHom.ext fun a ↦ (lerayHirschDeg_lerayHirschDegConnecting Φ θ hS n a).symm)
      (AddMonoidHom.ext fun a ↦ (lerayHirschDeg_lerayHirschDegPrecomp Φ θ S.g (n + 1) a).symm)
      (AddMonoidHom.ext fun a ↦ (lerayHirschDeg_lerayHirschDegPrecomp Φ θ S.f (n + 1) a).symm)
      (exact_degPrecomp_degPrecomp hS (n + 1))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₃' (hS.map_of_exact Φ) F n (n + 1) (add_comm 1 n)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₂' (hS.map_of_exact Φ) F (n + 1)))
      (h₁ n (by lia)).2 (h₂ (n + 1) le_rfl).2 hi

/-- The regrouping of `⨁ᵢ ⨁ₘ Extᵐ(S, L)` by total degree `m + dᵢ`, which is the source of the
Leray–Hirsch map written as the direct sum over `n` of the sources of its degree-`n` parts. -/
noncomputable def lerayHirschRegroup (d : I → ℕ) (S : C) :
    (⨁ _ : I, TotalExt.{w} S L) ≃+ ⨁ (n : ℕ) (p : LerayHirschIndex d n), Ext.{w} S L p.val.snd :=
  -- After uncurrying, this is `DirectSum.sigmaFiberAddEquiv` for the total degree
  -- `(i, m) ↦ m + dᵢ`, spelled out because that equivalence needs both index types in one
  -- universe, while `(_ : I) × ℕ` lives in the universe of `I` and `ℕ` in `Type`.
  (sigmaCurryEquiv (δ := fun (_ : I) (m : ℕ) ↦ Ext.{w} S L m)).symm.trans
    ((equivCongrLeft (Equiv.sigmaFiberEquiv fun q : (_ : I) × ℕ ↦ q.snd + d q.fst).symm).trans
      (sigmaCurryEquiv (δ := fun (n : ℕ) (p : LerayHirschIndex d n) ↦ Ext.{w} S L p.val.snd)))

/-- The regrouping sends the class `x ∈ Extᵐ(S, L)` in the copy of `i` to the summand `(i, m)` of
total degree `m + dᵢ`. -/
@[simp]
lemma lerayHirschRegroup_of_of (S : C) (i : I) (m : ℕ) (x : Ext.{w} S L m) :
    lerayHirschRegroup d S (of _ i (of _ m x)) = of _ (m + d i) (of _ ⟨⟨i, m⟩, rfl⟩ x) := by
  let k : (n : ℕ) × LerayHirschIndex d n := ⟨m + d i, ⟨⟨i, m⟩, rfl⟩⟩
  have h : (sigmaCurryEquiv (δ := fun (_ : I) (m : ℕ) ↦ Ext.{w} S L m)).symm (of _ i (of _ m x)) =
      of (fun q : (_ : I) × ℕ ↦ Ext.{w} S L q.snd) ⟨i, m⟩ x :=
    (AddEquiv.symm_apply_eq _).2
      (sigmaCurry_of (δ := fun (_ : I) (m : ℕ) ↦ Ext.{w} S L m) ⟨i, m⟩ x).symm
  rw [lerayHirschRegroup, AddEquiv.trans_apply, h]
  exact (congrArg sigmaCurry (equivCongrLeft_of (β := fun q : (_ : I) × ℕ ↦ Ext.{w} S L q.snd)
    (h := (Equiv.sigmaFiberEquiv _).symm) k x)).trans
    (sigmaCurry_of (δ := fun (n : ℕ) (p : LerayHirschIndex d n) ↦ Ext.{w} S L p.val.snd) k x)

/-- The Leray–Hirsch map is the sum of its parts of each total degree. -/
lemma lerayHirsch_eq_map_lerayHirschDeg (S : C) :
    lerayHirsch Φ (fun i ↦ of _ (d i) (θ i)) S =
      (DirectSum.map (lerayHirschDeg Φ θ S)).comp (lerayHirschRegroup d S).toAddMonoidHom := by
  ext i m x
  simp [lerayHirschDeg]

/-- The degree-`n` component of the Leray–Hirsch map on `y` is its degree-`n` part on the summands
of `y` of total degree `n`. -/
lemma lerayHirsch_apply_eq_lerayHirschDeg_lerayHirschRegroup (S : C)
    (y : ⨁ _ : I, TotalExt.{w} S L) (n : ℕ) :
    lerayHirsch Φ (fun i ↦ of _ (d i) (θ i)) S y n =
      lerayHirschDeg Φ θ S n (lerayHirschRegroup d S y n) := by
  rw [lerayHirsch_eq_map_lerayHirschDeg]
  simp

/-- The classes `θᵢ` form a Leray–Hirsch basis at `S` exactly when every degree-`n` part of the
Leray–Hirsch map is bijective. -/
lemma isLerayHirschBasis_iff_forall_bijective_lerayHirschDeg (S : C) :
    IsLerayHirschBasis Φ (fun i ↦ of _ (d i) (θ i)) S ↔
      ∀ n, Bijective (lerayHirschDeg Φ θ S n) := by
  rw [isLerayHirschBasis_iff, lerayHirsch_eq_map_lerayHirschDeg, AddMonoidHom.coe_comp,
    AddEquiv.coe_toAddMonoidHom, Bijective.of_comp_iff _ (lerayHirschRegroup d S).bijective]
  simp only [Bijective, DirectSum.map_injective, DirectSum.map_surjective, forall_and]

end Degree

/-! ### Leray–Hirsch bases from presenting objects -/

section Presentation

variable {d : I → ℕ} (θ : ∀ i, Ext.{w'} (Φ.obj L) F (d i))

/-- **Leray–Hirsch dévissage.** If every object of `C` is a quotient of an object at which the
classes `θᵢ ∈ Ext^{dᵢ}(Φ L, F)` form a Leray–Hirsch basis, then they form a Leray–Hirsch basis at
every object. -/
theorem isLerayHirschBasis_of_forall_exists_epi
    (h : ∀ X : C, ∃ (Q : C) (p : Q ⟶ X), Epi p ∧
      IsLerayHirschBasis Φ (fun i ↦ of _ (d i) (θ i)) Q) (S : C) :
    IsLerayHirschBasis Φ (fun i ↦ of _ (d i) (θ i)) S := by
  classical
  rw [isLerayHirschBasis_iff_forall_bijective_lerayHirschDeg]
  refine bijective_of_exists_shortExact (f := fun X n ↦ lerayHirschDeg Φ θ X n)
    (fun hS _ h₂ h₁ ↦ bijectiveUpTo_succ_of_injective_of_surjective
      (fun n h₁ h₂ hi ↦ lerayHirschDeg_injective_X₃ Φ θ hS n h₁ h₂ hi)
      (fun n h₁ hi h₂ ↦ lerayHirschDeg_surjective_X₃ Φ θ hS n h₁ hi h₂) h₂ h₁)
    (fun X ↦ ?_) S
  obtain ⟨Q, p, hp, hQ⟩ := h X
  exact ⟨ShortComplex.mk (kernel.ι p) p (kernel.condition p),
    { exact := ShortComplex.exact_kernel p }, rfl,
    (isLerayHirschBasis_iff_forall_bijective_lerayHirschDeg Φ θ Q).1 hQ⟩

/-- For finitely many classes `θᵢ`, and abelian categories with enough injectives, Leray–Hirsch
bases pass to coproducts preserved by `Φ`: if the `θᵢ` form a Leray–Hirsch basis at every `Xⱼ`,
they form one at `∐ⱼ Xⱼ`. -/
theorem isLerayHirschBasis_of_isColimit [Finite I] [EnoughInjectives C] [EnoughInjectives D]
    {J : Type*} {X : J → C} {c : Cofan X} (hc : IsColimit c)
    [PreservesColimit (Discrete.functor X) Φ]
    (h : ∀ j, IsLerayHirschBasis Φ (fun i ↦ of _ (d i) (θ i)) (X j)) :
    IsLerayHirschBasis Φ (fun i ↦ of _ (d i) (θ i)) c.pt := by
  classical
  have hX := fun j ↦ (isLerayHirschBasis_iff_forall_bijective_lerayHirschDeg Φ θ (X j)).1 (h j)
  rw [isLerayHirschBasis_iff_forall_bijective_lerayHirschDeg]
  intro n
  -- In degree `n`, restriction to the summands identifies both sides of the degree-`n` part of
  -- the Leray–Hirsch map at `∐ⱼ Xⱼ` with products over `j`, compatibly with the maps at the `Xⱼ`;
  -- the finiteness of `I` lets the direct sum over `I` commute with these products.
  let eB := Ext.coproductAddEquiv (isColimitCofanMkObjOfIsColimit Φ X c.inj hc) F n
  let R : (⨁ p : LerayHirschIndex d n, Ext.{w} c.pt L p.val.snd) →
      ∀ j, ⨁ p : LerayHirschIndex d n, Ext.{w} (X j) L p.val.snd :=
    fun a j ↦ lerayHirschDegPrecomp d (c.inj j) n a
  have hcomm :
      eB ∘ lerayHirschDeg Φ θ c.pt n = (fun b j ↦ lerayHirschDeg Φ θ (X j) n (b j)) ∘ R := by
    funext a j
    simp only [Function.comp_apply, eB, R, Ext.coproductAddEquiv_apply, cofan_mk_inj,
      lerayHirschDeg_lerayHirschDegPrecomp]
  have hR : Bijective R := by
    refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
    · ext p
      refine (Ext.coproductAddEquiv hc L _).injective (funext fun j ↦ ?_)
      have := DFunLike.congr_fun (congrFun hab j) p
      rwa [lerayHirschDegPrecomp_apply, lerayHirschDegPrecomp_apply,
        ← Ext.coproductAddEquiv_apply hc,
        ← Ext.coproductAddEquiv_apply hc] at this
    · -- The finiteness of `I` makes the direct sum over the summands of degree `n` a product.
      have := Fintype.ofFinite (LerayHirschIndex d n)
      refine ⟨(addEquivProd fun p : LerayHirschIndex d n ↦ Ext.{w} c.pt L p.val.snd).symm
        fun p ↦ (Ext.coproductAddEquiv hc L _).symm fun j ↦ b j p, funext fun j ↦ ?_⟩
      ext p
      exact Ext.mk₀_comp_coproductAddEquiv_symm hc L _ (fun j ↦ b j p) j
  refine (Bijective.of_comp_iff' eB.bijective _).1 ?_
  rw [hcomm]
  exact (Bijective.piMap fun j ↦ hX j n).comp hR

end Presentation

end CategoryTheory.Abelian.TotalExt
