/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Int.Interval
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Order.SuccPred.Int

/-!
# Split maps between (co)products, and cokernels of maps between coproducts

## Products of split epimorphisms are split

A product `Limits.Pi.map p : ∏ᶜ f ⟶ ∏ᶜ g` of split epimorphisms `p b : f b ⟶ g b`, indexed by a
type of any size, is a split epimorphism, with section the product of the sections
(`TauCeti.isSplitEpi_piMap`). Unlike `CategoryTheory.Limits.Pi.map_epi`, this needs no finiteness
and no biproducts; it is how products of skyscraper presheaves are shown to be flasque.

## Naturality of the coproduct comparison

For a functor `G`, the comparison map `sigmaComparison G f : ∐ (G ∘ f) ⟶ G (∐ f)` is natural with
respect to maps of families: it commutes with `Sigma.map p` on both sides
(`TauCeti.sigmaComparison_map_sigmaMap`). Mathlib states the analogous fact for `Sigma.desc`.

## Reindexing a coproduct along an injection is split

Let `X : I → C` be a family of objects of a category with zero morphisms, and let `f : J → I` be
injective.  When both coproducts exist, reindexing along `f` gives a map
`∐ (fun j ↦ X (f j)) ⟶ ∐ X`, and this file shows that it is a split monomorphism
(`TauCeti.isSplitMono_sigmaMap'`): the retraction sends the summand indexed by `f j` back to the
one indexed by `j`, and kills the summands indexed outside the range of `f`.  The index types may
live in any universes, and no other coproducts are needed.

Mathlib's `CategoryTheory.Limits.MonoCoprod.mono_map'_of_injective` proves the same map is a
monomorphism in a category satisfying `MonoCoprod`; the splitting below needs zero morphisms
instead, and is the stronger statement in the situations where both apply.

Dually, reindexing a product `∏ X ⟶ ∏ (fun j ↦ X (f j))` along an injective `f` is a split
epimorphism (`TauCeti.isSplitEpi_piMap'`): the section extends by zero on the factors indexed
outside the range of `f`.

Chain complexes built as coproducts over a set of simplices, singular or simplicial, get their
degreewise splittings this way: for a pair of spaces the singular simplices of the subspace form a
subset of those of the ambient space, so the short exact sequence of chains of the pair is split in
each degree, and therefore stays exact after applying a contravariant `Hom(-, M)`.

## The kernel of the codiagonal

Let `R` be an object of a preadditive category, and let `ι` be a type with a
distinguished element `i₀`.  The codiagonal `Sigma.desc (fun _ ↦ 𝟙 R) : ∐ (fun _ : ι ↦ R) ⟶ R`,
the identity on every summand, is a split epimorphism with section the inclusion of the summand
`i₀`, and its kernel is the coproduct of the summands indexed by `i ≠ i₀`, embedded through the
differences `ι_i - ι_{i₀}` of coproduct inclusions (`TauCeti.sigmaιSubι`).  The short complex
`∐_{i ≠ i₀} R ⟶ ∐_ι R ⟶ R` is split (`TauCeti.sigmaDescIdSplitting`), which identifies the kernel
of the codiagonal with `∐_{i ≠ i₀} R` (`TauCeti.kernelSigmaDescIdIso`).

Reduced homology in degree zero is the kernel of an augmentation of this form, so this identifies
it with a coproduct indexed by the path components other than that of a chosen basepoint.

## Cokernels commute with coproducts

In a category with zero morphisms, let `f i : X i ⟶ Y i` be a family of morphisms with cokernels
`c i`, and let `g : ∐ X ⟶ ∐ Y` be the morphism between coproducts induced by the `f i`.  A cokernel
of `g` is then a coproduct of the cokernels `c i`, with legs induced by the coproduct inclusions
(`TauCeti.isColimitCofanMkCokernelCofork`).  The relative chains of a pair are the cokernel of the
map from the chains of the subspace to those of the ambient space, so this is how additivity
passes from absolute to relative chains.

## `𝟙 - τ` on a coproduct over a free `ℤ`-set is split

Let `e` be a permutation of a type `S`, and suppose some height `h : S → ℤ` satisfies
`h (e s) = h s + 1`, so that `e` generates a free action of `ℤ` on `S`.  On a coproduct
`⨁_S R` of copies of one object of a preadditive category, let `t` send the summand of `s` to the
summand of `e s`.  Then `𝟙 - t` is a split monomorphism (`TauCeti.isSplitMono_id_sub`).  The
retraction `TauCeti.shiftRetraction` telescopes along each orbit, from height `0` to the summand
at hand.  This is why the chains of an infinite cyclic cover inject into themselves under
`𝟙 - τ_*`, for the deck transformation `τ`.

## Coproducts of families with finite support

In a category with zero morphisms and finite coproducts, a family of objects indexed by an
arbitrary type has a coproduct as soon as only finitely many of its objects are nonzero
(`TauCeti.hasCoproduct_of_finite_setOf_not_isZero`): the coproduct of the nonzero objects is a
coproduct of the whole family. This is how a bounded complex has coproducts over the infinitely
many degrees in a residue class, as used by its periodic compression.

## Coproducts with a single non-initial summand, reindexing, and iterated decompositions

If every summand of a coproduct other than the one indexed by `i` is an initial object, the
inclusion of the summand `i` is an isomorphism (`Cofan.IsColimit.isIso_inj_of_isInitial`). This
computes a Day convolution of symmetric sequences with a symmetric sequence concentrated in level
zero, whose wedge decomposition has a single summand that is not the point. Dually, if every factor
of a product other than the one indexed by `i` is terminal, the projection onto the factor `i` is
an isomorphism (`Fan.IsLimit.isIso_proj_of_isTerminal`).

Reindexing a colimit cofan along an equivalence of index types and summand isomorphisms yields a
colimit cofan (`Cofan.isColimitOfEquiv`), and a cofan whose summands each decompose as coproducts
is a colimit whenever the resulting sigma-indexed cofan is a colimit
(`Cofan.isColimitOfIsColimitSigma`, converse to `Cofan.isColimitTrans`). Dually, a limit fan
reindexed along an equivalence and factor isomorphisms is a limit fan (`Fan.isLimitOfEquiv`), and a
fan whose factors each decompose as products is a limit whenever the resulting sigma-indexed fan is
a limit (`Fan.isLimitOfIsLimitSigma`).
Initial summands can be dropped from a coproduct. Restricting a colimit cofan to a set of indices
outside of which every summand is initial gives a colimit cofan
(`Cofan.isColimitRestrictOfIsInitial`). In particular the coproduct of `X ∘ f`, for an injective
`f`, is that of `X` when the summands outside the range of `f` are initial
(`Sigma.compIsoOfInjectiveOfIsInitial`). So a category with an initial object and coproducts indexed
by `J` has coproducts indexed by any type which embeds in `J`
(`hasCoproductsOfShape_of_injective`), for instance binary coproducts if it has coproducts indexed
by `ℕ`. Dually, the product of `X ∘ f` is that of `X` when the factors outside the range of `f` are
terminal (`Pi.compIsoOfInjectiveOfIsTerminal`).

A morphism `Sigma.desc F` out of a coproduct is an isomorphism exactly when the morphism out of
the coproduct of the family reindexed along an equivalence of index types is
(`Sigma.isIso_desc_comp_equiv_iff`), since the two differ by the isomorphism `Sigma.reindex`.

## Finite partial sums of projections onto summands

In a preadditive category, the endomorphism `∑ j ∈ t, Sigma.π g j ≫ Sigma.ι g j` of a coproduct
`∐ g` is the identity on each summand indexed by `t` (`Sigma.ι_comp_sum_π_comp_ι`). Since a vector
of a coproduct of modules or representations lies in finitely many summands, this computes it as the
finite sum of its components.

## Reindexing the map out of a coproduct

For an equivalence `e : β ≃ α` and a family `π a : X a ⟶ B`, the map out of `∐ (X ∘ e)` induced
by `fun b ↦ π (e b)` is Mathlib's reindexing isomorphism `Sigma.reindex e X` followed by
`Sigma.desc π` (`Sigma.reindex_hom_comp_desc`). In particular one of these maps out of a coproduct
is an epimorphism if and only if the other is (`Sigma.epi_desc_reindex_iff`), which transports joint
epimorphy of a finite family to a family indexed by `Fin n`.
-/

public section

open CategoryTheory Limits

namespace TauCeti

section PiMap

variable {C : Type*} [Category* C] {β : Type*} {f g : β → C} [HasProduct f] [HasProduct g]

/-- A product of split epimorphisms is a split epimorphism, with section the product of the
sections. -/
instance isSplitEpi_piMap (p : ∀ b, f b ⟶ g b) [∀ b, IsSplitEpi (p b)] :
    IsSplitEpi (Limits.Pi.map p) :=
  IsSplitEpi.mk' { section_ := Limits.Pi.map fun b ↦ section_ (p b), id := by ext; simp }

end PiMap

section SigmaComparison

variable {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {β : Type*} {f g : β → C}
  [HasCoproduct f] [HasCoproduct g] [HasCoproduct fun b ↦ G.obj (f b)]
  [HasCoproduct fun b ↦ G.obj (g b)]

/-- The comparison map `∐ (G ∘ f) ⟶ G (∐ f)` is natural with respect to maps of families. -/
@[reassoc]
theorem sigmaComparison_map_sigmaMap (p : ∀ b, f b ⟶ g b) :
    sigmaComparison G f ≫ G.map (Limits.Sigma.map p) =
      Limits.Sigma.map (fun b ↦ G.map (p b)) ≫ sigmaComparison G g :=
  Sigma.hom_ext _ _ fun b ↦ by
    rw [ι_comp_sigmaComparison_assoc, ← G.map_comp, Sigma.ι_map, Sigma.ι_map_assoc, G.map_comp,
      ι_comp_sigmaComparison]

end SigmaComparison

section Reindex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {I J : Type*}

open scoped Classical in
/-- Reindexing a coproduct along an injective map of index types is a split monomorphism. -/
theorem isSplitMono_sigmaMap' (X : I → C) (f : J → I) (hf : Function.Injective f)
    [HasCoproduct X] [HasCoproduct fun j ↦ X (f j)] :
    IsSplitMono (Sigma.map' f fun j ↦ 𝟙 (X (f j))) :=
  IsSplitMono.mk'
    { retraction := Sigma.desc fun i ↦
        if h : i ∈ Set.range f then
          eqToHom (congrArg X h.choose_spec).symm ≫ Sigma.ι (fun j ↦ X (f j)) h.choose
        else 0
      id := by
        refine Sigma.hom_ext _ _ fun j ↦ ?_
        have h : f j ∈ Set.range f := ⟨j, rfl⟩
        have hj : h.choose = j := hf h.choose_spec
        rw [← Category.assoc, Sigma.ι_comp_map', Category.id_comp, Sigma.ι_comp_desc,
          dite_eq_left h, Category.comp_id]
        exact Sigma.eqToHom_comp_ι (fun j ↦ X (f j)) hj }

open scoped Classical in
/-- Reindexing a product along an injective map of index types is a split epimorphism. -/
theorem isSplitEpi_piMap' (X : I → C) (f : J → I) (hf : Function.Injective f)
    [HasProduct X] [HasProduct fun j ↦ X (f j)] :
    IsSplitEpi (Pi.map' f fun j ↦ 𝟙 (X (f j))) :=
  IsSplitEpi.mk'
    { section_ := Pi.lift fun i ↦
        if h : i ∈ Set.range f then
          Pi.π (fun j ↦ X (f j)) h.choose ≫ eqToHom (congrArg X h.choose_spec)
        else 0
      id := by
        refine Pi.hom_ext _ _ fun j ↦ ?_
        have h : f j ∈ Set.range f := ⟨j, rfl⟩
        have hj : h.choose = j := hf h.choose_spec
        simp only [Category.assoc, Pi.map'_comp_π, Category.comp_id,
          Pi.lift_comp_π, dite_eq_left h, Category.id_comp]
        exact Pi.π_comp_eqToHom (fun j ↦ X (f j)) hj }

end Reindex

noncomputable section Codiagonal

variable {C : Type*} [Category* C] [Preadditive C] (R : C) {ι : Type*} (i₀ : ι)
  [HasCoproduct fun _ : ι ↦ R] [HasCoproduct fun _ : {i // i ≠ i₀} ↦ R]

/-- The morphism `∐_{i ≠ i₀} R ⟶ ∐_ι R` whose component at `i` is the difference `ι_i - ι_{i₀}`
of coproduct inclusions.  It is a kernel of the codiagonal `∐_ι R ⟶ R`
(`TauCeti.isKernelSigmaιSubι`). -/
def sigmaιSubι : (∐ fun _ : {i // i ≠ i₀} ↦ R) ⟶ ∐ fun _ : ι ↦ R :=
  Sigma.desc fun i ↦ Sigma.ι (fun _ : ι ↦ R) i.val - Sigma.ι (fun _ : ι ↦ R) i₀

@[reassoc (attr := simp)]
lemma ι_sigmaιSubι (i : {i // i ≠ i₀}) :
    Sigma.ι (fun _ : {i // i ≠ i₀} ↦ R) i ≫ sigmaιSubι R i₀ =
      Sigma.ι (fun _ : ι ↦ R) i.val - Sigma.ι (fun _ : ι ↦ R) i₀ :=
  Sigma.ι_comp_desc _ _

/-- The differences of coproduct inclusions are killed by the codiagonal. -/
@[reassoc (attr := simp)]
lemma sigmaιSubι_desc_id : sigmaιSubι R i₀ ≫ Sigma.desc (fun _ ↦ 𝟙 R) = 0 := by
  ext i
  simp [Preadditive.sub_comp]

open scoped Classical in
/-- The retraction of `TauCeti.sigmaιSubι`: the identity on the summands indexed by `i ≠ i₀` and
zero on the summand indexed by `i₀`. -/
def sigmaιSubιRetraction : (∐ fun _ : ι ↦ R) ⟶ ∐ fun _ : {i // i ≠ i₀} ↦ R :=
  Sigma.desc fun i ↦ if h : i = i₀ then 0 else Sigma.ι (fun _ : {i // i ≠ i₀} ↦ R) ⟨i, h⟩

@[reassoc (attr := simp)]
lemma ι_sigmaιSubιRetraction_of_ne {i : ι} (h : i ≠ i₀) :
    Sigma.ι (fun _ : ι ↦ R) i ≫ sigmaιSubιRetraction R i₀ =
      Sigma.ι (fun _ : {i // i ≠ i₀} ↦ R) ⟨i, h⟩ := by
  simp [sigmaιSubιRetraction, h]

@[reassoc (attr := simp)]
lemma ι_sigmaιSubιRetraction_self :
    Sigma.ι (fun _ : ι ↦ R) i₀ ≫ sigmaιSubιRetraction R i₀ = 0 := by
  simp [sigmaιSubιRetraction]

/-- The short complex `∐_{i ≠ i₀} R ⟶ ∐_ι R ⟶ R` formed by the differences of coproduct
inclusions and the codiagonal. -/
abbrev sigmaDescIdShortComplex : ShortComplex C :=
  ShortComplex.mk (sigmaιSubι R i₀) (Sigma.desc fun _ ↦ 𝟙 R) (sigmaιSubι_desc_id R i₀)

/-- The short complex `∐_{i ≠ i₀} R ⟶ ∐_ι R ⟶ R` is split: the inclusion of the summand `i₀`
sections the codiagonal, and `TauCeti.sigmaιSubιRetraction` retracts the differences. -/
def sigmaDescIdSplitting : (sigmaDescIdShortComplex R i₀).Splitting where
  r := sigmaιSubιRetraction R i₀
  s := Sigma.ι (fun _ : ι ↦ R) i₀
  f_r := by
    ext ⟨i, hi⟩
    simp [Preadditive.sub_comp, hi]
  s_g := by simp
  id := by
    ext i
    by_cases h : i = i₀
    · subst h
      simp
    · simp [Preadditive.comp_add, h]

/-- The differences of coproduct inclusions form a kernel of the codiagonal: a morphism killed by
the codiagonal lifts through the retraction `TauCeti.sigmaιSubιRetraction`.  Unlike
`CategoryTheory.ShortComplex.Splitting.fIsKernel`, this needs no zero object. -/
def isKernelSigmaιSubι :
    IsLimit (KernelFork.ofι (sigmaιSubι R i₀) (sigmaιSubι_desc_id R i₀)) :=
  KernelFork.IsLimit.ofι _ _ (fun x _ ↦ x ≫ (sigmaDescIdSplitting R i₀).r)
    (fun x hx ↦ by
      -- `r ≫ f + g ≫ s = 𝟙`, and `x ≫ g = 0` kills the second summand.
      simpa [Preadditive.comp_add, reassoc_of% hx] using x ≫= (sigmaDescIdSplitting R i₀).id)
    (fun x _ m hm ↦ by
      -- `f ≫ r = 𝟙`, so `m = m ≫ f ≫ r = x ≫ r`.
      simpa [← hm] using m ≫= (sigmaDescIdSplitting R i₀).f_r.symm)

/-- The kernel of the codiagonal `∐_ι R ⟶ R` is the coproduct of the copies of `R` indexed by
`i ≠ i₀`. -/
def kernelSigmaDescIdIso [HasKernel (Sigma.desc fun _ : ι ↦ 𝟙 R)] :
    kernel (Sigma.desc fun _ : ι ↦ 𝟙 R) ≅ ∐ fun _ : {i // i ≠ i₀} ↦ R :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel _) (isKernelSigmaιSubι R i₀)

@[reassoc (attr := simp)]
lemma kernelSigmaDescIdIso_inv_ι [HasKernel (Sigma.desc fun _ : ι ↦ 𝟙 R)] :
    (kernelSigmaDescIdIso R i₀).inv ≫ kernel.ι (Sigma.desc fun _ : ι ↦ 𝟙 R) =
      sigmaιSubι R i₀ :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

end Codiagonal

section Cokernel

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {X Y : ι → C}
  {f : ∀ i, X i ⟶ Y i} {c : ∀ i, CokernelCofork (f i)} (hc : ∀ i, IsColimit (c i))
  {cX : Cofan X} (hX : IsColimit cX) {cY : Cofan Y} (hY : IsColimit cY) {g : cX.pt ⟶ cY.pt}
  (hg : ∀ i, cX.inj i ≫ g = f i ≫ cY.inj i) {c' : CokernelCofork g} (hc' : IsColimit c')
  (φ : ∀ i, (c i).pt ⟶ c'.pt) (hφ : ∀ i, (c i).π ≫ φ i = cY.inj i ≫ c'.π)

include hX hg in
private lemma comp_cofanDesc_eq_zero (s : Cofan fun i ↦ (c i).pt) :
    g ≫ Cofan.IsColimit.desc hY (fun i ↦ (c i).π ≫ s.inj i) = 0 :=
  Cofan.IsColimit.hom_ext hX _ _ fun i ↦ by
    rw [reassoc_of% (hg i), Cofan.IsColimit.fac, CokernelCofork.condition_assoc, zero_comp,
      comp_zero]

include hX hg hφ in
/-- **Cokernels commute with coproducts.**  Let `f i : X i ⟶ Y i` be a family of morphisms with
cokernels `c i`, and let `g : ∐ X ⟶ ∐ Y` be the morphism between coproducts induced by the `f i`.
Then a cokernel `c'` of `g` is the coproduct of the cokernels `c i`, with legs the maps
`φ i : (c i).pt ⟶ c'.pt` induced by the coproduct inclusions `Y i ⟶ ∐ Y`. -/
def isColimitCofanMkCokernelCofork : IsColimit (Cofan.mk c'.pt φ) :=
  Cofan.IsColimit.mk _
    (fun s ↦ hc'.desc (CokernelCofork.ofπ _ (comp_cofanDesc_eq_zero hX hY hg s)))
    (fun s i ↦ Cofork.IsColimit.hom_ext (hc i) <| by
      rw [cofan_mk_inj, reassoc_of% (hφ i), Cofork.IsColimit.π_desc, Cofork.π_ofπ,
        Cofan.IsColimit.fac])
    (fun s m hm ↦ Cofork.IsColimit.hom_ext hc' <| Cofan.IsColimit.hom_ext hY _ _ fun i ↦ by
      rw [Cofork.IsColimit.π_desc, Cofork.π_ofπ, Cofan.IsColimit.fac, ← reassoc_of% (hφ i), ← hm,
        cofan_mk_inj])

end Cokernel

noncomputable section Shift

variable {C : Type*} [Category* C] [Preadditive C] {S : Type*} {R : C}
  {c : Cofan fun _ : S ↦ R} (hc : IsColimit c) (e : Equiv.Perm S) (h : S → ℤ)

/-- The telescoping retraction of `𝟙 - e_*` on a coproduct `⨁_S R`, for a permutation `e` of `S`
raising a height `h : S → ℤ` by one.  On the summand of `s`, at height `m = h s`, it is
`∑_{m ≤ k < 0} ι_{e^(k - m) s} - ∑_{0 ≤ k < m} ι_{e^(k - m) s}`: for `m < 0` the sum of the summands
at heights `m, …, -1` of the `e`-orbit of `s`, and for `m ≥ 0` minus the sum of those at heights
`0, …, m - 1` (see `TauCeti.id_sub_comp_shiftRetraction`). -/
def shiftRetraction : c.pt ⟶ c.pt :=
  Cofan.IsColimit.desc hc fun s ↦
    ∑ k ∈ Finset.Ico (h s) 0, c.inj ((e ^ (k - h s)) s) -
      ∑ k ∈ Finset.Ico 0 (h s), c.inj ((e ^ (k - h s)) s)

/-- The telescoping retraction on the summand of `s`. -/
@[reassoc (attr := simp)]
lemma inj_shiftRetraction (s : S) :
    c.inj s ≫ shiftRetraction hc e h =
      ∑ k ∈ Finset.Ico (h s) 0, c.inj ((e ^ (k - h s)) s) -
        ∑ k ∈ Finset.Ico 0 (h s), c.inj ((e ^ (k - h s)) s) :=
  Cofan.IsColimit.fac hc _ s

variable {e h}

/-- The telescoping retraction is a left inverse of `𝟙 - t`, where `t` moves the summand of `s` to
the summand of `e s`, as soon as `e` raises the height `h` by one. -/
@[reassoc]
theorem id_sub_comp_shiftRetraction (hh : ∀ s, h (e s) = h s + 1) {t : c.pt ⟶ c.pt}
    (ht : ∀ s, c.inj s ≫ t = c.inj (e s)) :
    (𝟙 c.pt - t) ≫ shiftRetraction hc e h = 𝟙 c.pt := by
  refine Cofan.IsColimit.hom_ext hc _ _ fun s ↦ ?_
  -- Both summands are indexed by the orbit of `s`, through `k ↦ e ^ (k - h s) s`.
  have he : ∀ k : ℤ, (e ^ (k - (h s + 1))) (e s) = (e ^ (k - h s)) s := fun k ↦ by
    rw [← Equiv.Perm.mul_apply, ← zpow_add_one]
    congr 2
    omega
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, reassoc_of% ht,
    inj_shiftRetraction, inj_shiftRetraction, Category.comp_id]
  simp only [hh, he]
  -- The two sums for `e s` differ from those for `s` only in the term `k = h s`, which is `s`.
  rcases lt_or_ge (h s) 0 with hs | hs
  · rw [Finset.Ico_eq_empty_of_le hs.le, Finset.Ico_eq_empty_of_le (by omega : 0 ≥ h s + 1),
      ← Finset.insert_Ico_add_one_left_eq_Ico hs, Finset.sum_insert (by simp)]
    simp
  · rw [Finset.Ico_eq_empty_of_le hs, Finset.Ico_eq_empty_of_le (by omega : h s + 1 ≥ 0),
      ← Finset.insert_Ico_right_eq_Ico_add_one hs, Finset.sum_insert (by simp)]
    simp

include hc in
/-- On a coproduct `⨁_S R`, the endomorphism `𝟙 - t`, where `t` moves the summand of `s` to the
summand of `e s`, is a split monomorphism as soon as some height `h : S → ℤ` is raised by one
by `e`.  Such a height exists exactly when `e` generates a free action of `ℤ` on `S`. -/
theorem isSplitMono_id_sub (hh : ∀ s, h (e s) = h s + 1) {t : c.pt ⟶ c.pt}
    (ht : ∀ s, c.inj s ≫ t = c.inj (e s)) :
    IsSplitMono (𝟙 c.pt - t) :=
  IsSplitMono.mk' ⟨shiftRetraction hc e h, id_sub_comp_shiftRetraction hc hh ht⟩

end Shift

section FiniteSupport

universe v

/-- The nonzero summands of a coproduct are indexed by a type small in the morphism
universe, since their coordinate idempotents are distinct endomorphisms of the coproduct. -/
theorem small_setOf_not_isZero_of_hasCoproduct {C : Type*} [Category.{v} C]
    [HasZeroMorphisms C] {J : Type*} (X : J → C)
    [HasCoproduct X] : Small.{v} {j // ¬ IsZero (X j)} := by
  classical
  refine small_of_injective (f := fun j : {j // ¬ IsZero (X j)} ↦
    Sigma.π X j.val ≫ Sigma.ι X j.val) ?_
  intro i j hij
  apply Subtype.ext
  by_contra hne
  apply i.property
  apply (IsZero.iff_id_eq_zero _).2
  have h := congrArg (fun f ↦ Sigma.ι X i.val ≫ f ≫ Sigma.π X i.val) hij
  simpa [Sigma.ι_π_of_ne_assoc X hne] using h

variable {C : Type*} [Category* C] [HasFiniteCoproducts C]

/-- A family of objects which are zero outside a finite set of indices has a coproduct in a
category with finite coproducts: the coproduct of its finitely many nonzero terms. -/
theorem hasCoproduct_of_finite_setOf_not_isZero {J : Type*} (f : J → C)
    (hf : {j | ¬IsZero (f j)}.Finite) : HasCoproduct f := by
  let s := {j | ¬IsZero (f j)}
  have : Finite s := hf
  classical
  -- The summands outside `s` are zero objects, so each has a unique map to the coproduct.
  refine ⟨⟨Cofan.mk (∐ fun j : s ↦ f j)
    (fun j ↦ if h : j ∈ s then Sigma.ι (fun j : s ↦ f j) ⟨j, h⟩
      else ((not_not.1 h) : IsZero (f j)).to_ _),
    Cofan.IsColimit.mk _ (fun t ↦ Sigma.desc fun j : s ↦ t.inj j) (fun t j ↦ ?_)
      (fun t m hm ↦ ?_)⟩⟩
  · by_cases h : j ∈ s
    · simp [h]
    · simpa only [dite_eq_right h] using (not_not.1 h).eq_of_src _ _
  · refine Sigma.hom_ext (f := fun j : s ↦ f j) _ _ fun j ↦ ?_
    simpa [j.property] using hm j

end FiniteSupport

end TauCeti

namespace CategoryTheory.Limits.Cofan

/-- Reindexing a colimit cofan along an equivalence of index types and summand isomorphisms yields
a colimit cofan. -/
def isColimitOfEquiv {C : Type*} [Category* C] {S J : Type*} {Q : S → C} {P : J → C}
    (c : Cofan P) (hc : IsColimit c) (e : S ≃ J) (iso : ∀ s, Q s ≅ P (e s)) :
    IsColimit (Cofan.mk c.pt fun s ↦ (iso s).hom ≫ c.inj (e s)) :=
  IsColimit.ofIsoColimit
    ((IsColimit.precomposeHomEquiv (Discrete.natIso fun ⟨s⟩ ↦ iso s) _).symm
      ((Cofan.isColimitEquivOfEquiv e c) hc))
    (Cofan.ext (Iso.refl _) fun _ ↦ Category.comp_id _)

/-- **Initial summands can be dropped from a coproduct.** If `c` is a colimit cofan of a family
`X : ι → C` and `X i` is initial for every `i ∉ S`, then the legs of `c` indexed by `S` still
exhibit its point as a coproduct. -/
noncomputable def isColimitRestrictOfIsInitial {C : Type*} [Category* C] {ι : Type*} {X : ι → C}
    (c : Cofan X) (hc : IsColimit c) (S : Set ι) (hS : ∀ i ∉ S, IsInitial (X i)) :
    IsColimit (Cofan.mk (f := fun i : S ↦ X i) c.pt fun i ↦ c.inj i) := by
  classical
  refine Cofan.IsColimit.mk _
    (fun t ↦ Cofan.IsColimit.desc hc fun i ↦ if h : i ∈ S then t.inj ⟨i, h⟩ else (hS i h).to _)
    (fun t i ↦ (Cofan.IsColimit.fac hc _ i.val).trans (by simp [i.property]))
    (fun t m hm ↦ Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_)
  rw [Cofan.IsColimit.fac hc]
  by_cases h : i ∈ S
  · simp only [h, ↓reduceDIte]
    exact hm ⟨i, h⟩
  · exact (hS i h).hom_ext _ _

/-- Converse to `Cofan.isColimitTrans`: if each `X a` is a coproduct of `Y a` via `π a` and the
composite family `p ↦ π p.1 p.2 ≫ c.inj p.1` exhibits `c.pt` as a coproduct over `Σ a, β a`, then
`c` is a colimit cofan. -/
def isColimitOfIsColimitSigma {C : Type*} [Category* C] {α : Type*} {β : α → Type*} {X : α → C}
    (c : Cofan X) {Y : ∀ a, β a → C} (π : ∀ a b, Y a b ⟶ X a)
    (hs : ∀ a, IsColimit (Cofan.mk (X a) (π a)))
    (htot : IsColimit (Cofan.mk (f := fun p : Σ a, β a ↦ Y p.1 p.2) c.pt
      (fun p ↦ π p.1 p.2 ≫ c.inj p.1))) : IsColimit c :=
  Cofan.IsColimit.mk _
    (fun t ↦ Cofan.IsColimit.desc htot fun p : Σ a, β a ↦ π p.1 p.2 ≫ t.inj p.1)
    (fun t a ↦ Cofan.IsColimit.hom_ext (hs a) _ _ fun b ↦ by
      dsimp only [cofan_mk_inj]; rw [← Category.assoc]
      exact Cofan.IsColimit.fac htot (fun p : Σ a, β a ↦ π p.1 p.2 ≫ t.inj p.1) ⟨a, b⟩)
    (fun t m hm ↦ Cofan.IsColimit.hom_ext htot _ _ fun ⟨a, b⟩ ↦ by
      dsimp only [mk_pt, cofan_mk_inj]; rw [Category.assoc, hm]
      exact (Cofan.IsColimit.fac htot (fun p : Σ a, β a ↦ π p.1 p.2 ≫ t.inj p.1) ⟨a, b⟩).symm)

namespace IsColimit

/-- If every summand of a coproduct other than the one indexed by `i` is initial, then the
inclusion of the summand `i` is an isomorphism. -/
lemma isIso_inj_of_isInitial {C : Type*} [Category* C] {ι : Type*} {X : ι → C} {c : Cofan X}
    (hc : IsColimit c) (i : ι) (h : ∀ j, j ≠ i → IsInitial (X j)) : IsIso (c.inj i) := by
  classical
  refine ⟨desc hc fun j ↦ if hj : j = i then eqToHom (by rw [hj]) else (h j hj).to _,
    by simp [fac], hom_ext hc _ _ fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    simp [fac_assoc]
  · exact (h j hj).hom_ext _ _

end IsColimit

end CategoryTheory.Limits.Cofan

namespace CategoryTheory.Limits

/-- A category with an initial object and coproducts indexed by `J` has coproducts indexed by any
type `K` which embeds in `J`: extend a family by the initial object. -/
theorem hasCoproductsOfShape_of_injective {C : Type*} [Category* C]
    [HasInitial C] {J K : Type*} [HasCoproductsOfShape J C] {f : K → J}
    (hf : Function.Injective f) : HasCoproductsOfShape K C := by
  have h (X : K → C) : HasCoproduct X := by
    let Y : J → C := Function.extend f X fun _ ↦ ⊥_ C
    have : HasCoproduct fun j : Set.range f ↦ Y j :=
      ⟨_, Cofan.isColimitRestrictOfIsInitial _ (coproductIsCoproduct Y) (Set.range f) fun j hj ↦
        initialIsInitial.ofIso (eqToIso (Function.extend_apply' X (fun _ ↦ ⊥_ C) j hj).symm)⟩
    exact hasCoproduct_of_equiv_of_iso (fun j : Set.range f ↦ Y j) X (Equiv.ofInjective f hf)
      fun k ↦ eqToIso (hf.extend_apply X (fun _ ↦ ⊥_ C) k).symm
  exact ⟨fun F ↦ have := h (F.obj ∘ Discrete.mk); hasColimit_of_iso Discrete.natIsoFunctor⟩

end CategoryTheory.Limits

namespace CategoryTheory.Limits.Fan

/-- Reindexing a limit fan along an equivalence of index types and factor isomorphisms yields a
limit fan. This is the dual of `CategoryTheory.Limits.Cofan.isColimitOfEquiv`. -/
def isLimitOfEquiv {C : Type*} [Category* C] {S J : Type*} {Q : S → C} {P : J → C}
    (c : Fan P) (hc : IsLimit c) (e : S ≃ J) (iso : ∀ s, Q s ≅ P (e s)) :
    IsLimit (Fan.mk c.pt fun s ↦ c.proj (e s) ≫ (iso s).inv) :=
  IsLimit.ofIsoLimit
    ((IsLimit.postcomposeHomEquiv (Discrete.natIso fun ⟨s⟩ ↦ (iso s).symm) _).symm
      ((Fan.isLimitEquivOfEquiv e c) hc))
    (Fan.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm)

/-- Converse to `CategoryTheory.Limits.Fan.IsLimit.prod` over a sigma type: if each `X a` is a
product of `Y a` via `π a` and the composite family `p ↦ c.proj p.1 ≫ π p.1 p.2` exhibits `c.pt` as
a product over `Σ a, β a`, then `c` is a limit fan. This is the dual of
`CategoryTheory.Limits.Cofan.isColimitOfIsColimitSigma`. -/
def isLimitOfIsLimitSigma {C : Type*} [Category* C] {α : Type*} {β : α → Type*} {X : α → C}
    (c : Fan X) {Y : ∀ a, β a → C} (π : ∀ a b, X a ⟶ Y a b)
    (hs : ∀ a, IsLimit (Fan.mk (X a) (π a)))
    (htot : IsLimit (Fan.mk (f := fun p : Σ a, β a ↦ Y p.1 p.2) c.pt
      (fun p ↦ c.proj p.1 ≫ π p.1 p.2))) : IsLimit c :=
  Fan.IsLimit.mk _
    (fun t ↦ Fan.IsLimit.lift htot fun p : Σ a, β a ↦ t.proj p.1 ≫ π p.1 p.2)
    (fun t a ↦ Fan.IsLimit.hom_ext (hs a) _ _ fun b ↦ by
      dsimp only [fan_mk_proj]; rw [Category.assoc]
      exact Fan.IsLimit.fac htot (fun p : Σ a, β a ↦ t.proj p.1 ≫ π p.1 p.2) ⟨a, b⟩)
    (fun t m hm ↦ Fan.IsLimit.hom_ext htot _ _ fun ⟨a, b⟩ ↦ by
      dsimp only [mk_pt, fan_mk_proj]; rw [← Category.assoc, hm]
      exact (Fan.IsLimit.fac htot (fun p : Σ a, β a ↦ t.proj p.1 ≫ π p.1 p.2) ⟨a, b⟩).symm)

namespace IsLimit

/-- If every factor of a product other than the one indexed by `i` is terminal, then the
projection onto the factor `i` is an isomorphism. This is the dual of
`CategoryTheory.Limits.Cofan.IsColimit.isIso_inj_of_isInitial`. -/
lemma isIso_proj_of_isTerminal {C : Type*} [Category* C] {ι : Type*} {X : ι → C} {c : Fan X}
    (hc : IsLimit c) (i : ι) (h : ∀ j, j ≠ i → IsTerminal (X j)) : IsIso (c.proj i) := by
  classical
  refine ⟨lift hc fun j ↦ if hj : j = i then eqToHom (by rw [hj]) else (h j hj).from _,
    hom_ext hc _ _ fun j ↦ ?_, by simp [fac]⟩
  by_cases hj : j = i
  · subst hj
    simp [fac]
  · exact (h j hj).hom_ext _ _

end IsLimit

end CategoryTheory.Limits.Fan

namespace CategoryTheory.Limits.Sigma

/-- Reindex a finite coproduct in a specified index universe, preserving the injections. -/
theorem exists_fintype_sigma_iso_reindex.{w} {C : Type*} [Category* C] [HasFiniteCoproducts C]
    {ι : Type*} [Finite ι] (X : ι → C) :
    ∃ (κ : Type w) (_ : Fintype κ) (e : κ ≃ ι) (iso : ∐ (X ∘ e) ≅ ∐ X),
      ∀ j, Sigma.ι (X ∘ e) j ≫ iso.hom = Sigma.ι X (e j) := by
  let e : ULift.{w} (Fin (Nat.card ι)) ≃ ι := Equiv.ulift.trans (Finite.equivFin ι).symm
  exact ⟨_, inferInstance, e, Sigma.reindex e X, Sigma.ι_reindex_hom _ _⟩

section Subtype

variable {C : Type*} [Category* C] {α : Type*} (X : α → C) (p : α → Prop)
  [HasCoproduct X] [HasCoproduct fun a : Subtype p ↦ X a.val]
  (he : ∀ a, ¬ p a → IsInitial (X a))

/-- Omitting initial summands does not change a coproduct. -/
noncomputable def subtypeIsoOfIsInitial : (∐ fun a : Subtype p ↦ X a.val) ≅ ∐ X :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso
    (Cofan.isColimitRestrictOfIsInitial _ (coproductIsCoproduct X) {a | p a} he)

@[reassoc (attr := simp)]
lemma ι_subtypeIsoOfIsInitial_hom (a : Subtype p) :
    Sigma.ι (fun b : Subtype p ↦ X b.val) a ≫ (subtypeIsoOfIsInitial X p he).hom =
      Sigma.ι X a.val :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ (Discrete.mk a)

@[reassoc (attr := simp)]
lemma ι_subtypeIsoOfIsInitial_inv (a : Subtype p) :
    Sigma.ι X a.val ≫ (subtypeIsoOfIsInitial X p he).inv =
      Sigma.ι (fun b : Subtype p ↦ X b.val) a := by
  rw [Iso.comp_inv_eq, ι_subtypeIsoOfIsInitial_hom]

end Subtype

section Injective

variable {C : Type*} [Category* C] {α β : Type*} (X : α → C) {f : β → α}
  (hf : Function.Injective f) [HasCoproduct X] [HasCoproduct (X ∘ f)]
  (he : ∀ a, a ∉ Set.range f → IsInitial (X a))

/-- Extending a family along an injective map by initial objects does not change its coproduct:
the coproduct of `X ∘ f` is that of `X` when every `X a` with `a` outside the range of `f` is
initial. -/
noncomputable def compIsoOfInjectiveOfIsInitial : ∐ (X ∘ f) ≅ ∐ X :=
  haveI : HasCoproduct fun a : Set.range f ↦ X a.val :=
    hasCoproduct_of_equiv_of_iso (X ∘ f) _ (Equiv.ofInjective f hf).symm fun a ↦
      eqToIso (by rw [Function.comp_apply, Equiv.apply_ofInjective_symm hf])
  Sigma.whiskerEquiv (f := X ∘ f) (g := fun a : Set.range f ↦ X a.val) (Equiv.ofInjective f hf)
      (fun b ↦ eqToIso (by rw [Equiv.ofInjective_apply, Function.comp_apply])) ≪≫
    subtypeIsoOfIsInitial X (· ∈ Set.range f) he

@[reassoc (attr := simp)]
lemma ι_compIsoOfInjectiveOfIsInitial_hom (b : β) :
    Sigma.ι (X ∘ f) b ≫ (compIsoOfInjectiveOfIsInitial X hf he).hom = Sigma.ι X (f b) := by
  simp [compIsoOfInjectiveOfIsInitial]

@[reassoc (attr := simp)]
lemma ι_compIsoOfInjectiveOfIsInitial_inv (b : β) :
    Sigma.ι X (f b) ≫ (compIsoOfInjectiveOfIsInitial X hf he).inv = Sigma.ι (X ∘ f) b := by
  rw [Iso.comp_inv_eq, ι_compIsoOfInjectiveOfIsInitial_hom]

end Injective

/-- On the summands indexed by `t`, the endomorphism `∑ j ∈ t, π_j ≫ ι_j` of a coproduct in a
preadditive category is the identity. -/
@[reassoc]
theorem ι_comp_sum_π_comp_ι {C : Type*} [Category* C] [Preadditive C] {β : Type*}
    [DecidableEq β] (g : β → C) [HasCoproduct g] {t : Finset β} {i : β} (hi : i ∈ t) :
    Sigma.ι g i ≫ ∑ j ∈ t, Sigma.π g j ≫ Sigma.ι g j = Sigma.ι g i := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hj
    rw [Sigma.ι_π_of_ne_assoc _ (Ne.symm hj), zero_comp]

section Reindex

variable {C : Type*} [Category* C] {α β : Type*} (e : β ≃ α) {B : C} {X : α → C}
  (π : (a : α) → X a ⟶ B) [HasCoproduct X] [HasCoproduct (X ∘ e)]

/-- Reindexing a coproduct along an equivalence and then mapping out of it by `Sigma.desc π` is
the map out of the reindexed coproduct induced by the reindexed family. -/
@[reassoc (attr := simp)]
theorem reindex_hom_comp_desc :
    (Sigma.reindex e X).hom ≫ Sigma.desc π = Sigma.desc (f := X ∘ e) fun b ↦ π (e b) := by
  ext b
  simp only [Sigma.ι_reindex_hom_assoc, Sigma.ι_comp_desc]

/-- The map out of a coproduct induced by a family reindexed along an equivalence is an
epimorphism if and only if the map induced by the original family `π` is. -/
theorem epi_desc_reindex_iff :
    Epi (Sigma.desc (f := X ∘ e) fun b ↦ π (e b)) ↔ Epi (Sigma.desc π) := by
  rw [← reindex_hom_comp_desc, epi_comp_iff_of_epi]

end Reindex

/-- A morphism out of a coproduct given by a family of morphisms is an isomorphism exactly when the
morphism out of the coproduct of the family reindexed along an equivalence of index types is. -/
theorem isIso_desc_comp_equiv_iff {C : Type*} [Category* C] {β γ : Type*} (e : β ≃ γ)
    {X : γ → C} [HasCoproduct X] [HasCoproduct (X ∘ e)] {Y : C} (F : ∀ c, X c ⟶ Y) :
    IsIso (Sigma.desc (f := X ∘ e) fun b ↦ F (e b)) ↔ IsIso (Sigma.desc F) := by
  rw [← reindex_hom_comp_desc, isIso_comp_left_iff]

end CategoryTheory.Limits.Sigma

namespace CategoryTheory.Limits.Pi

section Injective

variable {C : Type*} [Category* C] {α β : Type*} (X : α → C) {f : β → α}
  (hf : Function.Injective f) [HasProduct X] [HasProduct (X ∘ f)]
  (ht : ∀ a, a ∉ Set.range f → IsTerminal (X a))

/-- Extending a family along an injective map by terminal objects does not change its product. This
is the dual of `CategoryTheory.Limits.Sigma.compIsoOfInjectiveOfIsInitial`. -/
noncomputable def compIsoOfInjectiveOfIsTerminal : ∏ᶜ X ≅ ∏ᶜ (X ∘ f) :=
  haveI : HasCoproduct ((fun a ↦ Opposite.op (X a)) ∘ f) :=
    inferInstanceAs (HasCoproduct fun b ↦ Opposite.op ((X ∘ f) b))
  (opProductIsoCoproduct (X ∘ f) ≪≫
    Sigma.compIsoOfInjectiveOfIsInitial (fun a ↦ Opposite.op (X a)) hf
      (fun a ha ↦ (ht a ha).op) ≪≫
    (opProductIsoCoproduct X).symm).unop

@[reassoc (attr := simp)]
lemma compIsoOfInjectiveOfIsTerminal_hom_π (b : β) :
    (compIsoOfInjectiveOfIsTerminal X hf ht).hom ≫ Pi.π (X ∘ f) b = Pi.π X (f b) := by
  apply Quiver.Hom.op_inj
  simp only [op_comp, compIsoOfInjectiveOfIsTerminal, Iso.unop_hom, Quiver.Hom.op_unop,
    Iso.trans_hom, Iso.symm_hom, ← Category.assoc, π_comp_opProductIsoCoproduct_hom]
  have : HasCoproduct ((fun a ↦ Opposite.op (X a)) ∘ f) :=
    inferInstanceAs (HasCoproduct fun b ↦ Opposite.op ((X ∘ f) b))
  have hι : Sigma.ι (fun x ↦ Opposite.op ((X ∘ f) x)) b ≫
      (Sigma.compIsoOfInjectiveOfIsInitial (fun a ↦ Opposite.op (X a)) hf
        (fun a ha ↦ (ht a ha).op)).hom =
      Sigma.ι (fun a ↦ Opposite.op (X a)) (f b) :=
    Sigma.ι_compIsoOfInjectiveOfIsInitial_hom (fun a ↦ Opposite.op (X a)) hf
      (fun a ha ↦ (ht a ha).op) b
  rw [hι, ι_comp_opProductIsoCoproduct'_inv]

@[reassoc (attr := simp)]
lemma compIsoOfInjectiveOfIsTerminal_inv_π (b : β) :
    (compIsoOfInjectiveOfIsTerminal X hf ht).inv ≫ Pi.π X (f b) = Pi.π (X ∘ f) b := by
  rw [Iso.inv_comp_eq, compIsoOfInjectiveOfIsTerminal_hom_π]

end Injective

end CategoryTheory.Limits.Pi

namespace CategoryTheory.Limits.IsColimit

/-- For any colimit cocone over a diagram whose objects admit a coproduct, the induced map from the
coproduct of the diagram's values to the colimit point is an epimorphism. -/
theorem epi_sigmaDesc {J C : Type*} [Category* J] [Category* C] {D : J ⥤ C}
    [HasCoproduct D.obj] {c : Cocone D} (hc : IsColimit c) : Epi (Sigma.desc c.ι.app) :=
  ⟨fun _ _ w ↦ hc.hom_ext fun j ↦ by simpa using Sigma.ι D.obj j ≫= w⟩

end CategoryTheory.Limits.IsColimit
