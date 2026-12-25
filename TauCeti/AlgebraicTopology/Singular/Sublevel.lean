/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Finrank
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.SerreClass
public import TauCeti.Topology.Order.Sublevel

/-!
# Singular homology of a sublevel pair covering the whole space

Let `f : X → β` be any function to a preorder. If `a < f ≤ b` everywhere, the sublevel pair
`TauCeti.sublevelPair f : ({f ≤ b}, {f ≤ a})` is `(X, ∅)`, so its relative singular homology is
the singular homology of `X` (`TauCeti.singularHomologyIsoSublevelPair`). No continuity
or regularity of `f` is needed. Since the subspace is empty, the comparison is the quotient map
`TopPair.singularHomologyπ`, an isomorphism by `TauCeti.AlgebraicTopology.Singular.Empty`. More
generally, whenever the sublevel `{f ≤ a}` is empty, the same quotient map identifies the homology
of the sublevel `{f ≤ b}` with the relative homology of the pair
(`TauCeti.singularHomologySublevelIsoSublevelPair`).
Similarly, if `f ≤ b` everywhere and the sublevel `{f ≤ a}` is contractible (hence nonempty), the
pair is `(X, {f ≤ a})` and its relative homology is the homology of `X` in positive degrees
(`TauCeti.singularHomologyIsoSublevelPairOfContractibleSpace`). This reads the homology of `X` off
the band above a contractible sublevel, as for the height function on a sphere, whose nonempty
sublevels below the maximum (`-1 ≤ a < 1`) are contractible.

Consequently the homology of `X` is controlled by any finite filtration of `X` by sublevels. Let
`s 0 ≤ s 1 ≤ ⋯ ≤ s (N + 1)` with `s 0 < f ≤ s (N + 1)` everywhere, let `V` be a module over a
noetherian ring `k` with the rank–nullity property, such as a division ring or `ℤ`, and suppose
that every step `Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; V)` is finitely generated. Write
`bᵢ = rank Hᵢ(X; V)` and `cᵢ = ∑ⱼ rank Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; V)`.
Then `b` and `c` satisfy the Morse inequalities: `bᵢ ≤ cᵢ`
(`TauCeti.finrank_singularHomology_le_sum_sublevelPair`),
`bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`
(`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_le_sum_sublevelPair`), Euler's
equality and the polynomial identity `∑ᵢ₌₀ⁿ cᵢ tⁱ = ∑ᵢ₌₀ⁿ bᵢ tⁱ + (1 + t) Q(t)`, with `Q` having
natural number coefficients, when no step has homology in degree `n + 1`
(`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_eq_sum_sublevelPair` and
`TauCeti.exists_sum_range_monomial_sum_sublevelPair_eq_add_mul`), and the
lacunary principle `b = c` when of any two consecutive `cᵢ` one vanishes
(`TauCeti.finrank_singularHomology_eq_sum_sublevelPair`). These are the filtration statements of
`TauCeti.AlgebraicTopology.Singular.FilteredSpace.Finrank` for the sublevels, read through the
identification above.

The same subadditivity holds along a single triple of sublevels `{f ≤ a} ⊆ {f ≤ m} ⊆ {f ≤ b}`,
for ranks over any noetherian ring with the rank-nullity property, such as `ℤ`: if the relative
homology of `({f ≤ m}, {f ≤ a})` and of `({f ≤ b}, {f ≤ m})` is finitely generated and satisfies
the strong inequalities against counts `c₁` and `c₂`, then that of `({f ≤ b}, {f ≤ a})` is finitely
generated and satisfies them against `c₁ + c₂`
(`TauCeti.finite_and_sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_add`).
This is the step along triples of levels of the induction over the critical values of a band.

With coefficients in any abelian category, for instance over `ℤ`, the homology of `X` is
controlled modulo a Serre class: if every step `Hₙ({f ≤ s (j + 1)}, {f ≤ s j})` lies in a Serre
class, such as the torsion groups or the zero objects, so does `Hₙ(X)`
(`TauCeti.prop_singularHomology_of_forall_prop_sublevelPair`).

When `f` is a smooth function on a compact manifold cut at regular values between its critical
values, each step is the relative homology of one critical level, which does not depend on the
cut (`TauCeti.singularHomologySublevelPairIsoOfCriticalValue`). For a Morse function it is free on
the critical points of the level
(`TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma`), which gives the Morse
inequalities. For a Morse–Bott function, Bott's attachment theorem identifies
it with the homology of the critical submanifolds of the level, shifted by their indices and with
coefficients twisted by the orientations of their negative normal bundles; the statements here then
become the Morse–Bott inequalities.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248--261.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set
open Polynomial (monomial)
open scoped Polynomial

universe u v w

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {β : Type*} [Preorder β] {f : X → β} {a b : β}
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]

/-- If `a < f` everywhere, the subspace `{f ≤ a}` of the sublevel pair is empty. -/
private theorem isEmpty_sublevelPair_snd (hab : a ≤ b) (ha : ∀ x, a < f x) :
    IsEmpty (sublevelPair f hab).snd :=
  ⟨fun (x : {x : X | f x ≤ a}) ↦ (ha x).not_ge x.property⟩

/-- If the subspace `{f ≤ a}` is empty, the quotient map from the homology of `{f ≤ b}` to the
relative homology of the sublevel pair is an isomorphism. -/
private theorem isIso_singularHomologyπ_sublevelPair (f : X → β) (hab : a ≤ b)
    [IsEmpty (sublevelPair f hab).snd] (R : C) (n : ℕ) :
    IsIso ((sublevelPair f hab).singularHomologyπ R n) :=
  inferInstance

/-- **The sublevel pair over an empty sublevel.** If the subspace `{f ≤ a}` is empty, the singular
homology of the sublevel `{f ≤ b}` is the relative singular homology of the sublevel pair
`({f ≤ b}, {f ≤ a})`. The isomorphism is the quotient map `TopPair.singularHomologyπ`
(`TauCeti.singularHomologySublevelIsoSublevelPair_hom`). -/
def singularHomologySublevelIsoSublevelPair (f : X → β) (hab : a ≤ b)
    [IsEmpty (sublevelPair f hab).snd] (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of {x | f x ≤ b}) ≅
      (sublevelPair f hab).singularHomology R n :=
  @asIso _ _ _ _ _ (isIso_singularHomologyπ_sublevelPair f hab R n)

/-- The isomorphism `TauCeti.singularHomologySublevelIsoSublevelPair` is the quotient map
`TopPair.singularHomologyπ`. -/
@[simp]
theorem singularHomologySublevelIsoSublevelPair_hom (f : X → β) (hab : a ≤ b)
    [IsEmpty (sublevelPair f hab).snd] (R : C) (n : ℕ) :
    (singularHomologySublevelIsoSublevelPair f hab R n).hom =
      (sublevelPair f hab).singularHomologyπ R n :=
  (rfl)

/-- The quotient map from the homology of `{f ≤ b}`, followed by the inverse of
`TauCeti.singularHomologySublevelIsoSublevelPair`, is the identity. -/
@[reassoc (attr := simp)]
theorem singularHomologyπ_comp_singularHomologySublevelIsoSublevelPair_inv (f : X → β)
    (hab : a ≤ b) [IsEmpty (sublevelPair f hab).snd] (R : C) (n : ℕ) :
    (sublevelPair f hab).singularHomologyπ R n ≫
        (singularHomologySublevelIsoSublevelPair f hab R n).inv = 𝟙 _ :=
  (singularHomologySublevelIsoSublevelPair f hab R n).hom_inv_id

/-- The inverse of `TauCeti.singularHomologySublevelIsoSublevelPair`, followed by the quotient map
from the homology of `{f ≤ b}`, is the identity. -/
@[simp, reassoc]
theorem singularHomologySublevelIsoSublevelPair_inv_comp_singularHomologyπ (f : X → β)
    (hab : a ≤ b) [IsEmpty (sublevelPair f hab).snd] (R : C) (n : ℕ) :
    (singularHomologySublevelIsoSublevelPair f hab R n).inv ≫
        (sublevelPair f hab).singularHomologyπ R n = 𝟙 _ :=
  (singularHomologySublevelIsoSublevelPair f hab R n).inv_hom_id

/-- **The sublevel pair of a band covering `X`.** If `a < f ≤ b` everywhere, the relative singular
homology of `({f ≤ b}, {f ≤ a}) = (X, ∅)` is the singular homology of `X`. The isomorphism is the
map induced by the homeomorphism `X ≃ {f ≤ b}`, followed by the quotient map
`TopPair.singularHomologyπ`
(`TauCeti.singularHomologyπ_comp_singularHomologyIsoSublevelPair_inv`). -/
def singularHomologyIsoSublevelPair (hab : a ≤ b) (ha : ∀ x, a < f x) (hb : ∀ x, f x ≤ b)
    (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of X) ≅
      (sublevelPair f hab).singularHomology R n :=
  ((AlgebraicTopology.singularHomologyFunctor C n).obj R).mapIso
    (TopCat.isoOfHomeo ((Homeomorph.setCongr (eq_univ_of_forall hb)).trans
      (Homeomorph.Set.univ X))).symm ≪≫
    haveI := isEmpty_sublevelPair_snd hab ha
    singularHomologySublevelIsoSublevelPair f hab R n

/-- The inverse of `TauCeti.singularHomologyIsoSublevelPair`, after the quotient map from the
homology of `{f ≤ b}`, is the map induced by the inclusion `{f ≤ b} → X`. -/
@[reassoc]
theorem singularHomologyπ_comp_singularHomologyIsoSublevelPair_inv (hab : a ≤ b)
    (ha : ∀ x, a < f x) (hb : ∀ x, f x ≤ b) (R : C) (n : ℕ) :
    (sublevelPair f hab).singularHomologyπ R n ≫
        (singularHomologyIsoSublevelPair hab ha hb R n).inv =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) := by
  rw [singularHomologyIsoSublevelPair, Iso.trans_inv]
  have := isEmpty_sublevelPair_snd hab ha
  exact (singularHomologySublevelIsoSublevelPair f hab R n).hom_inv_id_assoc _

section Contractible

variable {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A]

/-- **The sublevel pair of a band covering `X` over a contractible sublevel.** If `f ≤ b`
everywhere and the sublevel `{f ≤ a}` is contractible, then in positive degrees the relative
singular homology of `({f ≤ b}, {f ≤ a}) = (X, {f ≤ a})` is the singular homology of `X`. The
isomorphism is the map induced by the homeomorphism `X ≃ {f ≤ b}`, followed by the quotient map
`TopPair.singularHomologyπ` (`TauCeti.singularHomologyIsoSublevelPairOfContractibleSpace_hom`).
When `{f ≤ a}` is empty instead, this holds in every degree
(`TauCeti.singularHomologyIsoSublevelPair`). -/
def singularHomologyIsoSublevelPairOfContractibleSpace (hab : a ≤ b)
    [ContractibleSpace {x | f x ≤ a}] (hb : ∀ x, f x ≤ b) (R : A) (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A (k + 1)).obj R).obj (TopCat.of X) ≅
      (sublevelPair f hab).singularHomology R (k + 1) :=
  -- The subspace of `sublevelPair f hab` is `TopCat.of {x | f x ≤ a}` by definition.
  have : ContractibleSpace (sublevelPair f hab).snd := ‹ContractibleSpace {x | f x ≤ a}›
  ((AlgebraicTopology.singularHomologyFunctor A (k + 1)).obj R).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of {x | f x ≤ b}) (sublevelHomeomorphUniv hb)).symm ≪≫
    (sublevelPair f hab).singularHomologyIsoOfContractibleSpace R k

/-- The isomorphism `TauCeti.singularHomologyIsoSublevelPairOfContractibleSpace` is the map induced
by the inclusion `x ↦ x` of `X` into the subspace `{f ≤ b}`, which is all of `X`, followed by the
quotient map `Hₖ₊₁({f ≤ b}) ⟶ Hₖ₊₁({f ≤ b}, {f ≤ a})`. -/
@[reassoc]
theorem singularHomologyIsoSublevelPairOfContractibleSpace_hom (hab : a ≤ b)
    [ContractibleSpace {x | f x ≤ a}] (hb : ∀ x, f x ≤ b) (R : A) (k : ℕ) :
    (singularHomologyIsoSublevelPairOfContractibleSpace hab hb R k).hom =
      ((AlgebraicTopology.singularHomologyFunctor A (k + 1)).obj R).map
          (TopCat.ofHom (X := TopCat.of X) (Y := TopCat.of {x | f x ≤ b})
            ⟨fun x ↦ ⟨x, hb x⟩, by fun_prop⟩) ≫
        (sublevelPair f hab).singularHomologyπ R (k + 1) := by
  -- The subspace of `sublevelPair f hab` is `TopCat.of {x | f x ≤ a}` by definition.
  have : ContractibleSpace (sublevelPair f hab).snd := ‹ContractibleSpace {x | f x ≤ a}›
  have he : (TopCat.isoOfHomeo (X := TopCat.of {x | f x ≤ b}) (sublevelHomeomorphUniv hb)).inv =
      TopCat.ofHom ⟨fun x ↦ ⟨x, hb x⟩, by fun_prop⟩ := by
    ext x
    simp
  -- The forward map is `F.map e.inv ≫ π` for the homeomorphism `e : {f ≤ b} ≃ₜ X`, by the
  -- definitions of the composite and of `Functor.mapIso`.
  rw [← TopPair.singularHomologyIsoOfContractibleSpace_hom, ← he]
  rfl

end Contractible

/-! ### Triples of sublevels -/

variable {k : Type*} [Ring k] [IsNoetherianRing k] [HasRankNullity.{u} k] (V : ModuleCat.{u} k) in
/-- **The strong inequalities along a triple of sublevels.** Let `k` be a noetherian ring with the
rank-nullity property, such as a division ring or `ℤ`. If the relative homology of
`({f ≤ m}, {f ≤ a})` and of `({f ≤ b}, {f ≤ m})` with coefficients `V` is finitely generated in
every degree and its ranks satisfy the strong inequalities against counts `c₁` and `c₂`, then that
of `({f ≤ b}, {f ≤ a})` is finitely generated and satisfies them against `c₁ + c₂`: by the long
exact sequence of the triple, the alternating sums of ranks are subadditive. This is the step along
triples of levels of the induction over the critical values of a band, for Morse and Morse–Bott
functions alike. -/
theorem finite_and_sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_add
    {m : β} (ham : a ≤ m) (hmb : m ≤ b) {c₁ c₂ : ℕ → ℤ}
    (h₁ : ∀ n, Module.Finite k ((sublevelPair f ham).singularHomology V n : ModuleCat k) ∧
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((sublevelPair f ham).singularHomology V i : ModuleCat k) ≤
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * c₁ i)
    (h₂ : ∀ n, Module.Finite k ((sublevelPair f hmb).singularHomology V n : ModuleCat k) ∧
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((sublevelPair f hmb).singularHomology V i : ModuleCat k) ≤
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * c₂ i) (n : ℕ) :
    Module.Finite k ((sublevelPair f (ham.trans hmb)).singularHomology V n : ModuleCat k) ∧
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((sublevelPair f (ham.trans hmb)).singularHomology V i : ModuleCat k) ≤
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * (c₁ i + c₂ i) := by
  let T := TopTriple.ofInclusions (X := TopCat.of X) (sublevel_mono f ham) (sublevel_mono f hmb)
  have : ∀ n, Module.Finite k ((TopTriple.innerPair.obj T).singularHomology V n : ModuleCat k) :=
    fun n ↦ (h₁ n).1
  have : ∀ n, Module.Finite k ((TopTriple.outerPair.obj T).singularHomology V n : ModuleCat k) :=
    fun n ↦ (h₂ n).1
  refine ⟨T.finite_singularHomology_totalPair V n, ?_⟩
  refine (T.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_le V n
    (fun i _ ↦ (h₁ i).1) (fun i _ ↦ (h₂ i).1)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (h₁ n).2 (h₂ n).2

/-! ### The Morse inequalities of a sublevel filtration -/

section Filtration

variable {s : ℕ → β} (hs : Monotone s) {N : ℕ} (hs₀ : ∀ x, s 0 < f x) (hsN : ∀ x, f x ≤ s (N + 1))
  {k : Type*} [Ring k] [IsNoetherianRing k] [HasRankNullity.{u} k] (V : ModuleCat.{u} k)

include hs in
/-- The sublevels `{f ≤ s j}` of a monotone sequence `s`, as a monotone sequence of subsets. -/
private lemma monotone_sublevel :
    Monotone fun j ↦ ({x | f x ≤ s j} : Set (TopCat.of X)) :=
  fun _ _ h ↦ sublevel_mono f (hs h)

include hs₀ hsN

omit [IsNoetherianRing k] [HasRankNullity.{u} k] in
/-- The singular homology of `X` has the rank of the relative homology of the sublevel pair
`({f ≤ s (N + 1)}, {f ≤ s 0}) = (X, ∅)`. -/
private lemma finrank_singularHomology_eq_finrank_sublevelPair (n : ℕ) :
    finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj V).obj
        (TopCat.of X)) =
      finrank k ((sublevelPair f (hs (Nat.zero_le (N + 1)))).singularHomology V n :
        ModuleCat k) :=
  (singularHomologyIsoSublevelPair (hs (Nat.zero_le (N + 1))) hs₀ hsN V n).toLinearEquiv.finrank_eq

/-- **The weak Morse inequalities of a sublevel filtration.** Let `s 0 ≤ ⋯ ≤ s (N + 1)` with
`s 0 < f ≤ s (N + 1)` everywhere. If the steps `Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; V)` are
finitely generated, then `rank Hᵢ(X; V)` is at most the sum of their ranks. -/
theorem finrank_singularHomology_le_sum_sublevelPair (i : ℕ)
    (hfin : ∀ j ≤ N, Module.Finite k
      ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k)) :
    finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
        (TopCat.of X)) ≤
      ∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k) := by
  rw [finrank_singularHomology_eq_finrank_sublevelPair hs hs₀ hsN]
  exact finrank_singularHomology_ofInclusion_le_sum_of_monotone (monotone_sublevel hs) V i hfin

/-- **The strong Morse inequalities of a sublevel filtration.** Let `s 0 ≤ ⋯ ≤ s (N + 1)` with
`s 0 < f ≤ s (N + 1)` everywhere, and suppose the steps `Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; V)` are
finitely generated in every degree. Write `bᵢ = rank Hᵢ(X; V)` and `cᵢ` for the sum of the
ranks of the steps in degree `i`. Then `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_le_sum_sublevelPair
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k)) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
          (TopCat.of X)) ≤
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * ((∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k) : ℕ) :
          ℤ) := by
  simp only [finrank_singularHomology_eq_finrank_sublevelPair hs hs₀ hsN, Nat.cast_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_le_of_monotone
    (monotone_sublevel hs) V hfin n

/-- **Euler's equality for a sublevel filtration.** Let `s 0 ≤ ⋯ ≤ s (N + 1)` with
`s 0 < f ≤ s (N + 1)` everywhere, and suppose the steps `Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; V)` are
finitely generated in every degree and vanish in degree `n + 1`. Write `bᵢ = rank Hᵢ(X; V)` and `cᵢ`
for the sum of the ranks of the steps in degree `i`. Then
`∑ᵢ₌₀ⁿ (-1)ⁱ bᵢ = ∑ᵢ₌₀ⁿ (-1)ⁱ cᵢ`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_eq_sum_sublevelPair
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k)) {n : ℕ}
    (hzero : ∀ j ≤ N, IsZero ((sublevelPair f (hs j.le_succ)).singularHomology V (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
          (TopCat.of X)) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * ((∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k) : ℕ) :
          ℤ) := by
  simp only [finrank_singularHomology_eq_finrank_sublevelPair hs hs₀ hsN, Nat.cast_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_eq_of_monotone
    (monotone_sublevel hs) V hfin hzero

/-- **The Morse polynomial identity of a sublevel filtration.** Let `s 0 ≤ ⋯ ≤ s (N + 1)` with
`s 0 < f ≤ s (N + 1)` everywhere, and suppose the steps `Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; V)` are
finitely generated in every degree and vanish in degree `n + 1`. Write `bᵢ = rank Hᵢ(X; V)` and `cᵢ`
for the sum of the ranks of the steps in degree `i`. Then
`∑ᵢ₌₀ⁿ cᵢ tⁱ = ∑ᵢ₌₀ⁿ bᵢ tⁱ + (1 + t) Q(t)` for a polynomial `Q` with natural number coefficients.
For `i < n` the coefficient of `tⁱ` in `Q` is the sum over `j < N` of the ranks of the connecting
maps `Hᵢ₊₁({f ≤ s (j + 2)}, {f ≤ s (j + 1)}) ⟶ Hᵢ({f ≤ s (j + 1)}, {f ≤ s 0})` of the triples of
sublevels, and for `i ≥ n` it is zero. -/
theorem exists_sum_range_monomial_sum_sublevelPair_eq_add_mul
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k)) {n : ℕ}
    (hzero : ∀ j ≤ N, IsZero ((sublevelPair f (hs j.le_succ)).singularHomology V (n + 1))) :
    ∃ Q : ℕ[X], ∑ i ∈ Finset.range (n + 1), monomial i (∑ j ∈ Finset.range (N + 1),
          finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k)) =
        ∑ i ∈ Finset.range (n + 1), monomial i
          (finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
            (TopCat.of X))) + (1 + Polynomial.X) * Q ∧
      (∀ i < n, Q.coeff i = ∑ j ∈ Finset.range N, finrank k (LinearMap.range
        ((TopTriple.ofInclusions (X := TopCat.of X) (sublevel_mono f (hs (Nat.zero_le (j + 1))))
          (sublevel_mono f (hs (j + 1).le_succ))).singularHomologyδ V (i + 1) i rfl).hom)) ∧
      ∀ i, n ≤ i → Q.coeff i = 0 := by
  simp only [finrank_singularHomology_eq_finrank_sublevelPair hs hs₀ hsN]
  exact exists_sum_range_monomial_singularHomology_ofInclusion_eq_add_mul_of_monotone
    (monotone_sublevel hs) V hfin hzero

/-- **The lacunary principle for a sublevel filtration.** Let `s 0 ≤ ⋯ ≤ s (N + 1)` with
`s 0 < f ≤ s (N + 1)` everywhere, and suppose the steps `Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; V)` are
finitely generated in every degree. Write `cᵢ` for the sum of the ranks of the steps in
degree `i`. If of any two consecutive `cᵢ` one vanishes, then `rank Hₙ(X; V) = cₙ` for every `n`. -/
theorem finrank_singularHomology_eq_sum_sublevelPair
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k))
    (hc : ∀ i, ∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k) = 0 ∨
      ∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V (i + 1) : ModuleCat k) = 0)
    (n : ℕ) :
    finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj V).obj
        (TopCat.of X)) =
      ∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V n : ModuleCat k) := by
  rw [finrank_singularHomology_eq_finrank_sublevelPair hs hs₀ hsN]
  exact finrank_singularHomology_ofInclusion_eq_sum_of_monotone (monotone_sublevel hs) V hfin hc n

/-- **The weak Morse inequalities of a sublevel filtration modulo a Serre class.** Let
`s 0 ≤ ⋯ ≤ s (N + 1)` with `s 0 < f ≤ s (N + 1)` everywhere, and let `Q` be a Serre class in an
abelian coefficient category, for instance the torsion abelian groups or the zero objects. If every
step `Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; R)` lies in `Q`, so does `Hᵢ(X; R)`. -/
theorem prop_singularHomology_of_forall_prop_sublevelPair {A : Type v} [Category.{w} A] [Abelian A]
    [HasCoproducts.{u} A] (R : A) (Q : ObjectProperty A) [Q.IsSerreClass] (i : ℕ)
    (hQ : ∀ j ≤ N, Q ((sublevelPair f (hs j.le_succ)).singularHomology R i)) :
    Q (((AlgebraicTopology.singularHomologyFunctor A i).obj R).obj (TopCat.of X)) :=
  Q.prop_of_iso (singularHomologyIsoSublevelPair (hs (Nat.zero_le (N + 1))) hs₀ hsN R i).symm
    (prop_singularHomology_ofInclusion_of_monotone (monotone_sublevel hs) R Q i hQ)

end Filtration

end TauCeti
