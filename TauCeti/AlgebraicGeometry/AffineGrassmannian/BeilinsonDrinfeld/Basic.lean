/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph
public import TauCeti.AlgebraicGeometry.Over.Opens
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Framed
public import TauCeti.CategoryTheory.Comma.Over.FiberProduct
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.CategoryTheory.Limits.Shapes.WidePullback.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.Over.Opens.Pullback
import TauCeti.Data.Fin.Crossing

/-!
# Beilinson–Drinfeld Grassmannians of the general linear group

Let `f : X ⟶ B` be a separated morphism of schemes, for instance a smooth curve over a field, let
`I` be a finite set and let `p : I → Fin k` be an ordered partition of `I` into `k` possibly empty
blocks. The Beilinson–Drinfeld Grassmannian of `GL_n` is the functor `bdGrassmannian f p n` sending
a scheme `T` over `B` to the set of pairs consisting of

* `T`-points `(x_i)_{i ∈ I}` of `X` over `B`, the *legs*;
* an isomorphism class of chains `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of vector bundles of rank `n` on `T ×_B X`,
  with a trivialization of `E_k`, in which `E_j ⤳ E_{j + 1}` is an isomorphism away from the graphs
  of the legs `x_i` with `p i = j`.

The modifications have arbitrary poles along the graphs. The Grassmannian lives over the fibre power
of `X` indexed by `I` (`bdGrassmannianLegs`), and the trivial chain gives a unit section
(`bdGrassmannianUnit`). When `f` is smooth of relative dimension one the objects classified have no
nontrivial automorphisms (`BDGrassmannian.subsingleton_hom`), so passing to isomorphism classes
loses nothing.

If legs in a common block collide, the Grassmannian restricts to the one with fewer legs: for a
surjection `ζ : I → J`, the Grassmannian for `J` is the pullback of the one for `I` along the
diagonal `X^J ⟶ X^I` (`isPullback_bdGrassmannianReindex`).

For one fixed divisor on the affine line, in place of the graphs of varying legs, the description by
lattices is in `TauCeti/AlgebraicGeometry/AffineGrassmannian/Polynomial`.

## Main declarations

* `TauCeti.AlgebraicGeometry.legsCompl`: the complement of the scheme-theoretic images of the graphs
  of the legs in a block, which is the complement of the graphs themselves when `f` is separated;
* `TauCeti.AlgebraicGeometry.tautologicalLeg`: the tautological legs over the fibre power `X^I`;
* `TauCeti.AlgebraicGeometry.bdGrassmannian`: the Beilinson–Drinfeld Grassmannian;
* `TauCeti.AlgebraicGeometry.bdGrassmannianLegs`, `TauCeti.AlgebraicGeometry.bdGrassmannianUnit`:
  the projection to the legs and its unit section;
* `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.mk_eq_mk_iff`: equality of points;
* `TauCeti.AlgebraicGeometry.BDGrassmannian.subsingleton_hom`: rigidity;
* `TauCeti.AlgebraicGeometry.isPullback_bdGrassmannianReindex`: compatibility with diagonals.

## References

* A. Beilinson, V. Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
  Section 5.3.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 1.6 and Construction 1.8.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe w w' u

noncomputable section

variable {B X : Scheme.{u}} {f : X ⟶ B} {I : Type w} [Fintype I] {J : Type w'} [Fintype J]
  {k : ℕ}

variable (f) in
/-- The `i`-th tautological leg over the fibre power `X^I` of `X` over `B`: the `i`-th
projection. -/
abbrev tautologicalLeg (i : I) :
    Over.mk (WidePullback.base fun _ : I ↦ f) ⟶ Over.mk f :=
  CategoryTheory.Limits.widePullbackOverπ (fun _ : I ↦ f) i

section LegsCompl

open Classical in
/-- For `T`-points `(x_i)_{i ∈ I}` of `X` over `B` and a map `p : I → Fin k`, the open subscheme of
`T ×_B X` which is the complement of the supports of the kernel ideal sheaves of the graphs of the
`x_i` with `p i = j`, that is, of the scheme-theoretic images of these graphs. If `f` is
quasi-separated the graphs are quasi-compact, so this is the complement of their closures. If `f` is
separated the graphs are closed, so it is the complement of the graphs themselves, see
`mem_legsCompl_iff`. -/
def legsCompl (p : I → Fin k) {T : Over B} (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    (pullback T.hom f).Opens :=
  (∏ i with p i = j, (graphSection (x i)).ker).support.compl

open Classical in
/-- `legsCompl p x j` is the complement of the support of the product of the kernel ideal sheaves of
the graphs of the `x_i` with `p i = j`. -/
lemma legsCompl_def (p : I → Fin k) {T : Over B} (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    legsCompl p x j = (∏ i with p i = j, (graphSection (x i)).ker).support.compl := (rfl)

/-- A point lies in `legsCompl p x j` if and only if it lies outside the support of the ideal sheaf
of the graph of every `x_i` with `p i = j`. If `f` is separated this support is the graph itself,
see `mem_legsCompl_iff`. -/
lemma mem_legsCompl_iff_notMem_support {p : I → Fin k} {T : Over B} {x : I → (T ⟶ Over.mk f)}
    {j : Fin k} {z : ↥(pullback T.hom f)} :
    z ∈ legsCompl p x j ↔ ∀ i, p i = j → z ∉ (graphSection (x i)).ker.support := by
  rw [legsCompl_def, ← SetLike.mem_coe, TopologicalSpace.Closeds.coe_compl]
  simp

/-- If `f` is separated, a point lies in `legsCompl p x j` if and only if it lies on no graph of an
`x_i` with `p i = j`. -/
@[simp]
lemma mem_legsCompl_iff [IsSeparated f] {p : I → Fin k} {T : Over B} {x : I → (T ⟶ Over.mk f)}
    {j : Fin k} {z : ↥(pullback T.hom f)} :
    z ∈ legsCompl p x j ↔ ∀ i, p i = j → z ∉ Set.range (graphSection (x i)) := by
  have h (i : I) : z ∈ (graphSection (x i)).ker.support ↔ z ∈ Set.range (graphSection (x i)) := by
    rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
      (graphSection (x i)).isClosedEmbedding.isClosed_range.closure_eq]
  simp only [mem_legsCompl_iff_notMem_support, h]

/-- The preimage of `legsCompl` under base change in `T` is contained in `legsCompl` for the base
changes of the legs. If `f` is separated the two are equal, by `legsCompl_comp`. -/
lemma preimage_legsCompl_le_comp (p : I → Fin k) {T T' : Over B} (φ : T' ⟶ T)
    (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    baseChangeMap f φ ⁻¹ᵁ legsCompl p x j ≤ legsCompl p (fun i ↦ φ ≫ x i) j :=
  fun _ hz ↦ mem_legsCompl_iff_notMem_support.mpr fun i hi hz' ↦
    mem_legsCompl_iff_notMem_support.mp hz i hi
      (Scheme.Hom.apply_mem_support_ker (graphSection_comp_baseChangeMap φ (x i)) hz')

/-- If `f` is separated, the complement of the graphs commutes with base change in `T`. -/
lemma legsCompl_comp [IsSeparated f] (p : I → Fin k) {T T' : Over B} (φ : T' ⟶ T)
    (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    legsCompl p (fun i ↦ φ ≫ x i) j = baseChangeMap f φ ⁻¹ᵁ legsCompl p x j := by
  simp only [legsCompl_def, ker_graphSection_comp, ← Scheme.IdealSheafData.comap_prod,
    Scheme.IdealSheafData.compl_support_comap]

/-- If `f` is separated and the legs `x'` are the base changes of the legs `x` along `φ : T' ⟶ T`,
then the complement of the graphs of the `x'_i` is the preimage of that of the graphs of the `x_i`.
For `x'_i = φ ≫ x_i` this is `legsCompl_comp`. -/
lemma legsCompl_eq_preimage_of_comp_eq [IsSeparated f] (p : I → Fin k) {T T' : Over B} (φ : T' ⟶ T)
    {x : I → (T ⟶ Over.mk f)} {x' : I → (T' ⟶ Over.mk f)} (h : ∀ i, φ ≫ x i = x' i) (j : Fin k) :
    legsCompl p x' j = baseChangeMap f φ ⁻¹ᵁ legsCompl p x j := by
  rw [← legsCompl_comp, funext h]

/-- The graph of a leg misses `legsCompl` for the block of that leg. -/
@[simp]
lemma graphSection_preimage_legsCompl (p : I → Fin k) {T : Over B}
    (x : I → (T ⟶ Over.mk f)) (i : I) : graphSection (x i) ⁻¹ᵁ legsCompl p x (p i) = ⊥ :=
  le_bot_iff.mp fun z hz ↦ mem_legsCompl_iff_notMem_support.mp hz i rfl
    ((graphSection (x i)).range_subset_ker_support ⟨z, rfl⟩)

/-- If `f` is separated, the complement of the graphs of legs `x_i` over `T` pulls back along
`φ : T' ⟶ T` to that of the graphs of their composites `y_i` with `φ`, once the base change of
`T ×_B X` along `φ` is identified with `T' ×_B X`. -/
lemma preimage_legsCompl [IsSeparated f] (p : I → Fin k) {T T' : Over B} (φ : T' ⟶ T)
    {x : I → (T ⟶ Over.mk f)} {y : I → (T' ⟶ Over.mk f)} (hy : ∀ i, φ ≫ x i = y i) (j : Fin k) :
    pullback.snd φ.left (pullback.fst T.hom f) ⁻¹ᵁ legsCompl p x j =
      (pullbackFstBaseChangeIso f φ).hom ⁻¹ᵁ legsCompl p y j := by
  rw [← funext hy, legsCompl_comp, ← Scheme.Hom.comp_preimage,
    pullbackFstBaseChangeIso_hom_comp_baseChangeMap]

/-- The form of `preimage_legsCompl` for the inverse of the identification of the base change of
`T ×_B X` along `φ` with `T' ×_B X`. -/
lemma inv_preimage_preimage_legsCompl [IsSeparated f] (p : I → Fin k) {T T' : Over B} (φ : T' ⟶ T)
    {x : I → (T ⟶ Over.mk f)} {y : I → (T' ⟶ Over.mk f)} (hy : ∀ i, φ ≫ x i = y i) (j : Fin k) :
    (pullbackFstBaseChangeIso f φ).inv ⁻¹ᵁ
        pullback.snd φ.left (pullback.fst T.hom f) ⁻¹ᵁ legsCompl p x j = legsCompl p y j := by
  rw [← funext hy, legsCompl_comp, ← Scheme.Hom.comp_preimage, pullbackFstBaseChangeIso_inv_snd]

/-- Repeating legs does not change `legsCompl`, the complement of the scheme-theoretic images of
their graphs. -/
lemma legsCompl_comp_of_surjective {ζ : I → J} (hζ : ζ.Surjective) (q : J → Fin k)
    {T : Over B} (y : J → (T ⟶ Over.mk f)) (j : Fin k) :
    legsCompl (q ∘ ζ) (y ∘ ζ) j = legsCompl q y j := by
  ext z
  simp only [SetLike.mem_coe, mem_legsCompl_iff_notMem_support, Function.comp_apply]
  exact (hζ.forall (p := fun i ↦ q i = j → z ∉ (graphSection (y i)).ker.support)).symm

/-- For two families of legs with ordered partitions `p` into `k` blocks and `q` into `l` blocks,
let the blocks of `q` follow those of `p`. The complements of the legs in the `k + l` blocks are
those for `p` followed by those for `q`. -/
lemma legsCompl_sumElim {l : ℕ} (p : I → Fin k) (q : J → Fin l) {T : Over B}
    (x : I → (T ⟶ Over.mk f)) (y : J → (T ⟶ Over.mk f)) :
    legsCompl (Sum.elim (Fin.castAdd l ∘ p) (Fin.natAdd k ∘ q)) (Sum.elim x y) =
      Fin.append (legsCompl p x) (legsCompl q y) := by
  funext j
  ext z
  induction j using Fin.addCases with
  | left j =>
    have hj (i : Fin l) : k + (i : ℕ) ≠ j := by omega
    simp [mem_legsCompl_iff_notMem_support, Fin.ext_iff, hj]
  | right j =>
    have hj (i : Fin k) : (i : ℕ) ≠ k + j := by omega
    simp [mem_legsCompl_iff_notMem_support, Fin.ext_iff, hj]

/-- Forgetting or repeating legs along a map `ζ : I → J` of index sets can only enlarge the opens on
which the modifications are defined. -/
lemma legsCompl_le_legsCompl_comp (q : J → Fin k) (ζ : I → J) {T : Over B}
    (y : J → (T ⟶ Over.mk f)) (j : Fin k) : legsCompl q y j ≤ legsCompl (q ∘ ζ) (y ∘ ζ) j :=
  fun _ hz ↦ mem_legsCompl_iff_notMem_support.mpr fun i hi ↦
    mem_legsCompl_iff_notMem_support.mp hz (ζ i) hi

/-- If every leg `i` has `s (d i) ≤ c i < s (d i + 1)`, then for each block `j` of `d` the
complement of its legs is contained in the complement of the legs in each block `l` of `c` with
`s j ≤ l < s (j + 1)`. This is the condition for merging the consecutive blocks of `c` into those
of `d` with unchanged legs. -/
lemma legsCompl_le_legsCompl_of_mem_block {m : ℕ} {c : I → Fin k} {d : I → Fin m} {T : Over B}
    (x : I → (T ⟶ Over.mk f)) (s : Fin (m + 1) →o Fin (k + 1))
    (hcd : ∀ i, s (d i).castSucc ≤ (c i).castSucc ∧ (c i).castSucc < s (d i).succ)
    (j : Fin m) (l : Fin k) (h₁ : s j.castSucc ≤ l.castSucc) (h₂ : l.castSucc < s j.succ) :
    legsCompl d x j ≤ legsCompl c x l := by
  refine fun z hz ↦ mem_legsCompl_iff_notMem_support.mpr fun i hi ↦
    mem_legsCompl_iff_notMem_support.mp hz i ?_
  subst hi
  -- The intervals `[s j, s (j + 1))` for distinct `j` are disjoint.
  exact s.monotone.eq_of_castSucc_le_and_lt_succ (hcd i) ⟨h₁, h₂⟩

/-- If no leg lies in the `j`-th block, then `legsCompl p x j` is everything. -/
lemma legsCompl_eq_top {p : I → Fin k} {T : Over B} (x : I → (T ⟶ Over.mk f))
    {j : Fin k} (hj : ∀ i, p i ≠ j) : legsCompl p x j = ⊤ :=
  top_le_iff.mp fun _ _ ↦ mem_legsCompl_iff_notMem_support.mpr fun i hi ↦ (hj i hi).elim

/-- If `f` is separated and the graphs of the legs `x_i` in the block `j` are disjoint from those of
the legs `y_i` in the block `j'`, then the complements of these legs cover `T ×_B X`. -/
lemma legsCompl_sup_legsCompl_eq_top [IsSeparated f] {k' : ℕ} {p : I → Fin k} {q : J → Fin k'}
    {T : Over B} {x : I → (T ⟶ Over.mk f)} {y : J → (T ⟶ Over.mk f)} {j : Fin k} {j' : Fin k'}
    (h : ∀ i i', p i = j → q i' = j' →
      Disjoint (Set.range (graphSection (x i))) (Set.range (graphSection (y i')))) :
    legsCompl p x j ⊔ legsCompl q y j' = ⊤ := by
  refine top_le_iff.mp fun z _ ↦ ?_
  by_contra hz
  simp only [TopologicalSpace.Opens.mem_sup, mem_legsCompl_iff, not_or, not_forall, not_not] at hz
  obtain ⟨⟨i, hi, hz⟩, i', hi', hz'⟩ := hz
  exact Set.disjoint_left.mp (h i i' hi hi') hz hz'

/-- If `f` is separated and smooth of relative dimension one, the inclusion of
`legsCompl p x j` is affine, because the graphs of the legs are relative effective Cartier
divisors. In particular it is quasi-compact. -/
instance isAffineHom_legsCompl_ι [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (p : I → Fin k) {T : Over B} (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    IsAffineHom (legsCompl p x j).ι := by
  classical
  rw [legsCompl_def]
  have h := isRelativeEffectiveCartier_prod_ker_finset (f := pullback.fst T.hom f)
    (t := {i | p i = j}) fun i _ ↦ graphSection_fst (x i)
  exact Scheme.IdealSheafData.isAffineHom_support_compl_ι_of_locallyPrincipal _
    h.isEffectiveCartier.locallyPrincipal

/-- If `f` is separated and smooth of relative dimension one, `legsCompl p x j` is
scheme-theoretically dense, because the graphs of the legs are relative effective Cartier divisors.
Together with `isAffineHom_legsCompl_ι` this makes restriction of vector bundles to it faithful. -/
instance isSchemeTheoreticallyDominant_legsCompl_ι [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (p : I → Fin k) {T : Over B} (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    IsSchemeTheoreticallyDominant (legsCompl p x j).ι := by
  classical
  rw [legsCompl_def]
  have h := isRelativeEffectiveCartier_prod_ker_finset (f := pullback.fst T.hom f)
    (t := {i | p i = j}) fun i _ ↦ graphSection_fst (x i)
  exact h.isEffectiveCartier.isSchemeTheoreticallyDominant_support_compl_ι

/-- If `f` is separated and smooth of relative dimension one, the preimage of `legsCompl p x j` in
`T' ×_T (T ×_B X)` is scheme-theoretically dense for every `φ : T' ⟶ T`: it is the complement of the
graphs of the pullbacks of the legs to `T'`. -/
instance isSchemeTheoreticallyDominant_preimage_legsCompl_ι [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] (p : I → Fin k) {T T' : Over B} (φ : T' ⟶ T)
    (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    IsSchemeTheoreticallyDominant
      (pullback.snd φ.left (pullback.fst T.hom f) ⁻¹ᵁ legsCompl p x j).ι := by
  let e := pullbackFstBaseChangeIso f φ
  let V := legsCompl p (fun i ↦ φ ≫ x i) j
  rw [preimage_legsCompl p φ (fun _ ↦ rfl) j]
  have h : (e.hom ⁻¹ᵁ V).ι = (e.hom ∣_ V) ≫ V.ι ≫ e.inv := by
    rw [morphismRestrict_ι_assoc, Iso.hom_inv_id, Category.comp_id]
  exact h ▸ inferInstance

/-- If `f` is separated and smooth of relative dimension one, the inclusion of `T' ×_T V` in
`T' ×_T (T ×_B X)`, for `V = legsCompl p x j`, is scheme-theoretically dominant for every `T'` over
`T`. This is `isSchemeTheoreticallyDominant_preimage_legsCompl_ι` for the morphism of schemes over
`X` given by `Over.fiberProductOverMap`. -/
lemma isSchemeTheoreticallyDominant_fiberProductOverMap_legsCompl [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] (p : I → Fin k) {T : Over B} (x : I → (T ⟶ Over.mk f))
    (T' : Over T.left) (j : Fin k) :
    IsSchemeTheoreticallyDominant ((Over.fiberProductOverMap (pullback.snd T.hom f)
      (Scheme.overOpensι (Over.mk (pullback.fst T.hom f)) (legsCompl p x j))).app T').left := by
  have h : IsSchemeTheoreticallyDominant
      (pullback.snd T'.hom (pullback.fst T.hom f) ⁻¹ᵁ legsCompl p x j).ι :=
    isSchemeTheoreticallyDominant_preimage_legsCompl_ι p
      (Over.homMk T'.hom : Over.mk (T'.hom ≫ T.hom) ⟶ T) x j
  rw [Over.fiberProductOverHom_app_left]
  exact (isSchemeTheoreticallyDominant_fiberProduct_map_overOpensι_app_iff T'
    (X := Over.mk (pullback.fst T.hom f))).mpr h

/-- Without legs, `legsCompl p x j` is everything, so restriction of vector bundles to it is an
equivalence. -/
instance pullback_legsCompl_isEquivalence [IsEmpty I] (p : I → Fin k) {T : Over B}
    (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    (FiniteLocallyFreeSheaf.pullback (legsCompl p x j).ι).IsEquivalence :=
  FiniteLocallyFreeSheaf.isEquivalence_pullback_ι_of_eq_top (legsCompl_eq_top x isEmptyElim)

end LegsCompl

section Functor

variable (p : I → Fin k) (n : ℕ)

namespace BDGrassmannian

variable {n} {p}

variable (f p n) in
/-- The `T`-points of the Beilinson–Drinfeld Grassmannian: a family of legs `(x_i)_{i ∈ I}` and an
isomorphism class of framed chains of modifications on `T ×_B X`, the `j`-th modification being
defined on `legsCompl p x j`. This open is the complement of the scheme-theoretic images of the
graphs of the legs `x_i` with `p i = j`, hence the complement of the graphs themselves when `f` is
separated. -/
def Point (T : Over B) : Type (max w (u + 1)) :=
  Σ x : I → (T ⟶ Over.mk f),
    Quotient (isIsomorphicSetoid (FramedModificationChain n (legsCompl p x)))

variable {T T' T'' : Over B}

/-- The point of the Beilinson–Drinfeld Grassmannian given by a family of legs and a framed chain.
-/
def Point.mk (x : I → (T ⟶ Over.mk f)) (C : FramedModificationChain n (legsCompl p x)) :
    Point f p n T :=
  ⟨x, Quotient.mk _ C⟩

/-- The legs of a point of the Beilinson–Drinfeld Grassmannian. -/
def Point.legs (a : Point f p n T) : I → (T ⟶ Over.mk f) := a.1

@[simp] lemma Point.legs_mk (x : I → (T ⟶ Over.mk f))
    (C : FramedModificationChain n (legsCompl p x)) : (Point.mk x C).legs = x := (rfl)

/-- Every point of the Beilinson–Drinfeld Grassmannian is given by legs and a framed chain. -/
theorem Point.exists_mk_eq (a : Point f p n T) :
    ∃ (x : I → (T ⟶ Over.mk f)) (C : FramedModificationChain n (legsCompl p x)),
      Point.mk x C = a := by
  obtain ⟨x, c⟩ := a
  obtain ⟨C, rfl⟩ := Quotient.exists_rep c
  exact ⟨x, C, rfl⟩

/-- A function of legs and framed chains which takes equal values on isomorphic framed chains with
the same legs defines a function on the points of the Beilinson–Drinfeld Grassmannian. -/
def Point.lift {β : Sort*}
    (F : ∀ x : I → (T ⟶ Over.mk f), FramedModificationChain n (legsCompl p x) → β)
    (hF : ∀ x C D, Nonempty (C ≅ D) → F x C = F x D) (a : Point f p n T) : β :=
  Quotient.lift (F a.1) (hF a.1) a.2

@[simp] lemma Point.lift_mk {β : Sort*}
    (F : ∀ x : I → (T ⟶ Over.mk f), FramedModificationChain n (legsCompl p x) → β)
    (hF : ∀ x C D, Nonempty (C ≅ D) → F x C = F x D) (x : I → (T ⟶ Over.mk f))
    (C : FramedModificationChain n (legsCompl p x)) : (Point.mk x C).lift F hF = F x C := (rfl)

/-- Two families of legs with framed chains give the same point if and only if the legs agree and
the framed chains are isomorphic. The two families of opens are only propositionally equal, so the
isomorphism is one after restriction between them. -/
theorem Point.mk_eq_mk_iff {x y : I → (T ⟶ Over.mk f)}
    {C : FramedModificationChain n (legsCompl p x)}
    {D : FramedModificationChain n (legsCompl p y)} :
    Point.mk x C = Point.mk y D ↔
      ∃ h : x = y, Nonempty ((FramedModificationChain.restrict fun j ↦ by rw [h]).obj C ≅ D) := by
  constructor
  · intro h
    obtain rfl : x = y := congrArg Point.legs h
    obtain ⟨e⟩ := Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)
    exact ⟨rfl, ⟨FramedModificationChain.restrictRefl.app C ≪≫ e⟩⟩
  · rintro ⟨rfl, ⟨e⟩⟩
    exact congrArg (Sigma.mk x)
      (Quotient.sound ⟨(FramedModificationChain.restrictRefl.app C).symm ≪≫ e⟩)

/-- Two framed chains with the same legs give the same point if and only if they are isomorphic. -/
@[simp]
theorem Point.mk_eq_mk_iff_nonempty_iso {x : I → (T ⟶ Over.mk f)}
    {C D : FramedModificationChain n (legsCompl p x)} :
    Point.mk x C = Point.mk x D ↔ Nonempty (C ≅ D) :=
  mk_eq_mk_iff.trans ⟨fun ⟨_, ⟨e⟩⟩ ↦ ⟨(FramedModificationChain.restrictRefl.app C).symm ≪≫ e⟩,
    fun ⟨e⟩ ↦ ⟨rfl, ⟨FramedModificationChain.restrictRefl.app C ≪≫ e⟩⟩⟩

/-- The unit point with legs `x`: the trivial framed chain. -/
def Point.unit (p : I → Fin k) (n : ℕ) (x : I → (T ⟶ Over.mk f)) : Point f p n T :=
  .mk x (.trivial n _)

@[simp] lemma Point.legs_unit (x : I → (T ⟶ Over.mk f)) : (Point.unit p n x).legs = x := (rfl)

lemma Point.unit_eq_mk (x : I → (T ⟶ Over.mk f)) : Point.unit p n x = .mk x (.trivial n _) := (rfl)

/-- Without legs, every point is the unit point. -/
theorem Point.eq_unit [IsEmpty I] (a : Point f p n T) (x : I → (T ⟶ Over.mk f)) :
    a = Point.unit p n x := by
  obtain ⟨y, C, rfl⟩ := a.exists_mk_eq
  obtain rfl := Subsingleton.elim x y
  obtain ⟨e⟩ := C.nonempty_iso_trivial fun j ↦ legsCompl_eq_top x fun i ↦ isEmptyElim i
  exact mk_eq_mk_iff_nonempty_iso.mpr ⟨e.symm⟩

/-- Without legs, the Beilinson–Drinfeld Grassmannian has exactly one `T`-point. -/
instance [IsEmpty I] : Unique (Point f p n T) where
  default := Point.unit p n isEmptyElim
  uniq a := a.eq_unit _

section Reindex

variable {ζ : I → J} (hζ : ζ.Surjective) {q : J → Fin k}

/-- Repeating legs along a surjection `ζ : I → J`: a point with legs `(y_j)_{j ∈ J}` is also a point
with legs `(y_{ζ i})_{i ∈ I}`. -/
def Point.reindex (a : Point f q n T) : Point f (q ∘ ζ) n T :=
  ⟨a.1 ∘ ζ, Quotient.map
    (FramedModificationChain.restrict fun j ↦ (legsCompl_comp_of_surjective hζ q a.1 j).le).obj
    (fun _ _ ↦ Nonempty.map (FramedModificationChain.restrict _).mapIso) a.2⟩

@[simp] lemma Point.reindex_mk (y : J → (T ⟶ Over.mk f))
    (C : FramedModificationChain n (legsCompl q y)) :
    (Point.mk y C).reindex hζ = Point.mk (y ∘ ζ) ((FramedModificationChain.restrict fun j ↦
      (legsCompl_comp_of_surjective hζ q y j).le).obj C) := (rfl)

@[simp] lemma Point.legs_reindex (a : Point f q n T) : (a.reindex hζ).legs = a.legs ∘ ζ := (rfl)

/-- Repeating legs carries the unit point to the unit point. -/
@[simp] lemma Point.reindex_unit (y : J → (T ⟶ Over.mk f)) :
    (Point.unit q n y).reindex hζ = Point.unit (q ∘ ζ) n (y ∘ ζ) := by
  rw [unit_eq_mk, reindex_mk, unit_eq_mk]
  exact (mk_eq_mk_iff_nonempty_iso.mpr ⟨FramedModificationChain.trivialIsoRestrict _⟩).symm

/-- A point is determined by the point obtained from it by repeating legs. -/
theorem Point.reindex_injective :
    Function.Injective (Point.reindex hζ : Point f q n T → Point f (q ∘ ζ) n T) := by
  intro a b h
  obtain ⟨y, C, rfl⟩ := a.exists_mk_eq
  obtain ⟨z, D, rfl⟩ := b.exists_mk_eq
  rw [reindex_mk, reindex_mk] at h
  obtain ⟨hyz, ⟨e⟩⟩ := mk_eq_mk_iff.mp h
  obtain rfl : y = z := hζ.injective_comp_right hyz
  let R := FramedModificationChain.restrict (n := n) fun j ↦
    (legsCompl_comp_of_surjective hζ q y j).ge
  exact mk_eq_mk_iff_nonempty_iso.mpr ⟨
    (FramedModificationChain.restrictRefl.app C).symm ≪≫
    ((FramedModificationChain.restrictTrans _ _).app C).symm ≪≫
    R.mapIso ((FramedModificationChain.restrictRefl.app _).symm ≪≫ e) ≪≫
    (FramedModificationChain.restrictTrans _ _).app D ≪≫
    FramedModificationChain.restrictRefl.app D⟩

/-- A point of the Grassmannian for `I` comes from a point of the Grassmannian for `J` with legs `y`
if and only if its legs are `(y_{ζ i})_{i ∈ I}`. -/
theorem Point.exists_reindex_eq_iff (a : Point f (q ∘ ζ) n T) (y : J → (T ⟶ Over.mk f)) :
    (∃ b : Point f q n T, b.reindex hζ = a ∧ b.legs = y) ↔ a.legs = y ∘ ζ := by
  constructor
  · rintro ⟨b, rfl, rfl⟩
    exact b.legs_reindex hζ
  · obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
    rw [legs_mk]
    rintro rfl
    refine ⟨.mk y ((FramedModificationChain.restrict fun j ↦
      (legsCompl_comp_of_surjective hζ q y j).ge).obj C), ?_, legs_mk _ _⟩
    rw [reindex_mk]
    exact mk_eq_mk_iff_nonempty_iso.mpr ⟨(FramedModificationChain.restrictTrans _ _).app C ≪≫
      FramedModificationChain.restrictRefl.app C⟩

/-- Repeating legs along the identity does nothing. -/
@[simp] lemma Point.reindex_id (a : Point f q n T) :
    (a.reindex Function.surjective_id : Point f (q ∘ id) n T) = a := by
  obtain ⟨y, C, rfl⟩ := a.exists_mk_eq
  rw [reindex_mk]
  -- The legs `y ∘ id` are `y` by definition.
  exact mk_eq_mk_iff_nonempty_iso.mpr ⟨FramedModificationChain.restrictRefl.app C⟩

/-- Repeating legs along two surjections is repeating them along the composite. -/
@[simp] lemma Point.reindex_reindex {I' : Type*} [Fintype I'] {ξ : I' → I} (hξ : ξ.Surjective)
    (a : Point f q n T) :
    (a.reindex hζ).reindex hξ = (a.reindex (hζ.comp hξ) : Point f (q ∘ ζ ∘ ξ) n T) := by
  obtain ⟨y, C, rfl⟩ := a.exists_mk_eq
  rw [reindex_mk, reindex_mk, reindex_mk]
  -- The legs `(y ∘ ζ) ∘ ξ` are `y ∘ (ζ ∘ ξ)` by definition.
  exact mk_eq_mk_iff_nonempty_iso.mpr ⟨(FramedModificationChain.restrictTrans _ _).app C⟩

end Reindex

section BaseChange

variable [IsSeparated f]

/-- Pullback of framed chains modified at the legs `x_i` along
`φ × id_X : T' ×_B X ⟶ T ×_B X`. -/
def baseChange (φ : T' ⟶ T) (x : I → (T ⟶ Over.mk f)) :
    FramedModificationChain n (legsCompl p x) ⥤
      FramedModificationChain n (legsCompl p fun i ↦ φ ≫ x i) :=
  FramedModificationChain.pullback (baseChangeMap f φ)
    fun j ↦ (legsCompl_comp p φ x j).le

/-- `baseChange φ x` is the pullback of framed chains along
`φ × id_X : T' ×_B X ⟶ T ×_B X`. -/
lemma baseChange_def (φ : T' ⟶ T) (x : I → (T ⟶ Over.mk f)) :
    baseChange (n := n) (p := p) φ x =
      FramedModificationChain.pullback (baseChangeMap f φ)
        fun j ↦ (legsCompl_comp p φ x j).le := (rfl)

/-- Pullback of points of the Beilinson–Drinfeld Grassmannian along `φ : T' ⟶ T`. -/
def Point.map (φ : T' ⟶ T) (a : Point f p n T) : Point f p n T' :=
  ⟨fun i ↦ φ ≫ a.1 i, Quotient.map (baseChange φ a.1).obj
    (fun _ _ ↦ Nonempty.map (baseChange φ a.1).mapIso) a.2⟩

@[simp] lemma Point.map_mk (φ : T' ⟶ T) (x : I → (T ⟶ Over.mk f))
    (C : FramedModificationChain n (legsCompl p x)) :
    (Point.mk x C).map φ = Point.mk (fun i ↦ φ ≫ x i) ((baseChange φ x).obj C) := (rfl)

@[simp] lemma Point.legs_map (φ : T' ⟶ T) (a : Point f p n T) :
    (a.map φ).legs = fun i ↦ φ ≫ a.legs i := (rfl)

@[simp] lemma Point.map_id (a : Point f p n T) : a.map (𝟙 T) = a := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  rw [Point.map_mk, baseChange_def, Point.mk_eq_mk_iff]
  exact ⟨by simp, FramedModificationChain.nonempty_restrict_pullback_iso_of_eq_id
    (baseChangeMap_id f T) _ _ C⟩

/-- Pulling a point back twice is pulling it back along the composite. -/
@[simp] lemma Point.map_map (φ : T' ⟶ T) (ψ : T'' ⟶ T') (a : Point f p n T) :
    (a.map φ).map ψ = a.map (ψ ≫ φ) := by
  obtain ⟨x, C, rfl⟩ := a.exists_mk_eq
  simp only [Point.map_mk, baseChange_def]
  refine Eq.symm <| Point.mk_eq_mk_iff.mpr ⟨by simp, ?_⟩
  exact FramedModificationChain.nonempty_restrict_pullback_iso_of_eq_comp
    (baseChangeMap_comp f ψ φ) _ _ _ _ C

@[simp] lemma Point.map_unit (φ : T' ⟶ T) (x : I → (T ⟶ Over.mk f)) :
    (Point.unit p n x).map φ = Point.unit p n fun i ↦ φ ≫ x i := by
  rw [unit_eq_mk, map_mk, unit_eq_mk, baseChange_def]
  exact (mk_eq_mk_iff_nonempty_iso.mpr ⟨FramedModificationChain.trivialIsoPullback _ _⟩).symm

/-- Repeating legs commutes with pullback of points. -/
lemma Point.map_reindex {ζ : I → J} (hζ : ζ.Surjective) {q : J → Fin k} (φ : T' ⟶ T)
    (a : Point f q n T) : (a.reindex hζ).map φ = (a.map φ).reindex hζ := by
  obtain ⟨y, C, rfl⟩ := a.exists_mk_eq
  rw [reindex_mk, map_mk, map_mk, reindex_mk, baseChange_def, baseChange_def]
  -- Both families of legs are `i ↦ φ ≫ y (ζ i)` by definition.
  exact mk_eq_mk_iff_nonempty_iso.mpr ⟨(FramedModificationChain.restrictPullback _ _ _).app C ≪≫
    ((FramedModificationChain.pullbackRestrict _ _ _).app C).symm⟩

/-- **Rigidity.** If `f` is separated and smooth of relative dimension one, there is at most one
morphism between two framed chains modified at the same legs. Thus the framed chain of a point of
the Beilinson–Drinfeld Grassmannian is determined up to unique isomorphism. -/
instance subsingleton_hom [SmoothOfRelativeDimension 1 f] {x : I → (T ⟶ Over.mk f)}
    (C D : FramedModificationChain n (legsCompl p x)) : Subsingleton (C ⟶ D) :=
  FramedModificationChain.subsingleton_hom (fun _ ↦ inferInstance) C D

end BaseChange

end BDGrassmannian

open BDGrassmannian

variable (f) [IsSeparated f]

/-- The **Beilinson–Drinfeld Grassmannian** of `GL_n` over the finite fibre powers of `f : X ⟶ B`,
as a functor on schemes over `B`. The map `p : I → Fin k` partitions the index set `I` of the legs
into `k` successive, possibly empty, blocks. A `T`-point consists of legs `(x_i)_{i ∈ I}`,
`T`-points of `X` over `B`, and an isomorphism class of chains `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of rank `n`
vector bundles on `T ×_B X` with a trivialization of `E_k`, in which `E_j ⤳ E_{j + 1}` is an
isomorphism away from the graphs of the legs `x_i` with `p i = j`. For `k = 1` it classifies one
modification of the trivial bundle at all legs simultaneously. -/
@[expose, simps]
def bdGrassmannian : (Over B)ᵒᵖ ⥤ Type (max w (u + 1)) where
  obj T := Point f p n T.unop
  map φ := TypeCat.ofHom (Point.map φ.unop)
  map_id T := by ext a; exact a.map_id
  map_comp φ ψ := by ext a; exact (a.map_map φ.unop ψ.unop).symm

/-- The projection of the Beilinson–Drinfeld Grassmannian to the fibre power of `X` indexed by `I`,
recording the legs. The fibre power is given by its functor of points, the families of `T`-points of
`X` over `B` indexed by `I`; the wide pullback of copies of `f` represents this functor, see
`TauCeti.CategoryTheory.Limits.widePullbackRepresentableBy`. -/
@[expose, simps]
def bdGrassmannianLegs :
    bdGrassmannian f p n ⟶
      (FunctorToTypes.pi fun _ : I ↦ yoneda.obj (Over.mk f)) ⋙ uliftFunctor.{u + 1} where
  app T := TypeCat.ofHom fun a ↦ ULift.up a.legs

/-- The unit section of the Beilinson–Drinfeld Grassmannian over the fibre power of `X`, given by
the trivial chain. -/
@[expose, simps]
def bdGrassmannianUnit :
    (FunctorToTypes.pi fun _ : I ↦ yoneda.obj (Over.mk f)) ⋙ uliftFunctor.{u + 1} ⟶
      bdGrassmannian f p n where
  app T := TypeCat.ofHom fun x ↦ Point.unit p n x.down
  naturality T T' φ := by ext x; exact (Point.map_unit φ.unop x.down).symm

@[reassoc (attr := simp)]
lemma bdGrassmannianUnit_comp_bdGrassmannianLegs :
    bdGrassmannianUnit f p n ≫ bdGrassmannianLegs f p n = 𝟙 _ := by
  ext T x
  exact congrArg ULift.up (Point.legs_unit x.down)

end Functor

section Reindex

open BDGrassmannian

variable {I J : Type w} [Fintype I] [Fintype J] (f) [IsSeparated f] {ζ : I → J}
  (q : J → Fin k) (n : ℕ)

/-- The morphism of Beilinson–Drinfeld Grassmannians which repeats legs along a surjection
`ζ : I → J`. -/
@[expose, simps]
def bdGrassmannianReindex (hζ : ζ.Surjective) :
    bdGrassmannian f q n ⟶ bdGrassmannian f (q ∘ ζ) n where
  app T := TypeCat.ofHom (Point.reindex hζ)
  naturality T T' φ := by ext a; exact (a.map_reindex hζ φ.unop).symm

/-- Repeating legs along the identity does nothing. -/
@[simp]
lemma bdGrassmannianReindex_id :
    bdGrassmannianReindex f q n Function.surjective_id = 𝟙 (bdGrassmannian f q n) := by
  ext T a
  exact a.reindex_id

/-- Repeating legs along two surjections is repeating them along the composite. -/
@[reassoc (attr := simp)]
lemma bdGrassmannianReindex_comp {I' : Type w} [Fintype I'] {ξ : I' → I} (hζ : ζ.Surjective)
    (hξ : ξ.Surjective) :
    bdGrassmannianReindex f q n hζ ≫ bdGrassmannianReindex f (q ∘ ζ) n hξ =
      bdGrassmannianReindex f q n (hζ.comp hξ) := by
  ext T a
  exact a.reindex_reindex hζ hξ

/-- Repeating legs lies over the diagonal `X^J ⟶ X^I`. -/
@[reassoc (attr := simp)]
lemma bdGrassmannianReindex_comp_bdGrassmannianLegs (hζ : ζ.Surjective) :
    bdGrassmannianReindex f q n hζ ≫ bdGrassmannianLegs f (q ∘ ζ) n =
      bdGrassmannianLegs f q n ≫
        Functor.whiskerRight (FunctorToTypes.piReindex (fun _ ↦ yoneda.obj (Over.mk f)) ζ)
          uliftFunctor.{u + 1} := by
  ext T a
  exact congrArg ULift.up (a.legs_reindex hζ)

/-- Repeating legs carries the unit section to the unit section, over the diagonal `X^J ⟶ X^I`. -/
@[reassoc (attr := simp)]
lemma bdGrassmannianUnit_comp_bdGrassmannianReindex (hζ : ζ.Surjective) :
    bdGrassmannianUnit f q n ≫ bdGrassmannianReindex f q n hζ =
      Functor.whiskerRight (FunctorToTypes.piReindex (fun _ ↦ yoneda.obj (Over.mk f)) ζ)
          uliftFunctor.{u + 1} ≫
        bdGrassmannianUnit f (q ∘ ζ) n := by
  ext T y
  exact Point.reindex_unit hζ y.down

/-- **Beilinson–Drinfeld Grassmannians restrict to each other along diagonals.** For a surjection
`ζ : I → J`, the Grassmannian for `J` is the pullback of the Grassmannian for `I` along the
diagonal `X^J ⟶ X^I`: when legs in the same block collide, modifications at the distinct legs become
modifications at the common one. -/
theorem isPullback_bdGrassmannianReindex (hζ : ζ.Surjective) :
    IsPullback (bdGrassmannianReindex f q n hζ) (bdGrassmannianLegs f q n)
      (bdGrassmannianLegs f (q ∘ ζ) n)
      (Functor.whiskerRight (FunctorToTypes.piReindex (fun _ ↦ yoneda.obj (Over.mk f)) ζ)
        uliftFunctor.{u + 1}) := by
  refine .of_forall_isPullback_app fun T ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨congr(($(bdGrassmannianReindex_comp_bdGrassmannianLegs f q n hζ)).app T),
      fun a b h ↦ Point.reindex_injective hζ h.1, fun a y h ↦ ?_⟩
  obtain ⟨b, hb, hb'⟩ := (Point.exists_reindex_eq_iff hζ a y.down).mpr (congrArg ULift.down h)
  exact ⟨b, hb, congrArg ULift.up hb'⟩

end Reindex
end
end TauCeti.AlgebraicGeometry
