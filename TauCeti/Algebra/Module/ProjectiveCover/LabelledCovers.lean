/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Simple
public import TauCeti.Algebra.Module.ProjectiveCover.ModuleCat
public import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
public import TauCeti.CategoryTheory.Simple.Classes
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Category.ModuleCat.Simple
import TauCeti.CategoryTheory.Abelian.Projective.Cover
import TauCeti.RingTheory.Semisimple.Wedderburn.Jacobson

/-!
# Labelled projective covers of simple modules

A family of labelled covers chooses one representative of each isomorphism class of simple
objects of `ModuleCat.{v} R`, together with a projective cover of each representative.
The labels can later carry a preorder. Distinct labels represent nonisomorphic simples
even when the preorder puts them in the same stratum.

When `R` is small in universe `v`, a complete family exists exactly when `R` is semiperfect.
This includes semiprimary rings whose regular module has infinite length, and the empty
labelling for the zero ring.

## Main results

* `LabelledCovers.exists_range_not_le` shows that the covering projectives generate every
  module in the chosen universe. For every proper submodule, some map from a covering
  projective has image outside it.
* `LabelledCovers.finite` proves that any such family has finitely many labels, even without
  a smallness assumption on the ring.
* `TauCeti.surjective_pi_of_isProjectiveCover` proves joint surjectivity for any finite
  family of projective covers of pairwise nonisomorphic simples.
* `LabelledCovers.exists_fin` takes one simple per Wedderburn block of the radical quotient
  using `IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing` and
  `RingEquiv.exists_simpleSubmodule_quotient_jacobson_of_pi`. It supplies covers via
  `TauCeti.exists_isProjectiveCover_of_isSimpleModule_of_isSemiperfectRing`.
* `LabelledCovers.isSemiperfectRing` uses Sandomierski's criterion (Theorem 4),
  formalised in `TauCeti.isSemiperfectRing_tfae`.
* `LabelledCovers.existsUnique_nonempty_iso_projective_iff` classifies the finitely generated
  indecomposable projectives using the split lifts of
  `IsEssentialEpi.exists_comp_eq_and_isSplitEpi`.
* `LabelledCovers.relabel` matches two families via `TauCeti.SimpleClasses`.
  `LabelledCovers.exists_iso_projection` uses `IsEssentialEpi.exists_iso` to lift a specified
  isomorphism of the simples to a commuting square of isomorphisms.
* `LabelledCovers.map` transports covers along an equivalence of module categories when the
  target ring is small in the target module universe. The induced bijection on simple classes
  agrees with `TauCeti.SimpleClasses.equiv`.

## References

* F. L. Sandomierski, *On semiperfect and perfect rings*, Proc. Amer. Math. Soc. **21** (1969),
  205–207, Theorem 4.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., §§3, 23–24.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of
  Associative Algebras*, Vol. 1, §I.5.
-/

public section

open CategoryTheory

namespace TauCeti

/-- Representatives of all simple objects of `ModuleCat.{v} R` up to isomorphism, without
repetition and with chosen projective covers.
The index type is independent of any order or choice of strata. -/
structure LabelledCovers.{u, v, w} (R : Type u) [Ring R] (I : Type w) where
  /-- The simple at each label. -/
  L : I → ModuleCat.{v} R
  /-- The covering projectives. -/
  P : I → ModuleCat.{v} R
  /-- Each representative is simple. -/
  simple (i : I) : Simple (L i)
  /-- Every simple object of `ModuleCat.{v} R` is isomorphic to a representative. -/
  complete (M : ModuleCat.{v} R) [Simple M] : ∃ i, Nonempty (M ≅ L i)
  /-- Isomorphic representatives have the same label. -/
  distinct (i j : I) : Nonempty (L i ≅ L j) → i = j
  /-- The chosen maps to the simples. -/
  projection (i : I) : P i ⟶ L i
  /-- The maps are projective covers in the sense of Bass. -/
  cover (i : I) : IsProjectiveCover (projection i).hom

attribute [instance] LabelledCovers.simple

namespace LabelledCovers

universe u v w u' v' w' w''

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

instance (i : I) : Module.Projective R (D.P i) := (D.cover i).projective

instance (i : I) : Module.Finite R (D.P i) := (D.cover i).finite

instance (i : I) : Epi (D.projection i) := (D.cover i).isEssentialEpi.epi

/-- The labels are in bijection with the simple isomorphism classes. -/
noncomputable def simpleClassesEquiv : I ≃ SimpleClasses (ModuleCat.{v} R) :=
  SimpleClasses.equivOfFamily D.L D.complete D.distinct

@[simp]
theorem simpleClassesEquiv_apply (i : I) :
    D.simpleClassesEquiv i = SimpleClasses.classOf (D.L i) := by
  rw [simpleClassesEquiv, SimpleClasses.equivOfFamily_apply]

/-- The chosen cover maps are nonzero because their targets are simple. -/
@[simp]
theorem projection_ne_zero (i : I) : D.projection i ≠ 0 :=
  fun h ↦ Simple.not_isZero (D.L i) (Limits.IsZero.of_epi_eq_zero (D.projection i) h)

/-- A module with a simple quotient receives a nonzero map from its covering projective. -/
theorem exists_ne_zero_of_epi {i : I} {M : ModuleCat.{v} R} (p : M ⟶ D.L i) [Epi p] :
    ∃ f : D.P i ⟶ M, f ≠ 0 := by
  obtain ⟨f, hf⟩ := Projective.factors (D.projection i) p
  exact ⟨f, fun h ↦ D.projection_ne_zero i (by rw [← hf, h, Limits.zero_comp])⟩

section Comparison

variable {J : Type w'} {K : Type w''} (E : LabelledCovers.{u, v} R J)

/-- The unique matching of labels induced by the simple isomorphism classes. -/
noncomputable def relabel : I ≃ J := D.simpleClassesEquiv.trans E.simpleClassesEquiv.symm

/-- The matching label is characterized by the simple it represents. -/
theorem relabel_eq_iff (i : I) (j : J) :
    D.relabel E i = j ↔ Nonempty (D.L i ≅ E.L j) := by
  rw [relabel, Equiv.trans_apply, Equiv.symm_apply_eq, simpleClassesEquiv_apply,
    simpleClassesEquiv_apply, SimpleClasses.classOf_eq_iff_nonempty_iso]

@[simp]
theorem relabel_self : D.relabel D = Equiv.refl I := by
  rw [relabel, Equiv.self_trans_symm]

/-- Relabelling via any intermediate choice gives the same matching. -/
@[simp]
theorem relabel_trans (F : LabelledCovers.{u, v} R K) :
    (D.relabel E).trans (E.relabel F) = D.relabel F := by
  ext i
  simp [relabel]

/-- Any given isomorphism of the simple representatives lifts to an isomorphism of their
covers. The lift need not be unique. -/
theorem exists_iso_projection {i : I} {j : J} (a : D.L i ≅ E.L j) :
    ∃ b : D.P i ≅ E.P j, b.hom ≫ E.projection j = D.projection i ≫ a.hom :=
  ((D.cover i).isEssentialEpi.comp (isEssentialEpi_of_isIso a.hom)).exists_iso
    (E.cover j).isEssentialEpi

/-- Two choices of covers give isomorphic arrows at matching labels. -/
theorem exists_iso_relabel (i : I) :
    ∃ (a : D.L i ≅ E.L (D.relabel E i)) (b : D.P i ≅ E.P (D.relabel E i)),
      b.hom ≫ E.projection (D.relabel E i) = D.projection i ≫ a.hom := by
  obtain ⟨a⟩ := (D.relabel_eq_iff E i _).mp rfl
  exact ⟨a, D.exists_iso_projection E a⟩

/-- A simple module is the head at `i` exactly when it receives a nonzero map from the
cover at `i`. This test works without choosing a division-ring basis. -/
theorem nonempty_iso_simple_iff_exists_ne_zero (i : I) (S : ModuleCat.{v} R) [Simple S] :
    Nonempty (D.L i ≅ S) ↔ ∃ f : D.P i ⟶ S, f ≠ 0 :=
  (D.cover i).isEssentialEpi.nonempty_iso_iff_exists_ne_zero S

/-- Matching the projective sources gives exactly the same relabelling as matching the
simple quotients. -/
theorem relabel_eq_iff_nonempty_iso_projective (i : I) (j : J) :
    D.relabel E i = j ↔ Nonempty (D.P i ≅ E.P j) := by
  rw [D.relabel_eq_iff]
  constructor
  · rintro ⟨a⟩
    obtain ⟨b, -⟩ := D.exists_iso_projection E a
    exact ⟨b⟩
  · rintro ⟨b⟩
    exact (D.nonempty_iso_simple_iff_exists_ne_zero i _).mpr ⟨b.hom ≫ E.projection j, by simp⟩

/-- The covering projectives have no repetitions up to isomorphism. -/
@[simp]
theorem nonempty_iso_projective_iff (i j : I) : Nonempty (D.P i ≅ D.P j) ↔ i = j := by
  rw [← D.relabel_eq_iff_nonempty_iso_projective, relabel_self, Equiv.refl_apply]

/-- Pull a labelling back along an equivalence of index types. This changes the names of
the labels while retaining the actual representatives, projectives and maps. -/
def reindex (e : J ≃ I) : LabelledCovers.{u, v} R J where
  L j := D.L (e j)
  P j := D.P (e j)
  simple j := D.simple (e j)
  complete M _ := by
    obtain ⟨i, h⟩ := D.complete M
    exact ⟨e.symm i, by simpa using h⟩
  distinct i j h := e.injective (D.distinct _ _ h)
  projection j := D.projection (e j)
  cover j := D.cover (e j)

@[simp]
theorem reindex_L (e : J ≃ I) (j : J) : (D.reindex e).L j = D.L (e j) := by
  simp [reindex]

@[simp]
theorem reindex_P (e : J ≃ I) (j : J) : (D.reindex e).P j = D.P (e j) := by
  simp [reindex]

@[simp]
theorem reindex_projection (e : J ≃ I) (j : J) :
    (D.reindex e).projection j = eqToHom (D.reindex_P e j) ≫ D.projection (e j) ≫
      eqToHom (D.reindex_L e j).symm := by
  exact eq_conj_eqToHom (D.projection (e j))

/-- Matching the reindexed family with the original one recovers the given equivalence. -/
@[simp]
theorem relabel_reindex (e : J ≃ I) : (D.reindex e).relabel D = e := by
  ext j
  rw [relabel_eq_iff, reindex_L]
  exact ⟨Iso.refl _⟩

end Comparison

/-- A module is isomorphic to the cover source at exactly one label if and only if it is
finitely generated, projective and indecomposable. For the reverse implication, lift a
simple quotient to a split epimorphism onto its projective cover. Indecomposability
forces the section to be bijective. -/
theorem existsUnique_nonempty_iso_projective_iff (M : ModuleCat.{v} R) :
    (∃! i, Nonempty (M ≅ D.P i)) ↔
      Module.Finite R M ∧ Module.Projective R M ∧ IsIndecomposableModule R M := by
  constructor
  · rintro ⟨i, ⟨e⟩, -⟩
    exact ⟨Module.Finite.equiv e.symm.toLinearEquiv,
      Module.Projective.of_equiv e.symm.toLinearEquiv,
      (D.cover i).isIndecomposableModule.of_linearEquiv e.symm.toLinearEquiv⟩
  · rintro ⟨hfin, hproj, hind⟩
    have := hind.nontrivial
    obtain ⟨S, hS, p, hp⟩ := ModuleCat.exists_epi_simple M
      (fun h ↦ not_subsingleton M (ModuleCat.isZero_iff_subsingleton.mp h))
    obtain ⟨i, ⟨a⟩⟩ := D.complete S
    obtain ⟨q, -, hq⟩ := (D.cover i).isEssentialEpi.exists_comp_eq_and_isSplitEpi
      (f := p ≫ a.hom) inferInstance
    have := (D.cover i).isIndecomposableModule.nontrivial
    have hcomp : q.hom ∘ₗ (section_ q).hom = LinearMap.id := by
      rw [← ModuleCat.hom_comp, IsSplitEpi.id, ModuleCat.hom_id]
    have hbij : Function.Bijective (section_ q).hom :=
      hind.bijective_of_bijective_comp (g := q.hom) (by
        rw [hcomp, LinearMap.id_coe]
        exact Function.bijective_id)
    let e : D.P i ≅ M := (LinearEquiv.ofBijective (section_ q).hom hbij).toModuleIso
    refine ⟨i, ⟨e.symm⟩, ?_⟩
    rintro j ⟨b⟩
    exact (D.nonempty_iso_projective_iff j i).mp ⟨b.symm ≪≫ e.symm⟩

/-- Some cover source maps outside any given proper submodule. In the cyclic module
generated by an element outside the submodule, lift a cover of a simple quotient. -/
theorem exists_range_not_le {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hN : N ≠ ⊤) :
    ∃ (i : I) (g : D.P i →ₗ[R] M), ¬ LinearMap.range g ≤ N := by
  obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top N hN
  let U := Submodule.span R {x}
  have hu : N.comap U.subtype ≠ ⊤ := by
    rwa [ne_eq, Submodule.comap_subtype_eq_top, Submodule.span_singleton_le_iff_mem]
  obtain ⟨K, hK, hNK⟩ := (eq_top_or_exists_le_coatom _).resolve_left hu
  have := isSimpleModule_iff_isCoatom.mpr hK
  obtain ⟨i, ⟨a⟩⟩ := D.complete (ModuleCat.of R (U ⧸ K))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property K.mkQ (D.projection i ≫ a.inv).hom
    K.mkQ_surjective
  refine ⟨i, U.subtype ∘ₗ g, fun h ↦ ?_⟩
  rw [LinearMap.range_comp, Submodule.map_le_iff_le_comap] at h
  have hz : D.projection i ≫ a.inv = 0 := ModuleCat.hom_ext (by
    rw [← hg, ModuleCat.hom_zero, ← LinearMap.range_le_ker_iff, Submodule.ker_mkQ]
    exact h.trans hNK)
  simp at hz

/-- A complete family of labelled covers has finitely many labels in any module universe.
Otherwise take a countable product of distinct simple representatives. Every map from a cover
source lands in the finitely supported vectors, but the cover sources generate the product. -/
theorem finite (C : LabelledCovers.{u, v} R I) : Finite I := by
  apply Finite.of_not_infinite
  intro h
  let f := Infinite.natEmbedding I
  have (n : ℕ) := IsSimpleModule.nontrivial R (C.L (f n))
  let N : Submodule R (∀ n, C.L (f n)) := LinearMap.range (DFinsupp.coeFnLinearMap R)
  have hN : N ≠ ⊤ := by
    choose x hx using fun n ↦ exists_ne (0 : C.L (f n))
    intro he
    obtain ⟨z, hz⟩ : x ∈ N := he.symm ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := z.finite_support.exists_notMem
    exact hx n (by rw [← hz, DFinsupp.coeFnLinearMap_apply]; exact not_ne_iff.mp hn)
  obtain ⟨i, g, hg⟩ := C.exists_range_not_le N hN
  obtain ⟨r, hr⟩ := f.injective.hasLeftInverse
  apply hg
  rintro _ ⟨y, rfl⟩
  -- A nonzero coordinate forces the corresponding simple to have label i.
  refine ⟨DFinsupp.single (r i) (g y (r i)), ?_⟩
  funext n
  rw [DFinsupp.coeFnLinearMap_apply]
  by_cases hn : n = r i
  · subst n
    rw [DFinsupp.single_eq_same]
  rw [DFinsupp.single_eq_of_ne hn]
  let p : C.P i →ₗ[R] C.L (f n) := LinearMap.proj n ∘ₗ g
  have hp : (ModuleCat.ofHom p : C.P i ⟶ C.L (f n)) = 0 := by
    by_contra hne
    have hi := C.distinct _ _ ((C.nonempty_iso_simple_iff_exists_ne_zero i _).mpr
      ⟨ModuleCat.ofHom p, hne⟩)
    exact hn (by rw [hi, hr n])
  simpa [ModuleCat.ofHom_apply, p] using (ConcreteCategory.congr_hom hp y).symm

/-- Surjections from a common module onto a finite family of projective covers of
pairwise nonisomorphic simples are jointly surjective. A simple quotient of the product
can see only one coordinate. The simple modules need not exhaust all isomorphism classes. -/
theorem _root_.TauCeti.surjective_pi_of_isProjectiveCover [Finite I]
    {L : I → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    [∀ i, IsSimpleModule R (L i)]
    {P : I → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    {f : ∀ i, P i →ₗ[R] L i} (hf : ∀ i, IsProjectiveCover (f i))
    (hL : ∀ i j, Nonempty (L i ≃ₗ[R] L j) → i = j)
    {M : Type*} [AddCommMonoid M] [Module R M]
    {p : ∀ i, M →ₗ[R] P i} (hp : ∀ i, Function.Surjective (p i)) :
    Function.Surjective (LinearMap.pi p) := by
  classical
  let (i : I) := Module.addCommMonoidToAddCommGroup R (M := P i)
  have (i : I) := (hf i).finite
  rw [← LinearMap.range_eq_top]
  refine (eq_top_or_exists_le_coatom _).resolve_right ?_
  rintro ⟨K, hK, hle⟩
  have := isSimpleModule_iff_isCoatom.mpr hK
  have := IsSimpleModule.nontrivial R ((∀ i, P i) ⧸ K)
  let g := fun i ↦ K.mkQ ∘ₗ LinearMap.single R P i
  have iso (i : I) (hi : g i ≠ 0) : Nonempty (L i ≃ₗ[R] ((∀ j, P j) ⧸ K)) := by
    obtain ⟨a, ha⟩ := (hf i).exists_comp_eq (g i)
    exact ⟨LinearEquiv.ofBijective a (LinearMap.bijective_of_ne_zero fun h ↦
      hi (by rw [← ha, h, LinearMap.zero_comp]))⟩
  apply LinearMap.ne_zero_of_surjective K.mkQ_surjective
  refine LinearMap.pi_ext' fun i ↦ ?_
  rw [LinearMap.zero_comp]
  by_contra hi
  -- The simple quotient sees only this coordinate, so it cannot kill the joint image.
  have hfactor : K.mkQ = g i ∘ₗ LinearMap.proj i := by
    refine LinearMap.pi_ext' fun j ↦ ?_
    rw [LinearMap.comp_assoc]
    by_cases hij : i = j
    · subst j
      rw [LinearMap.proj_comp_single_same, LinearMap.comp_id]
    rw [LinearMap.proj_comp_single_ne _ _ _ _ hij, LinearMap.comp_zero]
    by_contra hj
    exact hij (hL i j ⟨(iso i hi).some.trans (iso j hj).some.symm⟩)
  have hz : K.mkQ ∘ₗ LinearMap.pi p = 0 := LinearMap.range_le_ker_iff.mp (by
    rw [Submodule.ker_mkQ]
    exact hle)
  rw [hfactor, LinearMap.comp_assoc, LinearMap.proj_pi] at hz
  exact hi ((LinearMap.cancel_right (hp i)).mp (hz.trans (LinearMap.zero_comp _).symm))

section Existence

variable [Small.{v} R]

section OfSimples

variable (R) [IsSemiperfectRing R] (L : I → ModuleCat.{v} R)
    (simple : ∀ i, Simple (L i))
    (complete : ∀ (M : ModuleCat.{v} R) [Simple M], ∃ i, Nonempty (M ≅ L i))
    (distinct : ∀ i j, Nonempty (L i ≅ L j) → i = j)

/-- If a semiperfect ring `R` is small in universe `v`, a complete family of pairwise
nonisomorphic simple objects of `ModuleCat.{v} R` can be equipped with projective covers
in the same category, retaining the chosen representatives. -/
noncomputable def ofSimples : LabelledCovers.{u, v} R I := by
  have h (i : I) : ∃ (P : ModuleCat.{v} R) (p : P ⟶ L i), IsProjectiveCover p.hom := by
    obtain ⟨P, _, _, p, hp⟩ := exists_isProjectiveCover_of_isSimpleModule_of_isSemiperfectRing
      (R := R) (L i)
    have := hp.finite
    have := Module.Finite.small.{v} R P
    refine ⟨ModuleCat.of R (Shrink.{v} P),
      ModuleCat.ofHom (p ∘ₗ (Shrink.linearEquiv.{v} R P).toLinearMap), ?_⟩
    rw [ModuleCat.hom_ofHom]
    exact hp.comp_linearEquiv (Shrink.linearEquiv.{v} R P)
  choose P p hp using h
  exact ⟨L, P, simple, complete, distinct, p, hp⟩

@[simp]
theorem ofSimples_L (i : I) : (ofSimples R L simple complete distinct).L i = L i := by
  simp [ofSimples]

end OfSimples

variable (R) in
/-- A semiperfect ring `R` small in universe `v` admits a complete family of labelled
projective covers in `ModuleCat.{v} R` indexed by `Fin n` for some `n`. Use one simple per
Wedderburn block, since primitive idempotents in one block can have isomorphic heads. -/
theorem exists_fin [IsSemiperfectRing R] :
    ∃ n : ℕ, Nonempty (LabelledCovers.{u, v} R (Fin n)) := by
  obtain ⟨n, K, d, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ Ring.jacobson R)
  obtain ⟨L, hs, hi, hc⟩ := e.exists_simpleSubmodule_quotient_jacobson_of_pi
  have (i : Fin n) := Module.Finite.small.{v} R (L i)
  let f (i : Fin n) := Shrink.linearEquiv.{v} R (L i)
  refine ⟨n, ⟨ofSimples R (fun i ↦ ModuleCat.of R (Shrink.{v} (L i))) (fun i ↦ ?_) ?_ ?_⟩⟩
  · exact simple_iff_isSimpleModule.mpr ((f i).isSimpleModule_iff.mpr (hs i))
  · intro M _
    obtain ⟨i, ⟨a⟩⟩ := hc M
    exact ⟨i, ⟨(a.trans (f i).symm).toModuleIso⟩⟩
  · rintro i j ⟨a⟩
    exact hi i j ⟨((f i).symm.trans a.toLinearEquiv).trans (f j)⟩

/-- A complete family of covers forces semiperfectness whenever the ring is small in the
module universe. No finiteness assumption on the set of labels is required. -/
theorem isSemiperfectRing (C : LabelledCovers.{u, v} R I) : IsSemiperfectRing R := by
  apply ((isSemiperfectRing_tfae (R := R)).out 4 1).mp
  intro M _ _ _
  have := Module.Finite.small.{v} R M
  let e := Shrink.linearEquiv.{v} R M
  have := IsSimpleModule.congr e
  obtain ⟨i, ⟨a⟩⟩ := C.complete (ModuleCat.of R (Shrink.{v} M))
  let b := a.symm.toLinearEquiv.trans e
  have := Module.Finite.small.{u} R (C.P i)
  refine ⟨Shrink.{u} (C.P i), inferInstance, inferInstance, _,
    ((C.cover i).comp_linearEquiv (Shrink.linearEquiv.{u} R (C.P i))).comp b.surjective ?_⟩
  rw [LinearEquiv.ker]
  exact isSuperfluous_bot

end Existence

section Equivalence

variable {S : Type u'} [Ring S] [Small.{v'} S]

/-- Transport a labelled family of projective covers along an equivalence of module categories.
Smallness of the target ring in the target module universe lets us recover module projectivity
from categorical projectivity. -/
def map (e : ModuleCat.{v} R ≌ ModuleCat.{v'} S) : LabelledCovers.{u', v'} S I where
  L i := e.functor.obj (D.L i)
  P i := e.functor.obj (D.P i)
  simple i := simple_obj e.functor (D.L i)
  complete M _ := by
    let _ := simple_obj e.inverse M
    obtain ⟨i, ⟨a⟩⟩ := D.complete (e.inverse.obj M)
    exact ⟨i, ⟨(e.counitIso.app M).symm ≪≫ e.functor.mapIso a⟩⟩
  distinct i j := fun ⟨a⟩ ↦ D.distinct i j ⟨e.functor.preimageIso a⟩
  projection i := e.functor.map (D.projection i)
  cover i := isProjectiveCover_iff_projective_and_isEssentialEpi.mpr
    ⟨(e.map_projective_iff _).mpr (D.cover i).projective_obj,
      (e.functor.isEssentialEpi_map_iff _).mpr (D.cover i).isEssentialEpi⟩

@[simp]
theorem map_L (e : ModuleCat.{v} R ≌ ModuleCat.{v'} S) (i : I) :
    (D.map e).L i = e.functor.obj (D.L i) := by
  simp [map]

@[simp]
theorem map_P (e : ModuleCat.{v} R ≌ ModuleCat.{v'} S) (i : I) :
    (D.map e).P i = e.functor.obj (D.P i) := by
  simp [map]

@[simp]
theorem map_projection (e : ModuleCat.{v} R ≌ ModuleCat.{v'} S) (i : I) :
    (D.map e).projection i = eqToHom (D.map_P e i) ≫ e.functor.map (D.projection i) ≫
      eqToHom (D.map_L e i).symm := by
  exact eq_conj_eqToHom (e.functor.map (D.projection i))

/-- Mapping a labelled family transports its labels by the induced equivalence on simple classes. -/
theorem simpleClassesEquiv_map (e : ModuleCat.{v} R ≌ ModuleCat.{v'} S) :
    (D.map e).simpleClassesEquiv = D.simpleClassesEquiv.trans (SimpleClasses.equiv e) := by
  ext i
  simp only [simpleClassesEquiv_apply, Equiv.trans_apply, map_L, SimpleClasses.equiv_apply_classOf]

/-- Transporting two families along the same equivalence preserves their matching of labels. -/
@[simp]
theorem relabel_map {J : Type w'} (E : LabelledCovers.{u, v} R J)
    (e : ModuleCat.{v} R ≌ ModuleCat.{v'} S) :
    (D.map e).relabel (E.map e) = D.relabel E := by
  ext i
  simp only [relabel, simpleClassesEquiv_map, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_apply_apply]

end Equivalence

end LabelledCovers

end TauCeti
