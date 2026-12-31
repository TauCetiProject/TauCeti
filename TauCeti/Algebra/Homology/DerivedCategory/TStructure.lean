/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import TauCeti.CategoryTheory.Triangulated.TStructure.Nondegenerate
import Mathlib.Data.Int.Interval
import TauCeti.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.CategoryTheory.Triangulated.TStructure.PostnikovTower

/-!
# Cohomology of the truncations of the canonical t-structure

For the canonical t-structure `DerivedCategory.TStructure.t` on the derived category `D(C)` of an
abelian category, an object is `≥ n` (resp. `≤ n`) exactly when its cohomology vanishes in
degrees `< n` (resp. `> n`) (Mathlib's `DerivedCategory.isGE_iff`, `DerivedCategory.isLE_iff`),
and it is zero exactly when its cohomology vanishes in every degree
(`DerivedCategory.isZero_iff_forall_isZero_homologyFunctor_obj`). It is bounded exactly when its
cohomology vanishes outside a finite set of degrees
(`DerivedCategory.bounded_iff_exists_finset_isZero_homology`). In particular the canonical
t-structure is nondegenerate (`DerivedCategory.isNondegenerate_t`). This file records how the
truncation functors act on cohomology and identifies the objects of the heart with the objects of
`C`.

* An object of `C` placed in degree `n` has no cohomology in the other degrees
  (`DerivedCategory.isZero_homologyFunctor_obj_singleFunctor_obj`).
* A chain map is an epimorphism on `Hⁿ` exactly when its image in `D(C)` is
  (`DerivedCategory.epi_homologyFunctor_map_Q_map_iff`), and a quasi-isomorphism in degree `n`
  exactly when its image in `D(C)` is an isomorphism on `Hⁿ`
  (`DerivedCategory.isIso_homologyFunctor_map_Q_map_iff`). The cone of a morphism of objects `≤ b`
  which is an epimorphism on `Hᵇ` is `≤ b - 1` (`DerivedCategory.isLE_obj₃_of_epi`). The
  fibre of a morphism which is an epimorphism on `Hⁿ` and an isomorphism on `Hⁱ` for `i > n` is
  `≤ n` (`DerivedCategory.isLE_obj₁_of_epi_of_isIso`). For a complex
  `L` in degrees `≤ c`, a morphism `A ⟶ Lᶜ` whose composite with `Lᶜ ⟶ Hᶜ(L)` is an epimorphism
  gives a distinguished triangle whose first two objects are isomorphic to `A` placed in degree `c`
  and to `L`, and whose third object is `≤ c - 1`
  (`DerivedCategory.exists_distTriang_of_epi_comp_pOpcycles`).
* A morphism from an object `≥ p` to an object `≤ p` factors through an object of `C` placed in
  degree `p` (`DerivedCategory.exists_comp_singleFunctor_eq`).
* In a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `Z ≥ n`, the map `X ⟶ Y` induces an
  isomorphism on `Hᵠ` for `q < n`
  (`CategoryTheory.Pretriangulated.Triangle.isIso_homologyFunctor_map_mor₁_of_isGE`) and a
  monomorphism for `q ≤ n`
  (`CategoryTheory.Pretriangulated.Triangle.mono_homologyFunctor_map_mor₁_of_isGE`). If `X ≤ n`,
  the map `Y ⟶ Z` induces an isomorphism on `Hᵠ` for `n < q`
  (`CategoryTheory.Pretriangulated.Triangle.isIso_homologyFunctor_map_mor₂_of_isLE`) and an
  epimorphism for `n ≤ q`
  (`CategoryTheory.Pretriangulated.Triangle.epi_homologyFunctor_map_mor₂_of_isLE`).
* So the map `τ_{<n} X ⟶ X` induces an isomorphism on `Hᵠ` for `q < n`
  (`DerivedCategory.isIso_homologyFunctor_map_truncLTι_app`), and the map `X ⟶ τ_{≥n} X` induces an
  isomorphism on `Hᵠ` for `n ≤ q` (`DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app`).
  Consequently `τ_{≥n} f` is an isomorphism exactly when `f` induces isomorphisms on `Hᵠ` for
  `n ≤ q` (`DerivedCategory.isIso_truncGE_map_iff_isIso_homologyFunctor_map`), and an object `≥ n`
  is determined up to isomorphism by a morphism to it with this property
  (`DerivedCategory.exists_iso_of_isIso_homology_of_isGE`).
* `DerivedCategory.isIso_descTruncGE_iff` detects isomorphisms from `τ_{≥n} X` to an object in
  degrees at least `n` on the cohomology of the original map in degrees at least `n`.
* Let `G` be a triangulated functor from a pretriangulated category with a t-structure to `D(C)`,
  with its canonical t-structure. If `G` is left t-exact, the map `G(τ_{≤ n} X) ⟶ G(X)` induces an
  isomorphism on `Hᵠ` for `q ≤ n`
  (`CategoryTheory.Functor.isIso_homologyFunctor_map_map_truncLEι_app`) and a monomorphism
  for `q ≤ n + 1` (`CategoryTheory.Functor.mono_homologyFunctor_map_map_truncLEι_app`). If `G` is
  right t-exact instead, the map `G(X) ⟶ G(τ_{≥ n} X)` induces an isomorphism on `Hᵠ` for `n ≤ q`
  (`CategoryTheory.Functor.isIso_homologyFunctor_map_map_truncGEπ_app`) and an epimorphism for
  `n - 1 ≤ q` (`CategoryTheory.Functor.epi_homologyFunctor_map_map_truncGEπ_app`).
* An object `Y` that is both `≥ q` and `≤ q` is isomorphic to its cohomology `Hᵠ(Y)` placed in
  degree `q` (`DerivedCategory.isoSingleFunctorHomology`), by an isomorphism which induces the
  canonical one on `Hᵠ` (`DerivedCategory.homologyFunctor_map_isoSingleFunctorHomology_hom`).
  This determines it, since morphisms from an object `≤ q` to an object `≥ q` are determined on
  `Hᵠ` (`DerivedCategory.hom_ext_of_isLE_of_isGE`), and it is natural in `Y`
  (`DerivedCategory.isoSingleFunctorHomology_hom_naturality`).
* Combining the two, `Hᵠ(τ_{≥q} τ_{<q+1} X) ≅ Hᵠ(X)` (`DerivedCategory.homologyTruncGETruncLTIso`),
  and the truncation `τ_{≥q} τ_{<q+1} X` is `Hᵠ(X)` placed in degree `q`
  (`DerivedCategory.truncGETruncLTIsoSingleFunctor`), naturally in `X`
  (`DerivedCategory.truncGETruncLTIsoSingleFunctor_hom_naturality`). This is the identification of
  the `t`-cohomology objects of `X` with its cohomology, which computes the first page of the
  spectral sequence of the truncations of `X`.
* For an object `Y` which is `≤ q` and an object `B` of `C`, morphisms `Y ⟶ B[-q]` are the
  morphisms `Hᵠ(Y) ⟶ B` (`DerivedCategory.homAddEquivOfIsLE`). Hence if `f : Y ⟶ B₀[-q]` induces
  an isomorphism on `Hᵠ`, every morphism `Y ⟶ B[-q]` factors uniquely through `f`
  (`DerivedCategory.homAddEquivOfIsIsoHomologyMap`).
* For a property `P` of objects of `C` invariant under isomorphism, an object `Y` is isomorphic to
  an object with `P` placed in degree `q` exactly when its cohomology vanishes outside degree `q`
  and `Hᵠ(Y)` has `P` (`DerivedCategory.exists_iso_singleFunctor_iff`).

## References

* A. A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982), §1.3.
* [Stacks Project, Lemma 13.16.1 (Tag 05TC)](https://stacks.math.columbia.edu/tag/05TC), for a left
  t-exact functor `G` which is a right derived functor
-/

public section

open CategoryTheory Limits Triangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open TStructure ZeroObject

/-- An object of the derived category is zero exactly when its cohomology vanishes in every
degree. -/
lemma isZero_iff_forall_isZero_homologyFunctor_obj (X : DerivedCategory C) :
    IsZero X ↔ ∀ n : ℤ, IsZero ((homologyFunctor C n).obj X) := by
  refine ⟨fun h n ↦ (homologyFunctor C n).map_isZero h, fun h ↦ ?_⟩
  have : IsIso (0 : X ⟶ 0) := (isIso_iff C _).2 fun n ↦
    (h n).isIso ((homologyFunctor C n).map_isZero (isZero_zero _)) _
  exact (isZero_zero _).of_iso (asIso (0 : X ⟶ 0))

/-- An object of the derived category is bounded exactly when its homology vanishes outside a finite
set of degrees. -/
theorem bounded_iff_exists_finset_isZero_homology {K : DerivedCategory C} :
    t.bounded K ↔ ∃ s : Finset ℤ, ∀ n ∉ s, IsZero ((homologyFunctor C n).obj K) := by
  constructor
  · rintro ⟨⟨a, _⟩, ⟨b, _⟩⟩
    refine ⟨Finset.Icc a b, fun n hn ↦ ?_⟩
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    exact hn.elim (K.isZero_of_isGE a n ·) (K.isZero_of_isLE b n ·)
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha⟩ := s.bddBelow
    obtain ⟨b, hb⟩ := s.bddAbove
    exact ⟨⟨a, (K.isGE_iff a).2 fun n hn ↦ hs n fun h ↦ (ha h).not_gt hn⟩,
      ⟨b, (K.isLE_iff b).2 fun n hn ↦ hs n fun h ↦ (hb h).not_gt hn⟩⟩

/-- The canonical t-structure on `D(C)` is nondegenerate: an object which is `≤ n` for every `n`,
or `≥ n` for every `n`, has no cohomology, so it is zero. -/
instance isNondegenerate_t : (t : TStructure (DerivedCategory C)).IsNondegenerate where
  isZero_of_forall_isLE X h := (isZero_iff_forall_isZero_homologyFunctor_obj X).2 fun n ↦
    (isLE_iff X (n - 1)).1 (h (n - 1)) n (by omega)
  isZero_of_forall_isGE X h := (isZero_iff_forall_isZero_homologyFunctor_obj X).2 fun n ↦
    (isGE_iff X (n + 1)).1 (h (n + 1)) n (by omega)

/-- An object with zero cohomology in every degree is zero. -/
lemma isZero_of_isZero_homology {X : DerivedCategory C}
    (h : ∀ i, IsZero ((homologyFunctor C i).obj X)) : IsZero X := by
  have : X.IsLE 0 := (isLE_iff X 0).2 fun i _ ↦ h i
  have : X.IsGE 1 := (isGE_iff X 1).2 fun i _ ↦ h i
  exact t.isZero X 0 1

/-- An object placed in degree `n` has no cohomology in degrees `m ≠ n`. -/
lemma isZero_homologyFunctor_obj_singleFunctor_obj (X : C) {n m : ℤ} (h : m ≠ n) :
    IsZero ((homologyFunctor C m).obj ((singleFunctor C n).obj X)) := by
  obtain h | h := lt_or_gt_of_ne h
  · exact isZero_of_isGE _ n m h
  · exact isZero_of_isLE _ n m h

/-- A chain map is an epimorphism on cohomology in degree `n` exactly when its image in the derived
category is. -/
lemma epi_homologyFunctor_map_Q_map_iff {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    Epi ((homologyFunctor C n).map (Q.map φ)) ↔ Epi (HomologicalComplex.homologyMap φ n) :=
  (MorphismProperty.epimorphisms C).arrow_mk_iso_iff
    (Arrow.isoMk ((homologyFunctorFactors C n).app K) ((homologyFunctorFactors C n).app L)
      (homologyFunctorFactors_hom_naturality φ n).symm)

/-- A chain map is a quasi-isomorphism in degree `n` exactly when the morphism it induces in the
derived category is an isomorphism on `Hⁿ`. -/
lemma isIso_homologyFunctor_map_Q_map_iff {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    IsIso ((homologyFunctor C n).map (Q.map φ)) ↔ QuasiIsoAt φ n := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact NatIso.isIso_map_iff (homologyFunctorFactors C n) φ

/-- In a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` such that `X` and `Y` have cohomology in degrees
`≤ b` and `X ⟶ Y` is an epimorphism on `Hᵇ`, the cohomology of `Z` lies in degrees `< b`. -/
lemma isLE_obj₃_of_epi (T : Pretriangulated.Triangle (DerivedCategory C)) (hT : T ∈ distTriang _)
    {n b : ℤ} (hnb : n + 1 = b) (h₁ : T.obj₁.IsLE b) (h₂ : T.obj₂.IsLE b)
    (h : Epi ((homologyFunctor C b).map T.mor₁)) : T.obj₃.IsLE n := by
  refine (isLE_iff _ _).2 fun i hi ↦ (HomologySequence.exact₃ T hT i (i + 1)).isZero_of_both_zeros
    ?_ ((T.obj₁.isZero_of_isLE b (i + 1) (by lia)).eq_of_tgt _ _)
  obtain rfl | hi' := eq_or_ne i b
  · exact (HomologySequence.epi_homologyMap_mor₁_iff T hT i).1 h
  · exact (T.obj₂.isZero_of_isLE b i (by lia)).eq_of_src _ _

/-- In a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` such that `Y ⟶ Z` is an epimorphism on `Hⁿ` and
an isomorphism on `Hⁱ` for `i > n`, the cohomology of `X` lies in degrees `≤ n`. -/
lemma isLE_obj₁_of_epi_of_isIso (T : Pretriangulated.Triangle (DerivedCategory C))
    (hT : T ∈ distTriang _) {n : ℤ} (h : Epi ((homologyFunctor C n).map T.mor₂))
    (h' : ∀ i, n < i → IsIso ((homologyFunctor C i).map T.mor₂)) : T.obj₁.IsLE n := by
  refine (isLE_iff _ _).2 fun i hi ↦ (HomologySequence.exact₁ T hT (i - 1) i).isZero_of_both_zeros
    ((HomologySequence.epi_homologyMap_mor₂_iff T hT (i - 1) i).1 ?_)
    ((HomologySequence.mono_homologyMap_mor₂_iff T hT i).1 (have := h' i hi; inferInstance))
  obtain rfl | hi' := eq_or_ne n (i - 1)
  · exact h
  · have := h' (i - 1) (by lia)
    infer_instance

open HomologicalComplex ComplexShape in
/-- A morphism from an object `≥ p` to an object `≤ p` of the derived category factors through an
object of `C` placed in degree `p`. -/
lemma exists_comp_singleFunctor_eq {Y X : DerivedCategory C} (p : ℤ) [Y.IsGE p] [X.IsLE p]
    (f : Y ⟶ X) : ∃ (B : C) (u : Y ⟶ (singleFunctor C p).obj B)
      (v : (singleFunctor C p).obj B ⟶ X), u ≫ v = f := by
  -- Represent the morphism by a chain map to a complex zero above p and truncate the source.
  obtain ⟨K₀, _, ⟨e⟩⟩ := Y.exists_iso_Q_obj_of_isGE p
  obtain ⟨L, _, ⟨e'⟩⟩ := X.exists_iso_Q_obj_of_isLE p
  obtain ⟨K, s, _, g, hg⟩ := right_fac (e.inv ≫ f ≫ e'.hom)
  let E := embeddingUpIntLE p
  have : K.IsGE p := (isGE_Q_obj_iff K p).1 (t.isGE_of_iso (e ≪≫ (asIso (Q.map s)).symm) p)
  have : (Q.obj (K.stupidTrunc E)).IsGE p :=
    (isGE_Q_obj_iff _ p).2 (K.isGE_stupidTrunc_embeddingUpIntLE p)
  have : CochainComplex.IsStrictlyLE (K.stupidTrunc E) p :=
    inferInstanceAs ((K.stupidTrunc E).IsStrictlySupported E)
  have : L.IsStrictlySupported E := inferInstanceAs (L.IsStrictlyLE p)
  obtain ⟨B, ⟨b⟩⟩ := (Q.obj (K.stupidTrunc E)).exists_iso_singleFunctor_obj_of_isGE_of_isLE p
  have h : K.πStupidTrunc E ≫ stupidTruncMap g E ≫ inv (L.πStupidTrunc E) = g := by simp
  refine ⟨B, e.hom ≫ inv (Q.map s) ≫ Q.map (K.πStupidTrunc E) ≫ b.hom,
    b.inv ≫ Q.map (stupidTruncMap g E ≫ inv (L.πStupidTrunc E)) ≫ e'.inv, ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Q.map_comp_assoc, h, ← Category.assoc (inv _), ← hg]
  simp

open HomologicalComplex in
/-- Let `L` be a complex in degrees `≤ c`, and suppose that there is a morphism `f : A ⟶ Lᶜ` whose
composite with `Lᶜ ⟶ Hᶜ(L)` is an epimorphism. Then there is a distinguished triangle in the derived
category whose first two objects are isomorphic to `A` placed in degree `c` and to `L`, and whose
third object has cohomology in degrees `≤ c - 1`. -/
theorem exists_distTriang_of_epi_comp_pOpcycles (L : CochainComplex C ℤ) (c : ℤ)
    [L.IsStrictlyLE c] {A : C} (f : A ⟶ L.X c) [Epi (f ≫ L.pOpcycles c)] :
    ∃ T ∈ distTriang (DerivedCategory C), Nonempty (T.obj₁ ≅ (singleFunctor C c).obj A) ∧
      Nonempty (T.obj₂ ≅ Q.obj L) ∧ T.obj₃.IsLE (c - 1) := by
  have hd : IsZero (L.X (c + 1)) := L.isZero_of_isStrictlyLE c _ (by lia)
  let φ : (single C (.up ℤ) c).obj A ⟶ L :=
    mkHomFromSingle f fun i (hi : c + 1 = i) ↦ (hi ▸ hd).eq_of_tgt _ _
  have : IsIso (L.homologyι c) := L.isIso_homologyι c (c + 1) (by simp) (hd.eq_of_tgt _ _)
  have : IsIso (((single C (.up ℤ) c).obj A).iCycles c) :=
    isIso_iCycles _ c (c + 1) (by simp) ((isZero_single_obj_X _ _ _ _ (by lia)).eq_of_tgt _ _)
  have : Epi (homologyMap φ c) := by
    have h : ((single C (.up ℤ) c).obj A).homologyπ c ≫ homologyMap φ c ≫ L.homologyι c =
        ((single C (.up ℤ) c).obj A).iCycles c ≫ (singleObjXSelf (.up ℤ) c A).hom ≫
          f ≫ L.pOpcycles c := by
      rw [homologyι_naturality, homology_π_ι_assoc, p_opcyclesMap, mkHomFromSingle_f,
        Category.assoc]
    have := epi_of_epi_fac h
    exact (epi_comp_iff_of_isIso (homologyMap φ c) (L.homologyι c)).1 this
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle (Q.map φ)
  let e := (singleFunctorIsoCompQ C c).app A
  exact ⟨_, hT, ⟨e.symm⟩, ⟨Iso.refl _⟩, isLE_obj₃_of_epi _ hT (sub_add_cancel c 1)
    (t.isLE_of_iso e c) (inferInstanceAs ((Q.obj L).IsLE c))
    ((epi_homologyFunctor_map_Q_map_iff φ c).2 this)⟩

/-- In a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `Z ≥ n`, the map `Hᵠ(X) ⟶ Hᵠ(Y)` is a
monomorphism for `q ≤ n`. -/
lemma _root_.CategoryTheory.Pretriangulated.Triangle.mono_homologyFunctor_map_mor₁_of_isGE
    (T : Pretriangulated.Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) {q n : ℤ}
    (h₃ : T.obj₃.IsGE n) (hqn : q ≤ n) :
    Mono ((homologyFunctor C q).map T.mor₁) :=
  (HomologySequence.mono_homologyMap_mor₁_iff _ hT (q - 1) q).2
    ((T.obj₃.isZero_of_isGE n (q - 1) (by lia)).eq_of_src _ _)

/-- In a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `Z ≥ n`, the map `Hᵠ(X) ⟶ Hᵠ(Y)` is an
isomorphism for `q < n`. -/
lemma _root_.CategoryTheory.Pretriangulated.Triangle.isIso_homologyFunctor_map_mor₁_of_isGE
    (T : Pretriangulated.Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) {q n : ℤ}
    (h₃ : T.obj₃.IsGE n) (hqn : q < n) :
    IsIso ((homologyFunctor C q).map T.mor₁) := by
  have := T.mono_homologyFunctor_map_mor₁_of_isGE hT h₃ hqn.le
  have : Epi ((homologyFunctor C q).map T.mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ hT q).2
      ((T.obj₃.isZero_of_isGE n q hqn).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- In a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `X ≤ n`, the map `Hᵠ(Y) ⟶ Hᵠ(Z)` is an
epimorphism for `n ≤ q`. -/
lemma _root_.CategoryTheory.Pretriangulated.Triangle.epi_homologyFunctor_map_mor₂_of_isLE
    (T : Pretriangulated.Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) {q n : ℤ}
    (h₁ : T.obj₁.IsLE n) (hnq : n ≤ q) :
    Epi ((homologyFunctor C q).map T.mor₂) :=
  (HomologySequence.epi_homologyMap_mor₂_iff _ hT q (q + 1)).2
    ((T.obj₁.isZero_of_isLE n (q + 1) (by lia)).eq_of_tgt _ _)

/-- In a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `X ≤ n`, the map `Hᵠ(Y) ⟶ Hᵠ(Z)` is an
isomorphism for `n < q`. -/
lemma _root_.CategoryTheory.Pretriangulated.Triangle.isIso_homologyFunctor_map_mor₂_of_isLE
    (T : Pretriangulated.Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) {q n : ℤ}
    (h₁ : T.obj₁.IsLE n) (hnq : n < q) :
    IsIso ((homologyFunctor C q).map T.mor₂) := by
  have := T.epi_homologyFunctor_map_mor₂_of_isLE hT h₁ hnq.le
  have : Mono ((homologyFunctor C q).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff _ hT q).2
      ((T.obj₁.isZero_of_isLE n q hnq).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- The map `τ_{<n} X ⟶ X` induces an isomorphism on `Hᵠ` for `q < n`. -/
lemma isIso_homologyFunctor_map_truncLTι_app (X : DerivedCategory C) {q n : ℤ} (hqn : q < n) :
    IsIso ((homologyFunctor C q).map ((t.truncLTι n).app X)) :=
  -- `τ_{<n} X ⟶ X` is the first map of the truncation triangle, with third object `τ_{≥n} X`
  ((t.triangleLTGE n).obj X).isIso_homologyFunctor_map_mor₁_of_isGE
    (t.triangleLTGE_distinguished n X) (t.isGE_truncGE_obj X n n) hqn

/-- The map `X ⟶ τ_{≥n} X` induces an isomorphism on `Hᵠ` for `n ≤ q`. -/
lemma isIso_homologyFunctor_map_truncGEπ_app (X : DerivedCategory C) {q n : ℤ} (hnq : n ≤ q) :
    IsIso ((homologyFunctor C q).map ((t.truncGEπ n).app X)) :=
  -- `X ⟶ τ_{≥n} X` is the second map of the truncation triangle, with first object `τ_{<n} X`
  ((t.triangleLTGE n).obj X).isIso_homologyFunctor_map_mor₂_of_isLE
    (t.triangleLTGE_distinguished n X) (t.isLE_truncLT_obj X n (n - 1)) (by lia)

/-- The truncation `τ_{≥n} f` of a morphism `f` is an isomorphism exactly when `f` induces
isomorphisms on `Hᵠ` for all `q ≥ n`. -/
lemma isIso_truncGE_map_iff_isIso_homologyFunctor_map {X Y : DerivedCategory C} (f : X ⟶ Y)
    (n : ℤ) :
    IsIso ((t.truncGE n).map f) ↔ ∀ q, n ≤ q → IsIso ((homologyFunctor C q).map f) := by
  have key (q : ℤ) (hq : n ≤ q) : IsIso ((homologyFunctor C q).map ((t.truncGE n).map f)) ↔
      IsIso ((homologyFunctor C q).map f) := by
    have := isIso_homologyFunctor_map_truncGEπ_app X hq
    have := isIso_homologyFunctor_map_truncGEπ_app Y hq
    have h := congr((homologyFunctor C q).map $((t.truncGEπ n).naturality f))
    rw [Functor.map_comp, Functor.map_comp, Functor.id_map] at h
    rw [← isIso_comp_left_iff ((homologyFunctor C q).map ((t.truncGEπ n).app X)), ← h,
      isIso_comp_right_iff]
  refine ⟨fun _ q hq ↦ (key q hq).1 inferInstance, fun h ↦ (isIso_iff C _).2 fun q ↦ ?_⟩
  obtain hq | hq := lt_or_ge q n
  · have := t.isGE_truncGE_obj X n n
    have := t.isGE_truncGE_obj Y n n
    exact (isZero_of_isGE _ n q hq).isIso (isZero_of_isGE _ n q hq) _
  · exact (key q hq).2 (h q hq)

/-- Let `Y` and `Z` be objects `≥ n`. If the morphisms `f : X ⟶ Y` and `g : X ⟶ Z` induce
isomorphisms on `Hᵠ` for all `q ≥ n`, there is an isomorphism `Y ≅ Z` which carries `f` to `g`: both
objects are the truncation `τ_{≥n} X`. -/
lemma exists_iso_of_isIso_homology_of_isGE {X Y Z : DerivedCategory C} (f : X ⟶ Y) (g : X ⟶ Z)
    (n : ℤ) [Y.IsGE n] [Z.IsGE n] (hf : ∀ q, n ≤ q → IsIso ((homologyFunctor C q).map f))
    (hg : ∀ q, n ≤ q → IsIso ((homologyFunctor C q).map g)) :
    ∃ e : Y ≅ Z, f ≫ e.hom = g := by
  have := (isIso_truncGE_map_iff_isIso_homologyFunctor_map f n).2 hf
  have := (isIso_truncGE_map_iff_isIso_homologyFunctor_map g n).2 hg
  have := (t.isGE_iff_isIso_truncGEπ_app n Y).1 inferInstance
  have := (t.isGE_iff_isIso_truncGEπ_app n Z).1 inferInstance
  refine ⟨asIso ((t.truncGEπ n).app Y) ≪≫ (asIso ((t.truncGE n).map f)).symm ≪≫
    asIso ((t.truncGE n).map g) ≪≫ (asIso ((t.truncGEπ n).app Z)).symm, ?_⟩
  have hf := (t.truncGEπ n).naturality f
  have hg := (t.truncGEπ n).naturality g
  rw [Functor.id_map] at hf hg
  simp [reassoc_of% hf, ← reassoc_of% hg]

/-- For a map to an object in degrees at least `n`, the induced map from the truncation
at `n` is an isomorphism exactly when the original map is an isomorphism on `Hⁱ` for `i ≥ n`. -/
lemma isIso_descTruncGE_iff {X Y : DerivedCategory C} (f : X ⟶ Y) (n : ℤ) [Y.IsGE n] :
    IsIso (t.descTruncGE f n) ↔ ∀ i : ℤ, n ≤ i → IsIso ((homologyFunctor C i).map f) := by
  have := (t.isGE_iff_isIso_truncGEπ_app n Y).1 inferInstance
  have := (t.isGE_iff_isIso_truncGEπ_app n ((t.truncGE n).obj X)).1
    (t.isGE_truncGE_obj X n n)
  have h := congr((t.truncGE n).map $(t.π_descTruncGE f n))
  rw [Functor.map_comp, t.truncGE_map_truncGEπ_app, ← (t.truncGEπ n).naturality,
    Functor.id_map] at h
  rw [← isIso_truncGE_map_iff_isIso_homologyFunctor_map, ← h, isIso_comp_right_iff]

section Heart

variable {Y : DerivedCategory C} {q : ℤ}

/-- An isomorphism `Y ≅ B[-q]` gives an isomorphism `Y ≅ Hᵠ(Y)[-q]`, by transporting `B` to
`Hᵠ(Y)` along the isomorphism induced on `Hᵠ`. -/
private noncomputable def isoSingleFunctorHomologyOfIso {B : C}
    (e : Y ≅ (singleFunctor C q).obj B) :
    Y ≅ (singleFunctor C q).obj ((homologyFunctor C q).obj Y) :=
  e ≪≫ (singleFunctor C q).mapIso
    (((singleFunctorCompHomologyFunctorIso C q).app B).symm ≪≫ (homologyFunctor C q).mapIso e.symm)

private lemma homologyFunctor_map_isoSingleFunctorHomologyOfIso_hom {B : C}
    (e : Y ≅ (singleFunctor C q).obj B) :
    (homologyFunctor C q).map (isoSingleFunctorHomologyOfIso e).hom ≫
      (singleFunctorCompHomologyFunctorIso C q).hom.app ((homologyFunctor C q).obj Y) = 𝟙 _ := by
  have h₁ := (singleFunctorCompHomologyFunctorIso C q).hom.naturality
    ((homologyFunctor C q).map e.inv)
  have h₂ := (singleFunctorCompHomologyFunctorIso C q).hom.naturality
    ((singleFunctorCompHomologyFunctorIso C q).inv.app B)
  dsimp at h₁ h₂
  simp only [isoSingleFunctorHomologyOfIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Functor.map_comp, Category.assoc, h₁, reassoc_of% h₂, Iso.hom_inv_id_app_assoc]
  simp [← Functor.map_comp]

variable (Y q) [Y.IsGE q] [Y.IsLE q]

/-- An object `Y` of the derived category which is both `≥ q` and `≤ q` is isomorphic to its
cohomology `Hᵠ(Y)` placed in degree `q`. The isomorphism induces the inverse of the canonical
isomorphism `Hᵠ(Hᵠ(Y)[-q]) ≅ Hᵠ(Y)` on `Hᵠ` (`homologyFunctor_map_isoSingleFunctorHomology_hom`),
which determines it (`hom_ext_of_isLE_of_isGE`). -/
noncomputable def isoSingleFunctorHomology :
    Y ≅ (singleFunctor C q).obj ((homologyFunctor C q).obj Y) :=
  isoSingleFunctorHomologyOfIso (Y.exists_iso_singleFunctor_obj_of_isGE_of_isLE q).choose_spec.some

/-- The isomorphism `isoSingleFunctorHomology` induces on `Hᵠ` the inverse of the canonical
isomorphism `Hᵠ(Hᵠ(Y)[-q]) ≅ Hᵠ(Y)`. -/
@[reassoc (attr := simp)]
lemma homologyFunctor_map_isoSingleFunctorHomology_hom :
    (homologyFunctor C q).map (isoSingleFunctorHomology Y q).hom ≫
      (singleFunctorCompHomologyFunctorIso C q).hom.app ((homologyFunctor C q).obj Y) = 𝟙 _ :=
  homologyFunctor_map_isoSingleFunctorHomologyOfIso_hom _

variable {Y q}

/-- Two morphisms from an object `Y` which is `≥ q` and `≤ q` to an object placed in degree `q`
agree when they agree on `Hᵠ`; see `hom_ext_of_isLE_of_isGE` for objects that are only `≤ q`, and
for targets that are only `≥ q`. -/
private lemma hom_ext_singleFunctor_of_isGE_of_isLE {B : C} {f g : Y ⟶ (singleFunctor C q).obj B}
    (h : (homologyFunctor C q).map f = (homologyFunctor C q).map g) : f = g := by
  rw [← cancel_epi (isoSingleFunctorHomology Y q).inv]
  obtain ⟨f', hf'⟩ := (singleFunctor C q).map_surjective ((isoSingleFunctorHomology Y q).inv ≫ f)
  obtain ⟨g', hg'⟩ := (singleFunctor C q).map_surjective ((isoSingleFunctorHomology Y q).inv ≫ g)
  -- The functor `B ↦ Hᵠ(B[-q])` is faithful, being isomorphic to the identity.
  have := Functor.Faithful.of_iso (singleFunctorCompHomologyFunctorIso C q).symm
  have hfg : f' = g' := (singleFunctor C q ⋙ homologyFunctor C q).map_injective
    (by rw [Functor.comp_map, Functor.comp_map, hf', hg', Functor.map_comp, Functor.map_comp, h])
  rw [← hf', ← hg', hfg]

/-- A morphism `Hᵠ(Y) ⟶ B` placed in degree `q`, precomposed with `isoSingleFunctorHomology`,
induces the given morphism on `Hᵠ`. -/
@[reassoc]
lemma homologyFunctor_map_isoSingleFunctorHomology_hom_comp {B : C}
    (φ : (homologyFunctor C q).obj Y ⟶ B) :
    (homologyFunctor C q).map ((isoSingleFunctorHomology Y q).hom ≫ (singleFunctor C q).map φ) ≫
      (singleFunctorCompHomologyFunctorIso C q).hom.app B = φ := by
  have := (singleFunctorCompHomologyFunctorIso C q).hom.naturality φ
  dsimp at this
  rw [Functor.map_comp, Category.assoc, this,
    homologyFunctor_map_isoSingleFunctorHomology_hom_assoc]

/-- The isomorphism `isoSingleFunctorHomology` is natural. -/
@[reassoc]
lemma isoSingleFunctorHomology_hom_naturality {Y' : DerivedCategory C} [Y'.IsGE q] [Y'.IsLE q]
    (f : Y ⟶ Y') :
    f ≫ (isoSingleFunctorHomology Y' q).hom =
      (isoSingleFunctorHomology Y q).hom ≫
        (singleFunctor C q).map ((homologyFunctor C q).map f) := by
  apply hom_ext_singleFunctor_of_isGE_of_isLE
  rw [← cancel_mono ((singleFunctorCompHomologyFunctorIso C q).hom.app _),
    homologyFunctor_map_isoSingleFunctorHomology_hom_comp, Functor.map_comp, Category.assoc,
    homologyFunctor_map_isoSingleFunctorHomology_hom, Category.comp_id]

end Heart

/-- An object `Y` of the derived category is isomorphic to an object of `C` with a property `P`
invariant under isomorphism, placed in degree `q`, exactly when its cohomology vanishes outside
degree `q` and `Hᵠ(Y)` has `P`. -/
lemma exists_iso_singleFunctor_iff (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (Y : DerivedCategory C) (q : ℤ) :
    (∃ B, P B ∧ Nonempty (Y ≅ (singleFunctor C q).obj B)) ↔
      (∀ n : ℤ, n ≠ q → IsZero ((homologyFunctor C n).obj Y)) ∧
        P ((homologyFunctor C q).obj Y) := by
  refine ⟨fun ⟨B, hB, ⟨e⟩⟩ ↦ ⟨fun n hn ↦ ?_, ?_⟩, fun ⟨h, hP⟩ ↦ ⟨_, hP, ?_⟩⟩
  · exact (isZero_homologyFunctor_obj_singleFunctor_obj B hn).of_iso
      ((homologyFunctor C n).mapIso e)
  · exact P.prop_of_iso ((homologyFunctor C q).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso C q).app B).symm hB
  · have : Y.IsGE q := (isGE_iff Y q).2 fun n hn ↦ h n hn.ne
    have : Y.IsLE q := (isLE_iff Y q).2 fun n hn ↦ h n hn.ne'
    exact ⟨isoSingleFunctorHomology Y q⟩

/-- Two morphisms from an object `Y` which is `≤ q` to an object `X` which is `≥ q`, for instance an
object placed in degree `q`, agree when they agree on `Hᵠ`: both factor through `Y ⟶ τ_{≥q} Y` and
`τ_{≤q} X ⟶ X`, which induce isomorphisms on `Hᵠ`, and `τ_{≥q} Y` and `τ_{≤q} X` are both `≥ q`
and `≤ q`. -/
lemma hom_ext_of_isLE_of_isGE {Y X : DerivedCategory C} {q : ℤ} [Y.IsLE q] [X.IsGE q] {f g : Y ⟶ X}
    (h : (homologyFunctor C q).map f = (homologyFunctor C q).map g) : f = g := by
  have := isIso_homologyFunctor_map_truncGEπ_app Y (le_refl q)
  have := isIso_homologyFunctor_map_truncLTι_app X (lt_add_one q)
  let φ (k : Y ⟶ X) := t.liftTruncLT (t.descTruncGE k q) q (q + 1) rfl
  have hφ (k : Y ⟶ X) : (t.truncGEπ q).app Y ≫ φ k ≫ (t.truncLTι (q + 1)).app X = k := by
    rw [t.liftTruncLT_ι, t.π_descTruncGE]
  suffices φ f = φ g by rw [← hφ f, ← hφ g, this]
  rw [← cancel_mono (isoSingleFunctorHomology _ q).hom]
  apply hom_ext_singleFunctor_of_isGE_of_isLE
  rw [Functor.map_comp, Functor.map_comp]
  congr 1
  rw [← cancel_epi ((homologyFunctor C q).map ((t.truncGEπ q).app Y)),
    ← cancel_mono ((homologyFunctor C q).map ((t.truncLTι (q + 1)).app X))]
  simpa only [← Functor.map_comp, Category.assoc, hφ] using h

section HomEquiv

variable {Y : DerivedCategory C} {q : ℤ} [Y.IsLE q]

/-- For an object `Y` which is `≤ q`, morphisms from `Y` to an object `B` placed in degree `q` are
the morphisms `Hᵠ(Y) ⟶ B`: the bijection sends a morphism to the morphism it induces on `Hᵠ`. -/
noncomputable def homAddEquivOfIsLE (B : C) :
    (Y ⟶ (singleFunctor C q).obj B) ≃+ ((homologyFunctor C q).obj Y ⟶ B) where
  toFun f := (homologyFunctor C q).map f ≫ (singleFunctorCompHomologyFunctorIso C q).hom.app B
  invFun φ :=
    have := isIso_homologyFunctor_map_truncGEπ_app Y (le_refl q)
    (t.truncGEπ q).app Y ≫ (isoSingleFunctorHomology _ q).hom ≫
      (singleFunctor C q).map (inv ((homologyFunctor C q).map ((t.truncGEπ q).app Y)) ≫ φ)
  left_inv f := by
    have := isIso_homologyFunctor_map_truncGEπ_app Y (le_refl q)
    apply hom_ext_of_isLE_of_isGE (q := q)
    rw [← cancel_mono ((singleFunctorCompHomologyFunctorIso C q).hom.app B), Functor.map_comp,
      Category.assoc, homologyFunctor_map_isoSingleFunctorHomology_hom_comp, IsIso.hom_inv_id_assoc]
  right_inv φ := by
    have := isIso_homologyFunctor_map_truncGEπ_app Y (le_refl q)
    dsimp only
    rw [Functor.map_comp, Category.assoc, homologyFunctor_map_isoSingleFunctorHomology_hom_comp,
      IsIso.hom_inv_id_assoc]
  map_add' f g := by simp

/-- The bijection `homAddEquivOfIsLE` takes the morphism induced on `Hᵠ`. -/
@[simp]
lemma homAddEquivOfIsLE_apply {B : C} (f : Y ⟶ (singleFunctor C q).obj B) :
    homAddEquivOfIsLE B f =
      (homologyFunctor C q).map f ≫ (singleFunctorCompHomologyFunctorIso C q).hom.app B := (rfl)

/-- The bijection `homAddEquivOfIsLE` is natural in the target. -/
lemma homAddEquivOfIsLE_comp {B B' : C} (f : Y ⟶ (singleFunctor C q).obj B) (g : B ⟶ B') :
    homAddEquivOfIsLE B' (f ≫ (singleFunctor C q).map g) = homAddEquivOfIsLE B f ≫ g := by
  have := (singleFunctorCompHomologyFunctorIso C q).hom.naturality g
  dsimp at this
  simp [this]

variable {B₀ : C} (f : Y ⟶ (singleFunctor C q).obj B₀)

/-- Let `Y` be `≤ q` and let `f : Y ⟶ B₀[-q]` induce an isomorphism on `Hᵠ`. Then every morphism
from `Y` to an object `B` placed in degree `q` factors uniquely through `f`, as `f ≫ φ[-q]` for a
morphism `φ : B₀ ⟶ B`. -/
noncomputable def homAddEquivOfIsIsoHomologyMap [IsIso ((homologyFunctor C q).map f)] (B : C) :
    (B₀ ⟶ B) ≃+ (Y ⟶ (singleFunctor C q).obj B) where
  toFun φ := f ≫ (singleFunctor C q).map φ
  invFun g := (singleFunctorCompHomologyFunctorIso C q).inv.app B₀ ≫
    inv ((homologyFunctor C q).map f) ≫ homAddEquivOfIsLE B g
  left_inv φ := by
    dsimp only
    rw [homAddEquivOfIsLE_comp]
    simp
  right_inv g := by
    apply (homAddEquivOfIsLE B).injective
    dsimp only
    rw [homAddEquivOfIsLE_comp]
    simp
  map_add' φ ψ := by simp

/-- The bijection `homAddEquivOfIsIsoHomologyMap` composes with `f`. -/
@[simp]
lemma homAddEquivOfIsIsoHomologyMap_apply [IsIso ((homologyFunctor C q).map f)] {B : C}
    (φ : B₀ ⟶ B) : homAddEquivOfIsIsoHomologyMap f B φ = f ≫ (singleFunctor C q).map φ := (rfl)

end HomEquiv

/-- The cohomology `Hᵠ(τ_{≥q} τ_{<q+1} X)` is `Hᵠ(X)`, through the maps
`τ_{≥q} τ_{<q+1} X ⟵ τ_{<q+1} X ⟶ X`
(`homologyFunctor_map_truncGEπ_app_comp_homologyTruncGETruncLTIso_hom`). -/
noncomputable def homologyTruncGETruncLTIso (X : DerivedCategory C) (q : ℤ) :
    (homologyFunctor C q).obj ((t.truncGE q).obj ((t.truncLT (q + 1)).obj X)) ≅
      (homologyFunctor C q).obj X :=
  have := isIso_homologyFunctor_map_truncGEπ_app ((t.truncLT (q + 1)).obj X) (le_refl q)
  have := isIso_homologyFunctor_map_truncLTι_app X (lt_add_one q)
  (asIso ((homologyFunctor C q).map ((t.truncGEπ q).app _))).symm ≪≫
    asIso ((homologyFunctor C q).map ((t.truncLTι (q + 1)).app X))

/-- The isomorphism `homologyTruncGETruncLTIso` composed with the map induced by
`τ_{<q+1} X ⟶ τ_{≥q} τ_{<q+1} X` is the map induced by `τ_{<q+1} X ⟶ X`. -/
@[reassoc (attr := simp)]
lemma homologyFunctor_map_truncGEπ_app_comp_homologyTruncGETruncLTIso_hom
    (X : DerivedCategory C) (q : ℤ) :
    (homologyFunctor C q).map ((t.truncGEπ q).app ((t.truncLT (q + 1)).obj X)) ≫
      (homologyTruncGETruncLTIso X q).hom =
      (homologyFunctor C q).map ((t.truncLTι (q + 1)).app X) := by
  simp [homologyTruncGETruncLTIso]

/-- The isomorphism `homologyTruncGETruncLTIso` is natural in `X`. -/
@[reassoc]
lemma homologyTruncGETruncLTIso_hom_naturality {X X' : DerivedCategory C} (f : X ⟶ X') (q : ℤ) :
    (homologyFunctor C q).map ((t.truncGE q).map ((t.truncLT (q + 1)).map f)) ≫
        (homologyTruncGETruncLTIso X' q).hom =
      (homologyTruncGETruncLTIso X q).hom ≫ (homologyFunctor C q).map f := by
  have := isIso_homologyFunctor_map_truncGEπ_app ((t.truncLT (q + 1)).obj X) (le_refl q)
  rw [← cancel_epi ((homologyFunctor C q).map ((t.truncGEπ q).app ((t.truncLT (q + 1)).obj X))),
    homologyFunctor_map_truncGEπ_app_comp_homologyTruncGETruncLTIso_hom_assoc]
  -- Both sides are induced by `τ_{<q+1} X ⟶ X'`: use the naturality of `X ⟶ τ_{≥q} X`, then that
  -- of `τ_{<q+1} X ⟶ X`.
  calc _ = (homologyFunctor C q).map ((t.truncLT (q + 1)).map f) ≫
          (homologyFunctor C q).map ((t.truncGEπ q).app ((t.truncLT (q + 1)).obj X')) ≫
            (homologyTruncGETruncLTIso X' q).hom := by
        simp only [← Functor.map_comp_assoc, t.truncGEπ_naturality]
    _ = (homologyFunctor C q).map ((t.truncLT (q + 1)).map f ≫ (t.truncLTι (q + 1)).app X') := by
        simp
    _ = _ := by simp

/-- The truncation `τ_{≥q} τ_{<q+1} X` is the cohomology `Hᵠ(X)` placed in degree `q`. On `Hᵠ` it
induces `homologyTruncGETruncLTIso` (`homologyFunctor_map_truncGETruncLTIsoSingleFunctor_hom`). -/
noncomputable def truncGETruncLTIsoSingleFunctor (X : DerivedCategory C) (q : ℤ) :
    (t.truncGE q).obj ((t.truncLT (q + 1)).obj X) ≅
      (singleFunctor C q).obj ((homologyFunctor C q).obj X) :=
  isoSingleFunctorHomology _ q ≪≫ (singleFunctor C q).mapIso (homologyTruncGETruncLTIso X q)

/-- On `Hᵠ`, the isomorphism `truncGETruncLTIsoSingleFunctor` induces
`homologyTruncGETruncLTIso`. -/
@[reassoc (attr := simp)]
lemma homologyFunctor_map_truncGETruncLTIsoSingleFunctor_hom (X : DerivedCategory C) (q : ℤ) :
    (homologyFunctor C q).map (truncGETruncLTIsoSingleFunctor X q).hom ≫
        (singleFunctorCompHomologyFunctorIso C q).hom.app ((homologyFunctor C q).obj X) =
      (homologyTruncGETruncLTIso X q).hom :=
  homologyFunctor_map_isoSingleFunctorHomology_hom_comp _

/-- The isomorphism `truncGETruncLTIsoSingleFunctor` is natural in `X`. -/
@[reassoc]
lemma truncGETruncLTIsoSingleFunctor_hom_naturality {X X' : DerivedCategory C} (f : X ⟶ X')
    (q : ℤ) :
    (t.truncGE q).map ((t.truncLT (q + 1)).map f) ≫ (truncGETruncLTIsoSingleFunctor X' q).hom =
      (truncGETruncLTIsoSingleFunctor X q).hom ≫
        (singleFunctor C q).map ((homologyFunctor C q).map f) := by
  simp only [truncGETruncLTIsoSingleFunctor, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, isoSingleFunctorHomology_hom_naturality_assoc, ← Functor.map_comp,
    homologyTruncGETruncLTIso_hom_naturality]

/-- A map from a single object to a complex with homology only in that degree is an
isomorphism if its map on that homology is an isomorphism. -/
theorem isIso_from_singleFunctor_obj_of_isZero_homology_of_isIso_homologyFunctor_map
    {A : C} {n : ℤ} {Y : DerivedCategory C}
    (f : (singleFunctor C n).obj A ⟶ Y)
    (hzero : ∀ i, i ≠ n → IsZero ((homologyFunctor C i).obj Y))
    [IsIso ((homologyFunctor C n).map f)] : IsIso f := by
  apply (isIso_iff C _).2
  intro i
  by_cases hi : i = n
  · subst i
    infer_instance
  · exact (isZero_homologyFunctor_obj_singleFunctor_obj A hi).isIso (hzero i hi) _

/-- For `q + 1 = q'`, vanishing on the two adjacent shifts of the fibre makes the
truncation transition from `q` to `q'` invertible after applying a shifted homological functor. -/
lemma isIso_shift_map_natTransTruncGEOfLE_app_of_isZero
    {B : Type*} [Category* B] [Abelian B] (E : DerivedCategory C) (F : DerivedCategory C ⥤ B)
    [F.IsHomological] [F.ShiftSequence ℤ] (q q' k : ℤ) (hq : q + 1 = q')
    (h₀ : IsZero ((F.shift k).obj ((singleFunctor C q).obj ((homologyFunctor C q).obj E))))
    (h₁ : IsZero ((F.shift (k + 1)).obj
      ((singleFunctor C q).obj ((homologyFunctor C q).obj E)))) :
    IsIso ((F.shift k).map ((t.natTransTruncGEOfLE q q' (by omega)).app E)) := by
  subst q'
  have hT := t.triangleLTGE_distinguished (q + 1) ((t.truncGE q).obj E)
  let e := (t.truncGELTIsoLTGE q (q + 1)).symm.app E ≪≫
    truncGETruncLTIsoSingleFunctor E q
  have hsecond : IsIso ((F.shift k).map ((t.truncGEπ (q + 1)).app
      ((t.truncGE q).obj E))) :=
    (F.homologySequenceComposableArrows₅_exact _ hT k (k + 1) rfl).isIso_map' 0 (by decide)
      ((h₀.of_iso ((F.shift k).mapIso e)).eq_of_src _ _)
      ((h₁.of_iso ((F.shift (k + 1)).mapIso e)).eq_of_tgt _ _)
  rw [← t.π_descTruncGE ((t.natTransTruncGEOfLE q (q + 1) (by omega)).app E) (q + 1),
    Functor.map_comp]
  infer_instance

end DerivedCategory

namespace CategoryTheory.Functor

open DerivedCategory

variable {C T : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
  [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (G : T ⥤ DerivedCategory C) [G.CommShift ℤ] [G.IsTriangulated] (t : TStructure T)

/-- A left t-exact functor `G` to the derived category sends `τ_{≤ n} X ⟶ X` to a map which is a
monomorphism on `Hᵠ` for `q ≤ n + 1`. -/
lemma mono_homologyFunctor_map_map_truncLEι_app [G.LeftTExact t DerivedCategory.TStructure.t]
    (X : T) {q n : ℤ} (hqn : q ≤ n + 1) :
    Mono ((homologyFunctor C q).map (G.map ((t.truncLEι n).app X))) :=
  -- the map is the first map of the image under `G` of the triangle `τ_{≤ n} X ⟶ X ⟶ τ_{≥ n + 1} X`
  Pretriangulated.Triangle.mono_homologyFunctor_map_mor₁_of_isGE _
    (G.map_distinguished _ (t.triangleLEGE_distinguished n (n + 1) rfl X))
    (G.isGE_obj t _ ((t.truncGE (n + 1)).obj X) (n + 1)) hqn

/-- **Left t-exact functors and truncations.** A left t-exact functor `G` to the derived category
sends `τ_{≤ n} X ⟶ X` to a map which is an isomorphism on `Hᵠ` for `q ≤ n`. -/
lemma isIso_homologyFunctor_map_map_truncLEι_app [G.LeftTExact t DerivedCategory.TStructure.t]
    (X : T) {q n : ℤ} (hqn : q ≤ n) :
    IsIso ((homologyFunctor C q).map (G.map ((t.truncLEι n).app X))) :=
  -- the map is the first map of the image under `G` of the triangle `τ_{≤ n} X ⟶ X ⟶ τ_{≥ n + 1} X`
  Pretriangulated.Triangle.isIso_homologyFunctor_map_mor₁_of_isGE _
    (G.map_distinguished _ (t.triangleLEGE_distinguished n (n + 1) rfl X))
    (G.isGE_obj t _ ((t.truncGE (n + 1)).obj X) (n + 1)) (by lia)

/-- A right t-exact functor `G` to the derived category sends `X ⟶ τ_{≥ n} X` to a map which is an
epimorphism on `Hᵠ` for `n - 1 ≤ q`. -/
lemma epi_homologyFunctor_map_map_truncGEπ_app [G.RightTExact t DerivedCategory.TStructure.t]
    (X : T) {q n : ℤ} (hnq : n - 1 ≤ q) :
    Epi ((homologyFunctor C q).map (G.map ((t.truncGEπ n).app X))) :=
  -- the map is the second map of the image under `G` of the triangle `τ_{< n} X ⟶ X ⟶ τ_{≥ n} X`
  Pretriangulated.Triangle.epi_homologyFunctor_map_mor₂_of_isLE _
    (G.map_distinguished _ (t.triangleLTGE_distinguished n X))
    (G.isLE_obj t _ ((t.truncLT n).obj X) (n - 1)) hnq

/-- **Right t-exact functors and truncations.** A right t-exact functor `G` to the derived category
sends `X ⟶ τ_{≥ n} X` to a map which is an isomorphism on `Hᵠ` for `n ≤ q`. -/
lemma isIso_homologyFunctor_map_map_truncGEπ_app [G.RightTExact t DerivedCategory.TStructure.t]
    (X : T) {q n : ℤ} (hnq : n ≤ q) :
    IsIso ((homologyFunctor C q).map (G.map ((t.truncGEπ n).app X))) :=
  -- the map is the second map of the image under `G` of the triangle `τ_{< n} X ⟶ X ⟶ τ_{≥ n} X`
  Pretriangulated.Triangle.isIso_homologyFunctor_map_mor₂_of_isLE _
    (G.map_distinguished _ (t.triangleLTGE_distinguished n X))
    (G.isLE_obj t _ ((t.truncLT n).obj X) (n - 1)) (by lia)

end CategoryTheory.Functor
