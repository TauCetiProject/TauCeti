/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.GroupScheme.TranslationQuotient
import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Quotient
import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
import TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity.Homomorphism
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.KilledByRank
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Quotients of abelian schemes by finite locally free subgroup schemes

Let `A` be an abelian scheme over `S` and `i : H ⟶ A` a finite locally free closed subgroup
scheme. A quotient of `A` by `H` is an isogeny `q : A ⟶ B` of abelian schemes whose kernel pair is
the translation relation along `i`, the pair of maps `A × H ⇉ A` given by `(x, c) ↦ x` and
`(x, c) ↦ x + i(c)`. Then:

* a homomorphism `g : A ⟶ C` factors through `q` exactly when it kills `H`, and then uniquely
  (`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_eq_iff_comp_eq_one`);
* the degree of `q` is the rank of `H`
  (`TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.degree_eq_finrank_of_isKernelPair`), and `H`
  is the scheme-theoretic kernel of `q`
  (`TauCeti.isPullback_one_of_isKernelPair_rightTranslationAlong`). Conversely a surjective
  homomorphism with kernel `H` is an isogeny
  (`TauCeti.AlgebraicGeometry.AbelianScheme.isIsogeny_of_isPullback`), hence a quotient of `A` by
  `H` (`TauCeti.isKernelPair_rightTranslationAlong_of_isPullback_one`);
* two quotients of `A` by `H` are identified by a unique isomorphism under `A`
  (`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_iso_comp_eq_of_isKernelPair`);
* the formation of the quotient commutes with arbitrary base change `p : T ⟶ S`: the base change
  `A_T ⟶ B_T` of `q` has as kernel pair the translation relation along the base change
  `H_T ⟶ A_T` of `i`
  (`TauCeti.AlgebraicGeometry.AbelianScheme.isKernelPair_baseChangeFunctor_map`), so every quotient
  of `A_T` by `H_T` is identified with `B_T` by a unique isomorphism under `A_T`
  (`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_iso_baseChange_of_isKernelPair`).

A quotient always exists (`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isIsogeny_isKernelPair`).
By Deligne's theorem `H` is killed by its rank. The rank is at least `1`, because `H` has a unit
section, and multiplication by a nonzero integer on an abelian scheme is finite in every residue
characteristic. So `H` lies in the kernel of an affine homomorphism out of `A`, multiplication by
the rank. The rank is a locally constant function on `S`, which need not be constant, so this
homomorphism is assembled from the multiplications by integers over the open and closed loci where
the rank is constant (`LocallyConstant.overDesc`). The invariant functions relative to it form the
scheme of cosets (`TauCeti.GroupScheme.exists_quotient_of_comp_eq_one`), the group law descends to
that scheme, and properness, smoothness and geometric connectedness descend along the finite locally
free projection.

## References

* D. Mumford, *Abelian Varieties*, §12: quotients of an abelian variety by finite subgroup
  schemes and their universal property.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §§1.7–1.9.
* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé V, Théorème 4.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} {A B C : AbelianScheme S} {H : Over S}

/-- **Homomorphisms out of a quotient by a subgroup scheme.** Let `q : A ⟶ B` be a faithfully flat
homomorphism of abelian schemes whose kernel pair is the translation relation along
`i : H ⟶ A`. A homomorphism `g : A ⟶ C` factors through `q` if and only if it kills `H`, and the
factorization is then unique. -/
theorem existsUnique_comp_eq_iff_comp_eq_one (q : A ⟶ B) [Flat (toOverHom q).left]
    [Surjective (toOverHom q).left] (i : H ⟶ A.toOver)
    (h : IsKernelPair (toOverHom q) (fst A.toOver H) (rightTranslationAlong i)) (g : A ⟶ C) :
    (∃! g' : B ⟶ C, q ≫ g' = g) ↔ i ≫ toOverHom g = 1 :=
  (existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero q g).trans
    (GroupScheme.kernel_ι_comp_eq_zero_iff_comp_eq_one_of_isKernelPair (toGrpFunctor.map q) i h
      (toGrpFunctor.map g))

/-- **The degree of a quotient by a subgroup scheme is the rank of the subgroup scheme.** If the
kernel pair of an isogeny `q : A ⟶ B` is the translation relation along `i : H ⟶ A`, then the
degree of `q` at every point of `S` is the rank of `H` there. -/
theorem IsIsogeny.degree_eq_finrank_of_isKernelPair {q : A ⟶ B} (hq : IsIsogeny q)
    (i : H ⟶ A.toOver) (h : IsKernelPair (toOverHom q) (fst A.toOver H) (rightTranslationAlong i)) :
    GroupScheme.degree (toGrpFunctor.map q) = H.hom.finrank := by
  have := hq.isFinite
  have := hq.flat
  have := hq.surjective
  funext s
  -- evaluate the rank of `q` at the zero point of the fibre of `B` over `s`
  rw [← section_apply B.zeroSection_comp_toOver_hom s, ← hq.finrank_left_eq_degree,
    GroupScheme.finrank_left_eq_finrank_of_isKernelPair i _ h]

/-- **Quotients by a subgroup scheme are unique up to unique isomorphism.** If `q : A ⟶ B` and
`q' : A ⟶ B'` are faithfully flat homomorphisms of abelian schemes whose kernel pairs are both the
translation relation along `i : H ⟶ A`, then there is exactly one isomorphism `e : B ≅ B'` with
`q ≫ e.hom = q'`. -/
theorem existsUnique_iso_comp_eq_of_isKernelPair {B' : AbelianScheme S} (q : A ⟶ B) (q' : A ⟶ B')
    [Flat (toOverHom q).left] [Surjective (toOverHom q).left] [Flat (toOverHom q').left]
    [Surjective (toOverHom q').left] (i : H ⟶ A.toOver)
    (h : IsKernelPair (toOverHom q) (fst A.toOver H) (rightTranslationAlong i))
    (h' : IsKernelPair (toOverHom q') (fst A.toOver H) (rightTranslationAlong i)) :
    ∃! e : B ≅ B', q ≫ e.hom = q' := by
  -- a homomorphism whose kernel pair is the translation relation along `i` kills `i`
  have hi {C : AbelianScheme S} (p : A ⟶ C)
      (hp : IsKernelPair (toOverHom p) (fst A.toOver H) (rightTranslationAlong i)) :
      i ≫ toOverHom p = 1 := by
    rw [comp_eq_toUnit_comp_one_of_rightTranslationAlong_comp_eq i _ hp.w.symm, IsMonHom.one_hom,
      Hom.one_def]
  have u := (existsUnique_comp_eq_iff_comp_eq_one q i h q).2 (hi q h)
  have u' := (existsUnique_comp_eq_iff_comp_eq_one q' i h' q').2 (hi q' h')
  obtain ⟨g, hg, hg_unique⟩ := (existsUnique_comp_eq_iff_comp_eq_one q i h q').2 (hi q' h')
  obtain ⟨g', hg', -⟩ := (existsUnique_comp_eq_iff_comp_eq_one q' i h' q).2 (hi q h)
  refine ⟨⟨g, g', u.unique (by rw [← Category.assoc, hg, hg']) (Category.comp_id q),
    u'.unique (by rw [← Category.assoc, hg', hg]) (Category.comp_id q')⟩, hg,
    fun e he ↦ Iso.ext (hg_unique e.hom he)⟩

/-- **Base change of a quotient by a subgroup scheme.** If the kernel pair of a homomorphism
`q : A ⟶ B` of abelian schemes over `S` is the translation relation along `i : H ⟶ A`, then for
every `p : T ⟶ S` the kernel pair of the base change `A_T ⟶ B_T` is the translation relation along
the base change `H_T ⟶ A_T` of `i`. Together with
`TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.baseChange`, the base change of a quotient of `A`
by `H` is a quotient of `A_T` by `H_T`. -/
theorem isKernelPair_baseChangeFunctor_map {T : Scheme.{u}} {q : A ⟶ B} {i : H ⟶ A.toOver}
    (h : IsKernelPair (toOverHom q) (fst A.toOver H) (rightTranslationAlong i)) (p : T ⟶ S) :
    IsKernelPair (toOverHom ((baseChangeFunctor p).map q))
      (fst (A.baseChange p).toOver ((Over.pullback p).obj H))
      (rightTranslationAlong (G := (A.baseChange p).toOver) ((Over.pullback p).map i)) := by
  -- `(A.baseChange p).toOver`, with its group law, is by definition the `Over.pullback p` image of
  -- `A.toOver` (`baseChange_toOver`, `grpMk_baseChange_toOver`), so only the morphism is rewritten
  rw [toOverHom_baseChangeFunctor_map]
  exact (Over.pullback p).map_isKernelPair_rightTranslationAlong h

/-- **Quotients commute with base change.** Let `q : A ⟶ B` be a faithfully flat homomorphism of
abelian schemes over `S` whose kernel pair is the translation relation along `i : H ⟶ A`, and let
`p : T ⟶ S`. Every faithfully flat homomorphism `q' : A_T ⟶ B'` whose kernel pair is the
translation relation along the base change `H_T ⟶ A_T` of `i` is identified with the base change
`A_T ⟶ B_T` of `q` by a unique isomorphism `B' ≅ B_T` under `A_T`. -/
theorem existsUnique_iso_baseChange_of_isKernelPair {T : Scheme.{u}} (q : A ⟶ B)
    [Flat (toOverHom q).left] [Surjective (toOverHom q).left] {i : H ⟶ A.toOver}
    (h : IsKernelPair (toOverHom q) (fst A.toOver H) (rightTranslationAlong i)) (p : T ⟶ S)
    {B' : AbelianScheme T} (q' : A.baseChange p ⟶ B') [Flat (toOverHom q').left]
    [Surjective (toOverHom q').left]
    (h' : IsKernelPair (toOverHom q') (fst (A.baseChange p).toOver ((Over.pullback p).obj H))
      (rightTranslationAlong (G := (A.baseChange p).toOver) ((Over.pullback p).map i))) :
    ∃! e : B' ≅ B.baseChange p, q' ≫ e.hom = (baseChangeFunctor p).map q := by
  -- `(baseChangeFunctor p).obj A` is `A.baseChange p` by definition, but not reducibly, so the
  -- base-changed homomorphism is named with the objects the conclusion uses
  let qT : A.baseChange p ⟶ B.baseChange p := (baseChangeFunctor p).map q
  have hqT : toOverHom qT = (Over.pullback p).map (toOverHom q) :=
    toOverHom_baseChangeFunctor_map p q
  have : Flat (toOverHom qT).left := by
    rw [hqT]; exact MorphismProperty.overPullbackMap p (toOverHom q) ‹_›
  have : Surjective (toOverHom qT).left := by
    rw [hqT]; exact MorphismProperty.overPullbackMap p (toOverHom q) ‹_›
  exact existsUnique_iso_comp_eq_of_isKernelPair q' qT _ h'
    (isKernelPair_baseChangeFunctor_map h p)

/-- **Descent of the structure of an abelian scheme to a quotient.** Let `p : A ⟶ Q` be a finite
locally free surjection from an abelian scheme to a scheme over `S`, whose kernel pair is the
translation relation along `i : H ⟶ A`. Then there is an isogeny `q : A ⟶ B` of abelian schemes
with the same kernel pair. The proof equips `Q` with the structure of an abelian scheme. -/
private theorem exists_isIsogeny_of_isKernelPair (A : AbelianScheme S) {Q : Over S}
    (i : H ⟶ A.toOver) (p : A.toOver ⟶ Q) [IsFinite p.left] [Flat p.left] [Surjective p.left]
    [LocallyOfFinitePresentation p.left]
    (hk : IsKernelPair p (fst A.toOver H) (rightTranslationAlong i)) :
    ∃ (B : AbelianScheme S) (q : A ⟶ B), IsIsogeny q ∧
      IsKernelPair (toOverHom q) (fst A.toOver H) (rightTranslationAlong i) := by
  obtain ⟨grp, -, _⟩ :=
    GroupScheme.exists_commGrpObj_of_isKernelPair_rightTranslationAlong_of_flat i p hk
  have := A.isProper
  have := A.smooth
  have := A.geometricallyConnected
  -- properness, smoothness and geometric connectedness descend along the finite locally free
  -- surjection `p`, whose composite with the structure morphism of `Q` is that of `A`
  have hp : p.left ≫ Q.hom = A.toOver.hom := Over.w p
  have : LocallyOfFinitePresentation (p.left ≫ Q.hom) := by rw [hp]; infer_instance
  have : LocallyOfFinitePresentation Q.hom := .of_comp_isFinite_flat_surjective p.left Q.hom
  have : IsSeparated (p.left ≫ Q.hom) := by rw [hp]; infer_instance
  have : IsSeparated Q.hom := .of_comp_surjective p.left Q.hom
  have : IsProper (p.left ≫ Q.hom) := by rw [hp]; infer_instance
  have : IsProper Q.hom := .of_comp_surjective p.left Q.hom
  have : Smooth (p.left ≫ Q.hom) := by rw [hp]; infer_instance
  have : Smooth Q.hom := .of_comp_surjective p.left Q.hom
  have : GeometricallyConnected (p.left ≫ Q.hom) := by rw [hp]; infer_instance
  have : GeometricallyConnected Q.hom := .of_comp_surjective p.left Q.hom
  let B : AbelianScheme S :=
    { toOver := Q
      grpObj := grp
      isProper := inferInstance
      smooth := inferInstance
      geometricallyConnected := inferInstance }
  obtain ⟨q, hq⟩ : ∃ q : A ⟶ B, toOverHom q = p :=
    ⟨homMk p (IsMonHom.one_hom p) (IsMonHom.mul_hom p), toOverHom_homMk _ _ _⟩
  refine ⟨B, q, ?_, hq ▸ hk⟩
  rw [isIsogeny_iff_isFinite_and_surjective, hq]
  exact ⟨‹_›, ‹_›⟩

/-- **Quotients of abelian schemes by finite locally free subgroup schemes.** Let `A` be an abelian
scheme over any scheme `S`, and `i : H ⟶ A` a finite locally free subgroup scheme, whose rank may
vary on `S`. Then there are an abelian scheme `B` and an isogeny `q : A ⟶ B` whose kernel pair is
the translation relation along `i`. -/
theorem exists_isIsogeny_isKernelPair (A : AbelianScheme S) [GrpObj H] (i : H ⟶ A.toOver)
    [IsMonHom i] [Mono i] [IsFinite H.hom] [Flat H.hom] [LocallyOfFinitePresentation H.hom] :
    ∃ (B : AbelianScheme S) (q : A ⟶ B), IsIsogeny q ∧
      IsKernelPair (toOverHom q) (fst A.toOver H) (rightTranslationAlong i) := by
  -- multiplication by the rank of `H`, a locally constant function on `S`
  let r : LocallyConstant S ℕ := ⟨H.hom.finrank, H.hom.isLocallyConstant_finrank⟩
  let φ : A.toOver ⟶ A.toOver := r.overDesc fun n ↦ A.mulBy n
  -- the rank is nonzero everywhere, because `H` has a unit section; `finrank_pos` is stated for
  -- `Over.mk p`, and `Over.mk H.hom` is `H` and `r s` is `H.hom.finrank s` by definition
  have hr (s : S) : (r s : ℤ) ≠ 0 :=
    have : MonObj (Over.mk H.hom) := ‹GrpObj H›.toMonObj
    Nat.cast_ne_zero.mpr (GroupScheme.finrank_pos s).ne'
  have : IsAffineHom φ.left :=
    r.property_overDesc_left fun s ↦ (isFinite_mulBy_left (.inl (hr s))).toIsAffineHom
  -- by Deligne's theorem the commutative group scheme `H` is killed by its rank
  have : IsCommMonObj H := TauCeti.isCommMonObj_of_mono i
  have h := GroupScheme.overDesc_finrank_pow_eq_one (𝟙 H)
  have hφ : i ≫ φ = 1 := calc
    i ≫ φ = r.overDesc (fun n ↦ 𝟙 H ^ n) ≫ i := by simp [φ, MonObj.pow_comp]
    _ = 1 := by rw [h, MonObj.one_comp]
  -- so `H` has a scheme of cosets, and the structure of an abelian scheme descends to it
  obtain ⟨Q, p, -, -, -, hk, _, _, _, _⟩ := GroupScheme.exists_quotient_of_comp_eq_one i φ hφ
  exact A.exists_isIsogeny_of_isKernelPair i p hk

end TauCeti.AlgebraicGeometry.AbelianScheme
