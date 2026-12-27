/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
public import TauCeti.AlgebraicGeometry.GroupScheme.TranslationQuotient
import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Quotient
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.KilledByRank
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# Quotients of abelian schemes by finite locally free subgroup schemes

Let `A` be an abelian scheme over `S` with commutative group law and `i : H ⟶ A` a finite locally
free closed subgroup scheme. A quotient of `A` by `H` is an isogeny `q : A ⟶ B` of abelian schemes
whose kernel pair is the translation relation along `i`, the pair of maps `A × H ⇉ A` given by
`(x, c) ↦ x` and `(x, c) ↦ x + i(c)`. Then:

* a homomorphism `g : A ⟶ C` factors through `q` exactly when it kills `H`, and then uniquely
  (`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_eq_iff_comp_eq_one`);
* the degree of `q` is the rank of `H`
  (`TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.degree_eq_finrank_of_isKernelPair`), and `H`
  is the scheme-theoretic kernel of `q`
  (`TauCeti.isPullback_one_of_isKernelPair_rightTranslationAlong`).

A quotient exists whenever `H` lies in the kernel of an affine homomorphism out of `A`
(`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isIsogeny_isKernelPair_of_comp_eq_one`): the
invariant functions relative to that homomorphism form the scheme of cosets
(`TauCeti.GroupScheme.exists_quotient_of_comp_eq_one`), the group law descends to it, and
properness, smoothness and geometric connectedness descend along the finite locally free
projection. By Deligne's theorem a subgroup scheme of constant rank `n` is killed by `n`, so a
quotient exists wherever multiplication by `n` is affine, for instance when `n` is invertible on `S`
(`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isIsogeny_isKernelPair_of_finrank`). Over a field
multiplication by every nonzero integer is finite, so every finite subgroup scheme of an abelian
variety has a quotient; this is
`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isIsogeny_isKernelPair` in
`TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.SubgroupQuotient`.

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

/-- **Quotients by subgroup schemes in the kernel of an affine homomorphism.** Let `A` be an
abelian scheme over `S` with commutative group law, and `i : H ⟶ A` a finite locally free subgroup
scheme. If `i` is killed by an affine homomorphism `φ` out of `A`, then there are an abelian scheme
`B`, again commutative, and an isogeny `q : A ⟶ B` whose kernel pair is the translation relation
along `i`. -/
theorem exists_isIsogeny_isKernelPair_of_comp_eq_one (A : AbelianScheme S)
    [IsCommMonObj A.toOver] {G : Over S} [GrpObj H] [MonObj G] (i : H ⟶ A.toOver) [IsMonHom i]
    [Mono i] [IsFinite H.hom] [Flat H.hom] [LocallyOfFinitePresentation H.hom]
    (φ : A.toOver ⟶ G) [IsMonHom φ] [IsAffineHom φ.left] (hφ : i ≫ φ = 1) :
    ∃ (B : AbelianScheme S) (q : A ⟶ B), IsCommMonObj B.toOver ∧ IsIsogeny q ∧
      IsKernelPair (toOverHom q) (fst A.toOver H) (rightTranslationAlong i) := by
  obtain ⟨Q, p, -, -, -, hk, _, _, _, _⟩ := GroupScheme.exists_quotient_of_comp_eq_one i φ hφ
  obtain ⟨grp, comm, _⟩ :=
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
  refine ⟨B, q, comm, ?_, hq ▸ hk⟩
  rw [isIsogeny_iff_isFinite_and_surjective, hq]
  exact ⟨‹_›, ‹_›⟩

/-- **Quotients by subgroup schemes of constant rank.** Let `A` be an abelian scheme over `S`
with commutative group law, and `i : H ⟶ A` a finite locally free subgroup scheme of constant rank
`n`. If multiplication by `n` on `A` is affine, then there are an abelian scheme `B` and an isogeny
`q : A ⟶ B` whose kernel pair is the translation relation along `i`. Multiplication by `n` is
finite, hence affine, when at every point of `S` either `n` is nonzero in the residue field or the
fibre of `A` has dimension zero, for instance if `n` is invertible on `S`
(`TauCeti.AlgebraicGeometry.AbelianScheme.isFinite_mulBy_left`), and over a field whenever
`n ≠ 0`. -/
theorem exists_isIsogeny_isKernelPair_of_finrank (A : AbelianScheme S) [IsCommMonObj A.toOver]
    [GrpObj H] (i : H ⟶ A.toOver) [IsMonHom i] [Mono i] [IsFinite H.hom] [Flat H.hom]
    {n : ℕ} [IsAffineHom (A.mulBy n).left]
    (hH : ∀ s, H.hom.finrank s = n) :
    ∃ (B : AbelianScheme S) (q : A ⟶ B), IsCommMonObj B.toOver ∧ IsIsogeny q ∧
      IsKernelPair (toOverHom q) (fst A.toOver H) (rightTranslationAlong i) := by
  have := H.hom.locallyOfFinitePresentation_of_finrank_eq hH
  -- by Deligne's theorem the subgroup scheme is killed by its rank
  have hi : i ≫ A.mulBy n = 1 := by
    -- Deligne's theorem is stated for group objects written `Over.mk p`
    let : GrpObj (Over.mk H.hom) := ‹GrpObj H›
    let : GrpObj (Over.mk A.toOver.hom) := A.grpObj
    have : IsCommMonObj (Over.mk A.toOver.hom) := ‹IsCommMonObj A.toOver›
    rw [comp_mulBy, zpow_natCast]
    exact GroupScheme.pow_eq_one_of_finrank_of_mono i ‹_› ‹_› hH
  exact A.exists_isIsogeny_isKernelPair_of_comp_eq_one i (A.mulBy n) hi

end TauCeti.AlgebraicGeometry.AbelianScheme
