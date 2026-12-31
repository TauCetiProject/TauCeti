/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.GroupScheme.TranslationQuotient
import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.SubgroupQuotient
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Quotient
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# Quotients of abelian varieties by finite subgroup schemes

Every finite subgroup scheme `i : H ⟶ A` of an abelian variety over a field `K`, reduced or not,
has a quotient: there are an abelian variety `B` and an isogeny `q : A ⟶ B` whose kernel pair is
the translation relation along `i`, the pair of maps `A × H ⇉ A` given by `(x, c) ↦ x` and
`(x, c) ↦ x + i(c)` (`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isIsogeny_isKernelPair`).
For such a quotient,

* a homomorphism `g : A ⟶ C` factors through `q` exactly when it kills `H`, and then uniquely
  (`TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_comp_eq_iff_comp_eq_one`);
* the degree of `q` is the rank of `H` over `K`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.deg_eq_finrank_of_isKernelPair`).

The universal property is also stated for a surjective homomorphism `q : B ⟶ Q` with a given
scheme-theoretic kernel `i : H ⟶ B`, that is, a cartesian square

```
H --i--> B
|        |
v        v q
0 -----> Q
```

over `Spec K`. Here `H` can be any scheme over `K`, finite or not. For such a `q`:

* a homomorphism `g : B ⟶ A` factors through `q` exactly when it kills `H`, and then uniquely
  (`TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_comp_eq_iff_of_isPullback`);
* `q` is determined by `i` up to a unique isomorphism under `B`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_iso_comp_eq_of_isPullback`);
* the scheme-theoretic kernel of `j ≫ q`, for a homomorphism `j : D ⟶ B`, is `H ×_B D`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.isPullback_snd_comp_of_isPullback`).

The rank `n` of a finite `H` is at least `1`, and multiplication by the nonzero integer `n` is an
isogeny in every characteristic (`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy`), hence
affine. The quotient is then the one constructed for abelian schemes in
`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isIsogeny_isKernelPair_of_finrank`, which uses
Deligne's theorem that `H` is killed by `n`, transported along the identification of abelian
schemes over `Spec K` with abelian varieties over `K`.

## References

* D. Mumford, *Abelian Varieties*, §12: quotients of an abelian variety by finite subgroup
  schemes and their universal property.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonObj
open _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] {A B C : AbelianVariety K} {H : Over (Spec (.of K))}

/-- **Homomorphisms out of a quotient by a subgroup scheme.** Let `q : A ⟶ B` be a surjective
homomorphism of abelian varieties whose kernel pair is the translation relation along
`i : H ⟶ A`. A homomorphism `g : A ⟶ C` factors through `q` if and only if it kills `H`, and the
factorization is then unique. -/
theorem existsUnique_comp_eq_iff_comp_eq_one (q : A ⟶ B) [Surjective (Hom.toSchemeHom q)]
    (i : H ⟶ A.toOver)
    (h : IsKernelPair (Hom.toOverHom q) (fst A.toOver H) (rightTranslationAlong i)) (g : A ⟶ C) :
    (∃! g' : B ⟶ C, q ≫ g' = g) ↔ i ≫ Hom.toOverHom g = 1 :=
  (existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero q g).trans
    (GroupScheme.kernel_ι_comp_eq_zero_iff_comp_eq_one_of_isKernelPair q.hom.hom i h g.hom.hom)

/-! ### Surjective homomorphisms with a given kernel -/

section Kernel

variable {D Q : AbelianVariety K} {i : H ⟶ B.toOver} {q : B ⟶ Q}

/-- A homomorphism vanishes on its scheme-theoretic kernel. -/
theorem comp_eq_one_of_isPullback (h : IsPullback i (toUnit H) (Hom.toOverHom q) η[Q.toOver]) :
    i ≫ Hom.toOverHom q = 1 :=
  h.w.trans Hom.one_def.symm

/-- **The universal property of the quotient by a kernel.** Let `q : B ⟶ Q` be a surjective
homomorphism of abelian varieties with scheme-theoretic kernel `i : H ⟶ B`. A homomorphism
`g : B ⟶ A` factors through `q` if and only if it vanishes on `H`, and the factorization is then
unique. -/
theorem existsUnique_comp_eq_iff_of_isPullback [Surjective (Hom.toSchemeHom q)]
    (h : IsPullback i (toUnit H) (Hom.toOverHom q) η[Q.toOver]) (g : B ⟶ A) :
    (∃! g' : Q ⟶ A, q ≫ g' = g) ↔ i ≫ Hom.toOverHom g = 1 :=
  existsUnique_comp_eq_iff_comp_eq_one q i
    (isKernelPair_rightTranslationAlong_of_isPullback_one _ _ h) g

/-- **Quotients by a kernel are unique up to unique isomorphism.** If `q : B ⟶ Q` and
`q' : B ⟶ Q'` are surjective homomorphisms of abelian varieties with the same scheme-theoretic
kernel `i : H ⟶ B`, then there is exactly one isomorphism `e : Q ≅ Q'` with `q ≫ e.hom = q'`. -/
theorem existsUnique_iso_comp_eq_of_isPullback {Q' : AbelianVariety K} {q' : B ⟶ Q'}
    [Surjective (Hom.toSchemeHom q)] [Surjective (Hom.toSchemeHom q')]
    (h : IsPullback i (toUnit H) (Hom.toOverHom q) η[Q.toOver])
    (h' : IsPullback i (toUnit H) (Hom.toOverHom q') η[Q'.toOver]) :
    ∃! e : Q ≅ Q', q ≫ e.hom = q' := by
  have hq := comp_eq_one_of_isPullback h
  have hq' := comp_eq_one_of_isPullback h'
  obtain ⟨g, hg, hg_unique⟩ := (existsUnique_comp_eq_iff_of_isPullback h q').mpr hq'
  obtain ⟨g', hg', -⟩ := (existsUnique_comp_eq_iff_of_isPullback h' q).mpr hq
  refine ⟨⟨g, g', ((existsUnique_comp_eq_iff_of_isPullback h q).mpr hq).unique ?_ ?_,
    ((existsUnique_comp_eq_iff_of_isPullback h' q').mpr hq').unique ?_ ?_⟩, hg,
    fun e he ↦ Iso.ext (hg_unique e.hom he)⟩
  · rw [← Category.assoc, hg, hg']
  · exact Category.comp_id q
  · rw [← Category.assoc, hg', hg]
  · exact Category.comp_id q'

/-- If `i : H ⟶ B` is the scheme-theoretic kernel of `q : B ⟶ Q`, then for every homomorphism
`j : D ⟶ B` the scheme-theoretic kernel of `j ≫ q` is the fibre product `H ×_B D`. For abelian
subvarieties `H` and `D` of `B` this is the intersection `H ∩ D`. -/
theorem isPullback_snd_comp_of_isPullback
    (h : IsPullback i (toUnit H) (Hom.toOverHom q) η[Q.toOver]) (j : D ⟶ B) :
    IsPullback (pullback.snd i (Hom.toOverHom j)) (toUnit _) (Hom.toOverHom (j ≫ q))
      η[Q.toOver] := by
  have h' := (IsPullback.of_hasPullback i (Hom.toOverHom j)).paste_horiz h.flip
  rw [← Hom.toOverHom_comp, comp_toUnit] at h'
  exact h'.flip

end Kernel

/-- **The degree of a quotient by a subgroup scheme is the rank of the subgroup scheme.** If the
kernel pair of an isogeny `q : A ⟶ B` is the translation relation along `i : H ⟶ A`, then the
degree of `q` is the rank of `H` over `K`. -/
theorem deg_eq_finrank_of_isKernelPair {q : A ⟶ B} (hq : IsIsogeny q) (i : H ⟶ A.toOver)
    (h : IsKernelPair (Hom.toOverHom q) (fst A.toOver H) (rightTranslationAlong i)) :
    deg q = H.hom.finrank (IsLocalRing.closedPoint K) := by
  have := hq.isFinite
  have := hq.surjective
  have : Flat (Hom.toSchemeHom q) := flat_of_surjective q
  rw [deg_eq_finrank hq B.zeroPoint,
    GroupScheme.finrank_left_eq_finrank_of_isKernelPair i _ h]
  exact congrArg H.hom.finrank (Subsingleton.elim _ _)

/-- **Quotients of abelian varieties by finite subgroup schemes.** For every finite subgroup scheme
`i : H ⟶ A` of an abelian variety over a field, reduced or not, there are an abelian variety `B`
and an isogeny `q : A ⟶ B` whose kernel pair is the translation relation along `i`. -/
theorem exists_isIsogeny_isKernelPair (A : AbelianVariety K) [GrpObj H] (i : H ⟶ A.toOver)
    [IsMonHom i] [Mono i] [IsFinite H.hom] :
    ∃ (B : AbelianVariety K) (q : A ⟶ B), IsIsogeny q ∧
      IsKernelPair (Hom.toOverHom q) (fst A.toOver H) (rightTranslationAlong i) := by
  -- the rank `n` of `H` is positive since `H` has the unit point
  let n := H.hom.finrank (IsLocalRing.closedPoint K)
  have hH : ∀ s, H.hom.finrank s = n := fun s ↦ congrArg H.hom.finrank (Subsingleton.elim _ _)
  have hn : (n : ℤ) ≠ 0 := by
    have := H.hom.one_le_finrank_map (η[H].left (IsLocalRing.closedPoint K))
    rw [hH] at this
    omega
  -- the abelian scheme `ofAbelianVariety A` is `A` with the same group law, by definition, but
  -- instance search does not unfold it, so the data are restated with `A'` in their types
  let A' := AbelianScheme.ofAbelianVariety A
  let i' : H ⟶ A'.toOver := i
  have : IsCommMonObj A'.toOver := A.isCommMonObj
  have : IsMonHom i' := ‹IsMonHom i›
  have : Mono i' := ‹Mono i›
  -- multiplication by the nonzero integer `n` is an isogeny, hence affine
  have : IsAffineHom (A'.mulBy n).left := by
    rw [← AbelianScheme.toOverHom_mulBy_toAbelianVariety A' n]
    exact (isIsogeny_mulBy A hn).isFinite.toIsAffineHom
  obtain ⟨B, q, -, hq, hk⟩ := A'.exists_isIsogeny_isKernelPair_of_finrank i' hH
  obtain ⟨q', hq'⟩ : ∃ q' : A ⟶ B.toAbelianVariety, Hom.toOverHom q' = AbelianScheme.toOverHom q :=
    ⟨AbelianScheme.toAbelianVarietyHom q, AbelianScheme.toOverHom_toAbelianVarietyHom q⟩
  refine ⟨B.toAbelianVariety, q', ?_, ?_⟩
  · rw [isIsogeny_iff, Hom.toSchemeHom, hq']
    exact ⟨hq.isFinite, hq.surjective⟩
  · rw [hq']
    exact hk

end TauCeti.AlgebraicGeometry.AbelianVariety
