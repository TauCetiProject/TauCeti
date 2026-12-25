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
import TauCeti.AlgebraicGeometry.GroupScheme.KilledByRank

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

By Deligne's theorem `H` is killed by its rank `n ≥ 1`, and multiplication by the nonzero
integer `n` is an isogeny in every characteristic
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy`), hence affine. The quotient is then the one constructed for abelian schemes in
`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isIsogeny_isKernelPair_of_comp_eq_one`, transported
along the identification of abelian schemes over `Spec K` with abelian varieties over `K`.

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
  -- `H` is killed by its rank `n`, which is positive since `H` has the unit point
  let n := H.hom.finrank (IsLocalRing.closedPoint K)
  have hH : ∀ s, H.hom.finrank s = n := fun s ↦ congrArg H.hom.finrank (Subsingleton.elim _ _)
  have hn : (n : ℤ) ≠ 0 := by
    have := H.hom.one_le_finrank_map (η[H].left (IsLocalRing.closedPoint K))
    rw [hH] at this
    omega
  have hi : i ≫ Hom.toOverHom (mulBy A n) = 1 := by
    -- Deligne's theorem is stated for group objects written `Over.mk p`
    let : GrpObj (Over.mk H.hom) := ‹GrpObj H›
    let : GrpObj (Over.mk A.toOver.hom) := A.grpObj
    have : IsCommMonObj (Over.mk A.toOver.hom) := A.isCommMonObj
    rw [mulBy_eq_zpow, toOverHom_zpow, Hom.toOverHom_id, GrpObj.comp_zpow, Category.comp_id,
      zpow_natCast]
    exact GroupScheme.pow_eq_one_of_finrank_of_mono i ‹_› inferInstance inferInstance hH
  -- the abelian scheme `ofAbelianVariety A` is `A` with the same group law, by definition, but
  -- instance search does not unfold it, so the data are restated with `A'` in their types
  let A' := AbelianScheme.ofAbelianVariety A
  let i' : H ⟶ A'.toOver := i
  let φ : A'.toOver ⟶ A.toOver := Hom.toOverHom (mulBy A n)
  have : IsCommMonObj A'.toOver := A.isCommMonObj
  have : IsMonHom i' := ‹IsMonHom i›
  have : Mono i' := ‹Mono i›
  have : IsMonHom φ := inferInstanceAs (IsMonHom (Hom.toOverHom (mulBy A n)))
  have : IsAffineHom φ.left := (isIsogeny_mulBy A hn).isFinite.toIsAffineHom
  obtain ⟨B, q, -, hq, hk⟩ := A'.exists_isIsogeny_isKernelPair_of_comp_eq_one i' φ hi
  obtain ⟨q', hq'⟩ : ∃ q' : A ⟶ B.toAbelianVariety, Hom.toOverHom q' = AbelianScheme.toOverHom q :=
    ⟨AbelianScheme.toAbelianVarietyFunctor.map q,
      AbelianScheme.toOverHom_toAbelianVarietyFunctor_map q⟩
  refine ⟨B.toAbelianVariety, q', ?_, ?_⟩
  · rw [isIsogeny_iff, Hom.toSchemeHom, hq']
    exact ⟨hq.isFinite, hq.surjective⟩
  · rw [hq']
    exact hk

end TauCeti.AlgebraicGeometry.AbelianVariety
