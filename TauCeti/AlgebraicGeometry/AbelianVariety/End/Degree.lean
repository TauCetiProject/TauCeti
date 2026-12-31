/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.LineBundle
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.AbelianVariety.PullbackMulBy
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Ample
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.Data.Int.MulPred

/-!
# Degree of multiplication on an abelian variety

For an abelian variety of dimension one, multiplication by an integer `n` has degree `n²` in every
characteristic. For nonzero `n`, pullback along `[n]` multiplies the Euler degree by `n²`, by the
theorem of the cube, and by the rank of the isogeny, because it is finite and flat. An ample class
has positive degree, so these two factors agree and the scheme-theoretic `n`-torsion has rank `n²`
over the ground field.

In every dimension `g` the same two computations apply to the numerical self-intersection number
`(c^g)` of a symmetric class `c`, in every characteristic: the theorem of the cube gives
`[n]^* c = c^{n²}`, so `([n]^* c)^g = n^{2g} (c^g)`, while the projection formula for
homomorphisms of abelian varieties gives `([n]^* c)^g = deg [n] · (c^g)`. Hence
`deg [n] · (c^g) = n^{2g} · (c^g)`. For a symmetric ample class `c`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isAmple_and_pullback_inv_eq`), the number
`(c^g)` is positive
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerIntersectionNumber_pos`) and can be
cancelled (Milne, Theorem 8.2), so the identity holds for every class `c`, symmetric or not
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_mul_eulerIntersectionNumber`).

In every dimension, the scheme-theoretic `n`-torsion of nonzero index has rank the degree of `[n]`
(`TauCeti.AlgebraicGeometry.AbelianVariety.finrank_torsion_eq_deg_mulBy`), since it is the kernel
of the isogeny `[n]`.

## References

* [Stacks Project, Tag 0BFG](https://stacks.math.columbia.edu/tag/0BFG).
* J. S. Milne, *Abelian Varieties* (2022 revision), Theorem 8.2 and its proof.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped MonObj GrpObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {K : Type u} [Field K]

private theorem eulerDegree_pullback_mulBy (A : AbelianVariety K)
    [RelativeDimensionLE 1 A.toOver.hom] (c : LineBundleClass A.toScheme) (n : ℤ) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    eulerDegree K (pullback (Hom.toSchemeHom (mulBy A n)) c) =
      n ^ 2 * eulerDegree K c := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : RelativeDimensionLE 1 (A.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (RelativeDimensionLE 1 A.toOver.hom)
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one K
    ((relativeDimensionLE_iff_of_field (A.toScheme ↘ Spec (.of K))).mp inferInstance)
  have : IsIso ι[A.toOver].left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (.of K))).map ι[A.toOver]))
  have hi := eulerDegree_pullback_of_isIso (k := K) ι[A.toOver].left ι[A.toOver].w c
  dsimp only
  rw [pullback_toSchemeHom_mulBy]
  simp only [eulerDegree_mul_of_isIntegral, eulerDegree_zpow_of_isIntegral, hi]
  rw [← add_mul, Int.mul_add_one_ediv_two_add_mul_sub_one_ediv_two]

/-- On a one-dimensional abelian variety, multiplication by an integer has degree its square in
every characteristic. -/
theorem deg_mulBy_of_dim_eq_one (A : AbelianVariety K) (hA : A.dim = 1) (n : ℤ) :
    deg (mulBy A n) = n.natAbs ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp [hA]
  obtain ⟨c, ha⟩ := A.exists_isAmple
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : RelativeDimensionLE 1 A.toOver.hom :=
    (relativeDimensionLE_iff_of_field A.toOver.hom).2 hA.le
  have : RelativeDimensionLE 1 (A.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (RelativeDimensionLE 1 A.toOver.hom)
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    K hA.le
  have : Nontrivial A.toScheme :=
    TauCeti.nontrivial_of_topologicalKrullDim_pos (by rw [← A.dim_def, hA]; decide)
  let f := mulBy A n
  have hf : IsIsogeny f := isIsogeny_mulBy A hn
  have : IsFinite (Hom.toSchemeHom f) := hf.isFinite
  have : Flat (Hom.toSchemeHom f) := hf.flat
  have : (Hom.toSchemeHom f).IsOver (Spec (.of K)) := ⟨(Hom.toOverHom f).w⟩
  have hrank (x : A.toScheme) : (Hom.toSchemeHom f).finrank x = deg f :=
    (deg_eq_finrank hf x).symm
  have hp := eulerDegree_pullback_of_finrank_eq K (Hom.toSchemeHom f) hrank c
  have hd : (deg f : ℤ) = n ^ 2 :=
    mul_right_cancel₀ (ne_of_gt (ha.eulerDegree_pos K))
      (hp.symm.trans (eulerDegree_pullback_mulBy A c n))
  rw [← Int.natAbs_pow_two] at hd
  exact_mod_cast hd

/-- **The rank of the torsion is the degree of multiplication.** On an abelian variety of any
dimension, in every characteristic, the scheme-theoretic `n`-torsion `A[n]` of nonzero index `n`
has rank over `K` equal to the degree of multiplication by `n`: `[n]` is an isogeny and `A[n]` is
its kernel. -/
theorem finrank_torsion_eq_deg_mulBy (A : AbelianVariety K) {n : ℤ} (hn : n ≠ 0)
    (s : Spec (.of K)) :
    (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom.finrank s = deg (mulBy A n) := by
  rw [Subsingleton.elim s (IsLocalRing.closedPoint K), GroupScheme.torsion_eq_kernel,
    intCast_asHom_eq_mulBy_hom, deg_eq_finrank_kernel (isIsogeny_mulBy A hn)]

/-- The scheme-theoretic torsion of nonzero index on a one-dimensional abelian variety has rank
equal to the square of the index. -/
theorem finrank_torsion_of_dim_eq_one (A : AbelianVariety K) (hA : A.dim = 1) {n : ℤ}
    (hn : n ≠ 0) :
    (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom.finrank (IsLocalRing.closedPoint K) =
      n.natAbs ^ 2 :=
  (A.finrank_torsion_eq_deg_mulBy hn _).trans (deg_mulBy_of_dim_eq_one A hA n)

/-- **The degree of multiplication against the top self-intersection.** Let `A` be an abelian
variety of dimension at most `g` and `c` a line-bundle class on `A`. For every integer `n`,
`deg [n] · (c^g) = n^{2g} · (c^g)`, where `(c^g)` is the numerical self-intersection number of
`c`. -/
theorem deg_mulBy_mul_eulerIntersectionNumber (A : AbelianVariety K) {g : ℕ} (hg : A.dim ≤ g)
    (c : LineBundleClass A.toScheme) (n : ℤ) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    deg (mulBy A n) * eulerIntersectionNumber K (fun _ : Fin g ↦ c) =
      n ^ (2 * g) * eulerIntersectionNumber K (fun _ : Fin g ↦ c) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  dsimp only
  rcases hg.lt_or_eq with hlt | heq
  · rw [eulerIntersectionNumber_eq_zero_of_lt K (by rwa [Fintype.card_fin, ← A.dim_def]),
      mul_zero, mul_zero]
  · -- The theorem of the cube and the projection formula for a symmetric ample class `a` give
    -- `deg [n] · (a^g) = n^{2g} · (a^g)`, and `(a^g)` is positive.
    obtain ⟨a, ha, hsym⟩ := A.exists_isAmple_and_pullback_inv_eq
    have hX : topologicalKrullDim A.toScheme = Fintype.card (Fin g) := by
      rw [Fintype.card_fin, ← A.dim_def, heq]
    have hpos : 0 < eulerIntersectionNumber K fun _ : Fin g ↦ a :=
      ha.eulerIntersectionNumber_pos K hX
    have hp := eulerIntersectionNumber_pullback_toSchemeHom (mulBy A n) hX.le hX.le fun _ ↦ a
    dsimp only at hp
    rw [pullback_toSchemeHom_mulBy_of_symmetric A hsym, eulerIntersectionNumber_zpow K hX.le,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hp
    rw [mul_right_cancel₀ hpos.ne' hp]

end TauCeti.AlgebraicGeometry.AbelianVariety
