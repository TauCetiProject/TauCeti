/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Pullback
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Finite
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Degree of multiplication on an abelian variety

On an abelian variety of dimension `g`, multiplication by an integer `n` has degree `|n|^{2g}`, in
every characteristic. For a symmetric class `c`, that is `[-1]^* c = c`, the theorem of the cube
gives `[n]^* c = c^{n²}`, so the numerical self-intersection number satisfies
`([n]^* c)^g = n^{2g} (c^g)`, while the projection formula for the finite flat morphism `[n]` gives
`([n]^* c)^g = deg [n] · (c^g)`. Hence `deg [n] · (c^g) = n^{2g} · (c^g)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_mul_eulerIntersectionNumber`). An abelian
variety carries a symmetric ample class, `a · [-1]^* a` for any ample class `a`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isAmple_and_pullback_inv_eq`, in
`TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity`), and an ample class has positive top
self-intersection (`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerIntersectionNumber_pos`).
Cancelling `(c^g)` gives `deg [n] = |n|^{2g}`
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`; Milne, Theorem 8.2), and in
dimension one `deg [n] = n²`.

In every dimension, the scheme-theoretic `n`-torsion of nonzero index has rank the degree of `[n]`
(`TauCeti.AlgebraicGeometry.AbelianVariety.finrank_torsion_eq_deg_mulBy`), since it is the kernel
of the isogeny `[n]`.

## References

* [Stacks Project, Tag 0BFG](https://stacks.math.columbia.edu/tag/0BFG).
* J. S. Milne, *Abelian Varieties* (2022 revision), Theorem 8.2 and its proof.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Example 1.2.33, for the positivity of the
  top self-intersection of an ample class.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped MonObj GrpObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {K : Type u} [Field K]

/-- **The rank of the torsion is the degree of multiplication.** On an abelian variety of any
dimension, in every characteristic, the scheme-theoretic `n`-torsion `A[n]` of nonzero index `n`
has rank over `K` equal to the degree of multiplication by `n`: `[n]` is an isogeny and `A[n]` is
its kernel. -/
theorem finrank_torsion_eq_deg_mulBy (A : AbelianVariety K) {n : ℤ} (hn : n ≠ 0)
    (s : Spec (.of K)) :
    (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom.finrank s = deg (mulBy A n) := by
  rw [Subsingleton.elim s (IsLocalRing.closedPoint K), GroupScheme.torsion_eq_kernel,
    intCast_asHom_eq_mulBy_hom, deg_eq_finrank_kernel (isIsogeny_mulBy A hn)]

/-- **The degree of multiplication against the top self-intersection.** Let `A` be an abelian
variety of dimension `g` and `c` a symmetric line-bundle class on `A`, that is `[-1]^* c = c`. For
every integer `n`, `deg [n] · (c^g) = n^{2g} · (c^g)`, where `(c^g)` is the numerical
self-intersection number of `c`. -/
theorem deg_mulBy_mul_eulerIntersectionNumber (A : AbelianVariety K) {g : ℕ} (hg : A.dim = g)
    {c : LineBundleClass A.toScheme} (hc : pullback ι[A.toOver].left c = c) (n : ℤ) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    deg (mulBy A n) * eulerIntersectionNumber K (fun _ : Fin g ↦ c) =
      n ^ (2 * g) * eulerIntersectionNumber K (fun _ : Fin g ↦ c) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have hX : topologicalKrullDim A.toScheme ≤ Fintype.card (Fin g) := by
    rw [Fintype.card_fin, ← A.dim_def, hg]
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mulBy_zero, deg_one]
    rcases eq_or_ne g 0 with rfl | hg0
    · simp [hg]
    · simp [hg, hg0]
  -- `[n]` is a finite flat endomorphism of degree `deg [n]` with `[n]^* c = c^{n²}`.
  have hf := isIsogeny_mulBy A hn
  have : IsFinite (Hom.toSchemeHom (mulBy A n)) := hf.isFinite
  have : Flat (Hom.toSchemeHom (mulBy A n)) := hf.flat
  have : (Hom.toSchemeHom (mulBy A n)).IsOver (Spec (.of K)) := ⟨(Hom.toOverHom (mulBy A n)).w⟩
  have hu : pullback η[A.toOver].left c = 1 :=
    Subsingleton.elim (α := LineBundleClass (Spec (.of K))) _ _
  have hpull : pullback (Hom.toSchemeHom (mulBy A n)) c = c ^ (n ^ 2) := by
    rw [Hom.toSchemeHom, mulBy_eq_zpow, toOverHom_zpow, Hom.toOverHom_id,
      pullback_zpow_of_cubeClass_eq_one_of_symmetric (cubeClass_eq_one c) hu hc, Over.id_left,
      pullback_id]
  have hp := eulerIntersectionNumber_pullback_eq_finrank_mul K hX (Hom.toSchemeHom (mulBy A n))
    (fun _ ↦ c) A.zeroPoint
  rw [← deg_eq_finrank hf, hpull, eulerIntersectionNumber_zpow K hX] at hp
  rw [← hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2]

/-- **The degree of multiplication by `n`.** On an abelian variety of dimension `g` over any
field, in every characteristic, multiplication by an integer `n` has degree `|n|^{2g}`, with
`0⁰ = 1` in dimension zero. -/
theorem deg_mulBy_of_dim_eq (A : AbelianVariety K) {g : ℕ} (hg : A.dim = g) (n : ℤ) :
    deg (mulBy A n) = n.natAbs ^ (2 * g) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  obtain ⟨c, ha, hc⟩ := A.exists_isAmple_and_pullback_inv_eq
  have hX : topologicalKrullDim A.toScheme = Fintype.card (Fin g) := by
    rw [Fintype.card_fin, ← A.dim_def, hg]
  have hpos := ha.eulerIntersectionNumber_pos K hX
  have h : (deg (mulBy A n) : ℤ) = n ^ (2 * g) :=
    mul_right_cancel₀ hpos.ne' (deg_mulBy_mul_eulerIntersectionNumber A hg hc n)
  rw [← Int.natAbs_pow, ← h, Int.natAbs_natCast]

/-- On a one-dimensional abelian variety, multiplication by an integer has degree its square in
every characteristic. -/
theorem deg_mulBy_of_dim_eq_one (A : AbelianVariety K) (hA : A.dim = 1) (n : ℤ) :
    deg (mulBy A n) = n.natAbs ^ 2 :=
  A.deg_mulBy_of_dim_eq (g := 1) (by rw [hA, Nat.cast_one]) n

/-- The scheme-theoretic torsion of nonzero index on a one-dimensional abelian variety has rank
equal to the square of the index. -/
theorem finrank_torsion_of_dim_eq_one (A : AbelianVariety K) (hA : A.dim = 1) {n : ℤ}
    (hn : n ≠ 0) :
    (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom.finrank (IsLocalRing.closedPoint K) =
      n.natAbs ^ 2 :=
  (A.finrank_torsion_eq_deg_mulBy hn _).trans (deg_mulBy_of_dim_eq_one A hA n)

end TauCeti.AlgebraicGeometry.AbelianVariety
