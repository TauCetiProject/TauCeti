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
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.LineBundle
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.AbelianVariety.PullbackMulBy
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Ample

/-!
# Degree of multiplication on an abelian variety

Let `A` be an abelian variety of dimension `g` over a field of any characteristic. Multiplication
by an integer `n` on `A` has degree `|n|^{2g}`
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`). For `n ≠ 0` it is an isogeny of
that degree (`TauCeti.AlgebraicGeometry.AbelianVariety.isogenyOfDegree_intCast_of_dim_eq`), and the
scheme-theoretic `n`-torsion `A[n]`, including its nilpotents, has rank `|n|^{2g}` over the ground
field (`TauCeti.AlgebraicGeometry.AbelianVariety.finrank_torsion_of_dim_eq`).

The degree is computed in two ways on the numerical self-intersection number `(c^g)` of a symmetric
class `c`, that is `[-1]^* c = c`. The theorem of the cube gives `[n]^* c = c^{n²}`, so
`([n]^* c)^g = n^{2g} (c^g)`. For `n ≠ 0` the morphism `[n]` is finite flat, and the projection
formula gives `([n]^* c)^g = deg [n] · (c^g)`. Hence `deg [n] · (c^g) = n^{2g} · (c^g)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_mul_eulerIntersectionNumber`). For `n = 0` this
identity follows instead from the degree of the zero endomorphism, which is `0` if `g > 0` and `1`
if `g = 0`. There is a symmetric ample class on `A`, and its top self-intersection number is
positive, so it cancels.

The rank of the `n`-torsion of nonzero index is the degree of `[n]`
(`TauCeti.AlgebraicGeometry.AbelianVariety.finrank_torsion_eq_deg_mulBy`), since `A[n]` is the
kernel of the isogeny `[n]`.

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
  -- The projection formula for `[n]`, together with `[n]^* c = c^{n²}`.
  have hp := eulerIntersectionNumber_pullback_toSchemeHom (mulBy A n) hX hX fun _ : Fin g ↦ c
  dsimp only at hp
  rw [← hp, pullback_toSchemeHom_mulBy_of_symmetric A hc, eulerIntersectionNumber_zpow K hX,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2]

/-- **The degree of multiplication by `n`.** On an abelian variety of dimension `g` over a field of
any characteristic, multiplication by an integer `n` has degree `|n|^{2g}`, with `0⁰ = 1` in
dimension zero. -/
@[stacks 0BFG "The degree of `[n]`."]
theorem deg_mulBy_of_dim_eq (A : AbelianVariety K) {g : ℕ} (hg : A.dim = g) (n : ℤ) :
    deg (mulBy A n) = n.natAbs ^ (2 * g) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  obtain ⟨c, hample, hsymm⟩ := A.exists_isAmple_and_pullback_inv_eq
  have hpos : 0 < eulerIntersectionNumber K fun _ : Fin g ↦ c :=
    hample.eulerIntersectionNumber_pos K (by rw [← A.dim_def, hg, Fintype.card_fin])
  have hd : (deg (mulBy A n) : ℤ) = n ^ (2 * g) :=
    mul_right_cancel₀ hpos.ne' (A.deg_mulBy_mul_eulerIntersectionNumber hg hsymm n)
  rw [pow_mul, ← Int.natAbs_pow_two, ← pow_mul] at hd
  exact_mod_cast hd

/-- **Multiplication by `n ≠ 0` is an isogeny of degree `|n|^{2g}`**, as an endomorphism of the
commutative group scheme of an abelian variety of dimension `g`. -/
theorem isogenyOfDegree_intCast_of_dim_eq (A : AbelianVariety K) {g : ℕ} (hg : A.dim = g) {n : ℤ}
    (hn : n ≠ 0) :
    GroupScheme.IsogenyOfDegree (n : CategoryTheory.End (CommGrp.mk A.toOver)).asHom.hom
      (n.natAbs ^ (2 * g)) := by
  rw [← A.deg_mulBy_of_dim_eq hg, intCast_asHom_eq_mulBy_hom]
  exact (isIsogeny_mulBy A hn).isogenyOfDegree_deg

/-- **The rank of the torsion.** On an abelian variety of dimension `g` over a field `K` of any
characteristic, the scheme-theoretic `n`-torsion `A[n]` of nonzero index `n` has rank `|n|^{2g}`
over `K`. -/
theorem finrank_torsion_of_dim_eq (A : AbelianVariety K) {g : ℕ} (hg : A.dim = g) {n : ℤ}
    (hn : n ≠ 0) (s : Spec (.of K)) :
    (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom.finrank s = n.natAbs ^ (2 * g) :=
  (A.finrank_torsion_eq_deg_mulBy hn s).trans (A.deg_mulBy_of_dim_eq hg n)

end TauCeti.AlgebraicGeometry.AbelianVariety
