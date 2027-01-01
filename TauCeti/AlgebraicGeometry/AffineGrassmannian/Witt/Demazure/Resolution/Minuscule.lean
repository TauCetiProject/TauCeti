/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Minuscule
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Perfect
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Tilde
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Examples

/-!
# Minuscule Demazure resolutions are Grassmannians

Let `p` be a prime, `k` a commutative ring and `ν : Fin n → ℕ` with all entries at most one, exactly
`d` of them nonzero. A point of the Demazure resolution `D_ν` over a perfect `k`-algebra `S` is a
chain with one step `W(S)ⁿ ⊇ Λ ⊇ p W(S)ⁿ`, so `D_ν` is the Schubert cell of type `ν`. The reduction
of `Λ` modulo `p` then identifies `D_ν` with the functor of quotients of `kⁿ` of rank `d`, that is,
with the points over perfect algebras of the Grassmannian `G(d, kⁿ)` over `Spec k`. The Grassmannian
is written here as the relative Grassmannian of the free sheaf attached to `kⁿ`, whose universal
quotient is a vector bundle on it.

## Main definitions

* `TauCeti.AffineGrassmannian.wittDemazureResolutionIsoGrassmannian`: the isomorphism of `D_ν` with
  the Grassmannian functor.
* `TauCeti.AffineGrassmannian.wittDemazureResolutionIsoGrassmannianPoints`: the isomorphism of `D_ν`
  with the functor of points of the Grassmannian scheme.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittDemazureResolutionIsoGrassmannian_hom_app_iff`: the point of
  the Grassmannian attached to a chain is the reduction of its lattice modulo `p`.
* `TauCeti.AffineGrassmannian.mem_lattice_wittDemazureResolutionIsoGrassmannian_inv_app_iff`: the
  lattice of the chain attached to a point of the Grassmannian is the preimage of this point.
* `wittDemazureResolutionIsoGrassmannianPoints_hom_app_left_comp_grassmannianTildeIso_hom`:
  the morphism of schemes attached to a chain is the one classifying this point.
* `toSchemeHom_hom_app_wittDemazureResolutionIsoGrassmannianPoints_inv_app`:
  conversely, the chain attached to a morphism of schemes has the point which it classifies.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory AlgebraicGeometry CommAlgCat TauCeti.CommAlgCat Finset
open scoped Module.Grassmannian

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable (p n : ℕ) [Fact p.Prime] {ν : Fin n → ℕ} (k : Type u) [CommRing k]

local notation "𝕎" => WittVector p

section Cell

variable (hν : ∀ i, ν i ≤ 1)

include hν in
private theorem range_toLattice_le : Subfunctor.range (wittDemazureResolutionToLattice.{u} p n ν) ≤
    schubertCellWittLatticeSubfunctor p n ν := by
  rintro A _ ⟨x, rfl⟩
  rw [wittDemazureResolutionToLattice_app_apply,
    schubertCellWittLatticeSubfunctor_eq_of_forall_le_one hν]
  exact lattice_mem_schubertWittLatticeSubfunctor x

/-- The map from `D_ν` to the Schubert cell of type `ν`, which is all of `Gr_{≤ν}`. -/
private noncomputable def toCell : wittDemazureResolution.{u} p n ν ⟶
    (schubertCellWittLatticeSubfunctor p n ν).toFunctor :=
  Subfunctor.lift (wittDemazureResolutionToLattice p n ν) (range_toLattice_le p n hν)

/-- `toCell` on perfect `k`-algebras. -/
private noncomputable def perfectToCell : perfectAlgebraWittDemazureResolution.{u, u} p n ν k ⟶
    perfectAlgebraSchubertCellWittLattice p n ν k :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (toCell p n hν))

private theorem coe_perfectToCell_app_apply {S : PerfectFpAlgCat.{u} p k}
    (x : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) ν
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))) :
    ((perfectToCell p n k hν).app S x).val = x.lattice :=
  -- By definition `perfectToCell` over `S` is `wittDemazureResolutionToLattice` over the ring `S`.
  wittDemazureResolutionToLattice_app_apply (A := (ObjectProperty.ιOfLE
    isPerfectFpAlgebra_le_isReducedFpAlgebra).obj ((perfectForgetToRing p k).obj S)) x

private theorem isIso_perfectToCell : IsIso (perfectToCell p n k hν) := by
  let F := perfectForgetToRing.{u} p k ⋙ ObjectProperty.ιOfLE
    isPerfectFpAlgebra_le_isReducedFpAlgebra
  let P := (schubertCellWittLatticeSubfunctor p n ν).preimage
    (wittDemazureResolutionToLattice p n ν)
  -- Every chain lies over the cell.
  have hP : P = ⊤ := (Subfunctor.preimage_eq_top_iff _ _).2 (range_toLattice_le p n hν)
  have : IsIso P.ι := P.eq_top_iff_isIso.1 hP
  have h : P.ι ≫ toCell p n hν = (schubertCellWittLatticeSubfunctor p n ν).fromPreimage
      (wittDemazureResolutionToLattice p n ν) := by
    rw [← cancel_mono (schubertCellWittLatticeSubfunctor p n ν).ι, Category.assoc, toCell,
      Subfunctor.lift_ι, Subfunctor.fromPreimage_ι]
  have := isIso_whiskerLeft_fromPreimage_schubertCellWittLatticeSubfunctor ν F fun S ↦
    (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property).1
  rw [← h, Functor.whiskerLeft_comp] at this
  -- By definition whiskering with the composite `F` is whiskering twice.
  exact IsIso.of_isIso_comp_left (Functor.whiskerLeft F P.ι) (Functor.whiskerLeft F (toCell p n hν))

end Cell

variable {d : ℕ} (hν : ∀ i, ν i ≤ 1) (hd : #{i | 0 < ν i} = d)

/-- **Minuscule Demazure resolutions are Grassmannians.** If all entries of `ν` are at most one and
`d` of them are nonzero, then `D_ν` is the functor of quotients of `kⁿ` of rank `d`, on perfect
`k`-algebras. A chain over `S` with lattice `Λ` goes to the reduction `Λ ⧸ p W(S)ⁿ ⊆ Sⁿ`
(`mem_wittDemazureResolutionIsoGrassmannian_hom_app_iff`). -/
noncomputable def wittDemazureResolutionIsoGrassmannian :
    perfectAlgebraWittDemazureResolution p n ν k ≅ Grassmannian.perfectFunctor p (Fin n → k) d :=
  haveI := isIso_perfectToCell p n k hν
  asIso (perfectToCell p n k hν) ≪≫ schubertCellIsoGrassmannian p n ν k hν ≪≫ eqToIso (by rw [hd])

variable {p n} in
/-- The point of the Grassmannian attached to a chain over `S` with lattice `Λ` is the reduction of
`Λ` modulo `p`: a vector of `S ⊗ kⁿ` lies in it exactly when any lift of its coordinates to `W(S)`
lies in `Λ`. -/
theorem mem_wittDemazureResolutionIsoGrassmannian_hom_app_iff {S : PerfectFpAlgCat.{u} p k}
    {y : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) ν
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))}
    {z : TensorProduct k S.obj (Fin n → k)} {w : Fin n → 𝕎 S.obj}
    (hz : TensorProduct.piScalarRight k S.obj S.obj (Fin n) z = fun i ↦ (w i).coeff 0) :
    z ∈ ((wittDemazureResolutionIsoGrassmannian p n k hν hd).hom.app S y).toSubmodule ↔
      (fun i ↦ algebraMap (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (w i)) ∈ y.lattice := by
  subst hd
  -- By definition the isomorphism is `perfectToCell` followed by `schubertCellIsoGrassmannian`, and
  -- by `eqToIso` of the equality of ranks, which is now the identity.
  exact (mem_schubertCellIsoGrassmannian_hom_app_iff k S hν hz).trans <|
    iff_of_eq (congrArg (_ ∈ ·) (coe_perfectToCell_app_apply p n k hν y))

variable {p n} in
/-- The lattice of the chain attached to a point `N` of the Grassmannian over `S` is the preimage of
`N`: a vector of `W(S)ⁿ` lies in it exactly when its reduction modulo `p` lies in `N`. -/
theorem mem_lattice_wittDemazureResolutionIsoGrassmannian_inv_app_iff {S : PerfectFpAlgCat.{u} p k}
    {N : (Grassmannian.perfectFunctor p (Fin n → k) d).obj S}
    {z : TensorProduct k S.obj (Fin n → k)} {w : Fin n → 𝕎 S.obj}
    (hz : TensorProduct.piScalarRight k S.obj S.obj (Fin n) z = fun i ↦ (w i).coeff 0) :
    (fun i ↦ algebraMap (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (w i)) ∈
        DemazureSublattice.lattice
          ((wittDemazureResolutionIsoGrassmannian p n k hν hd).inv.app S N) ↔
      z ∈ N.toSubmodule := by
  rw [← mem_wittDemazureResolutionIsoGrassmannian_hom_app_iff k hν hd hz, Iso.inv_hom_id_app_apply]

/-- **Minuscule Demazure resolutions as schemes.** If all entries of `ν` are at most one and `d` of
them are nonzero, then the Grassmannian `G(d, kⁿ)` over `Spec k` has the same points over perfect
`k`-algebras as `D_ν`. -/
noncomputable def wittDemazureResolutionIsoGrassmannianPoints :
    perfectAlgebraWittDemazureResolution p n ν k ≅ (perfectPointsFunctor p k).obj
      (Over.mk (Scheme.Modules.grassmannianToBase
        (tilde (ModuleCat.of (CommRingCat.of k) (Fin n → k))) d)) :=
  wittDemazureResolutionIsoGrassmannian p n k hν hd ≪≫
    Functor.isoWhiskerLeft _ (grassmannianFunctorIsoPointsFunctor k (Fin n → k) d) ≪≫
      (perfectPointsFunctor p k).mapIso
        (Over.isoMk
          (Scheme.Modules.grassmannianTildeIso (ModuleCat.of (CommRingCat.of k) (Fin n → k)) d).symm
          (Scheme.Modules.grassmannianTildeIso_inv_toBase _ _))

/-- The morphism `Spec S ⟶ G(d, kⁿ)` attached to a chain over `S` is the one classifying the point
`TauCeti.AffineGrassmannian.wittDemazureResolutionIsoGrassmannian` attached to this chain. -/
@[reassoc (attr := simp)]
theorem wittDemazureResolutionIsoGrassmannianPoints_hom_app_left_comp_grassmannianTildeIso_hom
    {S : PerfectFpAlgCat.{u} p k} (y : (perfectAlgebraWittDemazureResolution p n ν k).obj S) :
    dsimp% Over.Hom.left ((wittDemazureResolutionIsoGrassmannianPoints p n k hν hd).hom.app S y) ≫
        (Scheme.Modules.grassmannianTildeIso (ModuleCat.of (CommRingCat.of k) (Fin n → k)) d).hom =
      Module.Grassmannian.toSchemeHom
        ((wittDemazureResolutionIsoGrassmannian p n k hν hd).hom.app S y) := by
  let N := (wittDemazureResolutionIsoGrassmannian p n k hν hd).hom.app S y
  let i := Scheme.Modules.grassmannianTildeIso (ModuleCat.of (CommRingCat.of k) (Fin n → k)) d
  -- By definition the isomorphism takes `y` to the morphism classifying `N`, followed by `i.inv`.
  have h : Over.Hom.left
      ((wittDemazureResolutionIsoGrassmannianPoints p n k hν hd).hom.app S y) =
        Module.Grassmannian.toSchemeHom N ≫ i.inv :=
    (perfectPointsFunctor_map_app_apply_left _ _).trans
      (congrArg (· ≫ i.inv) (grassmannianFunctorIsoPointsFunctor_hom_app_left N))
  exact i.eq_comp_inv.1 h

/-- The chain attached to a morphism `x : Spec S ⟶ G(d, kⁿ)` corresponds, under
`TauCeti.AffineGrassmannian.wittDemazureResolutionIsoGrassmannian`, to the point which `x`
classifies. -/
@[simp]
theorem toSchemeHom_hom_app_wittDemazureResolutionIsoGrassmannianPoints_inv_app
    {S : PerfectFpAlgCat.{u} p k} (x : ((perfectPointsFunctor p k).obj (Over.mk
      (Scheme.Modules.grassmannianToBase
        (tilde (ModuleCat.of (CommRingCat.of k) (Fin n → k))) d))).obj S) :
    dsimp% Module.Grassmannian.toSchemeHom
        ((wittDemazureResolutionIsoGrassmannian p n k hν hd).hom.app S
          ((wittDemazureResolutionIsoGrassmannianPoints p n k hν hd).inv.app S x)) =
      Over.Hom.left x ≫
        (Scheme.Modules.grassmannianTildeIso (ModuleCat.of (CommRingCat.of k) (Fin n → k)) d).hom :=
    by
  rw [← wittDemazureResolutionIsoGrassmannianPoints_hom_app_left_comp_grassmannianTildeIso_hom,
    Iso.inv_hom_id_app_apply]

end TauCeti.AffineGrassmannian
