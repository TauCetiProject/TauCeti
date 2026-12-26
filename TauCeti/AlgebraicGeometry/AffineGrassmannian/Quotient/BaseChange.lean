/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.RestrictScalars
public import TauCeti.CategoryTheory.Sites.CosetSheaf.Restriction

/-!
# The loop Grassmannian and extension of the base ring

Let `G` be an affine group over a commutative ring `k` with coordinate Hopf algebra `H`, and let `K`
be a commutative `k`-algebra, for example an extension of fields. The base change `G_K` has
coordinate Hopf algebra `K ⊗[k] H`. The loop Grassmannian of `G_K` is the restriction of the loop
Grassmannian of `G` to commutative `K`-algebras: for every commutative `K`-algebra `R`, nonreduced
or not,

```text
Gr_{G_K}(R) ≅ Gr_G(R),
```

where on the right `R` is regarded as a `k`-algebra. Geometrically, the restriction of an fpqc sheaf
along `Spec K ⟶ Spec k` is its base change, so this says `Gr_{G_K} ≅ Gr_G ×_{Spec k} Spec K`. No
flatness of `K` over `k` is needed. The proof combines the corresponding statement for loops and
positive loops (`TauCeti.HopfAlgebra.loopGroupBaseChangeIso`) with the compatibility of fpqc
sheafification with restriction of scalars.

The fpqc topologies fix the universe of the test algebras to be that of the base ring, so `k` and
`K` live in the same universe. Laurent series carry their coefficientwise algebra structures
`HahnSeries.instAlgebra`, as in `TauCeti.HopfAlgebra.loopGroup`.

## Main declarations

* `TauCeti.HopfAlgebra.loopGrassmannianBaseChangeIso`: the isomorphism above, as an isomorphism of
  fpqc sheaves on commutative `K`-algebras.

## Main results

* `TauCeti.HopfAlgebra.loopGrassmannianBaseChangeIso_hom_app_projection_app`,
  `TauCeti.HopfAlgebra.loopGrassmannianBaseChangeIso_hom_app_basePoint` and
  `TauCeti.HopfAlgebra.loopGrassmannianBaseChangeIso_hom_app_smul`: the isomorphism is compatible
  with the projections from the loop groups, the base points and the actions of loops. The
  corresponding statements for its inverse have `inv` in place of `hom`.
* `CommHopfAlgCat.Hom.map_loopGrassmannianMap_comp_loopGrassmannianBaseChangeIso_hom`: it is natural
  in the group `G`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.3.
-/

public section

open CategoryTheory Opposite TauCeti.CategoryTheory
open scoped TensorProduct

universe u v

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

noncomputable section

variable (k : Type u) [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

/-- **The loop Grassmannian commutes with extension of the base ring.** The restriction of `Gr_G` to
commutative `K`-algebras is the loop Grassmannian of the base change `G_K`. -/
def loopGrassmannianBaseChangeIso :
    ((CommAlgCat.restrictScalars.{u} (algebraMap k K)).op.sheafPushforwardContinuous
        (Type (max (u + 1) v)) (CommAlgCat.fpqcTopology K) (CommAlgCat.fpqcTopology k)).obj
        (loopGrassmannian k H) ≅
      loopGrassmannian K (K ⊗[k] H) :=
  cosetSheaf.restrictIso.{u + 1, max u v} (CommAlgCat.restrictScalars.{u} (algebraMap k K)).op
    (CommAlgCat.fpqcTopology K) (CommAlgCat.fpqcTopology k) (i := positiveLoopToLoopPresheaf k H)
    (i' := positiveLoopToLoopPresheaf K (K ⊗[k] H))
    (Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} K)) (loopGroupBaseChangeIso k K H))
    fun A g ↦ loopGroupBaseChangeIso_hom_app_mem_range_iff k K H A.unop.unop g

/-- The base change isomorphism sends the class of a loop of `G` to the class of the corresponding
loop of `G_K`. -/
@[simp]
theorem loopGrassmannianBaseChangeIso_hom_app_projection_app (A : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ)
    (g : (loopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) A.unop.unop)) :
    dsimp% (loopGrassmannianBaseChangeIso k K H).hom.hom.app A
        ((loopGrassmannianProjection k H).app
          (op (op (CommAlgCat.restrictScalarsObj (algebraMap k K) A.unop.unop))) (ULift.up g)) =
      (loopGrassmannianProjection K (K ⊗[k] H)).app A
        (ULift.up ((loopGroupBaseChangeIso k K H).hom.app A.unop.unop g)) :=
  cosetSheaf.restrictIso_hom_app_π_app.{u + 1, max u v}
    (CommAlgCat.restrictScalars.{u} (algebraMap k K)).op _ _
    (i := positiveLoopToLoopPresheaf k H) (i' := positiveLoopToLoopPresheaf K (K ⊗[k] H)) _ _ A g

/-- The inverse of the base change isomorphism sends the class of a loop of `G_K` to the class of
the corresponding loop of `G`. -/
@[simp]
theorem loopGrassmannianBaseChangeIso_inv_app_projection_app (A : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ)
    (g : (loopGroup K (K ⊗[k] H)).obj A.unop.unop) :
    dsimp% (loopGrassmannianBaseChangeIso k K H).inv.hom.app A
        ((loopGrassmannianProjection K (K ⊗[k] H)).app A (ULift.up g)) =
      (loopGrassmannianProjection k H).app
        (op (op (CommAlgCat.restrictScalarsObj (algebraMap k K) A.unop.unop)))
          (ULift.up ((loopGroupBaseChangeIso k K H).inv.app A.unop.unop g)) :=
  cosetSheaf.restrictIso_inv_app_π_app.{u + 1, max u v}
    (CommAlgCat.restrictScalars.{u} (algebraMap k K)).op _ _
    (i := positiveLoopToLoopPresheaf k H) (i' := positiveLoopToLoopPresheaf K (K ⊗[k] H)) _ _ A g

/-- **The base change isomorphism is equivariant.** It intertwines the action of a loop `x` of `G`
with the action of the corresponding loop of `G_K`. -/
@[simp]
theorem loopGrassmannianBaseChangeIso_hom_app_smul (A : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ)
    (x : (loopGroup k H).obj
      ((CommAlgCat.restrictScalars.{u} (algebraMap k K)).op.op.obj A).unop.unop)
    (z : (loopGrassmannian k H).obj.obj
      ((CommAlgCat.restrictScalars.{u} (algebraMap k K)).op.op.obj A)) :
    dsimp% (loopGrassmannianBaseChangeIso k K H).hom.hom.app A (x • z) =
      HSMul.hSMul (α := (loopGroup K (K ⊗[k] H)).obj A.unop.unop)
        (β := (loopGrassmannian K (K ⊗[k] H)).obj.obj A)
        ((loopGroupBaseChangeIso k K H).hom.app A.unop.unop x)
        ((loopGrassmannianBaseChangeIso k K H).hom.hom.app A z) :=
  cosetSheaf.restrictIso_hom_app_smul.{u + 1, max u v}
    (CommAlgCat.restrictScalars.{u} (algebraMap k K)).op _ _
    (i := positiveLoopToLoopPresheaf k H) (i' := positiveLoopToLoopPresheaf K (K ⊗[k] H)) _ _ A x z

/-- The inverse of the base change isomorphism intertwines the action of a loop `x` of `G_K` with
the action of the corresponding loop of `G`. -/
@[simp]
theorem loopGrassmannianBaseChangeIso_inv_app_smul (A : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ)
    (x : (loopGroup K (K ⊗[k] H)).obj A.unop.unop)
    (z : (loopGrassmannian K (K ⊗[k] H)).obj.obj A) :
    dsimp% (loopGrassmannianBaseChangeIso k K H).inv.hom.app A (x • z) =
      HSMul.hSMul
        (α := (loopGroup k H).obj
          ((CommAlgCat.restrictScalars.{u} (algebraMap k K)).op.op.obj A).unop.unop)
        (β := (loopGrassmannian k H).obj.obj
          ((CommAlgCat.restrictScalars.{u} (algebraMap k K)).op.op.obj A))
        ((loopGroupBaseChangeIso k K H).inv.app A.unop.unop x)
        ((loopGrassmannianBaseChangeIso k K H).inv.hom.app A z) :=
  cosetSheaf.restrictIso_inv_app_smul.{u + 1, max u v}
    (CommAlgCat.restrictScalars.{u} (algebraMap k K)).op _ _
    (i := positiveLoopToLoopPresheaf k H) (i' := positiveLoopToLoopPresheaf K (K ⊗[k] H)) _ _ A x z

/-- The base change isomorphism preserves base points. -/
@[simp]
theorem loopGrassmannianBaseChangeIso_hom_app_basePoint (A : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ) :
    (loopGrassmannianBaseChangeIso k K H).hom.hom.app A
        (loopGrassmannianBasePoint k H
          (op (op (CommAlgCat.restrictScalarsObj (algebraMap k K) A.unop.unop)))) =
      loopGrassmannianBasePoint K (K ⊗[k] H) A := by
  rw [← loopGrassmannianProjection_app_one, ← loopGrassmannianProjection_app_one]
  refine (loopGrassmannianBaseChangeIso_hom_app_projection_app k K H A 1).trans ?_
  exact congrArg (fun g ↦ (loopGrassmannianProjection K (K ⊗[k] H)).app A (ULift.up g))
    (map_one _)

/-- The inverse of the base change isomorphism preserves base points. -/
@[simp]
theorem loopGrassmannianBaseChangeIso_inv_app_basePoint (A : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ) :
    (loopGrassmannianBaseChangeIso k K H).inv.hom.app A
        (loopGrassmannianBasePoint K (K ⊗[k] H) A) =
      loopGrassmannianBasePoint k H
        (op (op (CommAlgCat.restrictScalarsObj (algebraMap k K) A.unop.unop))) := by
  rw [← loopGrassmannianProjection_app_one, ← loopGrassmannianProjection_app_one]
  refine (loopGrassmannianBaseChangeIso_inv_app_projection_app k K H A 1).trans ?_
  exact congrArg (fun g ↦ (loopGrassmannianProjection k H).app
    (op (op (CommAlgCat.restrictScalarsObj (algebraMap k K) A.unop.unop))) (ULift.up g))
    (map_one _)

end

end TauCeti.HopfAlgebra

namespace CommHopfAlgCat.Hom

open TauCeti TauCeti.HopfAlgebra

/-- **The base change isomorphism is natural in the group.** It intertwines the map of loop
Grassmannians induced by a homomorphism of affine groups over `k`, given by `φ : H ⟶ L`, with the
map induced by its base change to `K`. -/
@[reassoc]
theorem map_loopGrassmannianMap_comp_loopGrassmannianBaseChangeIso_hom
    {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
    {H L : CommHopfAlgCat.{v} k} (φ : H ⟶ L) :
    ((CommAlgCat.restrictScalars.{u} (algebraMap k K)).op.sheafPushforwardContinuous
        (Type (max (u + 1) v)) (CommAlgCat.fpqcTopology K) (CommAlgCat.fpqcTopology k)).map
        (loopGrassmannianMap φ) ≫ (loopGrassmannianBaseChangeIso k K H).hom =
      (loopGrassmannianBaseChangeIso k K L).hom ≫
        loopGrassmannianMap (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) φ) := by
  rw [← cancel_epi (loopGrassmannianBaseChangeIso k K L).inv, Iso.inv_hom_id_assoc]
  refine cosetSheaf.hom_ext.{u + 1, max u v} (CommAlgCat.fpqcTopology K)
    (positiveLoopToLoopPresheaf K (K ⊗[k] L)) ?_
  ext A ⟨g⟩
  -- Both maps send the class of `g` to the class of the composite of `g` with `K ⊗ φ`.
  let R := A.unop.unop
  let R' := CommAlgCat.restrictScalarsObj (algebraMap k K) R
  have hg : (loopGroupBaseChangeIso k K L).hom.app R ((loopGroupBaseChangeIso k K L).inv.app R g) =
      g := congrArg (fun α ↦ α.app R g) (loopGroupBaseChangeIso k K L).inv_hom_id
  refine Eq.trans ?_
    (loopGrassmannianMap_app_projection_app (TauCeti.CommHopfAlgCat.baseChangeMap φ) A g).symm
  refine (congrArg _ (congrArg _
    (loopGrassmannianBaseChangeIso_inv_app_projection_app k K L A g))).trans ?_
  refine (congrArg _ (loopGrassmannianMap_app_projection_app φ (op (op R')) _)).trans ?_
  refine (loopGrassmannianBaseChangeIso_hom_app_projection_app k K H A _).trans ?_
  refine congrArg (fun g ↦ (loopGrassmannianProjection K (K ⊗[k] H)).app A (ULift.up g)) ?_
  exact (loopGroupBaseChangeIso_hom_app_loopGroupFunctor_map_app φ R _).trans (congrArg _ hg)

end CommHopfAlgCat.Hom
