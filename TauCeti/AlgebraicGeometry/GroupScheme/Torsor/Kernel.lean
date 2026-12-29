/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.InvariantAction
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import TauCeti.CategoryTheory.Monoidal.Mod.Algebra

/-!
# The kernel action of a group-scheme homomorphism

For a group-scheme homomorphism `f : G ⟶ H` over `S`, its kernel after base change to `H`
acts on `G` over `H` by left multiplication. The action is simply transitive on each fibre
on all test schemes. If `f` is flat, surjective and locally of finite presentation, then
`G ⟶ H` is an fppf torsor under this action, and if `f` is an fpqc cover, it is an fpqc torsor.
The kernel retains its scheme structure,
including when it is nonreduced.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

open scoped MonObj

universe u

namespace CategoryTheory.Grp

open TauCeti.GroupScheme TauCeti.AlgebraicGeometry

noncomputable section

variable {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)

/-- The kernel of `f` acts on `G` over `S` by left multiplication. -/
@[instance_reducible]
private def kernelBaseAction : ModObj (kernel f).X G.X :=
  (Mod.comapRegular (kernel.ι f).hom.hom).mod

private theorem kernelBaseAction_smul :
    letI := kernelBaseAction f
    γ[(kernel f).X,G.X] = (fst _ _ ≫ (kernel.ι f).hom.hom) * snd _ _ :=
  (Mod.comapRegular_smul _).trans <| by
    rw [Hom.mul_def, ← lift_whiskerRight, lift_fst_snd, Category.id_comp]

/-- The kernel pair of `f` is the product of the kernel with the source. -/
private theorem isPullback_kernelBaseAction :
    letI := kernelBaseAction f
    IsPullback γ[(kernel f).X,G.X] (snd _ _) f.hom.hom f.hom.hom := by
  rw [kernelBaseAction_smul]
  exact TauCeti.isPullback_mul_of_isPullback_one f.hom.hom _ (isPullback_kernel_hom f)

/-- The kernel of `f`, pulled back to the target, acts on the source over the target by
left multiplication. -/
@[instance_reducible]
def kernelAction :
    ModObj ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X (Over.mk f.hom.hom.left) :=
  letI := kernelBaseAction f
  Over.modObjMkLeft f.hom.hom (isPullback_kernelBaseAction f).w

/-- On test points the kernel action takes `(m, x)` to `m * x`, with the kernel point
viewed in the source group over the original base. -/
@[simp]
theorem kernelAction_smul_left {T : Over H.X.left}
    (m : T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X)
    (x : T ⟶ Over.mk f.hom.hom.left) :
    let := kernelAction f
    (m • x).left =
      ((baseChangePointMulEquiv H.X.hom (kernel f) T m ≫ (kernel.ι f).hom.hom) *
        ((Over.map H.X.hom).map x ≫
          (Over.mapMkIso f.hom.hom.left (Over.w f.hom.hom)).hom)).left := by
  let := kernelBaseAction f
  refine (Over.modObjMkLeft_smul_left f.hom.hom (isPullback_kernelBaseAction f).w m x).trans ?_
  rw [Hom.smul_def, kernelBaseAction_smul, MonObj.comp_mul, lift_fst_assoc, lift_snd,
    baseChangePointMulEquiv_apply]

/-- For the kernel action, the map `(m, x) ↦ (m • x, x)` from the product of the
base-changed kernel and the source to the fibre square of `f` is an isomorphism. -/
theorem isIso_leftSMul_kernelAction :
    let := kernelAction f
    IsIso (ModObj.leftSMul ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X
      (Over.mk f.hom.hom.left)) :=
  letI := kernelBaseAction f
  (Over.isIso_leftSMul_modObjMkLeft_iff f.hom.hom _).2 (isPullback_kernelBaseAction f)

/-- A flat surjective homomorphism locally of finite presentation is an fppf torsor over
its target under its base-changed scheme-theoretic kernel. -/
theorem isTorsor_kernel [Flat f.hom.hom.left] [Surjective f.hom.hom.left]
    [LocallyOfFinitePresentation f.hom.hom.left] :
    let := kernelAction f
    (Scheme.fppfTopology.over H.X.left).IsTorsor
      ((Over.pullback H.X.hom).mapGrp.obj (kernel f)) (Over.mk f.hom.hom.left) := by
  let := kernelAction f
  have : Flat (Over.mk f.hom.hom.left).hom := inferInstanceAs (Flat f.hom.hom.left)
  have : Surjective (Over.mk f.hom.hom.left).hom := inferInstanceAs (Surjective f.hom.hom.left)
  have : LocallyOfFinitePresentation (Over.mk f.hom.hom.left).hom :=
    inferInstanceAs (LocallyOfFinitePresentation f.hom.hom.left)
  exact isTorsor_of_isIso_leftSMul (isIso_leftSMul_kernelAction f)

/-- A homomorphism which is an fpqc cover is an fpqc torsor over its target under its base-changed
scheme-theoretic kernel. -/
theorem isTorsor_fpqcTopology_kernel [IsFpqcCover f.hom.hom.left] :
    let := kernelAction f
    (Scheme.fpqcTopology.over H.X.left).IsTorsor
      ((Over.pullback H.X.hom).mapGrp.obj (kernel f)) (Over.mk f.hom.hom.left) := by
  let := kernelAction f
  have : IsFpqcCover (Over.mk f.hom.hom.left).hom := inferInstanceAs (IsFpqcCover f.hom.hom.left)
  exact isTorsor_fpqcTopology_of_isIso_leftSMul (isIso_leftSMul_kernelAction f)

end

end CategoryTheory.Grp
