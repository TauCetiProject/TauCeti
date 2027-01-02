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

Let `f : G ⟶ H` be a homomorphism of group schemes over `S` and `i : K ⟶ G` a homomorphism which is
killed by `f`. Then `K` after base change to `H` acts on `G` over `H` by left multiplication
(`TauCeti.GroupScheme.translationAction`).

If `i` is a scheme-theoretic kernel of `f`, that is, the fibre of `f` over the unit section, then
the action is simply transitive on each fibre on all test schemes. If moreover `f` is flat,
surjective and locally of finite presentation, then `G ⟶ H` is an fppf torsor under this action
(`TauCeti.GroupScheme.isTorsor_kernel`). The kernel retains its scheme structure, including when it
is nonreduced. For the categorical kernel `kernel f` of a morphism `f` of `Grp (Over S)`, the fibre
square is `TauCeti.GroupScheme.isPullback_kernel_hom`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

open scoped MonObj

universe u

namespace TauCeti.GroupScheme

noncomputable section

variable {S : Scheme.{u}} {K G H : Over S} [GrpObj K]

section Action

variable [MonObj G] [MonObj H]

/-- A group scheme `K` acts on `G` over `S` by left multiplication through a homomorphism
`i : K ⟶ G`. -/
@[instance_reducible]
private def baseAction (i : K ⟶ G) [IsMonHom i] : ModObj K G :=
  (Mod.comapRegular i).mod

private theorem baseAction_smul (i : K ⟶ G) [IsMonHom i] :
    letI := baseAction i
    γ[K,G] = (fst _ _ ≫ i) * snd _ _ :=
  (Mod.comapRegular_smul _).trans <| by
    rw [Hom.mul_def, ← lift_whiskerRight, lift_fst_snd, Category.id_comp]

variable (f : G ⟶ H) [IsMonHom f] {i : K ⟶ G} [IsMonHom i] (h : i ≫ f = 1)

include h in
/-- Left multiplication by points killed by `f` does not change the image under `f`. -/
private theorem baseAction_smul_comp :
    letI := baseAction i
    γ[K,G] ≫ f = snd K G ≫ f := by
  rw [baseAction_smul, MonObj.mul_comp, Category.assoc, h, MonObj.comp_one, one_mul]

/-- Let `f : G ⟶ H` be a homomorphism and `i : K ⟶ G` a homomorphism killed by `f`, for instance the
kernel of `f`. Then `K`, pulled back to `H`, acts on `G` over `H` by left multiplication. -/
@[instance_reducible]
def translationAction : ModObj ((Over.pullback H.hom).mapGrp.obj (.mk K)).X (Over.mk f.left) :=
  letI := baseAction i
  Over.modObjMkLeft f (baseAction_smul_comp f h)

/-- On test points the translation action takes `(m, x)` to `m * x`, with the point `m` of `K`
viewed in `G` over the original base. -/
@[simp]
theorem translationAction_smul_left {T : Over H.left}
    (m : T ⟶ ((Over.pullback H.hom).mapGrp.obj (.mk K)).X) (x : T ⟶ Over.mk f.left) :
    let := translationAction f h
    (m • x).left =
      ((baseChangePointMulEquiv H.hom (.mk K) T m ≫ i) *
        ((Over.map H.hom).map x ≫ (Over.mapMkIso f.left (Over.w f)).hom)).left := by
  let := baseAction i
  refine (Over.modObjMkLeft_smul_left f (baseAction_smul_comp f h) m x).trans ?_
  rw [Hom.smul_def, baseAction_smul, MonObj.comp_mul, lift_fst_assoc, lift_snd,
    baseChangePointMulEquiv_apply]

end Action

variable [GrpObj G] [MonObj H] (f : G ⟶ H) [IsMonHom f] {i : K ⟶ G} [IsMonHom i]
  (h : IsPullback i (toUnit K) f η[H])

/-- If `i : K ⟶ G` is the kernel of `f`, the map `(m, x) ↦ (m • x, x)` of the translation action,
from the product of the base-changed kernel and the source to the fibre square of `f`, is an
isomorphism. -/
theorem isIso_leftSMul_translationAction :
    let := translationAction f (h.w.trans Hom.one_def.symm)
    IsIso (ModObj.leftSMul ((Over.pullback H.hom).mapGrp.obj (.mk K)).X (Over.mk f.left)) := by
  let := baseAction i
  refine (Over.isIso_leftSMul_modObjMkLeft_iff f _).2 ?_
  rw [baseAction_smul]
  exact TauCeti.isPullback_mul_of_isPullback_one f _ h

/-- A flat surjective homomorphism locally of finite presentation is an fppf torsor over
its target under its base-changed scheme-theoretic kernel. -/
theorem isTorsor_kernel [Flat f.left] [Surjective f.left] [LocallyOfFinitePresentation f.left] :
    let := translationAction f (h.w.trans Hom.one_def.symm)
    (Scheme.fppfTopology.over H.left).IsTorsor
      ((Over.pullback H.hom).mapGrp.obj (.mk K)) (Over.mk f.left) := by
  let := translationAction f (h.w.trans Hom.one_def.symm)
  have : Flat (Over.mk f.left).hom := ‹Flat f.left›
  have : Surjective (Over.mk f.left).hom := ‹Surjective f.left›
  have : LocallyOfFinitePresentation (Over.mk f.left).hom := ‹LocallyOfFinitePresentation f.left›
  exact isTorsor_of_isIso_leftSMul (isIso_leftSMul_translationAction f h)

end

end TauCeti.GroupScheme
