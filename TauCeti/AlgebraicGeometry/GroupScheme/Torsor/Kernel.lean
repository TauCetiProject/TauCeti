/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# The kernel action of a group-scheme homomorphism

For a group-scheme homomorphism `f : G ⟶ H` over `S`, its kernel after base change to `H`
acts on `G` over `H` by left multiplication. The action is simply transitive on each fibre
on all test schemes. If `f` is flat, surjective and locally of finite presentation, then
`G ⟶ H` is an fppf torsor under this action. The kernel retains its scheme structure,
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

open TauCeti.GroupScheme

noncomputable section

variable {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)

private abbrev sourcePoint {T : Over H.X.left} (x : T ⟶ Over.mk f.hom.hom.left) :
    (Over.map H.X.hom).obj T ⟶ G.X :=
  (Over.map H.X.hom).map x ≫ (Over.mapMkIso f.hom.hom.left (Over.w f.hom.hom)).hom

@[local simp]
private theorem sourcePoint_left {T : Over H.X.left} (x : T ⟶ Over.mk f.hom.hom.left) :
    (sourcePoint f x).left = x.left := by
  simp [sourcePoint]

@[local simp]
private theorem sourcePoint_comp {T U : Over H.X.left} (t : U ⟶ T)
    (x : T ⟶ Over.mk f.hom.hom.left) :
    sourcePoint f (t ≫ x) = (Over.map H.X.hom).map t ≫ sourcePoint f x := by
  simp only [sourcePoint, Functor.map_comp, Category.assoc]

private theorem sourcePoint_injective (T : Over H.X.left) :
    Function.Injective (sourcePoint f (T := T)) := by
  intro x y h
  apply Over.OverMorphism.ext
  simpa only [sourcePoint_left] using congrArg Over.Hom.left h

@[local simp]
private theorem sourcePoint_comp_hom {T : Over H.X.left} (x : T ⟶ Over.mk f.hom.hom.left) :
    sourcePoint f x ≫ f.hom.hom = Over.homMk T.hom rfl := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, sourcePoint_left]
  simpa only [Over.homMk_left, Over.mk_hom] using Over.w x

private def kernelPointMonoidHom (T : Over H.X.left) :
    (T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X) →*
      ((Over.map H.X.hom).obj T ⟶ G.X) :=
  (IsMonHom.monoidHom (kernel.ι f).hom.hom _).comp
    (baseChangePointMulEquiv H.X.hom (kernel f) T).toMonoidHom

private theorem kernelPointMonoidHom_apply {T : Over H.X.left}
    (m : T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X) :
    kernelPointMonoidHom f T m =
      baseChangePointMulEquiv H.X.hom (kernel f) T m ≫ (kernel.ι f).hom.hom :=
  (rfl)

@[local simp]
private theorem kernelPointMonoidHom_comp {T U : Over H.X.left} (t : U ⟶ T)
    (m : T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X) :
    kernelPointMonoidHom f U (t ≫ m) =
      (Over.map H.X.hom).map t ≫ kernelPointMonoidHom f T m := by
  simp only [kernelPointMonoidHom_apply, baseChangePointMulEquiv_naturality_left, Category.assoc]

@[local simp]
private theorem kernelPointMonoidHom_comp_hom {T : Over H.X.left}
    (m : T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X) :
    kernelPointMonoidHom f T m ≫ f.hom.hom = 1 := by
  simp [kernelPointMonoidHom_apply]

/-- The kernel point `m` moves a point `x` of the source over the target to `m * x`. -/
private def kernelSMul {T : Over H.X.left}
    (m : T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X)
    (x : T ⟶ Over.mk f.hom.hom.left) : T ⟶ Over.mk f.hom.hom.left :=
  Over.homMk (kernelPointMonoidHom f T m * sourcePoint f x).left (by
    have h : (kernelPointMonoidHom f T m * sourcePoint f x) ≫ f.hom.hom =
        Over.homMk T.hom rfl := by
      simp only [MonObj.mul_comp, kernelPointMonoidHom_comp_hom, sourcePoint_comp_hom, one_mul]
    exact congrArg Over.Hom.left h)

private theorem sourcePoint_kernelSMul {T : Over H.X.left}
    (m : T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X)
    (x : T ⟶ Over.mk f.hom.hom.left) :
    sourcePoint f (kernelSMul f m x) = kernelPointMonoidHom f T m * sourcePoint f x :=
  Over.OverMorphism.ext (by rw [sourcePoint_left]; exact Over.homMk_left _ _)

@[instance_reducible]
private def kernelMulAction (T : Over H.X.left) :
    MulAction (T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X)
      ((yoneda.obj (Over.mk f.hom.hom.left)).obj (Opposite.op T)) :=
  letI := MulAction.compHom ((Over.map H.X.hom).obj T ⟶ G.X) (kernelPointMonoidHom f T)
  letI : SMul (T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X)
      (T ⟶ Over.mk f.hom.hom.left) := ⟨kernelSMul f⟩
  (sourcePoint_injective f T).mulAction (sourcePoint f) (sourcePoint_kernelSMul f)

attribute [local instance] kernelMulAction

/-- The scalar multiplication of `kernelMulAction` is `kernelSMul` by construction, so this is
`sourcePoint_kernelSMul`. -/
private theorem sourcePoint_kernel_smul {T : Over H.X.left}
    (m : T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X)
    (x : (yoneda.obj (Over.mk f.hom.hom.left)).obj (Opposite.op T)) :
    sourcePoint f (m • x) = kernelPointMonoidHom f T m * sourcePoint f x :=
  sourcePoint_kernelSMul f m x

private theorem kernelMulAction_natural {T U : Over H.X.left} (t : U ⟶ T)
    (m : T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X)
    (x : (yoneda.obj (Over.mk f.hom.hom.left)).obj (Opposite.op T)) :
    (yoneda.obj (Over.mk f.hom.hom.left)).map t.op (m • x) =
      (t ≫ m) • (yoneda.obj (Over.mk f.hom.hom.left)).map t.op x := by
  apply sourcePoint_injective f U
  rw [sourcePoint_kernel_smul]
  have h := sourcePoint_comp f t (m • x)
  rw [sourcePoint_kernel_smul, MonObj.comp_mul, ← kernelPointMonoidHom_comp,
    ← sourcePoint_comp] at h
  exact h

/-- The kernel of `f`, pulled back to the target, acts on the source over the target by
left multiplication. -/
@[instance_reducible]
def kernelAction :
    ModObj ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X (Over.mk f.hom.hom.left) :=
  TauCeti.ModObj.ofRepresentableBy _ (fun _ _ t m x ↦ kernelMulAction_natural f t m x)
    (Functor.RepresentableBy.yoneda _)

private theorem sourcePoint_kernelAction_smul {T : Over H.X.left}
    (m : T ⟶ ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X)
    (x : T ⟶ Over.mk f.hom.hom.left) :
    let := kernelAction f
    sourcePoint f (m • x) = kernelPointMonoidHom f T m * sourcePoint f x := by
  let := kernelAction f
  have h := TauCeti.ModObj.homEquiv_smul_ofRepresentableBy
    (fun _ _ t m x ↦ kernelMulAction_natural f t m x) (Functor.RepresentableBy.yoneda _) m x
  simp only [Functor.RepresentableBy.coyoneda_homEquiv, Equiv.refl_apply] at h
  exact (congrArg (sourcePoint f) h).trans (sourcePoint_kernel_smul f m x)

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
  simpa only [sourcePoint_left, kernelPointMonoidHom_apply, sourcePoint] using
    congrArg Over.Hom.left (sourcePoint_kernelAction_smul f m x)

/-- For the kernel action, the map `(m, x) ↦ (m • x, x)` from the product of the
base-changed kernel and the source to the fibre square of `f` is an isomorphism. -/
theorem isIso_leftSMul_kernelAction :
    let := kernelAction f
    IsIso (ModObj.leftSMul ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X
      (Over.mk f.hom.hom.left)) := by
  let := kernelAction f
  -- On test schemes over the target, apply `TauCeti.isPullback_mul_of_isPullback_one`
  -- to the kernel square over the base.
  rw [ModObj.isIso_leftSMul_iff]
  intro T x y
  let i := (kernel.ι f).hom.hom
  let e := baseChangePointMulEquiv H.X.hom (kernel f) T
  have h := TauCeti.isPullback_mul_of_isPullback_one f.hom.hom i (isPullback_kernel_hom f)
  have hxy : sourcePoint f y ≫ f.hom.hom = sourcePoint f x ≫ f.hom.hom := by
    simp only [sourcePoint_comp_hom]
  let p := h.lift (sourcePoint f y) (sourcePoint f x) hxy
  let m := e.symm (p ≫ fst (kernel f).X G.X)
  have hp : p ≫ snd (kernel f).X G.X = sourcePoint f x := h.lift_snd ..
  have hm : e m = p ≫ fst (kernel f).X G.X := e.apply_symm_apply _
  refine ⟨m, sourcePoint_injective f T ?_, fun n hn ↦ e.injective ?_⟩
  · rw [sourcePoint_kernelAction_smul, kernelPointMonoidHom_apply, hm]
    have hp' : p ≫ ((fst (kernel f).X G.X ≫ i) * snd (kernel f).X G.X) =
        sourcePoint f y := h.lift_fst ..
    simpa only [MonObj.comp_mul, Category.assoc, hp] using hp'
  · have hn' := congrArg (sourcePoint f) hn
    rw [sourcePoint_kernelAction_smul, kernelPointMonoidHom_apply] at hn'
    have hnp : lift (e n) (sourcePoint f x) = p := by
      apply h.hom_ext
      · rw [h.lift_fst]
        simpa only [MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd] using hn'
      · rw [h.lift_snd, lift_snd]
    simpa only [hm, lift_fst] using congrArg (· ≫ fst (kernel f).X G.X) hnp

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

end

end CategoryTheory.Grp
