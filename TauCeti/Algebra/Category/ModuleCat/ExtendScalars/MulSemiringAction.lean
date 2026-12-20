/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Monoid actions on scalar extensions

A monoid acting on an algebra by algebra endomorphisms acts on scalar extensions
by transforming the coefficient in each pure tensor. The action is semilinear over
the extension and acts coordinatewise on a base-changed basis.
-/

public section

universe u

open CategoryTheory

namespace ModuleCat

open scoped ChangeOfRings TensorProduct

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  (G : Type*) [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]
  (N : ModuleCat.{u} K)

/-- The action on a scalar extension, acting on the coefficient factor. -/
noncomputable def extendScalarsRepEnd (g : G) :
    Module.End K ((ModuleCat.restrictScalars (algebraMap K L)).obj
      ((ModuleCat.extendScalars (algebraMap K L)).obj N)) :=
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  let f : (L ⊗[K] N) →ₗ[K] (L ⊗[K] N) :=
    TensorProduct.map (MulSemiringAction.toAlgHom K L g).toLinearMap LinearMap.id
  { toFun := fun v ↦ e.inv (f (e.hom v))
    map_add' := fun x y ↦ by
      have ha₁ : e.hom (x + y) = e.hom x + e.hom y := map_add e.hom.hom x y
      exact (congrArg (fun z ↦ e.inv (f z)) ha₁).trans <|
        (congrArg e.inv (f.map_add _ _)).trans (map_add e.inv.hom _ _)
    map_smul' := fun c x ↦ by
      rw [RingHom.id_apply]
      have h1 : e.hom (algebraMap K L c • x) = c • e.hom x :=
        (e.hom.hom.map_smul (algebraMap K L c) x).trans (IsScalarTower.algebraMap_smul L c _)
      have h2 (z : L ⊗[K] N) : e.inv (c • z) = algebraMap K L c • e.inv z :=
        (congrArg e.inv (IsScalarTower.algebraMap_smul L c z).symm).trans
          (e.inv.hom.map_smul (algebraMap K L c) z)
      exact (congrArg (fun z ↦ e.inv (f z)) h1).trans <|
        (congrArg e.inv (f.map_smul c _)).trans (h2 _) }

theorem extendScalarsRepEnd_apply (g : G)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj N) :
    extendScalarsRepEnd (L := L) G N g v =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv
        (TensorProduct.map (MulSemiringAction.toAlgHom K L g).toLinearMap LinearMap.id
          ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).hom v)) :=
  (rfl)

@[simp] theorem extendScalarsRepEnd_inv_tmul (g : G) (a : L) (m : N) :
    extendScalarsRepEnd (L := L) G N g
        ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv (a ⊗ₜ[K] m)) =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv ((g • a) ⊗ₜ[K] m) := by
  rw [extendScalarsRepEnd_apply, ModuleCat.hom_inv_apply, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply,
    MulSemiringAction.toAlgHom_apply, LinearMap.id_apply]

/-- Prove a predicate on a scalar extension by addition and pure tensors. -/
@[elab_as_elim] theorem extendScalars_induction
    {motive : (ModuleCat.extendScalars (algebraMap K L)).obj N → Prop}
    (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (htmul : ∀ (a : L) (m : N),
      motive ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv (a ⊗ₜ[K] m)))
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj N) : motive v := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  have ht : ∀ x : L ⊗[K] N, motive (e.inv x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a m => exact htmul a m
    | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  have hback : e.inv (e.hom v) = v := ModuleCat.inv_hom_apply e v
  exact hback ▸ ht (e.hom v)

theorem extendScalarsRepEnd_map_smul (g : G) (a : L)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj N) :
    extendScalarsRepEnd (L := L) G N g (a • v) =
      (g • a) • extendScalarsRepEnd (L := L) G N g v :=
  extendScalars_induction N
    (motive := fun w ↦ extendScalarsRepEnd (L := L) G N g (a • w) =
      (g • a) • extendScalarsRepEnd (L := L) G N g w)
    (fun x y hx hy ↦ by
      erw [smul_add, map_add, hx, hy, map_add, smul_add])
    (fun b m ↦ by
      have hsm (c d : L) :
          c • (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv (d ⊗ₜ[K] m) =
            (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv
              ((c * d) ⊗ₜ[K] m) := by
        rw [← (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv.hom.map_smul,
          TensorProduct.smul_tmul', smul_eq_mul]
      -- Expose the induction motive at a pure tensor before rewriting the scalar action.
      change extendScalarsRepEnd (L := L) G N g
          (a • (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv (b ⊗ₜ[K] m)) =
        (g • a) • extendScalarsRepEnd (L := L) G N g
          ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv (b ⊗ₜ[K] m))
      rw [hsm a b, extendScalarsRepEnd_inv_tmul, extendScalarsRepEnd_inv_tmul]
      exact (congrArg (fun z ↦
        (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv (z ⊗ₜ[K] m))
        (smul_mul' g a b)).trans (hsm (g • a) (g • b)).symm) v

@[simp] theorem extendScalarsRepEnd_one :
    extendScalarsRepEnd (L := L) G N 1 = 1 := by
  apply LinearMap.ext
  intro v
  rw [one_apply_eq_self]
  induction v using extendScalars_induction N with
  | hadd x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  | htmul a m => rw [extendScalarsRepEnd_inv_tmul, one_smul]

theorem extendScalarsRepEnd_mul (g₁ g₂ : G) :
    extendScalarsRepEnd (L := L) G N (g₁ * g₂) =
      extendScalarsRepEnd (L := L) G N g₁ * extendScalarsRepEnd (L := L) G N g₂ := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp]
  induction v using extendScalars_induction N with
  | hadd x y hx hy =>
    erw [map_add, hx, hy, map_add, map_add]
  | htmul a m => rw [extendScalarsRepEnd_inv_tmul, extendScalarsRepEnd_inv_tmul,
      extendScalarsRepEnd_inv_tmul, mul_smul]

@[simp] theorem extendScalarsRepEnd_tmul (g : G) (a : L) (m : N) :
    extendScalarsRepEnd (L := L) G N g (a ⊗ₜ[K,algebraMap K L] m) =
      (g • a) ⊗ₜ[K,algebraMap K L] m := by
  have h1 : (a ⊗ₜ[K,algebraMap K L] m :
      ((ModuleCat.extendScalars (algebraMap K L)).obj N)) =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv (a ⊗ₜ[K] m) :=
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul N a m).symm
  have h2 : ((g • a) ⊗ₜ[K,algebraMap K L] m :
      ((ModuleCat.extendScalars (algebraMap K L)).obj N)) =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N).inv
        ((g • a) ⊗ₜ[K] m) :=
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul N (g • a) m).symm
  exact (congrArg (extendScalarsRepEnd (L := L) G N g) h1).trans <|
    (extendScalarsRepEnd_inv_tmul G N g a m).trans h2.symm

/-- Scalar extension acts on each coordinate of the base-changed basis. -/
theorem extendScalarsRepEnd_baseChange_repr {ι : Type*} (b : Module.Basis ι K N)
    (g : G) (x : L ⊗[K] N) (i : ι) :
    let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
    (b.baseChange L).repr
        (e.hom (extendScalarsRepEnd (L := L) G N g (e.inv x))) i =
      g • ((b.baseChange L).repr x i) := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) N
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    dsimp only
    have hstep : extendScalarsRepEnd (L := L) G N g (e.inv (a ⊗ₜ[K] m)) =
        e.inv ((g • a) ⊗ₜ[K] m) :=
      extendScalarsRepEnd_inv_tmul G N g a m
    rw [hstep, ModuleCat.hom_inv_apply,
      Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
    exact (smul_comm g (b.repr m i) a).symm
  | add x y hx hy =>
    dsimp only
    have hstep : e.hom (extendScalarsRepEnd (L := L) G N g (e.inv (x + y))) =
        e.hom (extendScalarsRepEnd (L := L) G N g (e.inv x)) +
          e.hom (extendScalarsRepEnd (L := L) G N g (e.inv y)) := by
      have hi : e.inv (x + y) = e.inv x + e.inv y := e.inv.hom.map_add x y
      have hr := map_add (extendScalarsRepEnd (L := L) G N g)
      exact (congrArg (fun z ↦ e.hom (extendScalarsRepEnd (L := L) G N g z)) hi).trans <|
        (congrArg e.hom (hr _ _)).trans (e.hom.hom.map_add _ _)
    exact (congrArg (fun z ↦ (b.baseChange L).repr z i) hstep).trans <| by
      rw [map_add, add_apply, map_add, add_apply, smul_add, hx, hy]

end ModuleCat
