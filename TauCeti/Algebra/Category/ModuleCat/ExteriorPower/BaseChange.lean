/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.BaseChange

/-!
# Extension of scalars, exterior powers, and determinant lines

Exterior powers commute with extension of scalars along an arbitrary map of commutative rings.
This file packages Mathlib's `exteriorPower.baseChangeEquiv` as a natural isomorphism of module
functors. Its forward map sends a scalar tensored with a wedge to the scalar multiple of the
wedge of the base-changed vectors. This is the module calculation for pullback of exterior
powers of quasicoherent sheaves on affine schemes.

For finite projective modules, `projectiveDeterminant` also commutes with arbitrary extension
of scalars, compatibly with `projectiveDeterminantOfExteriorPower` and
`projectiveDeterminantComponent`. Neither flatness nor constant rank is required.

## References

* The Stacks Project, Lemma 10.13.6 (Tag 0C6F).
-/

public section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace TauCeti

universe u₁ u₂ v

noncomputable section

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] (f : R →+* S)

/-- Exterior powers commute with extension of scalars, without a flatness or finiteness
assumption. -/
def extendScalarsExteriorPowerIso (n : ℕ) (M : ModuleCat.{max u₁ v} R) :
    (ModuleCat.extendScalars f).obj (M.exteriorPower n) ≅
      ((ModuleCat.extendScalars f).obj M).exteriorPower n := by
  let _ := f.toAlgebra
  exact (_root_.exteriorPower.baseChangeEquiv R M S n).toModuleIso

/-- The forward comparison on a pure tensor with a decomposable wedge. -/
@[simp]
theorem extendScalarsExteriorPowerIso_hom_tmul_mk (n : ℕ) (M : ModuleCat.{max u₁ v} R)
    (s : S) (m : Fin n → M) :
    (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n M).hom (s ⊗ₜ[R,f] ModuleCat.exteriorPower.mk m) =
      s • ModuleCat.exteriorPower.mk
        (M := (ModuleCat.extendScalars f).obj M) (fun i ↦ (1 : S) ⊗ₜ[R,f] m i) := by
  let _ := f.toAlgebra
  -- Identify the category's pure tensors with the tensors for `f.toAlgebra` before
  -- applying the underlying linear-equivalence formula.
  change _root_.exteriorPower.baseChangeEquiv R M S n
    (s ⊗ₜ[R] _root_.exteriorPower.ιMulti R n m) = _
  exact _root_.exteriorPower.baseChangeEquiv_tmul_ιMulti s m

/-- The canonical semilinear map from an exterior power to its scalar extension. -/
def exteriorPowerBaseChange (n : ℕ) (M : ModuleCat.{max u₁ u₂ v} R) :
    M.exteriorPower n →ₛₗ[f] ((ModuleCat.extendScalars f).obj M).exteriorPower n :=
  ModuleCat.extendScalarsHomEquivSemilinearMap.{u₁, u₂, max u₁ v} f _ _
    (extendScalarsExteriorPowerIso.{u₁, u₂, max u₂ v} f n M).hom

/-- Evaluation of the semilinear comparison on an exterior vector. -/
theorem exteriorPowerBaseChange_apply (n : ℕ) (M : ModuleCat.{max u₁ u₂ v} R)
    (x : M.exteriorPower n) :
    exteriorPowerBaseChange.{u₁, u₂, v} f n M x =
      (extendScalarsExteriorPowerIso.{u₁, u₂, max u₂ v} f n M).hom ((1 : S) ⊗ₜ[R,f] x) :=
  ModuleCat.extendScalarsHomEquivSemilinearMap_apply f _ x

/-- Scalar extension sends each factor of a decomposable wedge to its pure tensor. -/
@[simp] theorem exteriorPowerBaseChange_mk (n : ℕ) (M : ModuleCat.{max u₁ u₂ v} R)
    (m : Fin n → M) :
    exteriorPowerBaseChange.{u₁, u₂, v} f n M (ModuleCat.exteriorPower.mk m) =
      ModuleCat.exteriorPower.mk (M := (ModuleCat.extendScalars f).obj M)
        (fun i ↦ (1 : S) ⊗ₜ[R,f] m i) := by
  rw [exteriorPowerBaseChange, ModuleCat.extendScalarsHomEquivSemilinearMap_apply,
    extendScalarsExteriorPowerIso_hom_tmul_mk, one_smul]

/-- The inverse comparison on a wedge of pure tensors. -/
@[simp]
theorem extendScalarsExteriorPowerIso_inv_mk_tmul (n : ℕ) (M : ModuleCat.{max u₁ v} R)
    (s : Fin n → S) (m : Fin n → M) :
    (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n M).inv
        (ModuleCat.exteriorPower.mk
          (M := (ModuleCat.extendScalars f).obj M) (fun i ↦ s i ⊗ₜ[R,f] m i)) =
      (∏ i, s i) ⊗ₜ[R,f] ModuleCat.exteriorPower.mk m := by
  let _ := f.toAlgebra
  -- Unwrap the categorical isomorphism to use the underlying wedge formula.
  change (_root_.exteriorPower.baseChangeEquiv R M S n).symm
    (_root_.exteriorPower.ιMulti S n (fun i ↦ s i ⊗ₜ[R] m i)) = _
  exact _root_.exteriorPower.baseChangeEquiv_symm_ιMulti_tmul s m

/-- The scalar-extension comparison is natural in the module. -/
@[reassoc]
theorem extendScalarsExteriorPowerIso_hom_naturality (n : ℕ)
    {M N : ModuleCat.{max u₁ v} R} (g : M ⟶ N) :
    (ModuleCat.extendScalars f).map (ModuleCat.exteriorPower.map g n) ≫
        (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n N).hom =
      (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n M).hom ≫
        ModuleCat.exteriorPower.map ((ModuleCat.extendScalars f).map g) n := by
  let _ := f.toAlgebra
  apply (Iso.comp_inv_eq (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n N).symm).2
  rw [Category.assoc]
  apply (Iso.eq_inv_comp (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n M).symm).2
  apply ModuleCat.exteriorPower.hom_ext
  ext m
  simp only [ModuleCat.AlternatingMap.postcomp_apply, ModuleCat.comp_apply,
    ModuleCat.exteriorPower.map_mk]
  -- Compute the exterior-power maps on wedges before applying linear naturality.
  -- `erw` identifies the categorical tensor object with the underlying tensor product.
  have h := (exteriorPower.baseChangeEquiv_symm_map S n g.hom
    (_root_.exteriorPower.ιMulti S n m)).symm
  erw [_root_.exteriorPower.map_apply_ιMulti] at h
  exact h

/-- The natural scalar-extension comparison for the `n`-th exterior power. -/
def extendScalarsExteriorPowerNatIso (n : ℕ) :
    ModuleCat.exteriorPower.functor.{max u₁ v} R n ⋙
        ModuleCat.extendScalars.{u₁, u₂, max u₁ v} f ≅
      ModuleCat.extendScalars.{u₁, u₂, max u₁ v} f ⋙
        ModuleCat.exteriorPower.functor.{max u₁ u₂ v} S n :=
  NatIso.ofComponents (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n)
    (fun g ↦ extendScalarsExteriorPowerIso_hom_naturality.{u₁, u₂, v} f n g)

/-- The forward components of the natural scalar-extension comparison. -/
@[simp]
theorem extendScalarsExteriorPowerNatIso_hom_app (n : ℕ) (M : ModuleCat.{max u₁ v} R) :
    (extendScalarsExteriorPowerNatIso.{u₁, u₂, v} f n).hom.app M =
      (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n M).hom :=
  (rfl)

/-- The inverse components of the natural scalar-extension comparison. -/
@[simp]
theorem extendScalarsExteriorPowerNatIso_inv_app (n : ℕ) (M : ModuleCat.{max u₁ v} R) :
    (extendScalarsExteriorPowerNatIso.{u₁, u₂, v} f n).inv.app M =
      (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n M).inv :=
  (rfl)

/-- Determinant lines of finite projective modules commute with extension of scalars along any
ring homomorphism `f : R →+* S`, without flatness or constant rank. -/
def extendScalarsProjectiveDeterminantIso (M : ModuleCat.{max u₁ v} R)
    [Module.Finite R M] [Module.Projective R M] :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R (projectiveDeterminant R M)) ≅
      ModuleCat.of S (projectiveDeterminant S ((ModuleCat.extendScalars f).obj M)) := by
  let _ := f.toAlgebra
  exact (projectiveDeterminantBaseChangeEquiv R M S).toModuleIso

/-- On a pure tensor, `extendScalarsProjectiveDeterminantIso` acts by
`ExteriorAlgebra.baseChangeEquiv` inside the exterior algebra. -/
@[simp]
theorem coe_extendScalarsProjectiveDeterminantIso_hom_tmul (M : ModuleCat.{max u₁ v} R)
    [Module.Finite R M] [Module.Projective R M] (s : S) (x : projectiveDeterminant R M) :
    letI := f.toAlgebra
    ((extendScalarsProjectiveDeterminantIso.{u₁, u₂, v} f M).hom
        (s ⊗ₜ[R, f] x) : ExteriorAlgebra S ((ModuleCat.extendScalars f).obj M)) =
      ExteriorAlgebra.baseChangeEquiv R M S (s ⊗ₜ[R] (x : ExteriorAlgebra R M)) := by
  let _ := f.toAlgebra
  exact coe_projectiveDeterminantBaseChangeEquiv_tmul S s x

/-- `extendScalarsProjectiveDeterminantIso` is natural in morphisms between finite projective
modules of equal local rank. -/
@[reassoc]
theorem extendScalarsProjectiveDeterminantIso_hom_naturality
    {M N : ModuleCat.{max u₁ v} R} [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (g : M ⟶ N)
    (h : Module.rankAtStalk (R := R) M = Module.rankAtStalk N) :
    letI := f.toAlgebra
    (ModuleCat.extendScalars f).map (ModuleCat.ofHom (g.hom.projectiveDeterminantMap h)) ≫
        (extendScalarsProjectiveDeterminantIso.{u₁, u₂, v} f N).hom =
      (extendScalarsProjectiveDeterminantIso.{u₁, u₂, v} f M).hom ≫
        ModuleCat.ofHom (((ModuleCat.extendScalars f).map g).hom.projectiveDeterminantMap
          (Module.rankAtStalk_extendScalars_obj_eq f M N h)) := by
  let _ := f.toAlgebra
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  have h1 := LinearMap.projectiveDeterminantMap_baseChange S g.hom h (1 ⊗ₜ[R] x)
  exact (congrArg (extendScalarsProjectiveDeterminantIso.{u₁, u₂, v} f N).hom
    (ModuleCat.ExtendScalars.map_tmul f _ 1 x)).trans h1

/-- On rank-`n` pieces, `extendScalarsProjectiveDeterminantIso` intertwines
`projectiveDeterminantOfExteriorPower n` with `extendScalarsExteriorPowerIso f n M`. -/
theorem extendScalarsProjectiveDeterminantIso_hom_tmul_ofExteriorPower (n : ℕ)
    (M : ModuleCat.{max u₁ v} R) [Module.Finite R M] [Module.Projective R M]
    (s : S) (x : ⋀[R]^n M) :
    letI := f.toAlgebra
    (extendScalarsProjectiveDeterminantIso.{u₁, u₂, v} f M).hom
        (s ⊗ₜ[R, f] projectiveDeterminantOfExteriorPower n x) =
      projectiveDeterminantOfExteriorPower n
        ((extendScalarsExteriorPowerIso.{u₁, u₂, v} f n M).hom (s ⊗ₜ[R, f] x)) := by
  let _ := f.toAlgebra
  apply Subtype.ext
  -- Both sides lie in `ExteriorAlgebra S ((extendScalars f).obj M)`, which equals
  -- `ExteriorAlgebra S (S ⊗[R] M)` only after unfolding `extendScalars`.
  change (projectiveDeterminantBaseChangeEquiv R M S
      (s ⊗ₜ[R] projectiveDeterminantOfExteriorPower n x) : ExteriorAlgebra S (S ⊗[R] M)) =
    (projectiveDeterminantOfExteriorPower n
      (_root_.exteriorPower.baseChangeEquiv R M S n (s ⊗ₜ[R] x)) :
      ExteriorAlgebra S (S ⊗[R] M))
  rw [coe_projectiveDeterminantBaseChangeEquiv_tmul, coe_projectiveDeterminantOfExteriorPower,
    coe_projectiveDeterminantOfExteriorPower, TensorProduct.tmul_smul,
    ← algebraMap_smul S (rankIdempotent R M n) (s ⊗ₜ[R] (x : ExteriorAlgebra R M)),
    map_smul, algebraMap_rankIdempotent (A := S) n,
    TauCeti.exteriorPower.coe_baseChangeEquiv_tmul S n s x]

/-- `extendScalarsProjectiveDeterminantIso` intertwines the degree-`n` component projection with
`extendScalarsExteriorPowerIso f n M`. -/
theorem projectiveDeterminantComponent_extendScalarsProjectiveDeterminantIso_hom (n : ℕ)
    (M : ModuleCat.{max u₁ v} R) [Module.Finite R M] [Module.Projective R M]
    (s : S) (x : projectiveDeterminant R M) :
    letI := f.toAlgebra
    projectiveDeterminantComponent n
        ((extendScalarsProjectiveDeterminantIso.{u₁, u₂, v} f M).hom (s ⊗ₜ[R, f] x)) =
      (extendScalarsExteriorPowerIso.{u₁, u₂, v} f n M).hom
        (s ⊗ₜ[R, f] projectiveDeterminantComponent n x) := by
  let _ := f.toAlgebra
  apply Subtype.ext
  -- Both sides lie in `ExteriorAlgebra S ((extendScalars f).obj M)`, which equals
  -- `ExteriorAlgebra S (S ⊗[R] M)` only after unfolding `extendScalars`.
  change (projectiveDeterminantComponent n
      (projectiveDeterminantBaseChangeEquiv R M S (s ⊗ₜ[R] x)) : ExteriorAlgebra S (S ⊗[R] M)) =
    (_root_.exteriorPower.baseChangeEquiv R M S n
      (s ⊗ₜ[R] projectiveDeterminantComponent n x) : ExteriorAlgebra S (S ⊗[R] M))
  rw [coe_projectiveDeterminantComponent, coe_projectiveDeterminantBaseChangeEquiv_tmul,
    TauCeti.exteriorPower.coe_baseChangeEquiv_tmul, coe_projectiveDeterminantComponent,
    TensorProduct.tmul_smul,
    ← algebraMap_smul S (rankIdempotent R M n) (s ⊗ₜ[R] (x : ExteriorAlgebra R M)),
    map_smul, algebraMap_rankIdempotent (A := S) n]

end

section Composition

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)

/-- Exterior base change along two maps agrees with base change along their composite. -/
theorem exteriorPowerBaseChange_comp (M : ModuleCat.{u} R) (n : ℕ)
    (x : M.exteriorPower n) :
    exteriorPowerBaseChange g n _ (exteriorPowerBaseChange f n M x) =
      ModuleCat.exteriorPower.map ((ModuleCat.extendScalarsComp f g).hom.app M) n
        (exteriorPowerBaseChange (g.comp f) n M x) := by
  let P (y : M.exteriorPower n) := exteriorPowerBaseChange g n _ (exteriorPowerBaseChange f n M y) =
    ModuleCat.exteriorPower.map ((ModuleCat.extendScalarsComp f g).hom.app M) n
      (exteriorPowerBaseChange (g.comp f) n M y)
  change P x
  have span : ∀ y : M.exteriorPower n,
      y ∈ Submodule.span R
        (Set.range (fun m : Fin n → M ↦ ModuleCat.exteriorPower.mk (M := M) m)) :=
    fun y ↦ _root_.exteriorPower.mem_span_ιMulti (R := R) (M := M) (n := n) y
  refine Submodule.span_induction (p := fun y _ ↦ P y) ?_ ?_ ?_ ?_ (span x)
  · rintro _ ⟨m, rfl⟩
    simp only [P, exteriorPowerBaseChange_mk]
    refine (exteriorPowerBaseChange_mk g n ((ModuleCat.extendScalars f).obj M)
      (fun i ↦ (1 : S) ⊗ₜ[R,f] m i)).trans ?_
    symm
    refine (ModuleCat.exteriorPower.map_mk ((ModuleCat.extendScalarsComp f g).hom.app M)
      (fun i ↦ (1 : T) ⊗ₜ[R,g.comp f] m i)).trans ?_
    exact congrArg (ModuleCat.exteriorPower.mk (M := (ModuleCat.extendScalars g).obj
      ((ModuleCat.extendScalars f).obj M))) (funext fun i ↦
        ModuleCat.extendScalarsComp_hom_app_one_tmul f g M (m i))
  · simp [P]
  · intro a b _ _ ha hb
    simp only [P] at *
    simp only [map_add, ha, hb]
  · intro a b _ hb
    simp only [P] at *
    simp only [map_smulₛₗ, RingHom.id_apply, RingHom.comp_apply, hb]

/-- The image of a determinant vector under extension of scalars on the unit tensor. -/
noncomputable def projectiveDeterminantBaseChangeOne (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M]
    (x : projectiveDeterminant R M) : projectiveDeterminant S ((ModuleCat.extendScalars f).obj M) :=
  (extendScalarsProjectiveDeterminantIso f M).hom ((1 : S) ⊗ₜ[R,f] x)

/-- The degree component of determinant base change is exterior base change. -/
theorem projectiveDeterminantComponent_baseChangeOne (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M]
    (n : ℕ) (x : projectiveDeterminant R M) :
    projectiveDeterminantComponent n (projectiveDeterminantBaseChangeOne f M x) =
    exteriorPowerBaseChange f n M (projectiveDeterminantComponent n x) :=
  by
    have h := projectiveDeterminantComponent_extendScalarsProjectiveDeterminantIso_hom f n M 1 x
    have e := exteriorPowerBaseChange_apply f n M (projectiveDeterminantComponent n x)
    exact h.trans e.symm

/-- Compare two composites of scalar-extension maps on tensors with coefficient one. -/
theorem extendScalarsComp_hom_ext
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {P Q : ModuleCat.{u} T}
    (a : (ModuleCat.extendScalars f).obj M ⟶ N)
    (b : (ModuleCat.extendScalars g).obj N ⟶ P)
    (c : (ModuleCat.extendScalars (g.comp f)).obj M ⟶ Q) (d : Q ⟶ P)
    (h : ∀ x : M, b ((1 : T) ⊗ₜ[S,g] a ((1 : S) ⊗ₜ[R,f] x)) =
      d (c ((1 : T) ⊗ₜ[R,g.comp f] x))) :
    (ModuleCat.extendScalarsComp f g).hom.app M ≫ (ModuleCat.extendScalars g).map a ≫ b =
      c ≫ d := by
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  have h1 := congrArg (fun z ↦ b ((ModuleCat.extendScalars g).map a z))
    (ModuleCat.extendScalarsComp_hom_app_one_tmul f g M x)
  have h2 := congrArg b (ModuleCat.ExtendScalars.map_tmul g a 1 ((1 : S) ⊗ₜ[R,f] x))
  exact h1.trans (h2.trans (h x))

private theorem component_map {A B : ModuleCat.{u} T}
    [Module.Finite T A] [Module.Projective T A] [Module.Finite T B] [Module.Projective T B]
    (e : A ⟶ B) (h : Module.rankAtStalk (R := T) A = Module.rankAtStalk B)
    (n : ℕ) (y : projectiveDeterminant T A) :
    ModuleCat.exteriorPower.map e n (projectiveDeterminantComponent n y) =
      projectiveDeterminantComponent n (e.hom.projectiveDeterminantMap h y) :=
  (LinearMap.projectiveDeterminantComponent_projectiveDeterminantMap e.hom h n y).symm

/-- Determinant base change respects composition of ring homomorphisms. -/
theorem extendScalarsProjectiveDeterminantIso_comp (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M]
    (h : Module.rankAtStalk (R := T) ((ModuleCat.extendScalars (g.comp f)).obj M) =
      Module.rankAtStalk ((ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M))) :
    (ModuleCat.extendScalarsComp f g).hom.app (ModuleCat.of R (projectiveDeterminant R M)) ≫
      (ModuleCat.extendScalars g).map (extendScalarsProjectiveDeterminantIso f M).hom ≫
      (extendScalarsProjectiveDeterminantIso g ((ModuleCat.extendScalars f).obj M)).hom =
    (extendScalarsProjectiveDeterminantIso (g.comp f) M).hom ≫
      ModuleCat.ofHom (LinearMap.projectiveDeterminantMap (Q := (ModuleCat.extendScalars g).obj
        ((ModuleCat.extendScalars f).obj M))
          ((ModuleCat.extendScalarsComp f g).hom.app M).hom h) := by
  refine extendScalarsComp_hom_ext f g _ _ _ _ fun x ↦ ?_
  let N := (ModuleCat.extendScalars f).obj M
  refine projectiveDeterminant.ext_component fun n ↦ ?_
  have h3 := projectiveDeterminantComponent_baseChangeOne g N n
    (projectiveDeterminantBaseChangeOne f M x)
  let e : (ModuleCat.extendScalars (g.comp f)).obj M ⟶
      (ModuleCat.extendScalars g).obj N := (ModuleCat.extendScalarsComp f g).hom.app M
  let y := projectiveDeterminantBaseChangeOne (g.comp f) M x
  have h4 := component_map (A := (ModuleCat.extendScalars (g.comp f)).obj M)
    (B := (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M))
    e h n y
  have h5 := (congrArg (exteriorPowerBaseChange g n N)
    (projectiveDeterminantComponent_baseChangeOne f M n x))
  have h6 := (exteriorPowerBaseChange_comp f g M n (projectiveDeterminantComponent n x))
  have h7 := congrArg (ModuleCat.exteriorPower.map ((ModuleCat.extendScalarsComp f g).hom.app M) n)
    (projectiveDeterminantComponent_baseChangeOne (g.comp f) M n x).symm
  exact h3.trans (h5.trans (h6.trans (h7.trans h4)))

end Composition

end TauCeti
