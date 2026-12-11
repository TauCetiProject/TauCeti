/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.SemilinearRep.Basic

/-!
# Duals of continuous semilinear representations

For continuous semilinear actions `ρ` and `σ`, the action on linear maps is
`(g • f) x = σ g (f (ρ g⁻¹ x))`. In particular the dual action is
`(g • ψ) x = g • ψ (ρ g⁻¹ x)`: the action on the coefficient ring is essential.

For a finite projective source carrying its module topology, this action is jointly
continuous for the module topology on the space of linear maps. Its fixed vectors are
exactly the equivariant linear maps, which are the morphisms of representations
(`TauCeti.SemilinearRep.invariantsLinHomEquiv`). Specializing the target to the coefficient ring
gives the contragredient representation, its action on morphisms, and the equivariant map to
the double dual.

The algebraic construction uses Mathlib's `LinearEquiv.arrowCongr`. The continuity argument
uses finite dual coordinates, as for `TauCeti.ContinuousRep.linHom` and
`TauCeti.ContinuousRep.dual`.
-/

public section

attribute [local instance] RingHomInvPair.of_ringEquiv

namespace TauCeti.SemilinearRep

variable {G B M N : Type*} [Group G] [TopologicalSpace G] [CommSemiring B]
  [MulSemiringAction G B]
  [AddCommMonoid M] [Module B M] [TopologicalSpace M]
  [AddCommMonoid N] [Module B N] [TopologicalSpace N]

private def linHomAction (ρ : SemilinearRep G B M) (σ : SemilinearRep G B N)
    (g : G) (f : M →ₗ[B] N) : M →ₗ[B] N :=
  LinearEquiv.arrowCongr (ρ.toSemilinearEquiv g) (σ.toSemilinearEquiv g) f

private theorem linHomAction_apply (ρ : SemilinearRep G B M) (σ : SemilinearRep G B N)
    (g : G) (f : M →ₗ[B] N) (x : M) :
    linHomAction ρ σ g f x = σ.act g (f (ρ.act g⁻¹ x)) := by
  simpa only [linHomAction, toSemilinearEquiv_apply, toSemilinearEquiv_symm_apply] using
    (LinearEquiv.arrowCongr_apply (ρ.toSemilinearEquiv g) (σ.toSemilinearEquiv g) f x)

section Topology

variable [ContinuousInv G] [TopologicalSpace B] [IsTopologicalSemiring B]
  [IsModuleTopology B M] [Module.Finite B M] [Module.Projective B M]
  [IsModuleTopology B N]
  [TopologicalSpace (M →ₗ[B] N)] [IsModuleTopology B (M →ₗ[B] N)]

private theorem continuous_linHomAction (ρ : SemilinearRep G B M) (σ : SemilinearRep G B N) :
    Continuous fun p : G × (M →ₗ[B] N) => linHomAction ρ σ p.1 p.2 := by
  have := IsModuleTopology.toContinuousAdd B N
  have := IsModuleTopology.toContinuousAdd B (M →ₗ[B] N)
  obtain ⟨n, b, φ, hb⟩ := exists_sum_dual_smul_eq (R := B) (M := M)
  have hev : Continuous fun p : (M →ₗ[B] N) × M => p.1 p.2 :=
    (IsModuleTopology.continuous_linearMap_apply_iff_of_projective
      (fun f : M →ₗ[B] N => f)).mpr fun x =>
        IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ x)
  have h : Continuous fun p : G × (M →ₗ[B] N) =>
      ∑ j, LinearMap.smulRightₗ (φ j) (σ.act p.1 (p.2 (ρ.act p.1⁻¹ (b j)))) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact (IsModuleTopology.continuous_of_linearMap (LinearMap.smulRightₗ (φ j))).comp
      (σ.continuous_act.comp (continuous_fst.prodMk
        (hev.comp (continuous_snd.prodMk
          ((ρ.continuous_orbit (b j)).comp continuous_fst.inv)))))
  refine h.congr fun p => LinearMap.ext fun x => ?_
  simpa [linHomAction_apply] using congrArg (linHomAction ρ σ p.1 p.2) (hb x)

/-- The semilinear conjugation action on linear maps, jointly continuous for the module topology
when the source is finite projective. Its fixed vectors are the equivariant linear maps. -/
def linHom (ρ : SemilinearRep G B M) (σ : SemilinearRep G B N) :
    SemilinearRep G B (M →ₗ[B] N) :=
  mk' (linHomAction ρ σ)
    (fun g => by ext x; simp [linHomAction_apply])
    (fun g f h => by ext x; simp [linHomAction_apply])
    (fun f => by ext x; simp [linHomAction_apply])
    (fun g h f => by ext x; simp [linHomAction_apply])
    (fun g c f => by ext x; simp [linHomAction_apply, σ.act_smul])
    (continuous_linHomAction ρ σ)

/-- Conjugation of a linear map by the source and target actions. -/
@[simp]
theorem linHom_act_apply (ρ : SemilinearRep G B M) (σ : SemilinearRep G B N)
    (g : G) (f : M →ₗ[B] N) (x : M) :
    (ρ.linHom σ).act g f x = σ.act g (f (ρ.act g⁻¹ x)) := by
  rw [linHom, mk'_act, linHomAction_apply]

/-- A linear map is fixed by conjugation by `g` exactly when it intertwines the action of `g`.
Quantifying over `g` characterizes the equivariant linear maps. -/
@[simp]
theorem linHom_act_eq_self_iff (ρ : SemilinearRep G B M) (σ : SemilinearRep G B N)
    (g : G) (f : M →ₗ[B] N) :
    (ρ.linHom σ).act g f = f ↔ ∀ x, f (ρ.act g x) = σ.act g (f x) := by
  constructor
  · intro h x
    simpa using (LinearMap.congr_fun h (ρ.act g x)).symm
  · intro h
    ext x
    simpa using (h (ρ.act g⁻¹ x)).symm

/-- A morphism of semilinear representations is fixed by the conjugation action. -/
@[simp]
theorem Hom.linHom_act_coe {ρ : SemilinearRep G B M} {σ : SemilinearRep G B N} (f : Hom ρ σ)
    (g : G) : (ρ.linHom σ).act g (f : M →ₗ[B] N) = f := by
  ext x
  simp

/-- **The fixed vectors of the Hom representation are the morphisms**: a linear map fixed by
every conjugation is equivariant, hence a morphism, as it is automatically continuous. -/
def invariantsLinHomEquiv (ρ : SemilinearRep G B M) (σ : SemilinearRep G B N) :
    {f : M →ₗ[B] N // ∀ g, (ρ.linHom σ).act g f = f} ≃ Hom ρ σ :=
  have := IsModuleTopology.toContinuousAdd B N
  have := IsModuleTopology.toContinuousSMul B N
  { toFun f := Hom.ofLinearMap f.val fun g x =>
      (linHom_act_eq_self_iff ρ σ g f.val).mp (f.property g) x
    invFun f := ⟨f, fun g => f.linHom_act_coe g⟩
    left_inv f := by ext; simp
    right_inv f := by ext; simp }

@[simp]
theorem invariantsLinHomEquiv_apply (ρ : SemilinearRep G B M) (σ : SemilinearRep G B N)
    (f : {f : M →ₗ[B] N // ∀ g, (ρ.linHom σ).act g f = f}) (x : M) :
    invariantsLinHomEquiv ρ σ f x = (f : M →ₗ[B] N) x := by
  simp [invariantsLinHomEquiv]

@[simp]
theorem coe_invariantsLinHomEquiv_symm_apply (ρ : SemilinearRep G B M) (σ : SemilinearRep G B N)
    (f : Hom ρ σ) (x : M) : ((invariantsLinHomEquiv ρ σ).symm f : M →ₗ[B] N) x = f x := by
  simp [invariantsLinHomEquiv]

end Topology

section Dual

variable [ContinuousInv G] [TopologicalSpace B] [IsTopologicalSemiring B]
  [ContinuousSMul G B] [IsModuleTopology B M] [Module.Finite B M] [Module.Projective B M]
  [TopologicalSpace (Module.Dual B M)] [IsModuleTopology B (Module.Dual B M)]

/-- The contragredient semilinear representation. The action on a functional is precomposition
by the inverse action on its argument followed by the action on the coefficient ring. -/
def dual (ρ : SemilinearRep G B M) : SemilinearRep G B (Module.Dual B M) :=
  ρ.linHom (self G B)

/-- The contragredient action on a functional, evaluated at a vector. -/
@[simp]
theorem dual_act_apply (ρ : SemilinearRep G B M) (g : G) (ψ : Module.Dual B M) (x : M) :
    ρ.dual.act g ψ x = g • ψ (ρ.act g⁻¹ x) := by
  rw [dual, linHom_act_apply, ofSMulDistribClass_act]

section Morphisms

variable [IsModuleTopology B N] [Module.Finite B N] [Module.Projective B N]
  [TopologicalSpace (Module.Dual B N)] [IsModuleTopology B (Module.Dual B N)]
  {ρ : SemilinearRep G B M} {σ : SemilinearRep G B N}

/-- The transpose of an equivariant map, as a morphism between contragredient representations.
Duality reverses the direction of morphisms. -/
def Hom.dual (f : Hom ρ σ) : Hom σ.dual ρ.dual :=
  have := IsModuleTopology.toContinuousAdd B (Module.Dual B M)
  Hom.ofLinearMap (f : M →ₗ[B] N).dualMap fun g ψ => by
    ext x
    simp

@[simp]
theorem Hom.dual_apply (f : Hom ρ σ) (ψ : Module.Dual B N) (x : M) :
    f.dual ψ x = ψ (f x) := by
  simp [Hom.dual]

/-- Duality preserves identities. -/
@[simp]
theorem Hom.dual_id (ρ : SemilinearRep G B M) : (Hom.id ρ).dual = Hom.id ρ.dual := by
  ext ψ x
  simp

/-- Duality reverses composition. -/
@[simp]
theorem Hom.dual_comp {P : Type*} [AddCommMonoid P] [Module B P] [TopologicalSpace P]
    [IsModuleTopology B P] [Module.Finite B P] [Module.Projective B P]
    [TopologicalSpace (Module.Dual B P)] [IsModuleTopology B (Module.Dual B P)]
    {τ : SemilinearRep G B P} (h : Hom σ τ) (f : Hom ρ σ) :
    (h.comp f).dual = f.dual.comp h.dual := by
  ext ψ x
  simp

end Morphisms

section DoubleDual

variable [TopologicalSpace (Module.Dual B (Module.Dual B M))]
  [IsModuleTopology B (Module.Dual B (Module.Dual B M))]

/-- The canonical equivariant map to the double dual. -/
def toDoubleDual (ρ : SemilinearRep G B M) : Hom ρ ρ.dual.dual :=
  have := IsModuleTopology.toContinuousAdd B (Module.Dual B (Module.Dual B M))
  Hom.ofLinearMap (Module.Dual.eval B M) fun g x => by
    ext ψ
    simp

@[simp]
theorem toDoubleDual_apply (ρ : SemilinearRep G B M) (x : M) (ψ : Module.Dual B M) :
    ρ.toDoubleDual x ψ = ψ x := by
  simp [toDoubleDual]

/-- The inverse of the canonical map to the double dual, as an equivariant morphism. -/
noncomputable def fromDoubleDual (ρ : SemilinearRep G B M) : Hom ρ.dual.dual ρ :=
  have := IsModuleTopology.toContinuousAdd B M
  Hom.ofLinearMap (Module.evalEquiv B M).symm.toLinearMap fun g Φ => by
    apply (Module.evalEquiv B M).injective
    have he (x : M) : ρ.toDoubleDual x = (Module.evalEquiv B M) x := by
      ext ψ
      simp
    simpa only [he, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using
      (ρ.toDoubleDual.map_act g ((Module.evalEquiv B M).symm Φ)).symm

/-- Evaluation of the inverse double-dual map by a linear functional. -/
@[simp]
theorem apply_fromDoubleDual_apply (ρ : SemilinearRep G B M)
    (Φ : Module.Dual B (Module.Dual B M)) (ψ : Module.Dual B M) :
    ψ (ρ.fromDoubleDual Φ) = Φ ψ := by
  simp [fromDoubleDual]

/-- The two double-dual maps compose to the identity on the original representation. -/
@[simp]
theorem fromDoubleDual_comp_toDoubleDual (ρ : SemilinearRep G B M) :
    ρ.fromDoubleDual.comp ρ.toDoubleDual = Hom.id ρ := by
  ext x
  apply (Module.evalEquiv B M).injective
  ext ψ
  simp

/-- The two double-dual maps compose to the identity on the double dual. -/
@[simp]
theorem toDoubleDual_comp_fromDoubleDual (ρ : SemilinearRep G B M) :
    ρ.toDoubleDual.comp ρ.fromDoubleDual = Hom.id ρ.dual.dual := by
  ext Φ ψ
  simp

end DoubleDual

end Dual

end TauCeti.SemilinearRep
