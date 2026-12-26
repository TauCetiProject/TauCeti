/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Character
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct

/-!
# Balancing identities for the S-matrix

In a pivotal braided fusion category, the categorical balancing axiom gives
`θ_i * θ_j * S_ij = ∑ a, N_ij^a * θ_a * d_a`, or equivalently
`S_ij = θ_i⁻¹ * θ_j⁻¹ * ∑ a, N_ij^a * θ_a * d_a`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Proposition 8.13.8
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TauCeti

private local instance {C : Type u} [Category.{v} C] : EssentiallySmall.{max u v} C :=
  essentiallySmall_of_small_of_locallySmall C

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [BraidedCategory C]
  [Linear k C] [MonoidalLinear k C] [Simple (𝟙_ C)]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)]
  [IsFiniteSemisimpleCategory C]

private noncomputable def twistTraceInvariant : SplitK0.AdditiveInvariant C k where
  obj X := endAlgEquivOfSimple k (𝟙_ C)
    (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app X)))
  map_iso _ _ e := by
    let θ := (balancedOfBraidedPivotal C).twist.hom
    have h : θ.app _ ≫ e.hom = e.hom ≫ θ.app _ := (θ.naturality e.hom).symm
    rw [← leftTrace_conj e, h, e.inv_hom_id_assoc]
  map_biprod X Y := by
    let θ := (balancedOfBraidedPivotal C).twist.hom
    have hx : biprod.inl ≫ θ.app (X ⊞ Y) = θ.app X ≫ biprod.inl := θ.naturality biprod.inl
    have hy : biprod.inr ≫ θ.app (X ⊞ Y) = θ.app Y ≫ biprod.inr := θ.naturality biprod.inr
    have hx' : biprod.inl ≫ θ.app (X ⊞ Y) ≫ biprod.fst = θ.app X := by
      simpa using congrArg (fun f : X ⟶ X ⊞ Y ↦ f ≫ biprod.fst) hx
    have hy' : biprod.inr ≫ θ.app (X ⊞ Y) ≫ biprod.snd = θ.app Y := by
      simpa using congrArg (fun f : Y ⟶ X ⊞ Y ↦ f ≫ biprod.snd) hy
    rw [leftTrace_biprod, hx', hy', End.of_add, map_add]

omit [MonoidalLinear k C] [Fintype (SimpleClasses C)] [IsFiniteSemisimpleCategory C] in
private theorem twistTraceInvariant_obj (X : C) :
    (twistTraceInvariant (k := k) (C := C)).obj X =
      endAlgEquivOfSimple k (𝟙_ C)
        (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app X))) :=
  rfl

private theorem trace_twist_tensor (i j : SimpleClasses C) :
    endAlgEquivOfSimple k (𝟙_ C)
      (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app (i.repr ⊗ j.repr)))) =
        ∑ a, (fusionCoeff k i j a : k) * thetaMatrix k C a a * simpleDim k C a := by
  let a := twistTraceInvariant (k := k) (C := C)
  have h := congrArg (SplitK0.lift a)
    (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k i j)
  simp only [SplitK0.simpleBasis_apply, SplitK0.of_mul_of, map_sum] at h
  rw [SplitK0.lift_of] at h
  rw [← twistTraceInvariant_obj (k := k) (C := C), h]
  simp only [map_zsmul, SplitK0.lift_of]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [twistTraceInvariant_obj, leftTrace_eq_smul_leftDim (X := l.repr) k
    ((balancedOfBraidedPivotal C).twist.hom.app l.repr), End.of_smul, map_smul, smul_eq_mul,
    thetaMatrix_apply_eq (k := k) (C := C) l, simpleDim_def (k := k) (C := C) l]
  ring

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Simple (𝟙_ C)]
    [Fintype (SimpleClasses C)] [IsFiniteSemisimpleCategory C] in
private theorem twist_hom_app_eq_smul_id (a : SimpleClasses C) :
    (balancedOfBraidedPivotal C).twist.hom.app a.repr = thetaMatrix k C a a • 𝟙 a.repr := by
  rw [thetaMatrix_apply_eq, endAlgEquivOfSimple_smul_id]

/-- The twist-weighted fusion formula for the unnormalized S-matrix:
`θ_i * θ_j * S_ij = ∑ a, N_ij^a * θ_a * d_a`. -/
theorem thetaMatrix_mul_thetaMatrix_mul_sMatrix (i j : SimpleClasses C) :
    thetaMatrix k C i i * thetaMatrix k C j j * sMatrix k C i j =
      ∑ a, (fusionCoeff k i j a : k) * thetaMatrix k C a a * simpleDim k C a := by
  have h := congrArg (fun f : i.repr ⊗ j.repr ⟶ i.repr ⊗ j.repr ↦
    endAlgEquivOfSimple k (𝟙_ C) (End.of (leftTrace f)))
      ((balancedOfBraidedPivotal C).twist_tensor i.repr j.repr)
  rw [twist_hom_app_eq_smul_id (k := k) (C := C) i,
    twist_hom_app_eq_smul_id (k := k) (C := C) j] at h
  simp only [Functor.id_obj, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, smul_smul, leftTrace_smul,
    End.of_smul, map_smul, smul_eq_mul] at h
  rw [← sMatrix_apply (k := k) (C := C) i j,
    mul_comm (thetaMatrix k C j j) (thetaMatrix k C i i)] at h
  exact h.symm.trans (trace_twist_tensor i j)

/-- The balancing formula
`S_ij = θ_i⁻¹ * θ_j⁻¹ * ∑ a, N_ij^a * θ_a * d_a` for the unnormalized S-matrix
(Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.13.8). -/
theorem sMatrix_eq_tMatrix_mul_tMatrix_mul_sum_fusionCoeff (i j : SimpleClasses C) :
    sMatrix k C i j = tMatrix k C i i * tMatrix k C j j *
      ∑ a, (fusionCoeff k i j a : k) * thetaMatrix k C a a * simpleDim k C a := by
  rw [← thetaMatrix_mul_thetaMatrix_mul_sMatrix]
  calc
    _ = (thetaMatrix k C i i * tMatrix k C i i) *
        (thetaMatrix k C j j * tMatrix k C j j) * sMatrix k C i j := by
      rw [thetaMatrix_apply_self_mul_tMatrix_apply_self,
        thetaMatrix_apply_self_mul_tMatrix_apply_self]
      ring
    _ = _ := by ring

end TauCeti
