/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.IdempotentLoop.Basic
import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.IdempotentLoop.Homotopy

/-!
# Loops of idempotents split off the stable component group

For a complex Banach algebra `B`, the stable component group of the algebra of loops in `B` is the
product of the stable component group of `B`, embedded as the constant loops, and of the
Grothendieck group of idempotent matrices over `B`, embedded by the loop homomorphism
`[e] ↦ [1 + (z - 1) e]`:

`π₀GL_∞(B) × K₀(B) ≃ π₀GL_∞(C(ℝ / Tℤ, B))`

(`TauCeti.StableComponentGroup.loopEquiv`). This is the Bott periodicity theorem for Banach
algebras, in the form in which it computes the loops of invertible matrices. Surjectivity is
`TauCeti.StableComponentGroup.exists_eq_map_constRingHom_mul_idempotentLoopHom`. For injectivity,
evaluation at the base point recovers the constant loop, and
`IsIdempotentElem.exists_nsmul_add_mk_eq_of_homotopy`, applied to the Banach algebra `Mₙ(B)`,
recovers the class of the idempotent.

## Main definitions

* `TauCeti.StableComponentGroup.loopEquiv`: the isomorphism above.

## Main statements

* `TauCeti.StableComponentGroup.idempotentLoopHom_injective`: the loop homomorphism is injective.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta
  Mathematica 112 (1964), 229–247.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), Section 9.
-/

public section

noncomputable section

open Matrix unitInterval
open Algebra (GrothendieckAddGroup)

namespace TauCeti

/-! ## Injectivity of the loop homomorphism -/

namespace StableComponentGroup

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] {T : ℝ} [Fact (0 < T)]

private theorem exists_nsmul_add_mk_eq_of_joined {n : ℕ} {e f : Matrix (Fin n) (Fin n) B}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) {u v : GL (Fin n) C(AddCircle T, B)}
    (hu : u.val = linearLoop T e) (hv : v.val = linearLoop T f) (γ : Path u v) :
    ∃ N : ℕ, N • IdempotentMonoid.mk (1 : Matrix (Fin 1) (Fin 1) (Matrix (Fin n) (Fin n) B)) .one +
        IdempotentMonoid.mk (scalar (Fin 1) e) (he.map (scalar (Fin 1))) =
      N • IdempotentMonoid.mk (1 : Matrix (Fin 1) (Fin 1) (Matrix (Fin n) (Fin n) B)) .one +
        IdempotentMonoid.mk (scalar (Fin 1) f) (hf.map (scalar (Fin 1))) := by
  -- The path, as a loop of paths of matrices over `B`.
  have hγ : Continuous (Function.uncurry fun (x : AddCircle T) (s : I) ↦
      (γ s).val.map (FunLike.evalRingHom _ x)) := by
    refine continuous_matrix fun i j ↦ ?_
    rw [Function.uncurry_def]
    simp only [Matrix.map_apply, FunLike.evalRingHom_apply]
    have hij : Continuous fun q : AddCircle T × I ↦ (γ q.2).val i j :=
      ((Units.continuous_val.comp γ.continuous).comp continuous_snd).matrix_elem i j
    exact hij.eval continuous_fst
  -- The operator-norm topology is the entrywise one by `rfl` (`linftyOpTopologicalSpace_eq`), so
  -- `hγ` applies as is.
  open scoped Matrix.Norms.Operator in
  exact he.exists_nsmul_add_mk_eq_of_homotopy hf hγ
    (fun x s ↦ by
      simpa only [RingHom.mapMatrix_apply] using (γ s).isUnit.map
        (FunLike.evalRingHom (β := fun _ ↦ B) C(AddCircle T, B) x).mapMatrix)
    (fun x ↦ by simp [hu]) (fun x ↦ by simp [hv])

/-- Idempotents of the same size, whose loops are joined by a path of invertible matrices, have the
same class in the Grothendieck group. -/
private theorem of_mk_eq_of_mk_of_joined {n : ℕ} {e f : Matrix (Fin n) (Fin n) B}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) {u v : GL (Fin n) C(AddCircle T, B)}
    (hu : u.val = linearLoop T e) (hv : v.val = linearLoop T f) (h : Joined u v) :
    (GrothendieckAddGroup.of (IdempotentMonoid.mk e he) :
      GrothendieckAddGroup (IdempotentMonoid B)) =
        GrothendieckAddGroup.of (IdempotentMonoid.mk f hf) := by
  obtain ⟨N, hN⟩ := exists_nsmul_add_mk_eq_of_joined he hf hu hv h.somePath
  have key := congrArg (IdempotentMonoid.flatten B (Fin n)) hN
  rw [map_add, map_add, IdempotentMonoid.flatten_mk_scalar he,
    IdempotentMonoid.flatten_mk_scalar hf] at key
  rw [GrothendieckAddGroup.of_eq_of_iff]
  exact ⟨_, by rw [add_comm, key, add_comm]⟩

omit [CompleteSpace B] [Fact (0 < T)] in
/-- An idempotent matrix padded by zeros, and the stabilization of its loop. -/
private theorem exists_linearLoop_eq_stabilizeGL {n m : ℕ} (h : n ≤ m)
    {e : Matrix (Fin n) (Fin n) B} (he : IsIdempotentElem e) {u : GL (Fin n) C(AddCircle T, B)}
    (hu : u.val = linearLoop T e) :
    ∃ (e' : Matrix (Fin m) (Fin m) B) (he' : IsIdempotentElem e'),
      IdempotentMonoid.mk e' he' = IdempotentMonoid.mk e he ∧
        (stabilizeGL _ h u).val = linearLoop T e' := by
  let σ' : Fin n ⊕ Fin (m - n) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))
  have hE := he.fromBlocks_zero₁₂_zero₂₁ (IsIdempotentElem.zero (M₀ := Matrix (Fin (m - n)) _ B))
  refine ⟨(fromBlocks e 0 0 0).submatrix σ'.symm σ'.symm,
    (idempotentEquivalent_submatrix hE σ'.symm).isIdempotentElem_right, ?_, ?_⟩
  · rw [IdempotentMonoid.mk_submatrix_equiv _ hE, IdempotentMonoid.mk_fromBlocks_zero_right e he]
  · rw [stabilizeGL_apply, Equiv.coe_reindexGL, coe_fromBlocksGL, hu, linearLoop_submatrix,
      linearLoop_fromBlocks, linearLoop_zero, Units.val_one]

private theorem of_mk_eq_of_mk {n : ℕ} {e f : Matrix (Fin n) (Fin n) B}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : idempotentLoopHom B T (.of (.mk e he)) = idempotentLoopHom B T (.of (.mk f hf))) :
    (GrothendieckAddGroup.of (IdempotentMonoid.mk e he) :
      GrothendieckAddGroup (IdempotentMonoid B)) =
        GrothendieckAddGroup.of (IdempotentMonoid.mk f hf) := by
  have hu := (he.isUnit_linearLoop T).unit_spec
  have hv := (hf.isUnit_linearLoop T).unit_spec
  rw [idempotentLoopHom_of_mk he hu, idempotentLoopHom_of_mk hf hv,
    Additive.ofMul.injective.eq_iff, mk_eq_mk_iff] at h
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨e', he', hee', hu'⟩ := exists_linearLoop_eq_stabilizeGL hm he hu
  obtain ⟨f', hf', hff', hv'⟩ := exists_linearLoop_eq_stabilizeGL hm hf hv
  rw [← hee', ← hff']
  refine of_mk_eq_of_mk_of_joined he' hf' hu' hv' ?_
  rw [map_mul, map_inv, Subgroup.mem_connectedComponentOfOne_iff_joined] at h
  simpa using (Joined.refl (stabilizeGL _ hm (he.isUnit_linearLoop T).unit)).mul h

variable (B T) in
/-- **The loop homomorphism is injective.** -/
theorem idempotentLoopHom_injective : Function.Injective (idempotentLoopHom B T) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  induction a using IdempotentMonoid.ind with | mk k e he => ?_
  induction b using IdempotentMonoid.ind with | mk l f hf => ?_
  rw [map_sub, sub_eq_zero] at hx
  rw [sub_eq_zero]
  -- Bring both idempotents to the size `k + l` by zero blocks.
  have hE := he.fromBlocks_zero₁₂_zero₂₁ (IsIdempotentElem.zero (M₀ := Matrix (Fin l) (Fin l) B))
  have hF := (IsIdempotentElem.zero (M₀ := Matrix (Fin k) (Fin k) B)).fromBlocks_zero₁₂_zero₂₁ hf
  rw [← IdempotentMonoid.mk_fromBlocks_zero_right (κ := Fin l) e he,
    ← IdempotentMonoid.mk_submatrix_equiv _ hE finSumFinEquiv.symm,
    ← IdempotentMonoid.mk_fromBlocks_zero_left (ι := Fin k) f hf,
    ← IdempotentMonoid.mk_submatrix_equiv _ hF finSumFinEquiv.symm] at hx ⊢
  exact of_mk_eq_of_mk _ _ hx

/-! ## The splitting -/

variable (B T) in
/-- **Loops split into constants and loops of idempotents.** For a complex Banach algebra `B`, the
stable component group of the algebra of loops in `B` is the product of the stable component group
of `B`, embedded as the constant loops, and of the Grothendieck group of idempotent matrices over
`B`, embedded by the loop homomorphism. -/
def loopEquiv : StableComponentGroup B ×
    Multiplicative (GrothendieckAddGroup (IdempotentMonoid B)) ≃*
      StableComponentGroup C(AddCircle T, B) :=
  MulEquiv.ofBijective
    ((map (ContinuousMap.constRingHom (AddCircle T) B) ContinuousMap.continuous_constRingHom).coprod
      (AddMonoidHom.toMultiplicativeLeft (idempotentLoopHom B T))) <| by
    refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
    · -- Evaluation at the base point recovers the constant.
      have h1 : x.1 = 1 := by
        have h := congrArg (map (FunLike.evalRingHom C(AddCircle T, B) 0)
          (ContinuousMap.continuous_evalRingHom 0)) hx
        simpa [map_map] using h
      refine Prod.ext h1 (Multiplicative.toAdd.injective (idempotentLoopHom_injective B T ?_))
      simpa [h1] using hx
    · obtain ⟨c, k, rfl⟩ := exists_eq_map_constRingHom_mul_idempotentLoopHom x
      exact ⟨(c, .ofAdd k), by simp⟩

/-- The splitting on a pair: the product of the class of a constant loop and the class of a loop
of idempotents. -/
@[simp]
theorem loopEquiv_apply (x : StableComponentGroup B ×
    Multiplicative (GrothendieckAddGroup (IdempotentMonoid B))) :
    loopEquiv B T x =
      map (ContinuousMap.constRingHom (AddCircle T) B) ContinuousMap.continuous_constRingHom x.1 *
        (idempotentLoopHom B T x.2.toAdd).toMul :=
  (rfl)

/-- The inverse of the splitting recovers the class of the constant loop and the class of the
idempotents from their product. -/
@[simp]
theorem loopEquiv_symm_map_constRingHom_mul_idempotentLoopHom (c : StableComponentGroup B)
    (k : GrothendieckAddGroup (IdempotentMonoid B)) :
    (loopEquiv B T).symm
        (map (ContinuousMap.constRingHom (AddCircle T) B) ContinuousMap.continuous_constRingHom c *
          (idempotentLoopHom B T k).toMul) = (c, .ofAdd k) :=
  (loopEquiv B T).symm_apply_eq.2 (by rw [loopEquiv_apply, toAdd_ofAdd])

/-- The constant component of a class of loops is its value at the base point. -/
@[simp]
theorem loopEquiv_symm_apply_fst (x : StableComponentGroup C(AddCircle T, B)) :
    ((loopEquiv B T).symm x).1 =
      map (FunLike.evalRingHom C(AddCircle T, B) 0) (ContinuousMap.continuous_evalRingHom 0) x := by
  obtain ⟨y, rfl⟩ := (loopEquiv B T).surjective x
  rw [MulEquiv.symm_apply_apply, loopEquiv_apply, map_mul, map_evalRingHom_idempotentLoopHom]
  simp [map_map]

end StableComponentGroup

end TauCeti
