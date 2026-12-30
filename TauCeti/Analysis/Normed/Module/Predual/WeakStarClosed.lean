/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Quotient
public import TauCeti.Analysis.Normed.Module.Predual.Basic
import TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator

/-!
# Preduals of weak-* closed subspaces

Let `X` be a normed space over `𝕜 = ℝ` or `ℂ` and let `G` be a weak-* closed subspace of its dual.
Then `G` is the annihilator of its preannihilator `G_⊥ ⊆ X`, so it is isometrically the dual of
the quotient `X ⧸ G_⊥` (`Submodule.dualQuotientEquivOfIsClosed`).

Now let `e` be a linear isometry of a normed space `W` onto such a subspace. The functionals
`w ↦ e w x` on `W`, for `x : X`, form a space that is isometrically the quotient of `X` by the `x`
with `e w x = 0` for all `w` (`LinearIsometry.quotientKerFlipEquiv`). If `X` is a Banach space,
this space of functionals is a predual of `W` (`LinearIsometry.isPredual_range_flip`). No closure is
needed.

In particular, if `P` is a predual of `V` and `W` is a subspace of `V` that is closed for pointwise
convergence on `P`, then the restrictions to `W` of the functionals in `P` form a predual of `W`
(`Submodule.IsPredual.map_precomp_subtypeL`).

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998, §2.6.
* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971.
-/

public section

noncomputable section

open NormedSpace

namespace LinearIsometryEquiv

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (e : StrongDual 𝕜 X ≃ₗᵢ[𝕜] V)

/-- The functional on the dual `V` of `X` given by `x : X` has the norm of `x`. -/
@[simp]
theorem norm_functionalOfDual (x : X) : ‖e.functionalOfDual x‖ = ‖x‖ := by
  refine (e.norm_functionalOfDual_le x).antisymm ?_
  refine norm_le_dual_bound 𝕜 x (norm_nonneg _) fun f ↦ ?_
  simpa using (e.functionalOfDual x).le_opNorm (e f)

/-- If `V` is isometrically isomorphic to the dual of a Banach space `X`, then the functionals on
`V` given by the elements of `X` form a predual of `V`. -/
theorem isPredual_range_functionalOfDual [CompleteSpace X] :
    (LinearMap.range e.functionalOfDual.toLinearMap).IsPredual := by
  have h : Isometry e.functionalOfDual :=
    AddMonoidHomClass.isometry_of_norm _ e.norm_functionalOfDual
  have hc : IsClosed (LinearMap.range e.functionalOfDual.toLinearMap : Set (StrongDual 𝕜 V)) :=
    h.isUniformInducing.isComplete_range.isClosed
  rw [← hc.submodule_topologicalClosure_eq]
  exact e.isPredual_topologicalClosure_range_functionalOfDual

end LinearIsometryEquiv

namespace Submodule

variable {𝕜 : Type*} [RCLike 𝕜]

section Quotient

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  (G : Submodule 𝕜 (StrongDual 𝕜 X))
  (hG : IsClosed (G.map StrongDual.toWeakDual.toLinearMap : Set (WeakDual 𝕜 X)))

include hG in
/-- A weak-* closed subspace of the dual is the annihilator of its preannihilator. -/
theorem orthogonalBilin_flip_orthogonalBilin_topDualPairing_eq_self :
    (G.orthogonalBilin (topDualPairing 𝕜 X)).orthogonalBilin (topDualPairing 𝕜 X).flip = G := by
  refine map_injective_of_injective StrongDual.toWeakDual.injective ?_
  rw [map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure,
    hG.submodule_topologicalClosure_eq]

/-- **Weak-* closed subspaces are dual spaces.** A weak-* closed subspace `G` of the dual of `X` is
isometrically the dual of the quotient of `X` by the preannihilator of `G`. -/
def dualQuotientEquivOfIsClosed :
    StrongDual 𝕜 (X ⧸ G.orthogonalBilin (topDualPairing 𝕜 X)) ≃ₗᵢ[𝕜] G :=
  (quotientDualEquivAnnihilator _).trans
    (.ofEq _ _ (G.orthogonalBilin_flip_orthogonalBilin_topDualPairing_eq_self hG))

@[simp]
theorem dualQuotientEquivOfIsClosed_apply
    (f : StrongDual 𝕜 (X ⧸ G.orthogonalBilin (topDualPairing 𝕜 X))) (x : X) :
    (G.dualQuotientEquivOfIsClosed hG f : StrongDual 𝕜 X) x = f (Submodule.Quotient.mk x) := by
  simp [dualQuotientEquivOfIsClosed]

@[simp]
theorem dualQuotientEquivOfIsClosed_symm_apply_mk (g : G) (x : X) :
    (G.dualQuotientEquivOfIsClosed hG).symm g (Submodule.Quotient.mk x) =
      (g : StrongDual 𝕜 X) x := by
  rw [← dualQuotientEquivOfIsClosed_apply G hG, LinearIsometryEquiv.apply_symm_apply]

end Quotient

end Submodule

namespace LinearIsometry

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] (e : W →ₗᵢ[𝕜] StrongDual 𝕜 X)

/-- The preannihilator of the range of `e` consists of the `x` with `e w x = 0` for all `w`. -/
private theorem orthogonalBilin_range_eq_ker_flip :
    (LinearMap.range e.toLinearMap).orthogonalBilin (topDualPairing 𝕜 X) =
      LinearMap.ker e.toContinuousLinearMap.flip.toLinearMap := by
  ext x
  rw [Submodule.mem_orthogonalBilin, LinearMap.mem_ker]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun w ↦ h _ ⟨w, rfl⟩, ?_⟩
  rintro h _ ⟨w, rfl⟩
  exact DFunLike.congr_fun h w

variable (he : IsClosed (Set.range fun w ↦ StrongDual.toWeakDual (e w)))

include he

/-- `W` is the dual of `X` modulo the kernel of `x ↦ (w ↦ e w x)`. -/
private theorem exists_dual_quotient_ker_flip_equiv :
    ∃ e' : StrongDual 𝕜 (X ⧸ LinearMap.ker e.toContinuousLinearMap.flip.toLinearMap) ≃ₗᵢ[𝕜] W,
      ∀ x, e'.functionalOfDual (Submodule.Quotient.mk x) = e.toContinuousLinearMap.flip x := by
  have hG : IsClosed ((LinearMap.range e.toLinearMap).map StrongDual.toWeakDual.toLinearMap :
      Set (WeakDual 𝕜 X)) := by
    convert he
    ext
    simp
  rw [← orthogonalBilin_range_eq_ker_flip]
  refine ⟨((Submodule.dualQuotientEquivOfIsClosed _ hG).trans e.equivRange.symm), fun x ↦ ?_⟩
  ext w
  simp [← Submodule.dualQuotientEquivOfIsClosed_apply _ hG]

/-- **Preduals of weak-* closed subspaces.** Let `e` be a linear isometry of `W` onto a weak-*
closed subspace of the dual of a Banach space `X`. Then the functionals `w ↦ e w x` on `W`, for
`x : X`, form a predual of `W`. -/
theorem isPredual_range_flip [CompleteSpace X] :
    (LinearMap.range e.toContinuousLinearMap.flip.toLinearMap).IsPredual := by
  obtain ⟨e', h⟩ := e.exists_dual_quotient_ker_flip_equiv he
  convert e'.isPredual_range_functionalOfDual using 1
  ext χ
  simp only [LinearMap.mem_range, (Submodule.mkQ_surjective _).exists]
  exact exists_congr fun x ↦ by simp [h]

/-- If `e` is a linear isometry of `W` onto a weak-* closed subspace of the dual of `X`, then the
functionals `w ↦ e w x` on `W`, for `x : X`, form a space that is isometrically the quotient of `X`
by the `x` with `e w x = 0` for all `w`. -/
def quotientKerFlipEquiv :
    (X ⧸ LinearMap.ker e.toContinuousLinearMap.flip.toLinearMap) ≃ₗᵢ[𝕜]
      LinearMap.range e.toContinuousLinearMap.flip.toLinearMap where
  toLinearEquiv := LinearMap.quotKerEquivRange _
  norm_map' x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨e', h⟩ := e.exists_dual_quotient_ker_flip_equiv he
    exact (congrArg norm (h x)).symm.trans (e'.norm_functionalOfDual _)

@[simp]
theorem coe_quotientKerFlipEquiv_mk (x : X) :
    (e.quotientKerFlipEquiv he (Submodule.Quotient.mk x) : StrongDual 𝕜 W) =
      e.toContinuousLinearMap.flip x :=
  (rfl)

end LinearIsometry

namespace Submodule

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Submodule 𝕜 (StrongDual 𝕜 V)}

/-- If `P` is a predual of `V` and the subspace `W` of `V` is closed for pointwise convergence on
`P`, then the restrictions to `W` of the functionals in `P` form a predual of `W`. -/
theorem IsPredual.map_precomp_subtypeL (hP : P.IsPredual) (W : Submodule 𝕜 V)
    (hW : IsClosed ((fun v ↦ StrongDual.toWeakDual (P.evalOn v)) '' W)) :
    (P.map (W.subtypeL.precomp 𝕜).toLinearMap).IsPredual := by
  have : CompleteSpace P := hP.isClosed.completeSpace_coe
  let e : W →ₗᵢ[𝕜] P.SubspaceDual :=
    ⟨P.evalOn.toLinearMap ∘ₗ W.subtype, fun w ↦ hP.norm_evalOn w⟩
  convert e.isPredual_range_flip (by rwa [Set.image_eq_range] at hW)
  ext χ
  have h (φ : P) (w : W) : e w φ = (φ : StrongDual 𝕜 V) w := P.evalOn_apply w φ
  simp [h, ContinuousLinearMap.ext_iff]

end Submodule
