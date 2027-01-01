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

In particular, if `P` is a predual of `V` and `i` is a linear isometry of `W` into `V` whose range
is closed for pointwise convergence on `P`, then the functionals `φ ∘ i`, for `φ` in `P`, form a
predual of `W` (`Submodule.IsPredual.map_precomp`). For a subspace `W` of `V` these are the
restrictions to `W`.

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998, §2.6.
* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971.
* J. Loreaux, [LeanOA](https://github.com/j-loreaux/LeanOA), `LeanOA/Ultraweak/ClosedSubspace.lean`,
  an earlier formalization of the duality between a weak-* closed subspace and the quotient by its
  preannihilator. No code of it is used here.
-/

public section

noncomputable section

open NormedSpace

namespace Submodule

variable {𝕜 : Type*} [RCLike 𝕜]

section Quotient

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  (G : Submodule 𝕜 (StrongDual 𝕜 X))
  (hG : IsClosed (G.map StrongDual.toWeakDual.toLinearMap : Set (WeakDual 𝕜 X)))

/-- **Weak-* closed subspaces are dual spaces.** A weak-* closed subspace `G` of the dual of `X` is
isometrically the dual of the quotient of `X` by the preannihilator of `G`. -/
def dualQuotientEquivOfIsClosed :
    StrongDual 𝕜 (X ⧸ G.orthogonalBilin (topDualPairing 𝕜 X)) ≃ₗᵢ[𝕜] G :=
  (quotientDualEquivAnnihilator _).trans
    (.ofEq _ _ (orthogonalBilin_flip_orthogonalBilin_topDualPairing_eq_self hG))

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
  have hker : (LinearMap.range e.toLinearMap).orthogonalBilin (topDualPairing 𝕜 X) =
      LinearMap.ker e.toContinuousLinearMap.flip.toLinearMap := by
    rw [← e.toLinearMap_toContinuousLinearMap,
      e.toContinuousLinearMap.orthogonalBilin_range_topDualPairing_eq_ker_flip]
  rw [← hker]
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
    rw [Submodule.mkQ_apply, ← Submodule.norm_coe, LinearMap.quotKerEquivRange_apply_mk,
      ContinuousLinearMap.coe_coe, ← h, e'.norm_functionalOfDual]

@[simp]
theorem coe_quotientKerFlipEquiv_mk (x : X) :
    (e.quotientKerFlipEquiv he (Submodule.Quotient.mk x) : StrongDual 𝕜 W) =
      e.toContinuousLinearMap.flip x := by
  rw [quotientKerFlipEquiv, LinearIsometryEquiv.coe_mk, LinearMap.quotKerEquivRange_apply_mk,
    ContinuousLinearMap.coe_coe]

/-- The functional `w ↦ e w x` corresponds to the class of `x`. -/
@[simp]
theorem quotientKerFlipEquiv_symm_apply_mk (x : X)
    (hx : e.toContinuousLinearMap.flip x ∈
      LinearMap.range e.toContinuousLinearMap.flip.toLinearMap) :
    (e.quotientKerFlipEquiv he).symm ⟨e.toContinuousLinearMap.flip x, hx⟩ =
      Submodule.Quotient.mk x := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact Subtype.ext (e.coe_quotientKerFlipEquiv_mk he x).symm

end LinearIsometry

namespace Submodule

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {P : Submodule 𝕜 (StrongDual 𝕜 V)}

/-- If `P` is a predual of `V` and `i` is a linear isometry of `W` into `V` whose range is closed
for pointwise convergence on `P`, then the functionals `φ ∘ i`, for `φ` in `P`, form a predual of
`W`. For a subspace `W` of `V` and `i = W.subtypeₗᵢ` these are the restrictions to `W`. -/
theorem IsPredual.map_precomp (hP : P.IsPredual) (i : W →ₗᵢ[𝕜] V)
    (hi : IsClosed (Set.range fun w ↦ StrongDual.toWeakDual (P.evalOn (i w)))) :
    (P.map (i.toContinuousLinearMap.precomp 𝕜).toLinearMap).IsPredual := by
  have : CompleteSpace P := hP.isClosed.completeSpace_coe
  let e : W →ₗᵢ[𝕜] P.SubspaceDual :=
    ⟨P.evalOn.toLinearMap ∘ₗ i.toLinearMap, fun w ↦ by simpa using hP.norm_evalOn (i w)⟩
  have he (w : W) : e w = P.evalOn (i w) := by simp [e]
  convert e.isPredual_range_flip (by simpa only [he] using hi)
  ext χ
  simp [he, ContinuousLinearMap.ext_iff]

end Submodule
