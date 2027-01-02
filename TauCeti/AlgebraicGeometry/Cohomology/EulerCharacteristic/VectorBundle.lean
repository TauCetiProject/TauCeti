/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Roof
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Tensor
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Local

/-!
# Euler characteristics of twists by a vector bundle that trivialises itself

Let `X` be a proper scheme over a field and `E` a vector bundle of constant rank `n` on `X` with
`E ⊗ E ≅ 𝒪_X^n ⊗ E`. Then `χ(X, E ⊗ M) = n · χ(X, M)` for every coherent `𝒪_X`-module `M`.

This formula holds for `E ⊗ M` in the place of `M`, as `E ⊗ E ⊗ M ≅ 𝒪_X^n ⊗ E ⊗ M`. The module
`E ⊗ M` is isomorphic to `𝒪_X^n ⊗ M` near any point of the support of `M`. The difference between
the two consists of coherent modules with smaller support, for which the formula is known by
Noetherian induction. Hence it holds for `𝒪_X^n ⊗ M`, and so for `M` if `n ≠ 0`; for `n = 0` the
bundle `E` is zero.

The statement is proved for the twists by the class of a line bundle on `X`; the class `1` gives the
Euler characteristics themselves. It is applied to the direct image of the structure sheaf along a
finite flat morphism in `TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteFlat`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.twistedEulerChar_tensor_of_tensor_self_iso`:
  `χ(X, E ⊗ M) = n · χ(X, M)` for a vector bundle `E` of rank `n` with `E ⊗ E ≅ 𝒪_X^n ⊗ E`.

## References

* D. Mumford, *Abelian Varieties*, §12, Theorem 2, where `E` is the direct image of the structure
  sheaf along the quotient by a finite group scheme acting freely.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- If twisting by a vector bundle `E` multiplies the Euler characteristics of the kernel and of the
cokernel of `φ : M ⟶ N` by `n`, it does so for `M` exactly when it does so for `N`. -/
private theorem twistedEulerChar_tensor_eq_mul_iff (E : FiniteLocallyFreeSheaf X) (n : ℤ)
    (c : LineBundleClass X) {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
    (φ : M ⟶ N)
    (hK : twistedEulerChar k (E.obj ⊗ kernel φ) c = n * twistedEulerChar k (kernel φ) c)
    (hC : twistedEulerChar k (E.obj ⊗ cokernel φ) c = n * twistedEulerChar k (cokernel φ) c) :
    twistedEulerChar k (E.obj ⊗ M) c = n * twistedEulerChar k M c ↔
      twistedEulerChar k (E.obj ⊗ N) c = n * twistedEulerChar k N c := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  refine Hom.iff_of_kernel_of_cokernel
    (fun P ↦ twistedEulerChar k (E.obj ⊗ P) c = n * twistedEulerChar k P c)
    (fun S hS _ _ _ ↦ ?_) φ hK hC
  have h₁ := twistedEulerChar_eq_add k hS c
  have : (S.map (tensorLeft E.obj)).X₁.IsFinitePresentation := by
    simpa only [ShortComplex.map_X₁, curriedTensor_obj_obj] using
      isFinitePresentation_tensorObj X E.obj S.X₁
  have : (S.map (tensorLeft E.obj)).X₂.IsFinitePresentation := by
    simpa only [ShortComplex.map_X₂, curriedTensor_obj_obj] using
      isFinitePresentation_tensorObj X E.obj S.X₂
  have h₂ := twistedEulerChar_eq_add k (shortExact_map_tensorLeft E.obj hS) c
  simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
    curriedTensor_obj_obj] at h₂
  simp only [h₁, h₂, mul_add]
  exact ⟨by lia, by lia, by lia⟩

/-- The step of the induction for `twistedEulerChar_tensor_of_tensor_self_iso`, for a set `T` and a
point `ξ` of `X`: if twisting by `E` multiplies by `n` the Euler characteristics of the coherent
modules supported in `T` with vanishing stalk at `ξ`, then it does so for `E ⊗ M` exactly when it
does so for `𝒪_X^n ⊗ M`, for `M` coherent and supported in `T`. -/
private theorem twistedEulerChar_tensor_tensor_eq_mul_iff {n : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X n) (c : LineBundleClass X) (T : Set X) (ξ : X)
    (hsmall : ∀ (N : X.Modules) [N.IsFinitePresentation],
      {x : X | Nontrivial (N.presheaf.stalk x)} ⊆ T → Subsingleton (N.presheaf.stalk ξ) →
        twistedEulerChar k (E.obj.obj ⊗ N) c = n * twistedEulerChar k N c)
    (M : X.Modules) [M.IsFinitePresentation]
    (hM : {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T) :
    let F := (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin n))).obj
    twistedEulerChar k (E.obj.obj ⊗ E.obj.obj ⊗ M) c =
        n * twistedEulerChar k (E.obj.obj ⊗ M) c ↔
      twistedEulerChar k (E.obj.obj ⊗ F ⊗ M) c = n * twistedEulerChar k (F ⊗ M) c := by
  intro F
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : (E.obj.obj ⊗ M : X.Modules).IsFinitePresentation := isFinitePresentation_tensorObj X _ _
  have : (F ⊗ M : X.Modules).IsFinitePresentation := isFinitePresentation_tensorObj X _ _
  have hT (G : X.Modules) : {x : X | Nontrivial ((G ⊗ M).presheaf.stalk x)} ⊆ T :=
    (setOf_nontrivial_stalk_tensor_subset G M).trans (Set.inter_subset_right.trans hM)
  -- Near `ξ`, the modules `E ⊗ M` and `𝒪_X^n ⊗ M` are isomorphic, so they are linked by a roof
  -- whose kernels and cokernels are supported in `T` and vanish at `ξ`.
  obtain ⟨U, hξU, ⟨i⟩⟩ :=
    E.obj.exists_mem_nonempty_restrict_tensor_iso ξ M (E.rank_apply ξ)
  obtain ⟨H, _, f, g, ⟨hKf, hCf⟩, hKg, hCg⟩ := exists_roof_kernel_cokernel_of_restrict_iso
    (fun N ↦ twistedEulerChar k (E.obj.obj ⊗ N) c = n * twistedEulerChar k N c)
    hsmall (hT _) (hT _) U.ι (by rwa [Scheme.Opens.opensRange_ι]) i
  exact (twistedEulerChar_tensor_eq_mul_iff k E.obj n c f hKf hCf).symm.trans
    (twistedEulerChar_tensor_eq_mul_iff k E.obj n c g hKg hCg)

/-- The Noetherian induction for `twistedEulerChar_tensor_of_tensor_self_iso`, for modules supported
in a closed subset `T`. -/
private theorem twistedEulerChar_tensor_of_tensor_self_iso_of_subset {n : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X n)
    (e : E.obj.obj ⊗ E.obj.obj ≅
      (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin n))).obj ⊗ E.obj.obj)
    (c : LineBundleClass X) (T : Closeds X) (M : X.Modules) [M.IsFinitePresentation]
    (hM : {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T) :
    twistedEulerChar k (E.obj.obj ⊗ M) c = n * twistedEulerChar k M c := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h : IsZero ((tensorRight M).obj E.obj.obj) := (tensorRight M).map_isZero
      ((FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero E.obj).mpr E.rank_apply)
    rw [Functor.flip_obj_obj, curriedTensor_obj_obj] at h
    rw [twistedEulerChar_of_isZero k h, Nat.cast_zero, zero_mul]
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  induction T using WellFoundedLT.induction generalizing M with | _ T ih => ?_
  by_cases hM0 : IsZero M
  · have h := (tensorLeft E.obj.obj).map_isZero hM0
    rw [curriedTensor_obj_obj] at h
    rw [twistedEulerChar_of_isZero k hM0, twistedEulerChar_of_isZero k h, mul_zero]
  obtain ⟨ξ, hξ⟩ : ∃ ξ, Nontrivial (M.presheaf.stalk ξ) := by
    simpa [isZero_iff_forall_subsingleton_stalk, not_subsingleton_iff_nontrivial] using hM0
  let F := (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin n))).obj
  have hF (N : X.Modules) : twistedEulerChar k (F ⊗ N) c = n * twistedEulerChar k N c := by
    simpa only [Fintype.card_ulift, Fintype.card_fin] using
      twistedEulerChar_free_tensor k (ULift.{u} (Fin n)) N c
  have h := twistedEulerChar_tensor_tensor_eq_mul_iff k E c T ξ (fun N _ hN hξN ↦ by
    obtain ⟨T', hT', hNT'⟩ := N.exists_closeds_lt_of_subsingleton_stalk
      (fun U ↦ N.finite_sections_of_isAffineOpen U U.property) (hM hξ) hN hξN
    exact ih T' hT' N hNT') M hM
  -- The formula holds for `E ⊗ M` because `E ⊗ E ≅ 𝒪_X^n ⊗ E`, hence for `𝒪_X^n ⊗ M`.
  have h₁ : twistedEulerChar k (E.obj.obj ⊗ F ⊗ M) c = n * twistedEulerChar k (F ⊗ M) c :=
    h.mp <| (twistedEulerChar_congr ((α_ _ _ _).symm ≪≫ whiskerRightIso e M ≪≫ α_ _ _ _) c).trans
      (hF _)
  have h₂ : twistedEulerChar k (E.obj.obj ⊗ F ⊗ M) c =
      n * twistedEulerChar k (E.obj.obj ⊗ M) c :=
    (twistedEulerChar_congr ((α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) M ≪≫ α_ _ _ _) c).trans
      (hF _)
  rw [h₂, hF] at h₁
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) h₁

/-- **Twisting by a vector bundle that trivialises itself.** Let `X` be a proper scheme over a field
and `E` a vector bundle of constant rank `n` on `X` with `E ⊗ E ≅ 𝒪_X^n ⊗ E`. Then
`χ(X, E ⊗ M ⊗ c) = n · χ(X, M ⊗ c)` for every coherent `𝒪_X`-module `M` and every line-bundle class
`c`. The isomorphism is needed: the line bundle `E = 𝒪(1)` on the projective line has `χ(E) = 2` and
`χ(𝒪) = 1`. -/
theorem twistedEulerChar_tensor_of_tensor_self_iso {n : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X n)
    (e : E.obj.obj ⊗ E.obj.obj ≅
      (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin n))).obj ⊗ E.obj.obj)
    (M : X.Modules) [M.IsFinitePresentation] (c : LineBundleClass X) :
    twistedEulerChar k (E.obj.obj ⊗ M) c = n * twistedEulerChar k M c :=
  twistedEulerChar_tensor_of_tensor_self_iso_of_subset k E e c ⊤ M (Set.subset_univ _)

end AlgebraicGeometry.Scheme.Modules

end
