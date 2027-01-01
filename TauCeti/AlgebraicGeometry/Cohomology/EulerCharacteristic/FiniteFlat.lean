/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Roof
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.ProjectionFormula
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Tensor
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Local
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Euler characteristics of pullbacks along finite flat morphisms

Let `f : X ⟶ Y` be a finite flat morphism of degree `n` over a field `k`, with `Y` proper over `k`.
If `f^* f_* 𝒪_X` is a free sheaf, for instance if `f` is a torsor under a finite group scheme over
`k`, then `χ(X, f^* M) = n · χ(Y, M)` for every coherent `𝒪_Y`-module `M`. Without the freeness
this fails: a double cover of the projective line by an elliptic curve has `χ(X, 𝒪_X) = 0`.

By the projection formula `χ(X, f^* M) = χ(Y, f_* 𝒪_X ⊗ M)`, and `E = f_* 𝒪_X` is a vector bundle of
rank `n` with `E ⊗ E ≅ f_* f^* E ≅ f_* 𝒪_X^n ≅ 𝒪_Y^n ⊗ E`. So the statement is about a vector bundle
`E` of constant rank `n` with `E ⊗ E ≅ 𝒪_Y^n ⊗ E`: for such an `E`, `χ(Y, E ⊗ M) = n · χ(Y, M)`.
This formula holds for `E ⊗ M` in the place of `M`, as `E ⊗ E ⊗ M ≅ 𝒪_Y^n ⊗ E ⊗ M`. The module
`E ⊗ M` is isomorphic to `𝒪_Y^n ⊗ M` near any point of the support of `M`. The difference between
the two consists of coherent modules with smaller support, for which the formula is known by
Noetherian induction. Hence it holds for `𝒪_Y^n ⊗ M`, and so for `M` if `n ≠ 0`; for `n = 0` the
bundle `E` is zero.

All statements are proved for the twists by the class of a line bundle on `Y`; the class `1` gives
the Euler characteristics themselves.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.twistedEulerChar_tensor_of_tensor_self_iso`:
  `χ(Y, E ⊗ M) = n · χ(Y, M)` for a vector bundle `E` of rank `n` with `E ⊗ E ≅ 𝒪_Y^n ⊗ E`.
* `AlgebraicGeometry.Scheme.Hom.twistedEulerChar_pullback_of_pullback_pushforward_unit_iso_free`:
  `χ(X, f^* M) = n · χ(Y, M)` for a finite flat morphism `f` of degree `n` with `f^* f_* 𝒪_X` free.

## References

* D. Mumford, *Abelian Varieties*, §12, Theorem 2, for the quotient by a finite group scheme acting
  freely.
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

namespace AlgebraicGeometry.Scheme.Hom

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- **The Euler characteristic of a pullback along a finite flat morphism.** Let `f : X ⟶ Y` be a
finite flat morphism of constant degree `n` over a field, with `Y` proper, such that
`f^* f_* 𝒪_X ≅ 𝒪_X^n`. Then `χ(X, f^* (M ⊗ c)) = n · χ(Y, M ⊗ c)` for every coherent `𝒪_Y`-module
`M` and every line-bundle class `c` on `Y`.

The degree has to be prescribed on all of `Y`: over the points outside the image of `f` the
isomorphism says nothing, and for `X = ∅` it exists for every `n`. -/
theorem twistedEulerChar_pullback_of_pullback_pushforward_unit_iso_free {n : ℕ}
    (hf : ∀ y, f.finrank y = n)
    (e : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))) ≅
      FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin n)))
    (M : Y.Modules) [M.IsFinitePresentation] (c : LineBundleClass Y) :
    Modules.twistedEulerChar k ((Modules.pullback f).obj M) (LineBundleClass.pullback f c) =
      n * Modules.twistedEulerChar k M c := by
  let E : FiniteLocallyFreeSheaf.FixedRank Y n :=
    ⟨(FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)),
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).mpr fun y ↦
        (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply f y).trans (hf y)⟩
  let F := FiniteLocallyFreeSheaf.free Y (ULift.{u} (Fin n))
  have hE : E.obj.obj = (Modules.pushforward f).obj (𝟙_ X.Modules) := by
    rw [FiniteLocallyFreeSheaf.pushforward_obj_obj, ObjectProperty.tensorUnit_obj]
  -- `E ⊗ E ≅ f_* (f^* E) ≅ f_* (f^* 𝒪_Y^n) ≅ 𝒪_Y^n ⊗ E` by the projection formula.
  let e' : E.obj.obj ⊗ E.obj.obj ≅ F.obj ⊗ E.obj.obj :=
    whiskerLeftIso _ (eqToIso hE) ≪≫ FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E.obj ≪≫
      (Modules.pushforward f).mapIso (eqToIso (ObjectProperty.ι_obj _).symm ≪≫
        (Modules.isFiniteLocallyFree X).ι.mapIso
          (e ≪≫ (FiniteLocallyFreeSheaf.pullbackFreeIso f _).symm) ≪≫
        eqToIso (ObjectProperty.ι_obj _)) ≪≫
      (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f F).symm ≪≫
      whiskerLeftIso _ (eqToIso hE.symm)
  -- `f_* (f^* M) ≅ M ⊗ f_* 𝒪_X ≅ E ⊗ M`, again by the projection formula.
  let i : (Modules.pushforward f).obj ((Modules.pullback f).obj M) ≅ E.obj.obj ⊗ M :=
    (Modules.pushforward f).mapIso (ρ_ _).symm ≪≫
      (asIso (f.tensorPushforwardHom M (𝟙_ X.Modules))).symm ≪≫ β_ _ _ ≪≫
      whiskerRightIso (eqToIso hE.symm) M
  rw [← f.twistedEulerChar_pushforward_of_isAffineHom k, Modules.twistedEulerChar_congr i,
    Modules.twistedEulerChar_tensor_of_tensor_self_iso k E e']

end AlgebraicGeometry.Scheme.Hom

end
