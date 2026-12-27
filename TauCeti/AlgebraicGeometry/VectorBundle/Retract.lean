/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Retract closure and local summand characterization of finite locally free sheaves

Quasicoherent `𝒪_X`-modules are stable under retracts because they are closed under ambient
kernels (`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_isClosedUnderKernels`).

Combined with the affine-open criterion
(`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen`), retract closure
passes to finite locally free sheaves: a retract of a finite locally free sheaf is quasi-coherent,
and over every affine open `U` its module of sections is a retract of a finitely generated
projective `Γ(X, U)`-module, hence again finitely generated and projective
(`AlgebraicGeometry.Scheme.Modules.isStableUnderRetracts_isFiniteLocallyFree`).

This yields the Thomason–Trobaugh pointwise local summand characterization of finite local
freeness on a scheme `X` (`isFiniteLocallyFree_iff_forall_exists_retract_free`): `M` is finite
locally free if and only if every point of `X` has an open neighborhood on which `M` is a retract
(direct summand) of a finite free sheaf.

Retract closure also allows vector bundles to be cancelled from tensor products: if `E` is a vector
bundle of nowhere vanishing rank and `E ⊗ M` is a vector bundle, then so is `M`, because locally the
structure sheaf is a direct summand of `E`. If `E ⊗ M` has the same rank as `E`, then `M` is
invertible.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isStableUnderRetracts_isFiniteLocallyFree`: finite local
  freeness is closed under retracts;
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_forall_exists_retract_free`: pointwise
  local characterization by retracts of finite free sheaves;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isFiniteLocallyFree_of_tensor` and
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isInvertible_of_rank_tensor_eq`: cancellation of
  a vector bundle of nowhere vanishing rank from a tensor product.

## References

* [The Stacks Project, Tag 0BCI](https://stacks.math.columbia.edu/tag/0BCI)
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Definition 2.2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- Finite local freeness of `𝒪_X`-modules is stable under retracts: a retract (direct summand) of
a finite locally free `𝒪_X`-module is finite locally free. -/
instance isStableUnderRetracts_isFiniteLocallyFree (X : Scheme.{u}) :
    (isFiniteLocallyFree X).IsStableUnderRetracts where
  of_retract {M N} r hN := by
    have : N.IsQuasicoherent := N.isQuasicoherent_of_isFiniteLocallyFree hN
    have : M.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_retract r this
    refine M.isFiniteLocallyFree_iff_forall_isAffineOpen.mpr fun U hU ↦ ?_
    exact TauCeti.finiteProjectiveModules_iff.mp
      ((TauCeti.finiteProjectiveModules Γ(X, U)).prop_of_retract (r.map (sectionsFunctor U))
        (TauCeti.finiteProjectiveModules_iff.mpr
          (N.isFiniteLocallyFree_iff_forall_isAffineOpen.mp hN U hU)))

/-- **Thomason–Trobaugh local summand characterization** (TT 2.2.2): an `𝒪_X`-module is finite
locally free if and only if every point of `X` has an open neighborhood over which it is a retract
(direct summand) of a finite free sheaf. -/
theorem isFiniteLocallyFree_iff_forall_exists_retract_free {X : Scheme.{u}} (M : X.Modules) :
    isFiniteLocallyFree X M ↔
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
        ∃ I : Type u, Finite I ∧ Nonempty (Retract (M.restrict U.ι) (SheafOfModules.free I)) := by
  constructor
  · intro hM x
    obtain ⟨U, hxU, I, hI, ⟨e⟩⟩ := (isFiniteLocallyFree_iff_forall_exists_iso_free M).mp hM x
    exact ⟨U, hxU, I, hI, ⟨Retract.ofIso e⟩⟩
  · intro h
    refine isFiniteLocallyFree_of_forall_exists_open M fun x ↦ ?_
    obtain ⟨U, hxU, I, hI, ⟨r⟩⟩ := h x
    exact ⟨U, hxU,
      (isFiniteLocallyFree U.toScheme).prop_of_retract r (isFiniteLocallyFree_free U.toScheme I)⟩

end

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

open _root_.AlgebraicGeometry.Scheme.Modules

noncomputable section

/-- If `E` is a finite locally free sheaf of nowhere vanishing rank and `E ⊗ M` is finite locally
free, then `M` is finite locally free. -/
theorem isFiniteLocallyFree_of_tensor {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ x, E.rank x ≠ 0) {M : X.Modules} (h : isFiniteLocallyFree X (E.obj ⊗ M)) :
    isFiniteLocallyFree X M := by
  refine isFiniteLocallyFree_of_forall_exists_open M fun x ↦ ?_
  obtain ⟨U, hxU, I, _, ⟨e⟩⟩ :=
    (isFiniteLocallyFree_iff_forall_exists_iso_free E.obj).mp E.property x
  let F := Scheme.Modules.pullback U.ι
  let e' : F.obj E.obj ≅ SheafOfModules.free I :=
    ((restrictFunctorIsoPullback U.ι).app E.obj).symm ≪≫ e
  -- The local basis of `E` is nonempty, since `E` has nonzero rank at `x`.
  obtain ⟨i⟩ : Nonempty I := by
    by_contra hI'
    rw [not_nonempty_iff] at hI'
    have hz := (isZero_obj_iff_forall_rank_eq_zero
      ⟨F.obj E.obj, isFiniteLocallyFree_pullback U.ι E.property⟩).mp
        ((TauCeti.SheafOfModules.isZero_free I).of_iso e') ⟨x, hxU⟩
    exact hE x ((rank_mk_pullback_obj_apply U.ι E _ ⟨x, hxU⟩).symm.trans hz)
  -- Hence the structure sheaf is a direct summand of `E` near `x`, and `M` is one of `E ⊗ M`.
  let c := SheafOfModules.isColimitFreeCofan (R := U.toScheme.ringCatSheaf) I
  let r : Retract (SheafOfModules.unit U.toScheme.ringCatSheaf) (SheafOfModules.free I) :=
    { i := SheafOfModules.ιFree i
      r := Cofan.IsColimit.desc c fun _ ↦ 𝟙 _
      retract := Cofan.IsColimit.fac c _ i }
  let r' : Retract (𝟙_ U.toScheme.Modules) (F.obj E.obj) := r.trans (Retract.ofIso e'.symm)
  refine ⟨U, hxU, (isFiniteLocallyFree U.toScheme).prop_of_iso
    (λ_ _ ≪≫ ((restrictFunctorIsoPullback U.ι).app M).symm) ?_⟩
  refine (isFiniteLocallyFree U.toScheme).prop_of_retract (r'.map (tensorRight (F.obj M))) ?_
  exact (isFiniteLocallyFree U.toScheme).prop_of_iso (Functor.Monoidal.μIso F E.obj M).symm
    (isFiniteLocallyFree_pullback U.ι h)

/-- If `E` is a finite locally free sheaf of nowhere vanishing rank and `E ⊗ M` is finite locally
free of the same rank as `E`, then `M` is invertible. -/
theorem isInvertible_of_rank_tensor_eq {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ x, E.rank x ≠ 0) {M : X.Modules} (h : isFiniteLocallyFree X (E.obj ⊗ M))
    (hr : ∀ x, rank ⟨_, h⟩ x = E.rank x) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
  refine (isInvertible_iff_forall_rank_eq_one ⟨M, E.isFiniteLocallyFree_of_tensor hE h⟩).mpr
    fun x ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hE x)) ?_
  rw [← rank_tensor_apply, mul_one]
  -- The tensor product of finite locally free sheaves is that of the underlying modules.
  exact hr x

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
