/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Transpose
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Transpose
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Pushforward
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.RelativeDuality
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Chart
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

/-!
# Relative Serre duality for a projective bundle

Let `E` be a vector bundle on an arbitrary scheme `S` and `π : P(E) ⟶ S` its projective bundle. Let
`q ≥ 1`, `a ≥ 0` and `a + m = -(q + 1)`, and let `T` be a vector bundle on `S` with an isomorphism
`T ≅ π_* 𝒪(a)`. Tensor evaluation `π^* T ⟶ 𝒪(a)` with the identity on `𝒪(m)`, then multiply
the twists. The resulting pairing has transpose

`R^q π_* 𝒪(m) ⟶ Tᵛ ⊗ R^q π_* 𝒪(-(q + 1))`,

and this file proves that it is an isomorphism. For `E` of constant rank `r ≥ 2` and `q = r - 1`
this is relative Serre duality, up to the identification of `R^{r-1} π_* 𝒪(-r)`. The rank of `E` may
vary: where it is not `q + 1`, both sides vanish. We only treat positive degrees.

The morphism is `Scheme.Hom.higherDirectImageTranspose`. It is defined on `S` without
choosing frames, so nothing has to be glued. By flat base change, whether it is an isomorphism can
be checked on the charts `Proj (Sym Γ(E, U))` of `P(E)` over affine opens `U` of `S` on which `E` is
free. The criterion is
`CommSq.isIso_pullback_map_higherDirectImageTranspose_evaluationPairing_iff`. In rank `q + 1` we
apply `Module.Basis.isIso_higherDirectImageTranspose_evaluationPairing` on each such chart.

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle`:

* `isIso_higherDirectImageTranspose_evaluationPairing`: the duality morphism is an isomorphism. Here
  `𝒪(a)` and `𝒪(m)` may be replaced by isomorphic sheaves, and the multiplication by any
  isomorphism from their tensor product.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* III₁, Publ. Math. IHÉS 11
  (1961), Proposition 2.1.15 for the reduction to an affine base, and Remarque 2.1.16 (ii) for
  duality on a projective bundle of constant rank. There the pairing is the cup product with values
  in `R^{r-1} π_* ω ≅ 𝒪` for `ω = π^*(det E)(-r)`. Here `R^{r-1} π_* 𝒪(-r)` is not identified with
  `(det E)ᵛ`, and the morphism is not compared with the transpose of the cup product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

variable {S : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)

/-- **Relative Serre duality for a projective bundle.** Let `E` be a vector bundle on `S` and
`π : P(E) ⟶ S`. Let `q ≥ 1`, `a ≥ 0` and `a + m = -(q + 1)`. Let `Q ≅ 𝒪(a)`, `A ≅ 𝒪(m)` and
`μ : Q ⊗ A ≅ L`, and let `T` be a vector bundle with an isomorphism `t : T ⟶ π_* Q`. Then the
pairing `π^* T ⊗ A ⟶ L` obtained by tensoring the adjoint `π^* T ⟶ Q` of `t` with the identity
on `A` and composing with `μ` has invertible transpose
`R^q π_* A ⟶ Tᵛ ⊗ R^q π_* L`. -/
theorem isIso_higherDirectImageTranspose_evaluationPairing {q a : ℕ} (hq : q ≠ 0) {m : ℤ}
    (hm : (a : ℤ) + m = -(q + 1)) (T : FiniteLocallyFreeSheaf S)
    {A Q L : (projectiveBundle S E.obj).Modules} (eQ : Q ≅ (twistingSheaf S E.obj a).obj)
    (eA : A ≅ (twistingSheaf S E.obj m).obj) (μ : Q ⊗ A ≅ L)
    (t : T.obj ⟶ (Scheme.Modules.pushforward (projection S E.obj)).obj Q) [IsIso t] :
    IsIso (higherDirectImageTranspose (projection S E.obj) T
      ((pullbackCompιIso _).hom.app T ▷ A ≫ evaluationPairing _ t μ.hom) q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  let eL : L ≅ (twistingSheaf S E.obj (a + m)).obj :=
    μ.symm ≪≫ (eQ ⊗ᵢ eA) ≪≫ twistingSheafObjTensorIso S E.obj rfl
  have qc {F : (projectiveBundle S E.obj).Modules} {n : ℤ}
      (e : F ≅ (twistingSheaf S E.obj n).obj) : F.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (projectiveBundle S E.obj).ringCatSheaf).prop_of_iso e.symm
      inferInstance
  have := qc eQ
  have := qc eA
  have := qc eL
  obtain ⟨U, hU, hcover, hb⟩ := E.exists_isAffineOpen_iSup_eq_top_basis_sections
  refine (Scheme.Modules.isIso_iff_of_isOpenCover_opensRange (fun x ↦ (hU x).fromSpec)
    (by simpa only [IsAffineOpen.opensRange_fromSpec] using
      TopologicalSpace.IsOpenCover.mk hcover) _).mpr fun x ↦ ?_
  -- Over `U x`, the bundle is the projective space of the free module `Γ(E, U x)`.
  let v := projectionChart (E := E.obj) (hU x)
  have H : IsPullback v (Proj (homogeneousSubmodule Γ(S, U x)
      ((Scheme.Modules.sectionsFunctor (U x)).obj E.obj)) ↘ Spec (.of Γ(S, U x)))
      (projection S E.obj) (hU x).fromSpec := by
    rw [over_eq_projToSpec]
    exact isPullback_projectionChart (hU x)
  let e {F : (projectiveBundle S E.obj).Modules} {n : ℤ} (i : F ≅ (twistingSheaf S E.obj n).obj) :=
    (Scheme.Modules.pullback v).mapIso i ≪≫ pullbackProjectionChartTwistingSheafIso (hU x) n
  have := H.isIso_higherDirectImageBaseChange_app (n + 1) A
  have := H.isIso_higherDirectImageBaseChange_app (n + 1)
    ((dual ((FiniteLocallyFreeSheaf.pullback (projection S E.obj)).obj T)).obj ⊗ L)
  rw [H.toCommSq.isIso_pullback_map_higherDirectImageTranspose_evaluationPairing_iff T]
  let b : Module.Basis (Fin (E.rank x)) Γ(S, U x)
      ((Scheme.Modules.sectionsFunctor (U x)).obj E.obj) := (hb x).some
  by_cases hr : E.rank x = n + 1 + 1
  · have := Scheme.Modules.isIso_pushforwardBaseChange_app H Q
    let t' := (pullbackCompιIso (hU x).fromSpec).hom.app T ≫
      (Scheme.Modules.pullback (hU x).fromSpec).map t ≫
        (Scheme.Modules.pushforwardBaseChange H.toCommSq).app Q
    let ν := inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback v) Q A) ≫
      (Scheme.Modules.pullback v).map μ.hom
    have : IsIso ν := by unfold ν; infer_instance
    have : IsIso t' := by unfold t'; infer_instance
    have h := b.isIso_higherDirectImageTranspose_evaluationPairing (n := n) (by simpa using hr)
      (by simp; omega) ((FiniteLocallyFreeSheaf.pullback (hU x).fromSpec).obj T)
      (e eQ) (e eA) (asIso ν) t'
    simpa only [asIso_hom, ν, t'] using h
  have hcard : Fintype.card (Fin (E.rank x)) ≠ n + 1 + 1 := by simpa using hr
  have hA := (b.isZero_higherDirectImage_twistingSheaf_of_card_ne m n.succ_pos hcard).of_iso
    (Functor.mapIso _ (e eA))
  have hL := (b.isZero_higherDirectImage_twistingSheaf_of_card_ne (a + m) n.succ_pos hcard).of_iso
    (Functor.mapIso _ (e eL))
  exact hA.isIso ((tensorLeft _).map_isZero hL) _

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
