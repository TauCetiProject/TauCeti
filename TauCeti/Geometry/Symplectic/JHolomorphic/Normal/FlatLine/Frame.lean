/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FlatLine.ZeroSection
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.FlatLine
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Frame.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Quotient.Lattice
import TauCeti.Algebra.Module.ZLattice.AddChar
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Clutching

/-!
# The zero section of a flat line as a symplectic submanifold

Let `ψ` be a unitary character of a lattice `L ⊆ ℂ`. The coupling form of the flat line
`FlatLine ψ` over the torus `ℂ / L` (`TauCeti.FlatLine.couplingForm ψ`) is the quotient of the
standard form of `ℂ × ℂ`. This file describes it along the zero section:

* its restriction to the zero section is the flat area form of `ℂ / L`;
* the zero section has a symplectic normal frame `(e 0, e 1)` with `σ(e 0, e 1) = 1`. For the
  proof, a real-linear functional `ℓ` with `ψ = exp (i ℓ)` on `L` gives a smooth trivialization of
  the flat line, and the vertical vectors with coordinates `1` and `i` in it are smooth, orthogonal
  to the zero section, and have pairing `1`.

These are the data which the symplectic neighbourhood theorem for framed submanifolds
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_mfderiv_eq_of_isNormalFamily`) compares.

## Main results

* `TauCeti.FlatLine.mfderiv_zeroSection_mk`: the differential of the zero section.
* `TauCeti.FlatLine.mpullback_zeroSection_couplingForm`: the coupling form restricts to the area
  form of the torus.
* `TauCeti.FlatLine.exists_isNormalFamily_zeroSection`: a symplectic normal frame `(e 0, e 1)` of
  the zero section with `σ(e 0, e 1) = 1`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and the flat model of their normal bundles).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Chapter 6 (symplectic fibrations and coupling forms).
-/

public section

noncomputable section

open Bundle Complex Function
open scoped Manifold ContDiff

namespace TauCeti.FlatLine

variable {L : Submodule ℤ ℂ} (ψ : AddChar L Circle) [DiscreteTopology L]

/-- The zero section is real smooth. -/
theorem contMDiff_real_zeroSection (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) n (zeroSection ψ) := by
  simpa using (contMDiff_zeroSection ψ n).restrictScalars ℝ

private theorem hasMFDerivAt_mk (p : ℂ × ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
      (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p) :=
  ((isLocalDiffeomorph_addQuotientMk (G := FlatLineLattice ψ) (M := ℂ × ℂ)
    (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞)).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt

/-- The differential of the zero section at `[z]` sends `u` to the image of `(u, 0)`. -/
theorem mfderiv_zeroSection_mk (z : ℂ) (u : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (zeroSection ψ) (Quotient.mk (AddAction.orbitRel L ℂ) z) u =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) (z, 0) (u, 0) := by
  have h₁ := ((contMDiff_real_zeroSection ψ ∞).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (L.hasMFDerivAt_orbitRelQuotient_mk z)
  have h₂ := (hasMFDerivAt_mk ψ (z, 0)).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)).hasMFDerivAt
  have h := hasMFDerivAt_unique h₁
    (h₂.congr_of_eventuallyEq (.of_forall fun z ↦ zeroSection_mk ψ z))
  -- The tangent spaces of `ℂ`, `ℂ / L` and the flat line are definitionally the model spaces `ℂ`
  -- and `ℂ × ℂ`, so `h` equates two maps `ℂ →L[ℝ] ℂ × ℂ`. At `u`, the composite differentials
  -- reduce definitionally to the two sides of the goal: the differential of `ℂ → ℂ / L` is the
  -- identity, and that of `z ↦ (z, 0)` is `u ↦ (u, 0)`. A rewrite with `h` would have to see
  -- through these composites, so `h` is evaluated at `u` instead.
  exact congrArg (fun A : ℂ →L[ℝ] ℂ × ℂ ↦ A u) h

/-- The coupling form at a point of the zero section, on the images of tangent vectors of the
cover. -/
private theorem eval₂_couplingForm_zeroSection_mk (z : ℂ) (v w : ℂ × ℂ) :
    (couplingForm ψ).eval₂ (zeroSection ψ (Quotient.mk (AddAction.orbitRel L ℂ) z))
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
          (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) (z, 0) v)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
          (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) (z, 0) w) =
      stdComplexSymplecticForm v.1 w.1 + stdComplexSymplecticForm v.2 w.2 := by
  -- The tangent spaces at the equal points `zeroSection [z]` and `[(z, 0)]` are the model space.
  have key (x y : FlatLine ψ) (h : x = y) (a b : ℂ × ℂ) :
      (couplingForm ψ).eval₂ x a b = (couplingForm ψ).eval₂ y a b := by rw [h]
  exact (key _ _ (zeroSection_mk ψ z) _ _).trans (eval₂_couplingForm_mfderiv_mk (z, 0) v w)

/-- **The coupling form restricts to the flat area form on the zero section.** -/
@[simp]
theorem mpullback_zeroSection_couplingForm :
    SmoothForm.mpullback (zeroSection ψ) (contMDiff_real_zeroSection ψ ∞) (couplingForm ψ) =
      L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm := by
  refine SmoothBundleForm.ext_eval₂ fun q u w ↦ ?_
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  rw [SmoothForm.eval₂_mpullback]
  refine (congrArg₂ _ (mfderiv_zeroSection_mk ψ z u) (mfderiv_zeroSection_mk ψ z w)).trans
    ((eval₂_couplingForm_zeroSection_mk ψ z (u, 0) (w, 0)).trans ?_)
  refine Eq.trans ?_ (L.eval₂_orbitRelQuotientSymplecticForm_mk stdComplexSymplecticForm z u w).symm
  simp

variable {ψ} {ℓ : ℂ →L[ℝ] ℝ}

/-- The vertical vector at `[(z, 0)]` with coordinate `w` in the trivialization of the flat line of
`exp (i ℓ)`. -/
private def verticalVector (h : ∀ γ, ψ γ = Circle.exp (ℓ γ)) (w : ℂ)
    (q : AddAction.orbitRel.Quotient L ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) (zeroSection ψ q) :=
  mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) (trivialization (n := ∞) ℓ h).symm (q, 0)
    ((0 : ℂ), w)

private theorem trivialization_symm_zero (h : ∀ γ, ψ γ = Circle.exp (ℓ γ))
    (q : AddAction.orbitRel.Quotient L ℂ) :
    (trivialization (n := ∞) ℓ h).symm (q, 0) = zeroSection ψ q := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  simp

private theorem verticalVector_mk (h : ∀ γ, ψ γ = Circle.exp (ℓ γ)) (w z : ℂ) :
    verticalVector h w (Quotient.mk (AddAction.orbitRel L ℂ) z) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) (z, 0)
        (0, exp (ℓ z * I) * w) := by
  -- Both sides are the differential at `v = 0` of the map `v ↦ [(z, exp (i ℓ(z)) v)]`.
  have h₁ := (((trivialization (n := ∞) ℓ h).symm.contMDiff.mdifferentiableAt
    (x := (Quotient.mk (AddAction.orbitRel L ℂ) z, 0)) (by simp)).hasMFDerivAt).comp (0 : ℂ)
      ((hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        (Quotient.mk (AddAction.orbitRel L ℂ) z) (0 : ℂ)).prodMk (hasMFDerivAt_id (0 : ℂ)))
  have hmul : HasFDerivAt (fun v : ℂ ↦ ((z, exp (ℓ z * I) * v) : ℂ × ℂ))
      ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.mul ℝ ℂ (exp (ℓ z * I)))) 0 :=
    (hasFDerivAt_const z (0 : ℂ)).prodMk (ContinuousLinearMap.mul ℝ ℂ (exp (ℓ z * I))).hasFDerivAt
  have h₀ : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
      (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) (z, exp (ℓ z * I) * 0)
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) (z, 0)) := by
    rw [mul_zero]
    exact hasMFDerivAt_mk ψ (z, 0)
  have h₂ := h₀.comp (0 : ℂ) hmul.hasMFDerivAt
  have h := hasMFDerivAt_unique h₁
    (h₂.congr_of_eventuallyEq (.of_forall fun v ↦ trivialization_symm_mk h z v))
  -- As in `mfderiv_zeroSection_mk`, the tangent spaces are definitionally the model spaces, so `h`
  -- equates two maps `ℂ →L[ℝ] ℂ × ℂ`. At `w`, the left side unfolds definitionally to
  -- `verticalVector h w [z]` (the differential of `v ↦ ([z], v)` is `w ↦ (0, w)`), and the right
  -- side to the image of `(0, exp (i ℓ(z)) w)`; so `h` is evaluated at `w` rather than rewritten.
  exact congrArg (fun A : ℂ →L[ℝ] ℂ × ℂ ↦ A w) h

private theorem contMDiff_verticalVector (h : ∀ γ, ψ γ = Circle.exp (ℓ γ)) (w : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞ fun q ↦
      (⟨zeroSection ψ q, verticalVector h w q⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (FlatLine ψ)) := by
  -- The vector `(0, w)` at `(q, 0)` depends smoothly on `q`.
  have hpair : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent ∞
      fun q : AddAction.orbitRel.Quotient L ℂ ↦
        (⟨(q, 0), ((0 : ℂ), w)⟩ : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
          (AddAction.orbitRel.Quotient L ℂ × ℂ)) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
      (M := AddAction.orbitRel.Quotient L ℂ) (M' := ℂ)).comp
      ((contMDiff_tangentBundle_mk_zero contMDiff_id).prodMk
        (contMDiff_const (c := (⟨0, w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))))
  refine (((trivialization (n := ∞) ℓ h).symm.contMDiff.contMDiff_tangentMap (m := ∞)
    (by simp)).comp hpair).congr fun q ↦ ?_
  -- The base points `zeroSection ψ q` and `trivialization.symm (q, 0)` are equal by
  -- `trivialization_symm_zero`. The fibres over them are both definitionally the model space
  -- `ℂ × ℂ`, and the tangent map at `(q, 0)` applied to `(0, w)` is `verticalVector h w q` by
  -- definition, so the two vectors are related by `HEq.rfl`.
  exact Bundle.TotalSpace.ext (trivialization_symm_zero h q).symm HEq.rfl

/-- **A symplectic normal frame along the zero section.** The zero section of the flat line of a
unitary character of a full lattice has a symplectic normal frame `(e 0, e 1)` for the coupling
form: a symplectic normal family of two vectors, the codimension, with `σ(e 0, e 1) = 1`. -/
theorem exists_isNormalFamily_zeroSection [IsZLattice ℝ L] (ψ : AddChar L Circle) :
    ∃ e : Fin 2 → ∀ q, TangentSpace 𝓘(ℝ, ℂ × ℂ) (zeroSection ψ q),
      (couplingForm ψ).IsNormalFamily 𝓘(ℝ, ℂ) (zeroSection ψ) !![0, 1; -1, 0] e := by
  -- The vertical vectors with coordinates `1` and `i` in the trivialization defined by `ℓ`.
  obtain ⟨ℓ, h⟩ := ψ.exists_continuousLinearMap_forall_apply_eq_circleExp
  have horth (w q u) : (couplingForm ψ).eval₂ (zeroSection ψ q)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (zeroSection ψ) q u) (verticalVector h w q) = 0 := by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
    exact (congrArg₂ _ (mfderiv_zeroSection_mk ψ z u) (verticalVector_mk h w z)).trans
      ((eval₂_couplingForm_zeroSection_mk ψ z (u, 0) (0, _)).trans (by simp))
  refine ⟨_, SmoothTwoForm.isNormalFamily_pair_iff.2 ⟨contMDiff_verticalVector h 1,
    contMDiff_verticalVector h I, horth 1, horth I, fun q ↦ ?_⟩⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  refine (congrArg₂ _ (verticalVector_mk h 1 z) (verticalVector_mk h I z)).trans
    ((eval₂_couplingForm_zeroSection_mk ψ z (0, _) (0, _)).trans ?_)
  rw [stdComplexSymplecticForm_mul_mul, norm_exp_ofReal_mul_I]
  simp

end TauCeti.FlatLine
