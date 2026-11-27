/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.DifferentialForm.Torus

/-!
# Lattice quotients as products of circles of any period

Let `L` be a full lattice in a finite-dimensional real normed space `E`, with a `ℤ`-basis `b`
indexed by `ι`. The orbit space `E / L` of translation by `L` is a smooth manifold modelled on `E`
(`TauCeti.instIsManifoldAddQuotient`), and for a period `p > 0` the torus `ι → AddCircle p` is a
smooth manifold modelled on `ModelWithCorners.pi fun _ ↦ 𝓘(ℝ)` (`TauCeti.instIsManifoldPi`). The
circle coordinates of `b`, which reduce the real coordinates `xᵢ` of `x` in the basis `b`
modulo one (`Module.Basis.orbitRelQuotientLatticeEquiv`), rescaled to period `p`, give the map

`[x] ↦ ([p xᵢ]_p)ᵢ`.

This file proves that it is a diffeomorphism of every smoothness class
(`Module.Basis.orbitRelQuotientLatticeDiffeomorph`), with inverse `([tᵢ]_p)ᵢ ↦ [∑ᵢ (tᵢ / p) bᵢ]`.
Both maps lift to linear maps of the real covers, `x ↦ p x` in the coordinates of `b` and its
inverse, so the derivative at every point is `p` times the coordinate map of `b`
(`Module.Basis.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk`). This is the normalization of the
angles `θᵢ = p xᵢ`: the coordinate time form `dθᵢ` of the torus (`TauCeti.torusTimeForm`) pulls back
to `p dxᵢ`, where `xᵢ` is the `i`-th coordinate in the basis `b`
(`Module.Basis.mpullback_orbitRelQuotientLatticeDiffeomorph_torusTimeForm_apply`).

For the standard lattice `ℤ^ι = span ℤ (range (Pi.basisFun ℝ ι))` of `ι → ℝ`, with its standard
basis, this is the diffeomorphism

`ℝ^ι / ℤ^ι ≃ (ι → AddCircle p)`, `[x] ↦ ([p xᵢ]_p)ᵢ`

(`AddCircle.piOrbitRelQuotientDiffeomorph`). It compares the orbit-space model of the standard
torus, the fibre of the trivializations of families of tori (`TauCeti.torusFamilyDiffeomorphProd`),
with the product of circles of period `p`, for instance the angle torus `(ℝ / 2πℤ)^ι` with
`p = 2π`.

## Main definitions

* `Module.Basis.orbitRelQuotientLatticeDiffeomorph`: the diffeomorphism
  `E / L ≃ (ι → AddCircle p)` of circle coordinates of period `p`.
* `AddCircle.piOrbitRelQuotientDiffeomorph`: the diffeomorphism `ℝ^ι / ℤ^ι ≃ (ι → AddCircle p)`.

## Main results

* `Module.Basis.orbitRelQuotientLatticeDiffeomorph_mk`,
  `Module.Basis.orbitRelQuotientLatticeDiffeomorph_symm_coe`: the diffeomorphism and its inverse
  on representatives.
* `Module.Basis.coe_orbitRelQuotientLatticeDiffeomorph_one`: for `p = 1` it is the homeomorphism
  `Module.Basis.orbitRelQuotientLatticeEquiv`.
* `Module.Basis.hasMFDerivAt_orbitRelQuotientLatticeDiffeomorph_mk`,
  `Module.Basis.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk`: its derivative is `p` times the
  coordinate map of `b`.
* `Module.Basis.mpullback_orbitRelQuotientLatticeDiffeomorph_torusTimeForm_apply`: it pulls the
  coordinate time form `dθᵢ` back to `p dxᵢ`.
* `AddCircle.piOrbitRelQuotientDiffeomorph_mk`, `AddCircle.piOrbitRelQuotientDiffeomorph_symm_coe`,
  `AddCircle.mfderiv_piOrbitRelQuotientDiffeomorph_mk`: the same for the standard torus.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49 (angle coordinates `φ mod 2π` on the torus
  `ℝⁿ / Λ`).
-/

public section

noncomputable section

open Function Module Set Submodule
open scoped Manifold ContDiff

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Fintype ι]
  (b : Basis ι ℤ L) (p : ℝ) (n : ℕ∞ω)

/-- The real map `x ↦ p x`, read in the coordinates of the real basis of the lattice. -/
private def scaledCoord : E →L[ℝ] ι → ℝ :=
  p • ((b.ofZLatticeBasis ℝ L).equivFunL : E →L[ℝ] ι → ℝ)

private theorem scaledCoord_apply (x : E) (i : ι) :
    scaledCoord b p x i = p * (b.ofZLatticeBasis ℝ L).repr x i := by
  simp [scaledCoord]

/-- The real map `t ↦ ∑ᵢ (tᵢ / p) bᵢ`, inverse to `scaledCoord`. -/
private def scaledCoordInv : (ι → ℝ) →L[ℝ] E :=
  ((b.ofZLatticeBasis ℝ L).equivFunL.symm : (ι → ℝ) →L[ℝ] E) ∘L (p⁻¹ • ContinuousLinearMap.id ℝ _)

private theorem scaledCoordInv_apply (t : ι → ℝ) :
    scaledCoordInv b p t = (b.ofZLatticeBasis ℝ L).equivFun.symm (p⁻¹ • t) :=
  -- `equivFunL` is `equivFun` with continuity proofs attached.
  (rfl)

variable [Fact (0 < p)]

/-- The circle coordinates of `b`, rescaled from period one to period `p`, as an equivalence. -/
private def circleEquiv : AddAction.orbitRel.Quotient L E ≃ (ι → AddCircle p) :=
  b.orbitRelQuotientLatticeEquiv.toEquiv.trans
    (Equiv.piCongrRight fun _ ↦
      (AddCircle.equivAddCircle (1 : ℝ) p one_ne_zero (Fact.out : 0 < p).ne').toEquiv)

private theorem circleEquiv_mk (x : E) :
    circleEquiv b p (Quotient.mk (AddAction.orbitRel L E) x) =
      fun i ↦ ((scaledCoord b p x i : ℝ) : AddCircle p) := by
  funext i
  -- The equivalence applies `equivAddCircle` to each circle coordinate of `b`.
  change AddCircle.equivAddCircle (1 : ℝ) p one_ne_zero (Fact.out : 0 < p).ne'
    (b.orbitRelQuotientLatticeEquiv (Quotient.mk (AddAction.orbitRel L E) x) i) = _
  rw [orbitRelQuotientLatticeEquiv_apply_mk, AddCircle.equivAddCircle_apply_mk, scaledCoord_apply,
    inv_one, one_mul, mul_comm]

private theorem circleEquiv_symm_coe (t : ι → ℝ) :
    (circleEquiv b p).symm (fun i ↦ (t i : AddCircle p)) =
      Quotient.mk (AddAction.orbitRel L E) (scaledCoordInv b p t) := by
  rw [Equiv.symm_apply_eq, circleEquiv_mk]
  funext i
  have hp : p ≠ 0 := (Fact.out : 0 < p).ne'
  rw [scaledCoord_apply, scaledCoordInv_apply, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hp]

/-- **Circle coordinates of period `p` on a lattice quotient.** For a `ℤ`-basis `b` of a full
lattice `L` in `E` and `p > 0`, the map `[x] ↦ ([p xᵢ]_p)ᵢ`, where `xᵢ` are the coordinates of `x`
in the basis `b`, is a `C^n` diffeomorphism from the orbit space `E / L` to the torus
`ι → AddCircle p`. As a map it is the circle coordinates `Module.Basis.orbitRelQuotientLatticeEquiv`
of `b`, rescaled from period one to period `p`. -/
def orbitRelQuotientLatticeDiffeomorph :
    AddAction.orbitRel.Quotient L E ≃ₘ^n⟮𝓘(ℝ, E), ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯
      (ι → AddCircle p) where
  toEquiv := circleEquiv b p
  contMDiff_toFun := by
    rw [← (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, E)) (n := n)).contMDiff_comp_iff
      Quotient.mk_surjective le_rfl]
    convert (AddCircle.contMDiff_coe_pi (ι := ι) p n).comp (scaledCoord b p).contMDiff using 1
    exact funext (circleEquiv_mk b p)
  contMDiff_invFun := by
    rw [← (AddCircle.isLocalDiffeomorph_coe_pi (ι := ι) p n).contMDiff_comp_iff
      (Surjective.piMap fun _ ↦ QuotientAddGroup.mk_surjective) le_rfl]
    convert (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, E)) (n := n)
      (G := L)).contMDiff.comp (scaledCoordInv b p).contMDiff using 1
    exact funext (circleEquiv_symm_coe b p)

/-- The circle coordinates of period `p` of the class of `x` are `p` times the coordinates of `x`
in the basis `b`, reduced modulo `p`. -/
@[simp]
theorem orbitRelQuotientLatticeDiffeomorph_mk (x : E) (i : ι) :
    b.orbitRelQuotientLatticeDiffeomorph p n (Quotient.mk (AddAction.orbitRel L E) x) i =
      ((p * (b.ofZLatticeBasis ℝ L).repr x i : ℝ) : AddCircle p) := by
  rw [← scaledCoord_apply]
  exact congrFun (circleEquiv_mk b p x) i

/-- The inverse circle coordinates send the angles `([tᵢ]_p)ᵢ` to the class of
`∑ᵢ (tᵢ / p) bᵢ`. -/
@[simp]
theorem orbitRelQuotientLatticeDiffeomorph_symm_coe (t : ι → ℝ) :
    (b.orbitRelQuotientLatticeDiffeomorph p n).symm (fun i ↦ (t i : AddCircle p)) =
      Quotient.mk (AddAction.orbitRel L E) ((b.ofZLatticeBasis ℝ L).equivFun.symm (p⁻¹ • t)) := by
  rw [← scaledCoordInv_apply]
  exact circleEquiv_symm_coe b p t

/-- For period one the diffeomorphism is the homeomorphism of circle coordinates
`Module.Basis.orbitRelQuotientLatticeEquiv`. -/
theorem coe_orbitRelQuotientLatticeDiffeomorph_one :
    ⇑(b.orbitRelQuotientLatticeDiffeomorph 1 n) = b.orbitRelQuotientLatticeEquiv := by
  funext z
  induction z using Quotient.inductionOn
  funext i
  simp

/-- The circle coordinates of period `p` have, at every point, the derivative `v ↦ p v_b`, where
`v_b` are the coordinates of `v` in the basis `b`. -/
theorem hasMFDerivAt_orbitRelQuotientLatticeDiffeomorph_mk (hn : n ≠ 0) (x : E) :
    HasMFDerivAt 𝓘(ℝ, E) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (b.orbitRelQuotientLatticeDiffeomorph p n) (Quotient.mk (AddAction.orbitRel L E) x)
      (p • ((b.ofZLatticeBasis ℝ L).equivFunL : E →L[ℝ] ι → ℝ)) := by
  set f := b.orbitRelQuotientLatticeDiffeomorph p n
  have hcomp : (f ∘ Quotient.mk (AddAction.orbitRel L E)) =
      (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p)) ∘ scaledCoord b p := by
    funext y
    exact circleEquiv_mk b p y
  -- The composite with the orbit projection, whose derivative is the identity, is the covering
  -- map after the linear map `scaledCoord`, whose derivative is that linear map.
  have hlift : HasMFDerivAt 𝓘(ℝ, E) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (f ∘ Quotient.mk (AddAction.orbitRel L E)) x (scaledCoord (E := E) b p) := by
    rw [hcomp]
    exact ((AddCircle.hasMFDerivAt_coe_pi p (scaledCoord b p x)).comp x
      (scaledCoord b p).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)
  have hf : MDifferentiableAt 𝓘(ℝ, E) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) f
      (Quotient.mk (AddAction.orbitRel L E) x) :=
    (f.contMDiff.mdifferentiable hn) _
  -- Since the orbit projection has derivative the identity, the chain rule identifies the
  -- derivative of `f` with that of the lift.
  have hchain := (hf.hasMFDerivAt.comp x (L.hasMFDerivAt_orbitRelQuotient_mk x)).congr_mfderiv
    (ContinuousLinearMap.comp_id _)
  have hderiv := hf.hasMFDerivAt
  rw [hchain.mfderiv.symm.trans hlift.mfderiv] at hderiv
  exact hderiv

/-- The circle coordinates of period `p` have, at every point, the derivative `v ↦ p v_b`, where
`v_b` are the coordinates of `v` in the basis `b`. -/
@[simp]
theorem mfderiv_orbitRelQuotientLatticeDiffeomorph_mk (hn : n ≠ 0) (x : E) (v : E) (i : ι) :
    mfderiv 𝓘(ℝ, E) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (b.orbitRelQuotientLatticeDiffeomorph p n) (Quotient.mk (AddAction.orbitRel L E) x) v i =
      p * (b.ofZLatticeBasis ℝ L).repr v i := by
  have h := DFunLike.congr_fun
    (b.hasMFDerivAt_orbitRelQuotientLatticeDiffeomorph_mk p n hn x).mfderiv v
  -- The value of `p • equivFunL` at `v` is `p • equivFun v`, whose coordinates are those of
  -- `repr v`; the tangent spaces are `E` and `ι → ℝ` by definition.
  exact (congrFun h i).trans rfl

/-- **Normalization of the angle forms.** The circle coordinates of period `p` pull the coordinate
time form `dθᵢ` of the torus `ι → AddCircle p` back to `p` times the `i`-th coordinate form of the
basis `b`: on a tangent vector `v` it is `p vᵢ`, where `vᵢ` is the `i`-th coordinate of `v` in
`b`. -/
theorem mpullback_orbitRelQuotientLatticeDiffeomorph_torusTimeForm_apply (i : ι) (x : E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E) (Quotient.mk (AddAction.orbitRel L E) x)) :
    (TauCeti.SmoothForm.mpullback (b.orbitRelQuotientLatticeDiffeomorph p ∞)
        (b.orbitRelQuotientLatticeDiffeomorph p ∞).contMDiff
        (TauCeti.torusTimeForm (fun _ : ι ↦ p) i)).val
        (Quotient.mk (AddAction.orbitRel L E) x) v =
      p * (b.ofZLatticeBasis ℝ L).repr (v 0) i := by
  rw [TauCeti.SmoothForm.mpullback_apply, TauCeti.torusTimeForm_apply]
  exact b.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk p ∞ (by simp) x (v 0) i

end Module.Basis

namespace AddCircle

variable (p : ℝ) [Fact (0 < p)] (ι : Type*) [Fintype ι] (n : ℕ∞ω)

/-- The real basis of the standard lattice `ℤ^ι` determined by its standard `ℤ`-basis is the
standard basis of `ι → ℝ`. -/
private theorem ofZLatticeBasis_restrictScalars_piBasisFun :
    ((Pi.basisFun ℝ ι).restrictScalars ℤ).ofZLatticeBasis ℝ (span ℤ (range (Pi.basisFun ℝ ι))) =
      Pi.basisFun ℝ ι :=
  Basis.eq_of_apply_eq fun i ↦ by
    rw [Basis.ofZLatticeBasis_apply, Basis.restrictScalars_apply]

/-- **The standard torus as a product of circles of period `p`.** The orbit space
`ℝ^ι / ℤ^ι` of translation by the standard lattice `ℤ^ι = span ℤ (range (Pi.basisFun ℝ ι))`, the
standard torus of `TauCeti.torusFamilyDiffeomorphProd`, is `C^n` diffeomorphic to the torus
`ι → AddCircle p` by `[x] ↦ ([p xᵢ]_p)ᵢ`. These are the circle coordinates of period `p` of the
standard basis (`Module.Basis.orbitRelQuotientLatticeDiffeomorph`). -/
def piOrbitRelQuotientDiffeomorph :
    AddAction.orbitRel.Quotient (span ℤ (range (Pi.basisFun ℝ ι))) (ι → ℝ)
      ≃ₘ^n⟮𝓘(ℝ, ι → ℝ), ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p) :=
  ((Pi.basisFun ℝ ι).restrictScalars ℤ).orbitRelQuotientLatticeDiffeomorph p n

/-- The standard torus is identified with `ι → AddCircle p` by `[x] ↦ ([p xᵢ]_p)ᵢ`. -/
@[simp]
theorem piOrbitRelQuotientDiffeomorph_mk (x : ι → ℝ) (i : ι) :
    piOrbitRelQuotientDiffeomorph p ι n
        (Quotient.mk (AddAction.orbitRel (span ℤ (range (Pi.basisFun ℝ ι))) (ι → ℝ)) x) i =
      ((p * x i : ℝ) : AddCircle p) := by
  simp [piOrbitRelQuotientDiffeomorph, ofZLatticeBasis_restrictScalars_piBasisFun]

/-- The inverse identification sends the angles `([tᵢ]_p)ᵢ` to the class of `p⁻¹ t`. -/
@[simp]
theorem piOrbitRelQuotientDiffeomorph_symm_coe (t : ι → ℝ) :
    (piOrbitRelQuotientDiffeomorph p ι n).symm (fun i ↦ (t i : AddCircle p)) =
      Quotient.mk (AddAction.orbitRel (span ℤ (range (Pi.basisFun ℝ ι))) (ι → ℝ)) (p⁻¹ • t) := by
  simp [piOrbitRelQuotientDiffeomorph, ofZLatticeBasis_restrictScalars_piBasisFun]

/-- The identification of the standard torus with `ι → AddCircle p` has derivative `p` times the
identity of `ι → ℝ` at every point. -/
@[simp]
theorem mfderiv_piOrbitRelQuotientDiffeomorph_mk (hn : n ≠ 0) (x v : ι → ℝ) (i : ι) :
    mfderiv 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (piOrbitRelQuotientDiffeomorph p ι n)
        (Quotient.mk (AddAction.orbitRel (span ℤ (range (Pi.basisFun ℝ ι))) (ι → ℝ)) x) v i =
      p * v i := by
  rw [piOrbitRelQuotientDiffeomorph,
    Module.Basis.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk _ _ _ hn,
    ofZLatticeBasis_restrictScalars_piBasisFun, Pi.basisFun_repr]

end AddCircle
