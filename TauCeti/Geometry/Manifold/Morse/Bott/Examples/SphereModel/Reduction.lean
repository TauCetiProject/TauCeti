/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereModel.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.Reduction

/-!
# Reducing the four-component sphere to its finite model

For `f = 5z/4 - z³` on the round sphere the critical components are, in increasing order of
value, the circle `C₀`, the south pole `S`, the north pole `N` and the circle `C₃`, of
negative-normal ranks `0, 2, 0, 1`. Its finite Bott model
(`TauCeti.BottChainData.fourComponentSphere`) has the homology of each component as chains, with
the correspondences `C₃ → C₀`, `C₃ → N` and `S → C₀`.

This file takes Bott data `B` with the ranks and dimensions of the sphere's components
(`hrank`, `hdim`) whose pushforwards are assumed to vanish outside the expected trajectory
pattern: nothing flows into `S` or `C₃` (`hreceive`) and nothing flows out of `C₀` or `N`
(`hemit`). Geometrically this is the pattern of the trajectories of `f`, which motivates these
hypotheses: `S` is a local maximum and `C₃` is the top level, while `C₀` is the bottom level and
`N` is a local minimum. The file does not prove that Bott data of geometric chains satisfy them.

Under these hypotheses no component both receives and emits trajectories, so the homological
perturbation of `TauCeti.Geometry.Manifold.Morse.Bott.Reduction` introduces no higher transfer
corrections. Given contractions of the chains on the components onto their homology under which
the pushforwards of `B` compress to those of the model (`hcomp`), the transferred Bott data are
exactly the finite model (`TauCeti.BottChainData.transfer_eq_fourComponentSphere`), and the total
Bott differential of `B` on `∏_C M C` has a special contraction onto the Bott differential of the
finite model (`TauCeti.BottChainData.fourComponentSphereReduction`).

For gradings of the chains in which the boundaries lower the chain degree by one and the
pushforwards shift it by `d_CD`, and contractions onto the homology of the components, graded by
coordinates, with inclusion and projection of degree zero and homotopy of degree one, the
reduction is a homotopy equivalence from the Bott chain complex of `B` to the Bott complex of the
finite model (`TauCeti.BottChainData.fourComponentSphereReductionHomotopyEquiv`). So the homology
of the Bott chain complex of `B` is that of the finite model: `R` in total degrees `0` and `2`
(`TauCeti.BottChainData.fourComponentSphereReductionHomologyZeroEquiv`,
`TauCeti.BottChainData.fourComponentSphereReductionHomologyTwoEquiv`) and zero in every other
degree (`TauCeti.BottChainData.isZero_homology_chainComplex_of_fourComponentSphere`).

## Main definitions

* `TauCeti.BottChainData.fourComponentSphereReduction`: the special contraction of the Bott
  differential of `B` onto that of the finite model.
* `TauCeti.BottChainData.fourComponentSphereReductionHomotopyEquiv`: the homotopy equivalence of
  the Bott chain complex of `B` with that of the finite model.
* `TauCeti.BottChainData.fourComponentSphereReductionHomologyTwoEquiv`,
  `TauCeti.BottChainData.fourComponentSphereReductionHomologyZeroEquiv`: the identifications of
  `H₂` and `H₀` of the Bott chain complex of `B` with `R`.

## Main results

* `TauCeti.BottChainData.transfer_eq_fourComponentSphere`: the transferred Bott data are the
  finite model.
* `TauCeti.BottChainData.isZero_homology_chainComplex_of_fourComponentSphere`: the homology of
  the Bott chain complex of `B` vanishes outside total degrees `0` and `2`.
-/

public section

namespace TauCeti.BottChainData

open FourComponentSphereComponent

variable {R : Type*} [Ring R] {M : FourComponentSphereComponent → Type*}
  [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)]
  (B : BottChainData R FourComponentSphereComponent M)
  (c : ∀ C, LinearSpecialContraction (B.boundary C)
    (0 : Module.End R (Fin (FourComponentSphereComponent.dim C + 1) → R)))
  (hrank : B.rank = FourComponentSphereComponent.rank)
  (hdim : B.dim = FourComponentSphereComponent.dim)
  (hreceive : ∀ C, B.pushforward C southPole = 0 ∧ B.pushforward C highCircle = 0)
  (hemit : ∀ D, B.pushforward lowCircle D = 0 ∧ B.pushforward northPole D = 0)
  (hcomp : ∀ C D, (c D).proj ∘ₗ B.pushforward C D ∘ₗ (c C).incl =
    (fourComponentSphere R).pushforward C D)

include hreceive hemit

/-- Under `hreceive` and `hemit`, no component both receives and emits trajectories. -/
private theorem receive_or_emit_eq_zero (E : FourComponentSphereComponent) :
    (∀ C, B.pushforward C E = 0) ∨ ∀ D, B.pushforward E D = 0 := by
  cases E <;> simp_all

include hrank hdim hcomp

/-- **The transferred Bott data of the four-component sphere are its finite model.** If `B` has the
sphere's ranks and dimensions, its pushforwards vanish outside the sphere's trajectory pattern
(`hreceive`, `hemit`) and compress to those of the model under `c` (`hcomp`), then the transferred
Bott data are the finite model: no component both receives and emits trajectories, so the
reduction introduces no higher transfer corrections. -/
theorem transfer_eq_fourComponentSphere : B.transfer c = fourComponentSphere R := by
  ext : 1
  · rw [transfer_rank, hrank, fourComponentSphere_rank]
  · rw [transfer_dim, hdim, fourComponentSphere_dim]
  · funext C
    rw [transfer_boundary, fourComponentSphere_boundary]
  · funext C D
    rw [B.transfer_pushforward_eq_comp c (B.receive_or_emit_eq_zero hreceive hemit), hcomp]

/-- **The reduction of the four-component sphere to its finite model**: under the hypotheses of
`TauCeti.BottChainData.transfer_eq_fourComponentSphere`, a special contraction of the total Bott
differential of `B` on `∏_C M C` onto the Bott differential of the finite model. It is a
contraction of ungraded endomorphisms; for graded chains and contractions it is the homotopy
equivalence `TauCeti.BottChainData.fourComponentSphereReductionHomotopyEquiv`. -/
noncomputable def fourComponentSphereReduction :
    LinearSpecialContraction B.differential (fourComponentSphere R).differential :=
  (B.reduction c B.emitValue
    (B.pushforward_eq_zero_of_emitValue_le (B.receive_or_emit_eq_zero hreceive hemit))).copy
    _ _ _ rfl (by rw [B.transfer_eq_fourComponentSphere c hrank hdim hreceive hemit hcomp])
    rfl rfl rfl

/-- The inclusion of the reduction of the four-component sphere is `i - h X i`. -/
@[simp]
theorem fourComponentSphereReduction_incl :
    (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).incl =
      (B.diagonalContraction c).incl - (B.diagonalContraction c).homotopy ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).incl :=
  by rw [fourComponentSphereReduction, LinearSpecialContraction.copy_incl, reduction_incl]

/-- The projection of the reduction of the four-component sphere is `p - p X h`. -/
@[simp]
theorem fourComponentSphereReduction_proj :
    (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).proj =
      (B.diagonalContraction c).proj - (B.diagonalContraction c).proj ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).homotopy :=
  by rw [fourComponentSphereReduction, LinearSpecialContraction.copy_proj, reduction_proj]

/-- The homotopy of the reduction of the four-component sphere is `h - h X h`. -/
@[simp]
theorem fourComponentSphereReduction_homotopy :
    (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).homotopy =
      (B.diagonalContraction c).homotopy - (B.diagonalContraction c).homotopy ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).homotopy :=
  by rw [fourComponentSphereReduction, LinearSpecialContraction.copy_homotopy, reduction_homotopy]

end TauCeti.BottChainData

/-! ### The homology of the Bott complex of the four-component sphere -/

namespace TauCeti.BottChainData

open CategoryTheory CategoryTheory.Limits FourComponentSphereComponent

universe u

variable {R : Type u} [Ring R] {M : FourComponentSphereComponent → Type u}
  [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)]
  (B : BottChainData R FourComponentSphereComponent M)
  (c : ∀ C, LinearSpecialContraction (B.boundary C)
    (0 : Module.End R (Fin (FourComponentSphereComponent.dim C + 1) → R)))
  (hrank : B.rank = FourComponentSphereComponent.rank)
  (hdim : B.dim = FourComponentSphereComponent.dim)
  (hreceive : ∀ C, B.pushforward C southPole = 0 ∧ B.pushforward C highCircle = 0)
  (hemit : ∀ D, B.pushforward lowCircle D = 0 ∧ B.pushforward northPole D = 0)
  (hcomp : ∀ C D, (c D).proj ∘ₗ B.pushforward C D ∘ₗ (c C).incl =
    (fourComponentSphere R).pushforward C D)
  {S : ∀ C, ℤ → Submodule R (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hincl : ∀ C j, ∀ y ∈ coordinateGrading R (FourComponentSphereComponent.dim C) j,
    (c C).incl y ∈ S C j)
  (hproj : ∀ C j, ∀ x ∈ S C j,
    (c C).proj x ∈ coordinateGrading R (FourComponentSphereComponent.dim C) j)
  (hhomotopy : ∀ C j, ∀ x ∈ S C j, (c C).homotopy x ∈ S C (j + 1))

/-- **The Bott chain complex of the four-component sphere is homotopy equivalent to its finite
model.** Under the hypotheses of `TauCeti.BottChainData.transfer_eq_fourComponentSphere`, for
gradings of the chains `M C` in which the boundaries lower the chain degree by one and the
pushforwards shift it by `d_CD`, and contractions onto the homology `Fin (dim C + 1) → R`, graded by
coordinates, with inclusion and projection of degree zero and homotopy of degree one, the Bott
chain complex of `B` is homotopy equivalent to the Bott complex
`TauCeti.BottChainData.fourComponentSphereComplex` of the finite model. -/
noncomputable def fourComponentSphereReductionHomotopyEquiv :
    HomotopyEquiv (B.chainComplex hboundary hpushforward) (fourComponentSphereComplex R) :=
  (B.reductionHomotopyEquiv c B.emitValue
    (B.pushforward_eq_zero_of_emitValue_le (B.receive_or_emit_eq_zero hreceive hemit))
    hboundary hpushforward hincl hproj hhomotopy).trans <|
  HomotopyEquiv.ofIso <|
    (B.transfer c).chainComplexIsoOfLinearEquiv (fourComponentSphere R)
      (S := fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C))
      (S' := fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C)) _ _ _ _
      (LinearEquiv.refl R _)
      (fun k ↦ by
        ext x
        simp [mem_totalDegree_iff, hrank])
      (fun x ↦ by
        rw [B.transfer_eq_fourComponentSphere c hrank hdim hreceive hemit hcomp,
          LinearEquiv.refl_apply, LinearEquiv.refl_apply]) ≪≫
    eqToIso (fourComponentSphereComplex_def (R := R)).symm

/-- The chain map from the Bott chain complex of `B` to the finite model is the projection of the
reduction `TauCeti.BottChainData.fourComponentSphereReduction` on chains. -/
@[simp]
theorem fourComponentSphereReductionHomotopyEquiv_hom_f_apply (k : ℤ) (x : B.totalDegree S k) :
    (((B.fourComponentSphereReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
        hpushforward hincl hproj hhomotopy).hom.f k).hom x :
        (fourComponentSphereComplex R).X k).val =
      (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).proj x.val := by
  simp only [fourComponentSphereReductionHomotopyEquiv, HomotopyEquiv.trans_hom,
    HomotopyEquiv.ofIso, Iso.trans_hom, eqToIso.hom, HomologicalComplex.comp_f,
    HomologicalComplex.eqToHom_f, ModuleCat.hom_comp]
  rw [fourComponentSphereReduction, LinearSpecialContraction.copy_proj,
    ← B.reductionHomotopyEquiv_hom_f_apply c B.emitValue _ hboundary hpushforward hincl hproj
      hhomotopy k x]
  -- What remains is definitional, which `rw` cannot see through (the chains of the complexes
  -- are only definitionally the total-degree submodules): the `eqToHom` factor comes from the
  -- `rfl` equation `fourComponentSphereComplex_def`, so it is the identity on chains, and so is
  -- the `LinearEquiv.refl` underlying the isomorphism.
  exact (B.transfer c).chainComplexIsoOfLinearEquiv_hom_f_apply (fourComponentSphere R) _ _ _ _ _ _
    _ k _

/-- The chain map from the finite model to the Bott chain complex of `B` is the inclusion of the
reduction `TauCeti.BottChainData.fourComponentSphereReduction` on chains. -/
@[simp]
theorem fourComponentSphereReductionHomotopyEquiv_inv_f_apply (k : ℤ)
    (y : (fourComponentSphereComplex R).X k) :
    (((B.fourComponentSphereReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
        hpushforward hincl hproj hhomotopy).inv.f k).hom y : B.totalDegree S k).val =
      (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).incl y.val := by
  simp only [fourComponentSphereReductionHomotopyEquiv, HomotopyEquiv.trans_inv,
    HomotopyEquiv.ofIso, Iso.trans_inv, eqToIso.inv, HomologicalComplex.comp_f,
    HomologicalComplex.eqToHom_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [fourComponentSphereReduction, LinearSpecialContraction.copy_incl]
  -- As above, the `eqToHom` factor of the `rfl` equation `fourComponentSphereComplex_def` and the
  -- `LinearEquiv.refl` underlying the isomorphism are the identity on chains by definition.
  exact (B.reductionHomotopyEquiv_inv_f_apply c B.emitValue _ hboundary hpushforward hincl hproj
    hhomotopy k _).trans (congrArg _ ((B.transfer c).chainComplexIsoOfLinearEquiv_inv_f_apply
      (fourComponentSphere R) _ _ _ _ _ _ _ k _))

/-- **`H₂ = R` for the Bott chain complex of the four-component sphere**, through its homotopy
equivalence with the finite model, in which the class of a cycle goes to its coefficient of
`[C₃]`. -/
noncomputable def fourComponentSphereReductionHomologyTwoEquiv :
    (B.chainComplex hboundary hpushforward).homology 2 ≃ₗ[R] R :=
  ((B.fourComponentSphereReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
    hpushforward hincl hproj hhomotopy).toHomologyIso 2).toLinearEquiv ≪≫ₗ
    fourComponentSphereHomologyTwoEquiv R

/-- The identification of `H₂` of the Bott chain complex of `B` with `R` sends the class of a
cycle `z` to the coefficient of `[C₃]` of the projection of `z` by the reduction
`TauCeti.BottChainData.fourComponentSphereReduction`. -/
@[simp]
theorem fourComponentSphereReductionHomologyTwoEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((B.chainComplex hboundary hpushforward).d 2 1).hom) :
    B.fourComponentSphereReductionHomologyTwoEquiv c hrank hdim hreceive hemit hcomp hboundary
        hpushforward hincl hproj hhomotopy
        ((B.chainComplex hboundary hpushforward).moduleCatKerHomologyClass (by simp) z) =
      (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).proj
        (z.val : B.totalDegree S 2).val highCircle 1 := by
  rw [fourComponentSphereReductionHomologyTwoEquiv, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, HomotopyEquiv.toHomologyIso_hom,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    fourComponentSphereHomologyTwoEquiv_moduleCatKerHomologyClass]
  exact congrFun (congrFun (B.fourComponentSphereReductionHomotopyEquiv_hom_f_apply c hrank hdim
    hreceive hemit hcomp hboundary hpushforward hincl hproj hhomotopy 2 z.val) highCircle) 1

/-- **`H₀ = R` for the Bott chain complex of the four-component sphere**, through its homotopy
equivalence with the finite model, in which the class of a cycle goes to the sum of its
coefficients of the point class of `C₀` and of `N`. -/
noncomputable def fourComponentSphereReductionHomologyZeroEquiv :
    (B.chainComplex hboundary hpushforward).homology 0 ≃ₗ[R] R :=
  ((B.fourComponentSphereReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
    hpushforward hincl hproj hhomotopy).toHomologyIso 0).toLinearEquiv ≪≫ₗ
    fourComponentSphereHomologyZeroEquiv R

/-- The identification of `H₀` of the Bott chain complex of `B` with `R` sends the class of a
cycle `z` to the sum of the coefficients at the point classes of `C₀` and `N` of the projection of
`z` by the reduction `TauCeti.BottChainData.fourComponentSphereReduction`. -/
@[simp]
theorem fourComponentSphereReductionHomologyZeroEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((B.chainComplex hboundary hpushforward).d 0 (-1)).hom) :
    B.fourComponentSphereReductionHomologyZeroEquiv c hrank hdim hreceive hemit hcomp hboundary
        hpushforward hincl hproj hhomotopy
        ((B.chainComplex hboundary hpushforward).moduleCatKerHomologyClass (by simp) z) =
      (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).proj
          (z.val : B.totalDegree S 0).val lowCircle 0 +
        (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).proj
          (z.val : B.totalDegree S 0).val northPole 0 := by
  rw [fourComponentSphereReductionHomologyZeroEquiv, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, HomotopyEquiv.toHomologyIso_hom,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    fourComponentSphereHomologyZeroEquiv_moduleCatKerHomologyClass]
  have h := B.fourComponentSphereReductionHomotopyEquiv_hom_f_apply c hrank hdim hreceive hemit
    hcomp hboundary hpushforward hincl hproj hhomotopy 0 z.val
  exact congrArg₂ (· + ·) (congrFun (congrFun h lowCircle) 0) (congrFun (congrFun h northPole) 0)

include hrank hdim hreceive hemit hcomp hincl hproj hhomotopy in
/-- **The other homology groups of the Bott chain complex of the four-component sphere vanish**:
the Bott chain complex is homotopy equivalent to the finite model, whose homology vanishes outside
total degrees `0` and `2`. -/
theorem isZero_homology_chainComplex_of_fourComponentSphere {k : ℤ} (h0 : k ≠ 0) (h2 : k ≠ 2) :
    IsZero ((B.chainComplex hboundary hpushforward).homology k) :=
  (isZero_homology_fourComponentSphereComplex h0 h2).of_iso
    ((B.fourComponentSphereReductionHomotopyEquiv c hrank hdim hreceive hemit hcomp hboundary
      hpushforward hincl hproj hhomotopy).toHomologyIso k)

end TauCeti.BottChainData
