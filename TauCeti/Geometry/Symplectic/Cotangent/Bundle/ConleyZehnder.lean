/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Cylinder
public import TauCeti.Topology.FiberBundle.Separation
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic
import TauCeti.Geometry.Symplectic.Complex.ImInner.Kernel
import TauCeti.Geometry.Symplectic.Lagrangian.Stabilizer
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Lagrangian
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.LinearAlgebra.Prod.LowerTriangular
import TauCeti.Topology.VectorBundle.Contractible
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.VectorBundle.Frame.Periodic

/-!
# The Conley–Zehnder index in vertical frames of a cotangent bundle

Let `T*M` be the cotangent bundle of a finite-dimensional manifold `M`, with its canonical
symplectic form `ω = -dλ` (`TauCeti.CotangentBundle.symplecticForm`), and let `π : T*M → M` be the
projection. The *vertical* tangent space at a covector `z` is the kernel of `dπ_z`, the tangent
space of the fibre through `z`; it is a Lagrangian subspace
(`TauCeti.CotangentBundle.isLagrangian_ker_mfderiv_proj`).

A *vertical frame* along a path `γ` in `T*M` is a symplectic frame `χ` along `γ`
(`TauCeti.SmoothTwoForm.IsSymplecticFrame`) that carries a fixed subspace `L₀` of its model onto the
vertical tangent spaces. Such an `L₀` is automatically Lagrangian, since `χ` is symplectic. This
file shows that a family `Φ` of linear symplectic maps along a loop, such as the linearized flow
of a Hamiltonian along a periodic orbit, has the same Conley–Zehnder index in any two vertical
frames whose change of frame is a loop, such as two periodic vertical frames, whatever their models
(`TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj`): two such
frames differ by a loop preserving a Lagrangian, which has Maslov index zero. This is the
independence among vertical frames that the canonical grading of Floer homology of cotangent
bundles uses.

Vertical frames exist along every continuous map `f : Y → T*M` from a contractible paracompact R₁
space, with any model `(W, ω₀, L₀)` of the right dimension
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_map_eq_ker_mfderiv_proj`). The construction
starts from any symplectic frame `φ` along `f` with model `ℂⁿ` and its form `Im ⟪·, ·⟫_ℂ`, and a
frame `ψ` of `TM` along `π ∘ f`. Read in these frames, the differential of the projection is a
continuous family of surjections `B y = ψ(y)⁻¹ ∘ dπ ∘ φ(y) : ℂⁿ → ℝⁿ` whose kernels are the
Lagrangian subspaces `φ(y)⁻¹(ker dπ)`. A continuous family of linear symplectic isomorphisms
`ℝⁿ × ℝⁿ ≃ ℂⁿ` carries `0 × ℝⁿ` onto these kernels
(`TauCeti.exists_continuous_map_range_inr_eq_ker_of_isLagrangian`), and Witt's theorem moves
`(ℝⁿ × ℝⁿ, 0 × ℝⁿ)` to `(W, L₀)`. These isomorphisms are chosen once for all surjections with
Lagrangian kernel, so the resulting frame at `y` only depends on `f y`, `φ y` and `ψ y`.

Along a loop `γ` in `T*M` the same construction gives periodic vertical frames as soon as `TM` has a
periodic frame `ψ` along the projected loop `π ∘ γ`
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj`): `T(T*M)` has a
periodic symplectic frame `φ` along every loop
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticFrame_loop`), and then the frame built
from `φ` and `ψ` closes up. No cap is needed, so this covers the loops that are not contractible. A
periodic frame of `TM` along `π ∘ γ` is a trivialization of the pullback of `TM` to the circle. It
is also necessary
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj_iff`): the
differential of the projection carries a periodic vertical frame, restricted to a complement of
`L₀`, to a periodic frame of `TM` along `π ∘ γ`.

On such loops the Conley–Zehnder index read in periodic vertical frames is the **canonical grading**
`TauCeti.CotangentBundle.verticalConleyZehnderIndex`: it is the index read in a chosen periodic
vertical frame with model `(ℝⁿ × ℝⁿ, ω_std, 0 × ℝⁿ)`, and the index read in every other periodic
vertical frame, whatever its model (`TauCeti.CotangentBundle.verticalConleyZehnderIndex_eq`).

Over a cap `u : Y → T*M` of a contractible loop `γ = u ∘ β`, such a frame along `u`, restricted to
`β`, is at once a periodic vertical frame along `γ` and a frame over the cap. So the Conley–Zehnder
index read in any periodic vertical frame along `γ` is the one read in any symplectic frame over the
cap (`TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_comp_of_map_eq_ker_mfderiv_proj`): on
contractible orbits, the canonical grading by vertical frames agrees with the grading by caps
(`TauCeti.CotangentBundle.verticalConleyZehnderIndex_eq_comp`).

On loops that are not contractible, Floer theory grades a one-periodic orbit `γ` through a cylinder
`u` from `γ` to a reference loop `γ₀` fixed in its free homotopy class, with a periodic reference
frame `φ₀` along `γ₀` (`TauCeti.IsSmoothCylinder.conleyZehnderIndex`). If `φ₀` is vertical, a
vertical frame along the whole cylinder corrects into a frame of the cylinder extending `φ₀` that
is still vertical
(`TauCeti.IsSmoothCylinder.exists_isCylinderFrame_of_isSymplecticFrame_of_map_eq`), and its
restriction to `γ` is a periodic vertical frame. So `TM` has a periodic frame along `π ∘ γ`
(`TauCeti.IsSmoothCylinder.exists_frame_proj_of_map_eq_ker_mfderiv_proj`), and the grading through
the cylinder is the canonical grading
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_verticalConleyZehnderIndex`); in particular it
does not depend on the cylinder. From any other periodic reference frame `φ₀'` the grading through
cylinders is the canonical grading shifted by twice the Maslov index of the change of frame from
`φ₀` to `φ₀'`, a constant on the free homotopy class
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_verticalConleyZehnderIndex_add`).

Along a loop whose pulled-back tangent bundle is not orientable there is no periodic vertical frame,
and vertical frames come back to themselves only up to a fixed **monodromy** `T`, `χ 1 = χ 0 ∘ T`.
In the model `(F × F, ω_std)`, with vertical model the coordinate Lagrangian `0 × F`, the monodromy
of a vertical frame is a linear symplectomorphism preserving `0 × F`, and its action on
`(F × F) ⧸ (0 × F) ≅ F` is the monodromy of the frame of `TM` read off by `dπ` on a complement. So
the orientation character of `TM` along `π ∘ γ` is `1` exactly when this action has positive
determinant
(`TauCeti.CotangentBundle.orientationCharacter_eq_one_iff_det_pos_of_map_eq_ker_mfderiv_proj`).
Conversely every such `T` with the right sign is the monodromy of a vertical frame
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_monodromy_map_eq_ker_mfderiv_proj_iff`): correct
a vertical frame along the path `γ` by a path joining its monodromy to `T` in the stabilizer of
`0 × F` (`TauCeti.exists_path_stdSymplecticForm_of_det_pos`). For `T` the identity these are the
periodic vertical frames, which exist exactly along the loops of orientation character `1`. For
`T = R × R`, with `R` a reflection of `F`, the **twisted vertical frames** exist exactly along the
other loops
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_twisted_iff_orientationCharacter_ne_one`). So
every loop carries a periodic or a twisted vertical frame, according to its orientation character.

## Main definitions

* `TauCeti.CotangentBundle.verticalConleyZehnderIndex`: the canonical grading, the Conley–Zehnder
  index in periodic vertical frames along a loop whose projection carries a periodic frame of `TM`.

## Main results

* `TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj`: vertical
  frames whose change of frame is a loop give the same Conley–Zehnder index.
* `TauCeti.CotangentBundle.exists_isSymplecticFrame_map_eq_ker_mfderiv_proj`: vertical frames
  exist along maps from contractible paracompact R₁ spaces.
* `TauCeti.CotangentBundle.exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj`: periodic
  vertical frames exist along loops whose projection carries a periodic frame of `TM`, and
  `TauCeti.CotangentBundle.exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj_iff`: only along
  those.
* `TauCeti.CotangentBundle.orientationCharacter_eq_one_iff_det_pos_of_map_eq_ker_mfderiv_proj`:
  the orientation character of `π ∘ γ` is read by the monodromy of any vertical frame along `γ`.
* `TauCeti.CotangentBundle.exists_isSymplecticFrame_monodromy_map_eq_ker_mfderiv_proj_iff`:
  vertical frames with a prescribed monodromy `T` exist exactly when the sign of `T` matches the
  orientation character, and twisted ones
  (`TauCeti.CotangentBundle.exists_isSymplecticFrame_twisted_iff_orientationCharacter_ne_one`)
  exactly along the loops reversing orientations of `TM`.
* `TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_comp_of_map_eq_ker_mfderiv_proj`: along a
  capped loop, the Conley–Zehnder index in a periodic vertical frame is the one in a frame over the
  cap.
* `TauCeti.CotangentBundle.verticalConleyZehnderIndex_eq`: the canonical grading is the index in
  every periodic vertical frame, and `TauCeti.CotangentBundle.verticalConleyZehnderIndex_eq_comp`:
  on a capped loop it is the cap grading.
* `TauCeti.IsSmoothCylinder.exists_frame_proj_of_map_eq_ker_mfderiv_proj`: a loop joined by a
  cylinder to a loop with a periodic vertical frame carries the canonical grading.
* `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_verticalConleyZehnderIndex`: the grading through
  a cylinder from a vertical reference frame is the canonical grading, and
  `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_verticalConleyZehnderIndex_add`: from any
  periodic reference frame it is the canonical grading shifted by a Maslov index on the reference
  loop.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.2 (the canonical grading of Floer
  homology of cotangent bundles).
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. **24**, EMS, 2015, §1.4 (gradings from trivializations
  of the vertical distribution).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {ω₀ : SymplecticForm W} {ω' : SymplecticForm W'} {L₀ : Submodule ℝ W} {L₀' : Submodule ℝ W'}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- A subspace `L₀` of the model that a symplectic frame along a map into `T*M` carries onto the
vertical tangent space at one point is Lagrangian, since the vertical tangent spaces are. -/
private theorem isLagrangian_of_map_eq_ker_mfderiv_proj {Y : Type*} [TopologicalSpace Y]
    {f : Y → CotangentBundle I M}
    {χ : ∀ y, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ f χ) (y : Y)
    (hL : L₀.map (χ y : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (f y)).ker) :
    ω₀.IsLagrangian L₀ :=
  (hχ.isLagrangian_map_iff isSymplectic_symplecticForm.isNondegenerate y).1
    (hL ▸ isLagrangian_ker_mfderiv_proj (f y))

/-- **The Conley–Zehnder index in vertical frames.** Let `γ` be a path in `T*M` and `Φ` a family
of linear maps along `γ` preserving the canonical symplectic form. Let `χ` and `χ'` be symplectic
frames along `γ`, with models `(W, ω₀)` and `(W', ω')`, whose change of frame
`t ↦ χ(t)⁻¹ ∘ χ'(t)` is a loop, for instance periodic frames along a loop, and carrying subspaces
`L₀` of `W` and `L₀'` of `W'` onto the vertical tangent spaces `ker dπ` along `γ`. Then the
Conley–Zehnder index of `Φ` is the same in both frames. -/
theorem frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj
    {γ : unitInterval → CotangentBundle I M}
    {Φ : ∀ t, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    {χ : ∀ t, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    {χ' : ∀ t, W' ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ γ χ)
    (hχ' : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω' γ χ')
    (hper : (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm)
    (hL : ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (γ t)).ker)
    (hL' : ∀ t, L₀'.map (χ' t : W' →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (γ t)).ker)
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t u v, (symplecticForm I M).eval₂ (γ t) (Φ t u) (Φ t v) =
      (symplecticForm I M).eval₂ (γ 0) u v) :
    SmoothTwoForm.frameConleyZehnderIndex ω' hχ' hΦ hΦσ =
      SmoothTwoForm.frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  exact SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq_of_map_eq hχ hχ' hper
    (isLagrangian_of_map_eq_ker_mfderiv_proj hχ 0 (hL 0)) hL hL' hΦ hΦσ

/-! ### Existence of vertical frames -/

section Existence

/-- The model `ℂⁿ` of symplectic frames of `T*M`, `n = dim M`, has the real dimension of the model
`E × E*` of `T*M`. -/
private theorem finrank_euclideanSpace_complex_eq_finrank_prod :
    finrank ℝ (EuclideanSpace ℂ (Fin (finrank ℝ E))) = finrank ℝ (E × (E →L[ℝ] ℝ)) := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin, Module.finrank_prod,
    ContinuousLinearMap.dual_finrank_eq]
  ring

omit [FiniteDimensional ℝ W] in
/-- A subspace `L₀` of the model that a symplectic frame along a map into `T*M` carries onto the
vertical tangent space at one point is Lagrangian, and the model has the dimension of `T*M`. -/
private theorem isLagrangian_and_finrank_eq_of_map_eq_ker_mfderiv_proj {Y : Type*}
    [TopologicalSpace Y] {f : Y → CotangentBundle I M}
    {χ : ∀ y, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ f χ) (y : Y)
    (hL : L₀.map (χ y : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (f y)).ker) :
    ω₀.IsLagrangian L₀ ∧ finrank ℝ W = 2 * finrank ℝ E := by
  refine ⟨isLagrangian_of_map_eq_ker_mfderiv_proj hχ y hL,
    (χ y).toLinearEquiv.finrank_eq.trans ?_⟩
  -- The tangent spaces of `T*M` are the model space `E × (E →L[ℝ] ℝ)`.
  exact (by rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq]; ring :
    finrank ℝ (E × (E →L[ℝ] ℝ)) = 2 * finrank ℝ E)

omit [FiniteDimensional ℝ E] in
/-- At equal points `p = q` of `T*M`, the differentials of the projection agree. Their domains are
the same model space only definitionally, so they are compared on vectors of the model. -/
private theorem mfderiv_proj_apply_congr {p q : CotangentBundle I M} (h : p = q)
    (u : E × (E →L[ℝ] ℝ)) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) p u =
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) q u := by
  subst h
  rfl

omit [FiniteDimensional ℝ E] in
/-- At equal points `p = q` of `T*M`, the differentials of the projection give the same points of
`TM`. -/
private theorem mk'_mfderiv_proj_apply_congr {p q : CotangentBundle I M} (h : p = q)
    (u : E × (E →L[ℝ] ℝ)) :
    TotalSpace.mk' E p.proj
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) p u) =
      TotalSpace.mk' E q.proj
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) q u) := by
  subst h
  rfl

/-- The differential of the projection `T*M → M`, read in a frame `φ` of `T(T*M)` along a map `f`
and in a frame `ψ` of `TM` along `π ∘ f`, is a continuous family of surjections `G → ℝⁿ` whose
kernels are the preimages of the vertical tangent spaces, and whose value at `y` only depends on
`f y`, `φ y` and `ψ y`. -/
private theorem exists_continuous_ker_eq_comap_ker_mfderiv_proj {Y : Type*} [TopologicalSpace Y]
    {f : Y → CotangentBundle I M} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {φ : ∀ y, G ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)}
    (hφ : Continuous fun q : Y × G ↦
      (⟨f q.1, φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    {ψ : ∀ y, E ≃L[ℝ] TangentSpace I (f y).proj}
    (hψ : Continuous fun q : Y × E ↦ TotalSpace.mk' E (f q.1).proj (ψ q.1 q.2)) :
    ∃ B : Y → G →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)), Continuous B ∧
      (∀ y, Function.Surjective (B y)) ∧
      (∀ y, (B y).ker = (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) (f y)).ker.comap (φ y : G →ₗ[ℝ] _)) ∧
      ∀ y y', f y = f y' → (∀ v, φ y v = φ y' v) → (∀ v, ψ y v = ψ y' v) → B y = B y' := by
  let eF : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let dπ := fun y ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
    (TotalSpace.proj : CotangentBundle I M → M) (f y)
  refine ⟨fun y ↦ (eF.symm : E →L[ℝ] _).comp
    (((ψ y).symm : TangentSpace I (f y).proj →L[ℝ] E).comp
      ((dπ y).comp (φ y : G →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)))), ?_,
    fun y ↦ ?_, fun y ↦ ?_, fun y y' hf hφy hψy ↦ ?_⟩
  · refine continuous_clm_apply.2 fun v ↦ eF.symm.continuous.comp ?_
    refine continuous_symm_apply_of_continuous_frame hψ ?_
    -- The vectors `dπ (φ y v)` are the tangent map of the projection applied to `φ y v`.
    have hπ : Continuous (tangentMap (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M)) :=
      (Bundle.contMDiff_proj (n := 1) _).continuous_tangentMap le_rfl
    exact hπ.comp (hφ.comp (Continuous.prodMk_left v))
  · exact eF.symm.surjective.comp ((ψ y).symm.surjective.comp
      ((Bundle.mfderiv_proj_surjective (IB := I) (f y)).comp (φ y).surjective))
  · ext v
    simp [dπ]
  · -- The inverses of `ψ y` and `ψ y'`, and the differentials at `f y = f y'`, agree; their
    -- domains are the same model space only definitionally, so they are compared by terms.
    have hψs (x : E) : (ψ y).symm x = (ψ y').symm x := (ψ y').injective <|
      ((hψy _).symm.trans ((ψ y).apply_symm_apply x)).trans ((ψ y').apply_symm_apply x).symm
    have hdπ (u : E × (E →L[ℝ] ℝ)) : dπ y u = dπ y' u := mfderiv_proj_apply_congr hf u
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hφy]
    exact congrArg eF.symm ((congrArg (ψ y).symm (hdπ _)).trans (hψs _))

/-- **Vertical frames from frames of `T(T*M)` and of `TM`.** Let `φ` be a symplectic frame of
`T(T*M)` along a map `f`, with model `ℂⁿ` and its form `Im ⟪·, ·⟫_ℂ`, and `ψ` a frame of `TM` along
`π ∘ f`. Then there is a symplectic frame `χ` along `f`, with any model `(W, ω₀)` of the right
dimension, carrying `L₀` onto the vertical tangent spaces, whose value at `y` only depends on `f y`,
`φ y` and `ψ y`. -/
private theorem exists_isSymplecticFrame_map_eq_ker_mfderiv_proj_of_frame {Y : Type*}
    [TopologicalSpace Y] {f : Y → CotangentBundle I M}
    {φ : ∀ y, EuclideanSpace ℂ (Fin (finrank ℝ E)) ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)}
    (hφ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) (imInnerSymplecticForm _) f φ)
    {ψ : ∀ y, E ≃L[ℝ] TangentSpace I (f y).proj}
    (hψ : Continuous fun q : Y × E ↦ TotalSpace.mk' E (f q.1).proj (ψ q.1 q.2))
    (hL₀ : ω₀.IsLagrangian L₀) (hW : finrank ℝ W = 2 * finrank ℝ E) :
    ∃ χ : ∀ y, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ f χ ∧
      (∀ y, L₀.map (χ y : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (f y)).ker) ∧
      ∀ y y', f y = f y' → (∀ v, φ y v = φ y' v) → (∀ v, ψ y v = ψ y' v) →
        ∀ w, χ y w = χ y' w := by
  have hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  let G := EuclideanSpace ℂ (Fin (finrank ℝ E))
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  -- Read in `φ` and `ψ`, the differential of the projection is a family of surjections `B y`,
  -- whose kernels are the preimages of the vertical tangent spaces, hence Lagrangian.
  obtain ⟨B, hB, hsurj, hkerB, hBloc⟩ :=
    exists_continuous_ker_eq_comap_ker_mfderiv_proj hφ.continuous hψ
  have hker (y : Y) : (imInnerSymplecticForm G).IsLagrangian (B y).ker := by
    rw [hkerB]
    refine (hφ.isLagrangian_map_iff hσ y).1 ?_
    rw [Submodule.map_comap_eq_of_surjective (φ y).surjective]
    exact isLagrangian_ker_mfderiv_proj (f y)
  -- Choose, once for all surjections with Lagrangian kernel, symplectic isomorphisms
  -- `(F × F, ω_std) ≃ (G, Im ⟪·, ·⟫_ℂ)` carrying `0 × F` onto the kernel; along `f` they only
  -- depend on `B y`.
  obtain ⟨A, hA, hAω, hAL⟩ := exists_continuous_map_range_inr_eq_ker_of_isLagrangian
    (Y := {b : G →L[ℝ] F // Function.Surjective b ∧ (imInnerSymplecticForm G).IsLagrangian b.ker})
    (B := Subtype.val) continuous_subtypeVal (fun b ↦ b.property.1) fun b ↦ b.property.2
  let A' : Y → (F × F) ≃L[ℝ] G := fun y ↦ A ⟨B y, hsurj y, hker y⟩
  have hA' : Continuous fun y ↦ (A' y : F × F →L[ℝ] G) :=
    hA.comp (hB.subtype_mk fun y ↦ ⟨hsurj y, hker y⟩)
  -- Move the model `(F × F, ω_std, 0 × F)` to `(W, ω₀, L₀)` by Witt's theorem.
  have hstd :
      (stdSymplecticForm (V := F)).IsLagrangian (LinearMap.range (LinearMap.inr ℝ F F)) := by
    have h0F : LinearMap.range (LinearMap.inr ℝ F F) = (⊥ : Submodule ℝ F).prod ⊤ := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [h0F]
    exact SymplecticForm.isLagrangian_prod_bot_top
  have hdimW : finrank ℝ W = finrank ℝ (F × F) := by
    rw [hW, Module.finrank_prod, finrank_euclideanSpace_fin]
    ring
  obtain ⟨s, hs, hsL⟩ := SymplecticForm.exists_isSymplectomorphism_map_eq ω₀ stdSymplecticForm
    hdimW hL₀ hstd
  refine ⟨fun y ↦ (s.toContinuousLinearEquiv.trans (A' y)).trans (φ y),
    hφ.trans_of_continuous (A := fun y ↦ s.toContinuousLinearEquiv.trans (A' y))
      ((hA'.clm_comp (continuous_const (y := (s.toContinuousLinearEquiv : W →L[ℝ] F × F)))).congr
        fun _ ↦ ContinuousLinearEquiv.comp_coe _ _) fun y v w ↦ (hAω _ _ _).trans (hs.apply v w),
    fun y ↦ ?_, fun y y' hf hφy hψy w ↦ ?_⟩
  · -- `χ y` carries `L₀` to `0 × F`, then onto `ker B y`, then onto the vertical tangent space.
    have hχ : ((s.toContinuousLinearEquiv.trans (A' y)).trans (φ y) :
        W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
        (φ y : G →ₗ[ℝ] _) ∘ₗ (A' y : F × F →ₗ[ℝ] G) ∘ₗ (s : W →ₗ[ℝ] F × F) :=
      LinearMap.ext fun _ ↦ by simp
    rw [hχ, Submodule.map_comp, Submodule.map_comp, hsL, hAL, hkerB,
      Submodule.map_comap_eq_of_surjective (φ y).surjective]
  · have hA'y : A' y = A' y' := congrArg A (Subtype.ext (hBloc y y' hf hφy hψy))
    simp only [ContinuousLinearEquiv.trans_apply, hA'y]
    exact hφy _

variable [T2Space M] [SigmaCompactSpace M]

/-- **Vertical frames exist over contractible spaces.** Let `f : Y → T*M` be a continuous map from a
contractible paracompact R₁ space, such as a path, a disc or the domain of a cap of a loop, and let
`L₀` be a Lagrangian subspace of a symplectic vector space `(W, ω₀)` of the dimension of `T*M`. Then
there is a symplectic frame `χ` of `T(T*M)` along `f`, with model `(W, ω₀)`, carrying `L₀` onto the
vertical tangent spaces `ker dπ` at every point. -/
theorem exists_isSymplecticFrame_map_eq_ker_mfderiv_proj {Y : Type*} [TopologicalSpace Y]
    [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y] {f : Y → CotangentBundle I M}
    (hf : Continuous f) (hL₀ : ω₀.IsLagrangian L₀) (hW : finrank ℝ W = 2 * finrank ℝ E) :
    ∃ χ : ∀ y, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ f χ ∧
      ∀ y, L₀.map (χ y : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (f y)).ker := by
  -- A symplectic frame `φ` along `f` with model `ℂⁿ` and a frame `ψ` of `TM` along `π ∘ f`.
  have hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  obtain ⟨φ, hφ⟩ := hσ.exists_isSymplecticFrame
    (ω₀ := imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E))))
    finrank_euclideanSpace_complex_eq_finrank_prod hf
  obtain ⟨ψ, hψ⟩ := exists_continuous_frame (𝕜 := ℝ) (F := E) (E := TangentSpace I)
    (f := fun y ↦ (f y).proj) ((FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hf)
  obtain ⟨χ, hχ, hχL, -⟩ := exists_isSymplecticFrame_map_eq_ker_mfderiv_proj_of_frame hφ hψ hL₀ hW
  exact ⟨χ, hχ, hχL⟩

/-- **Periodic vertical frames along loops.** Let `γ` be a continuous loop in `T*M`,
`γ 0 = γ 1`, along whose projection `π ∘ γ` the tangent bundle of `M` has a periodic frame `ψ`, and
let `L₀` be a Lagrangian subspace of a symplectic vector space `(W, ω₀)` of the dimension of `T*M`.
Then there is a periodic symplectic frame `χ` of `T(T*M)` along `γ`, with model `(W, ω₀)`,
carrying `L₀` onto the vertical tangent spaces `ker dπ` at every point.

A periodic frame of `TM` along `π ∘ γ` is a trivialization of the pullback of `TM` to the circle,
and the vertical tangent spaces along `γ` are the fibres of `T*M` along `π ∘ γ`, so a periodic
vertical frame trivializes the pullback of `T*M`: the hypothesis cannot be dropped. -/
theorem exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj
    {γ : unitInterval → CotangentBundle I M} (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    {ψ : ∀ t, E ≃L[ℝ] TangentSpace I (γ t).proj}
    (hψ : Continuous fun q : unitInterval × E ↦ TotalSpace.mk' E (γ q.1).proj (ψ q.1 q.2))
    (hψ₀₁ : ∀ v, ψ 0 v = ψ 1 v) (hL₀ : ω₀.IsLagrangian L₀)
    (hW : finrank ℝ W = 2 * finrank ℝ E) :
    ∃ χ : ∀ t, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ γ χ ∧ (∀ v, χ 0 v = χ 1 v) ∧
      ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker := by
  -- A periodic symplectic frame `φ` along `γ` with model `ℂⁿ`.
  have hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  obtain ⟨φ, hφ, hφ₀₁⟩ := hσ.exists_isSymplecticFrame_loop
    (ω₀ := imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E))))
    finrank_euclideanSpace_complex_eq_finrank_prod hγ hγ₀₁
  obtain ⟨χ, hχ, hχL, hχloc⟩ :=
    exists_isSymplecticFrame_map_eq_ker_mfderiv_proj_of_frame hφ hψ hL₀ hW
  exact ⟨χ, hχ, hχloc 0 1 hγ₀₁ hφ₀₁ hψ₀₁, hχL⟩

/-- **The canonical grading of a contractible orbit is its cap grading.** Let `u : Y → T*M` be a
cap, a continuous map from a contractible paracompact R₁ space such as a disc, and `β` a loop in
`Y`, so that `γ = u ∘ β` is a contractible loop in `T*M`. Let `Φ` be a family of linear maps along
`γ` preserving the canonical symplectic form, such as the linearized Hamiltonian flow along a
contractible periodic orbit. For a periodic vertical frame `χ` along `γ` and any symplectic frame
`φ` along the cap, the Conley–Zehnder index of `Φ` read in `χ` equals the one read in `φ` along `β`:
the grading by periodic vertical frames agrees with the grading by caps. -/
theorem frameConleyZehnderIndex_eq_comp_of_map_eq_ker_mfderiv_proj {Y : Type*}
    [TopologicalSpace Y] [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y]
    {u : Y → CotangentBundle I M} {y₀ : Y} (β : Path y₀ y₀)
    {φ : ∀ y, W' ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u y)}
    (hφ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω' u φ)
    {χ : ∀ t, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β t))}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ (u ∘ β) χ)
    (hχper : ∀ v, χ 0 v = χ 1 v)
    (hL : ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β t))) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
        (u (β t))).ker)
    {Φ : ∀ t, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β 0)) ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β t))}
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β 0)) ↦
      (⟨u (β q.1), Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t v w, (symplecticForm I M).eval₂ (u (β t)) (Φ t v) (Φ t w) =
      (symplecticForm I M).eval₂ (u (β 0)) v w) :
    SmoothTwoForm.frameConleyZehnderIndex ω₀ hχ hΦ hΦσ =
      SmoothTwoForm.frameConleyZehnderIndex ω' (hφ.comp β.continuous) hΦ hΦσ := by
  -- `L₀` is Lagrangian, as the preimage of the vertical tangent space under `χ 0`.
  obtain ⟨hL₀, hW⟩ := isLagrangian_and_finrank_eq_of_map_eq_ker_mfderiv_proj hχ 0 (hL 0)
  -- A vertical frame `ψ` over the whole cap, restricted along `β`, is periodic and vertical.
  have hu : Continuous u :=
    (FiberBundle.continuous_proj (E × (E →L[ℝ] ℝ)) _).comp
      (hφ.continuous.comp (Continuous.prodMk_left (0 : W')))
  obtain ⟨ψ, hψ, hψL⟩ := exists_isSymplecticFrame_map_eq_ker_mfderiv_proj hu hL₀ hW
  have hper : (χ 0).trans (ψ (β 0)).symm = (χ 1).trans (ψ (β 1)).symm := by
    -- The frame `ψ` takes the same values at the two ends `β 0 = β 1 = y₀` of the loop.
    have hψ₀₁ : ∀ y y' : Y, y = y' → ∀ x : E × (E →L[ℝ] ℝ), (ψ y).symm x = (ψ y').symm x := by
      rintro y _ rfl x
      rfl
    ext v
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [hχper v]
    exact hψ₀₁ _ _ (by rw [β.source, β.target]) _
  rw [frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj (hψ.comp β.continuous) hχ hper
    (fun t ↦ hψL (β t)) hL hΦ hΦσ]
  exact (SmoothTwoForm.frameConleyZehnderIndex_comp_eq hψ hφ β hΦ hΦσ).symm

end Existence

/-! ### Periodic vertical frames exist only along loops with a periodic frame of the base -/

section Converse

omit [FiniteDimensional ℝ W] in
/-- **The horizontal part of a vertical frame.** If `χ` is a continuous frame of `T(T*M)` along `f`
carrying `L₀` onto the vertical tangent spaces, and `j : E → W` is a linear map meeting `L₀` only
in `0`, then `v ↦ dπ (χ y (j v))` is a continuous frame of `TM` along `π ∘ f`. -/
private theorem exists_frame_eq_mfderiv_proj_apply {Y : Type*} [TopologicalSpace Y]
    {f : Y → CotangentBundle I M} {χ : ∀ y, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)}
    (hχ : Continuous fun q : Y × W ↦
      (⟨f q.1, χ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hL : ∀ y, L₀.map (χ y : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (f y)).ker)
    (j : E →L[ℝ] W) (hj : ∀ v, j v ∈ L₀ → v = 0) :
    ∃ ρ : ∀ y, E ≃L[ℝ] TangentSpace I (f y).proj,
      (Continuous fun q : Y × E ↦ TotalSpace.mk' E (f q.1).proj (ρ q.1 q.2)) ∧
      ∀ y v, ρ y v = mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) (f y) (χ y (j v)) := by
  let dπ := fun y ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
    (TotalSpace.proj : CotangentBundle I M → M) (f y)
  have hinj (y : Y) : Function.Injective ((dπ y).comp ((χ y : W →L[ℝ] _).comp j)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hj v ?_
    -- `χ y (j v)` is vertical, so it is the image of a vector of `L₀`, which must be `j v`.
    obtain ⟨w, hw, hwv⟩ := (hL y).ge (LinearMap.mem_ker.2 hv)
    exact (χ y).injective hwv ▸ hw
  let ρ : ∀ y, E ≃L[ℝ] TangentSpace I (f y).proj := fun y ↦ (LinearMap.linearEquivOfInjective
    ((dπ y).comp ((χ y : W →L[ℝ] _).comp j) : E →ₗ[ℝ] TangentSpace I (f y).proj) (hinj y)
      rfl).toContinuousLinearEquiv
  have hρ (y : Y) (v : E) : ρ y v = dπ y (χ y (j v)) := by
    simp only [ρ, LinearEquiv.coe_toContinuousLinearEquiv']
    exact LinearMap.linearEquivOfInjective_apply (hinj y) rfl v
  refine ⟨ρ, ?_, hρ⟩
  have hπ : Continuous (tangentMap (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M)) :=
    (Bundle.contMDiff_proj (n := 1) _).continuous_tangentMap le_rfl
  refine (hπ.comp (hχ.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd)))).congr
    fun q ↦ ?_
  -- The tangent map of `π` sends `⟨f y, χ y (j v)⟩` to `⟨π (f y), dπ (χ y (j v))⟩`, which is
  -- `⟨π (f y), ρ y v⟩` by `hρ`.
  simp only [Function.comp_apply, tangentMap, hρ, dπ]

variable [T2Space M] [SigmaCompactSpace M]

/-- **Periodic vertical frames exist exactly along the loops whose projection pulls back a trivial
tangent bundle.** Let `γ` be a loop in `T*M` and `L₀` a Lagrangian subspace of a symplectic vector
space `(W, ω₀)` of the dimension of `T*M`. There is a periodic symplectic frame of `T(T*M)` along
`γ`, with model `(W, ω₀)`, carrying `L₀` onto the vertical tangent spaces, exactly when `TM` has a
periodic frame along the loop `π ∘ γ`. -/
theorem exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj_iff
    {γ : unitInterval → CotangentBundle I M} (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    (hL₀ : ω₀.IsLagrangian L₀) (hW : finrank ℝ W = 2 * finrank ℝ E) :
    (∃ χ : ∀ t, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ γ χ ∧ (∀ v, χ 0 v = χ 1 v) ∧
      ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker) ↔
    ∃ ψ : ∀ t, E ≃L[ℝ] TangentSpace I (γ t).proj,
      (Continuous fun q : unitInterval × E ↦ TotalSpace.mk' E (γ q.1).proj (ψ q.1 q.2)) ∧
        ∀ v, ψ 0 v = ψ 1 v := by
  refine ⟨fun ⟨χ, hχ, hχper, hχL⟩ ↦ ?_, fun ⟨ψ, hψ, hψper⟩ ↦
    exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj hγ hγ₀₁ hψ hψper hL₀ hW⟩
  -- The horizontal part of `χ` on a complement `K` of `L₀` is a periodic frame of `TM`.
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl L₀
  have hKdim : finrank ℝ K = finrank ℝ E := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hK
    have h2 := hL₀.two_mul_finrank
    omega
  let j : E →L[ℝ] W := K.subtypeL.comp (ContinuousLinearEquiv.ofFinrankEq hKdim.symm : E →L[ℝ] K)
  have hj (v : E) (hv : j v ∈ L₀) : v = 0 := by
    have h0 : j v = 0 := (Submodule.disjoint_def.1 hK.disjoint) _ hv (by simp [j])
    simpa [j] using h0
  obtain ⟨ρ, hρ, hρχ⟩ := exists_frame_eq_mfderiv_proj_apply hχ.continuous hχL j hj
  refine ⟨ρ, hρ, fun v ↦ ?_⟩
  rw [hρχ, hρχ, ← hχper]
  exact mfderiv_proj_apply_congr hγ₀₁ _

end Converse

/-! ### Vertical frames with prescribed monodromy -/

section Monodromy

omit [FiniteDimensional ℝ W] in
/-- **The orientation character reads the monodromy of a vertical frame.** Let `γ` be a loop in
`T*M` and `χ` a continuous frame of `T(T*M)` along `γ`, with model `F × F`, carrying `0 × F` onto
the vertical tangent spaces and with monodromy `T`, that is, `χ 1 = χ 0 ∘ T`. Then the
orientation character of `TM` along the projected loop `π ∘ γ` is `1` exactly when the action
`a ↦ (T (a, 0)).1` of `T` on `(F × F) ⧸ (0 × F) ≅ F` has positive determinant. -/
theorem orientationCharacter_eq_one_iff_det_pos_of_map_eq_ker_mfderiv_proj {F ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ E) {γ : unitInterval → CotangentBundle I M}
    (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1) (hF : finrank ℝ F = finrank ℝ E)
    {T : (F × F) ≃L[ℝ] (F × F)}
    {χ : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχ : Continuous fun q : unitInterval × (F × F) ↦
      (⟨γ q.1, χ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hχT : ∀ v, χ 1 v = χ 0 (T v))
    (hL : ∀ t, ((⊥ : Submodule ℝ F).prod ⊤).map
      (χ t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker) :
    VectorBundleOrientationCover.orientationCharacter E (TangentSpace I) hι (γ 0).proj
        (FundamentalGroup.fromPath (.mk ⟨⟨fun t ↦ (γ t).proj,
          (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hγ⟩, rfl,
          congrArg TotalSpace.proj hγ₀₁.symm⟩)) = 1 ↔
      0 < ((ContinuousLinearMap.fst ℝ F F).comp
        ((T : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))).det := by
  let γπ : C(unitInterval, M) :=
    ⟨fun t ↦ (γ t).proj, (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hγ⟩
  have hγπ : γπ 0 = γπ 1 := congrArg TotalSpace.proj hγ₀₁
  let dπ := fun t ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
    (TotalSpace.proj : CotangentBundle I M → M) (γ t)
  -- The horizontal part `ρ t = dπ ∘ χ t ∘ j` of `χ`, for `j v = (e v, 0)`, is a frame of `TM`.
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hF.symm
  let j : E →L[ℝ] F × F := (ContinuousLinearMap.inl ℝ F F).comp (e : E →L[ℝ] F)
  have hj (v : E) (hv : j v ∈ (⊥ : Submodule ℝ F).prod ⊤) : v = 0 :=
    e.injective (by simpa [j] using hv)
  obtain ⟨ρ, hρ, hρχ⟩ := exists_frame_eq_mfderiv_proj_apply hχ hL j hj
  let P := (ContinuousLinearMap.fst ℝ F F).comp
    ((T : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))
  -- The monodromy of `ρ` is `e⁻¹ ∘ P ∘ e`: `T (j v)` and `j (e⁻¹ (P (e v)))` differ by a vector of
  -- `0 × F`, which `χ 0` carries into the kernel of `dπ`.
  have hmk (v : E) : TotalSpace.mk' E (γπ 0) (ρ 0 (e.symm (P (e v)))) =
      TotalSpace.mk' E (γπ 1) (ρ 1 v) := by
    have hmem : χ 0 (T (j v)) - χ 0 (j (e.symm (P (e v)))) ∈ (dπ 0).ker := by
      rw [← map_sub, ← hL 0]
      refine Submodule.mem_map_of_mem ?_
      simp [j, P, Submodule.mem_prod]
    have hdπ : dπ 0 (χ 0 (j (e.symm (P (e v))))) = dπ 0 (χ 0 (T (j v))) :=
      (sub_eq_zero.1 (by rw [← map_sub]; exact LinearMap.mem_ker.1 hmem)).symm
    rw [hρχ, hρχ, hχT]
    -- At the equal points `γ 0` and `γ 1` the differentials of the projection agree.
    exact (congrArg (TotalSpace.mk' E (γπ 0)) hdπ).trans (mk'_mfderiv_proj_apply_congr hγ₀₁ _)
  have hmon (v : E) : frameMonodromy hγπ ρ v = e.symm (P (e v)) :=
    (ρ 0).injective (TotalSpace.mk_inj.1 ((mk'_frameMonodromy hγπ ρ v).trans (hmk v).symm))
  have hdet : ((frameMonodromy hγπ ρ : E ≃L[ℝ] E) : E →L[ℝ] E).det = P.det := by
    have hlin : (((frameMonodromy hγπ ρ : E ≃L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (e.symm.toLinearEquiv : F →ₗ[ℝ] E) ∘ₗ (P : F →ₗ[ℝ] F) ∘ₗ
          (e.symm.toLinearEquiv.symm : E →ₗ[ℝ] F) :=
      LinearMap.ext fun v ↦ by simp [hmon]
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, hlin, LinearMap.det_conj]
  rw [← hdet]
  exact orientationCharacter_eq_one_iff_det_frameMonodromy_pos hι hγπ hρ

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **The monodromy of a vertical frame lies in the stabilizer of `0 × F`.** For a symplectic frame
`χ` along a loop `γ` in `T*M`, with model `(F × F, ω_std)`, carrying `0 × F` onto the vertical
tangent spaces, the monodromy `S = (χ 0)⁻¹ ∘ χ 1` is a linear symplectomorphism mapping `0 × F`
into itself. -/
private theorem stdSymplecticForm_monodromy_of_map_eq_ker_mfderiv_proj
    {γ : unitInterval → CotangentBundle I M} (hγ₀₁ : γ 0 = γ 1)
    {χ : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ)
    {S : (F × F) ≃L[ℝ] (F × F)} (hχS : ∀ v, χ 1 v = χ 0 (S v))
    (hχL : ∀ t, ((⊥ : Submodule ℝ F).prod ⊤).map
      (χ t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker) :
    SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm S.toLinearEquiv ∧
      ∀ b, (S (0, b)).1 = 0 := by
  let dπ := fun t ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
    (TotalSpace.proj : CotangentBundle I M → M) (γ t)
  -- The tangent spaces at the equal points `γ 0` and `γ 1` are the same, and so are the
  -- symplectic form and the differential of the projection there.
  have hSω : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm
      S.toLinearEquiv := by
    refine SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ ?_
    rw [ContinuousLinearEquiv.coe_toLinearEquiv, ← hχ.apply_apply 0, ← hχS, ← hχS,
      ← hχ.apply_apply 1 v w]
    exact congrArg (fun z ↦ (symplecticForm I M).eval₂ z (χ 1 v) (χ 1 w)) hγ₀₁
  have hSL (b : F) : (S (0, b)).1 = 0 := by
    have hmem₁ : χ 1 (0, b) ∈ (dπ 1).ker := by
      rw [← hχL 1]
      exact Submodule.mem_map_of_mem (by simp [Submodule.mem_prod])
    have h01 : dπ 0 (χ 1 (0, b)) = dπ 1 (χ 1 (0, b)) := mfderiv_proj_apply_congr hγ₀₁ _
    have hmem : χ 0 (S (0, b)) ∈ (dπ 0).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem₁ ⊢
      rw [← hχS, h01]
      exact hmem₁
    rw [← hχL 0] at hmem
    obtain ⟨w, hw, hwS⟩ := hmem
    rw [← (χ 0).injective hwS]
    exact (Submodule.mem_prod.1 hw).1
  exact ⟨hSω, hSL⟩

variable [T2Space M] [SigmaCompactSpace M]

/-- **Vertical frames with prescribed monodromy.** Let `γ` be a loop in `T*M`, and `T` a linear
symplectomorphism of `(F × F, ω_std)` mapping the coordinate Lagrangian `0 × F` into itself, for a
real inner product space `F` of the dimension of `M`. Then `T(T*M)` has a symplectic frame `χ`
along `γ` with model `(F × F, ω_std)`, carrying `0 × F` onto the vertical tangent spaces, with
monodromy `T`, that is, `χ 1 = χ 0 ∘ T`, exactly when the action `a ↦ (T (a, 0)).1` of `T` on
`(F × F) ⧸ (0 × F) ≅ F` has positive determinant if and only if the orientation character of `TM`
along the projected loop `π ∘ γ` is `1`.

For `T` the identity these are the periodic vertical frames, and for `T = R × R` with `R` a
reflection they are the twisted vertical frames
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_twisted_iff_orientationCharacter_ne_one`). -/
theorem exists_isSymplecticFrame_monodromy_map_eq_ker_mfderiv_proj_iff {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ E) {γ : unitInterval → CotangentBundle I M}
    (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1) (hF : finrank ℝ F = finrank ℝ E)
    {T : (F × F) ≃L[ℝ] (F × F)}
    (hT : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm T.toLinearEquiv)
    (hTL : ∀ b, (T (0, b)).1 = 0) :
    (∃ χ : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ ∧
        (∀ v, χ 1 v = χ 0 (T v)) ∧
        ∀ t, ((⊥ : Submodule ℝ F).prod ⊤).map
          (χ t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
            (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
              (γ t)).ker) ↔
      (VectorBundleOrientationCover.orientationCharacter E (TangentSpace I) hι (γ 0).proj
          (FundamentalGroup.fromPath (.mk ⟨⟨fun t ↦ (γ t).proj,
            (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hγ⟩, rfl,
            congrArg TotalSpace.proj hγ₀₁.symm⟩)) = 1 ↔
        0 < ((ContinuousLinearMap.fst ℝ F F).comp
          ((T : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))).det) := by
  refine ⟨fun ⟨χ, hχ, hχT, hχL⟩ ↦
    orientationCharacter_eq_one_iff_det_pos_of_map_eq_ker_mfderiv_proj hι hγ hγ₀₁ hF
      hχ.continuous hχT hχL, fun h ↦ ?_⟩
  -- A vertical frame `χ` along the path `γ`, and its monodromy `S`.
  obtain ⟨χ, hχ, hχL⟩ := exists_isSymplecticFrame_map_eq_ker_mfderiv_proj hγ
    (ω₀ := stdSymplecticForm (V := F)) (L₀ := (⊥ : Submodule ℝ F).prod ⊤)
    SymplecticForm.isLagrangian_prod_bot_top (by rw [Module.finrank_prod, hF]; ring)
  let S : (F × F) ≃L[ℝ] (F × F) := (χ 1).trans (χ 0).symm
  have hχS (v : F × F) : χ 1 v = χ 0 (S v) :=
    ((χ 0).apply_symm_apply _).symm.trans (congrArg (χ 0) ((χ 1).trans_apply (χ 0).symm v).symm)
  obtain ⟨hSω, hSL⟩ := stdSymplecticForm_monodromy_of_map_eq_ker_mfderiv_proj hγ₀₁ hχ hχS hχL
  -- `U = S⁻¹ ∘ T` is joined to the identity in the stabilizer of `0 × F`, as `det (P U) > 0`.
  let U := T.trans S.symm
  have hUω : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm
      U.toLinearEquiv := by
    rw [ContinuousLinearEquiv.trans_toLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm]
    exact hT.trans hSω.symm
  have hUL (b : F) : (U (0, b)).1 = 0 :=
    fst_eq_zero_of_fst_apply_eq_zero_of_stdSymplecticForm hSω hSL (by simp [U, hTL])
  let P := fun V : (F × F) ≃L[ℝ] (F × F) ↦ (ContinuousLinearMap.fst ℝ F F).comp
    ((V : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))
  -- The action of `T = S ∘ U` on the quotient is that of `S` composed with that of `U`.
  have hUS : U.trans S = T := ContinuousLinearEquiv.ext <| funext fun v ↦ by simp [U]
  have hmul : (P S).det * (P U).det = (P T).det := by
    simp only [P, ← hUS, ← ContinuousLinearEquiv.comp_coe, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_fst,
      ContinuousLinearMap.coe_inl, LinearMap.comp_assoc]
    exact (LinearMap.det_fst_comp_comp_comp_inl_of_fst_apply_inr _ (by simpa using hSL)).symm
  have hST : 0 < (P S).det ↔ 0 < (P T).det :=
    (orientationCharacter_eq_one_iff_det_pos_of_map_eq_ker_mfderiv_proj hι hγ hγ₀₁ hF
      hχ.continuous hχS hχL).symm.trans h
  -- `det (P S)` and `det (P T)` are nonzero with the same sign, so `det (P U)` is positive.
  have hdetU : 0 < (P U).det := by
    have hdetS : (P S).det ≠ 0 := det_fst_comp_comp_inl_ne_zero_of_stdSymplecticForm hSω hSL
    have hdetT : (P T).det ≠ 0 := det_fst_comp_comp_inl_ne_zero_of_stdSymplecticForm hT hTL
    rcases hdetS.lt_or_gt with hS | hS
    · nlinarith [(not_lt.1 (mt hST.2 hS.not_gt)).lt_of_ne hdetT]
    · nlinarith [hST.1 hS]
  obtain ⟨A, hA, hA₀, hA₁, hAω, hAL⟩ := exists_path_stdSymplecticForm_of_det_pos hUω hUL hdetU
  -- The frame `χ ∘ A` has monodromy `S ∘ S⁻¹ ∘ T = T`.
  refine ⟨fun t ↦ (A t).trans (χ t), hχ.trans_of_continuous hA fun t v w ↦ by
    rw [← (hAω t).apply v w, ContinuousLinearEquiv.coe_toLinearEquiv], fun v ↦ ?_, fun t ↦ ?_⟩
  · simp only [ContinuousLinearEquiv.trans_apply, hA₀, hA₁, ContinuousLinearEquiv.refl_apply]
    rw [hχS, show S (U v) = T v by simp [U]]
  · have hcomp : ((A t).trans (χ t) :
        F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (χ t : F × F →ₗ[ℝ] _) ∘ₗ (A t : F × F →ₗ[ℝ] F × F) :=
      LinearMap.ext fun v ↦ by simp
    rw [hcomp, Submodule.map_comp, map_prod_bot_top_eq_of_stdSymplecticForm (hAω t) (hAL t),
      hχL t]

/-- **Twisted vertical frames exist exactly along the loops reversing orientations of `TM`.** Let
`γ` be a loop in `T*M` and `R` a linear isometry of a real inner product space `F` of the dimension
of `M`, of negative determinant, such as a reflection. Then `T(T*M)` has a symplectic frame `χ`
along `γ`, with model `(F × F, ω_std)`, carrying `0 × F` onto the vertical tangent spaces and
twisted by `R × R`, that is, `χ 1 (a, b) = χ 0 (R a, R b)`, exactly when the orientation character
of `TM` along the projected loop `π ∘ γ` is not `1`, that is, when the pullback of `TM` to the
circle traced by `π ∘ γ` is not orientable. -/
theorem exists_isSymplecticFrame_twisted_iff_orientationCharacter_ne_one {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ E) {γ : unitInterval → CotangentBundle I M}
    (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1) (hF : finrank ℝ F = finrank ℝ E)
    {R : F ≃ₗᵢ[ℝ] F} (hR : LinearMap.det (R.toLinearEquiv : F →ₗ[ℝ] F) < 0) :
    (∃ χ : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ ∧
        (∀ v, χ 1 v = χ 0 (R v.1, R v.2)) ∧
        ∀ t, ((⊥ : Submodule ℝ F).prod ⊤).map
          (χ t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
            (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
              (γ t)).ker) ↔
      VectorBundleOrientationCover.orientationCharacter E (TangentSpace I) hι (γ 0).proj
          (FundamentalGroup.fromPath (.mk ⟨⟨fun t ↦ (γ t).proj,
            (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hγ⟩, rfl,
            congrArg TotalSpace.proj hγ₀₁.symm⟩)) ≠ 1 := by
  let T : (F × F) ≃L[ℝ] (F × F) :=
    R.toContinuousLinearEquiv.prodCongr R.toContinuousLinearEquiv
  have h := exists_isSymplecticFrame_monodromy_map_eq_ker_mfderiv_proj_iff hι hγ hγ₀₁ hF
    (T := T) (SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ by simp [T])
    (fun b ↦ by simp [T])
  have hP : LinearMap.det ((ContinuousLinearMap.fst ℝ F F).comp
      ((T : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F)) : F →ₗ[ℝ] F) =
      LinearMap.det (R.toLinearEquiv : F →ₗ[ℝ] F) :=
    congrArg LinearMap.det (LinearMap.ext fun a ↦ by simp [T])
  rw [ContinuousLinearMap.det, hP, iff_false_intro hR.not_gt, iff_false] at h
  exact h

end Monodromy

/-! ### The canonical grading -/

section Grading

variable [T2Space M] [SigmaCompactSpace M] {γ : unitInterval → CotangentBundle I M}
  {Φ : ∀ t, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ≃L[ℝ]
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}

/-- Periodic vertical frames along a loop with a periodic frame of the base, with model
`(ℝⁿ × ℝⁿ, ω_std)` and vertical model `0 × ℝⁿ`: the frames in which the canonical grading is
read. -/
private theorem exists_isSymplecticFrame_loop_std (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    (hT : ∃ ψ : ∀ t, E ≃L[ℝ] TangentSpace I (γ t).proj,
      (Continuous fun q : unitInterval × E ↦ TotalSpace.mk' E (γ q.1).proj (ψ q.1 q.2)) ∧
        ∀ v, ψ 0 v = ψ 1 v) :
    ∃ χ : ∀ t,
        (EuclideanSpace ℝ (Fin (finrank ℝ E)) × EuclideanSpace ℝ (Fin (finrank ℝ E))) ≃L[ℝ]
          TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ ∧
        (∀ v, χ 0 v = χ 1 v) ∧
        ∀ t, ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E)))).prod ⊤).map
          (χ t : EuclideanSpace ℝ (Fin (finrank ℝ E)) × EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ]
            TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
          (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
            (γ t)).ker :=
  exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj hγ hγ₀₁ hT.choose_spec.1
    hT.choose_spec.2 SymplecticForm.isLagrangian_prod_bot_top
    (by rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring)

/-- **The canonical grading in a cotangent bundle.** Let `γ` be a continuous loop in `T*M` along
whose projection `π ∘ γ` the tangent bundle of `M` has a periodic frame, and let `Φ` be a continuous
family of linear maps along `γ` preserving the canonical symplectic form, such as the linearized
flow of a Hamiltonian along a one-periodic orbit. This is the Conley–Zehnder index of `Φ` read in a
periodic vertical frame along `γ` with model `(ℝⁿ × ℝⁿ, ω_std)` and vertical model `0 × ℝⁿ`. It is
the index read in every periodic vertical frame, whatever its model
(`TauCeti.CotangentBundle.verticalConleyZehnderIndex_eq`), and on a capped loop it is the index
read in a frame over the cap (`TauCeti.CotangentBundle.verticalConleyZehnderIndex_eq_comp`). -/
def verticalConleyZehnderIndex (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    (hT : ∃ ψ : ∀ t, E ≃L[ℝ] TangentSpace I (γ t).proj,
      (Continuous fun q : unitInterval × E ↦ TotalSpace.mk' E (γ q.1).proj (ψ q.1 q.2)) ∧
        ∀ v, ψ 0 v = ψ 1 v)
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t u v, (symplecticForm I M).eval₂ (γ t) (Φ t u) (Φ t v) =
      (symplecticForm I M).eval₂ (γ 0) u v) : ℝ :=
  SmoothTwoForm.frameConleyZehnderIndex
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (exists_isSymplecticFrame_loop_std hγ hγ₀₁ hT).choose_spec.1 hΦ hΦσ

/-- **The canonical grading in any periodic vertical frame.** The canonical grading of `Φ` along
the loop `γ` is the Conley–Zehnder index of `Φ` read in any periodic symplectic frame along `γ`,
with any model `(W, ω₀)`, that carries a subspace `L₀` of `W` onto the vertical tangent spaces. -/
theorem verticalConleyZehnderIndex_eq (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    (hT : ∃ ψ : ∀ t, E ≃L[ℝ] TangentSpace I (γ t).proj,
      (Continuous fun q : unitInterval × E ↦ TotalSpace.mk' E (γ q.1).proj (ψ q.1 q.2)) ∧
        ∀ v, ψ 0 v = ψ 1 v)
    {χ : ∀ t, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ γ χ)
    (hχ₀₁ : ∀ v, χ 0 v = χ 1 v)
    (hL : ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
        (γ t)).ker)
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t u v, (symplecticForm I M).eval₂ (γ t) (Φ t u) (Φ t v) =
      (symplecticForm I M).eval₂ (γ 0) u v) :
    verticalConleyZehnderIndex hγ hγ₀₁ hT hΦ hΦσ =
      SmoothTwoForm.frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  obtain ⟨hχ', hχ'₀₁, hL'⟩ := (exists_isSymplecticFrame_loop_std hγ hγ₀₁ hT).choose_spec
  exact frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj hχ hχ'
    (SmoothTwoForm.trans_symm_zero_eq_trans_symm_one hχ₀₁ hχ'₀₁) hL hL' hΦ hΦσ

/-- **The canonical grading of a capped loop is its cap grading.** Let `u : Y → T*M` be a cap, a
continuous map from a contractible paracompact R₁ space such as a disc, and `β` a loop in `Y`, so
that `γ = u ∘ β` is a contractible loop in `T*M`. Then the canonical grading of `Φ` along `γ` is the
Conley–Zehnder index of `Φ` read in any symplectic frame along the cap. -/
theorem verticalConleyZehnderIndex_eq_comp {Y : Type*} [TopologicalSpace Y] [R1Space Y]
    [ParacompactSpace Y] [ContractibleSpace Y] {u : Y → CotangentBundle I M} {y₀ : Y}
    (β : Path y₀ y₀) (hγ : Continuous (u ∘ β)) (hγ₀₁ : (u ∘ β) 0 = (u ∘ β) 1)
    (hT : ∃ ψ : ∀ t, E ≃L[ℝ] TangentSpace I (u (β t)).proj,
      (Continuous fun q : unitInterval × E ↦ TotalSpace.mk' E (u (β q.1)).proj (ψ q.1 q.2)) ∧
        ∀ v, ψ 0 v = ψ 1 v)
    {φ : ∀ y, W' ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u y)}
    (hφ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω' u φ)
    {Φ : ∀ t, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β 0)) ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β t))}
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β 0)) ↦
      (⟨u (β q.1), Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t v w, (symplecticForm I M).eval₂ (u (β t)) (Φ t v) (Φ t w) =
      (symplecticForm I M).eval₂ (u (β 0)) v w) :
    verticalConleyZehnderIndex hγ hγ₀₁ hT hΦ hΦσ =
      SmoothTwoForm.frameConleyZehnderIndex ω' (hφ.comp β.continuous) hΦ hΦσ := by
  obtain ⟨hχ, hχ₀₁, hL⟩ := (exists_isSymplecticFrame_loop_std hγ hγ₀₁ hT).choose_spec
  exact frameConleyZehnderIndex_eq_comp_of_map_eq_ker_mfderiv_proj β hφ hχ hχ₀₁ hL hΦ hΦσ

end Grading


/-! ### The canonical grading and the grading through cylinders -/

section CylinderGrading

omit [FiniteDimensional ℝ E] in
/-- At equal points `p = q` of `T*M`, the vertical tangent spaces agree. Their ambient spaces are
the same model space only definitionally, so the subspaces are compared as subspaces of it. -/
private theorem ker_mfderiv_proj_congr {p q : CotangentBundle I M} (h : p = q) :
    (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) p).ker =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) q).ker := by
  subst h
  rfl

variable [T2Space M] [SigmaCompactSpace M] {γ γ₀ : ℝ → CotangentBundle I M}
  {u : ℝ × ℝ → CotangentBundle I M}
  {φ₀ φ₀' : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ₀ t)}

/-- Over a smooth cylinder `u` from `γ` to `γ₀`, a periodic vertical reference frame along `γ₀`
extends to a frame of the cylinder whose restriction to `γ` is a periodic frame carrying the same
model subspace onto the vertical tangent spaces. The model subspace is Lagrangian, and the model
has the dimension of `T*M`. -/
private theorem exists_isCylinderFrame_map_eq_ker_mfderiv_proj
    (hu : IsSmoothCylinder (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) γ γ₀ u)
    (hφ₀ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀
      (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    (hφ₀L : ∀ t : unitInterval,
      L₀.map (φ₀ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ₀ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ₀ t)).ker) :
    ω₀.IsLagrangian L₀ ∧ finrank ℝ W = 2 * finrank ℝ E ∧
      ∃ χ : ∀ z : unitInterval × unitInterval,
          W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u ((z.1 : ℝ), (z.2 : ℝ))),
        SmoothTwoForm.IsCylinderFrame (symplecticForm I M) ω₀ u φ₀ χ ∧
          (∀ v, χ (0, 0) v = χ (0, 1) v) ∧
          ∀ t : unitInterval,
            L₀.map (χ (0, t) : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (0, (t : ℝ)))) =
              (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
                (γ t)).ker := by
  -- The model subspace is Lagrangian and the model has the dimension of `T*M`, so vertical frames
  -- along the whole cylinder exist.
  obtain ⟨hL₀, hW⟩ := isLagrangian_and_finrank_eq_of_map_eq_ker_mfderiv_proj hφ₀ 0 (hφ₀L 0)
  obtain ⟨Ψ, hΨ, hΨL⟩ := exists_isSymplecticFrame_map_eq_ker_mfderiv_proj
    hu.contMDiff.continuous hL₀ hW
  obtain ⟨χ, -, hχ, hχL⟩ := hu.exists_isCylinderFrame_of_isSymplecticFrame_of_map_eq hΨ hφ₀ hφ₀₁
    (V := fun p ↦
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) p).ker)
    hΨL hφ₀L
  exact ⟨hL₀, hW, _, hχ, fun v ↦ (hχ.periodic 0 v).symm,
    fun t ↦ (hχL _).trans (ker_mfderiv_proj_congr (hu.apply_zero t))⟩

/-- **Loops joined by a cylinder to a loop with a periodic vertical frame carry the canonical
grading.** If a smooth cylinder `u` runs from the loop `γ` to a loop `γ₀` along which `T(T*M)` has a
periodic vertical frame, then `TM` has a periodic frame along the projected loop `π ∘ γ`: this is
the hypothesis under which the canonical grading
`TauCeti.CotangentBundle.verticalConleyZehnderIndex` is defined along `γ`. -/
theorem _root_.TauCeti.IsSmoothCylinder.exists_frame_proj_of_map_eq_ker_mfderiv_proj
    (hu : IsSmoothCylinder (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) γ γ₀ u)
    (hφ₀ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀
      (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    (hφ₀L : ∀ t : unitInterval,
      L₀.map (φ₀ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ₀ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ₀ t)).ker) :
    ∃ ψ : ∀ t : unitInterval, E ≃L[ℝ] TangentSpace I (γ t).proj,
      (Continuous fun q : unitInterval × E ↦ TotalSpace.mk' E (γ q.1).proj (ψ q.1 q.2)) ∧
        ∀ v, ψ 0 v = ψ 1 v := by
  -- The frame of the cylinder restricts to a periodic vertical frame along `γ`.
  obtain ⟨hL₀, hW, χ, hχ, hχ₀₁, hχL⟩ :=
    exists_isCylinderFrame_map_eq_ker_mfderiv_proj hu hφ₀ hφ₀₁ hφ₀L
  have hγ : Continuous fun t : unitInterval ↦ γ t :=
    (hu.contMDiff.continuous.comp (continuous_const.prodMk continuous_subtypeVal)).congr
      fun t ↦ hu.apply_zero t
  have hγ₀₁ : γ 0 = γ 1 := by
    rw [← hu.apply_zero, ← hu.apply_zero, (isSmoothSeamedCylinder_id_iff.2 hu).seam 0
      (Set.left_mem_Icc.2 zero_le_one), id]
  exact (exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj_iff hγ hγ₀₁ hL₀ hW).1
    ⟨_, hχ.isSymplecticFrame_apply_zero hu, hχ₀₁, hχL⟩

/-- **The canonical grading is the grading through cylinders from a vertical reference frame.**
Let `u` be a smooth cylinder from a loop `γ` to a reference loop `γ₀` in `T*M`, and `φ₀` a periodic
symplectic frame along `γ₀` carrying a subspace `L₀` of its model onto the vertical tangent spaces.
For a continuous family `Φ` of linear maps along `γ` preserving the canonical symplectic form, such
as the linearized flow along a one-periodic orbit, the Conley–Zehnder index of `Φ` through `u` from
the reference frame `φ₀` is the canonical grading of `Φ` along `γ`. In particular it does not
depend on the cylinder `u`. -/
theorem _root_.TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_verticalConleyZehnderIndex
    (hu : IsSmoothCylinder (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) γ γ₀ u)
    (hφ₀ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀
      (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    (hφ₀L : ∀ t : unitInterval,
      L₀.map (φ₀ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ₀ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ₀ t)).ker)
    (hγ : Continuous fun t : unitInterval ↦ γ t) (hγ₀₁ : γ 0 = γ 1)
    (hT : ∃ ψ : ∀ t : unitInterval, E ≃L[ℝ] TangentSpace I (γ t).proj,
      (Continuous fun q : unitInterval × E ↦ TotalSpace.mk' E (γ q.1).proj (ψ q.1 q.2)) ∧
        ∀ v, ψ 0 v = ψ 1 v)
    {Φ : ∀ t : unitInterval, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ (t : unitInterval) v w, (symplecticForm I M).eval₂ (γ t) (Φ t v) (Φ t w) =
      (symplecticForm I M).eval₂ (γ 0) v w) :
    hu.conleyZehnderIndex isSymplectic_symplecticForm.isNondegenerate hφ₀ hφ₀₁ hΦ hΦσ =
      verticalConleyZehnderIndex (γ := fun t : unitInterval ↦ γ t) hγ hγ₀₁ hT hΦ hΦσ := by
  -- A frame of the cylinder extending `φ₀` that is vertical everywhere reads both indices.
  obtain ⟨-, -, χ, hχ, hχ₀₁, hχL⟩ :=
    exists_isCylinderFrame_map_eq_ker_mfderiv_proj hu hφ₀ hφ₀₁ hφ₀L
  rw [hu.conleyZehnderIndex_eq _ hφ₀ hφ₀₁ hχ hΦ hΦσ,
    verticalConleyZehnderIndex_eq hγ hγ₀₁ hT (hχ.isSymplecticFrame_apply_zero hu) hχ₀₁ hχL hΦ hΦσ]

/-- **The grading through cylinders from any reference frame.** Under the hypotheses of
`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_verticalConleyZehnderIndex`, the
Conley–Zehnder index of `Φ` through the cylinder `u` from any other periodic reference frame `φ₀'`
along `γ₀` is the canonical grading of `Φ` along `γ`, shifted by twice the Maslov index of the
change of frame `t ↦ φ₀(t)⁻¹ φ₀'(t)` from the vertical reference frame. The shift depends on the
reference loop and its frames only, not on `γ` or `u`. -/
theorem _root_.TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_verticalConleyZehnderIndex_add
    (hu : IsSmoothCylinder (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) γ γ₀ u)
    (hφ₀ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀
      (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    (hφ₀L : ∀ t : unitInterval,
      L₀.map (φ₀ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ₀ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ₀ t)).ker)
    (hφ₀' : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀
      (fun t : unitInterval ↦ γ₀ t) φ₀')
    (hφ₀₁' : ∀ v, φ₀' 0 v = φ₀' 1 v)
    (hγ : Continuous fun t : unitInterval ↦ γ t) (hγ₀₁ : γ 0 = γ 1)
    (hT : ∃ ψ : ∀ t : unitInterval, E ≃L[ℝ] TangentSpace I (γ t).proj,
      (Continuous fun q : unitInterval × E ↦ TotalSpace.mk' E (γ q.1).proj (ψ q.1 q.2)) ∧
        ∀ v, ψ 0 v = ψ 1 v)
    {Φ : ∀ t : unitInterval, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ (t : unitInterval) v w, (symplecticForm I M).eval₂ (γ t) (Φ t v) (Φ t w) =
      (symplecticForm I M).eval₂ (γ 0) v w) :
    hu.conleyZehnderIndex isSymplectic_symplecticForm.isNondegenerate hφ₀' hφ₀₁' hΦ hΦσ =
      verticalConleyZehnderIndex (γ := fun t : unitInterval ↦ γ t) hγ hγ₀₁ hT hΦ hΦσ +
        2 * ω₀.maslovIndex (SmoothTwoForm.transitionLoop hφ₀.continuous hφ₀'.continuous
          (SmoothTwoForm.trans_symm_zero_eq_trans_symm_one hφ₀₁ hφ₀₁'))
          (SmoothTwoForm.apply_transitionLoop_apply hφ₀ hφ₀'
            (SmoothTwoForm.trans_symm_zero_eq_trans_symm_one hφ₀₁ hφ₀₁')) := by
  rw [hu.conleyZehnderIndex_eq_add_maslovIndex _ hφ₀ hφ₀₁ hφ₀' hφ₀₁' hΦ hΦσ,
    hu.conleyZehnderIndex_eq_verticalConleyZehnderIndex hφ₀ hφ₀₁ hφ₀L hγ hγ₀₁ hT hΦ hΦσ]

end CylinderGrading

end TauCeti.CotangentBundle
