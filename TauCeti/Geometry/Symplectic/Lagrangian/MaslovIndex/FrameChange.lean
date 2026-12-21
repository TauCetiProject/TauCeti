/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder.FrameChange
public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Pair
import TauCeti.Geometry.Symplectic.Complex.ImInner.Maslov

/-!
# Change of symplectic frame for the Robbin–Salamon index

Let `(V, ω)` be a finite-dimensional symplectic vector space. A path `Φ` of linear maps
preserving `ω` moves a path `Λ` of Lagrangian subspaces to the path `t ↦ Φ t (Λ t)`
(`TauCeti.SymplecticForm.LagrangianPath.mapPath`). Such paths arise as changes of symplectic
trivialization along an interval: a path of Lagrangian subspaces of a symplectic vector bundle over
`[0, 1]` is read as a path in `V` through a trivialization, and two trivializations differ by a
path of linear symplectic maps. This file computes how the Robbin–Salamon index
`μ(Λ, Λ')` (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex`) changes.

* **Naturality.** Moving both paths by the same path `Φ` does not change the index,
  `μ(Φ Λ, Φ Λ') = μ(Λ, Λ')` (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath`).
  This extends the naturality axiom for a constant symplectomorphism
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_map`): the homotopy
  `(s, t) ↦ Φ (s t) (Λ t)` moves the pair at `t = 1` by symplectomorphisms only.
* **The loop law.** Moving only the first path by a loop `Φ` based at the identity shifts the
  index by twice the Maslov index of the loop (`TauCeti.SymplecticForm.maslovIndex`),
  `μ(Φ Λ, Λ') = μ(Λ, Λ') - 2 μ(Φ)`
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_left`). For a loop based at
  `A`, the second path is moved by `A`: `μ(Φ Λ, A Λ') = μ(Λ, Λ') - 2 μ(Φ)`
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_mapPath_refl`). This is the
  change of the boundary Maslov index of a bundle pair under a change of trivialization along a
  closed boundary component.

The sign in the loop law is that of the conventions of `TauCeti.SymplecticForm.maslovIndex`, which
reads loops in symplectic bases where `ω` has the matrix `Matrix.J`. On `ℂ` with the form
`Im ⟪·, ·⟫`, the rotation loop `t ↦ e^{2π i t}` has Maslov index `-1` in these conventions
(`TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_mul_two_pi_eq`), so the loop law gives
`μ(e^{2π i t} ℝ, ℝ) = 2` for the line `ℝ` turning once around.

The proof of the loop law reads the loop in Darboux coordinates `ℂⁿ`, as a loop of symplectic
matrices. The polar deformation (`TauCeti.GLSymplectic.polarHomotopy`) contracts it, through
loops based at the identity, to the loop of its orthogonal factors, which are complex-linear
unitary maps `W t`. Along this homotopy neither side of the law changes. For a loop of unitary
matrices `μ(W Λ, Λ') - μ(Λ, Λ')` is twice the winding number of `det W`
(`Matrix.UnitaryGroup.pairMaslovIndex_mul_left`), and the Maslov index of the loop is minus that
winding number.

## Main declarations

* `TauCeti.SymplecticForm.LagrangianPath.mapPath`: the image of a path of Lagrangian subspaces
  under a path of linear maps preserving `ω`.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath`: naturality under paths of
  linear symplectic maps.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_left`,
  `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_mapPath_mapPath_refl`: the loop law.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Section 2 (the naturality and loop properties of the index of a Lagrangian path).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Theorem 2.3.7 (the product axiom `μ(Φ Λ) = μ(Λ) + 2 μ(Φ)` for loops).
-/

public section

noncomputable section

open Module Matrix
open scoped unitInterval

namespace TauCeti.SymplecticForm

namespace LagrangianPath

section MapPath

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SymplecticForm V}

/-- The image `t ↦ Φ t (Λ t)` of a path `Λ` of Lagrangian subspaces under a path `Φ` of linear
maps preserving `ω`. -/
def mapPath (Λ : ω.LagrangianPath) {A B : V →L[ℝ] V} (Φ : Path A B)
    (hΦ : ∀ t u v, ω (Φ t u) (Φ t v) = ω u v) : ω.LagrangianPath where
  toFun t := (Λ t).map (Φ t : V →ₗ[ℝ] V)
  exists_frame := by
    obtain ⟨L, hL, Ψ, hc, hΨ, h⟩ := Λ.exists_frame
    refine ⟨L, hL, fun t ↦ (Φ t).comp (Ψ t), Φ.continuous.clm_comp hc,
      fun t u v ↦ by simp [hΦ, hΨ], fun t ↦ ?_⟩
    rw [h t, ← Submodule.map_comp]
    rfl

@[simp]
theorem mapPath_apply (Λ : ω.LagrangianPath) {A B : V →L[ℝ] V} (Φ : Path A B)
    (hΦ : ∀ t u v, ω (Φ t u) (Φ t v) = ω u v) (t : I) :
    Λ.mapPath Φ hΦ t = (Λ t).map (Φ t : V →ₗ[ℝ] V) :=
  (rfl)

/-- The images `(s, t) ↦ Ψ (s, t) (Λ t)` of the subspaces of a path of Lagrangian subspaces under
a continuous two-parameter family of linear maps preserving `ω`, as a homotopy between the paths
they form at `s = 0` and `s = 1`. -/
private def mapHomotopy (Λ : ω.LagrangianPath) (Ψ : C(I × I, V →L[ℝ] V))
    (hΨ : ∀ p u v, ω (Ψ p u) (Ψ p v) = ω u v) {Λ₀ Λ₁ : ω.LagrangianPath}
    (h₀ : ∀ t, (Λ t).map (Ψ (0, t) : V →ₗ[ℝ] V) = Λ₀ t)
    (h₁ : ∀ t, (Λ t).map (Ψ (1, t) : V →ₗ[ℝ] V) = Λ₁ t) : Λ₀.Homotopy Λ₁ where
  toFun p := (Λ p.2).map (Ψ p : V →ₗ[ℝ] V)
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
    refine ⟨L, hL, fun p ↦ (Ψ p).comp (Φ p.2), Ψ.continuous.clm_comp (hc.comp continuous_snd),
      fun p u v ↦ by simp [hΨ, hΦ], fun p ↦ ?_⟩
    rw [h p.2, ← Submodule.map_comp]
    rfl
  apply_zero' := h₀
  apply_one' := h₁

end MapPath

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω : SymplecticForm V} {ω' : SymplecticForm W}

/-- Moving a path of Lagrangian subspaces by a constant linear map preserving `ω` is moving it by
the corresponding linear symplectomorphism. -/
@[simp]
theorem mapPath_refl (Λ : ω.LagrangianPath) (A : V →L[ℝ] V)
    (hA : ∀ t u v, ω (Path.refl A t u) (Path.refl A t v) = ω u v) :
    Λ.mapPath (Path.refl A) hA =
      Λ.map (ω.equivOfMapEq A (by simpa using hA 0))
        (ω.isSymplectomorphism_equivOfMapEq _ (by simpa using hA 0)) :=
  ext fun t ↦ by rw [mapPath_apply, map_apply, coe_equivOfMapEq, Path.refl_apply]

omit [FiniteDimensional ℝ W] in
/-- Moving by a path of linear maps preserving `ω` commutes with a linear symplectomorphism `e`,
which conjugates the path to `t ↦ e ∘ Φ t ∘ e⁻¹`. -/
theorem map_mapPath (Λ : ω.LagrangianPath) {A B : V →L[ℝ] V} (Φ : Path A B)
    (hΦ : ∀ t u v, ω (Φ t u) (Φ t v) = ω u v) (e : V ≃L[ℝ] W)
    (he : IsSymplectomorphism ω ω' e.toLinearEquiv) :
    (Λ.mapPath Φ hΦ).map e.toLinearEquiv he =
      (Λ.map e.toLinearEquiv he).mapPath
        (Φ.map (f := fun C : V →L[ℝ] V ↦ (e : V →L[ℝ] W) ∘L C ∘L (e.symm : W →L[ℝ] V))
          (by fun_prop)) (apply_path_map_conj_apply ω e he hΦ) := by
  refine ext fun t ↦ ?_
  rw [map_apply, mapPath_apply, mapPath_apply, map_apply, ← Submodule.map_comp,
    ← Submodule.map_comp]
  congr 1
  ext v
  simp

/-- A linear map preserving `ω` keeps the dimension of the intersection of two subspaces. -/
private theorem finrank_map_inf_map {f : V →L[ℝ] V} (hf : ∀ u v, ω (f u) (f v) = ω u v)
    (L L' : Submodule ℝ V) :
    finrank ℝ (L.map (f : V →ₗ[ℝ] V) ⊓ L'.map (f : V →ₗ[ℝ] V) : Submodule ℝ V) =
      finrank ℝ (L ⊓ L' : Submodule ℝ V) := by
  rw [← ω.coe_equivOfMapEq (f : V →ₗ[ℝ] V) hf,
    ← Submodule.map_inf _ (ω.equivOfMapEq _ hf).injective, LinearEquiv.finrank_map_eq]

/-- **Naturality under paths of linear symplectic maps.** Moving both paths of Lagrangian subspaces
by the same path `Φ` of linear maps preserving `ω` does not change the Robbin–Salamon index:
`μ(Φ Λ, Φ Λ') = μ(Λ, Λ')`. -/
@[simp]
theorem pairMaslovIndex_mapPath (Λ Λ' : ω.LagrangianPath) {A B : V →L[ℝ] V} (Φ : Path A B)
    (hΦ : ∀ t u v, ω (Φ t u) (Φ t v) = ω u v) :
    (Λ.mapPath Φ hΦ).pairMaslovIndex (Λ'.mapPath Φ hΦ) = Λ.pairMaslovIndex Λ' := by
  -- Move both paths by `Φ (s t)`, from the constant symplectomorphism `A = Φ 0` at `s = 0` to `Φ`
  -- at `s = 1`. At `t = 0` the pair stays fixed, and at `t = 1` it moves by the symplectomorphisms
  -- `Φ s`, which keep the dimension of the intersection.
  let Ψ : C(I × I, V →L[ℝ] V) := ⟨fun p ↦ Φ (p.1 * p.2), by fun_prop⟩
  have hΨ (p : I × I) : ∀ u v, ω (Ψ p u) (Ψ p v) = ω u v := hΦ _
  have hA : ∀ t u v, ω (Path.refl A t u) (Path.refl A t v) = ω u v := fun _ ↦ by
    simpa using hΦ 0
  have h₀ (M : ω.LagrangianPath) (t : I) :
      (M t).map (Ψ (0, t) : V →ₗ[ℝ] V) = M.mapPath (Path.refl A) hA t := by
    rw [mapPath_apply]
    simp [Ψ]
  have h₁ (M : ω.LagrangianPath) (t : I) :
      (M t).map (Ψ (1, t) : V →ₗ[ℝ] V) = M.mapPath Φ hΦ t := by
    rw [mapPath_apply]
    simp [Ψ]
  rw [← pairMaslovIndex_eq_of_homotopy_of_finrank_eq (Λ.mapHomotopy Ψ hΨ (h₀ Λ) (h₁ Λ))
      (Λ'.mapHomotopy Ψ hΨ (h₀ Λ') (h₁ Λ')) (k₀ := finrank ℝ (Λ 0 ⊓ Λ' 0 : Submodule ℝ V))
      (k₁ := finrank ℝ (Λ 1 ⊓ Λ' 1 : Submodule ℝ V)) (fun s ↦ finrank_map_inf_map (hΨ _) _ _)
      (fun s ↦ finrank_map_inf_map (hΨ _) _ _),
    mapPath_refl, mapPath_refl, pairMaslovIndex_map]

/-! ### The loop law in `ℂⁿ` -/

section EuclideanSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real-linear map of `ℂⁿ` of a symplectic matrix in real coordinates, as a continuous linear
map. -/
private def realCoordCLM (M : GLSymplectic n ℝ) : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n :=
  LinearMap.toContinuousLinearMap (realCoordLin ((M : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))

private theorem realCoordCLM_apply (M : GLSymplectic n ℝ) (v : EuclideanSpace ℂ n) :
    realCoordCLM M v = realCoordLin ((M : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) v :=
  (rfl)

private theorem continuous_realCoordCLM : Continuous (realCoordCLM (n := n)) := by
  refine continuous_clm_apply.2 fun v ↦ ?_
  simp only [realCoordCLM_apply, realCoordLin_apply]
  fun_prop

private theorem realCoordCLM_apply_apply (M : GLSymplectic n ℝ) (u v : EuclideanSpace ℂ n) :
    imInnerSymplecticForm _ (realCoordCLM M u) (realCoordCLM M v) =
      imInnerSymplecticForm _ u v :=
  BilinForm.isIsometry_iff.1
    (isIsometry_realCoordLin (GLSymplectic.mem_iff_mem_symplecticGroup.1 M.property)) u v

@[simp]
private theorem realCoordCLM_one : realCoordCLM (1 : GLSymplectic n ℝ) = 1 := by
  ext v
  simp [realCoordCLM_apply]

/-- **The polar deformation of a loop of symplectic maps of `ℂⁿ`.** A loop `Φ` of real-linear maps
of `ℂⁿ` preserving `Im ⟪·, ·⟫`, based at the identity, is homotopic through such loops based at the
identity to a loop of unitary matrices `W`, acting by `v ↦ W t v`. -/
private theorem exists_homotopy_unitary
    (Φ : Path (1 : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) 1)
    (hΦ : ∀ t u v, imInnerSymplecticForm _ (Φ t u) (Φ t v) = imInnerSymplecticForm _ u v) :
    ∃ (W : Path (1 : unitaryGroup n ℂ) 1)
      (F : C(I × I, EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n)),
      (∀ p u v, imInnerSymplecticForm _ (F p u) (F p v) = imInnerSymplecticForm _ u v) ∧
      (∀ t, F (0, t) = Φ t) ∧ (∀ s, F (s, 0) = 1) ∧ (∀ s, F (s, 1) = 1) ∧
      ∀ t v, F (1, t) v = WithLp.toLp 2 ((W t : Matrix n n ℂ) *ᵥ WithLp.ofLp v) := by
  -- The symplectic matrices `P t` of `Φ t` form a loop based at the identity, and the polar
  -- deformation contracts it to the loop of its orthogonal polar factors.
  obtain ⟨P, hP⟩ := exists_continuous_realCoordLin_eq Φ.continuous hΦ
  have hP₀ : P 0 = 1 :=
    Subtype.ext (Units.ext (realCoordLin_inj.1 (by simp [hP, Module.End.one_eq_id])))
  have hP₁ : P 1 = 1 :=
    Subtype.ext (Units.ext (realCoordLin_inj.1 (by simp [hP, Module.End.one_eq_id])))
  let D := GLSymplectic.polarHomotopy (n := n)
  let e := unitaryGroupEquivSymplecticInfOrthogonal (n := n)
  refine ⟨⟨⟨fun t ↦ e.symm (GLSymplectic.polarUnitary (P t)),
      e.symm.continuous.comp (GLSymplectic.continuous_polarUnitary.comp P.continuous)⟩,
      by simp [hP₀], by simp [hP₁]⟩,
    ⟨fun p ↦ realCoordCLM (D (p.1, P p.2)), continuous_realCoordCLM.comp
      (D.continuous.comp (continuous_fst.prodMk (P.continuous.comp continuous_snd)))⟩,
    fun p ↦ realCoordCLM_apply_apply _, fun t ↦ ?_, fun s ↦ by simp [D, hP₀],
    fun s ↦ by simp [D, hP₁], fun t v ↦ ?_⟩
  · ext v
    simp [D, realCoordCLM_apply, hP]
  · -- At the end of the deformation, `P t` is the realification of a unitary matrix.
    have hD : D (1, P t) = GLSymplectic.ofUnitary (e.symm (GLSymplectic.polarUnitary (P t))) := by
      rw [ContinuousMap.Homotopy.apply_one, GLSymplectic.ofUnitary_apply]
      simp [e]
    simp only [ContinuousMap.coe_mk, hD, realCoordCLM_apply, GLSymplectic.coe_ofUnitary,
      realCoordLin_realify, Path.coe_mk_mk]

/-- The Maslov index of a loop of unitary matrices acting on `ℂⁿ`, based at the identity, is minus
the winding number of its determinant. -/
private theorem maslovIndex_eq_neg_degree
    {g : Path (1 : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) 1}
    (hg : ∀ t u v, imInnerSymplecticForm _ (g t u) (g t v) = imInnerSymplecticForm _ u v)
    {W : Path (1 : unitaryGroup n ℂ) 1}
    (hgW : ∀ t v, g t v = WithLp.toLp 2 ((W t : Matrix n n ℂ) *ᵥ WithLp.ofLp v)) :
    (imInnerSymplecticForm _).maslovIndex g hg =
      -Circle.degree (W.map UnitaryGroup.continuous_detCircle) := by
  -- The normalized determinant of `W t`, acting on `ℂⁿ`, is `det (W t)`.
  obtain ⟨θ, hθ⟩ := Circle.exists_lift (W.map UnitaryGroup.continuous_detCircle)
  have h := maslovIndex_imInnerSymplecticForm_mul_two_pi_eq g hg
    (k := fun t ↦ (UnitaryGroup.toLinearIsometryEquiv (W t)).toContinuousLinearEquiv)
    (fun t v ↦ by rw [hgW]; simp) θ.continuous fun t ↦ ?_
  · have hd := Circle.sub_eq_degree_mul _ θ.continuous hθ
    have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have : ((imInnerSymplecticForm (EuclideanSpace ℂ n)).maslovIndex g hg : ℝ) =
        -(Circle.degree (W.map UnitaryGroup.continuous_detCircle) : ℝ) :=
      mul_right_cancel₀ h2π (by linarith)
    exact_mod_cast this
  · refine Circle.ext ?_
    rw [hθ, ContinuousLinearEquiv.coe_normalizedDet]
    have hdet : LinearMap.det
        ((UnitaryGroup.toLinearIsometryEquiv (W t)).toContinuousLinearEquiv.toLinearEquiv :
          EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) = (W t : Matrix n n ℂ).det :=
      UnitaryGroup.det_toLinearIsometryEquiv (W t)
    rw [hdet, ← UnitaryGroup.coe_detCircle, Circle.norm_coe, Complex.ofReal_one, div_one]
    rfl

/-- Moving the first path of Lagrangian subspaces of `ℂⁿ` by a loop of unitary matrices based at
the identity adds twice the winding number of its determinant to the Robbin–Salamon index. -/
private theorem pairMaslovIndex_mapPath_left_of_unitary
    (Λ Λ' : (imInnerSymplecticForm (EuclideanSpace ℂ n)).LagrangianPath)
    {g : Path (1 : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) 1}
    (hg : ∀ t u v, imInnerSymplecticForm _ (g t u) (g t v) = imInnerSymplecticForm _ u v)
    {W : Path (1 : unitaryGroup n ℂ) 1}
    (hgW : ∀ t v, g t v = WithLp.toLp 2 ((W t : Matrix n n ℂ) *ᵥ WithLp.ofLp v)) :
    (Λ.mapPath g hg).pairMaslovIndex Λ' =
      Λ.pairMaslovIndex Λ' + 2 * Circle.degree (W.map UnitaryGroup.continuous_detCircle) := by
  -- In unitary frames `γ`, `δ` of `Λ`, `Λ'`, the moved path has the frames `W γ`.
  obtain ⟨_, _, γ, hγ⟩ := Λ.exists_path_realImage_eq _ (IsSymplectomorphism.refl _)
  obtain ⟨_, _, δ, hδ⟩ := Λ'.exists_path_realImage_eq _ (IsSymplectomorphism.refl _)
  have hWγ (t : I) : ((W.mul γ t : unitaryGroup n ℂ) : Matrix n n ℂ).realImage =
      (Λ.mapPath g hg t).map (LinearEquiv.refl ℝ (EuclideanSpace ℂ n) :
        EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n) := by
    have hlin : realCoordLin (W t : Matrix n n ℂ).realify = (g t : _ →ₗ[ℝ] _) := by
      ext v
      rw [realCoordLin_realify, ContinuousLinearMap.coe_coe, hgW]
    rw [Path.mul_apply, UnitaryGroup.mul_val, ← realCoordMul_realify, realImage_realCoordMul,
      hlin, hγ, mapPath_apply]
    simp
  rw [(Λ.mapPath g hg).pairMaslovIndex_eq Λ' _ (IsSymplectomorphism.refl _) _ δ hWγ hδ,
    UnitaryGroup.pairMaslovIndex_mul_left,
    Λ.pairMaslovIndex_eq Λ' _ (IsSymplectomorphism.refl _) γ δ hγ hδ]

omit [DecidableEq n] in
/-- **The loop law in `ℂⁿ`.** -/
private theorem pairMaslovIndex_mapPath_left_euclideanSpace
    (Λ Λ' : (imInnerSymplecticForm (EuclideanSpace ℂ n)).LagrangianPath)
    (Φ : Path (1 : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) 1)
    (hΦ : ∀ t u v, imInnerSymplecticForm _ (Φ t u) (Φ t v) = imInnerSymplecticForm _ u v) :
    (Λ.mapPath Φ hΦ).pairMaslovIndex Λ' =
      Λ.pairMaslovIndex Λ' - 2 * (imInnerSymplecticForm _).maslovIndex Φ hΦ := by
  classical
  -- Deform `Φ` to a loop `g` of unitary matrices `W t`; neither side changes along the way.
  obtain ⟨W, F, hF, hF₀, hF0, hF1, hFW⟩ := exists_homotopy_unitary Φ hΦ
  let g : Path (1 : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) 1 :=
    ⟨⟨fun t ↦ F (1, t), by fun_prop⟩, hF0 1, hF1 1⟩
  have hg (t : I) : ∀ u v, imInnerSymplecticForm _ (g t u) (g t v) =
      imInnerSymplecticForm _ u v :=
    hF (1, t)
  have hμ : (imInnerSymplecticForm _).maslovIndex Φ hΦ =
      (imInnerSymplecticForm _).maslovIndex g hg :=
    (imInnerSymplecticForm _).maslovIndex_eq_of_homotopy Φ g F hF hF₀ (fun _ ↦ rfl)
      fun s ↦ (hF0 s).trans (hF1 s).symm
  -- The deformation is a homotopy of the first path relative to its endpoints.
  have hpair : (Λ.mapPath Φ hΦ).pairMaslovIndex Λ' = (Λ.mapPath g hg).pairMaslovIndex Λ' :=
    pairMaslovIndex_eq_of_homotopy_rel
      (Λ.mapHomotopy F hF (fun t ↦ by rw [hF₀]; rfl) fun t ↦ rfl) (Homotopy.refl Λ')
      (fun s ↦ by simp [mapHomotopy, hF0]) (fun s ↦ by simp [mapHomotopy, hF1])
      (fun s ↦ Homotopy.refl_apply (Λ₀ := Λ') (s, 0))
      fun s ↦ Homotopy.refl_apply (Λ₀ := Λ') (s, 1)
  rw [hpair, pairMaslovIndex_mapPath_left_of_unitary Λ Λ' hg (W := W) hFW, hμ,
    maslovIndex_eq_neg_degree hg (W := W) hFW]
  push_cast
  ring

end EuclideanSpace

/-- **The loop law.** Moving the first of two paths of Lagrangian subspaces by a loop `Φ` of linear
maps preserving `ω`, based at the identity, changes the Robbin–Salamon index by twice the Maslov
index of the loop: `μ(Φ Λ, Λ') = μ(Λ, Λ') - 2 μ(Φ)`. -/
theorem pairMaslovIndex_mapPath_left (Λ Λ' : ω.LagrangianPath) (Φ : Path (1 : V →L[ℝ] V) 1)
    (hΦ : ∀ t u v, ω (Φ t u) (Φ t v) = ω u v) :
    (Λ.mapPath Φ hΦ).pairMaslovIndex Λ' = Λ.pairMaslovIndex Λ' - 2 * ω.maslovIndex Φ hΦ := by
  -- Read everything in Darboux coordinates `e : V ≃ ℂᵐ`, where `Φ` becomes `e ∘ Φ ∘ e⁻¹`.
  obtain ⟨m, e₀, he₀⟩ := exists_isSymplectomorphism_euclideanSpace ω
  let e := e₀.toContinuousLinearEquiv
  have he : IsSymplectomorphism ω (imInnerSymplecticForm _) e.toLinearEquiv := he₀
  let Φ' := Φ.map (f := fun C : V →L[ℝ] V ↦
    (e : V →L[ℝ] EuclideanSpace ℂ (Fin m)) ∘L C ∘L (e.symm : EuclideanSpace ℂ (Fin m) →L[ℝ] V))
    (by fun_prop)
  have hΦ' := apply_path_map_conj_apply ω e he hΦ
  have h1 : (e : V →L[ℝ] EuclideanSpace ℂ (Fin m)) ∘L 1 ∘L
      (e.symm : EuclideanSpace ℂ (Fin m) →L[ℝ] V) = 1 := by
    ext v
    simp
  let Φ₁ : Path (1 : EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m)) 1 :=
    Φ'.cast h1.symm h1.symm
  have hΦ₁ : ∀ t u v, imInnerSymplecticForm _ (Φ₁ t u) (Φ₁ t v) = imInnerSymplecticForm _ u v :=
    hΦ'
  have hΛ : (Λ.map e.toLinearEquiv he).mapPath Φ' hΦ' =
      (Λ.map e.toLinearEquiv he).mapPath Φ₁ hΦ₁ :=
    ext fun _ ↦ rfl
  rw [← pairMaslovIndex_map (Λ.mapPath Φ hΦ) Λ' e.toLinearEquiv he, map_mapPath, hΛ,
    ← pairMaslovIndex_map Λ Λ' e.toLinearEquiv he, ← ω.maslovIndex_map_conj e he Φ hΦ,
    (imInnerSymplecticForm _).maslovIndex_congr Φ' Φ₁ hΦ' fun _ ↦ rfl]
  exact pairMaslovIndex_mapPath_left_euclideanSpace (Λ.map e.toLinearEquiv he)
    (Λ'.map e.toLinearEquiv he) Φ₁ hΦ₁

/-- **The loop law, at any base point.** Moving the first of two paths of Lagrangian subspaces by a
loop `Φ` of linear maps preserving `ω` based at `A`, and the second by the constant map `A`,
changes the Robbin–Salamon index by twice the Maslov index of the loop:
`μ(Φ Λ, A Λ') = μ(Λ, Λ') - 2 μ(Φ)`. -/
theorem pairMaslovIndex_mapPath_mapPath_refl (Λ Λ' : ω.LagrangianPath) {A : V →L[ℝ] V}
    (Φ : Path A A) (hΦ : ∀ t u v, ω (Φ t u) (Φ t v) = ω u v)
    (hA : ∀ t u v, ω (Path.refl A t u) (Path.refl A t v) = ω u v) :
    (Λ.mapPath Φ hΦ).pairMaslovIndex (Λ'.mapPath (Path.refl A) hA) =
      Λ.pairMaslovIndex Λ' - 2 * ω.maslovIndex Φ hΦ := by
  -- Write `Φ = A ∘ (A⁻¹ ∘ Φ)`, where `A⁻¹ ∘ Φ` is a loop based at the identity.
  have hA₀ : ∀ u v, ω (A u) (A v) = ω u v := by simpa using hA 0
  let a := ω.equivOfMapEq A hA₀
  have ha := ω.isSymplectomorphism_equivOfMapEq _ hA₀
  let B : V →L[ℝ] V := a.symm.toContinuousLinearEquiv
  have hBA : B * A = 1 := by
    ext v
    simpa [B, a] using a.symm_apply_apply v
  have hB : ∀ t u v, ω (Path.refl B t u) (Path.refl B t v) = ω u v := fun _ ↦ ha.symm.apply
  let Ψ : Path (1 : V →L[ℝ] V) 1 := ((Path.refl B).mul Φ).cast hBA.symm hBA.symm
  have hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v := ω.apply_path_mul_apply hB hΦ
  have hΛ : Λ.mapPath Φ hΦ = (Λ.mapPath Ψ hΨ).map a ha := by
    refine ext fun t ↦ ?_
    rw [map_apply, mapPath_apply, mapPath_apply, ← Submodule.map_comp]
    congr 1
    ext v
    have h := (ω.equivOfMapEq A hA₀).apply_symm_apply (Φ t v)
    rw [ω.equivOfMapEq_apply] at h
    simpa [Ψ, B, a] using h.symm
  have hμ : ω.maslovIndex Ψ hΨ = ω.maslovIndex Φ hΦ := by
    rw [ω.maslovIndex_congr Ψ ((Path.refl B).mul Φ) hΨ fun _ ↦ rfl,
      ω.maslovIndex_mul (Path.refl B) Φ hB hΦ, ω.maslovIndex_refl B hB, zero_add]
  rw [hΛ, mapPath_refl, pairMaslovIndex_map, pairMaslovIndex_mapPath_left, hμ]

end LagrangianPath

end TauCeti.SymplecticForm
