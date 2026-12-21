/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.GraphPair
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Localization
import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# The localization axiom for the Robbin–Salamon index of pairs of Lagrangian paths

Let `(V, ω)` be a finite-dimensional symplectic vector space and `L`, `L'` a pair of transverse
Lagrangian subspaces, `V = L ⊕ L'`. The graph

`Gr C = {x + C x | x ∈ L}`

of a linear map `C : L → L'` is Lagrangian exactly when `C` is *symmetric*, in the sense that the
bilinear form `(x, y) ↦ ω x (C y)` on `L` (`TauCeti.SymplecticForm.graphForm`) is symmetric
(`TauCeti.SymplecticForm.isLagrangian_range_iff_isSymm_graphForm`). This file computes the
Robbin–Salamon index `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex` of a pair of paths of
such graphs.

**Coordinates adapted to the splitting.** For a basis `b` of `L`, the map sending `x + y`
(`x ∈ L`, `y ∈ L'`) to the vector of `ℂⁿ` with coordinates `b.repr x i + i ω (b i) y` is a linear
symplectomorphism onto `ℂⁿ` with the form `Im ⟪·, ·⟫`
(`TauCeti.SymplecticForm.exists_isSymplectomorphism_euclideanSpace_apply_add`). It sends `L` to
`ℝⁿ` and `L'` to `i ℝⁿ`, and the graph of `C` to the graph `{ξ + i M ξ}` of the real matrix
`M i j = ω (b i) (C (b j))`, the Gram matrix of the form of `C`.

**Paths of graphs.** A family `t ↦ A t` of symmetric maps `L → L'`, continuous at every vector,
defines a path of Lagrangian subspaces `t ↦ Gr (A t)`
(`TauCeti.SymplecticForm.LagrangianPath.graph`). It is the image of `L` under the shears
`x + y ↦ x + A t x + y`, which preserve `ω` because `A t` is symmetric.

**Localization**
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm`). If the
paths `Λ` and `Λ'` are the graphs of continuous families `A` and `B` of maps `L → L'`, then

`μ(Λ, Λ') = (sign Q₁ - sign Q₀) / 2`, where `Q_t x = ω x ((A t - B t) x)`

and `sign Q` is the signature `sigPos Q - sigNeg Q` of a quadratic form on `L`. Read in the adapted
coordinates, this is the localization axiom for pairs of paths of matrix graphs,
`Matrix.UnitaryGroup.pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley`. The symmetry of `A t`
and `B t` needs no hypothesis: it follows from `Λ t` and `Λ' t` being Lagrangian. Taking `B = 0`,
for which `Λ'` is the constant path at `L`, gives the localization axiom of Robbin and Salamon,
`μ(Gr A, L) = (sign (A 1) - sign (A 0)) / 2`
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_const_eq_sigPos_sub_sigNeg_graphForm`):
the index depends only on the signatures of the forms `x ↦ ω x (A t x)` at the ends.

## Main declarations

* `TauCeti.SymplecticForm.exists_isSymplectomorphism_euclideanSpace_apply_add`: Darboux
  coordinates adapted to a pair of transverse Lagrangian subspaces.
* `TauCeti.SymplecticForm.graphForm`: the bilinear form `(x, y) ↦ ω x (C y)` of `C : L → L'`.
* `TauCeti.SymplecticForm.isLagrangian_range_iff_isSymm_graphForm`: the graph of `C` is Lagrangian
  exactly when this form is symmetric.
* `TauCeti.SymplecticForm.LagrangianPath.graph`: the path of graphs of a continuous family of
  symmetric maps `L → L'`.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm`: the
  localization axiom for pairs of paths of graphs.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_const_eq_sigPos_sub_sigNeg_graphForm`:
  the localization axiom relative to the constant path `L`.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 2.3 and Theorem 3.2 (the localization axiom).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.3 (Lagrangian subspaces transverse to a given one are graphs of
  symmetric maps).
-/

public section

noncomputable section

open Module Matrix Matrix.UnitaryGroup
open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {L L' : Submodule ℝ V}

/-! ### Coordinates adapted to a pair of transverse Lagrangian subspaces -/

section Coordinates

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ V] in
/-- Pairing a vector `x` of `L` with `y` through the coordinates of `x` in a basis of `L`. -/
private theorem sum_repr_mul_apply (b : Basis ι ℝ L) (x : L) (y : V) :
    ∑ i, b.repr x i * ω (b i) y = ω x y := by
  have hx : (x : V) = ∑ i, b.repr x i • (b i : V) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [hx]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

variable (ω) in
/-- The coordinates adapted to the splitting `V = L ⊕ L'` and a basis `b` of `L`: the vector
`x + y` goes to the vector with coordinates `b.repr x i + i ω (b i) y`. -/
private def adaptedCoord (h : IsCompl L L') (b : Basis ι ℝ L) : V →ₗ[ℝ] EuclideanSpace ℂ ι where
  toFun v := WithLp.toLp 2 fun i ↦
    ⟨b.repr (L.projectionOnto L' h v) i, ω (b i) (L'.projection L h.symm v)⟩
  map_add' u v := PiLp.ext fun i ↦ Complex.ext (by simp) (by simp)
  map_smul' c v := PiLp.ext fun i ↦ Complex.ext (by simp) (by simp)

omit [FiniteDimensional ℝ V] [Fintype ι] in
private theorem adaptedCoord_apply_add (h : IsCompl L L') (b : Basis ι ℝ L) {x y : V}
    (hx : x ∈ L) (hy : y ∈ L') :
    adaptedCoord ω h b (x + y) =
      WithLp.toLp 2 fun i ↦ ⟨b.repr ⟨x, hx⟩ i, ω (b i) y⟩ := by
  refine PiLp.ext fun i ↦ Complex.ext ?_ ?_
  · simp [adaptedCoord, Submodule.projectionOnto_apply_of_mem_left h hx,
      Submodule.projectionOnto_apply_of_mem_right h hy]
  · simp [adaptedCoord, Submodule.projection_apply_of_mem_left h.symm hy,
      Submodule.projection_apply_of_mem_right h.symm hx]

omit [FiniteDimensional ℝ V] in
/-- The adapted coordinates preserve the symplectic forms. -/
private theorem imInnerSymplecticForm_adaptedCoord (hL : ω.IsLagrangian L)
    (hL' : ω.IsLagrangian L') (h : IsCompl L L') (b : Basis ι ℝ L) (u v : V) :
    imInnerSymplecticForm _ (adaptedCoord ω h b u) (adaptedCoord ω h b v) = ω u v := by
  -- Split `u = x + y` and `v = x' + y'` along `L ⊕ L'`.
  set x := L.projection L' h u
  set y := L'.projection L h.symm u
  set x' := L.projection L' h v
  set y' := L'.projection L h.symm v
  have hu : u = x + y := (Submodule.projection_add_projection_eq_self h u).symm
  have hv : v = x' + y' := (Submodule.projection_add_projection_eq_self h v).symm
  have hx : x ∈ L := Submodule.projection_apply_mem h u
  have hy : y ∈ L' := Submodule.projection_apply_mem h.symm u
  have hx' : x' ∈ L := Submodule.projection_apply_mem h v
  have hy' : y' ∈ L' := Submodule.projection_apply_mem h.symm v
  -- Only the mixed terms of `ω (x + y) (x' + y')` survive, since `L` and `L'` are isotropic.
  have hω : ω u v = ω x y' - ω x' y := by
    have h₁ := hL.symplecticForm_apply_eq_zero hx hx'
    have h₂ := hL'.symplecticForm_apply_eq_zero hy hy'
    have h₃ := ω.neg_eq x' y
    rw [hu, hv]
    simp only [map_add, LinearMap.add_apply] at h₁ h₂ h₃ ⊢
    linarith
  rw [hω, hu, hv, adaptedCoord_apply_add h b hx hy, adaptedCoord_apply_add h b hx' hy',
    imInnerSymplecticForm_apply, PiLp.inner_apply, Complex.im_sum,
    ← sum_repr_mul_apply b ⟨x, hx⟩ y', ← sum_repr_mul_apply b ⟨x', hx'⟩ y,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

omit [FiniteDimensional ℝ V] [Fintype ι] in
/-- The adapted coordinates are injective: a vector `x + y` with `x = 0` and `ω (b i) y = 0` for all
`i` has `y` in `L ∩ L' = 0`. -/
private theorem injective_adaptedCoord [Finite ι] (hL : ω.IsLagrangian L) (h : IsCompl L L')
    (b : Basis ι ℝ L) : Function.Injective (adaptedCoord ω h b) := by
  have := Fintype.ofFinite ι
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hre (i : ι) := congrArg (fun w : EuclideanSpace ℂ ι ↦ (w i).re) hv
  have him (i : ι) := congrArg (fun w : EuclideanSpace ℂ ι ↦ (w i).im) hv
  simp only [adaptedCoord, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply, Complex.zero_re,
    Complex.zero_im] at hre him
  have hx : L.projectionOnto L' h v = 0 := b.repr.injective (Finsupp.ext fun i ↦ by simp [hre i])
  -- The `L'`-component is `ω`-orthogonal to `L`, hence lies in `L`.
  have hy : L'.projection L h.symm v ∈ L := by
    refine isCoisotropic_iff.1 hL.isCoisotropic _ (mem_orthogonal_iff.2 fun z hz ↦ ?_)
    rw [← sum_repr_mul_apply b ⟨z, hz⟩]
    simp [him]
  have hy0 : L'.projection L h.symm v = 0 :=
    (Submodule.disjoint_def.1 h.disjoint) _ hy (Submodule.projection_apply_mem h.symm v)
  rw [← Submodule.projection_add_projection_eq_self h v, hy0, add_zero, Submodule.projection_apply,
    hx, ZeroMemClass.coe_zero]

/-- **Darboux coordinates adapted to a pair of transverse Lagrangian subspaces.** Let `L` and `L'`
be Lagrangian subspaces of `(V, ω)` with `V = L ⊕ L'`, and `b` a basis of `L`. There is a linear
symplectomorphism `e` of `(V, ω)` onto `ℂⁿ` with the form `Im ⟪·, ·⟫` which sends `x + y`, for
`x ∈ L` and `y ∈ L'`, to the vector with coordinates `b.repr x i + i ω (b i) y`. In particular it
sends `L` onto `ℝⁿ` and `L'` onto `i ℝⁿ`. -/
theorem exists_isSymplectomorphism_euclideanSpace_apply_add (hL : ω.IsLagrangian L)
    (hL' : ω.IsLagrangian L') (h : IsCompl L L') (b : Basis ι ℝ L) :
    ∃ e : V ≃ₗ[ℝ] EuclideanSpace ℂ ι, IsSymplectomorphism ω (imInnerSymplecticForm _) e ∧
      ∀ x (hx : x ∈ L), ∀ y ∈ L',
        e (x + y) = WithLp.toLp 2 fun i ↦ ⟨b.repr ⟨x, hx⟩ i, ω (b i) y⟩ := by
  have hdim : finrank ℝ V = finrank ℝ (EuclideanSpace ℂ ι) := by
    rw [← hL.two_mul_finrank, finrank_real_of_complex, finrank_euclideanSpace,
      finrank_eq_card_basis b]
  have hinj := injective_adaptedCoord hL h b
  let e := LinearEquiv.ofBijective (adaptedCoord ω h b)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
  exact ⟨e, isSymplectomorphism_iff.2 (imInnerSymplecticForm_adaptedCoord hL hL' h b),
    fun x hx y hy ↦ adaptedCoord_apply_add h b hx hy⟩

end Coordinates

/-! ### Graphs of maps to a transverse Lagrangian subspace -/

variable (ω) in
/-- The bilinear form `(x, y) ↦ ω x (C y)` on `L` of a linear map `C : L → L'`. Its graph
`{x + C x | x ∈ L}` is Lagrangian when `L` and `L'` are transverse Lagrangian subspaces and this
form is symmetric. -/
def graphForm (C : L →ₗ[ℝ] L') : LinearMap.BilinForm ℝ L :=
  ω.toBilinForm.compl₁₂ L.subtype (L'.subtype ∘ₗ C)

omit [FiniteDimensional ℝ V] in
/-- The form of `C` pairs `x` with `C y`. -/
@[simp]
theorem graphForm_apply (C : L →ₗ[ℝ] L') (x y : L) : ω.graphForm C x y = ω x (C y) :=
  (rfl)

omit [FiniteDimensional ℝ V] in
/-- If the graph `{x + C x}` of a map `C : L → L'` between isotropic subspaces is isotropic, then
the form `(x, y) ↦ ω x (C y)` of `C` is symmetric. -/
theorem isSymm_graphForm_of_isIsotropic (hL : ω.IsIsotropic L) (hL' : ω.IsIsotropic L')
    {C : L →ₗ[ℝ] L'} (hC : ω.IsIsotropic (LinearMap.range (L.subtype + L'.subtype ∘ₗ C))) :
    (ω.graphForm C).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun x y ↦ ?_
  have h₀ : ω (x + C x) (y + C y) = 0 := isIsotropic_iff.1 hC _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have h₁ : ω x y = 0 := isIsotropic_iff.1 hL _ x.property _ y.property
  have h₂ : ω (C x) (C y) = 0 := isIsotropic_iff.1 hL' _ (C x).property _ (C y).property
  have h₃ := ω.neg_eq (C x : V) y
  simp only [graphForm_apply, map_add, LinearMap.add_apply] at h₀ h₁ h₂ h₃ ⊢
  linarith

/-- The shear `v ↦ v + C (π v)` of `V = L ⊕ L'`, for the projection `π` onto `L` along `L'`. It
sends `L` onto the graph of `C`. -/
private def shear (h : IsCompl L L') (C : L →ₗ[ℝ] L') : V →ₗ[ℝ] V :=
  LinearMap.id + L'.subtype ∘ₗ C ∘ₗ L.projectionOnto L' h

omit [FiniteDimensional ℝ V] in
private theorem shear_apply (h : IsCompl L L') (C : L →ₗ[ℝ] L') (v : V) :
    shear h C v = v + C (L.projectionOnto L' h v) :=
  (rfl)

omit [FiniteDimensional ℝ V] in
/-- The shear of a map with symmetric form preserves `ω`. -/
private theorem apply_shear_apply_shear (hL' : ω.IsIsotropic L') (h : IsCompl L L')
    {C : L →ₗ[ℝ] L'} (hC : (ω.graphForm C).IsSymm) (u v : V) :
    ω (shear h C u) (shear h C v) = ω u v := by
  -- Split `u` and `v` along `L ⊕ L'`.
  obtain ⟨x, y, hy, rfl⟩ : ∃ (x : L) (y : V), y ∈ L' ∧ u = x + y :=
    ⟨L.projectionOnto L' h u, _, Submodule.projection_apply_mem h.symm u,
      (Submodule.projection_add_projection_eq_self h u).symm⟩
  obtain ⟨x', y', hy', rfl⟩ : ∃ (x : L) (y : V), y ∈ L' ∧ v = x + y :=
    ⟨L.projectionOnto L' h v, _, Submodule.projection_apply_mem h.symm v,
      (Submodule.projection_add_projection_eq_self h v).symm⟩
  -- Only the cross terms `ω x (C x') + ω (C x) x'` are new, and they cancel by symmetry.
  have h₁ := isIsotropic_iff.1 hL' _ hy _ (C x').property
  have h₂ := isIsotropic_iff.1 hL' _ (C x).property _ hy'
  have h₃ := isIsotropic_iff.1 hL' _ (C x).property _ (C x').property
  have h₄ := ω.neg_eq (C x : V) x'
  have h₅ := hC.eq x x'
  simp only [shear_apply, map_add, Submodule.projectionOnto_apply_left,
    Submodule.projectionOnto_apply_of_mem_right h hy,
    Submodule.projectionOnto_apply_of_mem_right h hy', add_zero, map_zero, ZeroMemClass.coe_zero,
    graphForm_apply, LinearMap.add_apply] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith

omit [FiniteDimensional ℝ V] in
/-- The shear of `C` sends `L` onto the graph of `C`. -/
private theorem map_shear (h : IsCompl L L') (C : L →ₗ[ℝ] L') :
    L.map (shear h C) = LinearMap.range (L.subtype + L'.subtype ∘ₗ C) := by
  have hmap : L.map (shear h C) = LinearMap.range (shear h C ∘ₗ L.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hmap]
  congr 1
  ext x
  simp [shear_apply, Submodule.projectionOnto_apply_left h]

namespace LagrangianPath

/-- **The path of graphs** `t ↦ {x + A t x | x ∈ L}` of a family of linear maps `A t : L → L'`,
continuous at each vector, whose forms `(x, y) ↦ ω x (A t y)` are symmetric, for transverse
Lagrangian subspaces `L` and `L'`. It is the image of `L` under the shears `v ↦ v + A t (π v)`,
`π` the projection onto `L` along `L'`, which preserve `ω`. -/
def graph (hL : ω.IsLagrangian L) (hL' : ω.IsLagrangian L') (h : IsCompl L L')
    (A : I → L →ₗ[ℝ] L') (hA : ∀ x, Continuous fun t ↦ A t x)
    (hsymm : ∀ t, (ω.graphForm (A t)).IsSymm) : ω.LagrangianPath where
  toFun t := LinearMap.range (L.subtype + L'.subtype ∘ₗ A t)
  exists_frame := by
    refine ⟨L, hL, fun t ↦ LinearMap.toContinuousLinearMap (shear h (A t)),
      continuous_clm_apply.2 fun v ↦ ?_,
      fun t ↦ apply_shear_apply_shear hL'.isIsotropic h (hsymm t), fun t ↦ (map_shear h (A t)).symm⟩
    simp only [LinearMap.coe_toContinuousLinearMap', shear_apply]
    exact continuous_const.add (continuous_subtypeVal.comp (hA _))

/-- The subspace of the path of graphs at time `t` is the graph of `A t`. -/
@[simp]
theorem graph_apply (hL : ω.IsLagrangian L) (hL' : ω.IsLagrangian L') (h : IsCompl L L')
    (A : I → L →ₗ[ℝ] L') (hA : ∀ x, Continuous fun t ↦ A t x)
    (hsymm : ∀ t, (ω.graphForm (A t)).IsSymm) (t : I) :
    graph hL hL' h A hA hsymm t = LinearMap.range (L.subtype + L'.subtype ∘ₗ A t) :=
  (rfl)

end LagrangianPath

/-- For transverse Lagrangian subspaces `L` and `L'`, the graph `{x + C x | x ∈ L}` of a linear map
`C : L → L'` is Lagrangian exactly when the form `(x, y) ↦ ω x (C y)` of `C` is symmetric. -/
theorem isLagrangian_range_iff_isSymm_graphForm (hL : ω.IsLagrangian L)
    (hL' : ω.IsLagrangian L') (h : IsCompl L L') (C : L →ₗ[ℝ] L') :
    ω.IsLagrangian (LinearMap.range (L.subtype + L'.subtype ∘ₗ C)) ↔ (ω.graphForm C).IsSymm :=
  ⟨fun hC ↦ isSymm_graphForm_of_isIsotropic hL.isIsotropic hL'.isIsotropic hC.isIsotropic,
    fun hC ↦ (LagrangianPath.graph hL hL' h (fun _ ↦ C) (fun _ ↦ continuous_const)
      fun _ ↦ hC).isLagrangian 0⟩

/-! ### The localization axiom -/

namespace LagrangianPath

section Localization

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [FiniteDimensional ℝ V] in
/-- The Gram matrix `ω (b i) (C (b j))` of the form of `C` reads `ω (b i) (C x)` off the coordinates
of `x`. -/
private theorem toMatrix_graphForm_mulVec (b : Basis n ℝ L) (C : L →ₗ[ℝ] L') (x : L) (i : n) :
    (LinearMap.BilinForm.toMatrix b (ω.graphForm C) *ᵥ b.equivFun x) i = ω (b i) (C x) := by
  have hx : ((C x : L') : V) = ∑ j, b.repr x j • ((C (b j) : L') : V) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
  simp only [Matrix.mulVec, dotProduct, LinearMap.BilinForm.toMatrix_apply, graphForm_apply,
    Basis.equivFun_apply, hx, map_sum, map_smul, smul_eq_mul, mul_comm]

omit [FiniteDimensional ℝ V] in
/-- In coordinates adapted to `L ⊕ L'` and a basis `b` of `L`, the graph of `C : L → L'` is the
graph `{ξ + i M ξ}` of the Gram matrix `M` of the form of `C`. -/
private theorem map_range_eq_realImage {e : V ≃ₗ[ℝ] EuclideanSpace ℂ n} (b : Basis n ℝ L)
    (he : ∀ x (hx : x ∈ L), ∀ y ∈ L',
      e (x + y) = WithLp.toLp 2 fun i ↦ ⟨b.repr ⟨x, hx⟩ i, ω (b i) y⟩) (C : L →ₗ[ℝ] L') :
    (LinearMap.range (L.subtype + L'.subtype ∘ₗ C)).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n) =
      (1 + Complex.I •
        (LinearMap.BilinForm.toMatrix b (ω.graphForm C)).map ((↑) : ℝ → ℂ)).realImage := by
  rw [realImage_one_add_I_smul_eq_range_complexFrame, ← LinearMap.range_comp,
    ← LinearEquiv.range_comp b.equivFun]
  congr 1
  refine LinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.subtype_apply,
    LinearEquiv.coe_toLinearMap, he x x.property _ (C x).property, complexFrame_apply, one_mulVec,
    toMatrix_graphForm_mulVec]
  simp [Basis.equivFun_apply]

end Localization

/-- **The localization axiom for pairs of paths of graphs.** Let `L` and `L'` be transverse
Lagrangian subspaces of `(V, ω)`, and `Λ`, `Λ'` paths of Lagrangian subspaces which are the graphs
`{x + A t x | x ∈ L}` and `{x + B t x | x ∈ L}` of families of linear maps `A t, B t : L → L'`,
continuous at each vector. Then the Robbin–Salamon index of the pair is half the change of the
signature of the quadratic form `x ↦ ω x ((A t - B t) x)` on `L`. -/
theorem pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm (hL : ω.IsLagrangian L)
    (hL' : ω.IsLagrangian L') (h : IsCompl L L') {A B : I → L →ₗ[ℝ] L'}
    (hA : ∀ x, Continuous fun t ↦ A t x) (hB : ∀ x, Continuous fun t ↦ B t x)
    {Λ Λ' : ω.LagrangianPath}
    (hΛ : ∀ t, Λ t = LinearMap.range (L.subtype + L'.subtype ∘ₗ A t))
    (hΛ' : ∀ t, Λ' t = LinearMap.range (L.subtype + L'.subtype ∘ₗ B t)) :
    Λ.pairMaslovIndex Λ' =
      ((sigPos (ω.graphForm (A 1 - B 1)).toQuadraticMap -
          sigNeg (ω.graphForm (A 1 - B 1)).toQuadraticMap : ℤ) -
        (sigPos (ω.graphForm (A 0 - B 0)).toQuadraticMap -
          sigNeg (ω.graphForm (A 0 - B 0)).toQuadraticMap : ℤ) : ℝ) / 2 := by
  let b := Module.finBasis ℝ L
  obtain ⟨e, he, he_apply⟩ := exists_isSymplectomorphism_euclideanSpace_apply_add hL hL' h b
  -- The Gram matrices of the forms of `A t` and `B t`.
  let M (C : I → L →ₗ[ℝ] L') (t : I) := LinearMap.BilinForm.toMatrix b (ω.graphForm (C t))
  have hMc {C : I → L →ₗ[ℝ] L'} (hC : ∀ x, Continuous fun t ↦ C t x) : Continuous (M C) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [M, LinearMap.BilinForm.toMatrix_apply, graphForm_apply]
      exact (LinearMap.continuous_of_finiteDimensional (ω.toBilinForm (b i))).comp
        (continuous_subtypeVal.comp (hC (b j)))
  -- They are symmetric, since the graphs are Lagrangian.
  have hMh {C : I → L →ₗ[ℝ] L'} {Γ : ω.LagrangianPath}
      (hΓ : ∀ t, Γ t = LinearMap.range (L.subtype + L'.subtype ∘ₗ C t)) (t : I) :
      (M C t).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [M, LinearMap.BilinForm.toMatrix_apply, star_trivial]
    exact (isSymm_graphForm_of_isIsotropic hL.isIsotropic hL'.isIsotropic
      ((hΓ t) ▸ (Γ.isLagrangian t).isIsotropic)).eq _ _
  obtain ⟨U₀, U₁, γ, hγ⟩ := exists_path_realImage_eq_and_souriau_eq_cayley (hMc hA) (hMh hΛ)
  obtain ⟨U₀', U₁', δ, hδ⟩ := exists_path_realImage_eq_and_souriau_eq_cayley (hMc hB) (hMh hΛ')
  rw [Λ.pairMaslovIndex_eq Λ' e he γ δ
      (fun t ↦ by rw [(hγ t).1, hΛ, map_range_eq_realImage b he_apply])
      (fun t ↦ by rw [(hδ t).1, hΛ', map_range_eq_realImage b he_apply]),
    pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley γ δ (hMc hA) (hMc hB) (hMh hΛ)
      (hMh hΛ') (fun t ↦ (hγ t).2) fun t ↦ (hδ t).2]
  -- The difference of the Gram matrices is the Gram matrix of the form of `A t - B t`.
  have hsub (t : I) : M A t - M B t = LinearMap.BilinForm.toMatrix b (ω.graphForm (A t - B t)) :=
    Matrix.ext fun i j ↦ by simp [M, LinearMap.BilinForm.toMatrix_apply, map_sub]
  rw [hsub, hsub, LinearMap.BilinForm.signature_toMatrix, LinearMap.BilinForm.signature_toMatrix]

/-- **The localization axiom of Robbin and Salamon.** Let `L` and `L'` be transverse Lagrangian
subspaces of `(V, ω)`, and `Λ` a path of Lagrangian subspaces which are the graphs
`{x + A t x | x ∈ L}` of a family of linear maps `A t : L → L'`, continuous at each vector. Then the
Robbin–Salamon index of `Λ` relative to the constant path `L` is half the change of the signature
of the quadratic form `x ↦ ω x (A t x)` on `L`. -/
theorem pairMaslovIndex_const_eq_sigPos_sub_sigNeg_graphForm (hL : ω.IsLagrangian L)
    (hL' : ω.IsLagrangian L') (h : IsCompl L L') {A : I → L →ₗ[ℝ] L'}
    (hA : ∀ x, Continuous fun t ↦ A t x) {Λ : ω.LagrangianPath}
    (hΛ : ∀ t, Λ t = LinearMap.range (L.subtype + L'.subtype ∘ₗ A t)) :
    Λ.pairMaslovIndex (const ω hL) =
      ((sigPos (ω.graphForm (A 1)).toQuadraticMap -
          sigNeg (ω.graphForm (A 1)).toQuadraticMap : ℤ) -
        (sigPos (ω.graphForm (A 0)).toQuadraticMap -
          sigNeg (ω.graphForm (A 0)).toQuadraticMap : ℤ) : ℝ) / 2 := by
  -- The constant path `L` is the graph of the zero map.
  have h₀ (t : I) :
      const ω hL t = LinearMap.range (L.subtype + L'.subtype ∘ₗ (0 : L →ₗ[ℝ] L')) := by
    simp
  simpa using pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm hL hL' h hA (B := fun _ ↦ 0)
    (fun _ ↦ continuous_const) hΛ h₀

end LagrangianPath

end TauCeti.SymplecticForm
