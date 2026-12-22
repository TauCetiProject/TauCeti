/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov.Symplectomorphism
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Loop
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basis
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# The Robbin–Salamon index of a pair of paths of Lagrangian subspaces

Let `(V, ω)` be a finite-dimensional symplectic vector space. A *path of Lagrangian subspaces*
(`TauCeti.SymplecticForm.LagrangianPath`) is a family `t ↦ Λ t`, `t ∈ [0, 1]`, of the form
`Λ t = Φ t L` for a Lagrangian subspace `L` and a continuous path `Φ` of linear maps preserving
`ω`. Graphs of paths of linear symplectic maps are of this form: the graph of `Ψ t` is the image of
the diagonal under `id × Ψ t`.

The **Robbin–Salamon index** `μ(Λ, Λ')` of a pair of such paths
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex`) is defined in coordinates. By the linear
Darboux theorem `(V, ω)` is symplectomorphic to `ℂᵐ` with the form `Im ⟪·, ·⟫`
(`TauCeti.SymplecticForm.exists_isSymplectomorphism_euclideanSpace`), and the images of
`Λ` and `Λ'` under a symplectomorphism `e` have continuous unitary frames
(`TauCeti.SymplecticForm.LagrangianPath.exists_path_realImage_eq`). The index is the pair
index `Matrix.UnitaryGroup.pairMaslovIndex` of these frames. It depends neither on the frames nor
on `e`: two symplectomorphisms onto coordinate spaces differ by a linear symplectomorphism between
the coordinate spaces, under which the pair index is natural
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_isSymplectomorphism`). So the index is the pair index of
*any* frames of the images under *any* symplectomorphism onto a coordinate space
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`), which is how it is computed.

The symplectomorphism `e` is required to preserve the symplectic forms, not to reverse them, so the
index is that of Robbin and Salamon for `ω` itself and not for `-ω`, which has the opposite sign
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_ofNeg`). On `ℂⁿ` it is the pair
index whose crossings are counted by the crossing forms of `Im ⟪·, ·⟫`
(`Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum`).

The following axioms carry over:

* it vanishes on a pair of equal paths and is antisymmetric
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_self`,
  `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_swap`);
* reversing both paths negates it (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_symm`);
* it is natural under linear symplectomorphisms
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_map`);
* it vanishes when the intersections `Λ t ∩ Λ' t` keep the same dimension, the zero axiom
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_zero_of_finrank_eq`);
* it is additive under catenation (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_trans`)
  and under subdivision of the interval
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_subpath_eq_add`), the catenation axiom;
* it is invariant under homotopies (`TauCeti.SymplecticForm.LagrangianPath.Homotopy`) whose
  endpoints move through pairs whose intersections keep the same dimension, in particular under
  homotopies with fixed endpoints, the homotopy axiom
  (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_of_homotopy_of_finrank_eq`,
  `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_of_homotopy_rel`).

These come from the same properties of the matrix pair index, read through continuous unitary
frames. A homotopy `F (s, t) = Φ (s, t) L` has such frames because the frames are built from a
unitary frame of `L` moved continuously by the symplectic matrices of `Φ (s, t)`, over any
parameter space. Catenating two paths needs frames of the second path that start where those of
the first end; two frames of the same Lagrangian differ by a real orthogonal matrix, which moves
the chosen frames of the second path onto such frames.

The product axiom is `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_prod`, in
`TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex.Prod`. The localization axiom is
`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_sigPos_sub_sigNeg_graphForm`, in
`TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex.Localization`. For a closed path in a complex
inner product space, the index relative to a constant Lagrangian subspace is the Maslov index of the
loop of maximal totally real subspaces
(`TauCeti.SymplecticForm.LagrangianPath.maslovIndex_toTotallyRealLoop`, in
`TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex.TotallyReal`).
Relative to a constant path, the index of a path with regular crossings is the sum of the
signatures of its crossing forms
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_const_eq_lagrangianCrossingForm_add_finsum`,
in `TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex.Crossing`).

## Main declarations

* `TauCeti.SymplecticForm.LagrangianPath`: paths of Lagrangian subspaces.
* `TauCeti.SymplecticForm.LagrangianPath.trans`, `TauCeti.SymplecticForm.LagrangianPath.subpath`:
  catenation and restriction of paths of Lagrangian subspaces.
* `TauCeti.SymplecticForm.LagrangianPath.Homotopy`: homotopies of paths of Lagrangian subspaces.
* `TauCeti.SymplecticForm.LagrangianPath.graph`: the path of graphs `t ↦ {x + A t x | x ∈ L}` of a
  continuous family of symmetric maps `A t : L → L'`, for a Lagrangian subspace `L` with an
  isotropic complement `L'`, with `TauCeti.SymplecticForm.LagrangianPath.mem_graph` and
  `TauCeti.SymplecticForm.LagrangianPath.graph_zero`.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex`: the Robbin–Salamon index of a pair.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`: it is computed by the pair index of
  the unitary frames of the images under any symplectomorphism onto a coordinate space.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_trans`,
  `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_subpath_eq_add`: the catenation axiom.
* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq_of_homotopy_of_finrank_eq`: the
  homotopy axiom.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 3.2 (the axioms of the Maslov index for pairs of Lagrangian paths).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.3 (Lagrangian subspaces and the Maslov index).
-/

public section

noncomputable section

open Module Matrix Matrix.UnitaryGroup
open scoped unitInterval

namespace TauCeti.SymplecticForm

section Path

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ω : SymplecticForm V)

/-- A **path of Lagrangian subspaces** of a symplectic vector space `(V, ω)`: a family
`t ↦ Λ t` of the form `Λ t = Φ t L`, for a Lagrangian subspace `L` and a continuous path `Φ` of
linear maps preserving `ω`. -/
structure LagrangianPath where
  /-- The subspace at time `t`. -/
  toFun : I → Submodule ℝ V
  /-- The path is the image of a Lagrangian subspace under a continuous path of linear maps
  preserving `ω`. -/
  exists_frame : ∃ L : Submodule ℝ V, ω.IsLagrangian L ∧ ∃ Φ : I → V →L[ℝ] V, Continuous Φ ∧
    (∀ t u v, ω (Φ t u) (Φ t v) = ω u v) ∧ ∀ t, toFun t = L.map (Φ t : V →ₗ[ℝ] V)

namespace LagrangianPath

variable {ω}

attribute [coe] toFun

instance : CoeFun ω.LagrangianPath fun _ ↦ I → Submodule ℝ V := ⟨toFun⟩

@[simp]
theorem coe_mk (f : I → Submodule ℝ V) (h) : ⇑(⟨f, h⟩ : ω.LagrangianPath) = f :=
  rfl

@[ext]
theorem ext {Λ Λ' : ω.LagrangianPath} (h : ∀ t, Λ t = Λ' t) : Λ = Λ' := by
  cases Λ
  cases Λ'
  congr
  exact funext h

variable (ω) in
/-- The constant path at a Lagrangian subspace. -/
def const {L : Submodule ℝ V} (hL : ω.IsLagrangian L) : ω.LagrangianPath where
  toFun _ := L
  exists_frame := ⟨L, hL, fun _ ↦ ContinuousLinearMap.id ℝ V, continuous_const, fun _ _ _ ↦ rfl,
    fun _ ↦ by simp⟩

@[simp]
theorem const_apply {L : Submodule ℝ V} (hL : ω.IsLagrangian L) (t : I) : const ω hL t = L :=
  (rfl)

/-- **The path of graphs** `t ↦ {x + A t x | x ∈ L}` of a family of linear maps `A t : L → L'`,
continuous at each vector, whose forms `(x, y) ↦ ω x (A t y)` are symmetric, for a Lagrangian
subspace `L` with an isotropic complement `L'`. It is the image of `L` under the shears
`v ↦ v + A t (π v)`, `π` the projection onto `L` along `L'`, which preserve `ω`. -/
def graph [FiniteDimensional ℝ V] {L L' : Submodule ℝ V} (hL : ω.IsLagrangian L)
    (hL' : ω.IsIsotropic L') (h : IsCompl L L')
    (A : I → L →ₗ[ℝ] L') (hA : ∀ x, Continuous fun t ↦ A t x)
    (hsymm : ∀ t, (ω.graphForm (A t)).IsSymm) : ω.LagrangianPath where
  toFun t := LinearMap.range (L.subtype + L'.subtype ∘ₗ A t)
  exists_frame := by
    refine ⟨L, hL, fun t ↦ LinearMap.toContinuousLinearMap (graphShear h (A t)).toLinearMap,
      continuous_clm_apply.2 fun v ↦ ?_,
      fun t ↦ (isSymplectomorphism_graphShear hL' h (hsymm t)).apply,
      fun t ↦ (map_graphShear h (A t)).symm⟩
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap,
      graphShear_apply]
    exact continuous_const.add (continuous_subtypeVal.comp (hA _))

/-- The subspace of the path of graphs at time `t` is the graph of `A t`. -/
@[simp]
theorem graph_apply [FiniteDimensional ℝ V] {L L' : Submodule ℝ V} (hL : ω.IsLagrangian L)
    (hL' : ω.IsIsotropic L') (h : IsCompl L L')
    (A : I → L →ₗ[ℝ] L') (hA : ∀ x, Continuous fun t ↦ A t x)
    (hsymm : ∀ t, (ω.graphForm (A t)).IsSymm) (t : I) :
    graph hL hL' h A hA hsymm t = LinearMap.range (L.subtype + L'.subtype ∘ₗ A t) :=
  (rfl)

/-- A vector lies in the path of graphs at time `t` exactly when it is `x + A t x` for some
`x ∈ L`. -/
theorem mem_graph [FiniteDimensional ℝ V] {L L' : Submodule ℝ V} {hL : ω.IsLagrangian L}
    {hL' : ω.IsIsotropic L'} {h : IsCompl L L'} {A : I → L →ₗ[ℝ] L'}
    {hA : ∀ x, Continuous fun t ↦ A t x} {hsymm : ∀ t, (ω.graphForm (A t)).IsSymm} {t : I}
    {v : V} : v ∈ graph hL hL' h A hA hsymm t ↔ ∃ x : L, (x : V) + A t x = v := by
  simp [graph_apply]

/-- The path of graphs of the zero family is the constant path at `L`. -/
@[simp]
theorem graph_zero [FiniteDimensional ℝ V] {L L' : Submodule ℝ V} (hL : ω.IsLagrangian L)
    (hL' : ω.IsIsotropic L') (h : IsCompl L L')
    (hA : ∀ x, Continuous fun _ : I ↦ (0 : L →ₗ[ℝ] L') x)
    (hsymm : ∀ _ : I, (ω.graphForm (0 : L →ₗ[ℝ] L')).IsSymm) :
    graph hL hL' h (fun _ ↦ 0) hA hsymm = const ω hL :=
  ext fun t ↦ by simp

/-- The reversed path `t ↦ Λ (1 - t)`. -/
def symm (Λ : ω.LagrangianPath) : ω.LagrangianPath where
  toFun t := Λ (σ t)
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
    exact ⟨L, hL, fun t ↦ Φ (σ t), hc.comp unitInterval.continuous_symm, fun t ↦ hΦ (σ t),
      fun t ↦ h (σ t)⟩

@[simp]
theorem symm_apply (Λ : ω.LagrangianPath) (t : I) : Λ.symm t = Λ (σ t) :=
  (rfl)

@[simp]
theorem symm_symm (Λ : ω.LagrangianPath) : Λ.symm.symm = Λ :=
  ext fun t ↦ by simp

@[simp]
theorem symm_const {L : Submodule ℝ V} (hL : ω.IsLagrangian L) : (const ω hL).symm = const ω hL :=
  ext fun t ↦ by simp

/-- The restriction of a path of Lagrangian subspaces to the interval from `p` to `q`, run over
`[0, 1]` by `t ↦ Λ ((1 - t) p + t q)`, as `Path.subpath` does. -/
def subpath (Λ : ω.LagrangianPath) (p q : I) : ω.LagrangianPath where
  toFun t := Λ (Set.Icc.convexComb p q t)
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
    exact ⟨L, hL, fun t ↦ Φ (Set.Icc.convexComb p q t),
      hc.comp (Set.Icc.continuous_convexComb p q), fun t ↦ hΦ _, fun t ↦ h _⟩

/-- The restriction of a path to the interval from `p` to `q` is `t ↦ Λ ((1 - t) p + t q)`. -/
theorem subpath_apply (Λ : ω.LagrangianPath) (p q t : I) :
    Λ.subpath p q t = Λ (Set.Icc.convexComb p q t) :=
  (rfl)

/-- The restriction of a path to the interval from `p` to `q` starts at `Λ p`. -/
@[simp]
theorem subpath_zero (Λ : ω.LagrangianPath) (p q : I) : Λ.subpath p q 0 = Λ p :=
  congrArg Λ (Set.Icc.convexComb_zero p q)

/-- The restriction of a path to the interval from `p` to `q` ends at `Λ q`. -/
@[simp]
theorem subpath_one (Λ : ω.LagrangianPath) (p q : I) : Λ.subpath p q 1 = Λ q :=
  congrArg Λ (Set.Icc.convexComb_one p q)

/-- The restriction of a path to the whole interval is the path itself. -/
@[simp]
theorem subpath_zero_one (Λ : ω.LagrangianPath) : Λ.subpath 0 1 = Λ :=
  ext fun t ↦ by simp [subpath_apply]

/-- Reversing the restriction of a path to the interval from `p` to `q` gives its restriction to
the interval from `q` to `p`, as `Path.symm_subpath` says for paths. -/
@[simp]
theorem symm_subpath (Λ : ω.LagrangianPath) (p q : I) : (Λ.subpath p q).symm = Λ.subpath q p :=
  ext fun t ↦ by simp [subpath_apply]

/-- A **homotopy of paths of Lagrangian subspaces** from `Λ₀` to `Λ₁`, whose endpoints may move:
a family `(s, t) ↦ F (s, t)` of the form `F (s, t) = Φ (s, t) L`, for a Lagrangian subspace `L`
and a continuous family `Φ` of linear maps preserving `ω`, with `F (0, t) = Λ₀ t` and
`F (1, t) = Λ₁ t`. -/
structure Homotopy (Λ₀ Λ₁ : ω.LagrangianPath) where
  /-- The subspace at the parameters `(s, t)`. -/
  toFun : I × I → Submodule ℝ V
  /-- The family is the image of a Lagrangian subspace under a continuous family of linear maps
  preserving `ω`. -/
  exists_frame : ∃ L : Submodule ℝ V, ω.IsLagrangian L ∧ ∃ Φ : I × I → V →L[ℝ] V,
    Continuous Φ ∧ (∀ p u v, ω (Φ p u) (Φ p v) = ω u v) ∧
      ∀ p, toFun p = L.map (Φ p : V →ₗ[ℝ] V)
  /-- The homotopy starts at `Λ₀`. -/
  apply_zero' : ∀ t, toFun (0, t) = Λ₀ t
  /-- The homotopy ends at `Λ₁`. -/
  apply_one' : ∀ t, toFun (1, t) = Λ₁ t

namespace Homotopy

variable {Λ₀ Λ₁ : ω.LagrangianPath}

attribute [coe] toFun

instance : CoeFun (Λ₀.Homotopy Λ₁) fun _ ↦ I × I → Submodule ℝ V := ⟨toFun⟩

@[simp]
theorem coe_mk (f : I × I → Submodule ℝ V) (h h₀ h₁) :
    ⇑(⟨f, h, h₀, h₁⟩ : Λ₀.Homotopy Λ₁) = f :=
  rfl

@[ext]
theorem ext {F G : Λ₀.Homotopy Λ₁} (h : ∀ p, F p = G p) : F = G := by
  cases F
  cases G
  congr
  exact funext h

@[simp]
theorem apply_zero (F : Λ₀.Homotopy Λ₁) (t : I) : F (0, t) = Λ₀ t :=
  F.apply_zero' t

@[simp]
theorem apply_one (F : Λ₀.Homotopy Λ₁) (t : I) : F (1, t) = Λ₁ t :=
  F.apply_one' t

variable (Λ₀) in
/-- The constant homotopy of a path of Lagrangian subspaces. -/
def refl : Λ₀.Homotopy Λ₀ where
  toFun p := Λ₀ p.2
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ₀.exists_frame
    exact ⟨L, hL, fun p ↦ Φ p.2, hc.comp continuous_snd, fun p ↦ hΦ p.2, fun p ↦ h p.2⟩
  apply_zero' _ := rfl
  apply_one' _ := rfl

@[simp]
theorem refl_apply (p : I × I) : refl Λ₀ p = Λ₀ p.2 :=
  (rfl)

end Homotopy

end LagrangianPath

end Path

section Map

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω : SymplecticForm V} {ω' : SymplecticForm W}

namespace LagrangianPath

omit [FiniteDimensional ℝ W] in
/-- Conjugating a continuous family `Φ` of linear maps preserving `ω`, over any parameter space, by
a symplectomorphism `e` gives a continuous family `Ψ = e ∘ Φ ∘ e⁻¹` of linear maps preserving `ω'`,
which moves `e L` onto the images under `e` of the subspaces `Φ x L`. -/
private theorem exists_conj_frame (L : Submodule ℝ V) {X : Type*} [TopologicalSpace X]
    {Φ : X → V →L[ℝ] V} (hc : Continuous Φ) (hΦ : ∀ x u v, ω (Φ x u) (Φ x v) = ω u v)
    (e : V ≃ₗ[ℝ] W) (he : IsSymplectomorphism ω ω' e) :
    ∃ Ψ : X → W →L[ℝ] W, Continuous Ψ ∧ (∀ x u v, ω' (Ψ x u) (Ψ x v) = ω' u v) ∧
      ∀ x, (L.map (Φ x : V →ₗ[ℝ] V)).map (e : V →ₗ[ℝ] W) =
        (L.map (e : V →ₗ[ℝ] W)).map (Ψ x : W →ₗ[ℝ] W) := by
  let eC := e.toContinuousLinearEquiv
  refine ⟨fun x ↦ (eC : V →L[ℝ] W).comp ((Φ x).comp (eC.symm : W →L[ℝ] V)),
    continuous_const.clm_comp (hc.clm_comp continuous_const), fun x u v ↦ ?_, fun x ↦ ?_⟩
  · simpa [eC, he.apply, hΦ] using he.symm.apply u v
  · rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext u
    simp [eC]

/-- The image of a path of Lagrangian subspaces under a linear symplectomorphism. -/
def map (Λ : ω.LagrangianPath) (e : V ≃ₗ[ℝ] W) (he : IsSymplectomorphism ω ω' e) :
    ω'.LagrangianPath where
  toFun t := (Λ t).map (e : V →ₗ[ℝ] W)
  exists_frame := by
    obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
    -- Conjugate the frame by `e`.
    obtain ⟨Ψ, hΨc, hΨ, hmap⟩ := exists_conj_frame L hc hΦ e he
    exact ⟨_, he.isLagrangian_map_iff.2 hL, Ψ, hΨc, hΨ, fun t ↦ by rw [h t, hmap]⟩

omit [FiniteDimensional ℝ W] in
@[simp]
theorem map_apply (Λ : ω.LagrangianPath) (e : V ≃ₗ[ℝ] W) (he : IsSymplectomorphism ω ω' e)
    (t : I) : Λ.map e he t = (Λ t).map (e : V →ₗ[ℝ] W) :=
  (rfl)

omit [FiniteDimensional ℝ W] in
@[simp]
theorem map_const {L : Submodule ℝ V} (hL : ω.IsLagrangian L) (e : V ≃ₗ[ℝ] W)
    (he : IsSymplectomorphism ω ω' e) :
    (const ω hL).map e he = const ω' (he.isLagrangian_map_iff.2 hL) :=
  ext fun t ↦ by simp

omit [FiniteDimensional ℝ W] in
@[simp]
theorem map_symm (Λ : ω.LagrangianPath) (e : V ≃ₗ[ℝ] W) (he : IsSymplectomorphism ω ω' e) :
    Λ.symm.map e he = (Λ.map e he).symm :=
  ext fun t ↦ by simp

/-- Each subspace of a path of Lagrangian subspaces is Lagrangian. -/
theorem isLagrangian (Λ : ω.LagrangianPath) (t : I) : ω.IsLagrangian (Λ t) := by
  obtain ⟨L, hL, Φ, -, hΦ, h⟩ := Λ.exists_frame
  rw [h t, ← ω.coe_equivOfMapEq (Φ t : V →ₗ[ℝ] V) (hΦ t)]
  exact (ω.isSymplectomorphism_equivOfMapEq _ (hΦ t)).isLagrangian_map_iff.2 hL

/-- The restriction of a path to a single point is constant. -/
@[simp]
theorem subpath_self (Λ : ω.LagrangianPath) (p : I) :
    Λ.subpath p p = const ω (Λ.isLagrangian p) :=
  ext fun t ↦ by simp [subpath_apply]

omit [FiniteDimensional ℝ W] in
/-- Restricting commutes with moving a path by a linear symplectomorphism. -/
@[simp]
theorem map_subpath (Λ : ω.LagrangianPath) (e : V ≃ₗ[ℝ] W) (he : IsSymplectomorphism ω ω' e)
    (p q : I) : (Λ.subpath p q).map e he = (Λ.map e he).subpath p q :=
  ext fun t ↦ by simp [subpath_apply]

end LagrangianPath

end Map

section Catenation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω : SymplecticForm V} {ω' : SymplecticForm W}

namespace LagrangianPath

/-- The **catenation** of two paths of Lagrangian subspaces with `Λ₁ 1 = Λ₂ 0`: it runs through
`Λ₁` on `[0, 1/2]` and through `Λ₂` on `[1/2, 1]`, at double speed, as `Path.trans` does. -/
def trans (Λ₁ Λ₂ : ω.LagrangianPath) (h : Λ₁ 1 = Λ₂ 0) : ω.LagrangianPath where
  toFun t :=
    if ht : (t : ℝ) ≤ 1 / 2 then
      Λ₁ ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
    else Λ₂ ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.property.2⟩⟩
  exists_frame := by
    obtain ⟨L₁, hL₁, Φ₁, hc₁, hΦ₁, h₁⟩ := Λ₁.exists_frame
    obtain ⟨L₂, -, Φ₂, hc₂, hΦ₂, h₂⟩ := Λ₂.exists_frame
    -- `Φ₂ 0` is invertible, and `A = (Φ₂ 0)⁻¹ ∘ Φ₁ 1` preserves `ω` and maps `L₁` onto `L₂`, so
    -- the frames `Φ₁` of `Λ₁` and `Φ₂ ∘ A` of `Λ₂` with the common Lagrangian `L₁` join up.
    let e := ω.equivOfMapEq (Φ₂ 0 : V →ₗ[ℝ] V) (hΦ₂ 0)
    let A : V →L[ℝ] V := LinearMap.toContinuousLinearMap (e.symm : V →ₗ[ℝ] V) ∘L Φ₁ 1
    have hAu (u : V) : Φ₂ 0 (A u) = Φ₁ 1 u := by
      simp only [A, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
      rw [← ContinuousLinearMap.coe_coe (Φ₂ 0), ← ω.equivOfMapEq_apply _ (hΦ₂ 0)]
      exact e.apply_symm_apply _
    have hA : Φ₁ 1 = Φ₂ 0 ∘L A := ContinuousLinearMap.ext fun u ↦ (hAu u).symm
    have hωA (u v : V) : ω (A u) (A v) = ω u v := by
      rw [← hΦ₂ 0, hAu, hAu, hΦ₁]
    have hLA : L₁.map (A : V →ₗ[ℝ] V) = L₂ := by
      have hid : (e.symm : V →ₗ[ℝ] V) ∘ₗ (Φ₂ 0 : V →ₗ[ℝ] V) = LinearMap.id := by
        rw [← ω.coe_equivOfMapEq (Φ₂ 0 : V →ₗ[ℝ] V) (hΦ₂ 0)]
        exact e.symm_comp
      have hAl : (A : V →ₗ[ℝ] V) = (e.symm : V →ₗ[ℝ] V) ∘ₗ (Φ₁ 1 : V →ₗ[ℝ] V) := by
        simp only [A, ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap]
      rw [hAl, Submodule.map_comp, ← h₁, h, h₂, ← Submodule.map_comp, hid, Submodule.map_id]
    let P₁ : Path (Φ₁ 0) (Φ₁ 1) := ⟨⟨Φ₁, hc₁⟩, rfl, rfl⟩
    let P₂ : Path (Φ₂ 0 ∘L A) (Φ₂ 1 ∘L A) :=
      ⟨⟨fun t ↦ Φ₂ t ∘L A, hc₂.clm_comp continuous_const⟩, rfl, rfl⟩
    refine ⟨L₁, hL₁, P₁.trans (P₂.cast hA rfl), (P₁.trans _).continuous, fun t u v ↦ ?_,
      fun t ↦ ?_⟩ <;>
      simp only [Path.trans_apply, Path.cast_coe, P₁, P₂, Path.coe_mk_mk] <;> split_ifs
    · exact hΦ₁ _ u v
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact (hΦ₂ _ (A u) (A v)).trans (hωA u v)
    · exact h₁ _
    · rw [h₂, ← hLA, ← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp]

/-- The catenation is `Λ₁` at double speed on `[0, 1/2]` and `Λ₂` at double speed after. -/
theorem trans_apply (Λ₁ Λ₂ : ω.LagrangianPath) (h : Λ₁ 1 = Λ₂ 0) (t : I) :
    Λ₁.trans Λ₂ h t =
      if ht : (t : ℝ) ≤ 1 / 2 then
        Λ₁ ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
      else
        Λ₂ ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.property.2⟩⟩ :=
  (rfl)

/-- The catenation starts where its first path starts. -/
@[simp]
theorem trans_zero (Λ₁ Λ₂ : ω.LagrangianPath) (h : Λ₁ 1 = Λ₂ 0) :
    Λ₁.trans Λ₂ h 0 = Λ₁ 0 := by
  rw [trans_apply]
  split_ifs with ht
  · congr
    simp
  · norm_num at ht

/-- The catenation ends where its second path ends. -/
@[simp]
theorem trans_one (Λ₁ Λ₂ : ω.LagrangianPath) (h : Λ₁ 1 = Λ₂ 0) :
    Λ₁.trans Λ₂ h 1 = Λ₂ 1 := by
  rw [trans_apply]
  split_ifs with ht
  · norm_num at ht
  · congr
    norm_num

/-- Reversing a catenation catenates the reversed paths in the opposite order. -/
@[simp]
theorem trans_symm (Λ₁ Λ₂ : ω.LagrangianPath) (h : Λ₁ 1 = Λ₂ 0) :
    (Λ₁.trans Λ₂ h).symm = Λ₂.symm.trans Λ₁.symm (by simp [h]) := by
  refine ext fun t ↦ ?_
  simp only [symm_apply, trans_apply]
  split_ifs with h₁ h₂ h₂ <;> rw [unitInterval.coe_symm_eq] at h₁
  · -- At `t = 1/2` both sides are the common point `Λ₁ 1 = Λ₂ 0`.
    have ht : (t : ℝ) = 1 / 2 := by linarith
    refine (congrArg Λ₁ (Subtype.ext ?_)).trans (h.trans (congrArg Λ₂ (Subtype.ext ?_))) <;>
      norm_num [ht]
  · refine congrArg Λ₁ (Subtype.ext ?_)
    simp only [unitInterval.coe_symm_eq]
    ring
  · refine congrArg Λ₂ (Subtype.ext ?_)
    simp only [unitInterval.coe_symm_eq]
    ring
  · exfalso
    linarith

/-- Catenating commutes with moving paths by a linear symplectomorphism. -/
@[simp]
theorem map_trans (Λ₁ Λ₂ : ω.LagrangianPath) (h : Λ₁ 1 = Λ₂ 0) (e : V ≃ₗ[ℝ] W)
    (he : IsSymplectomorphism ω ω' e) :
    (Λ₁.trans Λ₂ h).map e he = (Λ₁.map e he).trans (Λ₂.map e he) (by simp [h]) :=
  ext fun t ↦ by
    simp only [map_apply, trans_apply]
    split_ifs <;> rfl

end LagrangianPath

end Catenation

section Index

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

namespace LagrangianPath

/-- The images `Φ x L` of a Lagrangian subspace `L` of `ℂⁿ`, for the form `Im ⟪·, ·⟫`, under a
continuous family `Φ` of linear maps preserving the form, over any parameter space, are the images
`γ x ℝⁿ` of `ℝⁿ` under a continuous family `γ` of unitary matrices. -/
private theorem exists_continuous_realImage_eq_map_of_euclideanSpace {X : Type*}
    [TopologicalSpace X] {n : Type*} [Fintype n] [DecidableEq n]
    {L : Submodule ℝ (EuclideanSpace ℂ n)}
    (hL : (imInnerSymplecticForm (EuclideanSpace ℂ n)).IsLagrangian L)
    {Φ : X → EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n} (hc : Continuous Φ)
    (hΦ : ∀ x u v, imInnerSymplecticForm _ (Φ x u) (Φ x v) = imInnerSymplecticForm _ u v) :
    ∃ γ : C(X, unitaryGroup n ℂ), ∀ x, (γ x : Matrix n n ℂ).realImage =
      L.map (Φ x : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n) := by
  -- A unitary frame of `L`, moved by the symplectic matrices of `Φ x`.
  obtain ⟨U, hU⟩ := exists_realImage_eq_of_isLagrangian hL
  let B := (EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n)
  have hsymp (x : X) : ContinuousLinearMap.toMatrixCLM B (Φ x) ∈ symplecticGroup n ℝ := by
    rw [ContinuousLinearMap.toMatrixCLM_apply]
    exact toMatrix_mem_symplecticGroup_iff_isIsometry.2 (BilinForm.isIsometry_iff.2 (hΦ x))
  let P : X → GLSymplectic n ℝ := fun x ↦
    GLSymplectic.symplecticGroupContinuousMulEquiv n ℝ ⟨_, hsymp x⟩
  have hPc : Continuous P := (GLSymplectic.symplecticGroupContinuousMulEquiv n ℝ).continuous.comp
    (((ContinuousLinearMap.toMatrixCLM B).continuous.comp hc).subtype_mk _)
  have hP (x : X) : realCoordLin ((P x : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = Φ x := by
    simp only [P, GLSymplectic.coe_symplecticGroupContinuousMulEquiv,
      GLSymplectic.coe_ofSymplecticGroup, ContinuousLinearMap.toMatrixCLM_apply]
    exact realCoordLin_toMatrix _
  refine ⟨⟨fun x ↦ GLSymplectic.imageUnitaryFrame (P x) U,
    GLSymplectic.continuous_imageUnitaryFrame.comp (hPc.prodMk continuous_const)⟩, fun x ↦ ?_⟩
  rw [ContinuousMap.coe_mk, GLSymplectic.realImage_imageUnitaryFrame, hP, hU]

/-- The images under a symplectomorphism `e` onto `ℂⁿ` of the subspaces `Φ x L`, for a Lagrangian
subspace `L` and a continuous family `Φ` of linear maps preserving `ω` over any parameter space,
are the images `γ x ℝⁿ` of `ℝⁿ` under a continuous family `γ` of unitary matrices. -/
private theorem exists_continuous_realImage_eq_map {X : Type*} [TopologicalSpace X]
    {L : Submodule ℝ V} (hL : ω.IsLagrangian L) {Φ : X → V →L[ℝ] V} (hc : Continuous Φ)
    (hΦ : ∀ x u v, ω (Φ x u) (Φ x v) = ω u v) {n : Type*} [Fintype n] [DecidableEq n]
    (e : V ≃ₗ[ℝ] EuclideanSpace ℂ n) (he : IsSymplectomorphism ω (imInnerSymplecticForm _) e) :
    ∃ γ : C(X, unitaryGroup n ℂ), ∀ x, (γ x : Matrix n n ℂ).realImage =
      (L.map (Φ x : V →ₗ[ℝ] V)).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n) := by
  -- Conjugate the family by `e`.
  obtain ⟨Ψ, hΨc, hΨ, hmap⟩ := exists_conj_frame L hc hΦ e he
  obtain ⟨γ, hγ⟩ :=
    exists_continuous_realImage_eq_map_of_euclideanSpace (he.isLagrangian_map_iff.2 hL) hΨc hΨ
  exact ⟨γ, fun x ↦ (hγ x).trans (hmap x).symm⟩

/-- The images of the subspaces `Λ t` under a symplectomorphism `e` onto `ℂⁿ` are the images
`γ t ℝⁿ` of `ℝⁿ` under a continuous family `γ` of unitary matrices. -/
private theorem exists_continuous_realImage_eq (Λ : ω.LagrangianPath) {n : Type*} [Fintype n]
    [DecidableEq n] (e : V ≃ₗ[ℝ] EuclideanSpace ℂ n)
    (he : IsSymplectomorphism ω (imInnerSymplecticForm _) e) :
    ∃ γ : C(I, unitaryGroup n ℂ),
      ∀ t, (γ t : Matrix n n ℂ).realImage = (Λ t).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n) := by
  obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := Λ.exists_frame
  obtain ⟨γ, hγ⟩ := exists_continuous_realImage_eq_map hL hc hΦ e he
  exact ⟨γ, fun t ↦ by rw [hγ, h]⟩

/-- **A path of Lagrangian subspaces has paths of unitary frames.** The images of the subspaces
`Λ t` under a linear symplectomorphism `e` onto `ℂⁿ` are the images `γ t ℝⁿ` of `ℝⁿ` under a path
`γ` of unitary matrices. -/
theorem exists_path_realImage_eq (Λ : ω.LagrangianPath) {n : Type*} [Fintype n]
    [DecidableEq n] (e : V ≃ₗ[ℝ] EuclideanSpace ℂ n)
    (he : IsSymplectomorphism ω (imInnerSymplecticForm _) e) :
    ∃ (U₀ U₁ : unitaryGroup n ℂ) (γ : Path U₀ U₁),
      ∀ t, (γ t : Matrix n n ℂ).realImage = (Λ t).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n) := by
  obtain ⟨γ, hγ⟩ := Λ.exists_continuous_realImage_eq e he
  exact ⟨_, _, ⟨γ, rfl, rfl⟩, hγ⟩

variable (ω) in
/-- The dimension `m` of the Darboux coordinates `ℂᵐ` chosen for `(V, ω)`. -/
private def darbouxDim : ℕ :=
  (exists_isSymplectomorphism_euclideanSpace ω).choose

variable (ω) in
/-- The Darboux coordinates chosen for `(V, ω)`, by
`TauCeti.SymplecticForm.exists_isSymplectomorphism_euclideanSpace`. -/
private def darbouxEquiv : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin (darbouxDim ω)) :=
  (exists_isSymplectomorphism_euclideanSpace ω).choose_spec.choose

variable (ω) in
private theorem isSymplectomorphism_darbouxEquiv :
    IsSymplectomorphism ω (imInnerSymplecticForm _) (darbouxEquiv ω) :=
  (exists_isSymplectomorphism_euclideanSpace ω).choose_spec.choose_spec

/-- The continuous unitary frames of the images of `Λ` in the chosen Darboux coordinates. -/
private def darbouxFrame (Λ : ω.LagrangianPath) : C(I, unitaryGroup (Fin (darbouxDim ω)) ℂ) :=
  (Λ.exists_continuous_realImage_eq _ (isSymplectomorphism_darbouxEquiv ω)).choose

/-- `TauCeti.SymplecticForm.LagrangianPath.darbouxFrame`, as a path. -/
private def darbouxPath (Λ : ω.LagrangianPath) : Path (Λ.darbouxFrame 0) (Λ.darbouxFrame 1) where
  toContinuousMap := Λ.darbouxFrame
  source' := rfl
  target' := rfl

private theorem realImage_darbouxPath (Λ : ω.LagrangianPath) (t : I) :
    (Λ.darbouxPath t : Matrix _ _ ℂ).realImage = (Λ t).map
      (darbouxEquiv ω : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (darbouxDim ω))) :=
  (Λ.exists_continuous_realImage_eq _ (isSymplectomorphism_darbouxEquiv ω)).choose_spec t

/-- The **Robbin–Salamon index** `μ(Λ, Λ')` of a pair of paths of Lagrangian subspaces of a
finite-dimensional symplectic vector space: the pair index of the continuous unitary frames of
their images under a linear symplectomorphism onto `ℂᵐ` with the form `Im ⟪·, ·⟫`. It does not
depend on the symplectomorphism or the frames
(`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_eq`). -/
def pairMaslovIndex (Λ Λ' : ω.LagrangianPath) : ℝ :=
  Matrix.UnitaryGroup.pairMaslovIndex Λ.darbouxPath Λ'.darbouxPath

/-- The index is the pair index of the frames in the chosen Darboux coordinates. -/
private theorem pairMaslovIndex_eq_darbouxPath (Λ Λ' : ω.LagrangianPath) :
    Λ.pairMaslovIndex Λ' = Matrix.UnitaryGroup.pairMaslovIndex Λ.darbouxPath Λ'.darbouxPath :=
  (rfl)

/-- **The index in coordinates.** For every linear symplectomorphism `e` of `(V, ω)` onto `ℂⁿ` with
the form `Im ⟪·, ·⟫`, and all paths `γ` and `δ` of unitary frames of the images under `e` of the
paths of Lagrangian subspaces `Λ` and `Λ'`, the Robbin–Salamon index `μ(Λ, Λ')` is the pair index of
`γ` and `δ`. -/
theorem pairMaslovIndex_eq (Λ Λ' : ω.LagrangianPath) {n : Type*} [Fintype n] [DecidableEq n]
    (e : V ≃ₗ[ℝ] EuclideanSpace ℂ n) (he : IsSymplectomorphism ω (imInnerSymplecticForm _) e)
    {U₀ U₁ U₀' U₁' : unitaryGroup n ℂ} (γ : Path U₀ U₁) (δ : Path U₀' U₁')
    (hγ : ∀ t, (γ t : Matrix n n ℂ).realImage = (Λ t).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n))
    (hδ : ∀ t, (δ t : Matrix n n ℂ).realImage = (Λ' t).map (e : V →ₗ[ℝ] EuclideanSpace ℂ n)) :
    Λ.pairMaslovIndex Λ' = Matrix.UnitaryGroup.pairMaslovIndex γ δ := by
  -- Pass from the chosen Darboux coordinates `e₀ = darbouxEquiv ω` to `e` by the
  -- symplectomorphism `e ∘ e₀⁻¹`, which moves the chosen frames onto `γ` and `δ`.
  exact (pairMaslovIndex_eq_of_isSymplectomorphism ((darbouxEquiv ω).symm.trans e)
    ((isSymplectomorphism_darbouxEquiv ω).symm.trans he) Λ.darbouxPath Λ'.darbouxPath γ δ
    (fun t ↦ by rw [hγ, realImage_darbouxPath, Submodule.map_map_symm_trans])
    fun t ↦ by rw [hδ, realImage_darbouxPath, Submodule.map_map_symm_trans]).symm

/-- **Antisymmetry.** Exchanging the two paths negates the index: `μ(Λ', Λ) = -μ(Λ, Λ')`. -/
theorem pairMaslovIndex_swap (Λ Λ' : ω.LagrangianPath) :
    Λ'.pairMaslovIndex Λ = -Λ.pairMaslovIndex Λ' :=
  Matrix.UnitaryGroup.pairMaslovIndex_swap _ _

/-- The index of a path of Lagrangian subspaces relative to itself vanishes. -/
@[simp]
theorem pairMaslovIndex_self (Λ : ω.LagrangianPath) : Λ.pairMaslovIndex Λ = 0 :=
  Matrix.UnitaryGroup.pairMaslovIndex_self _

/-- **Reversal.** Reversing both paths negates the index. -/
@[simp]
theorem pairMaslovIndex_symm (Λ Λ' : ω.LagrangianPath) :
    Λ.symm.pairMaslovIndex Λ'.symm = -Λ.pairMaslovIndex Λ' := by
  rw [Λ.symm.pairMaslovIndex_eq Λ'.symm _ (isSymplectomorphism_darbouxEquiv ω) Λ.darbouxPath.symm
      Λ'.darbouxPath.symm (fun t ↦ Λ.realImage_darbouxPath (σ t))
      fun t ↦ Λ'.realImage_darbouxPath (σ t),
    Matrix.UnitaryGroup.pairMaslovIndex_symm, Λ.pairMaslovIndex_eq_darbouxPath Λ']

/-- **The zero axiom.** If the intersections `Λ t ∩ Λ' t` keep the same dimension, the index
vanishes. -/
theorem pairMaslovIndex_eq_zero_of_finrank_eq (Λ Λ' : ω.LagrangianPath) {k : ℕ}
    (h : ∀ t, finrank ℝ (Λ t ⊓ Λ' t : Submodule ℝ V) = k) : Λ.pairMaslovIndex Λ' = 0 := by
  rw [Λ.pairMaslovIndex_eq_darbouxPath Λ']
  refine Matrix.UnitaryGroup.pairMaslovIndex_eq_zero_of_finrank_eq _ _ (k := k) fun t ↦ ?_
  rw [realImage_darbouxPath, realImage_darbouxPath,
    ← Submodule.map_inf _ (darbouxEquiv ω).injective, LinearEquiv.finrank_map_eq, h]

/-! ### Catenation and subdivision -/

/-- A path of Lagrangian subspaces has a path of unitary frames in the chosen Darboux coordinates
starting at any given frame of its initial subspace: the chosen frames, moved on the right by a
real orthogonal matrix. -/
private theorem exists_path_realImage_darbouxEquiv_eq (Λ : ω.LagrangianPath)
    {U₀ : unitaryGroup (Fin (darbouxDim ω)) ℂ}
    (hU₀ : (U₀ : Matrix _ _ ℂ).realImage =
      (Λ 0).map (darbouxEquiv ω : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (darbouxDim ω)))) :
    ∃ (U₁ : unitaryGroup (Fin (darbouxDim ω)) ℂ) (γ : Path U₀ U₁), ∀ t,
      (γ t : Matrix _ _ ℂ).realImage =
        (Λ t).map (darbouxEquiv ω : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (darbouxDim ω))) := by
  -- Two unitary frames of `Λ 0` differ by a real orthogonal matrix `O`.
  let O : unitaryGroup (Fin (darbouxDim ω)) ℂ := (Λ.darbouxFrame 0)⁻¹ * U₀
  have hO : (O : Matrix (Fin (darbouxDim ω)) (Fin (darbouxDim ω)) ℂ) *
      (O : Matrix (Fin (darbouxDim ω)) (Fin (darbouxDim ω)) ℂ)ᵀ = 1 :=
    inv_mul_mul_transpose_eq_one_of_souriau_eq <| realImage_eq_realImage_iff_souriau_eq.1 <|
      hU₀.trans (Λ.realImage_darbouxPath 0).symm
  refine ⟨_, (Λ.darbouxPath.map (continuous_mul_const O)).cast (by simp [O]) rfl, fun t ↦ ?_⟩
  rw [Path.cast_coe, Path.map_coe, Function.comp_apply,
    realImage_eq_realImage_iff_souriau_eq.2 (souriau_mul_of_mul_transpose_eq_one _ _ hO),
    realImage_darbouxPath]

/-- The chosen frames of `Λ₁`, continued by frames of `Λ₂` starting where they end, frame the
catenation of `Λ₁` and `Λ₂`. -/
private theorem realImage_darbouxPath_trans_apply {Λ₁ Λ₂ : ω.LagrangianPath} (h : Λ₁ 1 = Λ₂ 0)
    {U₁ : unitaryGroup (Fin (darbouxDim ω)) ℂ} {γ : Path (Λ₁.darbouxFrame 1) U₁}
    (hγ : ∀ t, (γ t : Matrix _ _ ℂ).realImage =
      (Λ₂ t).map (darbouxEquiv ω : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (darbouxDim ω)))) (t : I) :
    ((Λ₁.darbouxPath.trans γ t : unitaryGroup _ ℂ) : Matrix _ _ ℂ).realImage =
      (Λ₁.trans Λ₂ h t).map (darbouxEquiv ω : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (darbouxDim ω))) := by
  rw [Path.trans_apply, trans_apply]
  split_ifs
  exacts [Λ₁.realImage_darbouxPath _, hγ _]

/-- **Catenation.** The index of the catenations of two pairs of paths of Lagrangian subspaces is
the sum of their indices: `μ(Λ₁ ⬝ Λ₂, Λ₁' ⬝ Λ₂') = μ(Λ₁, Λ₁') + μ(Λ₂, Λ₂')`. -/
@[simp]
theorem pairMaslovIndex_trans (Λ₁ Λ₂ Λ₁' Λ₂' : ω.LagrangianPath) (h : Λ₁ 1 = Λ₂ 0)
    (h' : Λ₁' 1 = Λ₂' 0) :
    (Λ₁.trans Λ₂ h).pairMaslovIndex (Λ₁'.trans Λ₂' h') =
      Λ₁.pairMaslovIndex Λ₁' + Λ₂.pairMaslovIndex Λ₂' := by
  -- Continue the chosen frames of `Λ₁` and `Λ₁'` by frames of `Λ₂` and `Λ₂'`.
  obtain ⟨_, γ, hγ⟩ :=
    Λ₂.exists_path_realImage_darbouxEquiv_eq (U₀ := Λ₁.darbouxFrame 1)
      ((Λ₁.realImage_darbouxPath 1).trans (by rw [h]))
  obtain ⟨_, δ, hδ⟩ :=
    Λ₂'.exists_path_realImage_darbouxEquiv_eq (U₀ := Λ₁'.darbouxFrame 1)
      ((Λ₁'.realImage_darbouxPath 1).trans (by rw [h']))
  rw [(Λ₁.trans Λ₂ h).pairMaslovIndex_eq (Λ₁'.trans Λ₂' h') _
      (isSymplectomorphism_darbouxEquiv ω) _ _ (realImage_darbouxPath_trans_apply h hγ)
      (realImage_darbouxPath_trans_apply h' hδ),
    Matrix.UnitaryGroup.pairMaslovIndex_trans,
    Λ₂.pairMaslovIndex_eq Λ₂' _ (isSymplectomorphism_darbouxEquiv ω) γ δ hγ hδ,
    pairMaslovIndex_eq_darbouxPath]

/-- The index of the restrictions of two paths to the interval from `p` to `q` is the pair index
of the subpaths of their chosen frames. -/
private theorem pairMaslovIndex_subpath_eq_darbouxPath (Λ Λ' : ω.LagrangianPath) (p q : I) :
    (Λ.subpath p q).pairMaslovIndex (Λ'.subpath p q) =
      Matrix.UnitaryGroup.pairMaslovIndex (Λ.darbouxPath.subpath p q)
        (Λ'.darbouxPath.subpath p q) :=
  pairMaslovIndex_eq _ _ _ (isSymplectomorphism_darbouxEquiv ω) _ _
    (fun _ ↦ by rw [subpath_apply, ← Λ.realImage_darbouxPath]; simp [Path.subpath])
    fun _ ↦ by rw [subpath_apply, ← Λ'.realImage_darbouxPath]; simp [Path.subpath]

/-- **Catenation, by subdivision.** For `p, q, r ∈ [0, 1]`, the index of the restrictions of a pair
of paths of Lagrangian subspaces to the interval from `p` to `r` is the sum of the indices of their
restrictions to the intervals from `p` to `q` and from `q` to `r`. -/
theorem pairMaslovIndex_subpath_eq_add (Λ Λ' : ω.LagrangianPath) (p q r : I) :
    (Λ.subpath p r).pairMaslovIndex (Λ'.subpath p r) =
      (Λ.subpath p q).pairMaslovIndex (Λ'.subpath p q) +
        (Λ.subpath q r).pairMaslovIndex (Λ'.subpath q r) := by
  simp only [pairMaslovIndex_subpath_eq_darbouxPath]
  exact Matrix.UnitaryGroup.pairMaslovIndex_subpath_eq_add _ _ p q r

/-! ### Homotopy invariance -/

/-- A homotopy of paths of Lagrangian subspaces has a continuous family of unitary frames in the
chosen Darboux coordinates. -/
private theorem Homotopy.exists_continuous_realImage_eq {Λ₀ Λ₁ : ω.LagrangianPath}
    (F : Λ₀.Homotopy Λ₁) :
    ∃ γ : C(I × I, unitaryGroup (Fin (darbouxDim ω)) ℂ), ∀ p, (γ p : Matrix _ _ ℂ).realImage =
      (F p).map (darbouxEquiv ω : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (darbouxDim ω))) := by
  obtain ⟨L, hL, Φ, hc, hΦ, h⟩ := F.exists_frame
  obtain ⟨γ, hγ⟩ := exists_continuous_realImage_eq_map hL hc hΦ _
    (isSymplectomorphism_darbouxEquiv ω)
  exact ⟨γ, fun p ↦ by rw [hγ, ← h]⟩

/-- **The homotopy axiom.** Let `F` be a homotopy from `Λ₀` to `Λ₁` and `G` one from `Λ₀'` to
`Λ₁'`, whose endpoints may move, such that the intersections `F (s, 0) ∩ G (s, 0)` keep the same
dimension for every `s`, and so do the intersections `F (s, 1) ∩ G (s, 1)`. Then the pairs
`(Λ₀, Λ₀')` and `(Λ₁, Λ₁')` have the same index. -/
theorem pairMaslovIndex_eq_of_homotopy_of_finrank_eq {Λ₀ Λ₁ Λ₀' Λ₁' : ω.LagrangianPath}
    (F : Λ₀.Homotopy Λ₁) (G : Λ₀'.Homotopy Λ₁') {k₀ k₁ : ℕ}
    (hk₀ : ∀ s, finrank ℝ (F (s, 0) ⊓ G (s, 0) : Submodule ℝ V) = k₀)
    (hk₁ : ∀ s, finrank ℝ (F (s, 1) ⊓ G (s, 1) : Submodule ℝ V) = k₁) :
    Λ₀.pairMaslovIndex Λ₀' = Λ₁.pairMaslovIndex Λ₁' := by
  -- Read both homotopies in the chosen Darboux coordinates through continuous unitary frames,
  -- and apply the homotopy axiom of the matrix index to the frames.
  obtain ⟨γ, hγ⟩ := F.exists_continuous_realImage_eq
  obtain ⟨δ, hδ⟩ := G.exists_continuous_realImage_eq
  let slice (ε : C(I × I, unitaryGroup (Fin (darbouxDim ω)) ℂ)) (s : I) :
      Path (ε (s, 0)) (ε (s, 1)) :=
    ⟨⟨fun t ↦ ε (s, t), by fun_prop⟩, rfl, rfl⟩
  have hk (x : I) {k : ℕ}
      (hx : ∀ s, finrank ℝ (F (s, x) ⊓ G (s, x) : Submodule ℝ V) = k) (s : I) :
      finrank ℝ ((γ (s, x) : Matrix _ _ ℂ).realImage ⊓ (δ (s, x) : Matrix _ _ ℂ).realImage :
        Submodule ℝ (EuclideanSpace ℂ (Fin (darbouxDim ω)))) = k := by
    rw [hγ, hδ, ← Submodule.map_inf _ (darbouxEquiv ω).injective, LinearEquiv.finrank_map_eq, hx]
  rw [Λ₀.pairMaslovIndex_eq Λ₀' _ (isSymplectomorphism_darbouxEquiv ω) (slice γ 0) (slice δ 0)
      (fun t ↦ (hγ (0, t)).trans (by rw [F.apply_zero]))
      (fun t ↦ (hδ (0, t)).trans (by rw [G.apply_zero])),
    Λ₁.pairMaslovIndex_eq Λ₁' _ (isSymplectomorphism_darbouxEquiv ω) (slice γ 1) (slice δ 1)
      (fun t ↦ (hγ (1, t)).trans (by rw [F.apply_one]))
      (fun t ↦ (hδ (1, t)).trans (by rw [G.apply_one]))]
  exact Matrix.UnitaryGroup.pairMaslovIndex_eq_of_homotopy_of_finrank_eq _ _ _ _ γ δ
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (hk 0 hk₀) (hk 1 hk₁)

/-- **The homotopy axiom, with fixed endpoints.** Homotopies of the two paths of Lagrangian
subspaces fixing their endpoints do not change the index. -/
theorem pairMaslovIndex_eq_of_homotopy_rel {Λ₀ Λ₁ Λ₀' Λ₁' : ω.LagrangianPath}
    (F : Λ₀.Homotopy Λ₁) (G : Λ₀'.Homotopy Λ₁') (hF₀ : ∀ s, F (s, 0) = Λ₀ 0)
    (hF₁ : ∀ s, F (s, 1) = Λ₀ 1) (hG₀ : ∀ s, G (s, 0) = Λ₀' 0) (hG₁ : ∀ s, G (s, 1) = Λ₀' 1) :
    Λ₀.pairMaslovIndex Λ₀' = Λ₁.pairMaslovIndex Λ₁' :=
  pairMaslovIndex_eq_of_homotopy_of_finrank_eq F G
    (k₀ := finrank ℝ (Λ₀ 0 ⊓ Λ₀' 0 : Submodule ℝ V))
    (k₁ := finrank ℝ (Λ₀ 1 ⊓ Λ₀' 1 : Submodule ℝ V)) (fun s ↦ by rw [hF₀, hG₀])
    fun s ↦ by rw [hF₁, hG₁]

end LagrangianPath

end Index

section Naturality

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω : SymplecticForm V} {ω' : SymplecticForm W}

namespace LagrangianPath

/-- **Naturality.** Moving both paths by a linear symplectomorphism does not change the index. -/
@[simp]
theorem pairMaslovIndex_map (Λ Λ' : ω.LagrangianPath) (f : V ≃ₗ[ℝ] W)
    (hf : IsSymplectomorphism ω ω' f) :
    (Λ.map f hf).pairMaslovIndex (Λ'.map f hf) = Λ.pairMaslovIndex Λ' := by
  -- Read the left side in the Darboux coordinates `e₀ ∘ f⁻¹` of `W`, for the chosen `e₀` of `V`.
  rw [(Λ.map f hf).pairMaslovIndex_eq (Λ'.map f hf) _
      (hf.symm.trans (isSymplectomorphism_darbouxEquiv ω)) Λ.darbouxPath Λ'.darbouxPath
      (fun t ↦ by rw [realImage_darbouxPath, map_apply, Submodule.map_map_symm_trans])
      fun t ↦ by rw [realImage_darbouxPath, map_apply, Submodule.map_map_symm_trans],
    Λ.pairMaslovIndex_eq_darbouxPath Λ']

end LagrangianPath

end Naturality

end TauCeti.SymplecticForm
