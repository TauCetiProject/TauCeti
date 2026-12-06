/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Action
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.MappingTorus
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Transgression

/-!
# The Conley–Zehnder index on the universal cover of seamed paths

Let `φ` be a diffeomorphism of a manifold `M` preserving a nondegenerate two-form `σ`, and let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its mapping torus, with vertical tangent bundle
`V = ker dp`. The Floer theory of `φ` is built on `φ⁻¹`-seamed paths, `γ 1 = φ⁻¹ (γ 0)`, in the path
component `C` of a reference seamed path `γ₀` carrying a seamed symplectic frame `φ₀`, and its
generators are graded by the Conley–Zehnder index read through smooth reference cylinders from a
seamed path `γ` to `γ₀` (`TauCeti.Floer.IsSmoothReferenceCylinder.conleyZehnderIndex`). This file
shows that this index is a function on the universal cover of `C`, and computes how it changes
under the deck transformations.

A loop of seamed paths in `C` at `γ₀` sweeps out a torus `(t, s) ↦ [t, γ_s t]` in `Y_φ`, oriented
by `dt ∧ ds`. The **Chern transgression** of the loop
(`TauCeti.Floer.seamedChernTransgression`, the homomorphism
`TauCeti.SmoothMappingTorus.chernTransgression` read on the fundamental group of `C`) is the first
Chern number of `(V, σ_v)` on that torus.

Two reference cylinders `u` and `u'` from `γ` to `γ₀`, glued, `u` run backwards followed by `u'`,
sweep out a torus `w (s, t) = [t, rectangleTrans (u ∘ (1 - ·)) u' (s, t)]` with the loop coordinate
first. Up to reparametrization, it is the torus of the loop of seamed paths they bound, read
through the transposition `(s, t) ↦ (t, s)` of the square (`TauCeti.SingularCube.squareSwap`),
which reverses orientations. So its vertical Chern number is minus the Chern transgression of the
loop
(`IsSmoothReferenceCylinder.verticalTorusChernNumber_eq_neg_seamedChernTransgression`),
and the cylinder-change law for seamed cylinders
(`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq_sub_two_mul_verticalTorusChernNumber`)
becomes the **recapping law for reference cylinders**
(`IsSmoothReferenceCylinder.conleyZehnderIndex_eq_add_two_mul_seamedChernTransgression`):

`CZ(Φ; u') = CZ(Φ; u) + 2 ψ_c(g)`,

for `g` the loop that runs backwards through `u` and forwards through `u'`, and `ψ_c` the Chern
transgression.

The point of `u` in the universal cover of `C` is the class of its path of seamed paths
(`TauCeti.Floer.IsSmoothReferenceCylinder.toUniversalCover`), and the point of `u'` is the point of
`u` moved by `g` (`TauCeti.Floer.IsSmoothReferenceCylinder.toUniversalCover_eq_smul`). The index on
the fibre of the universal cover over `γ`
(`TauCeti.Floer.IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex`) is therefore
well defined: given one reference cylinder `u`, a point `e` of the fibre gets `CZ(Φ; u)` plus twice
the Chern transgression of the loop relating the point of `u` to `e`
(`TauCeti.UniversalCover.fiberShift`). It is `CZ(Φ; u')` at the point of every reference cylinder
`u'`, it does not depend on `u`, and the deck transformation by a loop `g` raises it by the even
integer `2 ψ_c(g)`:

`CZ(g • e) = CZ(e) + 2 ψ_c(g)`.

At a nondegenerate seamed orbit it is an integer
(`IsSmoothReferenceCylinder.exists_int_universalCoverConleyZehnderIndex_eq`).

The index needs a seam map `D = dφ⁻¹` preserving `σ`, a seamed symplectic frame `φ₀` along `γ₀` and
a family `Φ` of linear maps along `γ` preserving `σ`, such as the linearized flow along a seamed
orbit. These are stated along `γ` and `γ₀`, and read along the boundary curves of each reference
cylinder, which agree with `γ` and `γ₀` on `[0, 1]`.

## Main definitions

* `TauCeti.Floer.seamedChernTransgression`: the Chern transgression `π₁(C, γ₀) → ℤ`.
* `TauCeti.Floer.IsSmoothReferenceCylinder.conleyZehnderIndex`: the Conley–Zehnder index of `Φ`
  through a reference cylinder.
* `TauCeti.Floer.IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex`: the Conley–Zehnder
  index on the fibre of the universal cover of `C` over `γ`.

## Main results

* `IsSmoothReferenceCylinder.verticalTorusChernNumber_eq_neg_seamedChernTransgression`: the torus
  swept out by two reference cylinders has vertical Chern number minus the Chern transgression of
  the loop they bound.
* `IsSmoothReferenceCylinder.conleyZehnderIndex_eq_add_two_mul_seamedChernTransgression`: the
  recapping law for reference cylinders.
* `IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex_toUniversalCover`: the index on the
  universal cover at the point of a reference cylinder is the index through it.
* `IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex_smul`: the recapping law on the
  universal cover.
* `IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex_eq_universalCoverConleyZehnderIndex`:
  the index on the universal cover does not depend on the reference cylinder used to define it.
* `IsSmoothReferenceCylinder.exists_int_universalCoverConleyZehnderIndex_eq`: it is an integer at a
  nondegenerate seamed orbit.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. **3** (2005), 221–311, §3.1 (the covers of the space of sections of the
  mapping torus, their grading, and the change of the grading under the deck group).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index and its change with the
  trivialization).
-/

public section

noncomputable section

open Set Function Module TauCeti.UniversalCover TauCeti.SmoothTwoForm
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

namespace IsSmoothReferenceCylinder

/-! ### The reference data along the boundary curves of a reference cylinder -/

section Curves

variable [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {W : Type} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ω₀ : SymplecticForm W} {ψ : M ≃ₜ M} {γ γ₀ : SeamedPath ψ} {u : ℝ × ℝ → M}

omit [NormedSpace ℝ W] in
/-- A family along a curve of the unit interval takes the same point of the tangent bundle along
equal curves. -/
private theorem continuous_tangentBundle_congr {c c' : unitInterval → M} (h : c = c')
    {Φ : ∀ t, TangentSpace I (c 0) ≃L[ℝ] TangentSpace I (c t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (c 0) ↦
      (⟨c q.1, Φ q.1 q.2⟩ : TangentBundle I M)) :
    Continuous fun q : unitInterval × TangentSpace I (c' 0) ↦
      (⟨c' q.1, Φ q.1 q.2⟩ : TangentBundle I M) := by
  subst h
  exact hΦ

/-- A family along a curve of the unit interval preserving `σ` preserves it along equal curves. -/
private theorem eval₂_congr {c c' : unitInterval → M} (h : c = c')
    {Φ : ∀ t, TangentSpace I (c 0) ≃L[ℝ] TangentSpace I (c t)}
    (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (c t) (Φ t a) (Φ t b) = σ.eval₂ (c 0) a b)
    (t : unitInterval) (a b : TangentSpace I (c' 0)) :
    σ.eval₂ (c' t) (Φ t a) (Φ t b) = σ.eval₂ (c' 0) a b := by
  subst h
  exact hΦσ t a b

/-- A symplectic frame along a curve is a symplectic frame along every equal curve. -/
private theorem isSymplecticFrame_congr {c c' : unitInterval → M} (h : c = c')
    {φ₀ : ∀ t, W ≃L[ℝ] TangentSpace I (c t)} (hφ₀ : IsSymplecticFrame σ ω₀ c φ₀) :
    IsSymplecticFrame σ ω₀ c' φ₀ := by
  subst h
  exact hφ₀

omit [IsManifold I ∞ M] in
/-- A seam map takes the same values at equal points, read in the common model of the tangent
spaces. -/
private theorem seamMap_congr {f : M → M}
    (D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (f x)) {x y : M} (h : x = y) (v : E) :
    D x v = D y v := by
  subst h
  rfl

/-- A symplectic frame along `γ₀` is a symplectic frame along the final curve `u (1, ·)` of a
reference cylinder to `γ₀`. -/
theorem isSymplecticFrame_apply_one (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀) :
    IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ u (1, t)) φ₀ :=
  isSymplecticFrame_congr (funext hu.apply_one).symm hφ₀

omit [IsManifold I ∞ M] in
/-- A frame along `γ₀` carried along its seam by `D` is carried along the seam of the final curve
`u (1, ·)` of a reference cylinder to `γ₀` by `D`. -/
theorem seamMap_apply_one (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (ψ x)}
    {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v)) (v : W) :
    φ₀ 1 v = D (u (1, 0)) (φ₀ 0 v) :=
  (hφ₀₁ v).trans (seamMap_congr D (by simpa using (hu.apply_one 0).symm) _)

/-- A family of linear maps along `γ`, continuous on the tangent bundle, is continuous on the
tangent bundle along the initial curve `u (0, ·)` of a reference cylinder from `γ`. -/
theorem continuous_tangentBundle_apply_zero (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
      (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M)) :
    Continuous fun q : unitInterval × TangentSpace I (u (0, 0)) ↦
      (⟨u (0, q.1), Φ q.1 q.2⟩ : TangentBundle I M) :=
  continuous_tangentBundle_congr (c := fun t : unitInterval ↦ γ.val t)
    (c' := fun t : unitInterval ↦ u (0, t)) (funext hu.apply_zero).symm hΦ

/-- A family of linear maps along `γ` preserving `σ` preserves it along the initial curve
`u (0, ·)` of a reference cylinder from `γ`. -/
theorem eval₂_apply_zero (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
    (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)
    (t : unitInterval) (a b : TangentSpace I (u (0, 0))) :
    σ.eval₂ (u (0, t)) (Φ t a) (Φ t b) = σ.eval₂ (u (0, 0)) a b :=
  eval₂_congr (c := fun t : unitInterval ↦ γ.val t) (c' := fun t : unitInterval ↦ u (0, t))
    (funext hu.apply_zero).symm hΦσ t a b

end Curves

/-! ### The loop bounded by two reference cylinders -/

section Swept

variable {ψ : M ≃ₜ M} {γ γ₀ : SeamedPath ψ} {u u' : ℝ × ℝ → M}

/-- The loop of seamed paths bounded by two reference cylinders, which runs from `γ₀` backwards
through `u` to `γ` and forwards through `u'` back to `γ₀`, reparametrized by
`Path.transReparam id id` so that it runs at the speeds of `TauCeti.rectangleTrans`. -/
private def sweptLoop (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    Path (pathComponentSelf γ₀) (pathComponentSelf γ₀) :=
  (hu.componentPath.trans hu'.componentPath.symm).reparam (Path.transReparam id id)
    Path.continuous_transReparam_id_id (Path.transReparam_zero le_rfl)
    (Path.transReparam_one le_rfl)

/-- At time `s`, the loop bounded by two reference cylinders is the curve of their concatenation
`rectangleTrans (u ∘ (1 - ·)) u'` at `s`. -/
private theorem sweptLoop_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (s t : unitInterval) :
    ((sweptLoop hu hu' s : SeamedPath ψ)).val t =
      rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t) := by
  have hedge (t : ℝ) : (u ∘ Prod.map (fun s ↦ 1 - s) id) (1, t) = u' (0, t) := by
    simpa using apply_zero_eq_apply_zero hu hu' t
  rw [sweptLoop, Path.coe_reparam, comp_apply, trans_componentPath_apply]
  have h₀ := Real.smoothTransition.nonneg (3 * (s : ℝ) - 2)
  have h₁ := Real.smoothTransition.le_one (3 * (s : ℝ))
  rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
  · -- Before the middle, the concatenation runs backwards through `u`.
    rw [rectangleTrans_eq_left hedge (by dsimp only; linarith), Path.coe_transReparam_of_le hs, id]
    split_ifs with h'
    · simp only [comp_apply, Prod.map_apply, id_eq]
      ring_nf
    · linarith
  · -- After the middle, it runs forwards through `u'`, resting at `γ` at the middle.
    rw [rectangleTrans_eq_right hedge (by dsimp only; linarith), Path.coe_transReparam_of_lt hs, id]
    simp only [comp_apply, Prod.map_apply, id_eq]
    split_ifs with h'
    · have hz : Real.smoothTransition (3 * (s : ℝ) - 2) = 0 := by linarith
      have h₂ : (1 - 2 * ((1 + 0) / 2) : ℝ) = 0 := by norm_num
      rw [hz, h₂]
      exact apply_zero_eq_apply_zero hu hu' t
    · ring_nf

/-- The loop bounded by two reference cylinders, as a loop of seamed paths at `γ₀`. -/
private def sweptGenLoop (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    Ω^ (Fin 1) (SeamedPath ψ) γ₀ :=
  GenLoop.map ⟨Subtype.val, continuous_subtypeVal⟩ rfl
    ((genLoopEquivOfUnique (Fin 1)).symm (sweptLoop hu hu'))

/-- At time `s`, the loop of seamed paths bounded by two reference cylinders is the curve of their
concatenation at `s`. -/
private theorem sweptGenLoop_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (s t : unitInterval) :
    ((sweptGenLoop hu hu' fun _ ↦ s : SeamedPath ψ)).val t =
      rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t) := by
  rw [sweptGenLoop, GenLoop.map_apply, ContinuousMap.coe_mk,
    GenLoop.genLoopEquivOfUnique_symm_apply]
  exact sweptLoop_apply hu hu' s t

/-- The class of the loop of seamed paths bounded by two reference cylinders is the image of the
class of the loop `(u backwards) * u'` in the path component of `γ₀`. -/
private theorem mk_sweptGenLoop (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    (⟦sweptGenLoop hu hu'⟧ : HomotopyGroup (Fin 1) (SeamedPath ψ) γ₀) =
      HomotopyGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(pathComponent γ₀, SeamedPath ψ)) rfl
          (HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))) := by
  have hL : Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm) =
      Path.Homotopic.Quotient.mk (sweptLoop hu hu') :=
    Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ _ _ _ _⟩
  rw [hL, HomotopyGroup.pi1MulEquivFundamentalGroup_symm_fromPath_mk, HomotopyGroup.map_mk]
  rfl

end Swept

/-! ### The index through a reference cylinder -/

section Index

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (h : σ.IsNondegenerate)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u u' : ℝ × ℝ → M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)

include h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ in
/-- **The Conley–Zehnder index through a reference cylinder.** Let `D = dφ⁻¹` be the seam map of
`φ⁻¹`-seamed paths, preserving `σ`, `φ₀` a symplectic frame along the reference path `γ₀` carried
along its seam by `D`, and `Φ` a continuous family of linear maps along `γ` preserving `σ`, such as
the linearized flow along a seamed orbit. For a reference cylinder `u` from `γ` to `γ₀`, this is the
Conley–Zehnder index of `Φ` through the seamed cylinder `u`
(`TauCeti.Floer.IsSmoothReferenceCylinder.conleyZehnderIndex_def`), read in a frame of `u`
extending `φ₀`. -/
def conleyZehnderIndex (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) : ℝ :=
  IsSmoothSeamedCylinder.conleyZehnderIndex (f := φ.symm) h hu.isSmoothSeamedCylinder hD hDσ
    (hu.isSymplecticFrame_apply_one hφ₀)
    (hu.seamMap_apply_one hφ₀₁) (hu.continuous_tangentBundle_apply_zero hΦ)
    (hu.eval₂_apply_zero hΦσ)

/-- The index through a reference cylinder is the index through the seamed cylinder it is, with
the reference data read along its boundary curves. -/
theorem conleyZehnderIndex_def (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) :
    hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ =
      IsSmoothSeamedCylinder.conleyZehnderIndex (f := φ.symm) h hu.isSmoothSeamedCylinder hD hDσ
        (hu.isSymplecticFrame_apply_one hφ₀) (hu.seamMap_apply_one hφ₀₁)
        (hu.continuous_tangentBundle_apply_zero hΦ) (hu.eval₂_apply_zero hΦσ) :=
  (rfl)

/-- The index through a seamed cylinder only depends on its boundary curves through their values
as functions. -/
private theorem _root_.TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_congr
    {f : M → M} {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (f x)}
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w) {c c' c₀ c₀' : ℝ → M}
    (hc : c = c') (hc₀ : c₀ = c₀') {v : ℝ × ℝ → M} (hv : IsSmoothSeamedCylinder I f c c₀ v)
    (hv' : IsSmoothSeamedCylinder I f c' c₀' v)
    {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (c₀ t)}
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ c₀ t) φ₀)
    (hφ₀' : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ c₀' t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (c₀ 0) (φ₀ 0 v)) (hφ₀₁' : ∀ v, φ₀ 1 v = D (c₀' 0) (φ₀ 0 v))
    {Φ : ∀ t : unitInterval, TangentSpace I (c 0) ≃L[ℝ] TangentSpace I (c t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (c 0) ↦
      (⟨c q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (c' 0) ↦
      (⟨c' q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (c t) (Φ t a) (Φ t b) = σ.eval₂ (c 0) a b)
    (hΦσ' : ∀ (t : unitInterval) a b, σ.eval₂ (c' t) (Φ t a) (Φ t b) = σ.eval₂ (c' 0) a b) :
    hv.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ =
      hv'.conleyZehnderIndex h hD hDσ hφ₀' hφ₀₁' hΦ' hΦσ' := by
  subst hc hc₀
  rfl

/-- **The index through a reference cylinder at a nondegenerate seamed orbit is an integer.** If
`Φ` starts at the identity and `Φ(1)` agrees with the seam map `D (γ 0)` on no nonzero vector, as
the linearized flow along a nondegenerate seamed orbit does, the index of `Φ` through a reference
cylinder is an integer. -/
theorem exists_int_conleyZehnderIndex_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = D (γ.val 0) v → v = 0) :
    ∃ k : ℤ, hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ = k :=
  hu.isSmoothSeamedCylinder.exists_int_conleyZehnderIndex_eq h hD hDσ _ _ _ _ hΦ₀
    fun v hv ↦ hΦ₁ v (hv.trans (seamMap_congr D (by simpa using hu.apply_zero 0) _))

end Index

end IsSmoothReferenceCylinder

/-! ### The Chern transgression on the path component -/

section Chern

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G : Type*)
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]

/-- **The Chern transgression of loops of seamed paths in the path component `C` of `γ₀`**, the
homomorphism `π₁(C, γ₀) → ℤ` sending a loop `s ↦ γ_s` of `φ⁻¹`-seamed paths in `C` to the first
Chern number of the vertical tangent bundle `(V, σ_v)` of the mapping torus `Y_φ` on the torus
`(t, s) ↦ [t, γ_s t]` it sweeps out: `TauCeti.SmoothMappingTorus.chernTransgression`, read on the
fundamental group of `C` through the inclusion of `C` into the space of seamed paths. -/
def seamedChernTransgression (γ₀ : SeamedPath φ.toHomeomorph.symm) :
    Additive (FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) →+ ℤ :=
  (SmoothMappingTorus.chernTransgression hσ h G γ₀).comp
    ((HomotopyGroup.mapHom (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(pathComponent γ₀, SeamedPath φ.toHomeomorph.symm)) rfl).comp
        HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toMonoidHom).toAdditive

/-- The Chern transgression of a loop in the path component of `γ₀` is the Chern transgression of
the same loop of seamed paths. -/
theorem seamedChernTransgression_apply (γ₀ : SeamedPath φ.toHomeomorph.symm)
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :
    seamedChernTransgression hσ h G γ₀ (Additive.ofMul g) =
      SmoothMappingTorus.chernTransgression hσ h G γ₀ (Additive.ofMul (HomotopyGroup.map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent γ₀, SeamedPath φ.toHomeomorph.symm))
          rfl (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g))) :=
  (rfl)

namespace IsSmoothReferenceCylinder

variable {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u u' : ℝ × ℝ → M}

/-! #### The torus swept out by two reference cylinders -/

/-- The torus swept out by the loop bounded by two reference cylinders, read through the
transposition of the square: `(s, t) ↦ [t, rectangleTrans (u ∘ (1 - ·)) u' (s, t)]`, with the loop
coordinate first. -/
private def sweptTorus (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    C(Fin 2 → unitInterval, SmoothMappingTorus φ) :=
  (freeLoopTorusCube (GenLoop.map (SmoothMappingTorus.seamedPathLoop φ) rfl (sweptGenLoop hu hu') :
    SingularCube C(Circle, SmoothMappingTorus φ) 1)).comp SingularCube.squareSwap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- The torus swept out by two reference cylinders is `(s, t) ↦ [t, rectangleTrans u u' (s, t)]`. -/
private theorem sweptTorus_apply (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (y : Fin 2 → unitInterval) :
    sweptTorus hu hu' y = SmoothMappingTorus.mk φ (y 1)
      (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ))) := by
  rw [sweptTorus, ContinuousMap.comp_apply, freeLoopTorusCube_apply, SingularCube.squareSwap_apply,
    comp_apply, comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, GenLoop.coe_map,
    ContinuousMap.comp_apply,
    SmoothMappingTorus.seamedPathLoop_unitToCircle]
  exact congrArg (SmoothMappingTorus.mk φ (y 1)) (sweptGenLoop_apply hu hu' (y 0) (y 1))

/-- **The Chern number of the torus swept out by two reference cylinders.** Two reference cylinders
`u` and `u'` from `γ` to `γ₀`, glued, `u` run backwards followed by `u'`, sweep out the torus
`w (s, t) = [t, rectangleTrans (u ∘ (1 - ·)) u' (s, t)]` in the mapping torus. Its vertical Chern
number is minus the Chern transgression of the loop of seamed paths they bound: `w` is the torus
`(t, s) ↦ [t, γ_s t]` of that loop with its coordinates exchanged, which reverses its
orientation. -/
theorem verticalTorusChernNumber_eq_neg_seamedChernTransgression
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u')
    {w : C(Fin 2 → unitInterval, SmoothMappingTorus φ)}
    (hw : ∀ y, w y = SmoothMappingTorus.mk φ (y 1)
      (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))) :
    SmoothMappingTorus.verticalTorusChernNumber hσ h G w =
      -seamedChernTransgression hσ h G γ₀ (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))) := by
  have hw' : w = sweptTorus hu hu' := ContinuousMap.ext fun y ↦ by rw [hw, sweptTorus_apply]
  rw [hw', sweptTorus, SmoothMappingTorus.verticalTorusChernNumber_comp_squareSwap,
    seamedChernTransgression_apply, ← mk_sweptGenLoop,
    SmoothMappingTorus.chernTransgression_ofMul_mk]

/-! #### The recapping law -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)

/-- **The recapping law for reference cylinders.** Let `D = dφ⁻¹`, and `u`, `u'` two reference
cylinders from `γ` to `γ₀`. The Conley–Zehnder index of `Φ` through `u'` is its index through `u`
plus twice the Chern transgression of the loop of seamed paths that runs from `γ₀` backwards
through `u` to `γ`, and forwards through `u'` back to `γ₀`. -/
theorem conleyZehnderIndex_eq_add_two_mul_seamedChernTransgression
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu'.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ =
      hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ +
        2 * seamedChernTransgression hσ h G γ₀ (Additive.ofMul (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))) := by
  have h₀ : (fun t ↦ u' (0, t)) = fun t ↦ u (0, t) :=
    funext fun t ↦ (apply_zero_eq_apply_zero hu hu' t).symm
  have h₁ : (fun t ↦ u' (1, t)) = fun t ↦ u (1, t) :=
    funext fun t ↦ (apply_one_eq_apply_one hu hu' t).symm
  -- The cylinder `u'`, read with the boundary curves of `u`.
  have hu'' : IsSmoothSeamedCylinder I φ.symm (fun t ↦ u (0, t)) (fun t ↦ u (1, t)) u' := by
    rw [← h₀, ← h₁]
    exact hu'.isSmoothSeamedCylinder
  have hlaw := IsSmoothSeamedCylinder.conleyZehnderIndex_eq_sub_two_mul_verticalTorusChernNumber hσ
    h hD hDσ hDφ hu.isSmoothSeamedCylinder hu'' (hu.isSymplecticFrame_apply_one hφ₀)
    (hu.seamMap_apply_one hφ₀₁) G (sweptTorus_apply hu hu')
    (hu.continuous_tangentBundle_apply_zero hΦ) (hu.eval₂_apply_zero hΦσ)
  rw [conleyZehnderIndex_def, conleyZehnderIndex_def]
  refine (IsSmoothSeamedCylinder.conleyZehnderIndex_congr (f := φ.symm) h hD hDσ h₀ h₁
    hu'.isSmoothSeamedCylinder hu'' _ (hu.isSymplecticFrame_apply_one hφ₀) _
    (hu.seamMap_apply_one hφ₀₁) _ (hu.continuous_tangentBundle_apply_zero hΦ) _
    (hu.eval₂_apply_zero hΦσ)).trans ?_
  rw [hlaw, verticalTorusChernNumber_eq_neg_seamedChernTransgression hσ h G hu hu'
    (sweptTorus_apply hu hu')]
  push_cast
  ring

/-! #### The index on the universal cover -/

include hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ in
/-- **The Conley–Zehnder index on the fibre of the universal cover over `γ`.** Given one reference
cylinder `u` from `γ` to `γ₀`, a point `e` of the fibre over `γ` of the universal cover of the path
component of `γ₀` gets the index of `Φ` through `u` plus twice the Chern transgression of the loop
`g` with `g • [u] = e` (`TauCeti.UniversalCover.fiberShift`). It is the index of `Φ` through `u'` at
the point of every reference cylinder `u'`
(`IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex_toUniversalCover`), and it does not
depend on `u`
(`IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex_eq_universalCoverConleyZehnderIndex`).
-/
def universalCoverConleyZehnderIndex
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) : ℝ :=
  hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ +
    2 * fiberShift (seamedChernTransgression hσ h G γ₀) e hu.toUniversalCover

/-- The defining formula of the index on the universal cover. -/
theorem universalCoverConleyZehnderIndex_def
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) :
    hu.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ e =
      hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ +
        2 * fiberShift (seamedChernTransgression hσ h G γ₀) e hu.toUniversalCover :=
  (rfl)

/-- **The index on the universal cover at the point of a reference cylinder** is the index of `Φ`
through that cylinder. -/
theorem universalCoverConleyZehnderIndex_toUniversalCover
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ
        ⟨hu'.toUniversalCover, hu'.proj_toUniversalCover⟩ =
      hu'.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ := by
  have hshift : fiberShift (seamedChernTransgression hσ h G γ₀) hu'.toUniversalCover
      hu.toUniversalCover = seamedChernTransgression hσ h G γ₀ (Additive.ofMul
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))) := by
    rw [toUniversalCover_eq_smul hu hu', fiberShift_smul_self]
  rw [universalCoverConleyZehnderIndex_def,
    conleyZehnderIndex_eq_add_two_mul_seamedChernTransgression hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hDφ hu
      hu', ← hshift]

/-- **The recapping law on the universal cover.** Moving a point of the fibre over `γ` by a loop
`g` of seamed paths at `γ₀` raises its index by twice the Chern transgression of `g`, an even
integer. -/
theorem universalCoverConleyZehnderIndex_smul
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) :
    hu.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ
        ⟨g • (e : UniversalCover (pathComponentSelf γ₀)), by
          rw [mem_preimage, proj_smul]
          exact e.property⟩ =
      hu.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ e +
        2 * seamedChernTransgression hσ h G γ₀ (Additive.ofMul g) := by
  rw [universalCoverConleyZehnderIndex_def, universalCoverConleyZehnderIndex_def, Subtype.coe_mk,
    fiberShift_smul_left _ g (e.property.trans hu.proj_toUniversalCover.symm)]
  push_cast
  ring

/-- **The index on the universal cover does not depend on the reference cylinder** used to define
it. -/
theorem universalCoverConleyZehnderIndex_eq_universalCoverConleyZehnderIndex
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ =
      hu'.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ := by
  funext e
  -- Write `e` as a translate of the point of `u`, and the point of `u'` as one too.
  obtain ⟨g, hg : g • hu.toUniversalCover = e⟩ := proj_eq_iff_mem_orbit.mp
    (e.property.trans hu.proj_toUniversalCover.symm :
      (e : UniversalCover (pathComponentSelf γ₀)).proj = hu.toUniversalCover.proj)
  set g' := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm))
  have he : (e : UniversalCover (pathComponentSelf γ₀)) = (g * g'⁻¹) • hu'.toUniversalCover := by
    rw [toUniversalCover_eq_smul hu hu', smul_smul, inv_mul_cancel_right, hg]
  have h₁ : fiberShift (seamedChernTransgression hσ h G γ₀) e hu.toUniversalCover =
      seamedChernTransgression hσ h G γ₀ (Additive.ofMul g) := by
    rw [← hg, fiberShift_smul_self]
  have h₂ : fiberShift (seamedChernTransgression hσ h G γ₀) e hu'.toUniversalCover =
      seamedChernTransgression hσ h G γ₀ (Additive.ofMul (g * g'⁻¹)) := by
    rw [he, fiberShift_smul_self]
  rw [universalCoverConleyZehnderIndex_def, universalCoverConleyZehnderIndex_def,
    conleyZehnderIndex_eq_add_two_mul_seamedChernTransgression hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hDφ hu
      hu', h₁, h₂, ofMul_mul, ofMul_inv, map_add, map_neg]
  push_cast
  ring

/-- **The index on the universal cover at a nondegenerate seamed orbit is an integer.** If `Φ`
starts at the identity and `Φ(1)` agrees with the seam map `D (γ 0)` on no nonzero vector, as the
linearized flow along a nondegenerate seamed orbit does, the index of every point of the fibre
over `γ` is an integer. -/
theorem exists_int_universalCoverConleyZehnderIndex_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = D (γ.val 0) v → v = 0)
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) :
    ∃ k : ℤ, hu.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ e = k := by
  obtain ⟨k, hk⟩ := hu.exists_int_conleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hΦ₀ hΦ₁
  exact ⟨k + 2 * fiberShift (seamedChernTransgression hσ h G γ₀) e hu.toUniversalCover, by
    rw [universalCoverConleyZehnderIndex_def, hk]
    push_cast
    ring⟩

end IsSmoothReferenceCylinder

end Chern

end TauCeti.Floer
