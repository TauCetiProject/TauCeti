/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Area
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
public import TauCeti.Geometry.Symplectic.Floer.Plane.CappedAction
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Path.Map
import TauCeti.Topology.Path.Segment
import TauCeti.Topology.PathSpace.Loop

/-!
# The area of the cap swept out by a smooth disc

A free homotopy of loops `F` from the constant loop at a point to a loop `γ` sweeps out a disc
bounding `γ`, whose centre is that point. Its cap is the trivial cap of the constant loop lifted
along `F` (`TauCeti.Floer.RawCap.transportAlong F (𝟙 _)`), and its cap class is
`TauCeti.Floer.SphericalCapClass.ofDisc ω c F`. This is how a PSS plane determines the cap of its
asymptotic orbit (`TauCeti.Floer.PSSPlane.rawCap`). The lift runs along the seam of `F`, which
moves from the centre of the disc to the base point of `γ`, so the cap is described through
conjugations of loops by tails of the seam rather than by a disc based at the base point of `γ`.
This file computes it, and its area, when `F` is the image of a disc in the plane.

* **The cap of the image of a disc.** Suppose that `F` is the image under a map `v : Z → X` of a
  free homotopy `G` from a constant loop to a loop `β` in a space `Z` where every disc bounding the
  constant loop at the base point `b` of `β` is trivial, such as a real vector space, whose loop
  spaces are contractible (`Path.contractibleSpace_of_module`). Then the cap of `F`
  is the class of the image under `v` of any disc bounding `β`
  (`TauCeti.Floer.RawCap.transportAlong_id_eq_mk_of_forall_apply_eq`).
* **The disc of a smooth based cap.** A smooth based cap `u` of `γ` run backwards,
  `(s, t) ↦ u (1 - s, t)`, is such a free homotopy
  (`TauCeti.Floer.IsSmoothBasedCap.freeHomotopy`), and its cap is the raw cap of `u`
  (`TauCeti.Floer.IsSmoothBasedCap.transportAlong_freeHomotopy`).
* **Its area.** Let `v` be a smooth map from a real normed space `V`, such as the plane, into a
  compact manifold `M`, and let `β` be a smooth `1`-periodic curve in `V`. The based cone
  `(s, t) ↦ (1 - s) • β t + s • β 0` is a smooth based cap of `β`, so its image under `v` is a
  smooth based cap of `γ` representing the cap of `F`. For a closed `C¹` two-form `φ`, the area of
  the cap of `F` (`TauCeti.Floer.RawCap.area`) is therefore the integral of `φ` over the image of
  this cone, and moving its apex from `β 0` to any point `e` of `V` does not change the integral
  (`TauCeti.Floer.RawCap.area_transportAlong_id_of_forall_apply_eq`). The cap is oriented from `γ`
  to its centre, so this is the integral of `φ` over the cone `(s, t) ↦ v ((1 - s) • β t + s • e)`
  run from `γ` to `v e`. The same holds for the area of the cap class
  (`TauCeti.Floer.SphericalCapClass.area_ofDisc_of_forall_apply_eq`).
* **The end disc of a PSS plane.** For `V = ℝ × ℝ`, `β` the circle `ε s = R` of the end of a PSS
  plane `p`, run through by its end disc `p.endDisc R`, and apex `0`, the cone is the end disc run
  from its boundary, so the area of the cap is `-ε ∫_{D_R} v^* φ`, minus the sign of the end times
  the integral of `v^* φ` over the disc `‖w‖ ≤ exp (2πR)`
  (`TauCeti.Floer.RawCap.area_transportAlong_id_of_forall_apply_eq_endDisc`,
  `TauCeti.Floer.SphericalCapClass.area_ofDisc_of_forall_apply_eq_endDisc`), by
  `TauCeti.rectangleIntegral_comp_endDisc`. With discs oriented from their centre, as in the
  capped action, this is `ε ∫_{D_R} v^* φ`, the area term of the capped action
  `A_H(ℓ_R, v ∘ endDisc R)` of the boundary loop `ℓ_R` capped by the restriction of the plane to
  `D_R` (`TauCeti.Geometry.Symplectic.Floer.Plane.CappedAction`).

## Main results

* `TauCeti.Floer.RawCap.transportAlong_id_eq_mk_of_forall_apply_eq`: the cap of the image of a
  disc in a space with unique caps of its constant loops is the image of any disc there.
* `TauCeti.Floer.IsSmoothBasedCap.transportAlong_freeHomotopy`: the cap of the disc swept out by
  a smooth based cap is its raw cap.
* `TauCeti.Floer.RawCap.area_transportAlong_id_of_forall_apply_eq`,
  `TauCeti.Floer.SphericalCapClass.area_ofDisc_of_forall_apply_eq`: the area of the cap of the
  image of a smooth disc in a real normed space is the integral over the image of a cone.
* `TauCeti.Floer.RawCap.area_transportAlong_id_of_forall_apply_eq_endDisc`,
  `TauCeti.Floer.SphericalCapClass.area_ofDisc_of_forall_apply_eq_endDisc`: for the end disc of a
  PSS plane, the area is `-ε ∫_{D_R} v^* φ`.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.1, on the action of paths on higher homotopy groups
  and the loop-space description of `π₂`.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps and the caps they give their orbits.
-/

public section

open CategoryTheory ContinuousMap AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy

namespace TauCeti.Floer

namespace RawCap

/-- **The cap swept out by the image of a disc.** Let `F` be a free homotopy of loops in `X` from a
constant loop to a loop `γ` at `y`, sweeping out a disc bounding `γ`, and suppose that `F` is the
image under a map `v : Z → X` of a free homotopy `G` in `Z` from a constant loop to a loop `β`, in
a space `Z` where the constant loop at the base point `b` of `β` has a single raw cap (for
instance a real vector space, whose loop spaces are contractible, or any space with trivial
`π₂`). Then the cap obtained by transporting the trivial cap of the constant loop along `F` is the
class of the image under `v` of any disc `Q'` bounding `β` in `Z`: of any path of loops
`Q` at `y` from `γ` to the constant loop which is pointwise the image of `Q'` under `v`. -/
theorem transportAlong_id_eq_mk_of_forall_apply_eq {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (v : C(Z, X)) {c b : Z} {β : Ω Z b}
    [Subsingleton (RawCap (Path.refl b))] {x y : X} {γ : Ω X y}
    (G : HomotopyWith (Path.refl c).toContinuousMap β.toContinuousMap fun g => g 0 = g 1)
    (F : HomotopyWith (Path.refl x).toContinuousMap γ.toContinuousMap fun g => g 0 = g 1)
    (hF : ∀ p, F p = v (G p)) (Q : Path γ (Path.refl y)) (Q' : Path β (Path.refl b))
    (hQ : ∀ s t, Q s t = v (Q' s t)) :
    transportAlong F (𝟙 _) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk Q) := by
  have hb : v b = y := by
    simpa using (hF (1, 0)).symm
  set Φ := v.loopMap hb
  -- The lift ends with the reparametrization `Path.conjLoopReflPath γ`, which has no pointwise
  -- description; by its naturality it is written through the cap `Q`. What remains is a loop of
  -- loops at the constant loop which is the image under `v` of a loop of loops in `Z`.
  have key := Path.mk_conjLoopReflPath_comp_map (FundamentalGroupoid.fromPath
    (Path.Homotopic.Quotient.mk Q))
  rw [Path.conjLoopReflPath_refl] at key
  rw [transportAlong_def, transport_def, HomotopyWith.conjLoopHom_def, IsIso.inv_comp,
    IsIso.inv_inv, (FundamentalGroupoid.map F.basepointPath.conjLoop).map_id, Category.id_comp]
  have key' : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.conjLoopReflPath γ)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk Q) ≫
        FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (Path.refl y).conjLoopContraction.symm) ≫
        Groupoid.inv ((FundamentalGroupoid.map (Path.refl y).conjLoop).map
          (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk Q))) := by
    rw [← Category.assoc, ← key]
    -- `simp` and `rw` cannot cancel here: the composite is type-correct only after unfolding
    -- `Path.conjLoop`, whose definition is not exposed, so the cancellation is a term.
    exact ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Groupoid.comp_inv _)) |>.trans (Category.comp_id _)).symm
  rw [key', ← Groupoid.inv_eq_inv]
  -- The remaining loop of loops at the constant loop, and its counterpart in `Z`.
  set L := ((Path.refl y).conjLoopContraction.symm.trans
    (Q.map (Path.refl y).conjLoop.continuous).symm |>.trans F.conjLoopPath.symm).trans
      F.basepointPath.conjLoopContraction
  set L' := ((Path.refl b).conjLoopContraction.symm.trans
    (Q'.map (Path.refl b).conjLoop.continuous).symm |>.trans G.conjLoopPath.symm).trans
      G.basepointPath.conjLoopContraction
  -- Every loop of `L` is the image under `v` of the corresponding loop of `L'`.
  have hrefl (t : unitInterval) : Path.refl y t = v (Path.refl b t) := hb.symm
  have hΦ {ℓ : Path y y} {ℓ' : Path b b} (h : ∀ t, ℓ t = v (ℓ' t)) : ℓ = Φ ℓ' :=
    v.eq_loopMap_of_apply hb h
  have hLL' (a : unitInterval) : L a = Φ (L' a) :=
    Path.trans_apply_of_apply Φ (Path.trans_apply_of_apply Φ (Path.trans_apply_of_apply Φ
      (Path.symm_apply_of_apply Φ fun r ↦ hΦ (Path.conjLoopContraction_apply_of_apply v hrefl r))
      (Path.symm_apply_of_apply Φ fun r ↦ hΦ (Path.conjLoop_apply_of_apply v hrefl (hQ r))))
      (Path.symm_apply_of_apply Φ fun r ↦ hΦ (F.conjLoopPath_apply_of_apply v hF r)))
      (fun r ↦ hΦ (Path.conjLoopContraction_apply_of_apply v
        (F.basepointPath_apply_of_apply v hF) r)) a
  -- In `Z` every loop of loops at the constant loop is trivial, so `L` is trivial.
  have hL' : L'.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1
    (Subsingleton.elim (α := RawCap (Path.refl b)) _ _)
  have hL : L.Homotopic (Path.refl _) :=
    Path.Homotopic.of_coe_eq (funext hLL') (funext fun a ↦ by simp [Φ]) (hL'.map Φ)
  -- The goal is a composite of `≫` and `Groupoid.inv` of path classes, in which `⟦L⟧` never
  -- occurs syntactically, and it cannot be reassociated categorically to `⟦Q⟧ ≫ ⟦L⟧` because
  -- that is type-correct only after unfolding `Path.conjLoop`, whose definition is not exposed.
  -- The composite is by definition the class of the concatenated path, so the reassociation is
  -- done as a homotopy of paths, after which `L` is cancelled by `hL`.
  exact Path.Homotopic.Quotient.eq.2 <| Path.Homotopic.trans
    ⟨(Path.Homotopy.transAssoc _ _ _).hcomp (Path.Homotopy.refl _)⟩ <| Path.Homotopic.trans
      ⟨Path.Homotopy.transAssoc _ _ _⟩ <| ((Path.Homotopic.refl Q).hcomp hL).trans
        ⟨Path.Homotopy.transRefl Q⟩

end RawCap

namespace IsSmoothBasedCap

open scoped _root_.Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {x : M} {γ : Ω M x} {u : ℝ × ℝ → M}

/-- The free homotopy of loops `(s, t) ↦ u (1 - s, t)` from the constant loop at the centre to `γ`
swept out by a smooth based cap `u` of `γ` run backwards. -/
def freeHomotopy (hu : IsSmoothBasedCap I γ u) :
    HomotopyWith (Path.refl x).toContinuousMap γ.toContinuousMap fun g => g 0 = g 1 where
  toFun q := u (1 - q.1, q.2)
  continuous_toFun := hu.contMDiff.continuous.comp (by fun_prop)
  map_zero_left t := by
    simpa using hu.apply_one t
  map_one_left t := by
    simpa using hu.apply_zero t
  prop' s := by
    simpa using (hu.apply_add_one (1 - s, 0)).symm

@[simp]
theorem freeHomotopy_apply (hu : IsSmoothBasedCap I γ u) (q : unitInterval × unitInterval) :
    hu.freeHomotopy q = u (1 - q.1, q.2) :=
  (rfl)

/-- **The raw cap of a smooth based cap is the cap of the disc it sweeps out.** The trivial cap of
the constant loop lifted along the free homotopy swept out by a smooth based cap `u` run backwards
is the raw cap of `u`. -/
@[simp]
theorem transportAlong_freeHomotopy (hu : IsSmoothBasedCap I γ u) :
    RawCap.transportAlong hu.freeHomotopy (𝟙 _) = hu.homotopyClass := by
  have hseam (s : unitInterval) : hu.freeHomotopy (s, 0) = x := by
    simpa using hu.apply_seam (unitInterval.symm s)
  have hpath : hu.freeHomotopy.loopPath hseam = hu.comp_prodMap_one_sub.toPath :=
    Path.ext <| funext fun s ↦ Path.ext <| funext fun t ↦ by
      simp [IsSmoothBasedHomotopy.toPath_apply]
  rw [RawCap.transportAlong_of_forall_eq _ hseam, hpath, Category.comp_id,
    ← IsSmoothBasedHomotopy.homotopyClass_def,
    IsSmoothBasedHomotopy.homotopyClass_comp_prodMap_one_sub, IsIso.inv_inv]

end IsSmoothBasedCap

section Area

open scoped _root_.Manifold ContDiff

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- **The area of the cap of the image of a smooth disc.** Let `v` be a smooth map from a real
normed space `V` into a compact manifold `M`, let `β` be a smooth `1`-periodic curve in `V` whose
restriction to `[0, 1]` is the loop `βl`, and let `F` be a free homotopy of loops in `M` from a
constant loop to a loop `γ` which is the image under `v` of a free homotopy `G` in `V` from a
constant loop to `βl`. For a closed `C¹` two-form `φ`, the area of the cap obtained by transporting
the trivial cap of the constant loop along `F` is the integral of `φ` over the image under `v` of
the cone `(s, t) ↦ (1 - s) • β t + s • e` over `β` with apex `e`, for every `e`. -/
theorem RawCap.area_transportAlong_id_of_forall_apply_eq {φ : RoughForm I M W 2}
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {v : V → M}
    (hv : ContMDiff 𝓘(ℝ, V) I ∞ v) {β : ℝ → V} (hβ : ContDiff ℝ ∞ β)
    (hβp : Function.Periodic β 1) {b p₀ : V} {βl : Ω V b} (hβl : ∀ t : unitInterval, βl t = β t)
    {x y : M} {γ : Ω M y}
    (G : HomotopyWith (Path.refl p₀).toContinuousMap βl.toContinuousMap fun g => g 0 = g 1)
    (F : HomotopyWith (Path.refl x).toContinuousMap γ.toContinuousMap fun g => g 0 = g 1)
    (hF : ∀ p, F p = v (G p)) (h : ∃ u, IsSmoothBasedCap I γ u) (e : V) :
    RawCap.area φ h (RawCap.transportAlong F (𝟙 _)) =
      rectangleIntegral φ (fun z ↦ v ((1 - z.1) • β z.2 + z.1 • e)) (0, 0) (1, 1) := by
  have hb : β 0 = b := by
    simpa using (hβl 0).symm
  have hγ (t : unitInterval) : γ t = v (β t) := by
    simpa [hβl] using hF (1, t)
  have hy : v b = y := by
    simpa [hb] using (hγ 0).symm
  -- The based cone over `β` from the base point is a smooth based cap of `βl`.
  have hΨc : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ (1 - z.1) • β z.2 + z.1 • β 0 :=
    ((contDiff_const.sub contDiff_fst).smul (hβ.comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const)
  have hΨ : IsSmoothBasedCap 𝓘(ℝ, V) βl fun z ↦ (1 - z.1) • β z.2 + z.1 • β 0 :=
    ⟨hΨc.contMDiff, fun z ↦ by simp [hβp z.2], fun t ↦ by simp [hβl], fun t ↦ by simp [hb],
      fun s ↦ by simp [← add_smul, hb]⟩
  have hvΨ : IsSmoothBasedCap I γ fun z ↦ v ((1 - z.1) • β z.2 + z.1 • β 0) :=
    ⟨hv.comp hΨ.contMDiff, fun z ↦ congrArg v (hΨ.apply_add_one z), fun t ↦ by simp [hγ],
      fun t ↦ by simp [hb, hy], fun s ↦ by simp [← add_smul, hb, hy]⟩
  -- The loops of `V` are contractible, so the constant loop at `b` has a single raw cap.
  have : Subsingleton (RawCap (Path.refl b)) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient _ _))
  rw [RawCap.transportAlong_id_eq_mk_of_forall_apply_eq ⟨v, hv.continuous⟩ G F hF hvΨ.toPath
    hΨ.toPath fun s t ↦ by simp, ← IsSmoothBasedHomotopy.homotopyClass_def,
    RawCap.area_homotopyClass hφ hdφ hvΨ]
  -- Moving the apex of the cone from the base point `β 0` to `e` does not change the integral.
  have hc : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ ↦
      (1 - q.1.1) • β q.1.2 + q.1.1 • ((1 - q.2) • e + q.2 • β 0) :=
    ((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).smul
      (hβ.comp (contDiff_snd.comp contDiff_fst))).add ((contDiff_fst.comp contDiff_fst).smul
        (((contDiff_const.sub contDiff_snd).smul contDiff_const).add
          (contDiff_snd.smul contDiff_const)))
  have := rectangleIntegral_eq_of_homotopy hφ hdφ ((hv.comp hc.contMDiff).of_le (by simp))
    (a := (0, 0)) (b := (1, 1)) (Or.inl fun t _ c _ ↦ by simp) (Or.inr fun t _ c _ ↦ by simp)
    fun s _ c _ ↦ by simp [hβp.eq]
  simpa using this

/-- **The area of the cap of the end disc of a PSS plane.** Let `u` be a smooth map of the plane
into a compact manifold `M`, and let `F` be a free homotopy of loops in `M` from a constant loop to
a loop `γ` which is the image under `u` of a free homotopy `G` in the plane from a constant loop to
the circle `ε s = R` of the end of a PSS plane `pl`, run through by its end disc. For a closed `C¹`
two-form `φ`, the area of the cap obtained by transporting the trivial cap of the constant loop
along `F` is `-ε ∫_{D_R} u^* φ`: minus the sign of the end times the integral of `u^* φ` over the
disc `‖w‖ ≤ exp (2πR)`. -/
theorem RawCap.area_transportAlong_id_of_forall_apply_eq_endDisc (pl : PSSPlane) (R : ℝ)
    {φ : RoughForm I M W 2} (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) {b p₀ : ℝ × ℝ} {βl : Ω (ℝ × ℝ) b}
    (hβl : ∀ t : unitInterval, βl t = pl.endDisc R (1, t)) {x y : M} {γ : Ω M y}
    (G : HomotopyWith (Path.refl p₀).toContinuousMap βl.toContinuousMap fun g => g 0 = g 1)
    (F : HomotopyWith (Path.refl x).toContinuousMap γ.toContinuousMap fun g => g 0 = g 1)
    (hF : ∀ q, F q = u (G q)) (h : ∃ u, IsSmoothBasedCap I γ u) :
    RawCap.area φ h (RawCap.transportAlong F (𝟙 _)) =
      -(pl.endSign • ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          Metric.closedBall 0 (Real.exp (2 * Real.pi * R)),
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) := by
  have hβ : ContDiff ℝ ∞ fun t : ℝ ↦ pl.endDisc R (1, t) :=
    pl.contDiff_endDisc R |>.comp (contDiff_const.prodMk contDiff_id)
  rw [RawCap.area_transportAlong_id_of_forall_apply_eq hφ hdφ hu hβ
    (fun t ↦ pl.endDisc_mk_add_one R 1 t) hβl G F hF h 0]
  -- The cone over the boundary circle with apex `0` is the end disc run from its boundary.
  have hcone : (fun z : ℝ × ℝ ↦ u ((1 - z.1) • pl.endDisc R (1, z.2) + z.1 • (0 : ℝ × ℝ))) =
      (u ∘ pl.endDisc R) ∘ Prod.map (fun s ↦ 1 - s) id := by
    funext z
    simp only [smul_zero, add_zero, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq,
      PSSPlane.endDisc_def, Complex.ofReal_one, one_mul, ← map_smul, Complex.real_smul]
  rw [hcone, rectangleIntegral_comp_prodMap_one_sub (hφ.of_le (by simp))
    (hu.comp (pl.contDiff_endDisc R).contMDiff |>.of_le (by simp)),
    rectangleIntegral_comp_endDisc (hφ.of_le (by simp)) isOpen_univ
      (hu.of_le (by simp)).contMDiffOn R (Set.subset_univ _)]

end Area

namespace SphericalCapClass

open scoped _root_.Manifold

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **The area of the cap class of the image of a smooth disc.** Under the hypotheses of
`TauCeti.Floer.RawCap.area_transportAlong_id_of_forall_apply_eq`, the area of the cap class of the
disc swept out by `F` is the integral of `σ` over the image under `v` of the cone
`(s, t) ↦ (1 - s) • β t + s • e` over `β` with apex `e`, for every `e`. -/
theorem area_ofDisc_of_forall_apply_eq {v : V → M}
    (hv : ContMDiff 𝓘(ℝ, V) I ((⊤ : ℕ∞) : WithTop ℕ∞) v) {β : ℝ → V}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβp : Function.Periodic β 1) {b p₀ : V}
    {βl : Ω V b} (hβl : ∀ t : unitInterval, βl t = β t) {x y : M} {γ : Ω M y}
    (G : HomotopyWith (Path.refl p₀).toContinuousMap βl.toContinuousMap fun g => g 0 = g 1)
    (F : HomotopyWith (Path.refl x).toContinuousMap γ.toContinuousMap fun g => g 0 = g 1)
    (hF : ∀ p, F p = v (G p))
    (hω : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h : ∃ u, IsSmoothBasedCap I γ u) (e : V) :
    area hσ hdσ hω h (ofDisc ω c F) =
      rectangleIntegral σ (fun z ↦ v ((1 - z.1) • β z.2 + z.1 • e)) (0, 0) (1, 1) := by
  rw [ofDisc_def, transportAlong_mk, area_mk,
    RawCap.area_transportAlong_id_of_forall_apply_eq hσ hdσ hv hβ hβp hβl G F hF h e]

/-- **The area of the cap class of the end disc of a PSS plane.** Under the hypotheses of
`TauCeti.Floer.RawCap.area_transportAlong_id_of_forall_apply_eq_endDisc`, the area of the cap
class of the disc swept out by `F` is `-ε ∫_{D_R} u^* σ`. -/
theorem area_ofDisc_of_forall_apply_eq_endDisc (pl : PSSPlane) (R : ℝ) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u) {b p₀ : ℝ × ℝ}
    {βl : Ω (ℝ × ℝ) b} (hβl : ∀ t : unitInterval, βl t = pl.endDisc R (1, t)) {x y : M}
    {γ : Ω M y}
    (G : HomotopyWith (Path.refl p₀).toContinuousMap βl.toContinuousMap fun g => g 0 = g 1)
    (F : HomotopyWith (Path.refl x).toContinuousMap γ.toContinuousMap fun g => g 0 = g 1)
    (hF : ∀ q, F q = u (G q))
    (hω : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h : ∃ u, IsSmoothBasedCap I γ u) :
    area hσ hdσ hω h (ofDisc ω c F) =
      -(pl.endSign * ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          Metric.closedBall 0 (Real.exp (2 * Real.pi * R)),
        σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) := by
  rw [ofDisc_def, transportAlong_mk, area_mk,
    RawCap.area_transportAlong_id_of_forall_apply_eq_endDisc pl R hσ hdσ hu hβl G F hF h,
    smul_eq_mul]

end SphericalCapClass

end TauCeti.Floer
