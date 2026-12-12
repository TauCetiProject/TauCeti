/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Jet.Higher
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetric
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Affine fibers of jet truncation in bundle coordinates

Fix the order-`r` jet of a local section in a bundle chart. Its lifts to order `r + 1`
form a torsor for the symmetric continuous multilinear maps of arity `r + 1`.
The top derivative identifies this fiber with its model space in the chosen coordinates.

A smooth change of base and fiber variables acts affinely on these lifts. Its linear part
pulls back each argument by the base derivative and applies the vertical derivative of the
fiber map to the result. Thus differences have a tensorial transformation law even when the
coordinate of an individual lift has an inhomogeneous transformation law.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*, §12.
-/

public section

noncomputable section

open scoped ContDiff
open ContinuousMultilinearMap (symmetric)

namespace TauCeti.JetAt

variable {𝕜 E E' F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {r : ℕ} {x : E}

/-- The lifts of a prescribed jet through the one-step truncation. -/
abbrev TruncationFiber (j : JetAt 𝕜 F r x) :=
  {p : JetAt 𝕜 F (r + 1) x // truncate (Nat.le_succ r) p = j}

namespace TruncationFiber

variable {j : JetAt 𝕜 F r x}

/-- All lower coordinates of a lift are prescribed by its truncation. -/
@[simp]
theorem coordinates_castSucc (p : TruncationFiber j) (i : Fin (r + 1)) :
    coordinates p.val i.castSucc = coordinates j i := by
  exact (coordinates_truncate _ p.val i).symm.trans
    (congrArg (fun k ↦ coordinates k i) p.property)

@[simp]
theorem value_val (p : TruncationFiber j) : value p.val = value j := by
  simpa only [value_truncate] using congrArg value p.property

/-- Two lifts of the same jet agree if their top derivatives agree. -/
@[ext]
theorem ext {p q : TruncationFiber j}
    (h : coordinates p.val (Fin.last (r + 1)) = coordinates q.val (Fin.last (r + 1))) :
    p = q := by
  apply Subtype.ext
  apply JetAt.ext
  intro i
  induction i using Fin.lastCases with
  | last => exact h
  | cast i => rw [coordinates_castSucc, coordinates_castSucc]

section

variable [IsRCLikeNormedField 𝕜]

/-- In a fixed bundle chart a lift is uniquely specified by its symmetric top derivative. -/
def topEquiv (j : JetAt 𝕜 F r x) : TruncationFiber j ≃ symmetric 𝕜 E F (Fin (r + 1)) where
  toFun p := ⟨coordinates p.val (Fin.last (r + 1)),
    ContinuousMultilinearMap.mem_symmetric.2 (coordinates_comp_perm p.val (Fin.last (r + 1)))⟩
  invFun A :=
    let B : symmetricJets 𝕜 E F (r + 1) := ⟨jetSnoc (coordinates j) A.val,
      mem_symmetricJets.2 (jetSnoc_comp_perm (coordinates_comp_perm j)
        (ContinuousMultilinearMap.mem_symmetric.1 A.property))⟩
    ⟨(coordinatesEquiv _ x).symm B, JetAt.ext fun i ↦ by
      rw [coordinates_truncate, coordinates_coordinatesEquiv_symm]
      exact jetSnoc_castSucc _ _ i⟩
  left_inv p := by
    apply TruncationFiber.ext
    dsimp only
    rw [coordinates_coordinatesEquiv_symm]
    exact jetSnoc_last _ _
  right_inv A := by
    apply Subtype.ext
    dsimp only
    rw [coordinates_coordinatesEquiv_symm]
    exact jetSnoc_last _ _

@[simp]
theorem coe_topEquiv (p : TruncationFiber j) :
    (topEquiv j p).val = coordinates p.val (Fin.last (r + 1)) := (rfl)

/-- Prescribing a top derivative appends it to the coordinates of the lower jet. -/
@[simp]
theorem coordinates_topEquiv_symm (A : symmetric 𝕜 E F (Fin (r + 1))) :
    coordinates (((topEquiv j).symm A).val) = jetSnoc (coordinates j) A.val :=
  coordinates_coordinatesEquiv_symm _

/-- Translation changes only the top derivative, and subtraction recovers its increment. -/
instance : AddTorsor (symmetric 𝕜 E F (Fin (r + 1))) (TruncationFiber j) :=
  let e := topEquiv j
  letI : Nonempty (TruncationFiber j) := ⟨e.symm 0⟩
  letI : VAdd (symmetric 𝕜 E F (Fin (r + 1))) (TruncationFiber j) :=
    ⟨fun A p ↦ e.symm (A + e p)⟩
  letI : VSub (symmetric 𝕜 E F (Fin (r + 1))) (TruncationFiber j) :=
    ⟨fun p q ↦ e p - e q⟩
  e.injective.addTorsor e (fun A p ↦ e.apply_symm_apply (A + e p)) (fun _ _ ↦ rfl)

@[simp]
theorem topEquiv_vadd (A : symmetric 𝕜 E F (Fin (r + 1))) (p : TruncationFiber j) :
    topEquiv j (A +ᵥ p) = A + topEquiv j p :=
  (topEquiv j).apply_symm_apply _

/-- Translation preserves the lower coordinates and adds the prescribed top derivative. -/
@[simp]
theorem coordinates_vadd (A : symmetric 𝕜 E F (Fin (r + 1))) (p : TruncationFiber j) :
    coordinates (A +ᵥ p).val =
      jetSnoc (coordinates j)
        (HAdd.hAdd (β := E [×(r + 1)]→L[𝕜] F) A.val (coordinates p.val (Fin.last (r + 1)))) := by
  rw [← (topEquiv j).symm_apply_apply (A +ᵥ p), coordinates_topEquiv_symm, topEquiv_vadd,
    Submodule.coe_add, coe_topEquiv]

/-- The difference of the top derivatives is the displacement between lifts. -/
@[simp]
theorem topEquiv_vsub (p q : TruncationFiber j) :
    topEquiv j p - topEquiv j q = p -ᵥ q := (rfl)

@[simp]
theorem coe_vsub (p q : TruncationFiber j) :
    (p -ᵥ q : symmetric 𝕜 E F (Fin (r + 1))).val =
      coordinates p.val (Fin.last (r + 1)) - coordinates q.val (Fin.last (r + 1)) := (rfl)

end

variable {y : E'} (h : E' → E) (g : E' × F → G) (j₀ : JetAt 𝕜 F r (h y))

/-- Pull back each base slot by the base derivative and apply the vertical derivative
at the field value of the lower jet. -/
def mapLinear : symmetric 𝕜 E F (Fin (r + 1)) →ₗ[𝕜] symmetric 𝕜 E' G (Fin (r + 1)) :=
  let b := (fderiv 𝕜 g (y, value j₀)).comp (ContinuousLinearMap.inr 𝕜 E' F)
  let L := (ContinuousLinearMap.compContinuousMultilinearMapL 𝕜
    (fun _ : Fin (r + 1) ↦ E') F G b).comp
      (ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ fderiv 𝕜 h y)
  L.toLinearMap.restrict (p := symmetric 𝕜 E F (Fin (r + 1)))
    (q := symmetric 𝕜 E' G (Fin (r + 1))) (fun _ hA ↦
      ContinuousMultilinearMap.mem_symmetric.2 fun v σ ↦
        congrArg b (ContinuousMultilinearMap.mem_symmetric.1 hA (fderiv 𝕜 h y ∘ v) σ))

@[simp]
theorem mapLinear_apply (A : symmetric 𝕜 E F (Fin (r + 1))) :
    (mapLinear h g j₀ A).val =
      ((fderiv 𝕜 g (y, value j₀)).comp
        (ContinuousLinearMap.inr 𝕜 E' F)).compContinuousMultilinearMap
        (A.val.compContinuousLinearMap fun _ ↦ fderiv 𝕜 h y) := by
  simp [mapLinear]

/-- The identity coordinate change fixes all top-order increments. -/
@[simp]
theorem mapLinear_id (j : JetAt 𝕜 F r x) : mapLinear id Prod.snd j = LinearMap.id := by
  ext A v
  simp [fderiv_snd]

variable {E'' H : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The linear parts compose at the intermediate jet's field value. -/
theorem mapLinear_comp {z : E''} (h : E' → E) (k : E'' → E') (g : E' × F → G) (l : E'' × G → H)
    (j : JetAt 𝕜 F r (h (k z))) (hh : DifferentiableAt 𝕜 h (k z)) (hk : DifferentiableAt 𝕜 k z)
    (hg : DifferentiableAt 𝕜 g (k z, value j)) (hl : DifferentiableAt 𝕜 l (z, g (k z, value j))) :
    (mapLinear k l (map h g j)).comp (mapLinear h g j) =
      mapLinear (h ∘ k) (fun p : E'' × F ↦ l (p.1, g (k p.1, p.2))) j := by
  have hkg := hg.hasFDerivAt.comp (f := fun p : E'' × F ↦ (k p.1, p.2)) (z, value j)
    ((hk.hasFDerivAt.comp (f := Prod.fst) (z, value j) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have hd := (hl.hasFDerivAt.comp (f := fun p : E'' × F ↦ (p.1, g (k p.1, p.2)))
    (z, value j) (hasFDerivAt_fst.prodMk hkg)).fderiv
  dsimp only [Function.comp_def] at hd
  ext A v
  simp [hd, fderiv_comp z hh hk]

/-- Smoothness at the common field value suffices to transform the coordinates of any lift. -/
theorem coordinates_map_val (hh : ContDiffAt 𝕜 ∞ h y) (hg : ContDiffAt 𝕜 ∞ g (y, value j₀))
    (p : TruncationFiber j₀) :
    coordinates (map h g p.val) = jetCoordChange (r + 1) h g y (coordinates p.val) :=
  coordinates_map h g p.val hh (by rw [value_val]; exact hg)

variable [IsRCLikeNormedField 𝕜]

/-- A smooth base and fiber change induces an affine map between fibers of truncation.
Its linear part acts on the symmetric top derivative by the base and vertical derivatives. -/
def mapAffine (hh : ContDiffAt 𝕜 ∞ h y) (hg : ContDiffAt 𝕜 ∞ g (y, value j₀)) :
    TruncationFiber j₀ →ᵃ[𝕜] TruncationFiber (map h g j₀) where
  toFun p := ⟨map h g p.val, by rw [truncate_map, p.property]⟩
  linear := mapLinear h g j₀
  map_vadd' p A := by
    let q := A +ᵥ p
    have htr : jetTruncate (Nat.le_succ r) (coordinates q.val) =
        jetTruncate (Nat.le_succ r) (coordinates p.val) := by
      funext i
      simp only [jetTruncate_apply]
      exact (coordinates_castSucc q i).trans (coordinates_castSucc p i).symm
    have hA := (coe_vsub q p).symm.trans (congrArg Subtype.val (vadd_vsub A p))
    apply (eq_vadd_iff_vsub_eq _ _ _).mpr
    apply Subtype.ext
    rw [coe_vsub, mapLinear_apply]
    simp only [coordinates_map_val h g j₀ hh hg]
    rw [← hA, ← value_val q, ← coordinates_zero_apply q.val 0]
    exact jetCoordChange_last_sub h g y htr

variable (hh : ContDiffAt 𝕜 ∞ h y) (hg : ContDiffAt 𝕜 ∞ g (y, value j₀))

@[simp]
theorem mapAffine_apply_val (p : TruncationFiber j₀) :
    (mapAffine h g j₀ hh hg p).val = map h g p.val := (rfl)

/-- The linear part of the affine change of coordinates on lifts. -/
@[simp]
theorem mapAffine_linear : (mapAffine h g j₀ hh hg).linear = mapLinear h g j₀ := (rfl)

private theorem cast_affineMap_eq {a b : JetAt 𝕜 G r y} (e : a = b)
    {f : TruncationFiber j →ᵃ[𝕜] TruncationFiber a}
    {g : TruncationFiber j →ᵃ[𝕜] TruncationFiber b}
    (h : ∀ p, (f p).val = (g p).val) :
    cast (congrArg (fun t ↦ TruncationFiber j →ᵃ[𝕜] TruncationFiber t) e) f = g := by
  subst b
  exact AffineMap.ext fun p ↦ Subtype.ext (h p)

/-- After identifying the target fiber via `map_id`, the identity change induces the
identity affine map on lifts. -/
@[simp]
theorem mapAffine_id (j : JetAt 𝕜 F r x) :
    cast (congrArg (fun t ↦ TruncationFiber j →ᵃ[𝕜] TruncationFiber t) (map_id j))
      (mapAffine id Prod.snd j contDiffAt_id contDiffAt_snd) =
        AffineMap.id 𝕜 (TruncationFiber j) := by
  refine cast_affineMap_eq (map_id j) fun p ↦ ?_
  simp

/-- The affine maps of successive changes compose after identifying their target fibers
via the composition law on lower jets. -/
theorem mapAffine_comp {z : E''} (h : E' → E) (k : E'' → E') (g : E' × F → G) (l : E'' × G → H)
    (j : JetAt 𝕜 F r (h (k z))) (hh : ContDiffAt 𝕜 ∞ h (k z)) (hk : ContDiffAt 𝕜 ∞ k z)
    (hg : ContDiffAt 𝕜 ∞ g (k z, value j)) (hl : ContDiffAt 𝕜 ∞ l (z, g (k z, value j))) :
    cast (congrArg (fun t ↦ TruncationFiber j →ᵃ[𝕜] TruncationFiber t)
      (map_comp h k g l j hh hk hg hl))
      ((mapAffine k l (map h g j) hk (by rw [value_map]; exact hl)).comp (mapAffine h g j hh hg)) =
        mapAffine (h ∘ k) (fun q : E'' × F ↦ l (q.1, g (k q.1, q.2))) j (hh.comp z hk)
          (hk.fiberComp hg hl) := by
  refine cast_affineMap_eq (map_comp h k g l j hh hk hg hl) fun p ↦ ?_
  simp only [AffineMap.comp_apply, mapAffine_apply_val]
  exact map_comp h k g l p.val hh hk (by rw [value_val]; exact hg) (by rw [value_val]; exact hl)

/-- A coordinate change with invertible base and vertical derivatives maps lifts bijectively. -/
theorem mapAffine_bijective (a : F ≃L[𝕜] G) (c : E' ≃L[𝕜] E)
    (ha : (fderiv 𝕜 g (y, value j₀)).comp (ContinuousLinearMap.inr 𝕜 E' F) =
      a.toContinuousLinearMap)
    (hc : fderiv 𝕜 h y = c.toContinuousLinearMap) :
    Function.Bijective (mapAffine h g j₀ hh hg) := by
  let e := (topEquiv j₀).trans
    (Equiv.subtypeEquivRight fun _ ↦ ContinuousMultilinearMap.mem_symmetric)
  let d := (topEquiv (map h g j₀)).trans
    (Equiv.subtypeEquivRight fun _ ↦ ContinuousMultilinearMap.mem_symmetric)
  have hcoords := coordinates_map_val h g j₀ hh hg
  rw [← coordinates_zero_apply j₀ 0] at hg ha
  have H := jetCoordChange_last_symmetric_bijective (g := g) (j₀ := coordinates j₀)
    (by simp) hh hg (coordinates_comp_perm j₀) a c ha hc
  apply (Equiv.comp_bijective _ d).mp
  apply (Equiv.bijective_comp e.symm _).mp
  refine (congrArg Function.Bijective ?_).mpr H
  funext A
  apply Subtype.ext
  simp only [Function.comp_apply, d, e, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.subtypeEquivRight_apply, Equiv.subtypeEquivRight_symm_apply, coe_topEquiv,
    mapAffine_apply_val, hcoords, coordinates_topEquiv_symm]

end TruncationFiber

end TauCeti.JetAt
