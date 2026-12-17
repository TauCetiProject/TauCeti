/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Symplectic.Manifold.Volume
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# The local Duistermaat–Heckman formula for a free torus action

Let a commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly on a manifold
`M` with a two-form `σ`, preserving it, with moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`). Let `F` be a vector space, the model of a slice
transverse to the orbits inside the levels of `μ`, and let `s : 𝔤* × F → M` be a *family of
sections* of `μ` over an open set `U ⊆ 𝔤* × F`: a map, smooth on `U`, with `μ (s (c, y)) = c`.
Its angle map, the **angle–slice map**

`Φ_s(X, c, y) = exp X • s (c, y)`, for `(X, (c, y)) ∈ 𝔤 × U`

(`TauCeti.torusAngleMap` with parameter space `𝔤* × F`), sweeps every slice `y ↦ s (c, y)` of
the level `μ⁻¹(c)` around by the group. When the action is free near the image, these are the
coordinates in which the Duistermaat–Heckman measure `μ_* |σᴺ / N!|` is computed: angles along the
orbits, the moment value `c`, and a slice of the reduced space `μ⁻¹(c) / G`.

**The pairing with the orbits.** Since the orbits are isotropic and `μ ∘ Φ_s` is the projection to
`c`, an orbit direction pairs with every vector by its action component:

`σ(Y_M, dΦ_s(Z, b, w)) = b Y`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.eval₂_fundamentalVectorField_mfderiv_torusAngleMap`),
and `dΦ_s(Y, 0, 0) = Y_M` (`TauCeti.mfderiv_torusAngleMap_inl`). So in these coordinates `σ` is
`∑ᵢ dXᵢ ∧ dcᵢ + β` for a two-form `β` with no `dXᵢ` component.

**The volume form.** Let `Rᵢ ∈ 𝔤` and `Dⱼ ∈ 𝔤*` be dual bases, `Dⱼ Rᵢ = δᵢⱼ`, of dimension `m`,
and `t` a family of `n` pairs of vectors of `F`. On the frame consisting of the pairs
`(Rᵢ, 0, 0), (0, Dᵢ, 0)` followed by the pairs `(0, 0, t)` (`TauCeti.torusSliceFrame`), the
pullback of the symplectic volume form `σ ^ (n + m) / (n + m)!` is the value on `t` of the volume
form `σ ^ n / n!` pulled back along the slice `y ↦ s (c, y)`:

`(Φ_s^* (σ ^ (n + m) / (n + m)!))(R, D, t) = (s(c, ·)^* (σ ^ n / n!))(t)`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.volumeForm_mfderiv_torusSliceFrame`). Only the pairs
`dXᵢ ∧ dcᵢ` and the slice part of `β` contribute to the top power
(`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv`), and `G`
preserves `σ`. The pullback along the slice is the reduced symplectic form of `μ⁻¹(c) / G` read in
the slice, since the reduced form pulls back to the restriction of `σ` to the level.

**The measure.** For bases `R` of `𝔤`, `D` of `𝔤*` and `t` of `F`, the frame is a basis of
`𝔤 × 𝔤* × F` (`TauCeti.torusSliceBasis`). On an open set `W` of coordinates on which `Φ_s` is
injective, the Liouville measure of `Φ_s(W)` is the image of the Haar measure of this basis
weighted by the absolute value of the slice density (`TauCeti.SmoothTwoForm.sliceDensity`)
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_withDensity_restrict_torusAngleMap`), and the
Duistermaat–Heckman measure of the part of `M` covered by `Φ_s(W)` is its image under
`(X, c, y) ↦ c`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_restrict_liouvilleMeasure_image_torusAngleMap`).
This is the local computation behind the Duistermaat–Heckman theorem for a free action. Since
the density does not depend on the angles, integrating out a box of angles of volume `v`, a
Fubini step not carried out here, leaves the density `v` times the reduced symplectic volume of
the slice. For
`F = 0` and `n = 0` the slice is a point, and the frame is the standard frame of the angle
coordinates of a symplectic toric manifold, on which the volume form takes the value `1`.

## Main definitions

* `TauCeti.torusSliceFrame R D t`: the frame of `𝔤 × 𝔤* × F` made of the pairs
  `(Rᵢ, 0, 0), (0, Dᵢ, 0)` followed by the pairs `(0, 0, t)`.
* `TauCeti.torusSliceBasis m n R D t`: this frame as a basis, for bases `R`, `D` and `t`.
* `TauCeti.SmoothTwoForm.sliceDensity σ s t`: the volume density of the slices of a family of
  sections.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.volumeForm_mfderiv_torusSliceFrame`: the symplectic
  volume form in angle–slice coordinates is the volume form of the slice.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_withDensity_restrict_torusAngleMap`: the
  Liouville measure in angle–slice coordinates.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_restrict_liouvilleMeasure_image_torusAngleMap`:
  the Duistermaat–Heckman measure in angle–slice coordinates.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Progress in Mathematics 122, Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The angle–slice frame -/

variable {m n : ℕ}

/-- The **angle–slice frame** of `𝔤 × 𝔤* × F`, a family of `n + m` pairs of vectors: for `i < m`
the pair `(Rᵢ, 0, 0), (0, Dᵢ, 0)` of an angle and an action direction, and for `i = m + j` the
pair `(0, 0, t (j, 0)), (0, 0, t (j, 1))` of slice directions. -/
def torusSliceFrame (R : Fin m → E) (D : Fin m → StrongDual ℝ E) (t : Fin n × Fin 2 → F)
    (p : Fin (n + m) × Fin 2) : E × (StrongDual ℝ E × F) :=
  if hp : (p.1 : ℕ) < m then
    if p.2 = 0 then (R ⟨p.1, hp⟩, 0) else (0, (D ⟨p.1, hp⟩, 0))
  else (0, (0, t (⟨p.1 - m, by have := p.1.isLt; omega⟩, p.2)))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- The angle vectors of the angle–slice frame. -/
theorem torusSliceFrame_zero (R : Fin m → E) (D : Fin m → StrongDual ℝ E)
    (t : Fin n × Fin 2 → F) {i : Fin (n + m)} (hi : (i : ℕ) < m) :
    torusSliceFrame R D t (i, 0) = (R ⟨i, hi⟩, 0) := by
  simp [torusSliceFrame, hi]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- The action vectors of the angle–slice frame. -/
theorem torusSliceFrame_one (R : Fin m → E) (D : Fin m → StrongDual ℝ E)
    (t : Fin n × Fin 2 → F) {i : Fin (n + m)} (hi : (i : ℕ) < m) :
    torusSliceFrame R D t (i, 1) = (0, (D ⟨i, hi⟩, 0)) := by
  simp [torusSliceFrame, hi]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- The slice vectors of the angle–slice frame. -/
@[simp]
theorem torusSliceFrame_add (R : Fin m → E) (D : Fin m → StrongDual ℝ E)
    (t : Fin n × Fin 2 → F) (j : Fin n) (k : Fin 2) :
    torusSliceFrame R D t (⟨m + j, by omega⟩, k) = (0, (0, t (j, k))) := by
  simp [torusSliceFrame]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- The action component of a vector of the angle–slice frame: `Dᵢ` on the action vectors and `0`
on the angle and slice vectors. -/
theorem torusSliceFrame_snd_fst (R : Fin m → E) (D : Fin m → StrongDual ℝ E)
    (t : Fin n × Fin 2 → F) (j : Fin (n + m)) (k : Fin 2) :
    (torusSliceFrame R D t (j, k)).2.1 =
      if hj : (j : ℕ) < m then (if k = 0 then 0 else D ⟨j, hj⟩) else 0 := by
  unfold torusSliceFrame
  split_ifs <;> rfl

/-- The index equivalence of the angle–slice frame: the pair `i < m` corresponds to the `i`-th
vectors of the bases of `𝔤` and `𝔤*`, and the pair `m + j` to the pair `j` of the slice basis. -/
def torusSliceFrameEquiv (m n : ℕ) :
    Fin (n + m) × Fin 2 ≃ Fin m ⊕ (Fin m ⊕ (Fin n × Fin 2)) where
  toFun p := if hp : (p.1 : ℕ) < m then
      (if p.2 = 0 then .inl ⟨p.1, hp⟩ else .inr (.inl ⟨p.1, hp⟩))
    else .inr (.inr (⟨p.1 - m, by have := p.1.isLt; omega⟩, p.2))
  invFun
    | .inl i => (⟨i, by omega⟩, 0)
    | .inr (.inl i) => (⟨i, by omega⟩, 1)
    | .inr (.inr (j, k)) => (⟨m + j, by omega⟩, k)
  left_inv := by
    rintro ⟨i, k⟩
    by_cases hi : (i : ℕ) < m
    · fin_cases k <;> simp [hi]
    · simp only [hi, dite_false]
      exact Prod.ext (Fin.ext (by simp; omega)) rfl
  right_inv := by
    rintro (i | i | ⟨j, k⟩) <;> simp

/-- The index equivalence of the angle–slice frame sends an angle index `(i, 0)`, `i < m`, to the
`i`-th vector of the basis of `𝔤`. -/
theorem torusSliceFrameEquiv_apply_zero {i : Fin (n + m)} (hi : (i : ℕ) < m) :
    torusSliceFrameEquiv m n (i, 0) = .inl ⟨i, hi⟩ := by
  simp [torusSliceFrameEquiv, hi]

/-- The index equivalence of the angle–slice frame sends an action index `(i, 1)`, `i < m`, to
the `i`-th vector of the basis of `𝔤*`. -/
theorem torusSliceFrameEquiv_apply_one {i : Fin (n + m)} (hi : (i : ℕ) < m) :
    torusSliceFrameEquiv m n (i, 1) = .inr (.inl ⟨i, hi⟩) := by
  simp [torusSliceFrameEquiv, hi]

/-- The index equivalence of the angle–slice frame sends a slice index `(m + j, k)` to the pair
`(j, k)` of the slice basis. -/
@[simp]
theorem torusSliceFrameEquiv_apply_add (j : Fin n) (k : Fin 2) :
    torusSliceFrameEquiv m n (⟨m + j, by omega⟩, k) = .inr (.inr (j, k)) := by
  simp [torusSliceFrameEquiv]

/-- The inverse index equivalence of the angle–slice frame on the basis of `𝔤`. -/
@[simp]
theorem torusSliceFrameEquiv_symm_apply_inl (i : Fin m) :
    (torusSliceFrameEquiv m n).symm (.inl i) = (⟨i, by omega⟩, 0) := (rfl)

/-- The inverse index equivalence of the angle–slice frame on the basis of `𝔤*`. -/
@[simp]
theorem torusSliceFrameEquiv_symm_apply_inr_inl (i : Fin m) :
    (torusSliceFrameEquiv m n).symm (.inr (.inl i)) = (⟨i, by omega⟩, 1) := (rfl)

/-- The inverse index equivalence of the angle–slice frame on the slice basis. -/
@[simp]
theorem torusSliceFrameEquiv_symm_apply_inr_inr (j : Fin n) (k : Fin 2) :
    (torusSliceFrameEquiv m n).symm (.inr (.inr (j, k))) = (⟨m + j, by omega⟩, k) := (rfl)

omit [FiniteDimensional ℝ E] in
/-- The angle–slice frame is the product of the three bases, reindexed by
`TauCeti.torusSliceFrameEquiv`. -/
theorem torusSliceFrame_eq (R : Basis (Fin m) ℝ E) (D : Basis (Fin m) ℝ (StrongDual ℝ E))
    (t : Basis (Fin n × Fin 2) ℝ F) (p : Fin (n + m) × Fin 2) :
    torusSliceFrame R D t p = R.prod (D.prod t) (torusSliceFrameEquiv m n p) := by
  -- Write `p` as the inverse image of an index of the product basis.
  obtain ⟨q, rfl⟩ := (torusSliceFrameEquiv m n).symm.surjective p
  rw [Equiv.apply_symm_apply]
  rcases q with i | i | ⟨j, k⟩
  · simp [torusSliceFrame_zero]
  · simp [torusSliceFrame_one]
  · simp

variable (m n) in
/-- The **angle–slice basis** of `𝔤 × 𝔤* × F` built from bases `R` of `𝔤`, `D` of `𝔤*` and `t` of
`F`: the angle–slice frame `TauCeti.torusSliceFrame R D t`, listed in the interleaved order of
`finProdFinEquiv`. -/
def torusSliceBasis (R : Basis (Fin m) ℝ E) (D : Basis (Fin m) ℝ (StrongDual ℝ E))
    (t : Basis (Fin n × Fin 2) ℝ F) : Basis (Fin (2 * (n + m))) ℝ (E × (StrongDual ℝ E × F)) :=
  ((R.prod (D.prod t)).reindex (torusSliceFrameEquiv m n).symm).reindex
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm (n + m) 2)))

omit [FiniteDimensional ℝ E] in
/-- The vectors of the angle–slice basis are those of the angle–slice frame. -/
@[simp]
theorem torusSliceBasis_apply (R : Basis (Fin m) ℝ E) (D : Basis (Fin m) ℝ (StrongDual ℝ E))
    (t : Basis (Fin n × Fin 2) ℝ F) (r : Fin (2 * (n + m))) :
    torusSliceBasis m n R D t r =
      torusSliceFrame R D t (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r)) := by
  simp [torusSliceBasis, torusSliceFrame_eq]

/-! ### The slice density -/

namespace SmoothTwoForm

variable (σ : SmoothTwoForm I' M) (s : StrongDual ℝ E × F → M) {n : ℕ} (t : Fin n × Fin 2 → F)

/-- The **slice density** of a family `s : 𝔤* × F → M` at `(X, (c, y))`: the value on the `n`
pairs of vectors `t` of the volume form `σ ^ n / n!` pulled back along the slice `y ↦ s (c, y)`.
For a family of sections of a moment map whose slices are transverse to the orbits in the levels,
this is the density of the reduced symplectic volume at level `c`, read through the slice. It does
not depend on `X`. -/
def sliceDensity (p : E × (StrongDual ℝ E × F)) : ℝ :=
  TauCeti.mpullback 𝓘(ℝ, F) I' (fun y' ↦ s (p.2.1, y')) (σ.volumeForm n).val p.2.2
    (fun r ↦ t (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The slice density at `(X, (c, y))` is the volume form `σ ^ n / n!` at `s (c, y)` on the
images of `t` under the differential of the slice `y ↦ s (c, y)`. -/
theorem sliceDensity_apply (X : E) (c : StrongDual ℝ E) (y : F) :
    σ.sliceDensity s t (X, (c, y)) =
      (σ.volumeForm n).val (s (c, y)) (fun r ↦ mfderiv 𝓘(ℝ, F) I' (fun y' ↦ s (c, y')) y
        (t (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) :=
  TauCeti.mpullback_apply _ _ y _

end SmoothTwoForm

/-! ### The symplectic form in angle–slice coordinates -/

namespace SmoothTwoForm.HamiltonianTorusData

variable {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {s : StrongDual ℝ E × F → M} {U : Set (StrongDual ℝ E × F)}

/-- **The symplectic volume form in angle–slice coordinates.** Let `s` be a family of sections of
the moment map over an open set `U`, let `Rᵢ ∈ 𝔤` and `Dⱼ ∈ 𝔤*` be dual, `Dⱼ Rᵢ = δᵢⱼ`, and let
`t` be `n` pairs of vectors of `F`. At `(X, (c, y))` with `(c, y) ∈ U`, the volume form
`σ ^ (n + m) / (n + m)!` takes on the image of the angle–slice frame the value on `t` of the
volume form `σ ^ n / n!` pulled back along the slice `y ↦ s (c, y)`, the slice density. -/
theorem volumeForm_mfderiv_torusSliceFrame (h : σ.HamiltonianTorusData μ) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × F) I' ∞ s U)
    (hμs : ∀ q ∈ U, (LinearMap.toContinuousLinearMap (μ (s q)) : StrongDual ℝ E) = q.1)
    {m n : ℕ} (R : Fin m → E) (D : Fin m → StrongDual ℝ E)
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0) (t : Fin n × Fin 2 → F)
    {c : StrongDual ℝ E} {y : F} (hq : (c, y) ∈ U) (X : E) :
    (σ.volumeForm (n + m)).val (torusAngleMap I G s (X, (c, y)))
        (fun r ↦ mfderiv 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' (torusAngleMap I G s) (X, (c, y))
          (torusSliceFrame R D t (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r)))) =
      σ.sliceDensity s t (X, (c, y)) := by
  set x := torusAngleMap I G s (X, (c, y))
  set g := mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G)
  set L := mfderiv 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' (torusAngleMap I G s) (X, (c, y))
  -- The angle vectors pair with every frame vector by its action component.
  have hpair (i : Fin (n + m)) (hi : (i : ℕ) < m) (v : E × (StrongDual ℝ E × F)) :
      σ.val x ![L (torusSliceFrame R D t (i, 0)), L v] = v.2.1 (R ⟨i, hi⟩) := by
    rw [torusSliceFrame_zero R D t hi, mfderiv_torusAngleMap_inl hU hs hq,
      ← SmoothBundleForm.eval₂_apply]
    exact h.eval₂_fundamentalVectorField_mfderiv_torusAngleMap hU hs hμs hq X _ v
  have h₀₀ (i j : Fin (n + m)) (hi : (i : ℕ) < m) :
      σ.val x ![L (torusSliceFrame R D t (i, 0)), L (torusSliceFrame R D t (j, 0))] = 0 := by
    rw [hpair i hi, torusSliceFrame_snd_fst]
    simp
  have h₀₁ (i j : Fin (n + m)) (hi : (i : ℕ) < m) :
      σ.val x ![L (torusSliceFrame R D t (i, 0)), L (torusSliceFrame R D t (j, 1))] =
        if i = j then 1 else 0 := by
    rw [hpair i hi, torusSliceFrame_snd_fst]
    by_cases hj : (j : ℕ) < m
    · simp only [hj, dite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, hRD]
      exact if_congr (by simp [Fin.ext_iff]) rfl rfl
    · have hij : i ≠ j := fun hij ↦ hj (hij ▸ hi)
      simp [hj, hij]
  -- `g` preserves `σ`, hence its volume forms.
  have hinv : TauCeti.mpullback I' I' (fun z : M ↦ g • z) σ.val = σ.val := by
    rw [← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) g),
      h.mpullback_smul]
  have hvol := SmoothTwoForm.mpullback_volumeForm (n := n) hinv
  -- The slice vectors are moved by `g` from the slice `y ↦ s (c, y)`.
  have hslice (w : F) : L (0, (0, w)) = mfderiv I' I' (fun z : M ↦ g • z) (s (c, y))
      (mfderiv 𝓘(ℝ, F) I' (fun y' ↦ s (c, y')) y w) := by
    have hι : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ E × F) (fun y' : F ↦ (c, y')) y
        ((0 : F →L[ℝ] StrongDual ℝ E).prod (ContinuousLinearMap.id ℝ F)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const c y).prodMk (hasFDerivAt_id y))
    have hsι := ((hs.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp y hι
    rw [mfderiv_torusAngleMap_inr hU hs hq]
    exact congrArg _ (congrArg (fun A ↦ A w) hsι.mfderiv).symm
  rw [SmoothTwoForm.volumeForm_apply, smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv _
      (fun ij ↦ L (torusSliceFrame R D t ij)) h₀₀ h₀₁]
  refine Eq.trans ?_ (σ.sliceDensity_apply s t X c y).symm
  rw [← congrFun hvol (s (c, y))]
  refine Eq.trans ?_ (TauCeti.mpullback_apply _ _ (s (c, y)) _).symm
  rw [SmoothTwoForm.volumeForm_apply, smul_apply, smul_eq_mul]
  congr 2
  · -- The point `x` is `g • s (c, y)`, and all tangent spaces of `M` are `E'`.
    exact congrArg (fun z : M ↦ show E' [⋀^Fin (2 * n)]→L[ℝ] ℝ from (σ.val z).wedgePow n)
      (torusAngleMap_apply s X (c, y))
  funext r
  exact (congrArg L (torusSliceFrame_add R D t _ _)).trans (hslice _)

/-! ### The Liouville and Duistermaat–Heckman measures in angle–slice coordinates -/

/-- **The pulled-back volume form in angle–slice coordinates.** Let `s` be a family of sections of
the moment map over an open set `U`, let `R` and `D` be dual bases of `𝔤` and `𝔤*`, and let `t`
be a basis of `F` indexed by `n` pairs. On an open set `W` of coordinates over `U`, the angle–slice
map pulls the symplectic volume form `σ ^ (n + m) / (n + m)!` back to the slice density times the
determinant of the angle–slice basis. -/
theorem mpullback_volumeForm_torusAngleMap {m n : ℕ} (h : σ.HamiltonianTorusData μ)
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × F) I' ∞ s U)
    (hμs : ∀ q ∈ U, (LinearMap.toContinuousLinearMap (μ (s q)) : StrongDual ℝ E) = q.1)
    (R : Basis (Fin m) ℝ E) (D : Basis (Fin m) ℝ (StrongDual ℝ E))
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0) (t : Basis (Fin n × Fin 2) ℝ F)
    (W : TopologicalSpace.Opens (E × (StrongDual ℝ E × F))) (hWU : ∀ p ∈ W, p.2 ∈ U) :
    TauCeti.mpullback 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' (fun w : W ↦ torusAngleMap I G s w)
        (σ.volumeForm (n + m)).val =
      TauCeti.mpullback 𝓘(ℝ, E × (StrongDual ℝ E × F)) 𝓘(ℝ, E × (StrongDual ℝ E × F))
        (Subtype.val : W → E × (StrongDual ℝ E × F))
        (fun p ↦ σ.sliceDensity s t p • (torusSliceBasis m n R D t).continuousDet :
          RoughForm 𝓘(ℝ, E × (StrongDual ℝ E × F)) (E × (StrongDual ℝ E × F)) ℝ (2 * (n + m))) := by
  set bP := torusSliceBasis m n R D t
  funext w
  -- Two top forms on the coordinate space agree when they agree on `bP`.
  refine bP.ext_topForm ?_
  calc TauCeti.mpullback 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' (fun w : W ↦ torusAngleMap I G s w)
        (σ.volumeForm (n + m)).val w bP
      = (σ.volumeForm (n + m)).val (torusAngleMap I G s w) (fun r ↦
          mfderiv 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' (torusAngleMap I G s) w
            (torusSliceFrame R D t
              (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r)))) := by
        -- Restricting to `W` does not change the pullback, and the vectors of `bP` are those of
        -- the angle–slice frame.
        rw [TauCeti.mpullback_comp_subtype_val_apply]
        exact (TauCeti.mpullback_apply _ _ _ _).trans
          (congrArg _ (funext fun r ↦ congrArg _ (torusSliceBasis_apply R D t r)))
    _ = σ.sliceDensity s t w :=
        h.volumeForm_mfderiv_torusSliceFrame hU hs hμs R D hRD t (hWU w w.property) _
    _ = (fun p ↦ σ.sliceDensity s t p • bP.continuousDet :
          RoughForm 𝓘(ℝ, E × (StrongDual ℝ E × F)) (E × (StrongDual ℝ E × F)) ℝ (2 * (n + m)))
          w bP :=
        (RoughForm.smul_continuousDet_apply_self bP _ w).symm
    _ = TauCeti.mpullback 𝓘(ℝ, E × (StrongDual ℝ E × F)) 𝓘(ℝ, E × (StrongDual ℝ E × F))
          (Subtype.val : W → E × (StrongDual ℝ E × F))
          (fun p ↦ σ.sliceDensity s t p • bP.continuousDet :
            RoughForm 𝓘(ℝ, E × (StrongDual ℝ E × F)) (E × (StrongDual ℝ E × F)) ℝ
              (2 * (n + m))) w bP :=
        -- Restricting a form to `W` does not change its values.
        (DFunLike.congr_fun (TauCeti.mpullback_subtype_val_apply
          (fun p ↦ σ.sliceDensity s t p • bP.continuousDet) w) ⇑bP).symm

variable [FiniteDimensional ℝ F] [MeasurableSpace M] [BorelSpace M] [T2Space M] [LindelofSpace M]
  [MeasurableSpace (E × (StrongDual ℝ E × F))] [BorelSpace (E × (StrongDual ℝ E × F))]

/-- **The Liouville measure in angle–slice coordinates.** Let `s` be a family of sections of the
moment map over an open set `U`, on a manifold of dimension `2 (n + m)`, let `R` and `D` be dual
bases of `𝔤` and `𝔤*`, and let `t` be a basis of `F` indexed by `n` pairs. On an open set `W` of
coordinates over `U` on which the angle–slice map is injective, it carries the Haar measure of
the angle–slice basis (`TauCeti.torusSliceBasis`), weighted by the absolute value of the slice
density, to the Liouville measure of its image. -/
theorem map_withDensity_restrict_torusAngleMap {m n : ℕ} [Fact (finrank ℝ E' = 2 * (n + m))]
    (h : σ.HamiltonianTorusData μ) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × F) I' ∞ s U)
    (hμs : ∀ q ∈ U, (LinearMap.toContinuousLinearMap (μ (s q)) : StrongDual ℝ E) = q.1)
    (R : Basis (Fin m) ℝ E) (D : Basis (Fin m) ℝ (StrongDual ℝ E))
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0) (t : Basis (Fin n × Fin 2) ℝ F)
    {W : Set (E × (StrongDual ℝ E × F))} (hWo : IsOpen W) (hWU : ∀ p ∈ W, p.2 ∈ U)
    (hinj : InjOn (torusAngleMap I G s) W) :
    (((torusSliceBasis m n R D t).addHaar.withDensity fun p ↦
        ENNReal.ofReal |σ.sliceDensity s t p|).restrict W).map (torusAngleMap I G s) =
      (σ.liouvilleMeasure (n + m)).restrict (torusAngleMap I G s '' W) := by
  set bP := torusSliceBasis m n R D t
  have : Fact (finrank ℝ (E × (StrongDual ℝ E × F)) = 2 * (n + m)) :=
    ⟨(finrank_eq_card_basis bP).trans (by simp)⟩
  set WO : TopologicalSpace.Opens (E × (StrongDual ℝ E × F)) := ⟨W, hWo⟩
  have : PolishSpace WO := hWo.polishSpace
  have hΦ (p : E × (StrongDual ℝ E × F)) (hp : p ∈ W) :
      MDifferentiableAt 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' (torusAngleMap I G s) p :=
    mdifferentiableAt_torusAngleMap (I := I) (G := G) hU hs (hWU p hp) p.1
  set f : WO → M := fun w ↦ torusAngleMap I G s w
  have hfd : MDifferentiable 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' f := fun w ↦
    (hΦ w w.property).comp w ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero)
  have hf : MeasurableEmbedding f :=
    hfd.continuous.measurableEmbedding fun a b hab ↦ Subtype.ext (hinj a.property b.property hab)
  have hval : MeasurableEmbedding (Subtype.val : WO → E × (StrongDual ℝ E × F)) :=
    MeasurableEmbedding.subtypeVal hWo.measurableSet
  -- The slice density times the determinant of `bP` is a top form on the coordinate space whose
  -- measure is the weighted Haar measure.
  let ψ : RoughForm 𝓘(ℝ, E × (StrongDual ℝ E × F)) (E × (StrongDual ℝ E × F)) ℝ (2 * (n + m)) :=
    fun p ↦ σ.sliceDensity s t p • bP.continuousDet
  have hψ : ψ.measure = bP.addHaar.withDensity fun p ↦ ENNReal.ofReal |σ.sliceDensity s t p| :=
    RoughForm.measure_smul_continuousDet bP _
  -- On `W`, the angle–slice map pulls the symplectic volume form back to that top form.
  have hform := h.mpullback_volumeForm_torusAngleMap hU hs hμs R D hRD t WO hWU
  have hrange : range f = torusAngleMap I G s '' W := by
    ext x
    simp [f, WO]
  have hrest : (bP.addHaar.withDensity fun p ↦ ENNReal.ofReal |σ.sliceDensity s t p|).restrict W =
      ((bP.addHaar.withDensity fun p ↦ ENNReal.ofReal |σ.sliceDensity s t p|).comap
        (Subtype.val : WO → E × (StrongDual ℝ E × F))).map Subtype.val := by
    rw [hval.map_comap]
    simp [WO]
  have hcomap : (bP.addHaar.withDensity fun p ↦ ENNReal.ofReal |σ.sliceDensity s t p|).comap
        (Subtype.val : WO → E × (StrongDual ℝ E × F)) =
      (TauCeti.mpullback 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' f
        (σ.volumeForm (n + m)).val).measure := by
    rw [← hψ, ← hval.measure_mpullback ((contMDiff_subtypeVal (n := 1)).mdifferentiable
      one_ne_zero), hform]
  have hcont : ContinuousOn (torusAngleMap I G s) W := continuousOn_torusAngleMap hs hWU
  rw [hrest, AEMeasurable.map_map_of_aemeasurable
      (by rw [← hrest]; exact hcont.aemeasurable hWo.measurableSet) hval.measurable.aemeasurable,
    hcomap, SmoothTwoForm.liouvilleMeasure_def, ← hrange]
  exact hf.map_measure_mpullback hfd _

/-- **The local Duistermaat–Heckman formula.** Under the hypotheses of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_withDensity_restrict_torusAngleMap`, the image
under the moment map of the Liouville measure of the part of `M` covered by the angle–slice
coordinates `W` is the image under `(X, (c, y)) ↦ c` of the Haar measure of the angle–slice basis,
weighted by the absolute value of the slice density. -/
theorem map_restrict_liouvilleMeasure_image_torusAngleMap {m n : ℕ}
    [Fact (finrank ℝ E' = 2 * (n + m))] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] (h : σ.HamiltonianTorusData μ) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × F) I' ∞ s U)
    (hμs : ∀ q ∈ U, (LinearMap.toContinuousLinearMap (μ (s q)) : StrongDual ℝ E) = q.1)
    (R : Basis (Fin m) ℝ E) (D : Basis (Fin m) ℝ (StrongDual ℝ E))
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0) (t : Basis (Fin n × Fin 2) ℝ F)
    {W : Set (E × (StrongDual ℝ E × F))} (hWo : IsOpen W) (hWU : ∀ p ∈ W, p.2 ∈ U)
    (hinj : InjOn (torusAngleMap I G s) W) :
    ((σ.liouvilleMeasure (n + m)).restrict (torusAngleMap I G s '' W)).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      (((torusSliceBasis m n R D t).addHaar.withDensity fun p ↦
        ENNReal.ofReal |σ.sliceDensity s t p|).restrict W).map fun p ↦ p.2.1 := by
  have hμ : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  have hcont : ContinuousOn (torusAngleMap I G s) W := continuousOn_torusAngleMap hs hWU
  -- Over `W`, the moment map reads off the action coordinate.
  have hcoord : (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ∘
      torusAngleMap I G s =ᵐ[((torusSliceBasis m n R D t).addHaar.withDensity fun p ↦
        ENNReal.ofReal |σ.sliceDensity s t p|).restrict W] fun p ↦ p.2.1 :=
    (ae_restrict_iff' hWo.measurableSet).2 (Filter.Eventually.of_forall fun p hp ↦
      h.toContinuousLinearMap_apply_torusAngleMap hμs (hWU p hp) p.1)
  rw [← h.map_withDensity_restrict_torusAngleMap hU hs hμs R D hRD t hWo hWU hinj,
    AEMeasurable.map_map_of_aemeasurable hμ.aemeasurable
      (hcont.aemeasurable hWo.measurableSet), Measure.map_congr hcoord]

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
