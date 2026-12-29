/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.VectorBundle.Contractible

/-!
# The Conley–Zehnder index of a seamed path through a seamed cylinder to a reference path

Let `(M, σ)` be a symplectic manifold and `f : M → M` a map, such as a symplectomorphism. The
Floer theory of `f` is built on `f`-seamed paths, the paths `γ` with `γ 1 = f (γ 0)`; for `f = id`
these are the loops of Hamiltonian Floer theory. One *reference path* `γ₀` is fixed in each
component, with a symplectic frame `φ₀` of the tangent bundle along it with model a symplectic
vector space `(W, ω₀)`. Along a seamed path the frame cannot be asked to be periodic: its value at
the end is compared with its value at the start through a *seam map*, a family of linear maps
`D x : T_x M ≃ T_(f x) M` preserving `σ`, such as the differential of `f`. So the reference frame
is seamed in the sense that `φ₀(1) = D(γ₀ 0) ∘ φ₀(0)`. A seamed path `γ`, for instance a seamed
orbit of a Hamiltonian, is graded through an `f`-seamed cylinder `u` from `γ` to `γ₀`
(`TauCeti.IsSmoothSeamedCylinder`): the frame `φ₀` extends over the cylinder to a frame that is
seamed on every path `u(s, ·)`, and its restriction to `γ` is the frame in which the linearized
flow along `γ` is read.

A **frame of the seamed cylinder extending `φ₀`** (`TauCeti.SmoothTwoForm.IsSeamedCylinderFrame`)
is a symplectic frame `χ` of the tangent bundle along `u` on the unit square with

* `χ(s, 1) = D(u(s, 0)) ∘ χ(s, 0)` for every `s ∈ [0, 1]`, and
* `χ(1, t) = φ₀(t)` for every `t ∈ [0, 1]`.

Such frames exist for every smooth seamed cylinder when `σ` is nondegenerate and the seam map is
continuous (`TauCeti.IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame`): starting from any
symplectic frame `Ψ` along `u` on the square, the frame is corrected on the right by a continuous
family of linear symplectic automorphisms of the model, built from the defect
`Ψ(s, 1)⁻¹ D(u(s, 0)) Ψ(s, 0)` along the seam and the defect `Ψ(1, t)⁻¹ φ₀(t)` along the reference
path. When `Ψ`, `φ₀` and `D` are complex linear for an almost complex structure compatible with
the seam, so is the corrected frame. When `Ψ` and `φ₀` carry a subspace `L₀` of the model onto a
family `V` of subspaces of the tangent spaces that `D` preserves, both defects preserve `L₀`, and so
the corrected frame carries `L₀` onto `V` too
(`TauCeti.IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame_of_isSymplecticFrame_of_map_eq`). For
the vertical tangent spaces of a cotangent bundle, this extends a vertical reference frame to a
vertical frame of the cylinder.

For a continuous family `Φ(t) : T_(γ 0) M ≃ T_(γ t) M` of linear maps preserving `σ`, such as the
linearized flow along a seamed orbit, the Conley–Zehnder index of `Φ` read in the restriction
`t ↦ χ(0, t)` does not depend on the frame `χ` of the seamed cylinder
(`TauCeti.SmoothTwoForm.IsSeamedCylinderFrame.frameConleyZehnderIndex_eq`): two such frames differ
by a map of the square into the linear symplectic group of the model which is a loop on every
segment `s = const`, since both frames are carried along the seam by the same `D`, and is the
identity at `s = 1`, so their change of frame along `γ` has Maslov index zero. This defines the
**Conley–Zehnder index of `Φ` through the seamed cylinder `u`**,
`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex`, characterized as the index in any frame of
the seamed cylinder extending `φ₀` (`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq`). Its
properties:

* along a nondegenerate seamed orbit, where `Φ` starts at the identity and ends at `D(γ 0) ∘ P`
  for a return map `P` without the eigenvalue `1`, it is an integer `k` with
  `(-1) ^ (n - k) = sign det (1 - P)`, `2 n = dim M`
  (`TauCeti.IsSmoothSeamedCylinder.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`);
* replacing the reference frame `φ₀` by another seamed frame `φ₀'` along `γ₀` shifts the index of
  every path graded through a seamed cylinder to `γ₀` by minus twice the Maslov index of the
  change of frame `t ↦ φ₀(t)⁻¹ φ₀'(t)` along `γ₀`, which is a loop
  (`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq_sub_maslovIndex`);
* through the trivial cylinder `(s, t) ↦ γ₀(t)` from the reference path to itself, the index is
  the index read in the reference frame
  (`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq_frameConleyZehnderIndex`);
* reversing time, `(s, t) ↦ u (s, 1 - t)`, turns `u` into a `g`-seamed cylinder for a left
  inverse `g` of `f`, graded by a seam map inverting `D` and the reversed reference frame; along
  it, for `Φ` starting at the identity, the family `Φ'(t) = Φ(1 - t) Φ(1)⁻¹` has the opposite
  index (`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_comp_prodMap_id_one_sub`). For the
  linearized flows of a Hamiltonian `H` and of its reflection `H∨_t = -H_{1-t}` along a seamed
  orbit and its reversal, this is `CZ(H∨) = -CZ(H)`.

Cylinders between loops are the case `f = id` with the identity seam map
(`TauCeti.SmoothTwoForm.IsCylinderFrame`, `TauCeti.IsSmoothCylinder.conleyZehnderIndex`), where
the frames are periodic on the loops of the cylinder. In this case the index does depend on the
cylinder: two cylinders from `γ` to `γ₀` glue to a torus, and the two indices differ by twice the
first Chern number of the tangent bundle on it, so they agree when that number vanishes on tori
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber`, in
`TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Torus`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsSeamedCylinderFrame`: a symplectic frame of the tangent bundle along a
  seamed cylinder, carried along the seam by a seam map and equal to a given frame along the
  reference path.
* `TauCeti.SmoothTwoForm.IsCylinderFrame`: the case of a cylinder, periodic on its loops.
* `TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex`: the Conley–Zehnder index of a family of
  linear symplectic maps along a seamed path, read in a frame induced from the reference frame
  through a smooth seamed cylinder; `TauCeti.IsSmoothCylinder.conleyZehnderIndex` for cylinders.

## Main results

* `TauCeti.IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame`: frames of a seamed cylinder
  extending a seamed reference frame exist.
* `TauCeti.IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame_of_isSymplecticFrame`: they can be
  obtained from any symplectic frame along the cylinder, on the whole plane, keeping every
  structure, such as a complex structure, that this frame, the reference frame and the seam map
  intertwine, and
  `TauCeti.IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame_of_isSymplecticFrame_of_map_eq`:
  every family of subspaces of the tangent spaces onto which they carry a subspace of the model.
* `TauCeti.SmoothTwoForm.IsSeamedCylinderFrame.frameConleyZehnderIndex_eq`: the index along the
  path does not depend on the frame of the seamed cylinder.
* `TauCeti.IsSmoothSeamedCylinder.exists_int_conleyZehnderIndex_eq`,
  `TauCeti.IsSmoothSeamedCylinder.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`: integrality
  and parity of the index along a nondegenerate seamed orbit.
* `TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq_sub_maslovIndex`: the change of reference
  frame.
* `TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_trans`: the change of model of the reference
  frame.
* `TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq_frameConleyZehnderIndex`: the index of the
  reference path through the trivial cylinder.
* `TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_comp_prodMap_id_one_sub`: the reflection
  identity under reversal of time.

For cylinders, frames exist by `TauCeti.IsSmoothCylinder.exists_isCylinderFrame`,
`TauCeti.IsSmoothCylinder.exists_isCylinderFrame_of_isSymplecticFrame` and
`TauCeti.IsSmoothCylinder.exists_isCylinderFrame_of_isSymplecticFrame_of_map_eq`, and so do
frames with a prescribed monodromy `χ (s, 1) = χ (s, 0) ∘ T` on every loop, extending a reference
frame with the same monodromy
(`TauCeti.IsSmoothCylinder.exists_isSymplecticFrame_monodromy_of_map_eq`). The index and its
properties are stated under the same names in the `TauCeti.IsSmoothCylinder` namespace:
`conleyZehnderIndex`, `conleyZehnderIndex_eq`, `exists_int_conleyZehnderIndex_eq`,
`exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`, `conleyZehnderIndex_eq_sub_maslovIndex`,
`conleyZehnderIndex_trans`, `conleyZehnderIndex_eq_frameConleyZehnderIndex` and
`conleyZehnderIndex_comp_prodMap_id_one_sub`. The
frame-independence result `TauCeti.SmoothTwoForm.IsSeamedCylinderFrame.frameConleyZehnderIndex_eq`
applies to `TauCeti.SmoothTwoForm.IsCylinderFrame` directly, through the abbreviation.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index in a trivialization along a
  periodic orbit).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2 (the grading of noncontractible
  orbits through reference loops with fixed trivializations).
* S. Dostoglou, D. Salamon, *Self-dual instantons and holomorphic curves*, Annals of Mathematics
  **139** (1994), 581–640 (the Floer homology of a symplectomorphism on its twisted loops, graded
  by the Conley–Zehnder index).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. **3** (2005), 221–311, §3.1 (paths seamed by a symplectomorphism and
  their reference sections and frames).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω₀ : SymplecticForm W}
  {γ γ₀ : ℝ → M} {u : ℝ × ℝ → M} {φ₀ φ₀' : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀ t)}
  {f : M → M} {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (f x)}

omit [IsManifold I ∞ M] in
/-- A seam map takes the same values at equal points, read in the common model of the tangent
spaces. -/
theorem seamMap_congr (D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (f x))
    {x y : M} (h : x = y) (w : E) : D x w = D y w := by
  subst h
  rfl

/-! The identity seam map `x ↦ id : T_x M ≃ T_x M` of `id`-seamed cylinders, which are cylinders,
satisfies the hypotheses on a seam map. -/

/-- The identity seam map is continuous on the tangent bundle. -/
private theorem continuous_refl_seam :
    Continuous fun v : TangentBundle I M ↦
      (⟨id v.proj, ContinuousLinearEquiv.refl ℝ (TangentSpace I v.proj) v.snd⟩ :
        TangentBundle I M) :=
  continuous_id.congr fun v ↦ by
    rw [ContinuousLinearEquiv.refl_apply, id_eq, id_eq, TotalSpace.eta]

/-- The identity seam map preserves `σ`. -/
private theorem eval₂_refl_seam (x : M) (v w : TangentSpace I x) :
    σ.eval₂ (id x) (ContinuousLinearEquiv.refl ℝ (TangentSpace I x) v)
      (ContinuousLinearEquiv.refl ℝ (TangentSpace I x) w) = σ.eval₂ x v w := by
  rw [ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.refl_apply, id_eq]

omit [IsManifold I ∞ M] in
/-- The identity seam map commutes with every family `K` of maps of the tangent spaces. -/
private theorem refl_seam_comm (K : ∀ x : M, TangentSpace I x → TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    ContinuousLinearEquiv.refl ℝ (TangentSpace I x) (K x v) =
      K (id x) (ContinuousLinearEquiv.refl ℝ (TangentSpace I x) v) := by
  rw [ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.refl_apply, id_eq]

omit [IsManifold I ∞ M] in
/-- A periodic frame along a loop is carried from its start to its end by the identity seam map. -/
private theorem apply_one_eq_refl_apply_zero
    {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀ t)} (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    (v : W) : φ₀ 1 v = ContinuousLinearEquiv.refl ℝ (TangentSpace I (γ₀ 0)) (φ₀ 0 v) :=
  (hφ₀₁ v).symm.trans (ContinuousLinearEquiv.refl_apply _ _ _).symm

/-- A symplectic frame along a seamed cylinder from `γ` on the unit square restricts, along the edge
`s = 0` where the cylinder runs along `γ`, to a symplectic frame along `γ`. -/
theorem IsSmoothSeamedCylinder.isSymplecticFrame_apply_zero
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    (hχ : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u (z.1, z.2)) χ) :
    IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ t) fun t ↦ χ (0, t) := by
  refine ⟨(hχ.continuous.comp
    (((continuous_const (y := (0 : unitInterval))).prodMk continuous_fst).prodMk
      continuous_snd)).congr fun q ↦
      TotalSpace.ext (hu.apply_zero q.1) HEq.rfl, fun t v w ↦ ?_⟩
  rw [← hχ.apply_apply (0, t) v w, Icc.coe_zero, hu.apply_zero t]

namespace SmoothTwoForm

variable (σ ω₀) in
/-- A **frame of a seamed cylinder extending a reference frame.** Let `u` be a map of the plane,
read on the unit square as an `f`-seamed cylinder whose paths `u (s, ·)` end at the path
`γ₀ = u (1, ·)`, let `D x : T_x M ≃ T_(f x) M` be a seam map, such as the differential of `f`,
and `φ₀` a frame along `γ₀`. A symplectic frame `χ` of the tangent bundle along `u` on the unit
square, with model `(W, ω₀)`, is a frame of the seamed cylinder extending `φ₀` when it is carried
along the seam by `D`, `χ (s, 1) = D (u (s, 0)) ∘ χ (s, 0)`, and agrees with `φ₀` along `γ₀`,
`χ (1, t) = φ₀ t`. -/
structure IsSeamedCylinderFrame (D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (f x))
    (u : ℝ × ℝ → M) (φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀ t))
    (χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))) : Prop where
  /-- A frame of a seamed cylinder is a symplectic frame along it. -/
  isSymplecticFrame : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u (z.1, z.2)) χ
  /-- A frame of a seamed cylinder is carried from the start to the end of each path by the seam
  map. -/
  seam (s : unitInterval) (v : W) : χ (s, 1) v = D (u (s, 0)) (χ (s, 0) v)
  /-- A frame of a seamed cylinder agrees with the reference frame along the reference path. -/
  apply_one (t : unitInterval) (v : W) : χ (1, t) v = φ₀ t v

variable (σ ω₀) in
/-- A **frame of a cylinder extending a reference frame.** Let `u` be a map of the plane, read on
the unit square as a cylinder whose loops `u (s, ·)` end at the loop `γ₀ = u (1, ·)`, and `φ₀` a
frame along `γ₀`. A symplectic frame `χ` of the tangent bundle along `u` on the unit square, with
model `(W, ω₀)`, is a frame of the cylinder extending `φ₀` when it is periodic on every loop,
`χ (s, 1) = χ (s, 0)`, and agrees with `φ₀` along `γ₀`, `χ (1, t) = φ₀ t`: a frame of the
`id`-seamed cylinder for the identity seam map. -/
abbrev IsCylinderFrame (u : ℝ × ℝ → M) (φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀ t))
    (χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))) : Prop :=
  IsSeamedCylinderFrame σ ω₀ (f := id) (fun x ↦ ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) u
    φ₀ χ

namespace IsSeamedCylinderFrame

variable {χ χ' : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}

/-- A frame of a seamed cylinder from `γ` restricts, along the edge `s = 0` where the cylinder runs
along `γ`, to a symplectic frame along `γ`. -/
theorem isSymplecticFrame_apply_zero (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hχ : IsSeamedCylinderFrame σ ω₀ D u φ₀ χ) :
    IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ t) fun t ↦ χ (0, t) :=
  hu.isSymplecticFrame_apply_zero hχ.isSymplecticFrame

/-- Along the seamed path `γ` at the edge `s = 0`, a frame of a seamed cylinder is carried from the
start to the end by the seam map at `γ 0`. -/
theorem apply_zero_one (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hχ : IsSeamedCylinderFrame σ ω₀ D u φ₀ χ) (v : W) :
    χ (0, 1) v = D (γ 0) (χ (0, 0) v) :=
  (hχ.seam 0 v).trans (seamMap_congr D (hu.apply_zero 0) _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **The index along the seamed path does not depend on the frame of the seamed cylinder.** Two
frames `χ` and `χ'` of a smooth seamed cylinder from `γ` to `γ₀`, carried along the seam by the
same seam map and extending the same reference frame along `γ₀`, give the same Conley–Zehnder index
of every continuous family `Φ` of linear maps along `γ` preserving `σ`, read in their
restrictions to `γ`. -/
theorem frameConleyZehnderIndex_eq (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hχ : IsSeamedCylinderFrame σ ω₀ D u φ₀ χ) (hχ' : IsSeamedCylinderFrame σ ω₀ D u φ₀ χ')
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ (hχ'.isSymplecticFrame_apply_zero hu) hΦ hΦσ =
      frameConleyZehnderIndex ω₀ (hχ.isSymplecticFrame_apply_zero hu) hΦ hΦσ := by
  -- The change of frame over the square is a loop on every segment `s = const`, since both frames
  -- are carried along the seam by the same map, and the identity along the edge `s = 1` where
  -- both frames are the reference frame.
  have hone (t : unitInterval) :
      (χ' (1, t)).trans (χ (1, t)).symm = ContinuousLinearEquiv.refl ℝ W :=
    ContinuousLinearEquiv.ext <| funext fun v ↦
      (χ (1, t)).symm_apply_eq.2 ((hχ'.apply_one t v).trans (hχ.apply_one t v).symm)
  exact frameConleyZehnderIndex_eq_of_square (hχ.isSymplecticFrame_apply_zero hu)
    (hχ'.isSymplecticFrame_apply_zero hu) hχ.isSymplecticFrame hχ'.isSymplecticFrame
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun s ↦ trans_symm_zero_eq_trans_symm_one_of_seam (I := I)
      (γ := fun t : unitInterval ↦ u (s, t)) (χ := fun t ↦ χ (s, t)) (χ' := fun t ↦ χ' (s, t))
      (D := D (u (s, 0))) (hχ.seam s) (hχ'.seam s))
    (fun t ↦ (hone t).trans (hone 0).symm) hΦ hΦσ

end IsSeamedCylinderFrame

/-- A frame of a cylinder is periodic on the loops of the cylinder. -/
theorem IsCylinderFrame.periodic
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    (hχ : IsCylinderFrame σ ω₀ u φ₀ χ) (s : unitInterval) (v : W) : χ (s, 1) v = χ (s, 0) v := by
  rw [hχ.seam s v, ContinuousLinearEquiv.refl_apply]

/-- A frame of a cylinder from `γ` restricts, along the edge `s = 0` where the cylinder runs along
`γ`, to a symplectic frame along `γ`. -/
theorem IsCylinderFrame.isSymplecticFrame_apply_zero
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    (hu : IsSmoothCylinder I γ γ₀ u) (hχ : IsCylinderFrame σ ω₀ u φ₀ χ) :
    IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ t) fun t ↦ χ (0, t) :=
  IsSeamedCylinderFrame.isSymplecticFrame_apply_zero (isSmoothSeamedCylinder_id_iff.2 hu) hχ

end SmoothTwoForm

/-! ### Existence of frames of a seamed cylinder -/

section Existence

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Two symplectic frames along maps that agree pointwise differ by a continuous family of linear
symplectic automorphisms of the model. -/
private theorem continuous_trans_symm_of_forall_eq [FiniteDimensional ℝ E] {Y : Type*}
    [TopologicalSpace Y] {f g : Y → M} (hfg : ∀ y, f y = g y)
    {φ : ∀ y, W ≃L[ℝ] TangentSpace I (f y)} {ψ : ∀ y, W ≃L[ℝ] TangentSpace I (g y)}
    (hφ : IsSymplecticFrame σ ω₀ f φ) (hψ : IsSymplecticFrame σ ω₀ g ψ) :
    (Continuous fun y ↦ (((φ y).trans (ψ y).symm : W ≃L[ℝ] W) : W →L[ℝ] W)) ∧
      ∀ y v w, ω₀ ((φ y).trans (ψ y).symm v) ((φ y).trans (ψ y).symm w) = ω₀ v w := by
  obtain rfl : f = g := funext hfg
  exact ⟨continuous_trans_symm_of_continuous_frame hφ.continuous hψ.continuous,
    hφ.apply_trans_symm_apply hψ⟩

/-- The parameter `1 - t (1 - s)` of the correction of a frame of a cylinder, as a map of the unit
square to the unit interval: `1` on the edges `t = 0` and `s = 1`, and `s` on the edge `t = 1`. -/
private def cylinderFrameParam (p : unitInterval × unitInterval) : unitInterval :=
  unitInterval.symm (p.2 * unitInterval.symm p.1)

private theorem continuous_cylinderFrameParam : Continuous cylinderFrameParam :=
  unitInterval.continuous_symm.comp (continuous_induced_rng.2 (by
    simp only [Function.comp_def, Icc.coe_mul, unitInterval.coe_symm_eq]
    fun_prop))

private theorem cylinderFrameParam_zero (s : unitInterval) : cylinderFrameParam (s, 0) = 1 := by
  simp [cylinderFrameParam]

private theorem cylinderFrameParam_one (s : unitInterval) : cylinderFrameParam (s, 1) = s := by
  simp [cylinderFrameParam]

private theorem cylinderFrameParam_one_left (t : unitInterval) : cylinderFrameParam (1, t) = 1 := by
  simp [cylinderFrameParam]

/-- The correction `p ↦ d(r) d(1)⁻¹ b(t)`, `r = 1 - t (1 - s)`, of a frame of a cylinder: for
continuous families `d` and `b` of linear symplectic automorphisms of the model, it is again one. -/
private theorem continuous_cylinderFrameCorrection {d b : unitInterval → W ≃L[ℝ] W}
    (hdc : Continuous fun s ↦ (d s : W →L[ℝ] W)) (hdω : ∀ s v w, ω₀ (d s v) (d s w) = ω₀ v w)
    (hbc : Continuous fun t ↦ (b t : W →L[ℝ] W)) (hbω : ∀ t v w, ω₀ (b t v) (b t w) = ω₀ v w) :
    (Continuous fun p : unitInterval × unitInterval ↦
      (((b p.2).trans ((d 1).symm.trans (d (cylinderFrameParam p))) : W ≃L[ℝ] W) : W →L[ℝ] W)) ∧
      ∀ (p : unitInterval × unitInterval) v w,
        ω₀ ((b p.2).trans ((d 1).symm.trans (d (cylinderFrameParam p))) v)
          ((b p.2).trans ((d 1).symm.trans (d (cylinderFrameParam p))) w) = ω₀ v w := by
  have hd₁ : ∀ v w, ω₀ ((d 1).symm v) ((d 1).symm w) = ω₀ v w :=
    ((SymplecticForm.isSymplectomorphism_iff (e := (d 1).toLinearEquiv)).2 (hdω 1)).symm.apply
  refine ⟨(((hdc.comp continuous_cylinderFrameParam).clm_comp
    (continuous_const (y := ((d 1).symm : W →L[ℝ] W)))).clm_comp
      (hbc.comp continuous_snd)).congr fun p ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun p v w ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, Function.comp_apply]
  · simp only [ContinuousLinearEquiv.trans_apply, hdω, hd₁, hbω]

omit [FiniteDimensional ℝ E] in
/-- A symplectic frame along the start `s ↦ u (s, 0)` of a seamed cylinder, followed by a seam map
preserving `σ` and continuous on the tangent bundle, is a symplectic frame along
`s ↦ f (u (s, 0))`. -/
private theorem isSymplecticFrame_seam
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    {Ψ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z)} (hΨ : IsSymplecticFrame σ ω₀ u Ψ) :
    IsSymplecticFrame σ ω₀ (fun s : unitInterval ↦ f (u ((s : ℝ), 0)))
      fun s ↦ (Ψ ((s : ℝ), 0)).trans (D (u ((s : ℝ), 0))) := by
  refine ⟨hD.comp (hΨ.comp (f := u) (g := fun s : unitInterval ↦ ((s : ℝ), (0 : ℝ)))
    (by fun_prop)).continuous, fun s v w ↦ ?_⟩
  simp only [ContinuousLinearEquiv.trans_apply]
  rw [hDσ, hΨ.apply_apply]

/-- The correction `p ↦ d(r) d(1)⁻¹ b(t)` of a frame of a cylinder preserves every subspace of
the model that the families `d` and `b` preserve. -/
private theorem map_cylinderFrameCorrection_eq {d b : unitInterval → W ≃L[ℝ] W}
    {L₀ : Submodule ℝ W} (hd : ∀ s, L₀.map (d s : W →ₗ[ℝ] W) = L₀)
    (hb : ∀ t, L₀.map (b t : W →ₗ[ℝ] W) = L₀) (p : unitInterval × unitInterval) :
    L₀.map (((b p.2).trans ((d 1).symm.trans (d (cylinderFrameParam p))) : W ≃L[ℝ] W) :
      W →ₗ[ℝ] W) = L₀ := by
  have hd₁ : L₀.map ((d 1).symm : W →ₗ[ℝ] W) = L₀ :=
    (Submodule.map_symm_eq_iff (d 1).toLinearEquiv).2 (hd 1)
  rw [ContinuousLinearEquiv.map_coe_trans, ContinuousLinearEquiv.map_coe_trans, hb, hd₁, hd]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The defect `Ψ(s, 1)⁻¹ D(u(s, 0)) Ψ(s, 0)` of a frame `Ψ` along the seam of a seamed cylinder
preserves every subspace `L₀` of the model that `Ψ` carries onto a family `V` of subspaces of the
tangent spaces preserved by the seam map. -/
private theorem map_seamDefect_eq (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    {Ψ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z)} {L₀ : Submodule ℝ W}
    {V : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hDV : ∀ x, (V x).map (D x : TangentSpace I x →ₗ[ℝ] TangentSpace I (f x)) = V (f x))
    (hΨV : ∀ z, L₀.map (Ψ z : W →ₗ[ℝ] TangentSpace I (u z)) = V (u z)) (s : unitInterval) :
    L₀.map ((((Ψ ((s : ℝ), 0)).trans (D (u ((s : ℝ), 0)))).trans (Ψ ((s : ℝ), 1)).symm :
      W ≃L[ℝ] W) : W →ₗ[ℝ] W) = L₀ :=
  map_trans_symm_eq_of_map_eq (hu.seam s s.property).symm (V := V)
    (φ := (Ψ ((s : ℝ), 0)).trans (D (u ((s : ℝ), 0))))
    (by rw [ContinuousLinearEquiv.map_coe_trans, hΨV, hDV]) (hΨV _)

/-- The correction of a symplectic frame `Ψ` along a smooth seamed cylinder into a frame of the
seamed cylinder extending `φ₀`: a continuous family `A` of linear symplectic automorphisms of the
model over the unit square such that `Ψ ∘ A` is carried along the seam by `D` and equal to `φ₀`
along `γ₀`. More generally, for a map `T` of the model with `φ₀ 1 = D (γ₀ 0) ∘ φ₀ 0 ∘ T`, the frame
`Ψ ∘ A` satisfies `Ψ ∘ A (s, 1) = D ∘ Ψ ∘ A (s, 0) ∘ T`; frames of a seamed cylinder are the case
`T = id`. It commutes with every map `j` that `Ψ` and `φ₀` both intertwine with a time-dependent
family `K (t, ·)`, when `D` intertwines `K (0, ·)` with `K (1, ·)`, and it preserves every subspace
`L₀` that `Ψ` and `φ₀` both carry onto the same family `V` of subspaces, when `D` carries `V` onto
itself. -/
private theorem IsSmoothSeamedCylinder.exists_seamedCylinderFrameCorrection
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    {Ψ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z)} (hΨ : IsSymplecticFrame σ ω₀ u Ψ)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀) {T : W → W}
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 (T v))) :
    ∃ A : unitInterval × unitInterval → W ≃L[ℝ] W, (Continuous fun p ↦ (A p : W →L[ℝ] W)) ∧
      (∀ p v w, ω₀ (A p v) (A p w) = ω₀ v w) ∧
      (∀ (s : unitInterval) v,
        Ψ ((s : ℝ), 1) (A (s, 1) v) = D (u ((s : ℝ), 0)) (Ψ ((s : ℝ), 0) (A (s, 0) (T v)))) ∧
      (∀ (t : unitInterval) v, Ψ (1, (t : ℝ)) (A (1, t) v) = φ₀ t v) ∧
      (∀ (j : W → W) (K : ∀ p : ℝ × M, TangentSpace I p.2 → TangentSpace I p.2),
        (∀ x v, D x (K (0, x) v) = K (1, f x) (D x v)) →
        (∀ z v, Ψ z (j v) = K (z.2, u z) (Ψ z v)) →
        (∀ (t : unitInterval) v, φ₀ t (j v) = K (t, γ₀ t) (φ₀ t v)) →
        ∀ p v, A p (j v) = j (A p v)) ∧
      ∀ (L₀ : Submodule ℝ W) (V : ∀ x : M, Submodule ℝ (TangentSpace I x)),
        (∀ x, (V x).map (D x : TangentSpace I x →ₗ[ℝ] TangentSpace I (f x)) = V (f x)) →
        (∀ z, L₀.map (Ψ z : W →ₗ[ℝ] TangentSpace I (u z)) = V (u z)) →
        (∀ t : unitInterval, L₀.map (φ₀ t : W →ₗ[ℝ] TangentSpace I (γ₀ t)) = V (γ₀ t)) →
        ∀ p, L₀.map (A p : W →ₗ[ℝ] W) = L₀ := by
  -- The defect `d s = Ψ(s, 1)⁻¹ D(u(s, 0)) Ψ(s, 0)` along the seam of the path `u (s, ·)`.
  obtain ⟨hdc, hdω⟩ := continuous_trans_symm_of_forall_eq
    (fun s : unitInterval ↦ (hu.seam s s.property).symm) (isSymplecticFrame_seam hD hDσ hΨ)
    (hΨ.comp (f := u) (g := fun s : unitInterval ↦ ((s : ℝ), (1 : ℝ))) (by fun_prop))
  set d : unitInterval → W ≃L[ℝ] W :=
    fun s ↦ ((Ψ (s, 0)).trans (D (u ((s : ℝ), 0)))).trans (Ψ (s, 1)).symm
  -- The defect `b t = Ψ(1, t)⁻¹ φ₀(t)` along the reference path.
  obtain ⟨hbc, hbω⟩ := continuous_trans_symm_of_forall_eq
    (fun t : unitInterval ↦ (hu.apply_one t t.property).symm) hφ₀
    (hΨ.comp (f := u) (g := fun t : unitInterval ↦ ((1 : ℝ), (t : ℝ))) (by fun_prop))
  set b : unitInterval → W ≃L[ℝ] W := fun t ↦ (φ₀ t).trans (Ψ (1, t)).symm
  -- The correction `A(s, t) = d(r) d(1)⁻¹ b(t)` with `r = 1 - t (1 - s)`.
  obtain ⟨hAc, hAω⟩ := continuous_cylinderFrameCorrection (d := d) (b := b) hdc hdω hbc hbω
  have hdΨ (s : unitInterval) (x : W) :
      Ψ ((s : ℝ), 1) (d s x) = D (u ((s : ℝ), 0)) (Ψ ((s : ℝ), 0) x) :=
    (Ψ ((s : ℝ), 1)).apply_symm_apply _
  have hbΨ (t : unitInterval) (x : W) : Ψ (1, (t : ℝ)) (b t x) = φ₀ t x :=
    (Ψ (1, (t : ℝ))).apply_symm_apply _
  -- At the corner `(1, 1)` the two defects match because the reference frame is seamed.
  have hd₁ (x : W) : (d 1).symm (b 1 x) = b 0 (T x) := by
    refine (d 1).symm_apply_eq.2 ((Ψ (1, 1)).injective ?_)
    -- The frames at `(1, 0)` and `(1, 1)` live over the same point only up to definitional
    -- equality, so the steps are composed as terms.
    exact (((hbΨ 1 x).trans (hφ₀₁ x)).trans ((seamMap_congr D
      (hu.apply_one _ (0 : unitInterval).property) _).symm.trans
        (congrArg (D (u (1, 0))) (hbΨ 0 (T x))).symm)).trans (hdΨ 1 (b 0 (T x))).symm
  refine ⟨fun p ↦ (b p.2).trans ((d 1).symm.trans (d (cylinderFrameParam p))), hAc, hAω,
    fun s v ↦ ?_, fun t v ↦ ?_, fun j K hDK hΨK hφ₀K p v ↦ ?_, fun L₀ V hDV hΨV hφ₀V p ↦ ?_⟩
  · -- The correction applies `b`, `d(1)⁻¹`, `d(r)`, with `r = s` at `t = 1` and `r = 1` at `t = 0`.
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [cylinderFrameParam_one, hd₁, hdΨ, cylinderFrameParam_zero,
      ContinuousLinearEquiv.apply_symm_apply]
  · -- At `s = 1` the parameter is `r = 1`, so the frame is `Ψ(1, t) b(t) = φ₀(t)`.
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [cylinderFrameParam_one_left, ContinuousLinearEquiv.apply_symm_apply, hbΨ]
  · -- Both defects intertwine `j`, and so does the inverse of `d 1`.
    have hdj (s : unitInterval) (x : W) : d s (j x) = j (d s x) :=
      trans_symm_apply_map_of_intertwine (hu.seam s s.property).symm (K := fun x ↦ K (1, x))
        (φ := (Ψ ((s : ℝ), 0)).trans (D (u ((s : ℝ), 0))))
        (fun v ↦ by simp only [ContinuousLinearEquiv.trans_apply, hΨK, hDK]) (hΨK _) x
    have hbj (t : unitInterval) (x : W) : b t (j x) = j (b t x) :=
      trans_symm_apply_map_of_intertwine (hu.apply_one t t.property).symm (K := fun x ↦ K (t, x))
        (hφ₀K t) (hΨK _) x
    have hdj₁ (x : W) : (d 1).symm (j x) = j ((d 1).symm x) :=
      (d 1).symm_apply_eq.2 (by rw [hdj, ContinuousLinearEquiv.apply_symm_apply])
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [hbj, hdj₁, hdj]
  · -- Both defects preserve `L₀`.
    exact map_cylinderFrameCorrection_eq (map_seamDefect_eq hu hDV hΨV)
      (fun t ↦ map_trans_symm_eq_of_map_eq (hu.apply_one t t.property).symm (hφ₀V t) (hΨV _)) p

/-- A symplectic frame `Ψ` along a smooth seamed cylinder, corrected by its defect along the seam
and its defect from `φ₀`, into a symplectic frame along the cylinder on the whole plane whose
restriction to the unit square is a frame of the seamed cylinder extending `φ₀`. The corrected
frame intertwines every structure, and carries a subspace of the model onto every family of
subspaces of the tangent spaces, that `Ψ`, `φ₀` and `D` all do. -/
private theorem IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame_of_isSymplecticFrame_aux
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    {Ψ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z)} (hΨ : IsSymplecticFrame σ ω₀ u Ψ)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v)) :
    ∃ χ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z), IsSymplecticFrame σ ω₀ u χ ∧
      IsSeamedCylinderFrame σ ω₀ D u φ₀ (fun p ↦ χ ((p.1 : ℝ), (p.2 : ℝ))) ∧
      (∀ (j : W → W) (K : ∀ p : ℝ × M, TangentSpace I p.2 → TangentSpace I p.2),
        (∀ x v, D x (K (0, x) v) = K (1, f x) (D x v)) →
        (∀ z v, Ψ z (j v) = K (z.2, u z) (Ψ z v)) →
        (∀ (t : unitInterval) v, φ₀ t (j v) = K (t, γ₀ t) (φ₀ t v)) →
        ∀ z v, χ z (j v) = K (z.2, u z) (χ z v)) ∧
      ∀ (L₀ : Submodule ℝ W) (V : ∀ x : M, Submodule ℝ (TangentSpace I x)),
        (∀ x, (V x).map (D x : TangentSpace I x →ₗ[ℝ] TangentSpace I (f x)) = V (f x)) →
        (∀ z, L₀.map (Ψ z : W →ₗ[ℝ] TangentSpace I (u z)) = V (u z)) →
        (∀ t : unitInterval, L₀.map (φ₀ t : W →ₗ[ℝ] TangentSpace I (γ₀ t)) = V (γ₀ t)) →
        ∀ z, L₀.map (χ z : W →ₗ[ℝ] TangentSpace I (u z)) = V (u z) := by
  obtain ⟨A, hAc, hAω, hA₀, hA₁, hAj, hAL⟩ :=
    hu.exists_seamedCylinderFrameCorrection hD hDσ hΨ hφ₀ (T := id) hφ₀₁
  -- The correction is read on the plane through the clamping `cl` onto the unit square.
  let cl : ℝ × ℝ → unitInterval × unitInterval := Prod.map (projIcc 0 1 zero_le_one)
    (projIcc 0 1 zero_le_one)
  have hcl (p : unitInterval × unitInterval) : cl ((p.1 : ℝ), (p.2 : ℝ)) = p := by
    simp [cl, projIcc_val]
  have hχ : IsSymplecticFrame σ ω₀ u fun z ↦ (A (cl z)).trans (Ψ z) :=
    hΨ.trans_of_continuous (hAc.comp (by fun_prop)) fun z ↦ hAω (cl z)
  refine ⟨fun z ↦ (A (cl z)).trans (Ψ z), hχ, ⟨hχ.comp (by fun_prop), fun s v ↦ ?_, fun t v ↦ ?_⟩,
    fun j K hDK hΨK hφ₀K z v ↦ ?_, fun L₀ V hDV hΨV hφ₀V z ↦ ?_⟩
  · have h₁ : cl ((s : ℝ), 1) = (s, 1) := hcl (s, 1)
    have h₀ : cl ((s : ℝ), 0) = (s, 0) := hcl (s, 0)
    simp only [ContinuousLinearEquiv.trans_apply, Icc.coe_one, Icc.coe_zero, h₁, h₀]
    exact hA₀ s v
  · have h₁ : cl (1, (t : ℝ)) = (1, t) := hcl (1, t)
    simp only [ContinuousLinearEquiv.trans_apply, Icc.coe_one, h₁]
    exact hA₁ t v
  · simp only [ContinuousLinearEquiv.trans_apply]
    rw [hAj j K hDK hΨK hφ₀K, hΨK]
  · rw [ContinuousLinearEquiv.map_coe_trans, hAL L₀ V hDV hΨV hφ₀V, hΨV]

/-- **Frames of a seamed cylinder from a frame along it.** Let `u` be a smooth `f`-seamed cylinder
from `γ` to `γ₀`, `D x : T_x M ≃ T_(f x) M` a seam map preserving `σ` and continuous on the tangent
bundle, `Ψ` a symplectic frame of the tangent bundle along `u`, and `φ₀` a symplectic frame along
`γ₀` with `φ₀ 1 = D (γ₀ 0) ∘ φ₀ 0`. Correcting `Ψ` by its defect along the seam and its defect from
`φ₀` gives a symplectic frame `χ` along `u` on the whole plane whose restriction to the unit square
is a frame of the seamed cylinder extending `φ₀`. This frame intertwines every structure that `Ψ`,
`φ₀` and `D` intertwine, even one that depends on the time: if a map `j` of the model and maps
`K (t, x)` of the tangent spaces satisfy `Ψ z (j v) = K (z.2, u z) (Ψ z v)`,
`φ₀ t (j v) = K (t, γ₀ t) (φ₀ t v)` and `D x (K (0, x) v) = K (1, f x) (D x v)`, then `χ`
satisfies the same identity. For `j` the multiplication by `i` on a complex model, `K (t, ·)` a
family of almost complex structures and `D` complex linear from `K (0, ·)` to `K (1, ·)`, `χ` is a
complex frame. Such families are the pullbacks of complex structures on the vertical tangent
bundle of a mapping torus (`TauCeti.SmoothMappingTorus.verticalPullback`). -/
theorem IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame_of_isSymplecticFrame
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    {Ψ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z)} (hΨ : IsSymplecticFrame σ ω₀ u Ψ)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    {j : W → W} {K : ∀ p : ℝ × M, TangentSpace I p.2 → TangentSpace I p.2}
    (hDK : ∀ x v, D x (K (0, x) v) = K (1, f x) (D x v))
    (hΨK : ∀ z v, Ψ z (j v) = K (z.2, u z) (Ψ z v))
    (hφ₀K : ∀ (t : unitInterval) v, φ₀ t (j v) = K (t, γ₀ t) (φ₀ t v)) :
    ∃ χ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z), IsSymplecticFrame σ ω₀ u χ ∧
      IsSeamedCylinderFrame σ ω₀ D u φ₀ (fun p ↦ χ ((p.1 : ℝ), (p.2 : ℝ))) ∧
      ∀ z v, χ z (j v) = K (z.2, u z) (χ z v) := by
  obtain ⟨χ, hχ, hχu, hχj, -⟩ :=
    hu.exists_isSeamedCylinderFrame_of_isSymplecticFrame_aux hD hDσ hΨ hφ₀ hφ₀₁
  exact ⟨χ, hχ, hχu, hχj j K hDK hΨK hφ₀K⟩

/-- **Frames of a seamed cylinder carrying a subspace onto given subspaces.** Let `u` be a smooth
`f`-seamed cylinder from `γ` to `γ₀`, `D x : T_x M ≃ T_(f x) M` a seam map preserving `σ` and
continuous on the tangent bundle, and `V x` a subspace of each tangent space `T_x M`, carried by
the seam map onto `V (f x)`. If a symplectic frame `Ψ` along `u` and a symplectic frame `φ₀` along
`γ₀` with `φ₀ 1 = D (γ₀ 0) ∘ φ₀ 0` both carry a subspace `L₀` of the model onto the subspaces `V`,
then so does a symplectic frame `χ` along `u` on the whole plane whose restriction to the unit
square is a frame of the seamed cylinder extending `φ₀`. For `V` the vertical tangent spaces of a
cotangent bundle, the seamed cylinder carries vertical frames extending a vertical reference
frame. -/
theorem IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame_of_isSymplecticFrame_of_map_eq
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    {Ψ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z)} (hΨ : IsSymplecticFrame σ ω₀ u Ψ)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    {L₀ : Submodule ℝ W} {V : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hDV : ∀ x, (V x).map (D x : TangentSpace I x →ₗ[ℝ] TangentSpace I (f x)) = V (f x))
    (hΨV : ∀ z, L₀.map (Ψ z : W →ₗ[ℝ] TangentSpace I (u z)) = V (u z))
    (hφ₀V : ∀ t : unitInterval, L₀.map (φ₀ t : W →ₗ[ℝ] TangentSpace I (γ₀ t)) = V (γ₀ t)) :
    ∃ χ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z), IsSymplecticFrame σ ω₀ u χ ∧
      IsSeamedCylinderFrame σ ω₀ D u φ₀ (fun p ↦ χ ((p.1 : ℝ), (p.2 : ℝ))) ∧
      ∀ z, L₀.map (χ z : W →ₗ[ℝ] TangentSpace I (u z)) = V (u z) := by
  obtain ⟨χ, hχ, hχu, -, hχV⟩ :=
    hu.exists_isSeamedCylinderFrame_of_isSymplecticFrame_aux hD hDσ hΨ hφ₀ hφ₀₁
  exact ⟨χ, hχ, hχu, hχV L₀ V hDV hΨV hφ₀V⟩

/-- **Frames of a seamed cylinder exist.** For a fiberwise nondegenerate two-form `σ` on a
Hausdorff σ-compact manifold and a seam map `D x : T_x M ≃ T_(f x) M` preserving `σ` and continuous
on the tangent bundle, every smooth `f`-seamed cylinder from `γ` to `γ₀` carries a frame extending
any symplectic frame `φ₀` along `γ₀` with `φ₀ 1 = D (γ₀ 0) ∘ φ₀ 0`. -/
theorem IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ W] (h : σ.IsNondegenerate) (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v)) :
    ∃ χ, IsSeamedCylinderFrame σ ω₀ D u φ₀ χ := by
  -- A symplectic frame `Ψ` along the cylinder, neither seamed nor equal to `φ₀`.
  obtain ⟨Ψ, hΨ⟩ := h.exists_isSymplecticFrame (ω₀ := ω₀) (φ₀ 0).toLinearEquiv.finrank_eq
    hu.contMDiff.continuous
  obtain ⟨χ, -, hχ, -⟩ := hu.exists_isSeamedCylinderFrame_of_isSymplecticFrame hD hDσ hΨ hφ₀ hφ₀₁
    (j := id) (K := fun _ ↦ id) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  exact ⟨_, hχ⟩

/-- **Frames of a cylinder from a frame along it.** Let `u` be a smooth cylinder from `γ` to `γ₀`,
`Ψ` a symplectic frame of the tangent bundle along `u`, and `φ₀` a symplectic frame along `γ₀` with
`φ₀ 0 = φ₀ 1`. Correcting `Ψ` by its defect of periodicity and its defect from `φ₀` gives a
symplectic frame `χ` along `u` on the whole plane whose restriction to the unit square is a frame of
the cylinder extending `φ₀`. This frame intertwines every structure that `Ψ` and `φ₀` both
intertwine: if a map `j` of the model and maps `K x` of the tangent spaces satisfy
`Ψ z (j v) = K (u z) (Ψ z v)` and `φ₀ t (j v) = K (γ₀ t) (φ₀ t v)`, then `χ` satisfies the same
identity. For `j` the multiplication by `i` on a complex model and `K` an almost complex structure,
`χ` is a complex frame. -/
theorem IsSmoothCylinder.exists_isCylinderFrame_of_isSymplecticFrame
    (hu : IsSmoothCylinder I γ γ₀ u) {Ψ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z)}
    (hΨ : IsSymplecticFrame σ ω₀ u Ψ)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀) (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    {j : W → W} {K : ∀ x : M, TangentSpace I x → TangentSpace I x}
    (hΨK : ∀ z v, Ψ z (j v) = K (u z) (Ψ z v)) (hφ₀K : ∀ t v, φ₀ t (j v) = K (γ₀ t) (φ₀ t v)) :
    ∃ χ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z), IsSymplecticFrame σ ω₀ u χ ∧
      IsCylinderFrame σ ω₀ u φ₀ (fun p ↦ χ ((p.1 : ℝ), (p.2 : ℝ))) ∧
      ∀ z v, χ z (j v) = K (u z) (χ z v) :=
  IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame_of_isSymplecticFrame
    (isSmoothSeamedCylinder_id_iff.2 hu) (f := id)
    (D := fun x ↦ ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) continuous_refl_seam
    eval₂_refl_seam hΨ hφ₀ (apply_one_eq_refl_apply_zero hφ₀₁) (K := fun p ↦ K p.2)
    (refl_seam_comm K) hΨK hφ₀K

/-- **Frames of a cylinder carrying a subspace onto given subspaces.** Let `u` be a smooth cylinder
from `γ` to `γ₀` and `V x` a subspace of each tangent space `T_x M`. If a symplectic frame `Ψ`
along `u` and a periodic symplectic frame `φ₀` along `γ₀` both carry a subspace `L₀` of the model
onto the subspaces `V`, then so does a symplectic frame `χ` along `u` on the whole plane whose
restriction to the unit square is a frame of the cylinder extending `φ₀`. -/
theorem IsSmoothCylinder.exists_isCylinderFrame_of_isSymplecticFrame_of_map_eq
    (hu : IsSmoothCylinder I γ γ₀ u) {Ψ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z)}
    (hΨ : IsSymplecticFrame σ ω₀ u Ψ)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀) (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    {L₀ : Submodule ℝ W} {V : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hΨV : ∀ z, L₀.map (Ψ z : W →ₗ[ℝ] TangentSpace I (u z)) = V (u z))
    (hφ₀V : ∀ t : unitInterval, L₀.map (φ₀ t : W →ₗ[ℝ] TangentSpace I (γ₀ t)) = V (γ₀ t)) :
    ∃ χ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z), IsSymplecticFrame σ ω₀ u χ ∧
      IsCylinderFrame σ ω₀ u φ₀ (fun p ↦ χ ((p.1 : ℝ), (p.2 : ℝ))) ∧
      ∀ z, L₀.map (χ z : W →ₗ[ℝ] TangentSpace I (u z)) = V (u z) :=
  IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame_of_isSymplecticFrame_of_map_eq
    (isSmoothSeamedCylinder_id_iff.2 hu) (f := id)
    (D := fun x ↦ ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) continuous_refl_seam
    eval₂_refl_seam hΨ hφ₀ (apply_one_eq_refl_apply_zero hφ₀₁) (fun x ↦ Submodule.map_id (V x))
    hΨV hφ₀V

/-- **Frames of a cylinder with prescribed monodromy.** Let `u` be a smooth cylinder from `γ` to
`γ₀`, `V x` a subspace of each tangent space `T_x M`, and `T` a map of the model. If a symplectic
frame `Ψ` along `u` and a symplectic frame `φ₀` along `γ₀` with monodromy `T`, that is
`φ₀ 1 = φ₀ 0 ∘ T`, both carry a subspace `L₀` of the model onto the subspaces `V`, then so does a
symplectic frame `χ` along `u` on the unit square which agrees with `φ₀` along `γ₀` and has
monodromy `T` on every loop of the cylinder: `χ (s, 1) = χ (s, 0) ∘ T`. For `T` the identity these
are frames of the cylinder extending `φ₀`. For the vertical tangent spaces of a cotangent bundle
and `T` the reflection in a hyperplane on both factors, a twisted vertical reference frame extends
to twisted vertical frames along every loop of the cylinder. -/
theorem IsSmoothCylinder.exists_isSymplecticFrame_monodromy_of_map_eq
    (hu : IsSmoothCylinder I γ γ₀ u) {Ψ : ∀ z : ℝ × ℝ, W ≃L[ℝ] TangentSpace I (u z)}
    (hΨ : IsSymplecticFrame σ ω₀ u Ψ) {T : W → W}
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀T : ∀ v, φ₀ 1 v = φ₀ 0 (T v))
    {L₀ : Submodule ℝ W} {V : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hΨV : ∀ z, L₀.map (Ψ z : W →ₗ[ℝ] TangentSpace I (u z)) = V (u z))
    (hφ₀V : ∀ t : unitInterval, L₀.map (φ₀ t : W →ₗ[ℝ] TangentSpace I (γ₀ t)) = V (γ₀ t)) :
    ∃ χ : ∀ p : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (p.1, p.2)),
      IsSymplecticFrame σ ω₀ (fun p : unitInterval × unitInterval ↦ u (p.1, p.2)) χ ∧
        (∀ s v, χ (s, 1) v = χ (s, 0) (T v)) ∧ (∀ t v, χ (1, t) v = φ₀ t v) ∧
        ∀ p, L₀.map (χ p : W →ₗ[ℝ] TangentSpace I (u (p.1, p.2))) = V (u (p.1, p.2)) := by
  -- The correction of `Ψ` for the identity seam map and the monodromy `T`.
  obtain ⟨A, hAc, hAω, hA₀, hA₁, -, hAL⟩ :=
    (isSmoothSeamedCylinder_id_iff.2 hu).exists_seamedCylinderFrameCorrection (f := id)
      (D := fun x ↦ ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) continuous_refl_seam
      eval₂_refl_seam hΨ hφ₀ hφ₀T
  refine ⟨fun p ↦ (A p).trans (Ψ ((p.1 : ℝ), (p.2 : ℝ))),
    (hΨ.comp (g := fun p : unitInterval × unitInterval ↦ ((p.1 : ℝ), (p.2 : ℝ)))
      (by fun_prop)).trans_of_continuous hAc hAω, fun s v ↦ ?_, fun t v ↦ ?_, fun p ↦ ?_⟩
  · simp only [ContinuousLinearEquiv.trans_apply, Icc.coe_one, Icc.coe_zero]
    exact hA₀ s v
  · simp only [ContinuousLinearEquiv.trans_apply, Icc.coe_one]
    exact hA₁ t v
  · rw [ContinuousLinearEquiv.map_coe_trans,
      hAL L₀ V (fun x ↦ Submodule.map_id (V x)) hΨV hφ₀V, hΨV]

/-- **Frames of a cylinder exist.** For a fiberwise nondegenerate two-form `σ` on a Hausdorff
σ-compact manifold, every smooth cylinder from `γ` to `γ₀` carries a frame extending any symplectic
frame `φ₀` along `γ₀` with `φ₀ 0 = φ₀ 1`. -/
theorem IsSmoothCylinder.exists_isCylinderFrame [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ W] (h : σ.IsNondegenerate) (hu : IsSmoothCylinder I γ γ₀ u)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀) (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v) :
    ∃ χ, IsCylinderFrame σ ω₀ u φ₀ χ :=
  IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame h (isSmoothSeamedCylinder_id_iff.2 hu)
    (f := id) (D := fun x ↦ ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) continuous_refl_seam
    eval₂_refl_seam hφ₀ (apply_one_eq_refl_apply_zero hφ₀₁)

end Existence

/-! ### The Conley–Zehnder index through a seamed cylinder -/

section Index

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ W]

/-- The **Conley–Zehnder index through a seamed cylinder.** Let `σ` be a fiberwise nondegenerate
two-form, `D x : T_x M ≃ T_(f x) M` a seam map preserving `σ` and continuous on the tangent bundle,
`u` a smooth `f`-seamed cylinder from the seamed path `γ` to the reference path `γ₀`, and `φ₀` a
symplectic frame along `γ₀` with `φ₀ 1 = D (γ₀ 0) ∘ φ₀ 0`. For a continuous family `Φ` of linear
maps along `γ` preserving `σ`, such as the linearized flow along a seamed orbit, this is the
Conley–Zehnder index of `Φ` read in the restriction to `γ` of a frame of the seamed cylinder
extending `φ₀`. It does not depend on that frame
(`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq`). -/
def IsSmoothSeamedCylinder.conleyZehnderIndex (h : σ.IsNondegenerate)
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) : ℝ :=
  frameConleyZehnderIndex ω₀
    ((hu.exists_isSeamedCylinderFrame h hD hDσ hφ₀ hφ₀₁).choose_spec.isSymplecticFrame_apply_zero
      hu) hΦ hΦσ

/-- **The index through a seamed cylinder in any frame.** The Conley–Zehnder index of `Φ` through
the seamed cylinder `u` is the Conley–Zehnder index of `Φ` read in the restriction to `γ` of any
frame of the seamed cylinder extending the reference frame `φ₀`. -/
theorem IsSmoothSeamedCylinder.conleyZehnderIndex_eq (h : σ.IsNondegenerate)
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    (hχ : IsSeamedCylinderFrame σ ω₀ D u φ₀ χ)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ =
      frameConleyZehnderIndex ω₀ (hχ.isSymplecticFrame_apply_zero hu) hΦ hΦσ :=
  ((hu.exists_isSeamedCylinderFrame h hD hDσ hφ₀ hφ₀₁).choose_spec.frameConleyZehnderIndex_eq hu
    hχ hΦ hΦσ).symm

/-- The index through a seamed cylinder only depends on its boundary curves through their values
as functions. -/
theorem IsSmoothSeamedCylinder.conleyZehnderIndex_congr (h : σ.IsNondegenerate)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w) {γ' γ₀' : ℝ → M}
    (hγ : γ = γ') (hγ₀ : γ₀ = γ₀') (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hu' : IsSmoothSeamedCylinder I f γ' γ₀' u)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀' : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀' t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v)) (hφ₀₁' : ∀ v, φ₀ 1 v = D (γ₀' 0) (φ₀ 0 v))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ' 0) ↦
      (⟨γ' q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ t) (Φ t a) (Φ t b) = σ.eval₂ (γ 0) a b)
    (hΦσ' : ∀ (t : unitInterval) a b, σ.eval₂ (γ' t) (Φ t a) (Φ t b) = σ.eval₂ (γ' 0) a b) :
    hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ =
      hu'.conleyZehnderIndex h hD hDσ hφ₀' hφ₀₁' hΦ' hΦσ' := by
  subst hγ hγ₀
  rfl

/-- **The index through a seamed cylinder along a nondegenerate seamed orbit is an integer.** If
the family `Φ` starts at the identity and its endpoint `Φ(1)` agrees with the seam map `D (γ 0)` on
no nonzero vector, as the linearized flow along a nondegenerate seamed orbit does, its
Conley–Zehnder index through a seamed cylinder is an integer. -/
theorem IsSmoothSeamedCylinder.exists_int_conleyZehnderIndex_eq (h : σ.IsNondegenerate)
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    (hΦ₀ : ∀ v, Φ 0 v = v) (hΦ₁ : ∀ v, Φ 1 v = D (γ 0) v → v = 0) :
    ∃ k : ℤ, hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ = k := by
  obtain ⟨χ, hχ⟩ := hu.exists_isSeamedCylinderFrame h hD hDσ hφ₀ hφ₀₁
  rw [hu.conleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hχ]
  exact exists_int_frameConleyZehnderIndex_eq_of_seam _ (D := D (γ 0)) (hχ.apply_zero_one hu) hΦ
    hΦσ hΦ₀ hΦ₁

/-- **The parity of the index through a seamed cylinder.** Let `Φ` be a continuous family of linear
maps along `γ` preserving `σ`, in a manifold of dimension `2 n`, starting at the identity, whose end
value is `D (γ 0) ∘ P` for an endomorphism `P` of `T_(γ 0) M` without the eigenvalue `1`, such as
the linearized flow along a nondegenerate seamed orbit with return map `P`. Then its Conley–Zehnder
index through a seamed cylinder is an integer `k` with `(-1) ^ (n - k) = sign det (1 - P)`. -/
theorem IsSmoothSeamedCylinder.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq
    (h : σ.IsNondegenerate) (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    (hΦ₀ : ∀ v, Φ 0 v = v) {P : TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)}
    (hP : ∀ v, Φ 1 v = D (γ 0) (P v)) (hPdet : LinearMap.det (1 - P) ≠ 0) :
    ∃ k : ℤ, hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ = k ∧
      ((((finrank ℝ E / 2 : ℕ) : ℤ) - k).negOnePow : ℤ) =
        SignType.sign (LinearMap.det (1 - P)) := by
  obtain ⟨χ, hχ⟩ := hu.exists_isSeamedCylinderFrame h hD hDσ hφ₀ hφ₀₁
  rw [hu.conleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hχ]
  exact exists_int_frameConleyZehnderIndex_eq_and_negOnePow_eq_of_seam _ (D := D (γ 0))
    (hχ.apply_zero_one hu) hΦ hΦσ hΦ₀ hP hPdet

/-- **Change of reference frame.** Replacing the seamed reference frame `φ₀` along `γ₀` by another
seamed reference frame `φ₀'` shifts the Conley–Zehnder index through every seamed cylinder to `γ₀`
by minus twice the Maslov index of the change of frame `t ↦ φ₀(t)⁻¹ φ₀'(t)` along `γ₀`, a loop
since both frames are carried from the start to the end of `γ₀` by the same seam map. -/
theorem IsSmoothSeamedCylinder.conleyZehnderIndex_eq_sub_maslovIndex (h : σ.IsNondegenerate)
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    (hφ₀' : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀')
    (hφ₀₁' : ∀ v, φ₀' 1 v = D (γ₀ 0) (φ₀' 0 v))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu.conleyZehnderIndex h hD hDσ hφ₀' hφ₀₁' hΦ hΦσ =
      hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ -
        2 * ω₀.maslovIndex (transitionLoop hφ₀.continuous hφ₀'.continuous
          (trans_symm_zero_eq_trans_symm_one_of_seam hφ₀₁ hφ₀₁'))
          (apply_transitionLoop_apply hφ₀ hφ₀'
            (trans_symm_zero_eq_trans_symm_one_of_seam hφ₀₁ hφ₀₁')) := by
  obtain ⟨χ, hχ⟩ := hu.exists_isSeamedCylinderFrame h hD hDσ hφ₀ hφ₀₁
  -- The change of reference frame `T(t) = φ₀(t)⁻¹ φ₀'(t)`, a loop.
  have hTc := continuous_trans_symm_of_continuous_frame (f := fun t : unitInterval ↦ γ₀ t)
    (φ := φ₀') (ψ := φ₀) hφ₀'.continuous hφ₀.continuous
  have hper₀ := trans_symm_zero_eq_trans_symm_one_of_seam hφ₀₁ hφ₀₁'
  have hT₁ (v : W) : ((φ₀' 1).trans (φ₀ 1).symm) v = ((φ₀' 0).trans (φ₀ 0).symm) v :=
    DFunLike.congr_fun hper₀.symm v
  -- The frame `χ T` of the seamed cylinder extends `φ₀'`.
  have hχ' : IsSeamedCylinderFrame σ ω₀ D u φ₀'
      fun p ↦ ((φ₀' p.2).trans (φ₀ p.2).symm).trans (χ p) :=
    ⟨hχ.isSymplecticFrame.trans_of_continuous (hTc.comp continuous_snd)
      fun p ↦ hφ₀'.apply_trans_symm_apply hφ₀ p.2,
      fun s v ↦ (hχ.seam s _).trans (congrArg (D _) (congrArg (χ (s, 0)) (hT₁ v))),
      fun t v ↦ (hχ.apply_one t _).trans ((φ₀ t).apply_symm_apply _)⟩
  have hper := trans_symm_zero_eq_trans_symm_one_of_seam (I := I)
    (γ := fun t : unitInterval ↦ γ t) (χ := fun t ↦ χ (0, t))
    (χ' := fun t ↦ ((φ₀' t).trans (φ₀ t).symm).trans (χ (0, t))) (D := D (γ 0))
    (hχ.apply_zero_one hu) (hχ'.apply_zero_one hu)
  -- Along `γ` the change of frame from `χ` to `χ T` is `T`.
  have hm := ω₀.maslovIndex_congr
    (transitionLoop (hχ.isSymplecticFrame_apply_zero hu).continuous
      (hχ'.isSymplecticFrame_apply_zero hu).continuous hper)
    (transitionLoop hφ₀.continuous hφ₀'.continuous hper₀)
    (apply_transitionLoop_apply (hχ.isSymplecticFrame_apply_zero hu)
      (hχ'.isSymplecticFrame_apply_zero hu) hper)
    fun t ↦ ContinuousLinearMap.ext fun v ↦
      ((transitionLoop_apply _ _ hper t v).trans ((χ (0, t)).symm_apply_apply _)).trans
        (transitionLoop_apply _ _ hper₀ t v).symm
  rw [hu.conleyZehnderIndex_eq h hD hDσ hφ₀' hφ₀₁' hχ',
    hu.conleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hχ,
    frameConleyZehnderIndex_eq_sub_maslovIndex (hχ.isSymplecticFrame_apply_zero hu)
      (hχ'.isSymplecticFrame_apply_zero hu) hper, hm]

/-- **Change of model of the reference frame.** Composing the seamed reference frame `φ₀` with a
linear symplectomorphism `e : (W', ω') ≃ (W, ω₀)` of the models does not change the Conley–Zehnder
index through a seamed cylinder. -/
theorem IsSmoothSeamedCylinder.conleyZehnderIndex_trans {W' : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {ω' : SymplecticForm W'} (h : σ.IsNondegenerate)
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v)) (e : W' ≃L[ℝ] W)
    (he : ∀ v w, ω₀ (e v) (e w) = ω' v w)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu.conleyZehnderIndex h hD hDσ (hφ₀.trans e he) (fun v ↦ hφ₀₁ (e v)) hΦ hΦσ =
      hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ := by
  obtain ⟨χ, hχ⟩ := hu.exists_isSeamedCylinderFrame h hD hDσ hφ₀ hφ₀₁
  -- The frame `χ ∘ e` of the seamed cylinder extends `φ₀ ∘ e`.
  have hχe : IsSeamedCylinderFrame σ ω' D u (fun t ↦ e.trans (φ₀ t)) fun p ↦ e.trans (χ p) :=
    ⟨hχ.isSymplecticFrame.trans e he, fun s v ↦ hχ.seam s (e v), fun t v ↦ hχ.apply_one t (e v)⟩
  rw [hu.conleyZehnderIndex_eq h hD hDσ (hφ₀.trans e he) (fun v ↦ hφ₀₁ (e v)) hχe,
    hu.conleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hχ]
  exact frameConleyZehnderIndex_trans _ e he hΦ hΦσ

/-- **The index of the reference path.** Through the trivial seamed cylinder `(s, t) ↦ γ₀(t)` from
the reference path to itself, the Conley–Zehnder index of a family `Φ` along `γ₀` is its index read
in the reference frame. -/
theorem IsSmoothSeamedCylinder.conleyZehnderIndex_eq_frameConleyZehnderIndex
    (h : σ.IsNondegenerate) (hu : IsSmoothSeamedCylinder I f γ₀ γ₀ fun z ↦ γ₀ z.2)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ₀ 0) ≃L[ℝ] TangentSpace I (γ₀ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ₀ 0) ↦
      (⟨γ₀ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ₀ t) (Φ t u) (Φ t v) = σ.eval₂ (γ₀ 0) u v) :
    hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ = frameConleyZehnderIndex ω₀ hφ₀ hΦ hΦσ := by
  -- The reference frame, constant in `s`, is a frame of the trivial seamed cylinder.
  have hχ : IsSeamedCylinderFrame σ ω₀ D (fun z ↦ γ₀ z.2) φ₀ fun p ↦ φ₀ p.2 :=
    ⟨hφ₀.comp continuous_snd, fun _ v ↦ hφ₀₁ v, fun _ _ ↦ rfl⟩
  exact hu.conleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hχ hΦ hΦσ

/-- **The reflection identity through a seamed cylinder.** Let `u` be a smooth `f`-seamed cylinder
from `γ` to `γ₀`, and `g` a left inverse of `f` with a seam map `D'` inverting `D`,
`D' (f x) ∘ D x = id`. Reversing time gives the `g`-seamed cylinder `(s, t) ↦ u (s, 1 - t)` from
`t ↦ γ (1 - t)` to `t ↦ γ₀ (1 - t)` (`TauCeti.IsSmoothSeamedCylinder.comp_prodMap_id_one_sub`),
graded by the reversed reference frame `t ↦ φ₀ (1 - t)`. Let `Φ` be a family of linear maps along
`γ` preserving `σ` which starts at the identity, such as the linearized flow along a seamed orbit.
Along the reversed path, a family `Φ'` with `Φ'(t) ∘ Φ(1) = Φ(1 - t)`, that is
`Φ'(t) = Φ(1 - t) Φ(1)⁻¹`, such as the linearized flow of the reflected Hamiltonian
`H∨_t = -H_{1-t}` along the reversed orbit, has the opposite Conley–Zehnder index through the
reversed cylinder. -/
theorem IsSmoothSeamedCylinder.conleyZehnderIndex_comp_prodMap_id_one_sub (h : σ.IsNondegenerate)
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    (hΦ₀ : ∀ v, Φ 0 v = v) {g : M → M} (hgf : Function.LeftInverse g f)
    {D' : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (g x)}
    (hD' : Continuous fun v : TangentBundle I M ↦
      (⟨g v.proj, D' v.proj v.snd⟩ : TangentBundle I M))
    (hD'σ : ∀ x v w, σ.eval₂ (g x) (D' x v) (D' x w) = σ.eval₂ x v w)
    (hD'D : ∀ x v, D' (f x) (D x v) = v)
    (hφ₀' : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ (1 - t))
      fun t ↦ φ₀ (unitInterval.symm t))
    (hφ₀₁' : ∀ v, φ₀ (unitInterval.symm 1) v = D' (γ₀ (1 - 0)) (φ₀ (unitInterval.symm 0) v))
    {Φ' : ∀ t : unitInterval, TangentSpace I (γ (1 - 0)) ≃L[ℝ] TangentSpace I (γ (1 - t))}
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ (1 - 0)) ↦
      (⟨γ (1 - q.1), Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ (t : unitInterval) a b,
      σ.eval₂ (γ (1 - t)) (Φ' t a) (Φ' t b) = σ.eval₂ (γ (1 - 0)) a b)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) :
    (hu.comp_prodMap_id_one_sub hgf).conleyZehnderIndex h hD' hD'σ hφ₀' hφ₀₁' hΦ' hΦ'σ =
      -hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ := by
  obtain ⟨χ, hχ⟩ := hu.exists_isSeamedCylinderFrame h hD hDσ hφ₀ hφ₀₁
  -- Over the reversed cylinder, `u (s, 1 - t)` at `(s, t)`, use the frame `χ (s, 1 - t)`.
  have hχ' : IsSeamedCylinderFrame σ ω₀ (γ₀ := fun t ↦ γ₀ (1 - t)) D'
      (u ∘ Prod.map id fun t ↦ 1 - t) (fun t ↦ φ₀ (unitInterval.symm t))
      fun p ↦ χ (p.1, unitInterval.symm p.2) := by
    refine ⟨hχ.isSymplecticFrame.comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)),
      fun s v ↦ ?_, fun t v ↦ hχ.apply_one _ v⟩
    -- The reversed frame is carried along the seam by `D'`, since `D' (f x)` inverts `D x`.
    have h₀ (y : unitInterval) (hy : y = 0) : χ (s, y) v = χ (s, 0) v := by subst hy; rfl
    have h₁ (y : unitInterval) (hy : y = 1) : χ (s, y) v = χ (s, 1) v := by subst hy; rfl
    have hx : f (u (s, 0)) = (u ∘ Prod.map id fun t ↦ 1 - t) (s, (0 : unitInterval)) := by
      simpa using (hu.seam s s.property).symm
    exact (h₀ _ unitInterval.symm_one).trans ((hD'D _ _).symm.trans ((seamMap_congr D' hx _).trans
      (congrArg (D' _) ((hχ.seam s v).symm.trans (h₁ _ unitInterval.symm_zero).symm))))
  rw [(hu.comp_prodMap_id_one_sub hgf).conleyZehnderIndex_eq h hD' hD'σ hφ₀' hφ₀₁' hχ',
    hu.conleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hχ]
  exact frameConleyZehnderIndex_comp_symm (hχ.isSymplecticFrame_apply_zero hu) hΦ hΦσ hΦ₀ hΦ'
    hΦ'σ hΦ'Φ

/-! ### The case of cylinders -/

/-- The **Conley–Zehnder index through a cylinder.** Let `σ` be a fiberwise nondegenerate two-form,
`u` a smooth cylinder from the loop `γ` to the reference loop `γ₀`, and `φ₀` a symplectic frame
along `γ₀` with `φ₀ 0 = φ₀ 1`. For a continuous family `Φ` of linear maps along `γ` preserving `σ`,
such as the linearized flow along a one-periodic orbit, this is the Conley–Zehnder index of `Φ`
read in the restriction to `γ` of a frame of the cylinder extending `φ₀`: the index through `u` as
an `id`-seamed cylinder with the identity seam map. It does not depend on that frame
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq`). -/
def IsSmoothCylinder.conleyZehnderIndex (h : σ.IsNondegenerate) (hu : IsSmoothCylinder I γ γ₀ u)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀) (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) : ℝ :=
  IsSmoothSeamedCylinder.conleyZehnderIndex h (isSmoothSeamedCylinder_id_iff.2 hu) (f := id)
    (D := fun x ↦ ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) continuous_refl_seam
    eval₂_refl_seam hφ₀ (apply_one_eq_refl_apply_zero hφ₀₁) hΦ hΦσ

/-- **The index through a cylinder in any frame.** The Conley–Zehnder index of `Φ` through the
cylinder `u` is the Conley–Zehnder index of `Φ` read in the restriction to `γ` of any frame of the
cylinder extending the reference frame `φ₀`. -/
theorem IsSmoothCylinder.conleyZehnderIndex_eq (h : σ.IsNondegenerate)
    (hu : IsSmoothCylinder I γ γ₀ u) (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    (hχ : IsCylinderFrame σ ω₀ u φ₀ χ)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ =
      frameConleyZehnderIndex ω₀ (hχ.isSymplecticFrame_apply_zero hu) hΦ hΦσ :=
  IsSmoothSeamedCylinder.conleyZehnderIndex_eq h
    (isSmoothSeamedCylinder_id_iff.2 hu) continuous_refl_seam eval₂_refl_seam hφ₀
    (apply_one_eq_refl_apply_zero hφ₀₁) hχ hΦ hΦσ

/-- **The index through a cylinder along a nondegenerate orbit is an integer.** If the family `Φ`
starts at the identity and its endpoint `Φ(1)` fixes no nonzero vector, as the linearized flow along
a nondegenerate one-periodic orbit does, its Conley–Zehnder index through a cylinder is an
integer. -/
theorem IsSmoothCylinder.exists_int_conleyZehnderIndex_eq (h : σ.IsNondegenerate)
    (hu : IsSmoothCylinder I γ γ₀ u) (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    (hΦ₀ : ∀ v, Φ 0 v = v) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0) :
    ∃ k : ℤ, hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ = k :=
  IsSmoothSeamedCylinder.exists_int_conleyZehnderIndex_eq h
    (isSmoothSeamedCylinder_id_iff.2 hu) continuous_refl_seam eval₂_refl_seam hφ₀
    (apply_one_eq_refl_apply_zero hφ₀₁) hΦ hΦσ hΦ₀
    fun v hv ↦ hΦ₁ v (by rwa [ContinuousLinearEquiv.refl_apply] at hv)

/-- **The parity of the index through a cylinder.** Let `Φ` be a continuous family of linear maps
along `γ` preserving `σ`, in a manifold of dimension `2 n`, starting at the identity, whose end
value is an endomorphism `P` of `T_(γ 0) M` without the eigenvalue `1`, such as the linearized flow
along a nondegenerate one-periodic orbit. Then its Conley–Zehnder index through a cylinder is an
integer `k` with `(-1) ^ (n - k) = sign det (1 - P)`. -/
theorem IsSmoothCylinder.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq
    (h : σ.IsNondegenerate) (hu : IsSmoothCylinder I γ γ₀ u)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀) (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    (hΦ₀ : ∀ v, Φ 0 v = v) {P : TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)}
    (hP : ∀ v, Φ 1 v = P v) (hPdet : LinearMap.det (1 - P) ≠ 0) :
    ∃ k : ℤ, hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ = k ∧
      ((((finrank ℝ E / 2 : ℕ) : ℤ) - k).negOnePow : ℤ) =
        SignType.sign (LinearMap.det (1 - P)) :=
  IsSmoothSeamedCylinder.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq h
    (isSmoothSeamedCylinder_id_iff.2 hu) continuous_refl_seam eval₂_refl_seam hφ₀
    (apply_one_eq_refl_apply_zero hφ₀₁) hΦ hΦσ hΦ₀
    (fun v ↦ by rw [ContinuousLinearEquiv.refl_apply, hP]) hPdet

/-- **Change of reference frame.** Replacing the periodic reference frame `φ₀` along `γ₀` by
another periodic reference frame `φ₀'` shifts the Conley–Zehnder index through every cylinder to
`γ₀` by minus twice the Maslov index of the change of frame `t ↦ φ₀(t)⁻¹ φ₀'(t)` along `γ₀`. -/
theorem IsSmoothCylinder.conleyZehnderIndex_eq_sub_maslovIndex (h : σ.IsNondegenerate)
    (hu : IsSmoothCylinder I γ γ₀ u) (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    (hφ₀' : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀')
    (hφ₀₁' : ∀ v, φ₀' 0 v = φ₀' 1 v)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu.conleyZehnderIndex h hφ₀' hφ₀₁' hΦ hΦσ = hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ -
      2 * ω₀.maslovIndex (transitionLoop hφ₀.continuous hφ₀'.continuous
        (trans_symm_zero_eq_trans_symm_one hφ₀₁ hφ₀₁'))
        (apply_transitionLoop_apply hφ₀ hφ₀' (trans_symm_zero_eq_trans_symm_one hφ₀₁ hφ₀₁')) :=
  IsSmoothSeamedCylinder.conleyZehnderIndex_eq_sub_maslovIndex h
    (isSmoothSeamedCylinder_id_iff.2 hu) continuous_refl_seam eval₂_refl_seam hφ₀
    (apply_one_eq_refl_apply_zero hφ₀₁) hφ₀' (apply_one_eq_refl_apply_zero hφ₀₁') hΦ hΦσ

/-- **Change of model of the reference frame.** Composing the reference frame `φ₀` with a linear
symplectomorphism `e : (W', ω') ≃ (W, ω₀)` of the models does not change the Conley–Zehnder index
through a cylinder. -/
theorem IsSmoothCylinder.conleyZehnderIndex_trans {W' : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {ω' : SymplecticForm W'} (h : σ.IsNondegenerate)
    (hu : IsSmoothCylinder I γ γ₀ u) (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v) (e : W' ≃L[ℝ] W) (he : ∀ v w, ω₀ (e v) (e w) = ω' v w)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu.conleyZehnderIndex h (hφ₀.trans e he) (fun v ↦ hφ₀₁ (e v)) hΦ hΦσ =
      hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ :=
  IsSmoothSeamedCylinder.conleyZehnderIndex_trans h
    (isSmoothSeamedCylinder_id_iff.2 hu) continuous_refl_seam eval₂_refl_seam hφ₀
    (apply_one_eq_refl_apply_zero hφ₀₁) e he hΦ hΦσ

/-- **The index of the reference loop.** Through the trivial cylinder `(s, t) ↦ γ₀(t)` from the
reference loop to itself, the Conley–Zehnder index of a family `Φ` along `γ₀` is its index read in
the reference frame. -/
theorem IsSmoothCylinder.conleyZehnderIndex_eq_frameConleyZehnderIndex (h : σ.IsNondegenerate)
    (hu : IsSmoothCylinder I γ₀ γ₀ fun z ↦ γ₀ z.2)
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀) (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ₀ 0) ≃L[ℝ] TangentSpace I (γ₀ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ₀ 0) ↦
      (⟨γ₀ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ₀ t) (Φ t u) (Φ t v) = σ.eval₂ (γ₀ 0) u v) :
    hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ = frameConleyZehnderIndex ω₀ hφ₀ hΦ hΦσ :=
  IsSmoothSeamedCylinder.conleyZehnderIndex_eq_frameConleyZehnderIndex h
    (isSmoothSeamedCylinder_id_iff.2 hu) continuous_refl_seam eval₂_refl_seam hφ₀
    (apply_one_eq_refl_apply_zero hφ₀₁) hΦ hΦσ

/-- **The reflection identity through a cylinder.** Reversing time in a smooth cylinder `u` from `γ`
to `γ₀` gives the cylinder `(s, t) ↦ u (s, 1 - t)` from `t ↦ γ (1 - t)` to `t ↦ γ₀ (1 - t)`
(`TauCeti.IsSmoothCylinder.comp_prodMap_id_one_sub`), graded by the reversed reference frame. Along
it, a family `Φ'` with `Φ'(t) ∘ Φ(1) = Φ(1 - t)`, for a family `Φ` starting at the identity, has
the opposite Conley–Zehnder index: for the linearized flows along a one-periodic orbit and its
reversal, `CZ(H∨, x∨; u∨) = -CZ(H, x; u)`. -/
theorem IsSmoothCylinder.conleyZehnderIndex_comp_prodMap_id_one_sub (h : σ.IsNondegenerate)
    (hu : IsSmoothCylinder I γ γ₀ u) (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    (hΦ₀ : ∀ v, Φ 0 v = v)
    (hφ₀' : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ (1 - t))
      fun t ↦ φ₀ (unitInterval.symm t))
    (hφ₀₁' : ∀ v, φ₀ (unitInterval.symm 0) v = φ₀ (unitInterval.symm 1) v)
    {Φ' : ∀ t : unitInterval, TangentSpace I (γ (1 - 0)) ≃L[ℝ] TangentSpace I (γ (1 - t))}
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ (1 - 0)) ↦
      (⟨γ (1 - q.1), Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ (t : unitInterval) a b,
      σ.eval₂ (γ (1 - t)) (Φ' t a) (Φ' t b) = σ.eval₂ (γ (1 - 0)) a b)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) :
    hu.comp_prodMap_id_one_sub.conleyZehnderIndex h hφ₀' hφ₀₁' hΦ' hΦ'σ =
      -hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ :=
  IsSmoothSeamedCylinder.conleyZehnderIndex_comp_prodMap_id_one_sub h
    (isSmoothSeamedCylinder_id_iff.2 hu) continuous_refl_seam eval₂_refl_seam hφ₀
    (apply_one_eq_refl_apply_zero hφ₀₁) hΦ hΦσ hΦ₀ (fun _ ↦ rfl) continuous_refl_seam
    eval₂_refl_seam (fun _ _ ↦ rfl) hφ₀'
    (apply_one_eq_refl_apply_zero (γ₀ := fun t ↦ γ₀ (1 - t))
      (φ₀ := fun t ↦ φ₀ (unitInterval.symm t)) hφ₀₁') hΦ' hΦ'σ hΦ'Φ

end Index

end TauCeti
