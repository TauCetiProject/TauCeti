/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Module.ProjectiveLattice.Rigidified.AwayNatCast
public import TauCeti.RingTheory.WittVector.Truncated.Basic
public import TauCeti.RingTheory.WittVector.Units

import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Finite jets of Witt vector lattices

Let `R` be a perfect ring of characteristic `p`. The lattices in `W(R)[1/p]^ι` of determinant
`p ^ N` are the `R`-points of the bounded piece of type `(N, 0, …, 0)` of the Witt vector affine
Grassmannian of `GL_ι`. Rigidifying them by a trivialization of their reduction over the truncated
Witt vectors `W_h(R)`, with `h > N`, gives a set with an action of `GL ι (W_h(R))` in which two
points have the same lattice exactly when they differ by a unique element
(`TauCeti.RigidifiedLattice.existsUnique_op_smul_eq_iff`).

Following Zhu, this file describes the rigidified lattices by matrices over `W_h(R)`. The
determinant locus `V_{N,h}` consists of the matrices over `W_h(R)` whose determinant has Witt
coordinates `det₀ = ⋯ = det_{N-1} = 0` with `det_N` a unit, and it is the image of the matrices over
`W(R)` of determinant `p ^ N` times a unit. The rigidified lattices of determinant `p ^ N`
correspond to the pairs `(A, γ)` with `A` in `V_{N,h}` and `γ ∈ GL ι (W_h(R))` satisfying
`A * γ = A`. The correspondence uses the lift of a truncated Witt vector to `W(R)` with vanishing
coordinates beyond `h`. This lift is not additive, but it is natural in `R`, and so is the
correspondence.

## Main definitions

* `TauCeti.AffineGrassmannian.RigidifiedWittLattice p h R ι`: lattices in `W(R)[1/p]^ι` with a
  trivialization of their reduction over `W_h(R)`.
* `TauCeti.AffineGrassmannian.RigidifiedWittLattice.map`: the map induced by a ring homomorphism
  `R →+* R'`.
* `TauCeti.AffineGrassmannian.RigidifiedWittLattice.stabilizerEquiv`: for `N < h`, rigidified
  lattices of determinant `p ^ N` as pairs `(A, γ)` over `W_h(R)` with `A * γ = A`.

## Main results

* `TauCeti.AffineGrassmannian.mem_detLocus_truncatedWittVector_iff`: the determinant locus over
  `W_h(R)` in Witt coordinates of the determinant.
* `TauCeti.AffineGrassmannian.image_truncate_detLocus`: it is the image of the determinant locus
  over `W(R)`.
* `TauCeti.AffineGrassmannian.RigidifiedWittLattice.map_id`,
  `TauCeti.AffineGrassmannian.RigidifiedWittLattice.map_comp`: functoriality in `R`.
* `TauCeti.AffineGrassmannian.RigidifiedWittLattice.map_stabilizerEquiv`: the description by pairs
  `(A, γ)` is natural in `R`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open Matrix MulOpposite
open scoped TruncatedWittVector WittVector

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']
  {ι : Type*} [Fintype ι] [DecidableEq ι] {N h : ℕ}

/-- The lattices in `W(R)[1/p]^ι` together with a trivialization of their reduction over the
truncated Witt vectors `W_h(R)`. For `R` perfect of characteristic `p` these are the lattices of the
Witt vector affine Grassmannian of `GL_ι` rigidified modulo `p ^ h`. -/
abbrev RigidifiedWittLattice (p : ℕ) [Fact p.Prime] (h : ℕ) (R : Type*) [CommRing R]
    (ι : Type*) :=
  RigidifiedLattice (WittVector p R) (Localization.Away (p : WittVector p R))
    (TruncatedWittVector p h R) ι

section DetLocus

variable [CharP R p] [PerfectRing R p]

/-- For `N < h`, a matrix over `W_h(R)` lies in the determinant locus `V_{N,h}` exactly when the
Witt coordinates `det₀, …, det_{N-1}` of its determinant vanish and `det_N` is a unit of `R`. -/
theorem mem_detLocus_truncatedWittVector_iff (hNh : N < h)
    {A : Matrix ι ι (TruncatedWittVector p h R)} :
    A ∈ detLocus ι (p : TruncatedWittVector p h R) N ↔
      (∀ m : Fin h, (m : ℕ) < N → A.det.coeff m = 0) ∧ IsUnit (A.det.coeff ⟨N, hNh⟩) :=
  mem_detLocus_iff_associated.trans (TruncatedWittVector.associated_p_pow_iff hNh)

/-- For `N < h`, the determinant locus over `W_h(R)` consists of the truncations of the matrices
over `W(R)` with determinant `p ^ N` times a unit. -/
theorem image_truncate_detLocus (hNh : N < h) :
    (fun A : Matrix ι ι (WittVector p R) ↦ A.map (WittVector.truncate h)) ''
      detLocus ι (p : WittVector p R) N = detLocus ι (p : TruncatedWittVector p h R) N := by
  rw [image_map_detLocus (WittVector.truncate_surjective p h R) (WittVector.ker_truncate h).le
    WittVector.p_mem_jacobson hNh, map_natCast]

end DetLocus

namespace RigidifiedWittLattice

section Map

variable [FaithfulSMul (WittVector p R') (Localization.Away (p : WittVector p R'))]

/-- The map on rigidified lattices induced by a ring homomorphism `f : R →+* R'`: the lattice is
base changed along `W(R) → W(R')` and its trivialization along `W_h(R) → W_h(R')`. It is defined
when `W(R')` embeds in `W(R')[1/p]`, for instance for perfect `R'` of characteristic `p`. -/
noncomputable def map (f : R →+* R') (x : RigidifiedWittLattice p h R ι) :
    RigidifiedWittLattice p h R' ι :=
  x.awayNatCastBaseChange (WittVector.map f) (TruncatedWittVector.map h f)
    (TruncatedWittVector.map_comp_algebraMap h f)

/-- `RigidifiedWittLattice.map` is base change along `W(R) → W(R')` and `W_h(R) → W_h(R')`. -/
theorem map_eq_awayNatCastBaseChange (f : R →+* R') (x : RigidifiedWittLattice p h R ι) :
    x.map f = x.awayNatCastBaseChange (WittVector.map f) (TruncatedWittVector.map h f)
      (TruncatedWittVector.map_comp_algebraMap h f) :=
  (rfl)

/-- The lattice of the image of `x` is the base change of the lattice of `x`. -/
@[simp]
theorem lattice_map (f : R →+* R') (x : RigidifiedWittLattice p h R ι) :
    (x.map f).lattice = x.lattice.awayNatCastBaseChange (WittVector.map f) := by
  rw [map_eq_awayNatCastBaseChange, RigidifiedLattice.lattice_awayNatCastBaseChange]

/-- `RigidifiedWittLattice.map` commutes with the change of trivialization. -/
@[simp]
theorem map_op_smul (f : R →+* R') (γ : GL ι (TruncatedWittVector p h R))
    (x : RigidifiedWittLattice p h R ι) :
    map f (op γ • x) = op (GeneralLinearGroup.map (TruncatedWittVector.map h f) γ) • x.map f := by
  rw [map_eq_awayNatCastBaseChange, map_eq_awayNatCastBaseChange,
    RigidifiedLattice.awayNatCastBaseChange_op_smul]

/-- The image of the rigidified lattice of an invertible matrix `g` over `W(R)[1/p]` is the
rigidified lattice of the image of `g` over `W(R')[1/p]`. -/
@[simp]
theorem map_ofGL [FaithfulSMul (WittVector p R) (Localization.Away (p : WittVector p R))]
    (f : R →+* R') (g : GL ι (Localization.Away (p : WittVector p R))) :
    map (h := h) f (RigidifiedLattice.ofGL _ _ g) = RigidifiedLattice.ofGL _ _
      (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map f)) g) := by
  rw [map_eq_awayNatCastBaseChange, RigidifiedLattice.awayNatCastBaseChange_ofGL]

/-- The map induced by the identity is the identity. -/
@[simp]
theorem map_id [FaithfulSMul (WittVector p R) (Localization.Away (p : WittVector p R))]
    (x : RigidifiedWittLattice p h R ι) :
    x.map (.id R) = x := by
  simpa only [map, WittVector.map_id, TruncatedWittVector.map_id] using
    x.awayNatCastBaseChange_id

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp [FaithfulSMul (WittVector p R'') (Localization.Away (p : WittVector p R''))]
    (f : R →+* R') (g : R' →+* R'')
    (x : RigidifiedWittLattice p h R ι) : x.map (g.comp f) = (x.map f).map g := by
  simpa only [map, WittVector.map_comp, TruncatedWittVector.map_comp] using
    x.awayNatCastBaseChange_comp (h := TruncatedWittVector.map_comp_algebraMap h f)
      (WittVector.map g) (TruncatedWittVector.map h g) (TruncatedWittVector.map_comp_algebraMap h g)

/-- The jet of the image of `x` is the image of the jet of `x`. -/
theorem jet_map [FaithfulSMul (WittVector p R) (Localization.Away (p : WittVector p R))]
    (f : R →+* R') {x : RigidifiedWittLattice p h R ι}
    (hx : x.lattice ≤ ProjectiveLattice.standard _ _ ι)
    (hx' : (x.map f).lattice ≤ ProjectiveLattice.standard _ _ ι) :
    (x.map f).jet hx' = (x.jet hx).map (TruncatedWittVector.map h f) := by
  -- The jet depends on `hx'`, whose type changes with the rewriting.
  revert hx'
  rw [map_eq_awayNatCastBaseChange]
  exact x.jet_awayNatCastBaseChange hx

/-- The map induced by `f : R →+* R'` preserves the rigidified lattices of determinant `p ^ N`. -/
theorem hasDeterminant_lattice_map
    [FaithfulSMul (WittVector p R) (Localization.Away (p : WittVector p R))] (f : R →+* R')
    {x : RigidifiedWittLattice p h R ι} (hx : x.lattice.HasDeterminant ((p : WittVector p R) ^ N)) :
    (x.map f).lattice.HasDeterminant ((p : WittVector p R') ^ N) := by
  simpa using hx.awayNatCastBaseChange (WittVector.map f)

end Map

section Stabilizer

variable [CharP R p] [PerfectRing R p]

variable (p R ι) in
/-- **Finite jets of rigidified Witt vector lattices.** Let `R` be a perfect ring of characteristic
`p` and `N < h`. The lattices in `W(R)[1/p]^ι` of determinant `p ^ N` with a trivialization of their
reduction over `W_h(R)` correspond to the pairs `(A, γ)` of a matrix `A` over `W_h(R)` in the
determinant locus `V_{N,h}` and an element `γ` of `GL ι (W_h(R))` with `A * γ = A`. The pair
`(A, γ)` corresponds to the lattice spanned by the columns of the lift
`A.map TruncatedWittVector.out` of `A`, whose Witt coordinates beyond `h` vanish, with the
trivialization given by these columns changed by `γ`. -/
noncomputable def stabilizerEquiv (hNh : N < h) :
    detLocusStabilizer ι (p : TruncatedWittVector p h R) N ≃
      {x : RigidifiedWittLattice p h R ι //
        x.lattice.HasDeterminant ((p : WittVector p R) ^ N)} :=
  RigidifiedLattice.stabilizerEquiv (WittVector.truncate_surjective p h R)
    (WittVector.ker_truncate h).le WittVector.p_mem_jacobson hNh
    (IsLocalization.Away.algebraMap_isUnit _) (map_natCast _ p) (·.map TruncatedWittVector.out)
    fun A ↦ ext fun i j ↦ TruncatedWittVector.wittVector_truncate_out (A i j)

/-- If `g` is the image over `W(R)[1/p]` of the lift `A.map TruncatedWittVector.out`, then
`stabilizerEquiv` sends `(A, γ)` to the rigidified lattice of `g` changed by `γ`. -/
theorem coe_stabilizerEquiv (hNh : N < h)
    (q : detLocusStabilizer ι (p : TruncatedWittVector p h R) N)
    {g : GL ι (Localization.Away (p : WittVector p R))}
    (hg : (q.val.1.map TruncatedWittVector.out).map (algebraMap _ _) = g.val) :
    (stabilizerEquiv p R ι hNh q).val = op q.val.2 • RigidifiedLattice.ofGL _ _ g := by
  rw [stabilizerEquiv, RigidifiedLattice.coe_stabilizerEquiv _ _ _ hNh _ _ _ _ q hg]

/-- The jet of the rigidified lattice corresponding to `(A, γ)` is `A`. -/
@[simp]
theorem jet_stabilizerEquiv (hNh : N < h)
    (q : detLocusStabilizer ι (p : TruncatedWittVector p h R) N)
    (h' : (stabilizerEquiv p R ι hNh q).val.lattice ≤ ProjectiveLattice.standard _ _ ι) :
    (stabilizerEquiv p R ι hNh q).val.jet h' = q.val.1 :=
  RigidifiedLattice.jet_stabilizerEquiv _ _ _ hNh _ _ _ _ q h'

/-- The matrix component of `stabilizerEquiv` is the jet. -/
@[simp]
theorem stabilizerEquiv_symm_fst (hNh : N < h) (x : {x : RigidifiedWittLattice p h R ι //
      x.lattice.HasDeterminant ((p : WittVector p R) ^ N)}) :
    ((stabilizerEquiv p R ι hNh).symm x).val.1 = x.val.jet x.property.le_standard := by
  rw [stabilizerEquiv, RigidifiedLattice.stabilizerEquiv_symm_fst]

/-- The equivalence `stabilizerEquiv` is natural in the perfect ring `R`. -/
theorem map_stabilizerEquiv [CharP R' p] [PerfectRing R' p] (hNh : N < h) (f : R →+* R')
    (q : detLocusStabilizer ι (p : TruncatedWittVector p h R) N) :
    (stabilizerEquiv p R ι hNh q).val.map f =
      (stabilizerEquiv p R' ι hNh ⟨(q.val.1.map (TruncatedWittVector.map h f),
          GeneralLinearGroup.map (TruncatedWittVector.map h f) q.val.2), by
        simpa using map_mem_detLocusStabilizer (TruncatedWittVector.map h f) q.property⟩).val := by
  have hq : q.val.1.map TruncatedWittVector.out ∈ detLocus ι (p : WittVector p R) N := by
    refine (map_mem_detLocus_iff (WittVector.truncate_surjective p h R)
      (WittVector.ker_truncate h).le WittVector.p_mem_jacobson hNh).mp ?_
    simpa [Function.comp_def] using (mem_detLocusStabilizer_iff.mp q.property).1
  obtain ⟨g, hg⟩ := isUnit_map_of_mem_detLocus
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : WittVector p R)) _) hq
  rw [coe_stabilizerEquiv hNh q hg.symm, coe_stabilizerEquiv hNh _ (g := GeneralLinearGroup.map
    (Localization.awayNatCastMap p (WittVector.map f)) g), map_op_smul, map_ofGL]
  ext i j
  simp [hg]

end Stabilizer

end RigidifiedWittLattice

end TauCeti.AffineGrassmannian
