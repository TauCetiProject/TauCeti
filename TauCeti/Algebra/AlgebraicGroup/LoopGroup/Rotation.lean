/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Jet
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
import TauCeti.Algebra.Polynomial.Idempotent

/-!
# Rotation of positive loops

Let `G = Spec H` be an affine group over a commutative ring `k`, and `L⁺G` its positive loop group,
`L⁺G(R) = G(R⟦t⟧)`. A scalar `c ∈ R` acts on `L⁺G(R)` by `g(t) ↦ g(c t)`. For units `c` this is the
loop rotation. The formula also makes sense for `c = 0`, where it takes `g` to the constant loop
`g(0)`, so the rotations form an action of the multiplicative monoid `𝔸¹` on `L⁺G` which contracts
it to `G`.

Over a field this contraction shows that a closed subgroup of `L⁺G` which is stable under all these
rotations is connected as soon as its subgroup of constant loops is. The subgroup need not be of
finite type, and no smoothness is used.

## Main definitions

* `TauCeti.HopfAlgebra.positiveLoopRotation k H R c`: the endomorphism `g(t) ↦ g(c t)` of `L⁺G(R)`.

## Main results

* `TauCeti.HopfAlgebra.positiveLoopRotation_zero`: rotation by `0` is the retraction onto the
  constant loops.
* `TauCeti.HopfAlgebra.geometricallyConnected_quotient_positiveLoopHopfAlgebra`: a closed subgroup
  of `L⁺G` stable under rotation is geometrically connected if its constant loops are connected.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), for loop groups and the rotation action.
-/

public section

open CategoryTheory WithConv PowerSeries

namespace TauCeti.HopfAlgebra

universe u v

section Rotation

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [_root_.HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- **Rotation of positive loops.** For `c : R`, the endomorphism `g(t) ↦ g(c t)` of
`L⁺G(R) = G(R⟦t⟧)`. The scalar `c` need not be a unit: for `c = 0` it is the retraction of `L⁺G(R)`
onto the constant loops (`positiveLoopRotation_zero`). -/
noncomputable def positiveLoopRotation (c : R) :
    WithConv (H →ₐ[k] R⟦X⟧) →* WithConv (H →ₐ[k] R⟦X⟧) :=
  AlgHom.mapValue ((rescaleAlgHom c).restrictScalars k)

variable {k H R}

/-- The values of the rotated loop `g(c t)` are the rescaled values of `g`. -/
@[simp]
theorem ofConv_positiveLoopRotation_apply (c : R) (g : WithConv (H →ₐ[k] R⟦X⟧)) (h : H) :
    (positiveLoopRotation k H R c g).ofConv h = rescale c (g.ofConv h) := by
  rw [positiveLoopRotation, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, ← coe_rescaleAlgHom, RingHom.coe_coe]

/-- Rotation by `1` is the identity. -/
@[simp]
theorem positiveLoopRotation_one :
    positiveLoopRotation k H R 1 = MonoidHom.id (WithConv (H →ₐ[k] R⟦X⟧)) := by
  ext g h
  simp

/-- Rotation by `0` takes a loop to the constant loop of its value at `t = 0`. -/
theorem positiveLoopRotation_zero :
    positiveLoopRotation k H R 0 =
      (constantPositiveLoop k H R).comp (positiveLoopEvalZero k H R) := by
  ext g h
  simp

/-- Rotation is multiplicative in the scalar. -/
theorem positiveLoopRotation_mul (c d : R) :
    positiveLoopRotation k H R (c * d) =
      (positiveLoopRotation k H R c).comp (positiveLoopRotation k H R d) := by
  ext g h : 4
  simp [rescale_rescale, mul_comm]

/-- Constant loops are invariant under rotation. -/
@[simp]
theorem positiveLoopRotation_constantPositiveLoop (c : R) (g : WithConv (H →ₐ[k] R)) :
    positiveLoopRotation k H R c (constantPositiveLoop k H R g) =
      constantPositiveLoop k H R g := by
  ext h n
  rw [ofConv_positiveLoopRotation_apply, ofConv_constantPositiveLoop_apply, coeff_rescale, coeff_C]
  split_ifs with hn <;> simp [hn]

/-- Rotation does not change the value of a loop at `t = 0`. -/
@[simp]
theorem positiveLoopEvalZero_positiveLoopRotation (c : R) (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    positiveLoopEvalZero k H R (positiveLoopRotation k H R c g) = positiveLoopEvalZero k H R g := by
  ext h
  rw [ofConv_positiveLoopEvalZero_apply, ofConv_positiveLoopEvalZero_apply,
    ofConv_positiveLoopRotation_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero,
    one_mul, coeff_zero_eq_constantCoeff_apply]

/-- **Naturality of rotation in `R`.** A map `φ : R →ₐ[k] S` takes `g(c t)` to the rotation of the
image of `g` by `φ c`. -/
theorem positiveLoopRotation_naturality {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (c : R) (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    positiveLoopRotation k H S (φ c) (AlgHom.mapValue (PowerSeries.mapAlgHom φ) g) =
      AlgHom.mapValue (PowerSeries.mapAlgHom φ) (positiveLoopRotation k H R c g) := by
  ext h
  simp [AlgHom.mapValue_apply, PowerSeries.mapAlgHom_apply]

end Rotation

section Connected

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]

variable (I : HopfIdeal k (CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H)))

/-- The coordinate ring of the closed subgroup of `L⁺G` cut out by `I`. -/
private noncomputable abbrev subgroupAlgebra : CommHopfAlgCat.{u} k :=
  CommHopfAlgCat.quotient (.of k (positiveLoopHopfAlgebra k H)) I

/-- The universal positive loop in the closed subgroup of `L⁺G` cut out by `I`. -/
private noncomputable def universalLoop : WithConv (H →ₐ[k] (subgroupAlgebra I)⟦X⟧) :=
  positiveLoopPointsMulEquiv k H _
    (CommHopfAlgCat.universalPoint (.of k (positiveLoopHopfAlgebra k H)) I)

variable {I} {R : Type u} [CommRing R] [Algebra k R]

/-- The positive loops in the subgroup cut out by `I` are the images of the universal one. -/
private theorem mem_iff_exists_mapValue_universalLoop_eq {q : points
      (H := CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H)) (.of k R)} :
    q ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k (positiveLoopHopfAlgebra k H)) I (.of k R) ↔
      ∃ r : subgroupAlgebra I →ₐ[k] R,
        AlgHom.mapValue (PowerSeries.mapAlgHom r) (universalLoop I) =
          positiveLoopPointsMulEquiv k H R q := by
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_exists_mapValue_universalPoint
    _ I (.of k R) q).trans (exists_congr fun r ↦ ?_)
  rw [universalLoop, ← positiveLoopPointsMulEquiv_naturality]
  exact (positiveLoopPointsMulEquiv k H R).injective.eq_iff.symm

/-- An algebra map out of the coordinate ring is determined by the image of the universal loop. -/
private theorem algHom_ext_universalLoop {r s : subgroupAlgebra I →ₐ[k] R}
    (h : AlgHom.mapValue (PowerSeries.mapAlgHom r) (universalLoop I) =
      AlgHom.mapValue (PowerSeries.mapAlgHom s) (universalLoop I)) : r = s := by
  rw [universalLoop, ← positiveLoopPointsMulEquiv_naturality,
    ← positiveLoopPointsMulEquiv_naturality] at h
  have h' := (positiveLoopPointsMulEquiv k H R).injective h
  refine AlgHom.ext fun b ↦ ?_
  obtain ⟨b, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective _ I b
  simp only [AlgHom.mapValue_apply, CommHopfAlgCat.ofConv_universalPoint] at h'
  exact congr(($h').ofConv b)

/-- If `a` is given by the rotation `u(X t)` of a loop `u` over `B[X]`, then its value at `X = c`
is given by `u(c t)`. -/
private theorem mapValue_aeval_comp_eq_positiveLoopRotation {B : Type u} [CommRing B] [Algebra k B]
    {u : WithConv (H →ₐ[k] B⟦X⟧)} {a : B →ₐ[k] Polynomial B}
    (ha : AlgHom.mapValue (PowerSeries.mapAlgHom a) u =
      positiveLoopRotation k H (Polynomial B) .X
        (AlgHom.mapValue (PowerSeries.mapAlgHom Polynomial.CAlgHom) u)) (c : B) :
    AlgHom.mapValue (PowerSeries.mapAlgHom
      (((Polynomial.aeval c).restrictScalars k).comp a)) u = positiveLoopRotation k H B c u := by
  have h : ((Polynomial.aeval c).restrictScalars k).comp (Polynomial.CAlgHom (R := k) (A := B)) =
      AlgHom.id k B := by
    ext b
    simp
  rw [PowerSeries.mapAlgHom_comp, AlgHom.mapValue_comp, MonoidHom.comp_apply, ha,
    ← positiveLoopRotation_naturality, ← MonoidHom.comp_apply (AlgHom.mapValue _),
    ← AlgHom.mapValue_comp, ← PowerSeries.mapAlgHom_comp, h, PowerSeries.mapAlgHom_id,
    AlgHom.mapValue_id]
  simp

/-- **Connectedness of rotation-stable subgroups of `L⁺G`.** Let `S` be a closed subgroup of the
positive loop group, cut out by the Hopf ideal `I`, which is stable under the rotations
`g(t) ↦ g(c t)` for all scalars `c`, including `0`. If the constant loops in `S` form a closed
subgroup of `G`, cut out by `J`, with connected spectrum, then `S` is geometrically connected: the
rotations contract it to its constant loops. -/
theorem geometricallyConnected_quotient_positiveLoopHopfAlgebra
    (I : HopfIdeal k (CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H))) (J : HopfIdeal k H)
    [ConnectedSpace (PrimeSpectrum (H ⧸ J.toIdeal))]
    (S : ∀ (R : Type u) [CommRing R] [Algebra k R], Subgroup (WithConv (H →ₐ[k] R⟦X⟧)))
    (hS : ∀ (R : Type u) [CommRing R] [Algebra k R]
      (g : (points (H := CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H))) (.of k R)),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k (positiveLoopHopfAlgebra k H)) I (.of k R) ↔
        positiveLoopPointsMulEquiv k H R g ∈ S R)
    (hrot : ∀ (R : Type u) [CommRing R] [Algebra k R] (c : R), ∀ g ∈ S R,
      positiveLoopRotation k H R c g ∈ S R)
    (hconst : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : WithConv (H →ₐ[k] R)),
      constantPositiveLoop k H R g ∈ S R ↔
        g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (.of k R)) :
    geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient (.of k _) I) := by
  let B := subgroupAlgebra I
  let C := CommHopfAlgCat.quotient (.of k H) J
  let u : WithConv (H →ₐ[k] B⟦X⟧) := universalLoop I
  -- Algebra maps out of the coordinate ring `B` of `S` are the elements of `S`.
  have hmem {R : Type u} [CommRing R] [Algebra k R] {g} :
      g ∈ S R ↔ ∃ r : B →ₐ[k] R, AlgHom.mapValue (PowerSeries.mapAlgHom r) u = g := by
    obtain ⟨q, rfl⟩ := (positiveLoopPointsMulEquiv k H R).surjective g
    exact (hS R q).symm.trans mem_iff_exists_mapValue_universalLoop_eq
  -- The contraction `u(X t)` over `B[X]`.
  obtain ⟨a, ha⟩ := hmem.mp (hrot (Polynomial B) .X _
    (hmem.mpr ⟨Polynomial.CAlgHom, rfl⟩))
  -- Its value at `X = 0` is the constant loop of `u(0)`, which factors through `C`.
  have h0 : positiveLoopEvalZero k H B u ∈
      CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (.of k B) := by
    rw [← hconst, ← MonoidHom.comp_apply, ← positiveLoopRotation_zero]
    exact hrot B 0 u (hmem.mpr ⟨.id k B, by rw [PowerSeries.mapAlgHom_id, AlgHom.mapValue_id]; rfl⟩)
  obtain ⟨θ, hθ⟩ := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_exists_mapValue_universalPoint
    (.of k H) J _ _).mp h0
  obtain ⟨π, hπ⟩ := hmem.mp ((hconst C _).mpr
    (CommHopfAlgCat.universalPoint_mem_quotientPointsSubgroup (.of k H) J))
  have h₁ : ((Polynomial.aeval (1 : B)).restrictScalars k).comp a = AlgHom.id k B :=
    algHom_ext_universalLoop <| by
      rw [mapValue_aeval_comp_eq_positiveLoopRotation ha, positiveLoopRotation_one,
        PowerSeries.mapAlgHom_id, AlgHom.mapValue_id]
  have h₀ : ((Polynomial.aeval (0 : B)).restrictScalars k).comp a = θ.comp π :=
    algHom_ext_universalLoop <| by
      rw [mapValue_aeval_comp_eq_positiveLoopRotation ha, positiveLoopRotation_zero,
        MonoidHom.comp_apply, ← hθ, constantPositiveLoop_naturality, ← hπ,
        PowerSeries.mapAlgHom_comp, AlgHom.mapValue_comp, MonoidHom.comp_apply]
  have : ConnectedSpace (PrimeSpectrum B) :=
    connectedSpace_primeSpectrum_of_polynomial_contraction a.toRingHom π.toRingHom θ.toRingHom
      (fun b ↦ by simpa [Polynomial.aeval_def] using congr($h₁ b))
      (fun b ↦ by simpa [Polynomial.aeval_def] using congr($h₀ b))
  exact .of_connectedSpace k B

end Connected

end TauCeti.HopfAlgebra
