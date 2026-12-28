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
import TauCeti.RingTheory.Idempotents.Connected.Polynomial

/-!
# Rescaling positive loops

Let `G = Spec H` be an affine group over a commutative ring `k`, and `L⁺G` its positive loop group,
`L⁺G(R) = G(R⟦t⟧)`. A scalar `c ∈ R` acts on `L⁺G(R)` by `g(t) ↦ g(c t)`. For units `c` this is the
loop rotation. The formula also makes sense for `c = 0`, where it takes `g` to the constant loop
`g(0)`, so these rescalings form an action of the multiplicative monoid `𝔸¹` on `L⁺G` which
contracts it to `G`.

Over a field this contraction shows that a closed subgroup of `L⁺G` which is stable under all
rescalings is connected as soon as its subgroup of constant loops is. The subgroup need not be of
finite type, and no smoothness is used.

## Main definitions

* `TauCeti.HopfAlgebra.positiveLoopRescale k H R c`: the endomorphism `g(t) ↦ g(c t)` of `L⁺G(R)`.

## Main results

* `TauCeti.HopfAlgebra.positiveLoopRescale_zero`: rescaling by `0` is the retraction onto the
  constant loops.
* `geometricallyConnectedCommHopfAlgProperty_quotient_of_positiveLoopRescale_mem`:
  a closed subgroup of `L⁺G` stable under rescaling is geometrically connected if its constant loops
  are connected.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), for loop groups and the rotation action.
-/

public section

open CategoryTheory WithConv PowerSeries

namespace TauCeti.HopfAlgebra

universe u v

section Rescale

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [_root_.HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- **Rescaling positive loops.** For `c : R`, the endomorphism `g(t) ↦ g(c t)` of
`L⁺G(R) = G(R⟦t⟧)`. For a unit `c` it is the rotation of loops by `c`. For `c = 0` it is
the retraction of `L⁺G(R)` onto the constant loops (`positiveLoopRescale_zero`). -/
noncomputable def positiveLoopRescale (c : R) :
    WithConv (H →ₐ[k] R⟦X⟧) →* WithConv (H →ₐ[k] R⟦X⟧) :=
  AlgHom.mapValue ((rescaleAlgHom c).restrictScalars k)

variable {k H R}

/-- The values of the loop `g(c t)` are the rescaled values of `g`. -/
@[simp]
theorem ofConv_positiveLoopRescale_apply (c : R) (g : WithConv (H →ₐ[k] R⟦X⟧)) (h : H) :
    (positiveLoopRescale k H R c g).ofConv h = rescale c (g.ofConv h) := by
  rw [positiveLoopRescale, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, ← coe_rescaleAlgHom, RingHom.coe_coe]

/-- Rescaling by `1` is the identity. -/
@[simp]
theorem positiveLoopRescale_one :
    positiveLoopRescale k H R 1 = MonoidHom.id (WithConv (H →ₐ[k] R⟦X⟧)) := by
  ext g h
  simp

/-- Rescaling by `0` takes a loop to the constant loop of its value at `t = 0`. -/
theorem positiveLoopRescale_zero :
    positiveLoopRescale k H R 0 =
      (constantPositiveLoop k H R).comp (positiveLoopEvalZero k H R) := by
  ext g h
  simp

/-- Rescaling is multiplicative in the scalar. -/
theorem positiveLoopRescale_mul (c d : R) :
    positiveLoopRescale k H R (c * d) =
      (positiveLoopRescale k H R c).comp (positiveLoopRescale k H R d) := by
  ext g h : 4
  simp [rescale_rescale, mul_comm]

/-- Constant loops are invariant under rescaling. -/
@[simp]
theorem positiveLoopRescale_constantPositiveLoop (c : R) (g : WithConv (H →ₐ[k] R)) :
    positiveLoopRescale k H R c (constantPositiveLoop k H R g) =
      constantPositiveLoop k H R g := by
  ext h n
  rw [ofConv_positiveLoopRescale_apply, ofConv_constantPositiveLoop_apply, coeff_rescale, coeff_C]
  split_ifs with hn <;> simp [hn]

/-- Rescaling does not change the value of a loop at `t = 0`. -/
@[simp]
theorem positiveLoopEvalZero_positiveLoopRescale (c : R) (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    positiveLoopEvalZero k H R (positiveLoopRescale k H R c g) = positiveLoopEvalZero k H R g := by
  ext h
  rw [ofConv_positiveLoopEvalZero_apply, ofConv_positiveLoopEvalZero_apply,
    ofConv_positiveLoopRescale_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero,
    one_mul, coeff_zero_eq_constantCoeff_apply]

/-- **Naturality of rescaling in `R`.** A map `φ : R →ₐ[k] S` takes `g(c t)` to the rescaling by
`φ c` of the image of `g`. -/
theorem positiveLoopRescale_naturality {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (c : R) (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    positiveLoopRescale k H S (φ c) (AlgHom.mapValue (PowerSeries.mapAlgHom φ) g) =
      AlgHom.mapValue (PowerSeries.mapAlgHom φ) (positiveLoopRescale k H R c g) := by
  ext h
  simp [AlgHom.mapValue_apply, PowerSeries.mapAlgHom_apply]

end Rescale

section Connected

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]

variable (I : HopfIdeal k (CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H)))

/-- The coordinate ring of the closed subgroup of `L⁺G` cut out by `I`. -/
private noncomputable abbrev subgroupAlgebra : CommHopfAlgCat.{u} k :=
  CommHopfAlgCat.quotient (.of k (positiveLoopHopfAlgebra k H)) I

/-- The image of the universal positive loop over the coordinate ring of the closed subgroup of
`L⁺G` cut out by `I`. -/
private noncomputable def universalLoop : WithConv (H →ₐ[k] (subgroupAlgebra I)⟦X⟧) :=
  AlgHom.mapValue (PowerSeries.mapAlgHom
    (CommHopfAlgCat.universalPoint (.of k (positiveLoopHopfAlgebra k H)) I).ofConv)
      (universalPositiveLoop k H)

/-- The universal loop of the subgroup cut out by `I` is attached to its universal point. -/
private theorem universalLoop_eq : universalLoop I = positiveLoopPointsMulEquiv k H _
    (CommHopfAlgCat.universalPoint (.of k (positiveLoopHopfAlgebra k H)) I) :=
  mapValue_universalPositiveLoop _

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
  rw [universalLoop_eq, ← positiveLoopPointsMulEquiv_naturality]
  exact (positiveLoopPointsMulEquiv k H R).injective.eq_iff.symm

/-- An algebra map out of the coordinate ring is determined by the image of the universal loop. -/
private theorem algHom_ext_universalLoop {r s : subgroupAlgebra I →ₐ[k] R}
    (h : AlgHom.mapValue (PowerSeries.mapAlgHom r) (universalLoop I) =
      AlgHom.mapValue (PowerSeries.mapAlgHom s) (universalLoop I)) : r = s := by
  rw [universalLoop_eq, ← positiveLoopPointsMulEquiv_naturality,
    ← positiveLoopPointsMulEquiv_naturality] at h
  have h' := (positiveLoopPointsMulEquiv k H R).injective h
  refine AlgHom.ext fun b ↦ ?_
  obtain ⟨b, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective _ I b
  simp only [AlgHom.mapValue_apply, CommHopfAlgCat.ofConv_universalPoint] at h'
  exact congr(($h').ofConv b)

/-- If `a` is given by the rescaling `u(X t)` of a loop `u` over `B[X]`, then its value at `X = c`
is given by `u(c t)`. -/
private theorem mapValue_aeval_comp_eq_positiveLoopRescale {B : Type u} [CommRing B] [Algebra k B]
    {u : WithConv (H →ₐ[k] B⟦X⟧)} {a : B →ₐ[k] Polynomial B}
    (ha : AlgHom.mapValue (PowerSeries.mapAlgHom a) u =
      positiveLoopRescale k H (Polynomial B) .X
        (AlgHom.mapValue (PowerSeries.mapAlgHom Polynomial.CAlgHom) u)) (c : B) :
    AlgHom.mapValue (PowerSeries.mapAlgHom
      (((Polynomial.aeval c).restrictScalars k).comp a)) u = positiveLoopRescale k H B c u := by
  have h : ((Polynomial.aeval c).restrictScalars k).comp (Polynomial.CAlgHom (R := k) (A := B)) =
      AlgHom.id k B := by
    ext b
    simp
  rw [PowerSeries.mapAlgHom_comp, AlgHom.mapValue_comp, MonoidHom.comp_apply, ha,
    ← positiveLoopRescale_naturality, ← MonoidHom.comp_apply (AlgHom.mapValue _),
    ← AlgHom.mapValue_comp, ← PowerSeries.mapAlgHom_comp, h, PowerSeries.mapAlgHom_id,
    AlgHom.mapValue_id]
  simp

/-- **Connectedness of rescaling-stable subgroups of `L⁺G`.** Let `S` be a closed subgroup of the
positive loop group, cut out by the Hopf ideal `I`, which is stable under the rescalings
`g(t) ↦ g(c t)` for all scalars `c`, including `0`. If the constant loops in `S` form a closed
subgroup of `G`, cut out by `J`, with connected spectrum, then `S` is geometrically connected: the
rescalings contract it to its constant loops. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_of_positiveLoopRescale_mem
    (I : HopfIdeal k (CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H))) (J : HopfIdeal k H)
    [ConnectedSpace (PrimeSpectrum (H ⧸ J.toIdeal))]
    (S : ∀ (R : Type u) [CommRing R] [Algebra k R], Subgroup (WithConv (H →ₐ[k] R⟦X⟧)))
    (hS : ∀ (R : Type u) [CommRing R] [Algebra k R]
      (g : (points (H := CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H))) (.of k R)),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k (positiveLoopHopfAlgebra k H)) I (.of k R) ↔
        positiveLoopPointsMulEquiv k H R g ∈ S R)
    (hrescale : ∀ (R : Type u) [CommRing R] [Algebra k R] (c : R), ∀ g ∈ S R,
      positiveLoopRescale k H R c g ∈ S R)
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
  obtain ⟨a, ha⟩ := hmem.mp (hrescale (Polynomial B) .X _
    (hmem.mpr ⟨Polynomial.CAlgHom, rfl⟩))
  -- Its value at `X = 0` is the constant loop of `u(0)`, which factors through `C`.
  have h0 : positiveLoopEvalZero k H B u ∈
      CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (.of k B) := by
    rw [← hconst, ← MonoidHom.comp_apply, ← positiveLoopRescale_zero]
    exact hrescale B 0 u (hmem.mpr ⟨.id k B, by
      rw [PowerSeries.mapAlgHom_id, AlgHom.mapValue_id, MonoidHom.id_apply]⟩)
  obtain ⟨θ, hθ⟩ := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_exists_mapValue_universalPoint
    (.of k H) J _ _).mp h0
  obtain ⟨π, hπ⟩ := hmem.mp ((hconst C _).mpr
    (CommHopfAlgCat.universalPoint_mem_quotientPointsSubgroup (.of k H) J))
  have h₁ : ((Polynomial.aeval (1 : B)).restrictScalars k).comp a = AlgHom.id k B :=
    algHom_ext_universalLoop <| by
      rw [mapValue_aeval_comp_eq_positiveLoopRescale ha, positiveLoopRescale_one,
        PowerSeries.mapAlgHom_id, AlgHom.mapValue_id]
  have h₀ : ((Polynomial.aeval (0 : B)).restrictScalars k).comp a = θ.comp π :=
    algHom_ext_universalLoop <| by
      rw [mapValue_aeval_comp_eq_positiveLoopRescale ha, positiveLoopRescale_zero,
        MonoidHom.comp_apply, ← hθ, constantPositiveLoop_naturality, ← hπ,
        PowerSeries.mapAlgHom_comp, AlgHom.mapValue_comp, MonoidHom.comp_apply]
  have : ConnectedSpace (PrimeSpectrum B) :=
    connectedSpace_primeSpectrum_of_polynomial_contraction a.toRingHom π.toRingHom θ.toRingHom
      (fun b ↦ by simpa [Polynomial.aeval_def] using congr($h₁ b))
      (fun b ↦ by simpa [Polynomial.aeval_def] using congr($h₀ b))
  exact .of_connectedSpace k B

end Connected

end TauCeti.HopfAlgebra
