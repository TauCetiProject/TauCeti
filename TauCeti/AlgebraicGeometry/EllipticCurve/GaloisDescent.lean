/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.FieldTheory.Galois.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic

/-!
# Galois descent for Weierstrass curve data

Let `L/K` be a quadratic extension. Data attached to a Weierstrass curve over `L` and fixed by a
nontrivial `σ ∈ Gal(L/K)` descends to `K`, because an element of `L` fixed by `σ` is already in
`K` (`Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self`). No separability is
assumed: the existence of `σ` already makes `L/K` Galois. Two descent results are proved here:

* `WeierstrassCurve.VariableChange.exists_baseChange_eq_of_map_eq`: an admissible change of
  variables over `L` fixed by `σ` is the base change of one over `K`;
* `WeierstrassCurve.Affine.Point.exists_baseChange_eq_of_map_eq`: an affine point of `W` over
  `L` fixed by `σ` is the base change of a point over `K`.

Both are stated with `σ` an explicit nontrivial automorphism rather than a quantifier over
`Gal(L/K)`: for a quadratic extension the two are equivalent, and the consumers have a
distinguished `σ` in hand.

For an arbitrary Galois extension `L/K`, possibly infinite, the same argument with Mathlib's
`InfiniteGalois.mem_range_algebraMap_iff_fixed` in place of the quadratic fixed-point lemma
describes curves, changes of variables and points:
`WeierstrassCurve.mem_range_baseChange_iff_fixed`,
`WeierstrassCurve.VariableChange.mem_range_baseChange_iff_fixed` and
`WeierstrassCurve.Affine.Point.mem_range_baseChange_iff_fixed` say that such data over `L` is the
base change of data over `K` exactly when every automorphism of `L/K` fixes it, and
`WeierstrassCurve.Affine.Point.mem_range_mapAlong_iff_fixed` is the criterion for points of a curve
over `K` in terms of the transport of points along `K → L`. The quadratic
results for changes of variables and for points are derived from these general criteria.

These are the descent steps for quadratic twists: the twist point isomorphism and the
classification of twists both descend `L`-data fixed by the Galois action to `K`-data.

Adapted from the FLT project (`ImperialCollegeLondon/FLT`,
`FLT/Mathlib/AlgebraicGeometry/EllipticCurve/GaloisDescent.lean` at
`bc2fe8ff7396`, FLT PR #1088, Apache 2.0). That file's own header reads
`Authors: Kevin Buzzard, Michael Stoll, Claude`; following this repository's convention for
adapted material, the upstream authorship is credited here rather than in the copyright header.
The general change-of-variables descent proof adapts the same coefficient reconstruction.
Ported against Mathlib's own `VariableChange.baseChange` and `Affine.Point.baseChange` rather
than the source's complements to them.
-/

public section

open Algebra.IsQuadraticExtension

namespace WeierstrassCurve

open scoped WeierstrassCurve.Affine

section Galois

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- **Galois descent for Weierstrass curves.** For a Galois extension `L/K`, possibly infinite, a
Weierstrass curve over `L` is the base change of one over `K` exactly when every
`K`-automorphism of `L` fixes its coefficients. -/
theorem mem_range_baseChange_iff_fixed (W : WeierstrassCurve L) :
    W ∈ Set.range (fun V : WeierstrassCurve K ↦ V⁄L) ↔
      ∀ σ : L ≃ₐ[K] L, W.map (σ : L →+* L) = W := by
  constructor
  · rintro ⟨V, rfl⟩ σ
    exact map_baseChange V (σ : L →ₐ[K] L)
  · intro h
    have mem (f : WeierstrassCurve L → L) (hf : ∀ σ : L ≃ₐ[K] L, f (W.map σ) = σ (f W)) :
        f W ∈ Set.range (algebraMap K L) :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ by rw [← hf, h]
    obtain ⟨a₁, ha₁⟩ := mem a₁ fun _ ↦ map_a₁ ..
    obtain ⟨a₂, ha₂⟩ := mem a₂ fun _ ↦ map_a₂ ..
    obtain ⟨a₃, ha₃⟩ := mem a₃ fun _ ↦ map_a₃ ..
    obtain ⟨a₄, ha₄⟩ := mem a₄ fun _ ↦ map_a₄ ..
    obtain ⟨a₆, ha₆⟩ := mem a₆ fun _ ↦ map_a₆ ..
    exact ⟨⟨a₁, a₂, a₃, a₄, a₆⟩, WeierstrassCurve.ext ha₁ ha₂ ha₃ ha₄ ha₆⟩

namespace VariableChange

/-- Over a possibly infinite Galois extension, a change of variables descends precisely
when all its Galois conjugates agree with it. -/
theorem mem_range_baseChange_iff_fixed (C : VariableChange L) :
    C ∈ Set.range (fun D : VariableChange K ↦ D.baseChange L) ↔
      ∀ σ : Gal(L/K), C.map (σ : L →+* L) = C := by
  constructor
  · rintro ⟨D, rfl⟩ σ
    exact D.map_baseChange (σ : L →ₐ[K] L)
  · intro h
    have fixed (f : VariableChange L → L)
        (hf : ∀ σ : Gal(L/K), f (C.map σ) = σ (f C)) :
        f C ∈ Set.range (algebraMap K L) :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ by rw [← hf, h]
    -- `map` applies σ coefficientwise; the unit coefficient coerces via `Units.map`.
    exact (VariableChange.mem_range_baseChange_iff C).2
      ⟨fixed (fun D ↦ (D.u : L)) fun _ ↦ rfl,
        fixed VariableChange.r fun _ ↦ rfl,
        fixed VariableChange.s fun _ ↦ rfl,
        fixed VariableChange.t fun _ ↦ rfl⟩

end VariableChange

namespace Affine.Point

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R} [Algebra R K] [Algebra R L]
  [IsScalarTower R K L] [DecidableEq K] [DecidableEq L]

/-- **Galois descent for points.** For a Galois extension `L/K`, possibly infinite, a point of `W`
over `L` is the base change of a point over `K` exactly when every `K`-automorphism of `L` fixes
it. -/
theorem mem_range_baseChange_iff_fixed (P : (W⁄L).toAffine.Point) :
    P ∈ Set.range (baseChange (W' := W) K L) ↔ ∀ σ : Gal(L/K), map σ.toAlgHom P = P := by
  have h (x : L) : x ∈ Set.range (Algebra.ofId K L) ↔ ∀ σ : Gal(L/K), σ x = x := by
    simpa using InfiniteGalois.mem_range_algebraMap_iff_fixed x
  simp only [Set.mem_range, exists_map_eq_iff, h, map_eq_self_iff, forall_and,
    AlgEquiv.toAlgHom_apply]

omit [DecidableEq K] in
/-- **Galois descent for points, in terms of `Affine.Point.mapAlong`.** For a curve `V` over `K` and
a Galois extension `L/K`, possibly infinite, a point of `V` over `L` is the transport of a point of
`V` exactly when every `K`-automorphism of `L` fixes it. -/
theorem mem_range_mapAlong_iff_fixed {V : WeierstrassCurve K} (P : (V⁄L).toAffine.Point) :
    P ∈ Set.range (mapAlong (W := V) (algebraMap K L) (algebraMap K L).injective) ↔
      ∀ σ : Gal(L/K), map σ.toAlgHom P = P := by
  classical
  rw [← mem_range_baseChange_iff_fixed]
  -- The points of `V` are those of `V⁄K`, since `V⁄K` unfolds to `V`.
  exact exists_congr fun Q ↦ by rw [mapAlong_eq_map]; rfl

end Affine.Point

end Galois

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
variable [Algebra.IsQuadraticExtension K L]

namespace VariableChange

/-- **Galois descent for changes of variables.** A change of variables over `L` fixed by the
nontrivial `σ ∈ Gal(L/K)` has all its coefficients in `K`, so it is the base change of a change
of variables over `K`. -/
lemma exists_baseChange_eq_of_map_eq {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {C : VariableChange L}
    (hCinv : C.map σ.toAlgHom.toRingHom = C) : ∃ CK : VariableChange K, CK.baseChange L = C := by
  have := isGalois_of_algEquiv_ne_one K L hσ
  refine Set.mem_range.mp ((mem_range_baseChange_iff_fixed C).2 ?_)
  intro τ
  rcases algEquiv_eq_one_or_eq K L hσ τ with rfl | rfl
  · simp [AlgEquiv.aut_one]
  · exact hCinv

end VariableChange

namespace Affine.Point

/-- **Galois descent for points.** A point of `W(L)` fixed by the nontrivial `σ ∈ Gal(L/K)`
(hence, as `[L : K] = 2`, by all of `Gal(L/K)`) is the base change of a point of `W(K)`: its
coordinates, being fixed by `σ`, lie in `K`. -/
theorem exists_baseChange_eq_of_map_eq [DecidableEq K] [DecidableEq L]
    {W : WeierstrassCurve K} {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {R : (W⁄L).Point}
    (hR : Affine.Point.map σ.toAlgHom R = R) :
    ∃ Q : (W⁄K).Point, Affine.Point.baseChange K L Q = R := by
  have := isGalois_of_algEquiv_ne_one K L hσ
  refine Set.mem_range.mp ((mem_range_baseChange_iff_fixed R).2 fun τ ↦ ?_)
  rcases algEquiv_eq_one_or_eq K L hσ τ with rfl | rfl
  · simp [Affine.Point.map_eq_self_iff, AlgEquiv.toAlgHom_apply]
  · exact hR

end Affine.Point

end WeierstrassCurve

end
