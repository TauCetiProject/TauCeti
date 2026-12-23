/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Charted
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover

/-!
# Points of a quasi-compact scheme on comparable rings come from one affine

Let `k` be an algebra over a commutative ring `R` and `Y` a scheme over `Spec R` whose underlying
space is compact, for instance a scheme proper over `Spec R`. Call a ring `C` *comparable* if for
any two elements `a, b` of `C` there is an idempotent `e` with `a ∣ e b` and `b ∣ (1 - e) a`; test
rings are comparable. Then there are a `k`-algebra `B` and a point `y` of `Y` with values in `B`
such that every point of `Y` with values in a comparable `k`-algebra `C` is the image of `y` under
some map of `k`-algebras `B ⟶ C`
(`TauCeti.CommAlgCat.exists_forall_exists_map_eq_of_compactSpace`). So the points of `Y` on
`k`-algebras are covered by one affine along every functor to comparable `k`-algebras.

The algebra `B` is `k ⊗_R T`, where `a : Spec T ⟶ Y` is the morphism from the disjoint union of a
finite affine open cover through which every point with values in a comparable ring factors
(`AlgebraicGeometry.Scheme.exists_locallyOfFiniteType_forall_factors`). A point over `Spec R`
factors through `a` by a map `T → C` of `R`-algebras, which extends to `k ⊗_R T`.

## Main results

* `TauCeti.CommAlgCat.exists_forall_exists_map_eq_of_compactSpace`: the points of a scheme with
  compact underlying space, on comparable `k`-algebras, are the images of one point.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean` (`New.Variety.isAffinelyCovered_algPointsOf`).
There the scheme is proper and the cover is taken for its base change to `k`; here the cover of
`Y` itself is tensored with `k`, and compactness of `Y` suffices.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace TauCeti.CommAlgCat

variable {R k : Type u} [CommRing R] [CommRing k] [Algebra R k]

/-- **Points on comparable rings come from one affine.** Let `Y` be a scheme over `Spec R` with
compact underlying space, for instance a proper one. There are a `k`-algebra `B` and a point `y` of
`Y` with values in `B` such that, for every `k`-algebra `C` in which for any two elements `a, b`
there is an idempotent `e` with `a ∣ e b` and `b ∣ (1 - e) a`, every point of `Y` with values in
`C` is the image of `y` under some map of `k`-algebras `B ⟶ C`. -/
theorem exists_forall_exists_map_eq_of_compactSpace (Y : Over (Spec (CommRingCat.of R)))
    [CompactSpace Y.left] :
    ∃ (B : _root_.CommAlgCat.{u} k) (y : (opOp _ ⋙ (algPointsFunctor R k).obj Y).obj B),
      ∀ C : _root_.CommAlgCat.{u} k,
        (∀ a b : C, ∃ e : C, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a) →
        ∀ x : (opOp _ ⋙ (algPointsFunctor R k).obj Y).obj C,
          ∃ φ : B ⟶ C, (opOp _ ⋙ (algPointsFunctor R k).obj Y).map φ y = x := by
  obtain ⟨T, a, -, ha⟩ := Y.left.exists_locallyOfFiniteType_forall_factors
  -- The structure map of `Spec T` over `Spec R` is `Spec` of a ring map `ρ : R → T`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CommRingCat.of R ⟶ T, Spec.map ρ = a ≫ Y.hom :=
    ⟨Spec.preimage (a ≫ Y.hom), Spec.map_preimage _⟩
  let : Algebra R T := ρ.hom.toAlgebra
  -- `y` is the composite `Spec (k ⊗_R T) ⟶ Spec T ⟶ Y`, a point over `Spec R`.
  have hy : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      T →ₐ[R] k ⊗[R] T).toRingHom) ≫ a ≫ Y.hom =
        Spec.map (CommRingCat.ofHom (algebraMap R (k ⊗[R] T))) := by
    rw [← hρ, ← Spec.map_comp]
    congr 1
    ext r
    exact (Algebra.TensorProduct.algebraMap_apply' r).symm
  refine ⟨_root_.CommAlgCat.of k (k ⊗[R] T), Over.homMk (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : T →ₐ[R] k ⊗[R] T).toRingHom) ≫ a) hy,
    fun C hC x ↦ ?_⟩
  let : Algebra R C := Algebra.compHom C (algebraMap R k)
  have : IsScalarTower R k C := .of_algebraMap_eq' rfl
  -- The point `x` factors through `a` along a ring map `u : T → C`, which is `R`-linear.
  obtain ⟨u, hu⟩ := ha (CommRingCat.of C) hC x.left
  have hu_alg (r : R) : u (algebraMap R T r) = algebraMap R C r := by
    have h : ρ ≫ u = CommRingCat.ofHom (algebraMap R C) :=
      Spec.map_injective (by rw [Spec.map_comp, hρ, ← Category.assoc, hu]; exact Over.w x)
    exact congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of C ↦ g r) h
  let v : T →ₐ[R] C := { u.hom with commutes' := hu_alg }
  refine ⟨_root_.CommAlgCat.ofHom (AlgHom.liftEquiv R k T C v), Over.OverMorphism.ext ?_⟩
  -- On underlying schemes, `y` followed by `Spec` of the extension of `v` is `Spec u ≫ a`.
  -- The scheme map underlying `algSpec` of an algebra map is `Spec.map` of its ring map
  -- (`TauCeti.algSpec_map_left_ofAlgHom`); `change` states this for the algebras restricted to
  -- `R`, which `rw` cannot reach through the restriction of scalars.
  change -- the definitional unfolding of `algSpec` explained above
    Spec.map (CommRingCat.ofHom ((AlgHom.liftEquiv R k T C v).restrictScalars R).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        T →ₐ[R] k ⊗[R] T).toRingHom) ≫ a = x.left
  rw [← hu, ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext t
  simp [v]

end TauCeti.CommAlgCat
