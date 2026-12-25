/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.SimpleRing.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Base change of linear independence of coordinate vectors

A family of coordinate vectors over a field `K` is linearly independent exactly when its image under
`algebraMap K S` is linearly independent over `S`, for any nontrivial `K`-algebra `S`. For finitely
many coordinates this holds more generally whenever `S` is a commutative, flat and faithful algebra
over a commutative semiring `K`. Mathlib's `linearIndependent_algebraMap_comp_iff`
proves this for a faithful algebra between commutative rings whose target is a domain; a field
source removes every hypothesis on the target beyond nontriviality.

Without flatness, a family `v` of coordinate vectors `ι → R` that admits a dual family of linear
forms, `φ x (v y)` being `1` for `x = y` and `0` otherwise, is linearly independent
(`LinearIndependent.of_pairwise_dual_eq_zero_one`). Applying any ring homomorphism `f : R →+* A`
to every coordinate keeps it linearly independent over `A`, since the linear forms can be written
as row vectors and mapped along `f` as well. For instance, a basis over `R` of a direct summand of
`ι → R` stays linearly independent over every `R`-algebra.

Spanning passes in the other direction, from any field to a faithful one. If the images in a field
`k` of a family of coordinate vectors over a commutative ring `A` span `ι → k`, then their images
span `ι → K` for every field `K` into which `A` embeds: some `ι` of the vectors form a square matrix
whose determinant is nonzero in `k`, hence nonzero in `A` and in `K`. Taking `k` a residue field of
`A` and `K` its fraction field, spanning at one closed point gives spanning at the generic point.

## Main results

* `TauCeti.linearIndependent_algebraMap_comp_iff_of_flat`,
  `TauCeti.linearIndependent_algebraMap_comp_iff_of_field`: base change of linear independence
  along a flat and faithful algebra, or from a field.
* `TauCeti.finrank_span_image_algebraMap_comp`: a subspace of `ι → K` and the `S`-span of its image
  in `ι → S` have the same rank.
* `TauCeti.span_range_algebraMap_comp_eq_top_of_span_eq_top`: coordinate vectors over `A` whose
  images span over one field `k` have images spanning over every field `K` containing `A`.
* `LinearIndependent.map_of_pairwise_dual_eq_zero_one`: the coordinatewise images `f ∘ v x` of a
  family with a dual family are linearly independent over `A`.

## References

* The reflecting direction adapts the converse direction of Oliver Nash's Mathlib lemma
  `linearIndependent_algebraMap_comp_iff` in
  `Mathlib/LinearAlgebra/LinearIndependent/BaseChange.lean`. For a flat algebra, the preserving
  direction uses flatness of `S` over `K`, through Mathlib's
  `Module.Flat.linearIndependent_one_tmul`.
-/

public section

namespace TauCeti

/-- For a flat and faithful algebra `S` over `K`, applying `algebraMap K S` to every coordinate
preserves and reflects linear independence of a family in a finite coordinate space. -/
theorem linearIndependent_algebraMap_comp_iff_of_flat {K S ι ι' : Type*} [CommSemiring K]
    [CommSemiring S] [Algebra K S] [Module.Flat K S] [FaithfulSMul K S] [Finite ι']
    {v : ι → ι' → K} :
    LinearIndependent S (fun i ↦ algebraMap K S ∘ v i) ↔ LinearIndependent K v := by
  constructor
  · intro h
    have hcomp : (fun i ↦ algebraMap K S ∘ v i) = Pi.algebraMap ι' K S ∘ v := by
      ext
      simp [Pi.algebraMap]
    rw [hcomp] at h
    exact (h.restrict_scalars' K).of_comp
  · intro h
    classical
    cases nonempty_fintype ι'
    let e := TensorProduct.piScalarRight K S S ι'
    have he : (fun i ↦ algebraMap K S ∘ v i) = e ∘ fun i ↦ (1 : S) ⊗ₜ[K] v i := by
      ext
      simp [e, Algebra.algebraMap_eq_smul_one]
    rw [he]
    exact (e.toLinearMap.linearIndependent_iff_of_injOn e.injective.injOn).2
      (Module.Flat.linearIndependent_one_tmul h)

/-- Over a field source, applying `algebraMap K S` to every coordinate preserves and reflects
linear independence of a family of coordinate vectors, for any nontrivial `K`-algebra `S` and any
set of coordinates. -/
@[simp]
theorem linearIndependent_algebraMap_comp_iff_of_field {K S ι ι' : Type*} [Field K]
    [Semiring S] [Nontrivial S] [Algebra K S] {v : ι → ι' → K} :
    LinearIndependent S (fun i ↦ algebraMap K S ∘ v i) ↔ LinearIndependent K v := by
  constructor
  · intro h
    have : FaithfulSMul K S :=
      (faithfulSMul_iff_algebraMap_injective K S).2 (algebraMap K S).injective
    have hcomp : (fun i ↦ algebraMap K S ∘ v i) = Pi.algebraMap ι' K S ∘ v := by
      ext
      simp [Pi.algebraMap]
    rw [hcomp] at h
    exact (h.restrict_scalars' K).of_comp
  · intro h
    let := Algebra.semiringToRing K (A := S)
    refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
    -- the coordinates of the coefficients in a basis of `S` over `K` satisfy the same relation
    refine (Module.Basis.ofVectorSpace K S).ext_elem fun β ↦ ?_
    rw [map_zero, zero_apply]
    refine linearIndependent_iff'.1 h s (fun i ↦ (Module.Basis.ofVectorSpace K S).repr (g i) β)
      (funext fun x ↦ ?_) i hi
    have h1 := congrArg ((Module.Basis.ofVectorSpace K S).coord β) (congr_fun hg x)
    simpa [Finset.sum_apply, ← Algebra.commutes, ← Algebra.smul_def, mul_comm] using h1

/-- **Extension of scalars preserves the dimension of a subspace.** The span over a `K`-algebra `S`
of the image in `ι → S` of a subspace `W` of `ι → K` has the same rank as `W`. -/
theorem finrank_span_image_algebraMap_comp {K S ι : Type*} [Field K] [Ring S]
    [StrongRankCondition S] [Algebra K S] (W : Submodule K (ι → K)) :
    Module.finrank S (Submodule.span S ((algebraMap K S ∘ ·) '' (W : Set (ι → K)))) =
      Module.finrank K W := by
  let b := Module.Basis.ofVectorSpace K W
  have hb : LinearIndependent S fun i ↦ algebraMap K S ∘ (b i : ι → K) :=
    linearIndependent_algebraMap_comp_iff_of_field.2 (b.linearIndependent.map' _ W.ker_subtype)
  have hspan : Submodule.span S ((algebraMap K S ∘ ·) '' (W : Set (ι → K))) =
      Submodule.span S (Set.range fun i ↦ algebraMap K S ∘ (b i : ι → K)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · let f := (algebraMap K S).toSemilinearMap.compLeftSemilinear ι
      have hf : ⇑f = (algebraMap K S ∘ ·) := by ext; simp [f]
      have h := Submodule.image_span_subset_span f (Set.range fun i ↦ (b i : ι → K))
      rwa [b.span_range_coe, ← Set.range_comp, hf] at h
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, (b i).property, rfl⟩
  rw [hspan, Module.finrank_eq_nat_card_basis (.span hb), Module.finrank_eq_nat_card_basis b]

/-- **Spanning passes from any field to a faithful one.** If the images in a field `k` of a
family `v` of coordinate vectors over a commutative ring `A` span `ι → k`, then their images span
`ι → K` for every field `K` into which `A` embeds. -/
theorem span_range_algebraMap_comp_eq_top_of_span_eq_top {A k K X ι : Type*} [CommRing A]
    [Field k] [Field K] [Algebra A k] [Algebra A K] [FaithfulSMul A K] [Finite ι]
    {v : X → ι → A} (h : Submodule.span k (Set.range fun x ↦ algebraMap A k ∘ v x) = ⊤) :
    Submodule.span K (Set.range fun x ↦ algebraMap A K ∘ v x) = ⊤ := by
  classical
  cases nonempty_fintype ι
  -- Some subfamily of the images in `k`, reindexed by `ι`, is a basis of `ι → k`.
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' k fun x ↦ algebraMap A k ∘ v x
  let B : Module.Basis κ k (ι → k) := .mk hli (by rw [hspan, h])
  let e : ι ≃ κ := (Pi.basisFun k ι).indexEquiv B
  -- The square matrix over `A` with these rows has determinant nonzero in `k`, hence in `K`.
  let C : Matrix ι ι A := Matrix.of fun i ↦ v (a (e i))
  have hk : IsUnit (C.map (algebraMap A k)).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
    exact hli.comp e e.injective
  have hK : LinearIndependent K (C.map (algebraMap A K)).row := by
    rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hk ⊢
    intro h0
    rw [(FaithfulSMul.algebraMap_eq_zero_iff A K).mp h0, map_zero] at hk
    exact not_isUnit_zero hk
  refine eq_top_mono (Submodule.span_mono ?_) (hK.span_eq_top_of_card_eq_finrank' (by simp))
  rintro _ ⟨i, rfl⟩
  exact ⟨a (e i), rfl⟩

end TauCeti

variable {X ι R A : Type*} [Finite ι] [CommSemiring R] [CommRing A]

/-- If a family `v` of coordinate vectors over `R` admits linear forms `φ` with `φ x (v y)` equal
to `1` for `x = y` and to `0` otherwise, then its coordinatewise images `f ∘ v x` under a ring
homomorphism `f : R →+* A` are linearly independent over `A`. -/
theorem LinearIndependent.map_of_pairwise_dual_eq_zero_one (f : R →+* A) (v : X → ι → R)
    (φ : X → Module.Dual R (ι → R)) (h1 : Pairwise fun x y ↦ φ x (v y) = 0)
    (h2 : ∀ x, φ x (v x) = 1) : LinearIndependent A fun x ↦ f ∘ v x := by
  classical
  have := Fintype.ofFinite ι
  -- The linear form `φ x` is the row vector of its values on the standard basis, mapped by `f`.
  let ψ : X → Module.Dual A (ι → A) := fun x ↦
    Fintype.linearCombination A fun j ↦ f (φ x fun j' ↦ if j = j' then 1 else 0)
  have hψ (x y : X) : ψ x (f ∘ v y) = f (φ x (v y)) := by
    rw [LinearMap.pi_apply_eq_sum_univ (φ x) (v y), map_sum, Fintype.linearCombination_apply]
    simp
  refine .of_pairwise_dual_eq_zero_one _ ψ (fun x y hxy ↦ ?_) fun x ↦ ?_
  · simp only [hψ, h1 hxy, map_zero]
  · rw [hψ, h2, map_one]
