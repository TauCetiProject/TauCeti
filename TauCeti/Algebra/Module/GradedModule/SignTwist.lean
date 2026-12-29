/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import TauCeti.Algebra.Module.GradedModule.Internal

import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.Algebra.FreeAlgebra

/-!
# Linear maps with a sign on each graded piece

Let `M` be a graded module, `T : M → N` a linear map and `s` a function from the degrees to the
signs. The map `G.signTwist s T` is `s μ • T` on the piece of degree `μ`. The signs are arbitrary;
for the signs given by a bilinear pairing, which act on `M` alone, see
`TauCeti.InternalGrading.signOperator`.

Let `Tᵢ` be homogeneous operators on `M`, and change the sign of each on every graded piece. On a
homogeneous element, a word in the operators with signs is the same word in the `Tᵢ` up to a sign,
which depends only on the word, on the degrees and on the signs. So every noncommutative polynomial
in the `Tᵢ` acts on the element as some polynomial in the operators with signs. For any two given
modules with operators of these degrees, one polynomial serves for an element of each module, if the
two elements have the same degree.

## Main definitions

* `TauCeti.InternalGrading.signTwist`: the linear map `T` with the sign `s μ` in degree `μ`.

## Main results

* `TauCeti.InternalGrading.signTwist_apply_of_mem`: the value on a homogeneous element.
* `TauCeti.InternalGrading.apply_mem_of_forall_signTwist_mem`: a map sends a homogeneous submodule
  into a submodule if the map with signs does.
* `LinearMap.IsHomogeneous.signTwist`: signs do not change the degree of a homogeneous map.
* `TauCeti.InternalGrading.exists_lift_apply_eq_lift_signTwist`: polynomials in homogeneous
  operators are polynomials in the operators with signs, on two homogeneous elements at once.
-/

public section

noncomputable section

namespace TauCeti.InternalGrading

section SignTwist

variable {R M N ι : Type*} [DecidableEq ι] [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (G : InternalGrading R M ι)

/-- The linear map `T` multiplied by the sign `s μ` on the piece of degree `μ`. -/
def signTwist (s : ι → ℤˣ) (T : M →ₗ[R] N) : M →ₗ[R] N :=
  DirectSum.homogeneousExtend G.piece fun μ => s μ • T ∘ₗ (G.piece μ).subtype

/-- On an element `x` of degree `μ`, the map `G.signTwist s T` has the value `s μ • T x`. -/
theorem signTwist_apply_of_mem (s : ι → ℤˣ) (T : M →ₗ[R] N) {μ : ι} {x : M} (hx : x ∈ G.piece μ) :
    G.signTwist s T x = s μ • T x :=
  DirectSum.homogeneousExtend_of_mem G.piece _ hx

/-- Trivial signs do not change a linear map. -/
@[simp]
theorem signTwist_one (T : M →ₗ[R] N) : G.signTwist 1 T = T :=
  G.linearMap_ext fun μ x hx => by simp [G.signTwist_apply_of_mem 1 T hx]

/-- Signs applied one after the other multiply. -/
@[simp]
theorem signTwist_signTwist (s s' : ι → ℤˣ) (T : M →ₗ[R] N) :
    G.signTwist s (G.signTwist s' T) = G.signTwist (s * s') T :=
  G.linearMap_ext fun μ x hx => by simp [G.signTwist_apply_of_mem _ _ hx, mul_smul]

variable {G}

/-- If `T` with signs sends the homogeneous submodule `P` into `L`, then so does `T`. -/
theorem apply_mem_of_forall_signTwist_mem {P : Submodule R M} {L : Submodule R N}
    (hP : DirectSum.SetLike.IsHomogeneous G.piece P) {s : ι → ℤˣ} {T : M →ₗ[R] N}
    (hT : ∀ x ∈ P, G.signTwist s T x ∈ L) {x : M} (hx : x ∈ P) : T x ∈ L := by
  classical
  rw [← DirectSum.sum_support_decompose G.piece x, map_sum]
  refine sum_mem fun μ _ => (L.smul_mem_iff' (s μ)).1 ?_
  rw [← G.signTwist_apply_of_mem s T (DirectSum.decompose G.piece x μ).property]
  exact hT _ (hP μ hx)

/-- A homogeneous linear map with signs is homogeneous of the same degree. -/
theorem _root_.LinearMap.IsHomogeneous.signTwist [Add ι] {H : InternalGrading R N ι} {ν : ι}
    {T : M →ₗ[R] N} (hT : LinearMap.IsHomogeneous T G.piece H.piece ν) (s : ι → ℤˣ) :
    LinearMap.IsHomogeneous (G.signTwist s T) G.piece H.piece ν :=
  LinearMap.isHomogeneous_def.2 fun μ _ hx => by
    rw [G.signTwist_apply_of_mem s T hx]
    exact Submodule.smul_of_tower_mem _ (s μ) (hT.map_mem hx)

end SignTwist

/-! ### Noncommutative polynomials in operators with signs -/

section FreeAlgebra

open _root_.Module FreeAlgebra

variable {R M N κ Q : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [DecidableEq Q] {G : InternalGrading R M Q} {G' : InternalGrading R N Q}
  {T : κ → End R M} {T' : κ → End R N} {d : κ → Q} {μ : Q} {m : M} {n : N}

/-- One step of `exists_lift_apply_eq_lift_signTwist`: if `a` acts on `m` through the `Tᵢ` as `y`
does through the operators with signs, and `a m` is homogeneous of degree `ν`, then `Tᵢ a` acts on
`m` as `± Tᵢ y` does through the operators with signs. -/
private theorem lift_ι_mul_apply_eq_lift_signTwist (s : κ → Q → ℤˣ) {a y : FreeAlgebra R κ} {ν : Q}
    (ha : lift R T a m ∈ G.piece ν)
    (hy : lift R T a m = lift R (fun i => G.signTwist (s i) (T i)) y m) (i : κ) :
    lift R T (ι R i * a) m =
      lift R (fun i => G.signTwist (s i) (T i)) (s i ν • (ι R i * y)) m := by
  simp only [AlgHom.map_smul_of_tower, map_mul, lift_ι_apply, LinearMap.smul_apply,
    mul_apply_eq_comp]
  rw [← hy, G.signTwist_apply_of_mem _ _ ha, smul_smul, Int.units_mul_self, one_smul]

/-- Let `Tᵢ` and `T'ᵢ` be homogeneous operators of degree `dᵢ` on two graded modules, and let `m`
and `n` be elements of the same degree. For every noncommutative polynomial `x` and all signs `sᵢ`
there is a polynomial `y` such that `x` in the `Tᵢ` acts on `m` as `y` in the operators with the
signs `sᵢ` does, and `x` in the `T'ᵢ` acts on `n` as `y` in the operators with the signs `sᵢ`
does. -/
theorem exists_lift_apply_eq_lift_signTwist [Add Q] (s : κ → Q → ℤˣ)
    (hT : ∀ i, LinearMap.IsHomogeneous (T i) G.piece G.piece (d i))
    (hT' : ∀ i, LinearMap.IsHomogeneous (T' i) G'.piece G'.piece (d i))
    (hm : m ∈ G.piece μ) (hn : n ∈ G'.piece μ) (x : FreeAlgebra R κ) :
    ∃ y : FreeAlgebra R κ,
      lift R T x m = lift R (fun i => G.signTwist (s i) (T i)) y m ∧
      lift R T' x n = lift R (fun i => G'.signTwist (s i) (T' i)) y n := by
  -- The polynomials that have the property and send `m` and `n` to elements of the same degree.
  let W : Set (FreeAlgebra R κ) := {a | ∃ ν y,
    (lift R T a m ∈ G.piece ν ∧ lift R T' a n ∈ G'.piece ν) ∧
      lift R T a m = lift R (fun i => G.signTwist (s i) (T i)) y m ∧
      lift R T' a n = lift R (fun i => G'.signTwist (s i) (T' i)) y n}
  have hW (i : κ) : ∀ a ∈ W, ι R i * a ∈ W := by
    rintro a ⟨ν, y, ⟨ha, ha'⟩, hy, hy'⟩
    refine ⟨ν + d i, s i ν • (ι R i * y), ⟨?_, ?_⟩,
      lift_ι_mul_apply_eq_lift_signTwist s ha hy i, lift_ι_mul_apply_eq_lift_signTwist s ha' hy' i⟩
    · rw [map_mul, mul_apply_eq_comp, lift_ι_apply]
      exact (hT i).map_mem ha
    · rw [map_mul, mul_apply_eq_comp, lift_ι_apply]
      exact (hT' i).map_mem ha'
  have hx : x ∈ Submodule.span R W := by
    induction x using FreeAlgebra.induction_ι_mul with
    | one => exact Submodule.subset_span ⟨μ, 1, by simpa using ⟨hm, hn⟩, by simp, by simp⟩
    | smul r a ha => exact Submodule.smul_mem _ r ha
    | add a b ha hb => exact add_mem ha hb
    | ι_mul i a ha =>
      exact Submodule.mapsTo_span (f := LinearMap.mulLeft R (ι R i)) (hW i) ha
  induction hx using Submodule.span_induction with
  | mem a ha => exact ha.elim fun _ ⟨y, _, hy⟩ => ⟨y, hy⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, hy'⟩ := ha
    obtain ⟨z, hz, hz'⟩ := hb
    exact ⟨y + z, by simp [hy, hz], by simp [hy', hz']⟩
  | smul r a _ ha =>
    obtain ⟨y, hy, hy'⟩ := ha
    exact ⟨r • y, by simp [hy], by simp [hy']⟩

end FreeAlgebra

end TauCeti.InternalGrading
