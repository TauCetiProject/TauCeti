/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel
public import TauCeti.RingTheory.DedekindDomain.SInteger.Subalgebra

/-!
# Global integral points of a specified model

For an affine group over a fraction field `K` and a model `M` over the `S`-integers, the
`T`-integral points for `S ⊆ T` form a subgroup of the rational points. This subgroup depends
on the identification of the generic fibre. The local criterion describes it using the
diagonal maps into the completions, so it can be compared with adelic levels.

The construction uses `TauCeti.IntegralModel.pointsMap` and its image criterion, in parallel
with `TauCeti.IntegralModel.SIntegerModel.localPoints`. See B. Conrad, *Weil and Grothendieck
approaches to adelic points*, Theorems 3.4 and 3.6.
-/

public section

open IsDedekindDomain TensorProduct

namespace TauCeti.IntegralModel.SIntegerModel

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S T U : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

/-- The subgroup of rational points obtained from the `T`-integer points of `M` via its
specified generic-fibre identification. -/
noncomputable def globalPoints (T : Set (HeightOneSpectrum R)) (h : S ⊆ T) :
    Subgroup (WithConv (H →ₐ[K] K)) :=
  (pointsMap M.genericFiberEquiv (Set.integerSubalgebra K h)).range

/-- The global integral subgroup is the image of the model's points over the `T`-integers. -/
theorem globalPoints_def (h : S ⊆ T) :
    M.globalPoints T h = (pointsMap M.genericFiberEquiv (Set.integerSubalgebra K h)).range :=
  (rfl)

/-- The map from the model's `T`-integer points into the rational points is injective and
identifies them with the global integral subgroup. -/
noncomputable def globalPointsMulEquiv (h : S ⊆ T) :
    WithConv (M.coord →ₐ[S.integer K] Set.integerSubalgebra K h) ≃* M.globalPoints T h :=
  MonoidHom.ofInjective (pointsMap_injective _ _)

/-- The rational point attached to a model point agrees with it on integral coordinates. -/
@[simp]
theorem globalPointsMulEquiv_apply_one_tmul (h : S ⊆ T)
    (x : WithConv (M.coord →ₐ[S.integer K] Set.integerSubalgebra K h)) (a : M.coord) :
    (M.globalPointsMulEquiv h x : WithConv (H →ₐ[K] K)) (M.genericFiberEquiv (1 ⊗ₜ a)) =
      x.ofConv a :=
  pointsMap_apply_one_tmul _ _ x a

/-- It suffices to test integrality on any generating family of the model's coordinates. -/
theorem mem_globalPoints_iff_of_adjoin_eq_top (h : S ⊆ T) {s : Set M.coord}
    (hs : Algebra.adjoin (S.integer K) s = ⊤) {g : WithConv (H →ₐ[K] K)} :
    g ∈ M.globalPoints T h ↔ ∀ a ∈ s, g (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ T.integer K := by
  rw [globalPoints_def, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    mem_mrange_pointsMap_iff_of_adjoin_eq_top _ _ hs]
  simp only [Set.mem_integerSubalgebra]

/-- A rational point is `T`-integral exactly when every model coordinate is a `T`-integer. -/
theorem mem_globalPoints_iff (h : S ⊆ T) {g : WithConv (H →ₐ[K] K)} :
    g ∈ M.globalPoints T h ↔ ∀ a : M.coord, g (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ T.integer K := by
  simpa only [Set.mem_univ, forall_const] using
    M.mem_globalPoints_iff_of_adjoin_eq_top h (Algebra.adjoin_univ _ _) (g := g)

/-- A rational point is `T`-integral if and only if its image at every prime outside `T`
is an integral local point of the same model. -/
theorem mem_globalPoints_iff_forall_mem_localPoints (h : S ⊆ T) {g : WithConv (H →ₐ[K] K)} :
    g ∈ M.globalPoints T h ↔ ∀ v (hv : v ∉ T),
      AlgHom.mapValue (Algebra.ofId K (v.adicCompletion K)) g ∈
        M.localPoints v (fun hs ↦ hv (h hs)) := by
  simp only [mem_globalPoints_iff, Set.mem_integer_iff, mem_localPoints_iff,
    AlgHom.mapValue_apply, AlgHom.comp_apply, Algebra.ofId_apply,
    HeightOneSpectrum.algebraMap_mem_adicCompletionIntegers_iff]
  exact ⟨fun hg v hv a ↦ hg a v hv, fun hg a v hv ↦ hg v hv a⟩

/-- Allowing denominators at more primes can only enlarge the global integral subgroup. -/
theorem globalPoints_mono (h : S ⊆ T) (k : T ⊆ U) :
    M.globalPoints T h ≤ M.globalPoints U (h.trans k) := by
  intro g hg
  exact (M.mem_globalPoints_iff _).2 fun a ↦
    Set.integer_mono K k ((M.mem_globalPoints_iff h).1 hg a)

/-- Base change to the `T`-integers preserves the subgroup of `U`-integral points for every
`U ⊇ T`, including `U = T`. -/
theorem globalPoints_enlarge (h : S ⊆ T) (k : T ⊆ U) [Algebra (S.integer K) (T.integer K)]
    [IsScalarTower (S.integer K) (T.integer K) K] :
    (M.enlarge T).globalPoints U k = M.globalPoints U (h.trans k) := by
  ext g
  rw [mem_globalPoints_iff_forall_mem_localPoints, mem_globalPoints_iff_forall_mem_localPoints]
  exact forall_congr' fun v ↦ forall_congr' fun hv ↦ by
    rw [M.localPoints_enlarge T v (fun ht ↦ hv (k ht)) (fun hs ↦ hv (k (h hs)))]

end TauCeti.IntegralModel.SIntegerModel
