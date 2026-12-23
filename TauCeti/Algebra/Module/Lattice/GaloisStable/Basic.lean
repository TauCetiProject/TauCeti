/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.LinearAlgebra.TensorProduct.SMulDistribClass
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Submodules of a scalar extension stable under a semilinear action

Let `A` be a discrete valuation ring with fraction field `B`, let `Γ` be a group acting compatibly
on `A` and `B`, and let `B` be an algebra over a field `L` whose image is fixed by `Γ`. For a vector
space `D` over `L`, the group `Γ` acts semilinearly on `B ⊗[L] D` through the left factor. This file
describes the `Γ`-stable `A`-submodules of `B ⊗[L] D` under the following hypothesis on `B`:

```text
for every A-submodule S of B, if g x - x ∈ S for all g ∈ Γ, then x - a ∈ S for some a ∈ L.
```

Under it, every `Γ`-invariant class of `B ⊗[L] D` modulo an `A`-submodule comes from `D`, and an
`A`-submodule is stable exactly when it is spanned by the pure tensors `x ⊗ d` it contains. The
motivating example is `A = B_dR⁺` and `B = B_dR` with the action of an open subgroup of the
absolute Galois group of `ℚ_p`, whose fixed field is `L`; there the hypothesis is a form of the
theorem of Tate and Sen (`TauCeti.PadicComplex.exists_sub_algebraMap_mem_of_smul_sub_mem`).

The hypothesis cannot be dropped: for the trivial action every submodule is stable, but the span of
`1 ⊗ e₁ + x ⊗ e₂` contains a nonzero pure tensor only if `x` lies in the image of `L`.

## Main results

* `TauCeti.exists_sub_one_tmul_mem_of_forall_smul_sub_mem`: invariant classes modulo a
  submodule come from `D`.
* `TauCeti.span_tmul_eq_of_forall_smul_mem`: a stable submodule is spanned by its pure tensors.
* `TauCeti.forall_smul_mem_iff_span_tmul_eq`: this characterizes the stable submodules.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge structures I: transcendence of the
  de Rham lattice*, <https://arxiv.org/abs/2308.11065>.
-/

public section

open Module TensorProduct

namespace TauCeti

section Span

variable {Γ L A B D : Type*} [Monoid Γ] [CommRing L] [CommRing A] [CommRing B] [Algebra L B]
  [Algebra A B] [MulSemiringAction Γ A] [MulSemiringAction Γ B] [SMulDistribClass Γ A B]
  [SMulCommClass L Γ B] [AddCommGroup D] [Module L D]

/-- The `A`-span of a set `S` in `B ⊗[L] D` is stable under `Γ` if `Γ` maps `S` into it. -/
theorem smul_mem_span_of_forall_smul_mem {S : Set (B ⊗[L] D)}
    (hS : ∀ (g : Γ), ∀ v ∈ S, g • v ∈ Submodule.span A S) (g : Γ) {v : B ⊗[L] D}
    (hv : v ∈ Submodule.span A S) : g • v ∈ Submodule.span A S := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact hS g v hv
  | zero => simp
  | add v w _ _ hv hw => rw [smul_add]; exact add_mem hv hw
  | smul a v _ hv =>
    rw [← algebraMap_smul B a v, smul_distrib_smul, ← algebraMap.smul', algebraMap_smul]
    exact Submodule.smul_mem _ _ hv

end Span

section Invariants

variable {Γ L A B D ι : Type*} [Monoid Γ] [CommRing L] [CommRing A] [CommRing B]
  [Algebra L B] [Algebra A B] [MulSemiringAction Γ B] [SMulCommClass L Γ B]
  [AddCommGroup D] [Module L D]

/-- In a basis of `D`, the group `Γ` acts on `B ⊗[L] D` coordinatewise. -/
private theorem baseChange_repr_smul (b : Basis ι L D) (g : Γ) (z : B ⊗[L] D) (i : ι) :
    (b.baseChange B).repr (g • z) i = g • (b.baseChange B).repr z i :=
  (b.baseChange B).repr_smul_of_forall_smul_eq
    (fun g i ↦ by rw [Basis.baseChange_apply, smul_tmul', smul_one]) g z i

variable (hinv : ∀ (S : Submodule A B) (x : B), (∀ g : Γ, g • x - x ∈ S) →
  ∃ a : L, x - algebraMap L B a ∈ S)

include hinv

/-- The form of `exists_sub_one_tmul_mem_of_forall_smul_sub_mem` used in its proof: the vector `d`
can be chosen with the same support in a given basis of `D` as `z`. -/
private theorem exists_sub_one_tmul_mem_of_basis (b : Basis ι L D)
    (N : Submodule A (B ⊗[L] D)) (hN : ∀ (g : Γ), ∀ v ∈ N, g • v ∈ N) (s : Finset ι) :
    ∀ z : B ⊗[L] D, (∀ i ∉ s, (b.baseChange B).repr z i = 0) → (∀ g : Γ, g • z - z ∈ N) →
      ∃ d : D, (∀ i ∉ s, b.repr d i = 0) ∧ z - 1 ⊗ₜ[L] d ∈ N := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z hz _
    refine ⟨0, by simp, ?_⟩
    have : z = 0 := (b.baseChange B).ext_elem fun i ↦ by simpa using hz i (by simp)
    simp [this]
  | insert k s hk ih =>
    intro z hz hzN
    let c : (B ⊗[L] D) →ₗ[A] (ι →₀ B) := (b.baseChange B).repr.toLinearMap.restrictScalars A
    let S : Submodule A B := (N ⊓ (Finsupp.supported B A (insert k s : Set ι)).comap c).map
      (FunLike.evalLinearMap A (ι →₀ B) k ∘ₗ c)
    obtain ⟨a, v, hv, hva⟩ := hinv S ((b.baseChange B).repr z k) fun g ↦ by
      refine ⟨g • z - z, ⟨hzN g, (Finsupp.mem_supported' A _).mpr fun i hi ↦ ?_⟩, ?_⟩
      · have := hz i (by simpa using hi)
        simp [c, baseChange_repr_smul, this]
      · simp [c, baseChange_repr_smul]
    have hvs : ∀ i ∉ insert k s, (b.baseChange B).repr v i = 0 := fun i hi ↦
      (Finsupp.mem_supported' A _).mp hv.2 i (by simpa using hi)
    replace hva : (b.baseChange B).repr v k = (b.baseChange B).repr z k - algebraMap L B a := hva
    obtain ⟨d, hds, hd⟩ := ih (z - 1 ⊗ₜ[L] (a • b k) - v) (fun i hi ↦ by
      by_cases hik : i = k
      · subst hik
        simp [-tmul_smul, hva, Algebra.smul_def]
      · have hi' : i ∉ insert k s := by simp [hik, hi]
        simp [-tmul_smul, hvs i hi', hz i hi', Finsupp.single_eq_of_ne hik]) fun g ↦ by
      have : g • (z - 1 ⊗ₜ[L] (a • b k) - v) - (z - 1 ⊗ₜ[L] (a • b k) - v) =
          (g • z - z) - (g • v - v) := by
        rw [smul_sub, smul_sub, smul_tmul', smul_one]
        abel
      rw [this]
      exact sub_mem (hzN g) (sub_mem (hN g v hv.1) hv.1)
    refine ⟨a • b k + d, fun i hi ↦ ?_, ?_⟩
    · have hi' : i ≠ k ∧ i ∉ s := by simpa using hi
      simp [hds i hi'.2, Finsupp.single_eq_of_ne hi'.1]
    · convert add_mem hd hv.1 using 1
      rw [tmul_add]
      abel

/-- **Invariants modulo a submodule.** Suppose that, modulo every `A`-submodule of `B`, each
`Γ`-invariant class of `B` comes from `L`. Then, modulo every `A`-submodule `N` of `B ⊗[L] D`,
each `Γ`-invariant class of `B ⊗[L] D` comes from `D`. -/
theorem exists_sub_one_tmul_mem_of_forall_smul_sub_mem [MulSemiringAction Γ A]
    [SMulDistribClass Γ A B] {N : Submodule A (B ⊗[L] D)} {z : B ⊗[L] D}
    (hz : ∀ g : Γ, g • z - z ∈ N) : ∃ d : D, z - 1 ⊗ₜ[L] d ∈ N := by
  -- The span `N'` of the differences `g • z - z` is contained in `N`, and it is stable.
  let N' : Submodule A (B ⊗[L] D) := Submodule.span A (Set.range fun g : Γ ↦ g • z - z)
  have hz' (g : Γ) : g • z - z ∈ N' := Submodule.subset_span ⟨g, rfl⟩
  have hN' (g : Γ) : ∀ v ∈ N', g • v ∈ N' := fun v ↦ smul_mem_span_of_forall_smul_mem (by
    rintro g _ ⟨h, rfl⟩
    have : g • (h • z - z) = ((g * h) • z - z) - (g • z - z) := by
      rw [smul_sub, mul_smul, sub_sub_sub_cancel_right]
    dsimp only
    rw [this]
    exact sub_mem (hz' _) (hz' g)) g
  suffices h : ∃ d : D, z - 1 ⊗ₜ[L] d ∈ N' from
    h.imp fun d hd ↦ Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact hz g) hd
  -- Pull everything back along a surjection onto `D` from a free module.
  let π : (D →₀ L) →ₗ[L] D := Finsupp.linearCombination L id
  let f : B ⊗[L] (D →₀ L) →ₗ[B] B ⊗[L] D := π.baseChange B
  have hf (g : Γ) (w : B ⊗[L] (D →₀ L)) : f (g • w) = g • f w := by
    induction w with
    | tmul x v => simp [f, smul_tmul']
    | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, smul_add]
  obtain ⟨w, rfl⟩ : ∃ w, f w = z :=
    LinearMap.lTensor_surjective B (Finsupp.linearCombination_id_surjective L D) z
  have hmem (v : B ⊗[L] (D →₀ L)) : v ∈ N'.comap (f.restrictScalars A) ↔ f v ∈ N' := Iff.rfl
  let b : Basis D L (D →₀ L) := Finsupp.basisSingleOne
  obtain ⟨d, -, hd⟩ := exists_sub_one_tmul_mem_of_basis hinv b (N'.comap (f.restrictScalars A))
    (fun g v hv ↦ by rw [hmem, hf]; exact hN' g _ hv) ((b.baseChange B).repr w).support w
    (fun i hi ↦ by simpa using hi) fun g ↦ by rw [hmem, map_sub, hf]; exact hz' g
  exact ⟨π d, by simpa [hmem, f] using hd⟩

end Invariants

section Stability

variable {Γ L A B D : Type*} [Group Γ] [CommRing L] [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field B] [Algebra L B] [Algebra A B] [IsFractionRing A B]
  [MulSemiringAction Γ A] [MulSemiringAction Γ B] [SMulDistribClass Γ A B] [SMulCommClass L Γ B]
  [AddCommGroup D] [Module L D]

/-- An `A`-submodule of `B ⊗[L] D` spanned by pure tensors is stable under `Γ`, since `Γ` moves the
coefficient `x` of a pure tensor `x ⊗ d` by a unit of `A`. -/
theorem smul_mem_span_of_forall_mem_exists_tmul_eq {S : Set (B ⊗[L] D)}
    (hS : ∀ v ∈ S, ∃ (x : B) (d : D), x ⊗ₜ[L] d = v) (g : Γ) {v : B ⊗[L] D}
    (hv : v ∈ Submodule.span A S) : g • v ∈ Submodule.span A S := by
  refine smul_mem_span_of_forall_smul_mem (fun g v hv ↦ ?_) g hv
  obtain ⟨x, d, rfl⟩ := hS v hv
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_smul_eq_units_smul (R := A) g x
  rw [smul_tmul', hu, Units.smul_def, ← smul_tmul']
  exact Submodule.smul_mem _ _ (Submodule.subset_span hv)

/-- For a `Γ`-stable `A`-submodule `N` of `B ⊗[L] D` and a scalar `x` of `B`, the submodule of the
`v` with `x • v ∈ N` is `Γ`-stable, although `Γ` need not fix `x`. -/
theorem smul_smul_mem {N : Submodule A (B ⊗[L] D)} (hN : ∀ (g : Γ), ∀ v ∈ N, g • v ∈ N)
    (g : Γ) (x : B) {v : B ⊗[L] D} (hv : x • v ∈ N) : x • g • v ∈ N := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_smul_eq_units_smul (R := A) g x
  have h := hN g _ hv
  rw [smul_distrib_smul, hu, Units.smul_def, smul_assoc] at h
  exact (N.smul_mem_iff_of_isUnit u.isUnit).mp h

end Stability

section Descent

variable {Γ L A B D ι : Type*} [Group Γ] [Field L] [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field B] [Algebra L B] [Algebra A B] [IsFractionRing A B]
  [MulSemiringAction Γ A] [MulSemiringAction Γ B] [SMulDistribClass Γ A B] [SMulCommClass L Γ B]
  [AddCommGroup D] [Module L D]

variable (hinv : ∀ (S : Submodule A B) (x : B), (∀ g : Γ, g • x - x ∈ S) →
  ∃ a : L, x - algebraMap L B a ∈ S)

include hinv

/-- The induction behind `span_tmul_eq_of_forall_smul_mem`, on a finite set of basis vectors
supporting `v`. -/
private theorem mem_span_tmul_of_basis (b : Basis ι L D)
    (N : Submodule A (B ⊗[L] D)) (hN : ∀ (g : Γ), ∀ v ∈ N, g • v ∈ N) (s : Finset ι) :
    ∀ v ∈ N, (∀ i ∉ s, (b.baseChange B).repr v i = 0) →
      v ∈ Submodule.span A {v | v ∈ N ∧ ∃ (x : B) (d : D), x ⊗ₜ[L] d = v} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hvs
    have : v = 0 := (b.baseChange B).ext_elem fun i ↦ by simpa using hvs i (by simp)
    simp [this]
  | insert k s hk ih =>
    intro v hv hvs
    set x := (b.baseChange B).repr v k with hx
    rcases eq_or_ne x 0 with hx0 | hx0
    · refine ih v hv fun i hi ↦ ?_
      by_cases hik : i = k
      · rw [hik, ← hx, hx0]
      · exact hvs i (by simp [hik, hi])
    -- The submodule `x⁻¹ N` is stable and contains `x⁻¹ v`, whose `k`-th coordinate is `1`.
    let N' : Submodule A (B ⊗[L] D) :=
      N.comap ((LinearMap.lsmul B (B ⊗[L] D) x).restrictScalars A)
    have hN' (w : B ⊗[L] D) : w ∈ N' ↔ x • w ∈ N := Iff.rfl
    have hxv : x⁻¹ • v ∈ N' := by rwa [hN', smul_inv_smul₀ hx0]
    obtain ⟨d, hds, hd⟩ := exists_sub_one_tmul_mem_of_basis hinv b N'
      (fun g w hw ↦ smul_smul_mem hN g x hw) s (x⁻¹ • v - 1 ⊗ₜ[L] b k) (fun i hi ↦ by
        by_cases hik : i = k
        · subst hik
          simp [← hx, hx0]
        · simp [hvs i (by simp [hik, hi]), Finsupp.single_eq_of_ne hik]) fun g ↦ by
      have : g • (x⁻¹ • v - 1 ⊗ₜ[L] b k) - (x⁻¹ • v - 1 ⊗ₜ[L] b k) =
          g • (x⁻¹ • v) - x⁻¹ • v := by
        rw [smul_sub, smul_tmul', smul_one]
        abel
      rw [this]
      exact sub_mem (smul_smul_mem hN g x hxv) hxv
    -- Hence `x ⊗ (b k + d)` lies in `N`, and subtracting it removes the `k`-th coordinate of `v`.
    have hsub : v - x ⊗ₜ[L] (b k + d) ∈ N := by
      rw [hN', smul_sub, smul_sub, smul_inv_smul₀ hx0, smul_tmul', smul_tmul', smul_eq_mul,
        mul_one] at hd
      rwa [tmul_add, ← sub_sub]
    have hmem : x ⊗ₜ[L] (b k + d) ∈ N := by simpa using sub_mem hv hsub
    rw [← sub_add_cancel v (x ⊗ₜ[L] (b k + d))]
    refine add_mem (ih _ hsub fun i hi ↦ ?_) (Submodule.subset_span ⟨hmem, x, _, rfl⟩)
    by_cases hik : i = k
    · subst hik
      simp [← hx, hds i hi]
    · simp [hvs i (by simp [hik, hi]), Finsupp.single_eq_of_ne hik, hds i hi]

/-- **Stable submodules are spanned by pure tensors.** Let `Γ` act compatibly on a discrete
valuation ring `A` and its fraction field `B`, and suppose that, modulo every `A`-submodule of `B`,
each `Γ`-invariant class of `B` comes from `L`. Then every `Γ`-stable `A`-submodule of `B ⊗[L] D` is
spanned by the pure tensors it contains. -/
theorem span_tmul_eq_of_forall_smul_mem
    {N : Submodule A (B ⊗[L] D)} (hN : ∀ (g : Γ), ∀ v ∈ N, g • v ∈ N) :
    Submodule.span A {v | v ∈ N ∧ ∃ (x : B) (d : D), x ⊗ₜ[L] d = v} = N := by
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ hv.1) fun v hv ↦ ?_
  let b := Basis.ofVectorSpace L D
  exact mem_span_tmul_of_basis hinv b N hN ((b.baseChange B).repr v).support v hv
    fun i hi ↦ by simpa using hi

/-- An `A`-submodule of `B ⊗[L] D` is `Γ`-stable exactly when it is spanned by the pure tensors it
contains, provided that `Γ`-invariant classes of `B` modulo `A`-submodules come from `L`. -/
theorem forall_smul_mem_iff_span_tmul_eq
    {N : Submodule A (B ⊗[L] D)} :
    (∀ (g : Γ), ∀ v ∈ N, g • v ∈ N) ↔
      Submodule.span A {v | v ∈ N ∧ ∃ (x : B) (d : D), x ⊗ₜ[L] d = v} = N := by
  refine ⟨span_tmul_eq_of_forall_smul_mem hinv, fun h g v hv ↦ ?_⟩
  rw [← h] at hv ⊢
  exact smul_mem_span_of_forall_mem_exists_tmul_eq
    (S := {v | v ∈ N ∧ ∃ (x : B) (d : D), x ⊗ₜ[L] d = v}) (fun _ h ↦ h.2) g hv

end Descent

end TauCeti
