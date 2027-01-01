/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CondensedFamily
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.EntryFamily
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Topology.Separation.Connected
import TauCeti.LinearAlgebra.Matrix.Charpoly.ConjugatePow
import TauCeti.RepresentationTheory.Continuous.FromCharacter
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Nilpotent.UnipotentRoot
import TauCeti.Topology.Algebra.Module.FGContinuous.Dense

/-!
# Condensed homomorphisms into closed subgroups of `GLₙ`

Let `R` be a topological ring, for instance `ℤ_ℓ`, let `A` be an `R`-algebra without a topology, and
let `G` be a closed subgroup of `GLₙ` over `R`, given by a surjection `f` from the coordinate ring
of `GLₙ` onto that of `G`. A family of points of `G` is condensed (`TauCeti.IsCondensedFamily`)
exactly when the entries of its matrices and of their inverses are FG-continuous on compact subsets.
For a homomorphism from a topological group, the condition on the inverses follows from the other
one.

Let now `R` be noetherian and profinite, and let `ι : D →* Γ` be a homomorphism with dense image
into a locally compact group. We give conditions under which a homomorphism `g : D →* G(A)` extends
to a condensed homomorphism `Γ →* G(A)`: the matrices of `g` lie in a finite `R`-algebra, and for
each `N ≠ 0` the values of `g` near `1` are `N`-th powers. If the values of `g` are conjugates
`F⁻ⁱ * T ^ k * Fⁱ` with `F * T * F⁻¹ = T ^ q`, where `q > 1` is invertible in `R`, then the first
condition holds: `T` is quasi-unipotent, hence integral over `R`, and the conjugates lie in the
algebra that it generates.

## Main results

* `TauCeti.GeneralLinear.isCondensedFamily_iff_forall_entriesAndInv`: the criterion by entries.
* `TauCeti.GeneralLinear.isCondensedFamily_monoidHom_iff_forall_apply`: for a homomorphism from a
  topological group, the entries of the matrices are sufficient.
* `TauCeti.GeneralLinear.isCondensedFamily_toPoints_iff_trace`: for a semisimple homomorphism to
  `GLₙ` over a field of characteristic zero, the trace is sufficient.
* `TauCeti.GeneralLinear.exists_monoidHom_isCondensedFamily_comp_eq`: the extension if the
  matrices lie in a finite algebra.
* `TauCeti.GeneralLinear.exists_monoidHom_isCondensedFamily_comp_eq_of_tame`: the extension under
  the tame relation.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3.
-/

public section

open Filter Topology WithConv
open scoped MatrixGroups

namespace TauCeti.GeneralLinear

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {H : Type*} [CommRing H] [HopfAlgebra R H] {n : ℕ} {f : coordinateHopfAlgebra R n →ₐc[R] H}
  {A : Type*} [CommRing A] [Algebra R A]

/-- **Condensed families in a closed subgroup of `GLₙ`** are those for which the entries of the
matrices and of their inverses are FG-continuous on compact subsets. -/
theorem isCondensedFamily_iff_forall_entriesAndInv (hf : Function.Surjective f) {X : Type*}
    [TopologicalSpace X] {x : X → WithConv (H →ₐ[R] A)} :
    IsCondensedFamily x ↔ ∀ s, FGContinuousOnCompacts R fun t ↦
      (pointsMulEquiv n (BialgHom.mapDomain f (x t))).entriesAndInv s := by
  rw [isCondensedFamily_iff_of_adjoin_eq_top (adjoin_range_entryFamily hf)]
  simp only [entriesAndInv_pointsMulEquiv_mapDomain, Set.forall_mem_range]

/-- **Condensed homomorphisms into a closed subgroup of `GLₙ`** are those for which the entries of
the matrices are FG-continuous on compact subsets. -/
theorem isCondensedFamily_monoidHom_iff_forall_apply (hf : Function.Surjective f) {Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ] {g : Γ →* WithConv (H →ₐ[R] A)} :
    IsCondensedFamily g ↔ ∀ i j, FGContinuousOnCompacts R fun γ ↦
      (pointsMulEquiv n (BialgHom.mapDomain f (g γ))).val i j := by
  rw [isCondensedFamily_iff_forall_entriesAndInv hf]
  refine ⟨fun h i j ↦ by simpa using h (.inl (i, j)), fun h ↦ ?_⟩
  rintro (p | p)
  · simpa using h p.1 p.2
  · simpa only [Matrix.GeneralLinearGroup.entriesAndInv_inr, map_inv] using
      (h p.1 p.2).comp continuous_inv

section ToPoints

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ]

/-- A homomorphism `Γ →* GLₙ(A)` is a condensed family of points of `GLₙ` if and only if its
matrix coefficients are FG-continuous on compact subsets. The entries of the inverse matrix need no
condition, because the inversion of `Γ` is continuous. -/
theorem isCondensedFamily_toPoints_iff_forall_apply {ρ : Γ →* GL (Fin n) A} :
    IsCondensedFamily (R := R) (H := coordinateHopfAlgebra R n) (A := A) (toPoints R ρ) ↔
      ∀ i j, FGContinuousOnCompacts R fun γ ↦ (ρ γ).val i j := by
  -- The homomorphism `toPoints R ρ`, with the group of points as its target.
  let g : Γ →* WithConv (coordinateHopfAlgebra R n →ₐ[R] A) :=
    (pointsMulEquiv n).symm.toMonoidHom.comp ρ
  have hg : ⇑(toPoints R ρ) = g := funext fun γ ↦ toPoints_apply ρ γ
  rw [hg]
  refine (isCondensedFamily_monoidHom_iff_forall_apply (f := .id R _)
    Function.surjective_id (g := g)).trans ?_
  simp [g]

/-- A semisimple homomorphism to `GLₙ` over a field of characteristic zero is a condensed family of
points if and only if its trace is FG-continuous on compact subsets. This fails without
semisimplicity: the trace of a unipotent representation is constant. -/
theorem isCondensedFamily_toPoints_iff_trace [ContinuousConstSMul Γᵐᵒᵖ Γ] {L : Type*} [Field L]
    [CharZero L] [Algebra R L] {ρ : Γ →* GL (Fin n) L}
    (hρ : (Representation.ofGL ρ).IsSemisimpleRepresentation) :
    IsCondensedFamily (R := R) (H := coordinateHopfAlgebra R n) (A := L) (toPoints R ρ) ↔
      FGContinuousOnCompacts R fun γ ↦ (ρ γ).val.trace :=
  have := hρ
  isCondensedFamily_toPoints_iff_forall_apply.trans ρ.forall_fgContinuousOnCompacts_apply_iff_trace

end ToPoints

variable [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R]
  {D Γ : Type*} [Group D] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [WeaklyLocallyCompactSpace Γ] {ι : D →* Γ}

/-- **Extension of a homomorphism into a closed subgroup of `GLₙ`.** Let `ι : D →* Γ` have dense
image and let `g : D →* G(A)` be a homomorphism whose matrices lie in a subalgebra `S` that is
finitely generated as an `R`-module. If, for each `N ≠ 0`, the value `g u` at each `u` with `ι u`
close to `1` is an `N`-th power of a value of `g`, then `g` extends to a condensed homomorphism on
`Γ`. -/
theorem exists_monoidHom_isCondensedFamily_comp_eq (hf : Function.Surjective f) (hι : DenseRange ι)
    {g : D →* WithConv (H →ₐ[R] A)} {S : Subalgebra R (Matrix (Fin n) (Fin n) A)}
    (hS : S.toSubmodule.FG)
    (hgS : ∀ d, (pointsMulEquiv n (BialgHom.mapDomain f (g d)) : Matrix (Fin n) (Fin n) A) ∈ S)
    (h : ∀ N ≠ 0, ∀ᶠ u in comap ι (𝓝 1), ∃ d, g u = g d ^ N) :
    ∃ Φ : Γ →* WithConv (H →ₐ[R] A), IsCondensedFamily Φ ∧ Φ.comp ι = g := by
  let r : WithConv (H →ₐ[R] A) →* GL (Fin n) A :=
    (pointsMulEquiv n).toMonoidHom.comp (BialgHom.mapDomain f)
  obtain ⟨Ψ, hΨ, hΨι⟩ := hι.exists_monoidHom_fgContinuous_comp_eq hS
    (ψ := (Units.coeHom _).comp (r.comp g)) hgS fun N hN ↦ (h N hN).mono fun u ⟨d, hd⟩ ↦
      ⟨d, by simp [hd]⟩
  have hΨι' (d : D) : Ψ.toHomUnits (ι d) = r (g d) := Units.ext <| by
    simpa using DFunLike.congr_fun hΨι d
  -- The points of `GLₙ` given by `Ψ` form a condensed family.
  let x : Γ →* WithConv (coordinateHopfAlgebra R n →ₐ[R] A) :=
    (pointsMulEquiv n).symm.toMonoidHom.comp Ψ.toHomUnits
  have hx : IsCondensedFamily x := by
    refine (isCondensedFamily_monoidHom_iff_forall_apply (f := .id R _)
      Function.surjective_id).2 fun i j ↦ ?_
    simpa [x] using (hΨ.map (Matrix.entryLinearMap R A i j)).fgContinuousOnCompacts
  obtain ⟨Φ, hΦ, hΦι, -⟩ := hx.exists_monoidHom_mapDomain_eq hf hι (g := g) fun d ↦ by
    simp only [x, MonoidHom.comp_apply, hΨι', r, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
  exact ⟨Φ, hΦ, MonoidHom.ext hΦι⟩

/-- **Extension of a homomorphism under the tame relation.** Let `F` and `T` be points of a closed
subgroup `G` of `GLₙ` with `F * T * F⁻¹ = T ^ q`, where `q > 1` is invertible in `R`. Let
`ι : D →* Γ` have dense image and let `g : D →* G(A)` be a homomorphism whose values are conjugates
`F⁻ⁱ * T ^ k * Fⁱ`. If, for each `N ≠ 0`, the value `g u` at each `u` with `ι u` close to `1` is an
`N`-th power of a value of `g`, then `g` extends to a condensed homomorphism on `Γ`. -/
theorem exists_monoidHom_isCondensedFamily_comp_eq_of_tame (hf : Function.Surjective f)
    (hι : DenseRange ι) {g : D →* WithConv (H →ₐ[R] A)} {q : ℕ} (hq : IsUnit (q : R)) (hq1 : 1 < q)
    {F T : WithConv (H →ₐ[R] A)} (hFT : F * T * F⁻¹ = T ^ q)
    (hg : ∀ d, ∃ (i : ℕ) (k : ℤ), g d = (F ^ i)⁻¹ * T ^ k * F ^ i)
    (h : ∀ N ≠ 0, ∀ᶠ u in comap ι (𝓝 1), ∃ d, g u = g d ^ N) :
    ∃ Φ : Γ →* WithConv (H →ₐ[R] A), IsCondensedFamily Φ ∧ Φ.comp ι = g := by
  let r : WithConv (H →ₐ[R] A) →* GL (Fin n) A :=
    (pointsMulEquiv n).toMonoidHom.comp (BialgHom.mapDomain f)
  have hr : r F * r T * (r F)⁻¹ = r T ^ q := by simpa using congrArg r hFT
  have hmat : (r F : Matrix (Fin n) (Fin n) A) * r T = r T ^ q * r F := by
    exact_mod_cast mul_inv_eq_iff_eq_mul.1 hr
  have hT := Matrix.isNilpotent_pow_sub_one_of_mul_eq_pow_mul (r F).isUnit (r T).isUnit hmat
  have hN : q ^ (Fintype.card (Fin n)).factorial - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (Nat.factorial_ne_zero _) hq1)
  refine exists_monoidHom_isCondensedFamily_comp_eq hf hι
    (IsIntegral.of_isNilpotent_pow_sub_one (R := R) hN hT).fg_adjoin_singleton (fun d ↦ ?_) h
  obtain ⟨i, k, hd⟩ := hg d
  have := Algebra.inv_pow_mul_zpow_mul_pow_mem_adjoin hq hq1 hr (Nat.factorial_ne_zero _) hT i k
  rwa [← map_pow, ← map_zpow, ← map_inv, ← map_mul, ← map_mul, ← hd] at this

end TauCeti.GeneralLinear
