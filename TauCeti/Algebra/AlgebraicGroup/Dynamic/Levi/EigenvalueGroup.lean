/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Cocharacter
public import Mathlib.GroupTheory.Subgroup.Saturated
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.CyclicClosure
import TauCeti.GroupTheory.QuotientGroup.Torsion
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Constituents of a representation and Levi subgroups

Let `G` be an affine group over an algebraically closed field `k` and let `V` be a faithful
representation of `G`. Let `σ : Γ → G(k)` be a homomorphism such that `V ∘ σ` is semisimple, and let
`γ = σ(g)`. The eigenvalues of `γ` on all representations of `G` form a finitely generated group
`Λ_γ ⊆ kˣ` (`TauCeti.HopfAlgebra.eigenvalueSubgroup`).

Let `U ⊆ kˣ` be a saturated subgroup: `z ^ n ∈ U` with `n ≠ 0` implies `z ∈ U`. For example, `U` may
consist of the scalars of absolute value `1` under an embedding `k → ℂ`, or of the Weil numbers of
weight `0`. Suppose that **on each irreducible constituent of `V ∘ σ` the eigenvalues of `γ` agree
modulo `U`**. Different constituents need not be related. This file proves:

* if the image of `σ` lies in no Levi subgroup `Z(λ)` of a nontrivial cocharacter `λ`, then every
  eigenvalue of `γ` on every representation of `G` lies in `U`;
* if the image of `σ` lies in no proper Levi subgroup, then on every simple representation of `G`
  the eigenvalues of `γ` agree modulo `U`.

For the proof let `ψ : Λ_γ → ℤ` be a homomorphism that vanishes on `Λ_γ ∩ U`. It is a cocharacter
`λ` of the closure of the powers of the semisimple part of `γ`, and on `V` its weight spaces are
sums of generalized eigenspaces of `γ`. Each irreducible constituent lies in a single weight space,
so each weight space is a sum of constituents. Hence it is stable under `σ`, which means that the
image of `σ` lies in `Z(λ)`. Under the first hypothesis `ψ = 0`. Since `Λ_γ / (Λ_γ ∩ U)` is
torsion-free, such `ψ` detect all its nonzero elements, so `Λ_γ ⊆ U`.

Semisimplicity of `V ∘ σ` cannot be omitted. The group of upper triangular matrices in `SL₂` lies in
no Levi subgroup of a nontrivial cocharacter and has only one-dimensional constituents, but the
eigenvalues of its elements are arbitrary.

## Main results

* `TauCeti.HopfAlgebra.exists_le_cocharacterWeightSpace_eigenvalueCocharacter`: a subspace stable
  under `γ` on which `ψ` is constant lies in a single weight space.
* `TauCeti.HopfAlgebra.le_levi_eigenvalueCocharacter`: the cocharacter of `ψ` is centralized by a
  subgroup that preserves subspaces spanning `V` on which `ψ` is constant.
* `TauCeti.HopfAlgebra.eigenvalueSubgroup_le_of_forall_range_le_levi_imp_eq_trivialCocharacter`: the
  first statement.
* `TauCeti.HopfAlgebra.div_mem_of_forall_range_le_levi_imp_eq_bot`: the second statement.

## References

* W. Sawin, N. Templier, *On the Ramanujan conjecture for automorphic forms over function fields I.
  Geometry*, J. Amer. Math. Soc. 34 (2021), arXiv:1805.12231v4, §11, Lemma 11.4, for the
  construction of a cocharacter from the weights of a Frobenius element.
* W. T. Gan, M. Harris, W. Sawin, R. Beuzart-Plessis, *Local parameters of supercuspidal
  representations*, Forum Math. Pi (2024), §3.2, Lemma 3.6 and Remark 3.7.
-/

public section

open WithConv BialgHom TauCeti.Cocharacter Module

namespace TauCeti

namespace HopfAlgebra

universe u

variable {k H V : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k H V]

section Family

variable {Γ : Subgroup (WithConv (H →ₐ[k] k))} {γ : WithConv (H →ₐ[k] k)} {ι : Type*}
  {W : ι → Submodule k V}

/-- Let `W` be a subspace of a finite-dimensional representation that is stable under `γ`. If
`ψ : Λ_γ → ℤ` is constant on the eigenvalues of `γ` on `W`, then `W` lies in a single weight space
of the cocharacter of `ψ`. -/
theorem exists_le_cocharacterWeightSpace_eigenvalueCocharacter [FiniteDimensional k V]
    {W : Submodule k V}
    (hγ : ∀ v ∈ W, Comodule.basePointsRepresentation (R := k) (H := H) V γ v ∈ W)
    {ψ : eigenvalueSubgroup γ →* Multiplicative ℤ}
    (hψ : ∀ z z' : eigenvalueSubgroup γ,
      End.HasEigenvalue (LinearMap.restrict _ hγ) ((z : kˣ) : k) →
      End.HasEigenvalue (LinearMap.restrict _ hγ) ((z' : kˣ) : k) → ψ z = ψ z') :
    ∃ n, W ≤ (eigenvalueCocharacter γ ψ).cocharacterWeightSpace V n := by
  set F := Comodule.basePointsRepresentation (R := k) (H := H) V γ
  have hsup : W = ⨆ μ, W ⊓ F.maxGenEigenspace μ :=
    Submodule.eq_iSup_inf_genEigenspace ⊤ hγ (End.iSup_maxGenEigenspace_eq_top F)
  -- The generalized eigenspaces that meet `W` belong to eigenvalues of `γ` on `W`.
  have hμ (μ : k) (h : W ⊓ F.maxGenEigenspace μ ≠ ⊥) : ∃ z : eigenvalueSubgroup γ,
      ((z : kˣ) : k) = μ ∧ End.HasEigenvalue (F.restrict hγ) ((z : kˣ) : k) := by
    obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue
      (End.maxGenEigenspace_ne_bot_iff.mp (ne_bot_of_le_ne_bot h inf_le_right))
    refine ⟨z, rfl, End.maxGenEigenspace_ne_bot_iff.mp fun h' ↦ h ?_⟩
    rw [Submodule.inf_genEigenspace _ _ hγ]
    exact (congrArg _ h').trans (Submodule.map_bot _)
  by_cases h : ∀ μ, W ⊓ F.maxGenEigenspace μ = ⊥
  · exact ⟨0, hsup.trans_le (by simp [h])⟩
  push Not at h
  obtain ⟨μ₀, hμ₀⟩ := h
  obtain ⟨z₀, -, hz₀⟩ := hμ μ₀ hμ₀
  refine ⟨DiagonalizableGroup.pairing z₀ ψ, hsup.trans_le (iSup_le fun μ ↦ ?_)⟩
  by_cases h : W ⊓ F.maxGenEigenspace μ = ⊥
  · exact h ▸ bot_le
  · obtain ⟨z, rfl, hz⟩ := hμ μ h
    have hzz : DiagonalizableGroup.pairing z₀ ψ = DiagonalizableGroup.pairing z ψ := by
      simp only [DiagonalizableGroup.pairing_def, hψ z z₀ hz hz₀]
    exact hzz ▸ inf_le_right.trans
      (maxGenEigenspace_le_cocharacterWeightSpace_eigenvalueCocharacter γ ψ V z)

/-- **A criterion for a subgroup to lie in a Levi subgroup.** Let a faithful representation `V` be
the sum of subspaces `W i` that are stable under `Γ` and `γ`. If the homomorphism `ψ : Λ_γ → ℤ` is
constant on the eigenvalues of `γ` on each `W i`, then `Γ` centralizes the cocharacter of `ψ`. -/
theorem le_levi_eigenvalueCocharacter (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hW : ⨆ i, W i = ⊤)
    (hΓ : ∀ g ∈ Γ, ∀ i, ∀ v ∈ W i, Comodule.basePointsRepresentation (R := k) (H := H) V g v ∈ W i)
    (hγ : ∀ i, ∀ v ∈ W i, Comodule.basePointsRepresentation (R := k) (H := H) V γ v ∈ W i)
    {ψ : eigenvalueSubgroup γ →* Multiplicative ℤ}
    (hψ : ∀ i, ∀ z z' : eigenvalueSubgroup γ,
      End.HasEigenvalue (LinearMap.restrict _ (hγ i)) ((z : kˣ) : k) →
      End.HasEigenvalue (LinearMap.restrict _ (hγ i)) ((z' : kˣ) : k) → ψ z = ψ z') :
    Γ ≤ levi k (eigenvalueCocharacter γ ψ) := by
  have := hV.finite
  set l := eigenvalueCocharacter γ ψ
  choose n hn using fun i ↦
    exists_le_cocharacterWeightSpace_eigenvalueCocharacter (hγ i) (hψ i)
  -- The weight spaces are independent, so each is the sum of the `W i` that it contains.
  have heq : (fun a ↦ ⨆ (i : ι) (_ : n i = a), W i) = l.cocharacterWeightSpace V :=
    ((l.isInternal_cocharacterWeightSpace V).submodule_iSupIndep.le_iff_eq_of_iSup_eq_top (by
      rw [iSup_comm, ← hW]; simp)).1 fun a ↦ iSup₂_le fun i hi ↦ hi ▸ hn i
  intro g hg
  rw [hV.mem_levi_iff_mapsTo_basePointsRepresentation_cocharacterWeightSpace]
  intro a v hv
  have h : (⨆ (i : ι) (_ : n i = a), W i).map (Comodule.basePointsRepresentation V g) ≤
      ⨆ (i : ι) (_ : n i = a), W i := by
    simp only [Submodule.map_iSup]
    exact iSup₂_mono fun i _ ↦ Submodule.map_le_iff_le_comap.mpr (hΓ g hg i)
  rw [← heq] at hv ⊢
  exact h (Submodule.mem_map_of_mem hv)

/-- **A cocharacter that detects an eigenvalue.** Let a faithful representation `V` be the sum of
subspaces `W i` that are stable under `Γ` and `γ`, and let `U` be a saturated subgroup of `kˣ` such
that any two eigenvalues of `γ` on the same `W i` agree modulo `U`. For every `z ∈ Λ_γ` that is not
in `U` there is a homomorphism `ψ : Λ_γ → ℤ` with `ψ z ≠ 0` whose cocharacter is centralized by
`Γ`. -/
theorem exists_le_levi_eigenvalueCocharacter_and_apply_ne_one
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hW : ⨆ i, W i = ⊤)
    (hΓ : ∀ g ∈ Γ, ∀ i, ∀ v ∈ W i, Comodule.basePointsRepresentation (R := k) (H := H) V g v ∈ W i)
    (hγ : ∀ i, ∀ v ∈ W i, Comodule.basePointsRepresentation (R := k) (H := H) V γ v ∈ W i)
    {U : Subgroup kˣ} (hU : U.PowSaturated)
    (hγU : ∀ i, ∀ z z' : kˣ, End.HasEigenvalue (LinearMap.restrict _ (hγ i)) (z : k) →
      End.HasEigenvalue (LinearMap.restrict _ (hγ i)) (z' : k) → z / z' ∈ U)
    {z : eigenvalueSubgroup γ} (hz : (z : kˣ) ∉ U) :
    ∃ ψ : eigenvalueSubgroup γ →* Multiplicative ℤ,
      Γ ≤ levi k (eigenvalueCocharacter γ ψ) ∧ ψ z ≠ 1 := by
  have := hV.finiteType
  let B : AddSubgroup (Additive (eigenvalueSubgroup γ)) :=
    (U.subgroupOf (eigenvalueSubgroup γ)).toAddSubgroup
  have hmem (x : eigenvalueSubgroup γ) : Additive.ofMul x ∈ B ↔ (x : kˣ) ∈ U := by
    simp [B, Subgroup.mem_subgroupOf]
  have hB : B.NSMulSaturated := fun n x hx ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, AddSubgroup.mem_toAddSubmonoid, hmem, Subgroup.coe_pow] at hx
    exact (hU hx).imp_right (hmem x.toMul).mpr
  rw [← hmem, AddSubgroup.NSMulSaturated.mem_iff_forall_addMonoidHom_int hB] at hz
  push Not at hz
  obtain ⟨f, hf, hfz⟩ := hz
  refine ⟨f.toMultiplicativeRight, le_levi_eigenvalueCocharacter hV hW hΓ hγ fun i x y hx hy ↦ ?_,
    by simpa using hfz⟩
  have h : f (.ofMul (x / y)) = 0 := hf ((hmem _).mpr (hγU i x y hx hy))
  rw [ofMul_div, map_sub, sub_eq_zero] at h
  simp [h]

end Family

section Semisimple

variable {Γ : Type*} [Group Γ] {σ : Γ →* WithConv (H →ₐ[k] k)} {U : Subgroup kˣ} {g : Γ}

/-- The case of `exists_le_levi_eigenvalueCocharacter_and_apply_ne_one` in which the `W i` are the
irreducible subrepresentations of a semisimple `V ∘ σ`. -/
private theorem exists_range_le_levi_and_apply_ne_one
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hU : U.PowSaturated)
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∀ z z' : kˣ,
        End.HasEigenvalue (τ.toRepresentation g) (z : k) →
        End.HasEigenvalue (τ.toRepresentation g) (z' : k) → z / z' ∈ U)
    {z : eigenvalueSubgroup (σ g)} (hz : (z : kˣ) ∉ U) :
    ∃ ψ : eigenvalueSubgroup (σ g) →* Multiplicative ℤ,
      σ.range ≤ levi k (eigenvalueCocharacter (σ g) ψ) ∧ ψ z ≠ 1 := by
  refine exists_le_levi_eigenvalueCocharacter_and_apply_ne_one hV
    (Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top.mp hss) ?_
    (fun τ v hv ↦ τ.val.apply_mem_toSubmodule g hv) hU (fun τ ↦ ?_) hz
  · rintro _ ⟨x, rfl⟩ τ v hv
    exact τ.val.apply_mem_toSubmodule x hv
  · exact hg τ (Representation.isIrreducible_toRepresentation_of_isAtom τ.property)

/-- **Constituents control all eigenvalues.** Let `V` be a faithful representation of `G` with
`V ∘ σ` semisimple, and let `U` be a saturated subgroup of `kˣ` such that on each irreducible
subrepresentation of `V ∘ σ` any two eigenvalues of `g` agree modulo `U`. If the image of `σ` lies
in no Levi subgroup of a nontrivial cocharacter, then all eigenvalues of `σ g` on representations of
`G` lie in `U`. -/
theorem eigenvalueSubgroup_le_of_forall_range_le_levi_imp_eq_trivialCocharacter
    (hσ : ∀ l : H →ₐc[k] LaurentPolynomial k, σ.range ≤ levi k l → l = trivialCocharacter k H)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hU : U.PowSaturated)
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∀ z z' : kˣ,
        End.HasEigenvalue (τ.toRepresentation g) (z : k) →
        End.HasEigenvalue (τ.toRepresentation g) (z' : k) → z / z' ∈ U) :
    eigenvalueSubgroup (σ g) ≤ U := by
  intro z hz
  by_contra hzU
  obtain ⟨ψ, hψ, hne⟩ :=
    exists_range_le_levi_and_apply_ne_one hV hss hU hg (z := ⟨z, hz⟩) hzU
  rw [eigenvalueCocharacter_eq_trivialCocharacter_iff.mp (hσ _ hψ)] at hne
  exact hne (one_apply _)

/-- **Constituents control the eigenvalues on a simple representation.** Let `V` be a faithful
representation of `G` with `V ∘ σ` semisimple, and let `U` be a saturated subgroup of `kˣ` such that
on each irreducible subrepresentation of `V ∘ σ` any two eigenvalues of `g` agree modulo `U`. If
every cocharacter whose Levi subgroup contains the image of `σ` has all of `G` as its dynamic
parabolic, then any two eigenvalues of `σ g` on a simple representation of `G` agree modulo `U`. -/
theorem div_mem_of_forall_range_le_levi_imp_eq_bot
    (hσ : ∀ l : H →ₐc[k] LaurentPolynomial k, σ.range ≤ levi k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hU : U.PowSaturated)
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∀ z z' : kˣ,
        End.HasEigenvalue (τ.toRepresentation g) (z : k) →
        End.HasEigenvalue (τ.toRepresentation g) (z' : k) → z / z' ∈ U)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    [IsSimpleOrder (Subcomodule k H M)] {z z' : kˣ}
    (hz : (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)).HasEigenvalue (z : k))
    (hz' : (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)).HasEigenvalue (z' : k)) :
    z / z' ∈ U := by
  by_contra hzU
  let x : eigenvalueSubgroup (σ g) := ⟨z, mem_eigenvalueSubgroup_of_hasEigenvalue hz⟩
  let x' : eigenvalueSubgroup (σ g) := ⟨z', mem_eigenvalueSubgroup_of_hasEigenvalue hz'⟩
  obtain ⟨ψ, hψ, hne⟩ :=
    exists_range_le_levi_and_apply_ne_one hV hss hU hg (z := x / x') hzU
  -- The cocharacter of `ψ` has a single weight on `M`.
  obtain ⟨n, hn⟩ := exists_cocharacterWeightSpace_eq_top (hσ _ hψ) M
  have hpair (y : eigenvalueSubgroup (σ g))
      (hy : (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)).HasEigenvalue
        ((y : kˣ) : k)) : DiagonalizableGroup.pairing y ψ = n := by
    by_contra h
    exact End.maxGenEigenspace_ne_bot_iff.mpr hy <| eq_bot_iff.mpr <|
      (maxGenEigenspace_le_cocharacterWeightSpace_eigenvalueCocharacter _ ψ M y).trans
        ((eigenvalueCocharacter _ ψ).cocharacterWeightSpace_eq_bot_of_eq_top hn h).le
  have h := (hpair x hz).trans (hpair x' hz').symm
  rw [DiagonalizableGroup.pairing_def, DiagonalizableGroup.pairing_def] at h
  exact hne (by rw [map_div, div_eq_one, Multiplicative.toAdd.injective h])

end Semisimple

end HopfAlgebra

end TauCeti
