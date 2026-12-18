/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.CharacterPeriod
public import TauCeti.NumberTheory.Padics.Complex.FontaineTheta

/-!
# Specializing an unramified character period to the p-adic complex numbers

The Witt-vector period for a character trivial on inertia near the identity specializes via
Fontaine's theta map to a nonzero period in the p-adic complex numbers. On the open subgroup
fixing the coefficient ring, the tensor Galois action on the Witt-vector factor agrees under
theta with the usual Galois action on the p-adic complex numbers.

This provides the period existence direction of the local character criterion near the
identity, using the existing construction of unramified Witt-vector periods.
-/

public section

open Filter Topology TensorProduct
open scoped TensorProduct WittVector

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- On automorphisms fixing the coefficient ring, the theta specialization commutes with
the Galois action on the Witt-vector factor. -/
theorem fontaineThetaTensor_mapTensor_eq_smul_of_fixed_coeffRing
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hs : ∀ o : O.val, s (o : PadicAlgCl p) = o)
    (z : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val) :
    fontaineThetaTensor O
        (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) z) =
      s • fontaineThetaTensor O z := by
  induction z using TensorProduct.inductionOn with
  | tmul w o =>
    rw [fontaineThetaTensor_mapTensor_tmul, fontaineThetaTensor_tmul,
      PadicComplex.algEquiv_smul_mul]
    congr 1
    change ((o : PadicAlgCl p) : ℂ_[p]) = s • ((o : PadicAlgCl p) : ℂ_[p])
    rw [UniformSpace.Completion.algEquiv_smul_coe, hs o]
  | add x y hx hy =>
    simp only [map_add, PadicComplex.algEquiv_smul_add, hx, hy]

/-- Every coefficient ring is fixed by the image of an open neighborhood of the identity
under a continuous Galois homomorphism. -/
theorem eventually_fixed_coeffRing
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : Continuous j)
    (O : PadicAlgCl.CoeffRing p) : ∀ᶠ g : Γ in 𝓝 1, ∀ o : O.val, j g (o : PadicAlgCl p) = o := by
  obtain ⟨K, hK⟩ := O.exists_mem_iff
  have h₁ := (IntermediateField.fixingSubgroup_isOpen K.toIntermediateField).mem_nhds
    K.toIntermediateField.fixingSubgroup.one_mem
  have hnhds : j ⁻¹' (K.toIntermediateField.fixingSubgroup :
      Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ∈ 𝓝 (1 : Γ) :=
    hj.continuousAt.preimage_mem_nhds (by simpa only [map_one] using h₁)
  exact Filter.mem_of_superset hnhds fun g hg o ↦
    (K.toIntermediateField.mem_fixingSubgroup_iff (j g)).mp hg _ ((hK o).mp o.property).2

/-- A continuous character trivial on inertia near the identity has a nonzero period in
the p-adic complex numbers, transforming by the inverse character near the identity. -/
theorem exists_nonzero_period_of_character
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl p)ˣ} (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) :
    ∃ y : ℂ_[p], y ≠ 0 ∧ ∀ᶠ g : Γ in 𝓝 1,
      j g • y = algebraMap (PadicAlgCl p) ℂ_[p] (ν g⁻¹ : PadicAlgCl p) * y := by
  obtain ⟨O, z, hz, -, hrel⟩ := exists_period_of_character hj hν hν_inertia
  let y := fontaineThetaTensor O z
  refine ⟨y, (hz.map (fontaineThetaTensor O)).ne_zero, ?_⟩
  refine ((eventually_fixed_coeffRing hj.continuous O).and hrel).mono ?_
  rintro g ⟨hfix, o, ho, ho'⟩
  calc
    j g • y = fontaineThetaTensor O
        (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv (j g)).toRingHom) z) :=
      (fontaineThetaTensor_mapTensor_eq_smul_of_fixed_coeffRing O (j g) hfix z).symm
    _ = _ := by
      rw [ho, map_mul, fontaineThetaTensor_one_tmul, ho']


/-- A continuous character with finite image on inertia has a nonzero period in the p-adic
complex numbers near the identity. -/
theorem exists_nonzero_period_of_finite_inertia_character
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl p)ˣ} (hν : Continuous ν)
    (hfin : (ν '' (j ⁻¹' ((PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : Set _))).Finite) :
    ∃ y : ℂ_[p], y ≠ 0 ∧ ∀ᶠ g : Γ in 𝓝 1,
      j g • y = algebraMap (PadicAlgCl p) ℂ_[p] (ν g⁻¹ : PadicAlgCl p) * y := by
  let I := (PadicAlgCl.integerValuationSubring p).inertiaGroup
    (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
  let S := ν '' (j ⁻¹' (I : Set _))
  have hclosed : IsClosed (S \ {1}) := (hfin.sdiff : (S \ {1}).Finite).isClosed
  have hnhds : (S \ {1})ᶜ ∈ 𝓝 (1 : (PadicAlgCl p)ˣ) :=
    hclosed.isOpen_compl.mem_nhds (by simp)
  have hnear : ν ⁻¹' (S \ {1})ᶜ ∈ 𝓝 (1 : Γ) :=
    hν.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hnhds)
  refine exists_nonzero_period_of_character hj hν (Filter.mem_of_superset hnear ?_)
  intro g hg hgI
  have hgI' : (j g)⁻¹ ∈ I := by
    exact (ValuationSubring.mem_inertiaGroup_iff _ _).mpr hgI
  have hgI'' : j g ∈ I := by simpa only [inv_inv] using I.inv_mem hgI'
  by_contra hne
  exact hg ⟨⟨g, hgI'', rfl⟩, hne⟩

end TauCeti.PadicComplexInt
