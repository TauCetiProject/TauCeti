/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.Analysis.Fourier.Pontryagin.Torus
public import TauCeti.Topology.Algebra.PontryaginDual
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.RepresentationTheory.Compact.Commutative
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity

/-!
# Characters vanishing on a closed subgroup of a compact abelian group

Let `G` be a compact Hausdorff abelian group, such as a torus `(S¹)^ι`. Its continuous characters
`χ : G → S¹` separate its points (`PontryaginDual.exists_apply_ne_one_of_compactSpace`): by the
Peter–Weyl theorem some finite-dimensional continuous representation moves a given `g ≠ 1`, and
such a representation has a basis of weight vectors, one of whose characters moves `g`.

This file proves that the characters also separate the points of every quotient `G ⧸ H` by a
closed subgroup: if `x ∉ H`, some character is trivial on `H` but not at `x`
(`Subgroup.exists_mem_pontryaginAnnihilator_apply_ne_one`). Equivalently, a closed subgroup is the
common kernel of the characters vanishing on it
(`Subgroup.mem_iff_forall_mem_pontryaginAnnihilator_apply_eq_one`), and its annihilator is trivial
only when the subgroup is everything (`Subgroup.pontryaginAnnihilator_eq_bot_iff`).

The proof averages over the normalized Haar measure `μ` of the compact group `H`. For a character
`χ` nontrivial on `H` the integral `∫_H χ dμ` vanishes by invariance, so the two functionals
`f ↦ ∫_H f(h) dμ` and `f ↦ ∫_H f(x h) dμ` on `C(G, ℂ)` both send `χ` to `0`; on a character
trivial on `H` they differ by the factor `χ(x)`. If every character trivial on `H` were `1` at `x`,
the two functionals would agree on all characters, whose span is dense by the Stone–Weierstrass
theorem (`PontryaginDual.dense_span_range_toContinuousMapCircle`), hence everywhere. A Urysohn
function equal to `1` on `H` and `0` on the disjoint closed coset `x H` tells them apart.

Every character of the torus `T = (S¹)^ι` is `t ↦ ∏ᵢ tᵢ ^ mᵢ` for an integer weight `m`. So for a
closed subgroup `H` of `T` and `x ∉ H` there is a weight trivial on `H` and not at `x`
(`TauCeti.exists_circleProductCharacter_mem_pontryaginAnnihilator_apply_ne_one`), and a proper
closed subgroup, such as the stabilizer of a point that `T` does not fix, is annihilated by a
nonzero weight (`TauCeti.exists_ne_zero_circleProductCharacter_mem_pontryaginAnnihilator`). The
Euler classes of such weights are the ones inverted in the localization theorem of equivariant
cohomology (Atiyah–Bott, §3).

## Main results

* `PontryaginDual.toContinuousMapCircle`: a character as a complex-valued continuous function,
  multiplicative and sending inverses to complex conjugates (`star_toContinuousMapCircle`).
* `PontryaginDual.exists_apply_ne_one_of_compactSpace`: the characters of a compact Hausdorff
  abelian group separate its points.
* `PontryaginDual.dense_span_range_toContinuousMapCircle`: their span is dense in `C(G, ℂ)`. This
  is the multiplicative form of `AddChar.dense_span_range_addCharContinuousMap`.
* `PontryaginDual.integral_eq_zero_of_apply_ne_one`: a nontrivial character has integral `0`
  against a left-invariant measure.
* `Subgroup.exists_mem_pontryaginAnnihilator_apply_ne_one`: the characters separate the points
  outside a closed subgroup from it.
* `Subgroup.mem_iff_forall_mem_pontryaginAnnihilator_apply_eq_one`: a closed subgroup is the
  common kernel of its annihilator.
* `Subgroup.pontryaginAnnihilator_eq_bot_iff`: only the whole group has trivial annihilator.
* `TauCeti.exists_circleProductCharacter_mem_pontryaginAnnihilator_apply_ne_one`,
  `TauCeti.exists_ne_zero_circleProductCharacter_mem_pontryaginAnnihilator`: the same statements
  for integer weights on the torus `(S¹)^ι`.

## References

* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), §2.1 (annihilators).
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016), Chapter 4.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984),
  §3 (the weights annihilating the stabilizers in the localization theorem).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace PontryaginDual

section Monoid

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- A character `χ : G → S¹` as a complex-valued continuous function, the multiplicative
counterpart of `AddChar.toContinuousMapCircle`. -/
def toContinuousMapCircle (χ : PontryaginDual G) : C(G, ℂ) :=
  ⟨fun x ↦ (χ x : ℂ), continuous_subtypeVal.comp χ.continuous⟩

@[simp]
theorem toContinuousMapCircle_apply (χ : PontryaginDual G) (x : G) :
    χ.toContinuousMapCircle x = (χ x : ℂ) :=
  (rfl)

@[simp]
theorem toContinuousMapCircle_one : (1 : PontryaginDual G).toContinuousMapCircle = 1 := by
  ext
  simp

@[simp]
theorem toContinuousMapCircle_mul (χ ψ : PontryaginDual G) :
    (χ * ψ).toContinuousMapCircle = χ.toContinuousMapCircle * ψ.toContinuousMapCircle := by
  ext
  simp

/-- Complex conjugation of the lift of a character is the lift of the inverse character. -/
@[simp]
theorem star_toContinuousMapCircle (χ : PontryaginDual G) :
    star χ.toContinuousMapCircle = χ⁻¹.toContinuousMapCircle := by
  ext
  simp [← Circle.coe_inv_eq_conj]

/-- The complex lifts of the characters form a monoid homomorphism into `C(G, ℂ)`. -/
private def toContinuousMapCircleHom : PontryaginDual G →* C(G, ℂ) where
  toFun := toContinuousMapCircle
  map_one' := toContinuousMapCircle_one
  map_mul' := toContinuousMapCircle_mul

end Monoid

section Group

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Orthogonality of characters.** For a left-invariant measure, the integral of a character
that is not identically `1` vanishes. -/
theorem integral_eq_zero_of_apply_ne_one [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
    [μ.IsMulLeftInvariant] {χ : PontryaginDual G} {g : G} (hg : χ g ≠ 1) :
    ∫ x, (χ x : ℂ) ∂μ = 0 := by
  have h : ∫ x, (χ (g * x) : ℂ) ∂μ = ∫ x, (χ x : ℂ) ∂μ :=
    integral_mul_left_eq_self (fun x ↦ (χ x : ℂ)) g
  have h' : ∫ x, (χ (g * x) : ℂ) ∂μ = (χ g : ℂ) * ∫ x, (χ x : ℂ) ∂μ := by
    rw [← integral_const_mul]
    congr 1 with x
    rw [_root_.map_mul, Circle.coe_mul]
  have hg' : (χ g : ℂ) ≠ 1 := by rwa [Ne, Circle.coe_eq_one]
  rw [h'] at h
  exact (mul_left_eq_self₀.mp h).resolve_left hg'

end Group

section CompactCommGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T1Space G]

/-- **Characters separate the points of a compact abelian group.** Every `g ≠ 1` of a compact
Hausdorff abelian group is moved by some continuous character `χ : G → S¹`. -/
theorem exists_apply_ne_one_of_compactSpace {g : G} (hg : g ≠ 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  -- Peter–Weyl: a finite-dimensional continuous representation `π` has `π g ≠ π 1`.
  obtain ⟨n, π, hπ, hne⟩ := TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℂ) g 1 hg
  -- It has a basis of weight vectors; if every character fixed `g`, so would `π`.
  obtain ⟨b, χ, hχ⟩ := Representation.exists_basis_apply_eq_smul_of_continuous π.toRepresentation
    fun f v ↦ (LinearMap.continuous_of_finiteDimensional f).comp (hπ.clm_apply continuous_const)
  by_contra! h
  refine hne (ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_))
  simpa [h, ContRepresentation.toMonoidHom_apply] using hχ g j

/-- **Stone–Weierstrass density of characters.** The complex lifts of the continuous characters of
a compact Hausdorff abelian group `G` span a dense subspace of `C(G, ℂ)`. -/
theorem dense_span_range_toContinuousMapCircle :
    Dense (Submodule.span ℂ (range (toContinuousMapCircle (G := G))) : Set C(G, ℂ)) := by
  let c : PontryaginDual G →* C(G, ℂ) := toContinuousMapCircleHom
  have hc : range c = range (toContinuousMapCircle (G := G)) := rfl
  -- The range is closed under `star`, which inverts characters.
  have hstar : star (range c) ⊆ range c := by
    rintro f ⟨χ, hχ⟩
    exact ⟨χ⁻¹, by rw [← star_star f, ← hχ]; exact (star_toContinuousMapCircle χ).symm⟩
  have hsepA : (StarAlgebra.adjoin ℂ (range c)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_compactSpace (g := x⁻¹ * y) (by
      rwa [Ne, inv_mul_eq_one])
    refine ⟨c χ, ⟨c χ, StarAlgebra.subset_adjoin ℂ _ ⟨χ, rfl⟩, rfl⟩, fun h ↦ hχ ?_⟩
    have hxy' : χ x = χ y := Circle.ext (by simpa [c, toContinuousMapCircleHom] using h)
    rw [_root_.map_mul, map_inv, hxy', inv_mul_cancel]
  have htop : (StarAlgebra.adjoin ℂ (range c)).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsepA
  have hcoe : (StarAlgebra.adjoin ℂ (range c) : Set C(G, ℂ)) = Submodule.span ℂ (range c) := by
    rw [← StarSubalgebra.coe_toSubalgebra, ← Subalgebra.coe_toSubmodule,
      StarAlgebra.adjoin_eq_span, union_eq_self_of_subset_right hstar, MonoidHom.mclosure_range,
      MonoidHom.coe_mrange]
  intro f
  rw [← hc, ← hcoe, ← StarSubalgebra.topologicalClosure_coe, htop]
  trivial

end CompactCommGroup

end PontryaginDual

namespace Subgroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T1Space G]

/-- If every character trivial on the compact subgroup `H` is trivial at `x`, then averaging over
`H` against a finite left-invariant measure does not tell a continuous function from its translate
by `x`: both functionals agree on the characters, whose span is dense. -/
private theorem integral_apply_mul_eq_integral {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
    [CompactSpace H] (μ : Measure H) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {x : G}
    (hx : ∀ χ ∈ H.pontryaginAnnihilator, χ x = 1) (f : C(G, ℂ)) :
    ∫ h, f (x * h) ∂μ = ∫ h, f h ∂μ := by
  let L : C(H, G) → C(G, ℂ) →ₗ[ℂ] ℂ := fun i ↦
    { toFun f := ∫ h, f (i h) ∂μ
      map_add' f g := integral_add ((f.comp i).integrable μ) ((g.comp i).integrable μ)
      map_smul' c f := integral_smul c _ }
  have hL (i : C(H, G)) (f : C(G, ℂ)) : L i f = ∫ h, f (i h) ∂μ := rfl
  have hLcont (i : C(H, G)) : Continuous (L i) := by
    simp only [funext (hL i)]
    exact TauCeti.continuous_integral_continuousMap.comp (ContinuousMap.continuous_precomp i)
  let i₁ : C(H, G) := ⟨fun h ↦ x * h, continuous_const.mul continuous_subtypeVal⟩
  let i₂ : C(H, G) := ⟨Subtype.val, continuous_subtypeVal⟩
  -- The two functionals agree on every character: both vanish on those nontrivial on `H`.
  have hchar (χ : PontryaginDual G) :
      L i₁ χ.toContinuousMapCircle = L i₂ χ.toContinuousMapCircle := by
    have hmul : L i₁ χ.toContinuousMapCircle = χ x * L i₂ χ.toContinuousMapCircle := by
      simp [hL, i₁, i₂, integral_const_mul]
    by_cases hχ : χ ∈ H.pontryaginAnnihilator
    · rw [hmul, hx χ hχ, Circle.coe_one, one_mul]
    · obtain ⟨h, hh, hχh⟩ : ∃ h ∈ H, χ h ≠ 1 := by simpa using hχ
      have h₀ : L i₂ χ.toContinuousMapCircle = 0 :=
        PontryaginDual.integral_eq_zero_of_apply_ne_one μ
          (χ := χ.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype H)) (g := ⟨h, hh⟩) hχh
      rw [hmul, h₀, mul_zero]
  -- By density of the span of the characters they agree everywhere.
  have hsub : Submodule.span ℂ (range (PontryaginDual.toContinuousMapCircle (G := G))) ≤
      LinearMap.ker (L i₁ - L i₂) :=
    Submodule.span_le.mpr (range_subset_iff.mpr fun χ ↦ by simp [hchar χ])
  have hcl : IsClosed (LinearMap.ker (L i₁ - L i₂) : Set C(G, ℂ)) :=
    isClosed_eq ((hLcont i₁).sub (hLcont i₂)) continuous_const
  have hf := closure_minimal hsub hcl
    ((PontryaginDual.dense_span_range_toContinuousMapCircle (G := G)).closure_eq ▸ mem_univ f)
  simpa [sub_eq_zero, hL, i₁, i₂] using hf

/-- **Characters separate a closed subgroup from the points outside it.** For every closed
subgroup `H` of a compact Hausdorff abelian group `G` and every `x ∉ H`, some continuous character
is trivial on `H` but not at `x`. -/
theorem exists_mem_pontryaginAnnihilator_apply_ne_one {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {x : G} (hx : x ∉ H) :
    ∃ χ ∈ H.pontryaginAnnihilator, χ x ≠ 1 := by
  by_contra! hcon
  -- Average over the normalized Haar measure of the compact group `H`.
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let μ : Measure H := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    simpa [TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))⟩
  -- A Urysohn function equal to `0` on the coset `x H` and `1` on `H` has different averages.
  obtain ⟨u, hu₀, hu₁, -⟩ := exists_continuous_zero_one_of_isClosed
    ((Homeomorph.mulLeft x).isClosedMap _ hH) hH
    (disjoint_left.mpr fun _ ⟨h, hh, hxh⟩ hg ↦ hx (by
      rw [← hxh] at hg
      simpa using H.mul_mem hg (H.inv_mem hh)))
  have h := integral_apply_mul_eq_integral μ hcon
    ⟨fun g ↦ (u g : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  simp [fun h : H ↦ hu₁ h.property,
    fun h : H ↦ hu₀ (⟨h, h.property, rfl⟩ : x * h ∈ (Homeomorph.mulLeft x) '' H)] at h

/-- **A closed subgroup is the common kernel of its annihilator.** An element `x` of a compact
Hausdorff abelian group lies in a closed subgroup `H` exactly when every continuous character
trivial on `H` is trivial at `x`. -/
theorem mem_iff_forall_mem_pontryaginAnnihilator_apply_eq_one {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {x : G} :
    x ∈ H ↔ ∀ χ ∈ H.pontryaginAnnihilator, χ x = 1 := by
  refine ⟨fun hx χ hχ ↦ mem_pontryaginAnnihilator.mp hχ x hx, fun h ↦ ?_⟩
  by_contra hx
  obtain ⟨χ, hχ, hχx⟩ := exists_mem_pontryaginAnnihilator_apply_ne_one hH hx
  exact hχx (h χ hχ)

/-- **Only the whole group has trivial annihilator.** A closed subgroup of a compact Hausdorff
abelian group is annihilated by a nontrivial continuous character exactly when it is proper. -/
theorem pontryaginAnnihilator_eq_bot_iff {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    H.pontryaginAnnihilator = ⊥ ↔ H = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_iff_forall_mem_pontryaginAnnihilator_apply_eq_one hH]
    intro χ hχ
    rw [h, mem_bot] at hχ
    simp [hχ]
  · rw [eq_bot_iff]
    intro χ hχ
    rw [mem_bot]
    exact PontryaginDual.ext fun x ↦ by
      simpa using mem_pontryaginAnnihilator.mp hχ x (h ▸ mem_top x)

end Subgroup

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Weights separate a closed subgroup of a torus from the points outside it.** For a closed
subgroup `H` of `(S¹)^ι` and `z ∉ H`, some integer weight `m` has `∏ᵢ hᵢ ^ mᵢ = 1` for every
`h ∈ H` but `∏ᵢ zᵢ ^ mᵢ ≠ 1`. -/
theorem exists_circleProductCharacter_mem_pontryaginAnnihilator_apply_ne_one
    {H : Subgroup (ι → Circle)} (hH : IsClosed (H : Set (ι → Circle))) {z : ι → Circle}
    (hz : z ∉ H) :
    ∃ m : ι → ℤ, circleProductCharacter m ∈ H.pontryaginAnnihilator ∧
      circleProductCharacter m z ≠ 1 := by
  obtain ⟨χ, hχ, hχz⟩ := H.exists_mem_pontryaginAnnihilator_apply_ne_one hH hz
  obtain ⟨m, rfl⟩ := circleProductCharacter_surjective χ
  exact ⟨m, hχ, hχz⟩

/-- **A proper closed subgroup of a torus is annihilated by a nonzero weight.** For a closed
subgroup `H ≠ ⊤` of `(S¹)^ι`, for instance the stabilizer of a point that the torus does not fix,
some nonzero integer weight `m` has `∏ᵢ hᵢ ^ mᵢ = 1` for every `h ∈ H`. -/
theorem exists_ne_zero_circleProductCharacter_mem_pontryaginAnnihilator
    {H : Subgroup (ι → Circle)} (hH : IsClosed (H : Set (ι → Circle))) (hHtop : H ≠ ⊤) :
    ∃ m : ι → ℤ, m ≠ 0 ∧ circleProductCharacter m ∈ H.pontryaginAnnihilator := by
  obtain ⟨z, hz⟩ := SetLike.exists_notMem_of_ne_top H hHtop
  obtain ⟨m, hm, hmz⟩ := exists_circleProductCharacter_mem_pontryaginAnnihilator_apply_ne_one hH hz
  refine ⟨m, ?_, hm⟩
  rintro rfl
  simp at hmz

end TauCeti
