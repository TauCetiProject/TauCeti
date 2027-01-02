/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.LatticeBasis
public import TauCeti.NumberTheory.SecondMoment.ResidueGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The lattice-basis finite adelic unitary group and principal level of filling data

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ` of cardinality `k = #κ`, prime `N = π conj(π)`, level primes
`p₀, p₁` with product `M = p₀ p₁`, and `f` chosen places above each `pᵢ`, together with a
distinguished index `k₀ : κ`.

Over the finite adeles `𝔸_f`, the lattice basis (`TauCeti.besselLatticeBasis κ k₀ ϱ S.π`)
replaces `x_{k₀}` by `x_{k₀} / conj(π) + z / N` and transforms the standard Gram matrix
`splitGram ϱ (middleGram N)` into `splitGram ϱ (latticeMiddleGram κ k₀ N)`, which is invertible
over the integral finite adeles `Ô` (`TauCeti.isUnit_latticeMiddleGram`). Conjugation by this
change of basis gives an isomorphism `toLatticeBasis` from the standard-basis finite adelic
unitary group to the lattice-basis unitary group `latticeUnitaryGroup`.

In the lattice basis, the lattice stabiliser `K = latticeStabilizer` is the open subgroup of
elements lying in `GL_r(Ô)`; because the lattice Gram matrix is invertible, membership
in `K` is equivalent to entrywise integrality (`mem_latticeStabilizer_iff`). Reduction modulo the
chosen places defines a homomorphism `reduction : K →* ResidueGL` whose kernel is the open
principal level `K(M) = principalLevel`. For any subgroup `A` of the lattice-basis unitary group,
`reducedImage` is the image of `A ∩ K` in `ResidueGL`. Finally, `inclHFin` embeds the definite
finite adelic unitary group `U(X₀)(𝔸_f)` and `ratToFin` embeds the rational unitary group `G(E)`
into the lattice-basis unitary group.

## Main definitions

* `TauCeti.SecondMoment.Filling.latticeUnitaryGroup`: the finite adelic unitary group `GFin` in
  the lattice basis.
* `TauCeti.SecondMoment.Filling.toLatticeBasis`: the change-of-basis isomorphism from the
  standard-basis finite adelic unitary group to `latticeUnitaryGroup`.
* `TauCeti.SecondMoment.Filling.latticeStabilizer`: the integral subgroup `K = GFin ∩ GL_r(Ô)`.
* `TauCeti.SecondMoment.Filling.reduction`: reduction `K →* ResidueGL` at the chosen places.
* `TauCeti.SecondMoment.Filling.principalLevel`: the principal congruence subgroup `K(M)`.
* `TauCeti.SecondMoment.Filling.reducedImage`: the image of `A ∩ K` in `ResidueGL`.
* `TauCeti.SecondMoment.Filling.inclHFin`: the inclusion `U(X₀)(𝔸_f) →* GFin`.
* `TauCeti.SecondMoment.Filling.ratToFin`: the embedding `G(E) →* GFin`.

## Main results

* `TauCeti.SecondMoment.Filling.mem_latticeStabilizer_iff`: membership in `K` is entrywise
  integrality.
* `TauCeti.SecondMoment.Filling.isOpen_latticeStabilizer`, `isOpen_principalLevel`: `K` and
  `K(M)` are open subgroups of `GFin`.
* `TauCeti.SecondMoment.Filling.reduction_apply_apply`: the entries of the reduction of `k ∈ K`
  are the residues of the entries of `k`.
* `TauCeti.SecondMoment.Filling.reduction_apply_eq_one_iff`, `reduction_eq_one_iff`,
  `mem_principalLevel_iff_entries`: valuation criteria for trivial reduction and membership in
  `K(M)`.
* `TauCeti.SecondMoment.Filling.inclHFin_injective`, `ratToFin_injective`: injectivity of the
  embeddings of `U(X₀)(𝔸_f)` and `G(E)`.
* `TauCeti.SecondMoment.Filling.toLatticeBasis_mem_besselU_iff`,
  `TauCeti.SecondMoment.Filling.mem_principalLevel_of_besselU_mul`,
  `TauCeti.SecondMoment.Filling.inclHFin_mem_besselH`,
  `TauCeti.SecondMoment.Filling.ratToFin_mem_besselU`,
  `TauCeti.SecondMoment.Filling.ratToFin_splitInclusion`: Bessel subgroup compatibility and level
  factorization in the lattice basis.

## References

* Adapted from `New.Filling.GFin`, `New.Filling.toLatticeBasis`, `New.Filling.latticeStabilizer`,
  `New.Filling.reduction`, `New.Filling.principalLevel`, `New.Filling.reducedImage`,
  `New.Filling.inclHFin`, `New.Filling.ratToFin` and `New.Filling.coe_ratToFin` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Unfolding/Setup.lean`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### The lattice-basis unitary group and change of basis -/

/-- The finite adelic unitary group `GFin` of `V` in the lattice basis for `k₀`, preserving
`splitGram ϱ (latticeMiddleGram κ k₀ N)`. -/
abbrev latticeUnitaryGroup (k₀ : κ) : Subgroup (GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :=
  unitaryGroupOf (splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])))

/-- The change-of-basis isomorphism from the standard-basis finite adelic unitary group to the
lattice-basis unitary group `S.latticeUnitaryGroup k₀`, given by conjugation with
`TauCeti.besselLatticeBasis κ k₀ ϱ S.π`. -/
def toLatticeBasis (k₀ : κ) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E]))) ≃*
      S.latticeUnitaryGroup k₀ :=
  unitaryGroupOf.frameEquiv <| by
    rw [star_eq_conjTranspose]
    exact conjTranspose_besselLatticeBasis_mul_splitGram_mul κ k₀ ϱ S.π (S.N : 𝔸ᶠ[E])
      (by rw [mul_comm, S.π_mul_star])

/-- The forward map of `toLatticeBasis` conjugates by `besselLatticeBasis κ k₀ ϱ S.π`. -/
@[simp]
theorem coe_toLatticeBasis (k₀ : κ)
    (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])))) :
    (S.toLatticeBasis k₀ g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        besselLatticeBasis κ k₀ ϱ S.π :=
  unitaryGroupOf.coe_frameEquiv _ g

/-- The inverse map of `toLatticeBasis` conjugates by `(besselLatticeBasis κ k₀ ϱ S.π)⁻¹`. -/
@[simp]
theorem coe_toLatticeBasis_symm (k₀ : κ) (g : S.latticeUnitaryGroup k₀) :
    ((S.toLatticeBasis k₀).symm g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      besselLatticeBasis κ k₀ ϱ S.π * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ :=
  unitaryGroupOf.coe_frameEquiv_symm _ g

/-- The change of basis `S.toLatticeBasis k₀` is continuous. -/
@[fun_prop]
theorem continuous_toLatticeBasis (k₀ : κ) : Continuous (S.toLatticeBasis k₀) :=
  unitaryGroupOf.continuous_frameEquiv _

/-- The change of basis `S.toLatticeBasis k₀` preserves the unipotent Bessel subgroup `besselU`,
because `besselLatticeBasis` is block upper triangular for `splitLevel`. -/
@[simp high]
theorem toLatticeBasis_mem_besselU_iff (k₀ : κ)
    {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])))} :
    S.toLatticeBasis k₀ g ∈ besselU ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) ↔
      g ∈ besselU ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])) := by
  have hb := besselLatticeBasis_mem_blockTriangularGroup (κ := κ) (k₀ := k₀) ϱ S.π
  simp only [mem_besselU, ← mem_unitriangularSubgroup, coe_toLatticeBasis]
  refine ⟨fun h ↦ ?_, fun h ↦ conj_mem_unitriangularSubgroup hb h⟩
  have h' := conj_mem_unitriangularSubgroup (inv_mem hb) h
  simpa [mul_assoc] using h'

/-! ### The lattice stabiliser `K` -/

/-- The lattice stabiliser `K = GFin ∩ GL_r(Ô)`: the subgroup of the lattice-basis finite adelic
unitary group consisting of matrices invertible over the integral finite adeles `Ô`. -/
def latticeStabilizer (k₀ : κ) : Subgroup (S.latticeUnitaryGroup k₀) :=
  (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).range.subgroupOf (S.latticeUnitaryGroup k₀)

/-- `latticeStabilizer` is the trace on `latticeUnitaryGroup` of `GL_r(Ô)`. -/
theorem latticeStabilizer_def (k₀ : κ) :
    S.latticeStabilizer k₀ =
      (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).range.subgroupOf
        (S.latticeUnitaryGroup k₀) :=
  (rfl)

/-- Membership in `K` is membership of the underlying matrix in `GL_r(Ô)`. -/
theorem mem_latticeStabilizer_iff_mem_range_integralGL {k₀ : κ} {g : S.latticeUnitaryGroup k₀} :
    g ∈ S.latticeStabilizer k₀ ↔
      (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) ∈
        (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).range :=
  Subgroup.mem_subgroupOf

/-- **Entrywise integrality characterizes `K`.** Because the lattice-basis Gram matrix is
invertible, an element of `S.latticeUnitaryGroup k₀` lies in `S.latticeStabilizer k₀`
exactly when all of its matrix entries are integral. -/
theorem mem_latticeStabilizer_iff {k₀ : κ} {g : S.latticeUnitaryGroup k₀} :
    g ∈ S.latticeStabilizer k₀ ↔
      ∀ i j, ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])
        i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [mem_latticeStabilizer_iff_mem_range_integralGL, FiniteAdeleRing.mem_range_integralGL_iff]
  refine ⟨And.left, fun hg ↦ ⟨hg, ?_⟩⟩
  exact Subring.mem_matrix.1 <| inv_mem_matrix_of_mem_unitaryGroupOf
    (𝒪 := (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring)
    (isUnit_splitGram ϱ (isUnit_latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])))
    (fun _ ↦ star_mem_integralAdeles_iff.2) g.property (Subring.mem_matrix.2 hg)

/-- The lattice stabiliser `K` is an open subgroup of `S.latticeUnitaryGroup k₀`. -/
theorem isOpen_latticeStabilizer (k₀ : κ) :
    IsOpen (S.latticeStabilizer k₀ : Set (S.latticeUnitaryGroup k₀)) :=
  (FiniteAdeleRing.isOpenEmbedding_integralGL E (BesselIndex ϱ κ)).isOpen_range.preimage
    continuous_subtypeVal

/-! ### Reduction at the chosen places, principal level `K(M)` and reduced images -/

/-- The underlying integral matrix in `GL_r(Ô)` of an element of `K`. -/
private def latticeStabilizerToIntegralGL (k₀ : κ) :
    S.latticeStabilizer k₀ →* GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E) :=
  (MonoidHom.ofInjective
      (FiniteAdeleRing.integralGL_injective E (BesselIndex ϱ κ))).symm.toMonoidHom.comp
    ((S.latticeUnitaryGroup k₀).subtype.subgroupComap
      (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).range)

private theorem integralGL_latticeStabilizerToIntegralGL (k₀ : κ) (k : S.latticeStabilizer k₀) :
    FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) (S.latticeStabilizerToIntegralGL k₀ k) =
      ((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :=
  MonoidHom.apply_ofInjective_symm (FiniteAdeleRing.integralGL_injective E (BesselIndex ϱ κ)) _

/-- Reduction `K →* S.ResidueGL` of elements of the lattice stabiliser modulo each chosen place
above `p₀` and `p₁`. -/
def reduction (k₀ : κ) : S.latticeStabilizer k₀ →* S.ResidueGL :=
  MonoidHom.pi fun i ↦
    (FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
      (fun w : S.chosen i ↦ w.val)).comp (S.latticeStabilizerToIntegralGL k₀)

/-- If `k ∈ K` is the image of `u ∈ GL_r(Ô)`, then its reduction at a chosen place `w` is the
reduction of `u` modulo `w`. -/
theorem reduction_apply_of_integralGL {k₀ : κ} {k : S.latticeStabilizer k₀}
    {u : GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)}
    (hu : FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) u =
      ((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]))
    (i : Fin 2) (w : S.chosen i) :
    S.reduction k₀ k i w =
      GeneralLinearGroup.map
        ((IsLocalRing.residue (w.val.adicCompletionIntegers E)).comp
          (FiniteAdeleRing.integralProj E w.val)) u := by
  have hEq : S.latticeStabilizerToIntegralGL k₀ k = u :=
    FiniteAdeleRing.integralGL_injective E (BesselIndex ϱ κ) <|
      (S.integralGL_latticeStabilizerToIntegralGL k₀ k).trans hu.symm
  rw [reduction, MonoidHom.pi_apply, MonoidHom.comp_apply, hEq,
    FiniteAdeleRing.integralGLResiduePi_apply, GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

/-- The entries of the reduction of `k ∈ K` at a chosen place `w` are the residues modulo `w` of the
entries of `k`, which are integral by `mem_latticeStabilizer_iff`. -/
@[simp]
theorem reduction_apply_apply {k₀ : κ} (k : S.latticeStabilizer k₀) (i : Fin 2)
    (w : S.chosen i) (a b : BesselIndex ϱ κ) :
    S.reduction k₀ k i w a b =
      IsLocalRing.residue (w.val.adicCompletionIntegers E)
        (FiniteAdeleRing.integralProj E w.val
          ⟨((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b,
            S.mem_latticeStabilizer_iff.1 k.property a b⟩) := by
  have hu := S.integralGL_latticeStabilizerToIntegralGL k₀ k
  rw [S.reduction_apply_of_integralGL hu, GeneralLinearGroup.map_apply, RingHom.comp_apply]
  congr 2
  exact Subtype.ext <| (FiniteAdeleRing.integralGL_apply _ a b).symm.trans <|
    congrArg (fun g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E] ↦ g a b) hu

/-- An element `k ∈ K` reduces to `1` at a chosen place `w` exactly when every entry of `k - 1`
has valuation `< 1` at `w`. -/
theorem reduction_apply_eq_one_iff {k₀ : κ} {k : S.latticeStabilizer k₀}
    (i : Fin 2) (w : S.chosen i) :
    S.reduction k₀ k i w = 1 ↔
      ∀ a b, Valued.v
        (((((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b -
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w.val) < 1 := by
  have hu := S.integralGL_latticeStabilizerToIntegralGL k₀ k
  rw [S.reduction_apply_of_integralGL hu,
    FiniteAdeleRing.map_residue_comp_integralProj_eq_one_iff, hu]
  rfl

/-- An element `k ∈ K` lies in the kernel of reduction exactly when every entry of `k - 1` has
valuation `< 1` at every chosen place. -/
theorem reduction_eq_one_iff {k₀ : κ} {k : S.latticeStabilizer k₀} :
    S.reduction k₀ k = 1 ↔
      ∀ i, ∀ w ∈ S.chosen i, ∀ a b, Valued.v
        (((((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b -
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w) < 1 := by
  constructor
  · intro hk i w hw a b
    exact (S.reduction_apply_eq_one_iff i ⟨w, hw⟩).1 (congrFun (congrFun hk i) ⟨w, hw⟩) a b
  · intro h
    funext i w
    exact (S.reduction_apply_eq_one_iff i w).2 (h i w.val w.property)

/-- The principal congruence subgroup `K(M)`: the kernel of reduction `K →* S.ResidueGL`,
viewed as a subgroup of `S.latticeUnitaryGroup k₀`. -/
def principalLevel (k₀ : κ) : Subgroup (S.latticeUnitaryGroup k₀) :=
  (S.reduction k₀).ker.map (S.latticeStabilizer k₀).subtype

/-- `principalLevel` is the image of `ker reduction` in `latticeUnitaryGroup`. -/
theorem principalLevel_def (k₀ : κ) :
    S.principalLevel k₀ = (S.reduction k₀).ker.map (S.latticeStabilizer k₀).subtype :=
  (rfl)

/-- The principal level `K(M)` is contained in the lattice stabiliser `K`. -/
theorem principalLevel_le_latticeStabilizer (k₀ : κ) :
    S.principalLevel k₀ ≤ S.latticeStabilizer k₀ :=
  Subgroup.map_subtype_le _

/-- An element of `GFin` lies in `K(M)` iff it lies in `K` and reduces to `1`. -/
theorem mem_principalLevel_iff {k₀ : κ} {g : S.latticeUnitaryGroup k₀} :
    g ∈ S.principalLevel k₀ ↔ ∃ hk : g ∈ S.latticeStabilizer k₀, S.reduction k₀ ⟨g, hk⟩ = 1 := by
  rw [principalLevel_def, Subgroup.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.property, hk⟩
  · rintro ⟨hk, hred⟩
    exact ⟨⟨g, hk⟩, hred, rfl⟩

/-- An element of `K` lies in `K(M)` iff its reduction is `1`. -/
@[simp]
theorem coe_mem_principalLevel_iff {k₀ : κ} {k : S.latticeStabilizer k₀} :
    (k : S.latticeUnitaryGroup k₀) ∈ S.principalLevel k₀ ↔ S.reduction k₀ k = 1 :=
  (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).trans MonoidHom.mem_ker

/-- Entrywise characterization of `K(M)`: integral entries, with `g - 1` of valuation `< 1` at
every chosen place. -/
theorem mem_principalLevel_iff_entries {k₀ : κ} {g : S.latticeUnitaryGroup k₀} :
    g ∈ S.principalLevel k₀ ↔
      (∀ a b, ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      ∀ i, ∀ w ∈ S.chosen i, ∀ a b, Valued.v
        ((((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b -
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w) < 1 := by
  rw [mem_principalLevel_iff]
  constructor
  · rintro ⟨hk, hred⟩
    exact ⟨S.mem_latticeStabilizer_iff.1 hk, S.reduction_eq_one_iff.1 hred⟩
  · rintro ⟨hint, hval⟩
    exact ⟨S.mem_latticeStabilizer_iff.2 hint, S.reduction_eq_one_iff.2 hval⟩

/-- The principal congruence subgroup `K(M)` is an open subgroup of `S.latticeUnitaryGroup k₀`. -/
theorem isOpen_principalLevel (k₀ : κ) :
    IsOpen (S.principalLevel k₀ : Set (S.latticeUnitaryGroup k₀)) := by
  -- `K(M)` is the trace on `GFin` of the `u ∈ GL_r(Ô)` reducing to `1` at the chosen places.
  let w : (Σ i, S.chosen i) → HeightOneSpectrum (𝓞 E) := fun w ↦ w.2.val
  have hlevel : S.principalLevel k₀ =
      ((FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ) w).ker.map
        (FiniteAdeleRing.integralGL E _)).subgroupOf (S.latticeUnitaryGroup k₀) := by
    have hred {k : S.latticeStabilizer k₀} {u} (hu : FiniteAdeleRing.integralGL E _ u = k.val.val) :
        S.reduction k₀ k = 1 ↔ FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ) w u = 1 := by
      simp only [funext_iff, Sigma.forall, S.reduction_apply_of_integralGL hu,
        FiniteAdeleRing.integralGLResiduePi_apply, GeneralLinearGroup.map_comp,
        MonoidHom.comp_apply, Pi.one_apply, w]
    ext g
    rw [mem_principalLevel_iff, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨hk, h⟩
      have hu := S.integralGL_latticeStabilizerToIntegralGL k₀ ⟨g, hk⟩
      exact ⟨_, (hred hu).1 h, hu⟩
    · rintro ⟨u, hu, hug⟩
      exact ⟨S.mem_latticeStabilizer_iff_mem_range_integralGL.2 ⟨u, hug⟩, (hred hug).2 hu⟩
  rw [hlevel]
  exact (FiniteAdeleRing.isOpen_map_ker_integralGLResiduePi E (BesselIndex ϱ κ) w
    (Set.finite_range w)).preimage continuous_subtypeVal

/-- If `u * h ∈ S.principalLevel k₀` with `u ∈ besselU` and `h ∈ besselH` in the lattice-basis
unitary group, then `h ∈ S.principalLevel k₀`. -/
theorem mem_principalLevel_of_besselU_mul {k₀ : κ} {u h : S.latticeUnitaryGroup k₀}
    (hu : u ∈ besselU ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])))
    (hh : h ∈ besselH ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])))
    (huh : u * h ∈ S.principalLevel k₀) : h ∈ S.principalLevel k₀ := by
  obtain ⟨hint, hval⟩ := S.mem_principalLevel_iff_entries.1 huh
  rw [S.mem_principalLevel_iff_entries]
  refine ⟨fun a b ↦ ?_, fun i w hw a b ↦ ?_⟩
  · rcases apply_eq_or_of_mem_besselH hu hh a b with e | e <;> rw [e]
    · exact hint a b
    · by_cases hab : a = b <;> simp [Matrix.one_apply, hab, zero_mem, one_mem]
  · rcases apply_eq_or_of_mem_besselH hu hh a b with e | e <;> rw [e]
    · exact hval i w hw a b
    · simp

/-- For a subgroup `A` of `GFin`, its reduced image `Ā` in `ResidueGL`: the image of `A ∩ K`
under `reduction`. -/
def reducedImage (k₀ : κ) (A : Subgroup (S.latticeUnitaryGroup k₀)) :
    Subgroup S.ResidueGL :=
  (A.subgroupOf (S.latticeStabilizer k₀)).map (S.reduction k₀)

/-- `reducedImage` is the image of `A ∩ K` under `reduction`. -/
theorem reducedImage_def (k₀ : κ) (A : Subgroup (S.latticeUnitaryGroup k₀)) :
    S.reducedImage k₀ A = (A.subgroupOf (S.latticeStabilizer k₀)).map (S.reduction k₀) :=
  (rfl)

/-- Membership in `reducedImage k₀ A`: `s` is the reduction of an element of `A ∩ K`. -/
theorem mem_reducedImage_iff {k₀ : κ} {A : Subgroup (S.latticeUnitaryGroup k₀)}
    {s : S.ResidueGL} :
    s ∈ S.reducedImage k₀ A ↔
      ∃ k : S.latticeStabilizer k₀, (k : S.latticeUnitaryGroup k₀) ∈ A ∧ S.reduction k₀ k = s :=
  Iff.rfl

/-- `reducedImage` is monotone in the subgroup `A`. -/
theorem reducedImage_mono (k₀ : κ) : Monotone (S.reducedImage k₀) :=
  fun _ _ h ↦ Subgroup.map_mono (Subgroup.comap_mono h)

/-- The reduced image of the trivial subgroup is trivial. -/
@[simp]
theorem reducedImage_bot (k₀ : κ) : S.reducedImage k₀ ⊥ = ⊥ := by
  rw [reducedImage_def, Subgroup.bot_subgroupOf, Subgroup.map_bot]

/-- The reduced image of the whole group `GFin` is the range of `reduction`. -/
@[simp]
theorem reducedImage_top (k₀ : κ) : S.reducedImage k₀ ⊤ = (S.reduction k₀).range := by
  rw [reducedImage_def, Subgroup.top_subgroupOf, ← MonoidHom.range_eq_map]

/-- The reduced image of the principal level `K(M)` is trivial. -/
@[simp]
theorem reducedImage_principalLevel (k₀ : κ) :
    S.reducedImage k₀ (S.principalLevel k₀) = ⊥ := by
  rw [reducedImage_def, principalLevel_def, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _), Subgroup.map_ker_self]

/-! ### Embeddings of `U(X₀)(𝔸_f)` and `G(E)` into `GFin` -/

/-- The inclusion `U(X₀)(𝔸_f) →* GFin` of the finite adelic unitary group of the definite space
`X₀` into the lattice-basis finite adelic unitary group of `V`. -/
def inclHFin (k₀ : κ) :
    finiteAdelicUnitaryGroup E κ →* S.latticeUnitaryGroup k₀ :=
  (S.toLatticeBasis k₀).toMonoidHom.comp <|
    (splitInclusion ϱ (S.N : 𝔸ᶠ[E])).comp unitarySubgroupUnitsEquiv.toMonoidHom

/-- The matrix of `inclHFin k₀ h` in `GL_r(𝔸_f)` is the conjugate by `besselLatticeBasis` of
`splitInclusion ϱ N h`. -/
@[simp]
theorem coe_inclHFin (k₀ : κ) (h : finiteAdelicUnitaryGroup E κ) :
    (S.inclHFin k₀ h : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ *
        (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv h) :
          GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        besselLatticeBasis κ k₀ ϱ S.π :=
  unitaryGroupOf.coe_frameEquiv _ _

/-- The inclusion `inclHFin` of `U(X₀)(𝔸_f)` into `GFin` is injective. -/
theorem inclHFin_injective (k₀ : κ) : Function.Injective (S.inclHFin k₀) :=
  (S.toLatticeBasis k₀).injective.comp <|
    (splitInclusion_injective (S.N : 𝔸ᶠ[E])).comp unitarySubgroupUnitsEquiv.injective

/-- The image of `U(X₀)(𝔸_f)` under `S.inclHFin k₀` lies in `besselH` of the lattice-basis unitary
group: `besselLatticeBasis` fixes `e_a`, `z`, and `e*_a`. -/
@[simp high]
theorem inclHFin_mem_besselH (k₀ : κ) (h : finiteAdelicUnitaryGroup E κ) :
    S.inclHFin k₀ h ∈ besselH ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
  have hb := besselLatticeBasis_mem_columnRowFixingSubgroup (κ := κ) (k₀ := k₀) ϱ S.π
  have hs : (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv h) :
      GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) ∈
      columnRowFixingSubgroup 𝔸ᶠ[E] {j : BesselIndex ϱ κ | besselFloor j < ϱ + 1} ∅ :=
    mem_columnRowFixingSubgroup_iff.2 ⟨fun j hj i ↦
      (mem_floorFixingSubgroup ϱ _).1
        (splitInclusion_mem_floorFixingSubgroup (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv h)) i j hj,
      by simp⟩
  have hconj := mul_mem (mul_mem (inv_mem hb) hs) hb
  rw [besselH, mem_floorFixingSubgroup]
  intro i j hj
  simpa only [coe_inclHFin] using (mem_columnRowFixingSubgroup_iff.1 hconj).1 j hj i

/-- The embedding `G(E) →* GFin` of the rational unitary group into the lattice-basis finite
adelic unitary group: map entries via `algebraMap E 𝔸ᶠ[E]`, then change to the lattice basis. -/
def ratToFin (k₀ : κ) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))) →* S.latticeUnitaryGroup k₀ :=
  (S.toLatticeBasis k₀).toMonoidHom.comp <|
    (MulEquiv.subgroupCongr (congrArg unitaryGroupOf <| by
      rw [map_splitGram, map_middleGram, map_natCast])).toMonoidHom.comp
      (unitaryGroupOf.map (f := algebraMap E 𝔸ᶠ[E]) fun x ↦ algebraMap_star_comm x)

/-- The matrix of `ratToFin k₀ γ` in `GL_r(𝔸_f)` is the conjugate by `besselLatticeBasis` of the
finite adelic image of `γ`. -/
@[simp]
theorem coe_ratToFin (k₀ : κ)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    (S.ratToFin k₀ γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ *
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) *
        besselLatticeBasis κ k₀ ϱ S.π := by
  rw [ratToFin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coe_toLatticeBasis,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.subgroupCongr_apply,
    unitaryGroupOf.coe_map]

/-- The embedding `ratToFin` of `G(E)` into `GFin` is injective. -/
theorem ratToFin_injective (k₀ : κ) : Function.Injective (S.ratToFin k₀) := by
  intro γ₁ γ₂ h
  have hgl : GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ₁ : GL (BesselIndex ϱ κ) E) =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ₂ : GL (BesselIndex ϱ κ) E) := by
    have h1 := congrArg (fun x : S.latticeUnitaryGroup k₀ ↦ (x : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])) h
    simp only [coe_ratToFin, mul_left_inj, mul_right_inj] at h1
    exact h1
  exact Subtype.ext <|
    GeneralLinearGroup.map_injective
      (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E)) hgl

/-- `S.ratToFin k₀` carries `besselU` over `E` into `besselU` in the lattice-basis unitary group. -/
theorem ratToFin_mem_besselU (k₀ : κ)
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ besselU ϱ (middleGram (κ := κ) (S.N : E))) :
    S.ratToFin k₀ u ∈ besselU ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
  rw [ratToFin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, toLatticeBasis_mem_besselU_iff,
    mem_besselU, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.subgroupCongr_apply,
    unitaryGroupOf.coe_map, GeneralLinearGroup.val_map_apply]
  exact ((mem_besselU ϱ _).1 hu).map (algebraMap E 𝔸ᶠ[E])

/-- `S.ratToFin k₀` carries `splitInclusion ϱ N a` to `S.inclHFin k₀` of the finite rational
embedding of `a` in the standard space `I_κ`. -/
theorem ratToFin_splitInclusion (k₀ : κ) (a : unitaryGroup κ E) :
    S.ratToFin k₀ (splitInclusion ϱ (S.N : E) a) =
      S.inclHFin k₀ ((FramedHermitianSpace.standard E κ).finiteRationalEmbedding
        ((unitaryEquivOfEq (by
          rw [FramedHermitianSpace.gram_standard]; exact unitaryGroupOf_one)).symm a)) := by
  apply Subtype.ext
  simp only [coe_ratToFin, coe_inclHFin]
  congr 2
  apply Units.ext
  simp [GeneralLinearGroup.val_map_apply, coe_splitInclusion, Matrix.fromBlocks_map,
    Matrix.map_one, Matrix.map_zero]

end TauCeti.SecondMoment.Filling
