/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.Torsion.Free.Quotient
import TauCeti.MeasureTheory.Group.FundamentalDomain.Trivial
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The Haar measure on the real vector space of rational characters

Let `G = Spec H` be an affine group scheme over `k` whose group of characters `X*_k(G)` is finitely
generated. The real vector space `a_G = Hom_ℤ(X*_k(G), ℝ)` contains the lattice
`Hom_ℤ(X*_k(G), ℤ)` of the elements that pair integrally with every character. This file defines the
Haar measure on `a_G` which gives the fundamental domains of this lattice measure one. It is the
measure used to normalize the invariant measure on the automorphic quotient `G(K)\G(𝔸_K)^1`.

Characters of finite order pair to zero with all of `a_G`. So a basis of `X*_k(G)` modulo torsion
gives coordinates on `a_G`, in which the lattice is the group of integral vectors.

## Main declarations

* `TauCeti.RealCharacterSpace.integralLattice`: the lattice `Hom_ℤ(X*_k(G), ℤ)` in `a_G`. It is
  countable and has a fundamental domain.
* `TauCeti.RealCharacterSpace.latticeMeasure`: the Haar measure on `a_G`.
* `MeasureTheory.IsAddFundamentalDomain.latticeMeasure_eq_one`: fundamental domains of the lattice
  have measure one.
* `MeasureTheory.IsAddFundamentalDomain.eq_latticeMeasure`: this determines the Haar measure.
* `TauCeti.RealCharacterSpace.latticeMeasure_eq_dirac`: if `G` has only finitely many characters,
  the measure is the point mass on `a_G = 0`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

noncomputable section

open MeasureTheory Module Set

namespace TauCeti.RealCharacterSpace

section Lattice

variable (k H : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- The **integral lattice** `Hom_ℤ(X*_k(G), ℤ)` in `a_G`: the elements that take integral values at
all characters. -/
def integralLattice : AddSubgroup (RealCharacterSpace k H) where
  carrier := {a | ∀ χ : GroupLike k H, ∃ n : ℤ, a χ = n}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' ha hb χ := by
    obtain ⟨m, hm⟩ := ha χ
    obtain ⟨n, hn⟩ := hb χ
    exact ⟨m + n, by simp [hm, hn]⟩
  neg_mem' ha χ := by
    obtain ⟨n, hn⟩ := ha χ
    exact ⟨-n, by simp [hn]⟩

variable {k H} in
@[simp]
theorem mem_integralLattice {a : RealCharacterSpace k H} :
    a ∈ integralLattice k H ↔ ∀ χ : GroupLike k H, ∃ n : ℤ, a χ = n :=
  Iff.rfl

/-- The real vector space `a_G` carries the Borel σ-algebra of its topology. -/
instance : MeasurableSpace (RealCharacterSpace k H) := borel _

instance : BorelSpace (RealCharacterSpace k H) := ⟨rfl⟩

end Lattice

variable (k H : Type*) [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]

/-! ### Coordinates -/

section Coordinates

/-- The characters modulo torsion. -/
private abbrev CharactersModTorsion : Type _ :=
  Additive (GroupLike k H) ⧸ Submodule.torsion ℤ (Additive (GroupLike k H))

variable {k H} {ι : Type*}

/-- The case `N = ℝ` of `TauCeti.bijective_lcomp_mkQ_torsion`, for precomposition as a real linear
map. -/
private theorem bijective_lcomp_mkQ : Function.Bijective
    ((Submodule.torsion ℤ (Additive (GroupLike k H))).mkQ.lcomp ℝ ℝ) :=
  -- `LinearMap.lcomp` has the same underlying map for the scalars `ℤ` and `ℝ`.
  bijective_lcomp_mkQ_torsion (R := ℤ) (N := ℝ)

/-- The elements of `a_G` are the homomorphisms to `ℝ` from the characters modulo torsion. -/
private def modTorsionEquiv : (CharactersModTorsion k H →ₗ[ℤ] ℝ) ≃ₗ[ℝ] RealCharacterSpace k H :=
  (LinearEquiv.ofBijective ((Submodule.torsion ℤ (Additive (GroupLike k H))).mkQ.lcomp ℝ ℝ)
    bijective_lcomp_mkQ).trans
      ((addMonoidHomLequivInt ℝ).symm.trans (linearEquiv k H).symm)

private theorem modTorsionEquiv_apply (f : CharactersModTorsion k H →ₗ[ℤ] ℝ) (χ : GroupLike k H) :
    modTorsionEquiv f χ = f (Submodule.Quotient.mk (.ofMul χ)) := by
  rw [modTorsionEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, linearEquiv_symm_apply,
    addMonoidHomLequivInt_symm_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.ofBijective_apply,
    LinearMap.lcomp_apply, Submodule.mkQ_apply]

/-- The coordinates on `a_G` given by a basis of the characters modulo torsion: the values at the
basis. -/
private def coordEquiv (b : Basis ι ℤ (CharactersModTorsion k H)) :
    RealCharacterSpace k H ≃ₗ[ℝ] (ι → ℝ) :=
  ((b.constr ℝ).trans modTorsionEquiv).symm

/-- The pairing of `a` with a character, in terms of the coordinates of `a`. -/
private theorem constr_coordEquiv_mk (b : Basis ι ℤ (CharactersModTorsion k H))
    (a : RealCharacterSpace k H) (χ : GroupLike k H) :
    b.constr ℝ (coordEquiv b a) (Submodule.Quotient.mk (.ofMul χ)) = a χ := by
  rw [← modTorsionEquiv_apply, ← LinearEquiv.trans_apply, coordEquiv, LinearEquiv.apply_symm_apply]

/-- In coordinates, the integral lattice is the group of integral vectors. -/
private theorem mem_integralLattice_iff_coordEquiv [Finite ι]
    (b : Basis ι ℤ (CharactersModTorsion k H)) {a : RealCharacterSpace k H} :
    a ∈ integralLattice k H ↔
      coordEquiv b a ∈ (Submodule.span ℤ (range (Pi.basisFun ℝ ι))).toAddSubgroup := by
  rw [Submodule.mem_toAddSubgroup, Basis.mem_span_iff_repr_mem]
  refine ⟨fun h i ↦ ?_, fun h χ ↦ ?_⟩
  · obtain ⟨χ, hχ⟩ := Submodule.Quotient.mk_surjective _ (b i)
    obtain ⟨n, hn⟩ := h χ.toMul
    exact ⟨n, by simp [← hn, ← constr_coordEquiv_mk b, hχ]⟩
  · choose n hn using h
    have h0 : b.constr ℝ (coordEquiv b a) = (Int.castAddHom ℝ).toIntLinearMap ∘ₗ b.constr ℤ n :=
      b.ext fun i ↦ by simpa using (hn i).symm
    exact ⟨b.constr ℤ n (Submodule.Quotient.mk (.ofMul χ)),
      (constr_coordEquiv_mk b a χ).symm.trans (LinearMap.congr_fun h0 _)⟩

/-- The coordinates identify the integral lattice with the group of integral vectors. -/
private def integralLatticeEquiv [Finite ι] (b : Basis ι ℤ (CharactersModTorsion k H)) :
    integralLattice k H ≃ (Submodule.span ℤ (range (Pi.basisFun ℝ ι))).toAddSubgroup :=
  (coordEquiv b).toEquiv.subtypeEquiv fun _ ↦ mem_integralLattice_iff_coordEquiv b

end Coordinates

section Measure

variable [Group.FG (GroupLike k H)]

private instance : Module.Finite ℤ (CharactersModTorsion k H) :=
  have : Module.Finite ℤ (Additive (GroupLike k H)) := Module.Finite.iff_addGroup_fg.2 inferInstance
  inferInstance

/-- The coordinates on `a_G` given by the chosen basis of the characters modulo torsion. -/
private def coordCLE :
    RealCharacterSpace k H ≃L[ℝ] (Free.ChooseBasisIndex ℤ (CharactersModTorsion k H) → ℝ) :=
  (coordEquiv (Free.chooseBasis ℤ (CharactersModTorsion k H)))
    |>.toContinuousLinearEquivOfIsModuleTopology

/-- The integral lattice is countable. -/
instance countable_integralLattice : Countable (integralLattice k H) :=
  have : Countable (Submodule.span ℤ (range (Pi.basisFun ℝ
    (Free.ChooseBasisIndex ℤ (CharactersModTorsion k H))))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ _))
  (integralLatticeEquiv (Free.chooseBasis ℤ (CharactersModTorsion k H))).injective.countable

/-- The unit cube in the chosen coordinates is a fundamental domain for the integral lattice. -/
private theorem isAddFundamentalDomain_coordCLE (μ : Measure (RealCharacterSpace k H)) :
    IsAddFundamentalDomain (integralLattice k H)
      (coordCLE k H ⁻¹' ZSpan.fundamentalDomain (Pi.basisFun ℝ _)) μ := by
  let e := integralLatticeEquiv (Free.chooseBasis ℤ (CharactersModTorsion k H))
  have h := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ
    (Free.ChooseBasisIndex ℤ (CharactersModTorsion k H))) (μ.map (coordCLE k H))
  refine h.preimage_of_equiv (f := coordCLE k H) (e := e.symm)
    ((coordCLE k H).continuous.measurable.measurePreserving μ).quasiMeasurePreserving
    e.symm.bijective fun v a ↦ ?_
  have hv : coordCLE k H (e.symm v) = v := by
    have he (l : integralLattice k H) : (e l : _ → ℝ) = coordCLE k H l := by
      rw [coordCLE, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
      exact congrArg Subtype.val (Equiv.subtypeEquiv_apply _ _ l)
    rw [← he, e.apply_symm_apply]
  simp only [AddSubgroup.vadd_def, vadd_eq_add, map_add, hv]

/-- The integral lattice has a fundamental domain in `a_G`. -/
instance hasAddFundamentalDomain_integralLattice (μ : Measure (RealCharacterSpace k H)) :
    HasAddFundamentalDomain (integralLattice k H) (RealCharacterSpace k H) μ :=
  ⟨_, isAddFundamentalDomain_coordCLE k H μ⟩

/-- The **Haar measure on `a_G`** for which the fundamental domains of the lattice
`Hom_ℤ(X*_k(G), ℤ)` have measure one
(`MeasureTheory.IsAddFundamentalDomain.latticeMeasure_eq_one`). -/
def latticeMeasure : Measure (RealCharacterSpace k H) :=
  (volume : Measure (Free.ChooseBasisIndex ℤ (CharactersModTorsion k H) → ℝ)).map
    (coordCLE k H).symm

instance isAddHaarMeasure_latticeMeasure : (latticeMeasure k H).IsAddHaarMeasure :=
  (coordCLE k H).symm.isAddHaarMeasure_map volume

variable {k H}

/-- **The normalization of the Haar measure on `a_G`**: every fundamental domain of the lattice
`Hom_ℤ(X*_k(G), ℤ)` has measure one. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.latticeMeasure_eq_one
    {D : Set (RealCharacterSpace k H)}
    (hD : IsAddFundamentalDomain (integralLattice k H) D (latticeMeasure k H)) :
    latticeMeasure k H D = 1 := by
  have h := (coordCLE k H).symm.toHomeomorph.measurableEmbedding.map_apply volume
    (coordCLE k H ⁻¹' ZSpan.fundamentalDomain (Pi.basisFun ℝ _))
  rw [hD.measure_eq (isAddFundamentalDomain_coordCLE k H _), latticeMeasure]
  refine h.trans ?_
  rw [ContinuousLinearEquiv.coe_toHomeomorph, ← preimage_comp, (coordCLE k H).self_comp_symm,
    preimage_id, ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
  simp

/-- A translation invariant measure on `a_G` that gives some fundamental domain of the lattice
`Hom_ℤ(X*_k(G), ℤ)` measure one is the measure `latticeMeasure`. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.eq_latticeMeasure
    {μ : Measure (RealCharacterSpace k H)} [μ.IsAddLeftInvariant] {D : Set (RealCharacterSpace k H)}
    (hD : IsAddFundamentalDomain (integralLattice k H) D μ) (h : μ D = 1) :
    μ = latticeMeasure k H := by
  have hμ := (isAddFundamentalDomain_coordCLE k H μ).measure_eq hD
  have h1 := (isAddFundamentalDomain_coordCLE k H (latticeMeasure k H)).latticeMeasure_eq_one
  -- The unit cube has finite measure and contains a nonempty open set, so `μ` is locally finite.
  have hU : coordCLE k H ⁻¹' (univ.pi fun _ ↦ Ioo (0 : ℝ) 1) ⊆
      coordCLE k H ⁻¹' ZSpan.fundamentalDomain (Pi.basisFun ℝ _) := by
    rw [ZSpan.fundamentalDomain_pi_basisFun]
    exact preimage_mono (pi_mono fun _ _ ↦ Ioo_subset_Ico_self)
  have : IsFiniteMeasureOnCompacts μ := ⟨fun _ hK ↦
    measure_lt_top_of_isCompact_of_isAddLeftInvariant _
      ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage (coordCLE k H).continuous)
      ((univ_pi_nonempty_iff.2 fun _ ↦ nonempty_Ioo.2 one_pos).preimage (coordCLE k H).surjective)
      (ne_top_of_le_ne_top (by simp [hμ, h]) (measure_mono hU)) hK⟩
  exact Measure.isAddLeftInvariant_eq_of_apply_eq _ _ (by simp [h1]) (by simp [h1])
    ((hμ.trans h).trans h1.symm)

end Measure

/-- If `G` has only finitely many characters, for instance only the trivial one, then `a_G` is a
point, and `latticeMeasure` gives it mass one. -/
theorem latticeMeasure_eq_dirac [Finite (GroupLike k H)] :
    latticeMeasure k H = Measure.dirac 0 := by
  have : Subsingleton (RealCharacterSpace k H) := subsingleton_of_forall_eq 0 fun a ↦
    RealCharacterSpace.ext fun χ ↦ by
      rw [forall_apply_eq_zero_iff.2 (isOfFinOrder_of_finite χ) a, zero_apply]
  have : IsProbabilityMeasure (latticeMeasure k H) :=
    ⟨(IsAddFundamentalDomain.univ_of_subsingleton _).latticeMeasure_eq_one⟩
  exact Measure.eq_dirac_of_subsingleton _ 0

end TauCeti.RealCharacterSpace
