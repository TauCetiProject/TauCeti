/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.FundamentalDomain.Trivial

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

* `TauCeti.RealCharacterSpace.integralLattice`: the lattice `Hom_ℤ(X*_k(G), ℤ)` in `a_G`.
* `TauCeti.RealCharacterSpace.latticeMeasure`: the Haar measure on `a_G`.
* `TauCeti.RealCharacterSpace.latticeMeasure_eq_one_of_isAddFundamentalDomain`: fundamental domains
  of the lattice have measure one.
* `TauCeti.RealCharacterSpace.eq_latticeMeasure_of_isAddFundamentalDomain`: this determines the Haar
  measure.
* `TauCeti.RealCharacterSpace.latticeMeasure_eq_dirac`: if `G` has no nontrivial character, the
  measure is the point mass on `a_G = 0`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

noncomputable section

open MeasureTheory Module Set

namespace TauCeti.RealCharacterSpace

variable (k H : Type*) [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]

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
theorem mem_integralLattice {a : RealCharacterSpace k H} :
    a ∈ integralLattice k H ↔ ∀ χ : GroupLike k H, ∃ n : ℤ, a χ = n :=
  Iff.rfl

/-- The real vector space `a_G` carries the Borel σ-algebra of its topology. -/
instance : MeasurableSpace (RealCharacterSpace k H) := borel _

instance : BorelSpace (RealCharacterSpace k H) := ⟨rfl⟩

/-- The topology of `a_G` is Hausdorff, as the characters separate the points. -/
instance : T2Space (RealCharacterSpace k H) :=
  .of_injective_continuous (f := fun a (χ : GroupLike k H) ↦ a χ) DFunLike.coe_injective
    (continuous_pi continuous_apply)

/-! ### Coordinates -/

section Coordinates

/-- The characters modulo torsion. -/
private abbrev CharactersModTorsion : Type _ :=
  Additive (GroupLike k H) ⧸ Submodule.torsion ℤ (Additive (GroupLike k H))

variable {k H}

/-- An element of `a_G` as a homomorphism on the characters modulo torsion. -/
private def torsionFreeLift (a : RealCharacterSpace k H) :
    CharactersModTorsion k H →ₗ[ℤ] ℝ :=
  Submodule.liftQ _ (linearEquiv k H a).toIntLinearMap fun χ hχ ↦ by
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff χ).1 hχ
    have h := congrArg (linearEquiv k H a) hn
    rw [Submonoid.smul_def, map_zsmul, map_zero] at h
    exact (smul_eq_zero.1 h).resolve_left (nonZeroDivisors.coe_ne_zero n)

private theorem torsionFreeLift_mk (a : RealCharacterSpace k H) (χ : Additive (GroupLike k H)) :
    torsionFreeLift a (Submodule.Quotient.mk χ) = a χ.toMul :=
  (Submodule.liftQ_apply _ _ _).trans (linearEquiv_apply a χ.toMul)

/-- The coordinates on `a_G` given by a basis of the characters modulo torsion. -/
private def coordEquiv {ι : Type*} (b : Basis ι ℤ (CharactersModTorsion k H)) :
    RealCharacterSpace k H ≃ₗ[ℝ] (ι → ℝ) where
  toFun a i := torsionFreeLift a (b i)
  invFun v := (linearEquiv k H).symm ((b.constr ℤ v) ∘ₗ Submodule.mkQ _).toAddMonoidHom
  map_add' a a' := by
    have h : torsionFreeLift (a + a') = torsionFreeLift a + torsionFreeLift a' :=
      Submodule.linearMap_qext _ <| LinearMap.ext fun χ ↦ by simp [torsionFreeLift_mk]
    ext i
    simp [h]
  map_smul' c a := by
    have h : torsionFreeLift (c • a) = c • torsionFreeLift a :=
      Submodule.linearMap_qext _ <| LinearMap.ext fun χ ↦ by simp [torsionFreeLift_mk]
    ext i
    simp [h]
  left_inv a := ext fun χ ↦ by
    have h : b.constr ℤ (fun i ↦ torsionFreeLift a (b i)) = torsionFreeLift a :=
      b.ext fun i ↦ by rw [b.constr_basis]
    simp [h, torsionFreeLift_mk]
  right_inv v := funext fun i ↦ by
    have h : torsionFreeLift ((linearEquiv k H).symm
        ((b.constr ℤ v) ∘ₗ Submodule.mkQ _).toAddMonoidHom) = b.constr ℤ v :=
      Submodule.linearMap_qext _ <| LinearMap.ext fun χ ↦ by simp [torsionFreeLift_mk]
    simp [h]

private theorem coordEquiv_apply {ι : Type*} (b : Basis ι ℤ (CharactersModTorsion k H))
    (a : RealCharacterSpace k H) (i : ι) : coordEquiv b a i = torsionFreeLift a (b i) :=
  rfl

private theorem mem_integralLattice_iff_coordEquiv {ι : Type*}
    (b : Basis ι ℤ (CharactersModTorsion k H)) {a : RealCharacterSpace k H} :
    a ∈ integralLattice k H ↔ ∀ i, ∃ n : ℤ, coordEquiv b a i = n := by
  refine ⟨fun h i ↦ ?_, fun h χ ↦ ?_⟩
  · rw [coordEquiv_apply]
    induction b i using Submodule.Quotient.induction_on with
    | _ χ => simpa only [torsionFreeLift_mk] using h χ.toMul
  choose n hn using h
  have h0 : torsionFreeLift a = (Int.castAddHom ℝ).toIntLinearMap ∘ₗ b.constr ℤ n :=
    b.ext fun i ↦ by simp [← coordEquiv_apply, hn]
  exact ⟨b.constr ℤ n (Submodule.Quotient.mk (.ofMul χ)), by
    simpa [torsionFreeLift_mk] using
      LinearMap.congr_fun h0 (Submodule.Quotient.mk (.ofMul χ))⟩

/-- The unit cube in the coordinates of a basis is a fundamental domain for the integral lattice. -/
private theorem isAddFundamentalDomain_coordEquiv {ι : Type*} [Finite ι]
    (b : Basis ι ℤ (CharactersModTorsion k H)) (μ : Measure (RealCharacterSpace k H)) :
    IsAddFundamentalDomain (integralLattice k H)
      (coordEquiv b ⁻¹' univ.pi fun _ ↦ Ico (0 : ℝ) 1) μ := by
  have hc : Continuous (coordEquiv b) := IsModuleTopology.continuous_of_linearMap _
  refine .mk' ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    hc.measurable).nullMeasurableSet fun a ↦ ?_
  refine ⟨⟨(coordEquiv b).symm fun i ↦ ((-⌊coordEquiv b a i⌋ : ℤ) : ℝ),
    (mem_integralLattice_iff_coordEquiv b).2 fun i ↦ ⟨-⌊coordEquiv b a i⌋, by
      rw [LinearEquiv.apply_symm_apply]⟩⟩, fun i _ ↦ ?_, fun l hl ↦ Subtype.ext ?_⟩
  · simp [AddSubgroup.vadd_def, ← sub_eq_neg_add, Int.fract_nonneg, Int.fract_lt_one]
  · refine (coordEquiv b).injective (funext fun i ↦ ?_)
    obtain ⟨n, hn⟩ := (mem_integralLattice_iff_coordEquiv b).1 l.property i
    have h := hl i (mem_univ i)
    rw [AddSubgroup.vadd_def, vadd_eq_add, map_add, Pi.add_apply, hn] at h
    rw [LinearEquiv.apply_symm_apply, hn, Int.cast_inj, eq_neg_iff_add_eq_zero,
      ← Int.floor_intCast_add, Int.floor_eq_zero_iff]
    exact h

end Coordinates

section Measure

variable [Group.FG (GroupLike k H)]

private instance : Module.Finite ℤ (CharactersModTorsion k H) :=
  have : Module.Finite ℤ (Additive (GroupLike k H)) := Module.Finite.iff_addGroup_fg.2 inferInstance
  inferInstance

/-- The integral lattice is countable. -/
instance countable_integralLattice : Countable (integralLattice k H) := by
  let b := Free.chooseBasis ℤ (CharactersModTorsion k H)
  choose n hn using fun (l : integralLattice k H) ↦
    (mem_integralLattice_iff_coordEquiv b).1 l.property
  refine Function.Injective.countable (f := n) fun l l' h ↦ Subtype.ext <|
    (coordEquiv b).injective (funext fun i ↦ ?_)
  rw [hn, hn, h]

/-- The coordinates on `a_G` given by the chosen basis of the characters modulo torsion. -/
private def coordCLE :
    RealCharacterSpace k H ≃L[ℝ] (Free.ChooseBasisIndex ℤ (CharactersModTorsion k H) → ℝ) where
  toLinearEquiv := coordEquiv (Free.chooseBasis ℤ _)
  continuous_toFun := IsModuleTopology.continuous_of_linearMap
    (coordEquiv (Free.chooseBasis ℤ (CharactersModTorsion k H))).toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap
    (coordEquiv (Free.chooseBasis ℤ (CharactersModTorsion k H))).symm.toLinearMap

private theorem coe_coordCLE :
    ⇑(coordCLE k H) = coordEquiv (Free.chooseBasis ℤ (CharactersModTorsion k H)) :=
  rfl

instance : LocallyCompactSpace (RealCharacterSpace k H) :=
  (coordCLE k H).toHomeomorph.isClosedEmbedding.locallyCompactSpace

instance : SecondCountableTopology (RealCharacterSpace k H) :=
  (coordCLE k H).toHomeomorph.isEmbedding.secondCountableTopology

/-- The **Haar measure on `a_G`** for which the fundamental domains of the lattice
`Hom_ℤ(X*_k(G), ℤ)` have measure one
(`TauCeti.RealCharacterSpace.latticeMeasure_eq_one_of_isAddFundamentalDomain`). -/
def latticeMeasure : Measure (RealCharacterSpace k H) :=
  (volume : Measure (Free.ChooseBasisIndex ℤ (CharactersModTorsion k H) → ℝ)).map
    (coordCLE k H).symm

instance isAddHaarMeasure_latticeMeasure : (latticeMeasure k H).IsAddHaarMeasure :=
  (coordCLE k H).symm.isAddHaarMeasure_map volume

variable {k H}

/-- **The normalization of the Haar measure on `a_G`**: every fundamental domain of the lattice
`Hom_ℤ(X*_k(G), ℤ)` has measure one. -/
theorem latticeMeasure_eq_one_of_isAddFundamentalDomain {D : Set (RealCharacterSpace k H)}
    (hD : IsAddFundamentalDomain (integralLattice k H) D (latticeMeasure k H)) :
    latticeMeasure k H D = 1 := by
  have hm : MeasurableSet (univ.pi fun _ : Free.ChooseBasisIndex ℤ (CharactersModTorsion k H) ↦
    Ico (0 : ℝ) 1) := .univ_pi fun _ ↦ measurableSet_Ico
  rw [hD.measure_eq (isAddFundamentalDomain_coordEquiv (Free.chooseBasis ℤ _) _), latticeMeasure,
    ← coe_coordCLE, Measure.map_apply (coordCLE k H).symm.continuous.measurable
      (hm.preimage (coordCLE k H).continuous.measurable), ← preimage_comp,
    (coordCLE k H).self_comp_symm, preimage_id]
  simp [Real.volume_pi_Ico]

/-- A Haar measure on `a_G` that gives some fundamental domain of the lattice
`Hom_ℤ(X*_k(G), ℤ)` measure one is the measure `latticeMeasure`. -/
theorem eq_latticeMeasure_of_isAddFundamentalDomain {μ : Measure (RealCharacterSpace k H)}
    [μ.IsAddHaarMeasure] {D : Set (RealCharacterSpace k H)}
    (hD : IsAddFundamentalDomain (integralLattice k H) D μ) (h : μ D = 1) :
    μ = latticeMeasure k H := by
  have hμ := Measure.isAddLeftInvariant_eq_smul μ (latticeMeasure k H)
  have hD' := hD.mono (Measure.absolutelyContinuous_isAddHaarMeasure (latticeMeasure k H) μ)
  rw [hμ, _root_.smul_apply, latticeMeasure_eq_one_of_isAddFundamentalDomain hD', ENNReal.smul_def,
    smul_eq_mul, mul_one, ENNReal.coe_eq_one] at h
  rw [hμ, h, one_smul]

/-- If `G` has no nontrivial character, then `a_G` is a point, and `latticeMeasure` gives it mass
one. -/
theorem latticeMeasure_eq_dirac [Subsingleton (GroupLike k H)] :
    latticeMeasure k H = Measure.dirac 0 := by
  have : Subsingleton (RealCharacterSpace k H) :=
    ⟨fun a b ↦ ext fun χ ↦ by rw [Subsingleton.elim χ 1, apply_one, apply_one]⟩
  have h := latticeMeasure_eq_one_of_isAddFundamentalDomain
    (IsAddFundamentalDomain.univ_of_subsingleton (G := integralLattice k H) (latticeMeasure k H))
  refine Measure.ext fun s _ ↦ ?_
  rcases Subsingleton.set_cases (p := fun s ↦ s = ∅ ∨ s = univ) (.inl rfl) (.inr rfl) s with
    rfl | rfl <;> simp [h]

end Measure

end TauCeti.RealCharacterSpace
