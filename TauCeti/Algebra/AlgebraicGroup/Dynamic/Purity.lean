/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.EigenvalueGroup
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.LinearAlgebra.Eigenspace.WeightFiltration
public import TauCeti.NumberTheory.WeilNumber.GradedPure
public import TauCeti.NumberTheory.WeilNumber.IotaWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Diagonalizable
import TauCeti.Algebra.Group.Hom.Rational
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Purity for points of affine groups preserving a weight filtration

Let `G` be an affine group over an algebraically closed field `k`, let `Γ` be a subgroup of `G(k)`
and let `γ` be a point of `G(k)`, not necessarily in `Γ`. In the motivating example `Γ` is the image
of the Weil group of a curve over a finite field under a parameter with values in `G`, and `γ` is
the image of a Frobenius element.

Let `ω` assign to scalars weights in a linearly ordered abelian group, additively on products of
eigenvalues of `γ`. Every representation of `G` is then filtered by the weights of the generalized
eigenspaces of `γ`. For a representation that comes from a mixed sheaf, this filtration is preserved
by all of `Γ`: this is the weight filtration of Weil II.

Assume that `Γ` is **irreducible** in `G`: every dynamic parabolic `P(λ)` whose `k`-points contain
`Γ` is all of `G`. For `G` connected reductive this says that `Γ` lies in no proper parabolic
subgroup. **If `Γ` preserves the weight filtration of one faithful representation, then `γ` has a
single weight on every simple representation of `G`; if moreover `G` is semisimple, then all weights
vanish.**

The proof turns the weights into a cocharacter. They define a character of the group `Λ_γ` of all
eigenvalues of `γ`, with values in an ordered group such as `ℝ`. Since `Λ_γ` is finitely generated,
finitely many signs of this character are those of an integer-valued one, that is, of a cocharacter
of the diagonalizable group `D(Λ_γ)`, the closure of the powers of the semisimple part of `γ`.
Chosen to induce the opposite order on the eigenvalues of the faithful representation, this
cocharacter `λ` has a weight filtration made of steps of the given one, so `Γ ≤ P(λ)`.
Irreducibility then gives `P(λ) = G`, and `λ` acts on each simple representation through a single
weight, trivially when `G` is semisimple. Since `λ` detects any prescribed sign, the original
weights have the same property. The statement on simple representations needs neither reductivity
nor connectedness of `G`.

The two weights of interest are `2 log_q |ι μ|` for an embedding `ι : k → ℂ`, with real values, and
the integral weight of a Weil number. For the second, the filtration may be any increasing
filtration with pure graded pieces.

## Main results

* `TauCeti.HopfAlgebra.exists_cocharacter_le_parabolic`: integral approximation of the weights by a
  cocharacter whose dynamic parabolic contains `Γ`.
* `TauCeti.HopfAlgebra.weight_eq_of_forall_le_parabolic`: a single weight on each simple
  representation.
* `TauCeti.HopfAlgebra.weight_eq_zero_of_forall_le_parabolic`: weight zero for semisimple groups.
* `TauCeti.HopfAlgebra.exists_isIotaPure_of_forall_le_parabolic` and
  `TauCeti.HopfAlgebra.isIotaPure_zero_of_forall_le_parabolic`: these results for `ι`-purity.
* `TauCeti.HopfAlgebra.exists_isPure_of_forall_le_parabolic` and
  `TauCeti.HopfAlgebra.isPure_zero_of_forall_le_parabolic`: these results for purity, from a
  filtration with pure graded pieces.

## References

* W. Sawin, N. Templier, *On the Ramanujan conjecture for automorphic forms over function fields I.
  Geometry*, J. Amer. Math. Soc. 34 (2021), arXiv:1805.12231v4, §11, Lemma 11.4.
* W. T. Gan, M. Harris, W. Sawin, R. Beuzart-Plessis, *Local parameters of supercuspidal
  representations*, Forum Math. Pi (2024), §3.2, Lemma 3.6 and Remark 3.7.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §§1.2 and 3.4.
-/

public section

open WithConv BialgHom TauCeti.Cocharacter Module

namespace TauCeti

namespace HopfAlgebra

universe u

variable {k H V : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k H V] {Γ : Subgroup (WithConv (H →ₐ[k] k))}
  {γ : WithConv (H →ₐ[k] k)} {R : Type*} [LinearOrder R] {ω : k → R}

/-- Let `γ` be semisimple and let `ψ` be a cocharacter of `D(Λ_γ)` that induces on the eigenvalues
of `γ` in `V` the order opposite to that of their weights. Then each step of the weight filtration
of the cocharacter of `ψ` on `V` is zero or a step of the weight filtration of `γ`. -/
private theorem weightFiltration_cocharacter_eq_bot_or_eq (hγ : IsSemisimplePoint γ)
    [Module.Finite k V] (ψ : eigenvalueSubgroup γ →* Multiplicative ℤ)
    (hψ : ∀ z z' : eigenvalueSubgroup γ,
      (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue ((z : kˣ) : k) →
      (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue ((z' : kˣ) : k) →
      ω ((z : kˣ) : k) ≤ ω ((z' : kˣ) : k) →
        DiagonalizableGroup.pairing z' ψ ≤ DiagonalizableGroup.pairing z ψ) (a : ℤ) :
    (hγ.diagonalizableHom.cocharacter ψ).weightFiltration V a = ⊥ ∨
      ∃ r, (hγ.diagonalizableHom.cocharacter ψ).weightFiltration V a =
        (Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration ω r := by
  set ρ := Comodule.basePointsRepresentation (R := k) (H := H) V
  have hgen (μ : k) : (ρ γ).maxGenEigenspace μ = (ρ γ).eigenspace μ :=
    hγ.isSemisimple_basePointsRepresentation.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  rw [weightFiltration_cocharacter]
  simp only [hγ.weightSpace_diagonalizableHom]
  -- The eigenvalues whose eigenspaces occur in the step at `a`.
  let S := {μ : k | (ρ γ).HasEigenvalue μ ∧ ∃ z : eigenvalueSubgroup γ, ((z : kˣ) : k) = μ ∧
    a ≤ DiagonalizableGroup.pairing z ψ}
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine .inl (iSup₂_eq_bot.mpr fun z hz ↦ ?_)
    by_contra h
    exact Set.eq_empty_iff_forall_notMem.mp hS _ ⟨h, z, rfl, hz⟩
  · have hfin : S.Finite := (Module.End.finite_hasEigenvalue (ρ γ)).subset fun μ hμ ↦ hμ.1
    obtain ⟨_, ⟨hz₀, z₀, rfl, ha₀⟩, hmax⟩ := hfin.exists_maximalFor ω S hS
    refine .inr ⟨ω ((z₀ : kˣ) : k), le_antisymm (iSup₂_le fun z hz ↦ ?_)
      (Module.End.weightFiltration_le_iff.mpr fun μ hμ ↦ ?_)⟩
    · by_cases h : (ρ γ).eigenspace ((z : kˣ) : k) = ⊥
      · exact h ▸ bot_le
      · rw [← hgen]
        refine Module.End.maxGenEigenspace_le_weightFiltration ?_
        rcases le_total (ω ((z : kˣ) : k)) (ω ((z₀ : kˣ) : k)) with h' | h'
        · exact h'
        · exact hmax ⟨h, z, rfl, hz⟩ h'
    · rw [hgen]
      by_cases h : (ρ γ).eigenspace μ = ⊥
      · exact h ▸ bot_le
      · obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue h
        exact le_iSup₂_of_le z (ha₀.trans (hψ z z₀ h hz₀ hμ)) le_rfl

variable [AddCommGroup R] [IsOrderedAddMonoid R]

/-- Weights that are additive on the eigenvalue group of `γ` are approximated by a homomorphism to
`ℤ` that has the opposite signs on a finite set and reverses the order on the eigenvalues of `γ` in
`V`. -/
private theorem exists_monoidHom_pairing_le_and_sign_eq [Algebra.FiniteType k H]
    [Module.Finite k V]
    (hω : ∀ z ∈ eigenvalueSubgroup γ, ∀ z' ∈ eigenvalueSubgroup γ,
      ω ((z : k) * z') = ω z + ω z')
    {S : Set (eigenvalueSubgroup γ)} (hS : S.Finite) :
    ∃ ψ : eigenvalueSubgroup γ →* Multiplicative ℤ,
      (∀ z ∈ S, SignType.sign (DiagonalizableGroup.pairing z ψ) =
        SignType.sign (-ω ((z : kˣ) : k))) ∧
      ∀ z z' : eigenvalueSubgroup γ,
        (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue ((z : kˣ) : k) →
        (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue ((z' : kˣ) : k) →
        ω ((z : kˣ) : k) ≤ ω ((z' : kˣ) : k) →
          DiagonalizableGroup.pairing z' ψ ≤ DiagonalizableGroup.pairing z ψ := by
  set ρ := Comodule.basePointsRepresentation (R := k) (H := H) V
  -- The weights, with their sign changed, form a homomorphism on the eigenvalue group.
  let f : Additive (eigenvalueSubgroup γ) →+ R :=
    AddMonoidHom.mk' (fun z ↦ -ω ((z.toMul : kˣ) : k)) fun z z' ↦ by
      simp only [toMul_add, Subgroup.coe_mul, Units.val_mul,
        hω _ z.toMul.property _ z'.toMul.property, neg_add]
  let E := {z : eigenvalueSubgroup γ | (ρ γ).HasEigenvalue ((z : kˣ) : k)}
  have hE : E.Finite := (Module.End.finite_hasEigenvalue (ρ γ)).preimage
    (Units.val_injective.comp Subtype.val_injective).injOn
  have := isMulFG_eigenvalueSubgroup γ
  obtain ⟨g, hg⟩ := f.exists_int_sign_apply_eq
    ((hS.union (hE.image2 (· / ·) hE)).preimage Additive.toMul.injective.injOn)
  have hψ (z : eigenvalueSubgroup γ) :
      DiagonalizableGroup.pairing z g.toMultiplicativeRight = g (.ofMul z) := by
    simp [DiagonalizableGroup.pairing_def]
  refine ⟨g.toMultiplicativeRight, fun z hz ↦ hψ z ▸ hg _ (.inl hz), fun z z' hz hz' hzz' ↦ ?_⟩
  have h := hg (.ofMul (z / z')) (.inr ⟨z, hz, z', hz', rfl⟩)
  have hf : 0 ≤ f (.ofMul (z / z')) := by
    rw [ofMul_div, map_sub, sub_nonneg]
    exact neg_le_neg hzz'
  rw [← sign_nonneg_iff, ← h, sign_nonneg_iff, ofMul_div, map_sub, sub_nonneg] at hf
  rwa [hψ, hψ]

/-- **Integral approximation of the weights by a cocharacter.** Let the weights `ω` be additive on
the eigenvalue group `Λ_γ`, let `Γ` preserve the weight filtration of `γ` on a faithful
representation `V`, and let `S` be a finite subset of `Λ_γ`. Then there are a cocharacter `l` of `G`
whose dynamic parabolic contains `Γ` and an integer-valued character `ψ` of `Λ_γ` with signs
opposite to `ω` on `S`, such that on every representation the eigenvectors of `γ` with eigenvalue
`z` have `l`-weight `ψ z`. -/
theorem exists_cocharacter_le_parabolic
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hω : ∀ z ∈ eigenvalueSubgroup γ, ∀ z' ∈ eigenvalueSubgroup γ,
      ω ((z : k) * z') = ω z + ω z')
    (hΓ : ∀ g ∈ Γ, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration ω r)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration ω r))
    {S : Set (eigenvalueSubgroup γ)} (hS : S.Finite) :
    ∃ (l : H →ₐc[k] LaurentPolynomial k) (ψ : eigenvalueSubgroup γ →* Multiplicative ℤ),
      Γ ≤ parabolic k l ∧
      (∀ z ∈ S, SignType.sign (DiagonalizableGroup.pairing z ψ) =
        SignType.sign (-ω ((z : kˣ) : k))) ∧
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] (z : eigenvalueSubgroup γ),
        (Comodule.basePointsRepresentation (R := k) (H := H) M γ).eigenspace ((z : kˣ) : k) ≤
          l.cocharacterWeightSpace M (DiagonalizableGroup.pairing z ψ) := by
  have := hV.finite
  have : Algebra.FiniteType k H := .of_surjective
    (Comodule.coordinateBialgHom (H := H) (Module.finBasis k V)).toAlgHom
    ((Comodule.coordinateBialgHom_surjective_iff_isFaithful (Module.finBasis k V)).mpr hV)
  obtain ⟨ψ, hψS, hψV⟩ := exists_monoidHom_pairing_le_and_sign_eq (V := V) hω hS
  set s := Point.semisimplePart k H k γ
  have hs : IsSemisimplePoint s := isSemisimplePoint_semisimplePart γ
  let e : eigenvalueSubgroup s ≃* eigenvalueSubgroup γ :=
    MulEquiv.subgroupCongr (eigenvalueSubgroup_semisimplePart γ)
  have hψe (z : eigenvalueSubgroup s) : DiagonalizableGroup.pairing z (ψ.comp e.toMonoidHom) =
      DiagonalizableGroup.pairing (e z) ψ := by
    simp [DiagonalizableGroup.pairing_def]
  refine ⟨hs.diagonalizableHom.cocharacter (ψ.comp e.toMonoidHom), ψ, fun x hx ↦ ?_, hψS,
    fun M _ _ _ z ↦ ?_⟩
  · rw [hV.mem_parabolic_iff_mapsTo_basePointsRepresentation_weightFiltration]
    intro a
    have h := weightFiltration_cocharacter_eq_bot_or_eq (V := V) (ω := ω) hs
      (ψ.comp e.toMonoidHom) (fun z z' hz hz' hzz' ↦ by
        rw [hasEigenvalue_basePointsRepresentation_semisimplePart_iff] at hz hz'
        rw [hψe, hψe]
        exact hψV (e z) (e z') hz hz' hzz') a
    rw [Module.End.weightFiltration_congr
      (maxGenEigenspace_basePointsRepresentation_semisimplePart γ V)] at h
    obtain h | ⟨r, h⟩ := h <;> rw [h]
    · simp [Set.MapsTo]
    · exact hΓ x hx r
  · have h := hs.diagonalizableHom.weightSpace_le_cocharacterWeightSpace_cocharacter M
      (ψ.comp e.toMonoidHom) (e.symm z)
    rw [hψe, e.apply_symm_apply, hs.weightSpace_diagonalizableHom] at h
    refine le_trans ?_ h
    -- Eigenvectors of `γ` are eigenvectors of its semisimple part.
    refine ((Module.End.genEigenspace _ _).monotone le_top).trans ?_
    refine (maxGenEigenspace_basePointsRepresentation_semisimplePart γ M _).ge.trans ?_
    exact (hs.isSemisimple_basePointsRepresentation.isFinitelySemisimple
      |>.maxGenEigenspace_eq_eigenspace _).le

/-- **An irreducible subgroup forces a single weight on each simple representation.** Let the
weights `ω` be additive on the eigenvalue group of `γ`, and let the irreducible subgroup `Γ`
preserve the weight filtration of `γ` on a faithful representation. Then any two eigenvalues of `γ`
on a simple representation of `G` have the same weight. -/
theorem weight_eq_of_forall_le_parabolic
    (hirr : ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hω : ∀ z ∈ eigenvalueSubgroup γ, ∀ z' ∈ eigenvalueSubgroup γ,
      ω ((z : k) * z') = ω z + ω z')
    (hΓ : ∀ g ∈ Γ, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration ω r)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration ω r))
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    [IsSimpleOrder (Subcomodule k H M)] {μ μ' : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue μ)
    (hμ' : (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue μ') :
    ω μ = ω μ' := by
  have := hV.finite
  have : Algebra.FiniteType k H := .of_surjective
    (Comodule.coordinateBialgHom (H := H) (Module.finBasis k V)).toAlgHom
    ((Comodule.coordinateBialgHom_surjective_iff_isFaithful (Module.finBasis k V)).mpr hV)
  obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ
  obtain ⟨z', rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ'
  obtain ⟨l, ψ, hl, hsign, hle⟩ :=
    exists_cocharacter_le_parabolic hV hω hΓ (Set.finite_singleton (z / z'))
  obtain ⟨n, hn⟩ := exists_cocharacterWeightSpace_eq_top (hirr l hl) M
  have hpair (x : eigenvalueSubgroup γ)
      (hx : (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue
        ((x : kˣ) : k)) : DiagonalizableGroup.pairing x ψ = n := by
    by_contra h
    exact hx (eq_bot_iff.mpr ((hle M x).trans (l.cocharacterWeightSpace_eq_bot_of_eq_top hn h).le))
  have h0 : ω (((z / z' : eigenvalueSubgroup γ) : kˣ) : k) = 0 := by
    have h := hsign _ (Set.mem_singleton _)
    rwa [DiagonalizableGroup.pairing_def, map_div, toAdd_div, ← DiagonalizableGroup.pairing_def,
      ← DiagonalizableGroup.pairing_def, hpair z hμ, hpair z' hμ', sub_self, sign_zero, eq_comm,
      sign_eq_zero_iff, neg_eq_zero] at h
  have h := hω _ (z / z').property _ z'.property
  rwa [h0, zero_add, ← Units.val_mul, ← Subgroup.coe_mul, div_mul_cancel] at h

/-- **An irreducible subgroup of a semisimple group forces weight zero.** Let the weights `ω` be
additive on the eigenvalue group of `γ`, and let the irreducible subgroup `Γ` of the semisimple
group `G` preserve the weight filtration of `γ` on a faithful representation. Then the eigenvalues
of `γ` on every representation of `G` have weight zero. -/
theorem weight_eq_zero_of_forall_le_parabolic
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Comodule k H V]
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} {γ : WithConv (H →ₐ[k] k)}
    (hH : semisimpleCommHopfAlgProperty k H)
    (hirr : ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hω : ∀ z ∈ eigenvalueSubgroup γ, ∀ z' ∈ eigenvalueSubgroup γ,
      ω ((z : k) * z') = ω z + ω z')
    (hΓ : ∀ g ∈ Γ, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration ω r)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration ω r))
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] {μ : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue μ) :
    ω μ = 0 := by
  obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ
  obtain ⟨l, ψ, hl, hsign, hle⟩ :=
    exists_cocharacter_le_parabolic hV hω hΓ (Set.finite_singleton z)
  have hz : DiagonalizableGroup.pairing z ψ = 0 := by
    by_contra h
    exact hμ (eq_bot_iff.mpr
      ((hle M z).trans (hH.cocharacterWeightSpace_eq_bot (hirr l hl) M h).le))
  have h := hsign z (Set.mem_singleton z)
  rwa [hz, sign_zero, eq_comm, sign_eq_zero_iff, neg_eq_zero] at h

section Iota

variable (ι : k →+* ℂ) (q : ℝ)

/-- **Irreducibility implies `ι`-purity.** If the irreducible subgroup `Γ` preserves the filtration
by `ι`-weights of `γ` on a faithful representation, then `γ` is `ι`-pure of some weight on each
simple representation of `G`. -/
theorem exists_isIotaPure_of_forall_le_parabolic
    (hirr : ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hΓ : ∀ g ∈ Γ, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r))
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]
    [IsSimpleOrder (Subcomodule k H M)] :
    ∃ β, ∀ μ, (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue μ →
      IsIotaPure ι q β μ := by
  by_cases h : ∃ μ, (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue μ
  · obtain ⟨μ₀, hμ₀⟩ := h
    refine ⟨iotaWeight ι q μ₀, fun μ hμ ↦ ⟨ne_zero_of_hasEigenvalue hμ, ?_⟩⟩
    exact weight_eq_of_forall_le_parabolic hirr hV
      (fun z _ z' _ ↦ iotaWeight_mul z.ne_zero z'.ne_zero) hΓ hμ hμ₀
  · exact ⟨0, fun μ hμ ↦ (h ⟨μ, hμ⟩).elim⟩

/-- **Irreducibility implies `ι`-purity of weight zero in semisimple groups.** If the irreducible
subgroup `Γ` of the semisimple group `G` preserves the filtration by `ι`-weights of `γ` on a
faithful representation, then `γ` is `ι`-pure of weight zero on every representation of `G`. -/
theorem isIotaPure_zero_of_forall_le_parabolic
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Comodule k H V]
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} {γ : WithConv (H →ₐ[k] k)}
    (hH : semisimpleCommHopfAlgProperty k H)
    (hirr : ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hΓ : ∀ g ∈ Γ, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
        (iotaWeight ι q) r))
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] {μ : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue μ) :
    IsIotaPure ι q 0 μ :=
  ⟨ne_zero_of_hasEigenvalue hμ, weight_eq_zero_of_forall_le_parabolic hH hirr hV
    (fun z _ z' _ ↦ iotaWeight_mul z.ne_zero z'.ne_zero) hΓ hμ⟩

end Iota

section WeilNumber

variable [Algebra ℚ k] {q : ℝ} {w a₀ b₀ : ℤ} {F : ℤ → Submodule k V}

/-- If the eigenvalues of `γ` on a faithful representation are Weil numbers of integral weights,
then so are all elements of its eigenvalue group. -/
private theorem exists_isWeilNumber_of_mem_eigenvalueSubgroup (hq : 1 < q)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (h : ∀ μ, (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue μ →
      ∃ n, IsWeilNumber q n μ) {z : kˣ} (hz : z ∈ eigenvalueSubgroup γ) :
    ∃ n, IsWeilNumber q n (z : k) := by
  obtain ⟨M, hM⟩ := exists_hasEigenvalue_of_mem_eigenvalueSubgroup hz
  obtain ⟨u, hu, huz⟩ := Comodule.exists_mem_closure_hasEigenvalue_of_isFaithful hV γ
    ((Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation γ _).mpr hM)
  rw [← huz]
  clear huz
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    exact h u ((Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation γ _).mp hu)
  | one => exact ⟨0, by simpa using isWeilNumber_one hq⟩
  | mul u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    exact ⟨m + n, by simpa using hm.mul hn⟩
  | inv u _ hu =>
    obtain ⟨m, hm⟩ := hu
    exact ⟨-m, by simpa using hm.inv⟩

/-- A filtration with pure graded pieces that `Γ` preserves gives the hypotheses of the general
theorems for the weights of Weil numbers. -/
private theorem isWeilNumber_and_mapsTo_weightFiltration_of_isGradedPure [FiniteDimensional k V]
    (hq : 1 < q) (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F)
    (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (hγ : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    (hΓ : ∀ g ∈ Γ, ∀ a,
      Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g) (F a) (F a)) :
    (∀ z ∈ eigenvalueSubgroup γ, ∃ n, IsWeilNumber q n (z : k)) ∧
      ∀ g ∈ Γ, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
        ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
          (weilWeight q) r)
        ((Comodule.basePointsRepresentation (R := k) (H := H) V γ).weightFiltration
          (weilWeight q) r) := by
  refine ⟨fun z hz ↦ exists_isWeilNumber_of_mem_eigenvalueSubgroup hq hV (fun μ hμ ↦ ?_) hz,
    fun g hg r ↦ ?_⟩
  · refine hγ.exists_isWeilNumber_of_hasEigenvalue (le_max_left a₀ b₀) ha₀ ?_ hμ
    exact eq_top_iff.mpr (hb₀.ge.trans (hF (le_max_right a₀ b₀)))
  · have h := hγ.eq_weightFiltration hF ha₀ hb₀ (r - w)
    rw [add_sub_cancel] at h
    exact h ▸ hΓ g hg (r - w)

/-- **Irreducibility implies purity.** On a faithful representation let `γ` be pure on the graded
pieces of a finite increasing filtration that the irreducible subgroup `Γ` preserves. Then `γ` is
pure of some integral weight on each simple representation of `G`. -/
theorem exists_isPure_of_forall_le_parabolic [FiniteDimensional k V] (hq : 1 < q)
    (hirr : ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F)
    (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (hγ : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    (hΓ : ∀ g ∈ Γ, ∀ a,
      Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g) (F a) (F a))
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M]
    [IsSimpleOrder (Subcomodule k H M)] :
    ∃ n, IsPure q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ) := by
  obtain ⟨hW, hΓ'⟩ :=
    isWeilNumber_and_mapsTo_weightFiltration_of_isGradedPure hq hV hF ha₀ hb₀ hγ hΓ
  simp only [isPure_iff_forall_hasEigenvalue]
  by_cases h : ∃ μ, (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue μ
  · obtain ⟨μ₀, hμ₀⟩ := h
    refine ⟨weilWeight q μ₀, fun μ hμ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ
    exact (isWeilNumber_iff_weilWeight_eq (hW z z.property)).mpr
      (weight_eq_of_forall_le_parabolic hirr hV
        (fun x hx y hy ↦ weilWeight_mul (hW x hx) (hW y hy)) hΓ' hμ hμ₀)
  · exact ⟨0, fun μ hμ ↦ (h ⟨μ, hμ⟩).elim⟩

/-- **Irreducibility implies purity of weight zero in semisimple groups.** On a faithful
representation let `γ` be pure on the graded pieces of a finite increasing filtration that the
irreducible subgroup `Γ` of the semisimple group `G` preserves. Then `γ` is pure of weight zero on
every finite-dimensional representation of `G`. -/
theorem isPure_zero_of_forall_le_parabolic {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Comodule k H V]
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} {γ : WithConv (H →ₐ[k] k)}
    [FiniteDimensional k V] (hq : 1 < q) (hH : semisimpleCommHopfAlgProperty k H)
    (hirr : ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hF : Monotone F) (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (hγ : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    (hΓ : ∀ g ∈ Γ, ∀ a,
      Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g) (F a) (F a))
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) M γ) := by
  obtain ⟨hW, hΓ'⟩ :=
    isWeilNumber_and_mapsTo_weightFiltration_of_isGradedPure hq hV hF ha₀ hb₀ hγ hΓ
  refine isPure_iff_forall_hasEigenvalue.mpr fun μ hμ ↦ ?_
  obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ
  exact (isWeilNumber_iff_weilWeight_eq (hW z z.property)).mpr
    (weight_eq_zero_of_forall_le_parabolic hH hirr hV
      (fun x hx y hy ↦ weilWeight_mul (hW x hx) (hW y hy)) hΓ' hμ)

end WeilNumber

end HopfAlgebra

end TauCeti
