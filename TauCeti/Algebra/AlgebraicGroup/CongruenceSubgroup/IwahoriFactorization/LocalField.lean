/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.ClosedEmbedding
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.IwahoriFactorization
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence

/-!
# Iwahori factorizations for cocharacters over a local field

Let `E` be a nonarchimedean local field, `G` an affine group of finite type over a commutative ring
`R` of which `E` is an algebra, for instance `R = E`, and `λ` a cocharacter of `G`. Every
neighbourhood of `1` in `G(E)` contains a compact open subgroup `K` with an Iwahori factorization

`K = (K ∩ U(λ)(E)) (K ∩ Z(λ)(E)) (K ∩ U(-λ)(E))`

with unique factors, for which all the elements `λ(t)` with `0 < |t| < 1` are strictly positive. If
`G` is reductive, then `P(λ)` is a parabolic subgroup with unipotent radical `U(λ)` and Levi
subgroup `Z(λ)`, and `P(-λ)` is an opposite parabolic subgroup.

Neither smoothness of `G` nor a model of `G` and `λ` over the valuation ring is needed. For smooth
groups over the valuation ring, the factorizations of the congruence subgroups are in
`TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Topology`.

By base change one can assume that `R = E`. The proof then takes for `K` the preimage of a principal
congruence subgroup of `GL_n(E)` under a closed embedding `ψ : G(E) → GL_n(E)` that sends `λ` to a
diagonal cocharacter (`BialgHom.exists_isClosedEmbedding_generalLinearGroup`). A small element `x`
of `G(E)` is a product of elements of `U(λ)(E)`, `Z(λ)(E)` and `U(-λ)(E)`, because the big cell is a
neighbourhood of `1` (`BialgHom.exists_forall_exists_unipotent_mul_levi_mul_unipotent_eq`). The
images of the factors under `ψ` are the factors of `ψ x` in the Iwahori factorization of the
congruence subgroup, by the uniqueness of block `LDU` factorizations.

## Main results

* `BialgHom.exists_hasIwahoriFactorization_forall_isStrictlyPositive`: the existence of `K`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Propositions 1.4.3 and 1.4.4.
-/

public section

open Matrix OrderDual Topology ValuativeRel WithConv TauCeti TauCeti.Cocharacter
open scoped TauCeti.PointTopology TensorProduct

universe u

namespace BialgHom

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H]

/-- The case of `BialgHom.exists_hasIwahoriFactorization_forall_isStrictlyPositive` in which the
group and the cocharacter are defined over the local field itself. -/
private theorem exists_hasIwahoriFactorization_forall_isStrictlyPositive_self
    [HopfAlgebra E H] [Algebra.FiniteType E H]
    (l : H →ₐc[E] LaurentPolynomial E) {s : Set (WithConv (H →ₐ[E] E))} (hs : s ∈ 𝓝 1) :
    ∃ K : Subgroup (WithConv (H →ₐ[E] E)), (K : Set (WithConv (H →ₐ[E] E))) ⊆ s ∧
      IsCompact (K : Set (WithConv (H →ₐ[E] E))) ∧ IsOpen (K : Set (WithConv (H →ₐ[E] E))) ∧
      K.HasIwahoriFactorization (unipotent E l) (unipotent E l.oppositeCocharacter)
        (levi E l).subtype ∧
      ∀ (ϖ : 𝒪[E]) (t : Eˣ), ϖ ∈ 𝓂[E] → (ϖ : E) = t →
        K.IsStrictlyPositive (unipotent E l) (unipotent E l.oppositeCocharacter)
          (levi E l).subtype ⟨pointsHom E l t, pointsHom_mem_levi t⟩ := by
  obtain ⟨n, w, ψ, hψ, hU, hU', hZ, ht⟩ := l.exists_isClosedEmbedding_generalLinearGroup E
  obtain ⟨f, hf, hcell⟩ := l.exists_forall_exists_unipotent_mul_levi_mul_unipotent_eq
  have hfs : {x : WithConv (H →ₐ[E] E) | x.ofConv f ≠ 0} ∈ 𝓝 1 :=
    (isOpen_compl_singleton.preimage (PointTopology.continuous_eval_ofConv f)).mem_nhds
      (by simpa using hf)
  -- Choose `r` such that the preimage of the congruence subgroup of level `r` lies in the big cell.
  have hs' := Filter.inter_mem hs hfs
  rw [hψ.isInducing.nhds_eq_comap, map_one,
    ((hasBasis_nhds_one_map_ker_map_quotientMk (Fin n) E).comap ψ).mem_iff] at hs'
  obtain ⟨r, hr, hrs⟩ := hs'
  have hJ : 𝓂[E] ^ r ≤ Ring.jacobson 𝒪[E] :=
    (Ideal.pow_le_self hr).trans (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  refine ⟨.comap ψ _, fun x hx ↦ (hrs hx).1,
    hψ.isCompact_preimage (isCompact_map_ker_map_quotientMk r),
    (isOpen_map_ker_map_quotientMk r).preimage hψ.continuous, ?_, fun ϖ t hϖ hϖt ↦ ?_⟩
  · rw [hU, hU']
    refine (hasIwahoriFactorization_map_ker_map_quotientMk hJ).comap ?_ hψ.injective
      (levi E l).subtype_injective (fun m ↦ ?_) fun c hc ↦ ?_
    · rintro ⟨u, d, v⟩ ⟨hu, -, hv⟩ ⟨u', d', v'⟩ ⟨hu', -, hv'⟩ h
      obtain ⟨h₁, h₂, h₃⟩ := eq_of_unitriangular_mul_levi_mul_unitriangular_eq hu d.property hv
        hu' d'.property hv' h
      exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) h₃)
    · rw [Subgroup.range_subtype]
      exact (hZ.le m.property :)
    · obtain ⟨u, hu, z, hz, v, hv, rfl⟩ := hcell c (hrs hc).2
      exact ⟨u, hU.le hu, ⟨z, hz⟩, v, hU'.le hv, rfl⟩
  · rw [hU, hU']
    exact (isStrictlyPositive_blockCocharacter hϖ hϖt
      (fun _ _ _ _ h ↦ ofDual_lt_ofDual.2 h) r).comap hψ.isInducing (ht t)

/-- **Small compact open subgroups with Iwahori factorizations.** Let `λ` be a cocharacter of an
affine group `G = Spec H` of finite type over a commutative ring `R`, and let `E` be a
nonarchimedean local field that is an `R`-algebra, for instance `R = E` or `R = 𝒪[E]`. Every
neighbourhood of `1` in `G(E)` contains a compact open subgroup `K` with an Iwahori factorization
with respect to `U(λ)(E)`, `Z(λ)(E)` and `U(-λ)(E)`, for which `λ(t)` is strictly positive for every
`t ≠ 0` in the maximal ideal of the valuation ring. -/
theorem exists_hasIwahoriFactorization_forall_isStrictlyPositive {R : Type*} [CommRing R]
    [HopfAlgebra R H] [Algebra.FiniteType R H] [Algebra R E]
    (l : H →ₐc[R] LaurentPolynomial R) {s : Set (WithConv (H →ₐ[R] E))} (hs : s ∈ 𝓝 1) :
    ∃ K : Subgroup (WithConv (H →ₐ[R] E)), (K : Set (WithConv (H →ₐ[R] E))) ⊆ s ∧
      IsCompact (K : Set (WithConv (H →ₐ[R] E))) ∧ IsOpen (K : Set (WithConv (H →ₐ[R] E))) ∧
      K.HasIwahoriFactorization (unipotent E l) (unipotent E l.oppositeCocharacter)
        (levi E l).subtype ∧
      ∀ (ϖ : 𝒪[E]) (t : Eˣ), ϖ ∈ 𝓂[E] → (ϖ : E) = t →
        K.IsStrictlyPositive (unipotent E l) (unipotent E l.oppositeCocharacter)
          (levi E l).subtype ⟨pointsHom E l t, pointsHom_mem_levi t⟩ := by
  -- Pull back the subgroup for the base change of `G` to `E` along `G(E) ≃ G_E(E)`.
  let e : WithConv (H →ₐ[R] E) ≃ₜ* WithConv (E ⊗[R] H →ₐ[E] E) :=
    PointTopology.baseChangePointsContinuousMulEquiv
  let ψ : WithConv (H →ₐ[R] E) →* WithConv (E ⊗[R] H →ₐ[E] E) := e.toMulEquiv.toMonoidHom
  have hψ : IsClosedEmbedding ψ := e.toHomeomorph.isClosedEmbedding
  have he (x) : ψ x = AlgHom.baseChangePointsMulEquiv x :=
    PointTopology.baseChangePointsContinuousMulEquiv_apply x
  have hU : unipotent E l = (unipotent E (l.baseChangeCocharacter E)).comap ψ := by
    ext x
    simp [he]
  have hU' : unipotent E l.oppositeCocharacter =
      (unipotent E (l.baseChangeCocharacter E).oppositeCocharacter).comap ψ := by
    ext x
    simp [he, oppositeCocharacter_baseChangeCocharacter]
  obtain ⟨K, hKs, hKc, hKo, hf, ha⟩ :=
    (l.baseChangeCocharacter E).exists_hasIwahoriFactorization_forall_isStrictlyPositive_self
      ((map_continuous e.symm).continuousAt.preimage_mem_nhds (by rwa [map_one]) :
        e.symm ⁻¹' s ∈ 𝓝 1)
  refine ⟨K.comap ψ, fun x hx ↦ by simpa [ψ] using hKs hx,
    hψ.isCompact_preimage hKc, hKo.preimage hψ.continuous, ?_,
    fun ϖ t hϖ hϖt ↦ ?_⟩
  · rw [hU, hU']
    refine hf.comap ?_ hψ.injective (levi E l).subtype_injective (fun m ↦ ?_) fun c hc ↦ ?_
    · rintro ⟨u, z, v⟩ ⟨hu, -, hv⟩ ⟨u', z', v'⟩ ⟨hu', -, hv'⟩ h
      have h₀ {x} (hx : x ∈ unipotent E (l.baseChangeCocharacter E)) :=
        (oppositeCocharacter_oppositeCocharacter (l.baseChangeCocharacter E)).symm ▸ hx
      obtain ⟨h₁, h₂, h₃⟩ := eq_of_unipotent_mul_levi_mul_unipotent_eq (h₀ hu) (h₀ hu')
        ((levi_oppositeCocharacter _).ge z.property) ((levi_oppositeCocharacter _).ge z'.property)
        hv hv' h
      exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) h₃)
    · rw [Subgroup.range_subtype]
      simp [he]
    · obtain ⟨u, hu, z, hz, v, hv, h⟩ := hf.exists_eq_mul _ hc
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨z, hzl⟩ := z
      obtain ⟨z, rfl⟩ := e.surjective z
      obtain ⟨v, rfl⟩ := e.surjective v
      exact ⟨u, hu.2, ⟨z, (baseChangePointsMulEquiv_mem_levi_iff l z).1 (he z ▸ hzl)⟩, v, hv.2,
        hψ.injective (by simpa [ψ] using h)⟩
  · rw [hU, hU']
    exact (ha ϖ t hϖ hϖt).comap hψ.isInducing
      (by simp [he, baseChangePointsMulEquiv_pointsHom])

end BialgHom
