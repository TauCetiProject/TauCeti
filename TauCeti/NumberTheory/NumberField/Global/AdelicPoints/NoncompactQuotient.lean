/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NormOne.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Reductive.JacobsonMorozov
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Unipotent
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Isotropic groups have noncompact adelic quotients

Let `G` be a connected reductive group over a number field `K`, and let `G(𝔸_K)^1` be the norm-one
subgroup of its adelic points. If the quotient `G(𝔸_K)^1 / G(K)` is compact, then `1` is the only
unipotent element of `G(K)`, and every cocharacter of `G` over `K` is central, so that `G` has no
proper parabolic subgroup `P(λ)` over `K`. So `G(𝔸_K)^1 / G(K)` is not compact if `G` has a proper
parabolic subgroup `P(λ)` over `K`, for example for `SL_n` with `n ≥ 2`. The quotient here is the
space of left cosets; inversion identifies it with `G(K) \ G(𝔸_K)^1`
(`QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel`).

The proof is the criterion of Selberg and Godement. In a topological group, an element `γ ≠ 1` of a
discrete subgroup with compact quotient does not have conjugates arbitrarily close to `1`
(`TauCeti.eq_one_of_mem_of_one_mem_closure_conjugatesOf`). By the Jacobson–Morozov theorem a
unipotent element `u` of `G(K)` is the image of the matrix `1 + E₀₁` under a homomorphism `SL₂ → G`
over `K`. In `SL₂(𝔸_K)` the matrix `1 + E₀₁` is conjugate to `1 + a² E₀₁` for every idele `a`, and
there are ideles arbitrarily close to `0` in the adele ring. So `u` has conjugates in `G(𝔸_K)^1`
arbitrarily close to `1`. The conjugating elements lie in `G(𝔸_K)^1` because `SL₂` has no nontrivial
rational character.

## Main results

* `TauCeti.AdelicPoints.mapDomain_transvection_eq_one_of_compactSpace_quotient`: if
  `G(𝔸_K)^1 / G(K)` is compact, for any affine group `G`, then every homomorphism `SL_n → G` over
  `K` is trivial on the transvections over `K`.
* `TauCeti.reductiveCommHopfAlgProperty.eq_one_of_isUnipotentPoint_of_compactSpace_quotient`: if
  `G` is reductive and `G(𝔸_K)^1 / G(K)` is compact, then `1` is the only unipotent element of
  `G(K)`.
* `TauCeti.reductiveCommHopfAlgProperty.isAnisotropicModCenter_id_of_compactSpace_quotient`: in
  this case every cocharacter of `G` over `K` is central.
* `TauCeti.reductiveCommHopfAlgProperty.
    not_compactSpace_quotient_of_parabolicDefiningHopfIdeal_ne_bot`:
  `G(𝔸_K)^1 / G(K)` is not compact if `G` has a proper parabolic subgroup `P(λ)` over `K`.
* `TauCeti.AdelicPoints.not_compactSpace_quotient_range_diagonal_specialLinear`:
  `SL_n(𝔸_K) / SL_n(K)` is not compact for `n ≥ 2`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Theorem 5.8, p. 22.
* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 21.
* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  §11.
-/

public section

open NumberField WithConv

universe u

namespace TauCeti

namespace AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {i j : Fin n}

section

variable {H : Type*} [Semiring H] [HopfAlgebra K H]

/-- **Rational root elements contract to `1` in the norm-one subgroup.** Let `φ : SL_n → G` be a
homomorphism of affine groups over a number field `K`. For every `c ∈ K`, the image in `G(𝔸_K)^1` of
the transvection `1 + c E_{i j}` has conjugates in `G(𝔸_K)^1` arbitrarily close to `1`. -/
theorem one_mem_closure_conjugatesOf_mapDomain_transvection (hij : i ≠ j) (c : K)
    (φ : H →ₐc[K] SpecialLinear.coordinateHopfAlgebra K n) :
    (1 : normOne K H) ∈ closure (conjugatesOf
      ⟨diagonal (𝓞 K) K H (φ.mapDomain ((SpecialLinear.pointsMulEquiv (A := K) K n).symm
        (Matrix.SpecialLinearGroup.transvection hij c))), diagonal_mem_normOne _⟩) := by
  let e := SpecialLinear.pointsContinuousMulEquiv K (AdeleRing (𝓞 K) K) n
  -- The homomorphism `SL_n(𝔸) → G(𝔸)^1` given by `φ`.
  let ψ : Matrix.SpecialLinearGroup (Fin n) (AdeleRing (𝓞 K) K) →* normOne K H :=
    ((φ.mapDomain).comp (e.symm : _ →* _)).codRestrict _ fun M ↦ mem_normOne_iff.2 fun χ ↦ by
      -- A rational character of `G` pulls back to one of `SL_n`, which is trivial.
      rw [MonoidHom.comp_apply, GroupLike.characterValue_mapDomain,
        Subsingleton.elim (φ.mapGroupLike χ) 1]
      simp
  have hψ : Continuous ψ :=
    (φ.continuous_mapDomain.comp e.symm.continuous).subtype_mk _
  have hγ : ψ (Matrix.SpecialLinearGroup.transvection hij (algebraMap K _ c)) =
      ⟨diagonal (𝓞 K) K H (φ.mapDomain ((SpecialLinear.pointsMulEquiv (A := K) K n).symm
        (Matrix.SpecialLinearGroup.transvection hij c))), diagonal_mem_normOne _⟩ := by
    refine Subtype.ext (.trans ?_ (mapDomain_diagonal (𝓞 K) φ _))
    refine congrArg φ.mapDomain ?_
    rw [diagonal_eq_mapValue, SpecialLinear.mapValue_pointsMulEquiv_symm_apply,
      Matrix.SpecialLinearGroup.map_transvection]
    exact SpecialLinear.pointsContinuousMulEquiv_symm_apply ..
  rw [← hγ, ← map_one ψ]
  exact map_mem_closure hψ (Matrix.SpecialLinearGroup.one_mem_closure_conjugatesOf_transvection hij
    _ (AdeleRing.zero_mem_closure_setOf_isUnit _ _)) fun _ h ↦ ψ.map_isConj h

end

variable {H : Type u} [CommRing H] [HopfAlgebra K H]

/-- **A compact quotient leaves no room for `SL_n`.** Let `G` be an affine group over a number field
`K` such that `G(𝔸_K)^1 / G(K)` is compact. Then every homomorphism `SL_n → G` over `K` is trivial
on the transvections over `K`. -/
theorem mapDomain_transvection_eq_one_of_compactSpace_quotient
    [CompactSpace (normOne K H ⧸ rationalSubgroupOfNormOne K H)] (hij : i ≠ j) (c : K)
    (φ : H →ₐc[K] SpecialLinear.coordinateHopfAlgebra K n) :
    φ.mapDomain ((SpecialLinear.pointsMulEquiv (A := K) K n).symm
      (Matrix.SpecialLinearGroup.transvection hij c)) = 1 := by
  set u := φ.mapDomain ((SpecialLinear.pointsMulEquiv (A := K) K n).symm
    (Matrix.SpecialLinearGroup.transvection hij c))
  have h := one_mem_closure_conjugatesOf_of_compactSpace_quotient
    (Γ := rationalSubgroupOfNormOne K H)
    (γ := ⟨⟨_, diagonal_mem_normOne u⟩, Subgroup.mem_subgroupOf.2 ⟨u, rfl⟩⟩)
    (one_mem_closure_conjugatesOf_mapDomain_transvection hij c φ)
  -- A function `x` on `G` comes from a quotient `G'` of finite type, for which `G'(K)` is discrete.
  refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
  obtain ⟨L, _, ι, -, hx⟩ := CommHopfAlgCat.exists_finiteType_injective_range_contains
    (CommHopfAlgCat.of K H) {x} (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := hx rfl
  let ρ : rationalSubgroupOfNormOne K H →* (diagonal (𝓞 K) K L).range :=
    ((ι.hom.mapDomain.comp (normOne K H).subtype).comp (Subgroup.subtype _)).codRestrict _ <| by
      rintro ⟨_, ⟨v, hv⟩⟩
      exact ⟨_, (mapDomain_diagonal (𝓞 K) ι.hom v).symm.trans (congrArg _ hv)⟩
  have hρ : Continuous ρ :=
    ((ι.hom.continuous_mapDomain.comp continuous_subtypeVal).comp
      continuous_subtypeVal).subtype_mk _
  have h1 : 1 ∈ closure (conjugatesOf (ρ ⟨⟨_, diagonal_mem_normOne u⟩, ⟨u, rfl⟩⟩)) :=
    map_one ρ ▸ map_mem_closure hρ h fun _ hx ↦ ρ.map_isConj hx
  rw [closure_discrete] at h1
  have h2 : diagonal (𝓞 K) K L (ι.hom.mapDomain u) = 1 :=
    (mapDomain_diagonal (𝓞 K) ι.hom u).symm.trans (congrArg Subtype.val (isConj_one_left.1 h1))
  have h3 := diagonal_injective (R := 𝓞 K) (h2.trans (map_one _).symm)
  simpa using DFunLike.congr_fun (congrArg ofConv h3) y

variable (K) in
/-- **`SL_n(𝔸_K) / SL_n(K)` is not compact for `n ≥ 2`**, for a number field `K`. -/
theorem not_compactSpace_quotient_range_diagonal_specialLinear (hn : 2 ≤ n) :
    ¬CompactSpace (AdelicPoints (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n) ⧸
      (diagonal (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n)).range) := by
  intro _
  have hij : (⟨0, by lia⟩ : Fin n) ≠ ⟨1, by lia⟩ := by simp
  -- As `SL_n(𝔸)^1` is closed in `SL_n(𝔸)`, its quotient by `SL_n(K)` is compact too.
  have := (Subgroup.isClosedEmbedding_quotientSubgroupOfToQuotient
    (range_diagonal_le_normOne K (SpecialLinear.coordinateHopfAlgebra K n))
    (isClosed_normOne K _)).compactSpace
  simpa using mapDomain_transvection_eq_one_of_compactSpace_quotient hij (1 : K) (BialgHom.id K _)

end AdelicPoints

namespace reductiveCommHopfAlgProperty

open AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- **A reductive group with compact adelic quotient has no nontrivial rational unipotent
elements.** If `G` is a connected reductive group over a number field `K` and `G(𝔸_K)^1 / G(K)` is
compact, then `1` is the only unipotent element of `G(K)`. -/
theorem eq_one_of_isUnipotentPoint_of_compactSpace_quotient (hH : reductiveCommHopfAlgProperty K H)
    [CompactSpace (normOne K H ⧸ rationalSubgroupOfNormOne K H)] {u : WithConv (H →ₐ[K] K)}
    (hu : HopfAlgebra.IsUnipotentPoint u) : u = 1 := by
  obtain ⟨φ, rfl⟩ := hH.isUnipotentPoint_iff_exists_mapDomain_eq.1 hu
  exact mapDomain_transvection_eq_one_of_compactSpace_quotient _ _ φ

/-- **A reductive group with compact adelic quotient is anisotropic modulo its centre.** If `G` is a
connected reductive group over a number field `K` and `G(𝔸_K)^1 / G(K)` is compact, then every
cocharacter of `G` over `K` is central. -/
theorem isAnisotropicModCenter_id_of_compactSpace_quotient (hH : reductiveCommHopfAlgProperty K H)
    [CompactSpace (normOne K H ⧸ rationalSubgroupOfNormOne K H)] :
    (BialgHom.id K H).IsAnisotropicModCenter :=
  hH.isAnisotropicModCenter_id_iff_forall_isUnipotentPoint_eq_one.2 fun _ ↦
    hH.eq_one_of_isUnipotentPoint_of_compactSpace_quotient

/-- **Isotropic groups have noncompact quotients.** If a connected reductive group `G` over a number
field `K` has a proper parabolic subgroup `P(l)`, for a cocharacter `l` over `K`, then
`G(𝔸_K)^1 / G(K)` is not compact. -/
theorem not_compactSpace_quotient_of_parabolicDefiningHopfIdeal_ne_bot
    (hH : reductiveCommHopfAlgProperty K H) {l : H →ₐc[K] LaurentPolynomial K}
    (hl : Cocharacter.parabolicDefiningHopfIdeal l ≠ ⊥) :
    ¬CompactSpace (normOne K H ⧸ rationalSubgroupOfNormOne K H) := fun _ ↦
  hl <| eq_bot_mono (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l) <|
    (BialgHom.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint l).2 <| by
      simpa using BialgHom.isAnisotropicModCenter_iff.1
        hH.isAnisotropicModCenter_id_of_compactSpace_quotient l

end reductiveCommHopfAlgProperty

end TauCeti
