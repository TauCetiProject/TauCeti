/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter

/-!
# Cocharacters of a torus which are regular for a representation

Let a split torus `T` over a commutative ring act on a finitely generated module `V`. Identify `T`
with `D(ℤʳ)`. Only finitely many characters in `ℤʳ` have a nonzero weight space in `V`, and some
cocharacter of `T` separates these. So `T` acts on each weight space of this cocharacter in `V`
through a single character, and a single copy of `𝔾ₘ` sees the whole weight decomposition of `V`.
This is a statement about the coaction and not only about the rational points of `T`, so it has
content over finite fields too.

## Main declarations

* `TauCeti.splitTorusCommHopfAlgProperty.exists_forall_exists_lTensor_coact_eq_tmul`:
  the existence of such a cocharacter.
* `TauCeti.splitTorusCommHopfAlgProperty.exists_forall_exists_basePointsRepresentation_eq_smul`:
  the rational points of `T` act by scalars on each of its weight spaces.

## References

* J. S. Milne, *Algebraic Groups*, (2017), proof of Theorem 17.65.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

/-- **A cocharacter of a torus which is regular for a representation.** Let a split torus `T` over a
commutative ring map to an affine monoid `G`, and let `V` be a finitely generated representation of
`G`. Then `T` has a cocharacter such that `T` acts on each weight space in `V` of the induced
cocharacter of `G` through one character `χ` of `T`. Here characters are group-like elements of the
coordinate ring. -/
theorem splitTorusCommHopfAlgProperty.exists_forall_exists_lTensor_coact_eq_tmul
    {k : Type u} [CommRing k] {K : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hK : splitTorusCommHopfAlgProperty k K) {H : Type*} [CommRing H] [Bialgebra k H]
    (f : H →ₐc[k] K) (V : Type*) [AddCommMonoid V] [Module k V] [Comodule k H V]
    [Module.Finite k V] :
    ∃ l : K →ₐc[k] LaurentPolynomial k, ∀ n : ℤ, ∃ χ : GroupLike k K,
      ∀ v ∈ (l.comp f).cocharacterWeightSpace V n,
        f.toCoalgHom.toLinearMap.lTensor V (Comodule.coact v) = v ⊗ₜ[k] (χ : K) := by
  obtain ⟨r, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff k K).mp hK
  -- The underlying object of the full subcategory is the coordinate ring itself. For a split torus
  -- it is by definition the monoid algebra of `ℤʳ`.
  let e : MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) ≃ₐc[k] K.obj :=
    _root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i)
  let π : H →ₐc[k] MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
    e.symm.toBialgHom.comp f
  -- The pairing of a split torus is that of the diagonalizable group with character group `ℤʳ`.
  obtain ⟨ψ, hψ⟩ := π.exists_forall_exists_cocharacterWeightSpace_le V fun _ _ _ _ ↦
    DiagonalizableGroup.exists_pairing_ne_of_ne fun x hx ↦ Multiplicative.toAdd.injective
      (SplitTorus.eq_zero_of_forall_pairing_eq_zero (m := x.toAdd) (by simpa using hx))
  refine ⟨e.symm.toBialgHom.cocharacter ψ, fun n ↦ ?_⟩
  rw [BialgHom.cocharacter_comp]
  obtain ⟨χ, hχ⟩ := hψ n
  refine ⟨⟨e (MonoidAlgebra.single χ 1), (MonoidAlgebra.isGroupLikeElem_single_one χ).map e⟩,
    fun v hv ↦ ?_⟩
  -- The underlying element of this group-like element is by definition `e (single χ 1)`.
  refine DiagonalizableGroup.lTensor_coact_eq_tmul_of_comp_eq
    (δ := e.toBialgHom.toCoalgHom.toLinearMap) (LinearMap.ext fun x ↦ ?_) (hχ hv)
  -- By definition of `π`, both sides are values of `e ∘ e⁻¹` and of the identity at `f x`.
  exact e.apply_symm_apply (f x)

/-- **Rational points act by scalars on the weight spaces of a regular cocharacter.** Let a split
torus `T` over a commutative ring map to an affine group `G`, and let `V` be a finitely generated
representation of `G`. Then `T` has a cocharacter such that every rational point `t` of `T` acts on
each weight space in `V` of the induced cocharacter of `G` by the scalar `χ(t)`, for a character `χ`
of `T` which depends only on the weight space. -/
theorem splitTorusCommHopfAlgProperty.exists_forall_exists_basePointsRepresentation_eq_smul
    {k : Type u} [CommRing k] {K : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hK : splitTorusCommHopfAlgProperty k K) {H : Type*} [CommRing H] [HopfAlgebra k H]
    (f : H →ₐc[k] K) (V : Type*) [AddCommMonoid V] [Module k V] [Comodule k H V]
    [Module.Finite k V] :
    ∃ l : K →ₐc[k] LaurentPolynomial k, ∀ n : ℤ, ∃ χ : GroupLike k K,
      ∀ t : WithConv (K →ₐ[k] k), ∀ v ∈ (l.comp f).cocharacterWeightSpace V n,
        Comodule.basePointsRepresentation V (BialgHom.mapDomain f t) v = t.ofConv χ • v := by
  obtain ⟨l, hl⟩ := hK.exists_forall_exists_lTensor_coact_eq_tmul f V
  refine ⟨l, fun n ↦ (hl n).imp fun χ hχ t v hv ↦ ?_⟩
  rw [← Comodule.basePointsRepresentation_corestrict]
  let _ : Comodule k K V := Comodule.Corestrict f.toCoalgHom
  refine Comodule.basePointsRepresentation_apply_of_mem_weightSpace t
    (GroupLike.mem_weightSpace.mpr ?_)
  rw [Comodule.corestrict_coact, Comodule.corestrictCoact_eq_lTensor, LinearMap.comp_apply]
  exact hχ v hv

end TauCeti
