/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
public import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Reflection
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.LinearAlgebra.Reflection

/-!
# Coroots of the roots of a split reductive group

Let `T` be a split maximal torus of an affine group `G`, with character lattice `X`. An additive
function `β : X → ℤ`, that is, a cocharacter of `T`, is a coroot of the character `α` if
`⟨α, β⟩ = 2` and the reflection `χ ↦ χ - ⟨χ, β⟩ α` is the action on `X` of a rational point of `G`
that normalizes `T`. Over a nonzero ring a character has at most one coroot, because over a field
the Weyl group of `T` is finite, and a finite group contains at most one reflection in a given
vector.

Over a field of characteristic zero, let `(h, x, y)` be an `sl₂`-triple in `Lie G` with `x` of
weight `α` and `y` of weight `-α`. It integrates to a homomorphism `SL₂ → G`. The vector `h` acts
semisimply in every representation and is fixed by `T`, so it is tangent to `T` by maximality. Hence
the restriction of the homomorphism to the diagonal torus is a cocharacter of `T`. It is the coroot
of `α`, and the image of `[[0, -1], [1, 0]]` represents the reflection.

If `G` is reductive, then every root vector belongs to such a triple, so every root has a coroot.
The field need not be algebraically closed, and the proof does not use the classification of
reductive groups of semisimple rank one.

## Main definitions

* `TauCeti.SplitMaximalTorus.IsCoroot`: the predicate.

## Main results

* `TauCeti.SplitMaximalTorus.IsCoroot.unique`: a character has at most one coroot.
* `TauCeti.SplitMaximalTorus.IsCoroot.neg`, `TauCeti.SplitMaximalTorus.IsCoroot.baseChange` and
  `TauCeti.SplitMaximalTorus.IsCoroot.map_of_mem_weylGroup`: the coroot of the opposite character,
  after base change, and of a conjugate under the Weyl group.
* `TauCeti.SplitMaximalTorus.mem_range_tangentVector_of_isSl2Triple`: the semisimple element of an
  `sl₂`-triple is tangent to `T` if it has weight zero.
* `TauCeti.SplitMaximalTorus.exists_isCoroot_of_isSl2Triple`: the semisimple element of an
  `sl₂`-triple of root vectors is the tangent vector of a coroot, and the cocharacter of the triple
  is this coroot.
* `TauCeti.SplitMaximalTorus.existsUnique_isCoroot`: every root of a reductive group over a field of
  characteristic zero has a unique coroot.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., §13.18.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., §7.1 and §7.3.
-/

public section

open Module Multiplicative TauCeti
open scoped TensorProduct

universe u

namespace TauCeti.SplitMaximalTorus

section Ring

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- An additive function `β` on the characters of a split maximal torus `T`, that is, a cocharacter
of `T`, is a **coroot** of the character `α` if `⟨α, β⟩ = 2` and the reflection
`χ ↦ χ - ⟨χ, β⟩ α` is the action of a rational point of the group on the characters of `T`. -/
structure IsCoroot (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ) : Prop where
  /-- The pairing of a character with its coroot is `2`. -/
  apply_self : β α = 2
  /-- A rational point normalizes the torus and acts on its characters as the reflection. -/
  exists_conjugatesBy : ∃ g : WithConv (H →ₐ[R] R), T.coordinateMap.hom.ConjugatesBy g
    (reflection apply_self).toAddEquiv.toAddMonoidHom.toMultiplicative

variable {T : SplitMaximalTorus R H r} {α : ULift.{u} (Fin r) →₀ ℤ}
  {β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ}

/-- A character with a coroot is nonzero. -/
theorem IsCoroot.ne_zero (h : T.IsCoroot α β) : α ≠ 0 := by
  rintro rfl
  simpa using h.apply_self

/-- The two ways of regarding a reflection as an endomorphism of the characters, written
multiplicatively, agree. -/
private theorem toMultiplicative_reflection (hβ : β α = 2) :
    (reflection hβ).toAddEquiv.toAddMonoidHom.toMultiplicative =
      ((mulAutMultiplicativeEquivIntLinearEquiv _).symm (reflection hβ)).toMonoidHom :=
  MonoidHom.ext fun χ ↦ by simp

/-- A cocharacter `β` with `⟨α, β⟩ = 2` is a coroot of `α` exactly when the reflection is in the
Weyl group of the torus. -/
theorem isCoroot_iff_mem_weylGroup [ConnectedSpace (PrimeSpectrum R)] (hβ : β α = 2) :
    T.IsCoroot α β ↔ (mulAutMultiplicativeEquivIntLinearEquiv _).symm (reflection hβ) ∈
      BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  rw [BialgHom.mem_weylGroup_iff_exists_conjugatesBy, ← toMultiplicative_reflection hβ]
  exact ⟨fun h ↦ h.exists_conjugatesBy, fun h ↦ ⟨hβ, h⟩⟩

/-- **The reflection in a character with a coroot is in the Weyl group** of the torus. -/
theorem IsCoroot.mem_weylGroup [ConnectedSpace (PrimeSpectrum R)] (h : T.IsCoroot α β) :
    (mulAutMultiplicativeEquivIntLinearEquiv _).symm (reflection h.apply_self) ∈
      BialgHom.weylGroup T.coordinateMap.hom T.surjective :=
  (isCoroot_iff_mem_weylGroup h.apply_self).mp h

/-- If `β` is a coroot of `α`, then `-β` is a coroot of `-α`. -/
theorem IsCoroot.neg (h : T.IsCoroot α β) : T.IsCoroot (-α) (-β) where
  apply_self := by simpa using h.apply_self
  exists_conjugatesBy := by
    obtain ⟨g, hg⟩ := h.exists_conjugatesBy
    refine ⟨g, ?_⟩
    convert hg using 3
    ext χ : 1
    simp [reflection_apply]

/-- **The Weyl group acts on the characters with a coroot.** If `β` is a coroot of `α`, then
`β ∘ w⁻¹` is a coroot of `w α`, for every `w` in the Weyl group of the torus. -/
theorem IsCoroot.map_of_mem_weylGroup [ConnectedSpace (PrimeSpectrum R)] (h : T.IsCoroot α β)
    {w : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)}
    (hw : (mulAutMultiplicativeEquivIntLinearEquiv _).symm w ∈
      BialgHom.weylGroup T.coordinateMap.hom T.surjective) :
    T.IsCoroot (w α) (β ∘ₗ w.symm.toLinearMap) := by
  have h2 : (β ∘ₗ w.symm.toLinearMap) (w α) = 2 := by simpa using h.apply_self
  refine (isCoroot_iff_mem_weylGroup h2).mpr ?_
  have hr : reflection h2 = w * reflection h.apply_self * w⁻¹ := by
    ext χ : 1
    simp [reflection_apply]
  rw [hr, map_mul, map_mul, map_inv]
  exact mul_mem (mul_mem hw h.mem_weylGroup) (inv_mem hw)

/-- **The reflection in a character with a coroot permutes the roots**, the nontrivial weights of
the torus on the Lie algebra. -/
theorem IsCoroot.ofAdd_sub_smul_mem_nontrivialAdjointWeights_iff
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (h : T.IsCoroot α β) {χ : ULift.{u} (Fin r) →₀ ℤ} :
    ofAdd (χ - β χ • α) ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↔
      ofAdd χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  obtain ⟨g, hg⟩ := h.exists_conjugatesBy
  rw [toMultiplicative_reflection] at hg
  have hw := Derivation.mem_nontrivialAdjointWeights_apply_iff
    (M := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.coordinateMap.hom g⁻¹ _
    (by rw [inv_inv]
        exact BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mp hg) (ofAdd χ)
  rwa [mulAutMultiplicativeEquivIntLinearEquiv_symm_apply_apply, toAdd_ofAdd, reflection_apply]
    at hw

/-- **Coroots are stable under base change.** -/
theorem IsCoroot.baseChange (S : Type u) [CommRing S] [Algebra R S] (h : T.IsCoroot α β) :
    (T.baseChange S).IsCoroot α β where
  apply_self := h.apply_self
  exists_conjugatesBy := by
    obtain ⟨g, hg⟩ := h.exists_conjugatesBy
    exact ⟨_, (BialgHom.conjugatesBy_baseChangePointsMulEquiv_iff
      (baseChange_coordinateMap_hom_one_tmul S T)).mpr (hg.mapValue (Algebra.ofId R S))⟩

private theorem IsCoroot.unique_of_field {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] {T : SplitMaximalTorus k H r}
    {β β' : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ} (h : T.IsCoroot α β) (h' : T.IsCoroot α β') :
    β = β' := by
  let φ := (mulAutMultiplicativeEquivIntLinearEquiv (ULift.{u} (Fin r) →₀ ℤ)).symm
  let W := (BialgHom.weylGroup T.coordinateMap.hom T.surjective).comap φ.toMonoidHom
  have : Finite W := .of_injective (β := BialgHom.weylGroup T.coordinateMap.hom T.surjective)
    (fun w ↦ ⟨φ w, w.property⟩) fun v w hvw ↦ Subtype.ext (φ.injective (congrArg Subtype.val hvw))
  exact Dual.eq_of_reflection_mem W h.apply_self h'.apply_self h.mem_weylGroup h'.mem_weylGroup

/-- **A character has at most one coroot**, over a nonzero ring: over a field the Weyl group is
finite, so it contains at most one reflection in a given vector. -/
theorem IsCoroot.unique [Nontrivial R] {β' : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ}
    (h : T.IsCoroot α β) (h' : T.IsCoroot α β') : β = β' := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  exact (h.baseChange (R ⧸ m)).unique_of_field (h'.baseChange (R ⧸ m))

end Ring

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ} {α : ULift.{u} (Fin r) →₀ ℤ}

/-- The semisimple element of an `sl₂`-triple, if it has weight zero for a split maximal torus, is
tangent to the torus, over an algebraically closed field. -/
private theorem mem_lieSubalgebra_of_isSl2Triple_of_isAlgClosed [IsAlgClosed k]
    (T : SplitMaximalTorus k H r) {h x y : Dual k (Bialgebra.CotangentSpace k H)}
    (t : IsSl2Triple h x y) (hh : h ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    Derivation.cotangentLinearEquiv (B := k) h ∈ T.definingIdeal.lieSubalgebra (B := k) := by
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  refine T.mem_lieSubalgebra_of_isSemisimple_differential V hV hh ?_
  -- `h` is the tangent vector of the cocharacter of the triple, so it acts semisimply.
  have t' := t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ
  have he : (e.symm.toBialgHom.comp e.toBialgHom).comp t'.cocharacter = t'.cocharacter :=
    BialgHom.ext fun z ↦ e.symm_apply_apply _
  rw [← Derivation.cotangentDualLieEquiv_apply, ← t'.derivationComp_cocharacter_unit, ← he,
    BialgHom.comp_assoc, derivationComp_comp, LinearMap.comp_apply]
  exact DiagonalizableGroup.isSemisimple_differential V (e.toBialgHom.comp t'.cocharacter) _

/-- **The semisimple element of an `sl₂`-triple, if it has weight zero for a split maximal torus, is
tangent to the torus.** -/
theorem mem_range_tangentVector_of_isSl2Triple (T : SplitMaximalTorus k H r)
    {h x y : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h x y)
    (hh : h ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    h ∈ LinearMap.range (BialgHom.tangentVector
      (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom) := by
  rw [BialgHom.mem_range_tangentVector_iff]
  suffices hT : Derivation.cotangentLinearEquiv (B := k) h ∈
      T.definingIdeal.lieSubalgebra (B := k) by
    rw [lieSubalgebra_definingIdeal, LieHom.mem_range] at hT
    simpa only [derivationCompLieHom_apply] using hT
  let K := AlgebraicClosure k
  have tK : IsSl2Triple (Derivation.cotangentDualBaseChangeEquiv k K H (1 ⊗ₜ[k] h))
      (Derivation.cotangentDualBaseChangeEquiv k K H (1 ⊗ₜ[k] x))
      (Derivation.cotangentDualBaseChangeEquiv k K H (1 ⊗ₜ[k] y)) := {
    h_ne_zero := (Derivation.cotangentDualBaseChangeEquiv_one_tmul_eq_zero_iff ..).not.mpr
      t.h_ne_zero
    lie_e_f := by rw [Derivation.lie_cotangentDualBaseChangeEquiv_tmul, one_mul, t.lie_e_f]
    lie_h_e_nsmul := by
      rw [Derivation.lie_cotangentDualBaseChangeEquiv_tmul, one_mul, t.lie_h_e_nsmul,
        TensorProduct.tmul_smul, map_nsmul]
    lie_h_f_nsmul := by
      rw [Derivation.lie_cotangentDualBaseChangeEquiv_tmul, one_mul, t.lie_h_f_nsmul,
        TensorProduct.tmul_neg, TensorProduct.tmul_smul, map_neg, map_nsmul] }
  have hK := (T.baseChange K).mem_lieSubalgebra_of_isSl2Triple_of_isAlgClosed tK
    (T.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace K hh 1)
  rw [definingIdeal_baseChange] at hK
  open _root_.TauCeti.CommHopfAlgCat in
  exact (cotangentDualBaseChangeEquiv_one_tmul_mem_lieSubalgebra_baseChangeHopfIdeal_iff
    T.definingIdeal h).mp hK

/-- **The coroot of an `sl₂`-triple of root vectors.** Let `(h, x, y)` be an `sl₂`-triple in the Lie
algebra of an affine group such that `x` has weight `α` and `y` has weight `-α` for a split maximal
torus `T`. Then `α` has a coroot `β`, the vector `h` is the tangent vector of `β`, and `β` is the
cocharacter of the triple. -/
theorem exists_isCoroot_of_isSl2Triple (T : SplitMaximalTorus k H r)
    {h x y : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h x y)
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (-α))) :
    ∃ β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ, T.IsCoroot α β ∧
      h = BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
        (Algebra.linearMap ℤ k ∘ₗ β) ∧
      T.coordinateMap.hom.cocharacter β.toAddMonoidHom.toMultiplicative =
        (t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))).cocharacter := by
  obtain ⟨c, rfl⟩ := T.mem_range_tangentVector_of_isSl2Triple t
    (t.lie_e_f ▸ Derivation.lie_mem_adjointWeightSpace_ofAdd (add_neg_cancel α) hx hy)
  have t' := t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))
  simp only [Derivation.cotangentDualLieEquiv_apply] at t'
  obtain ⟨β, hβ, rfl, hc⟩ := t'.exists_cocharacter_eq_cocharacter
    (X := ULift.{u} (Fin r) →₀ ℤ) T.surjective hx
  refine ⟨β, ⟨hβ, _, t'.conjugatesBy_weylPoint (X := ULift.{u} (Fin r) →₀ ℤ) hβ hx hy⟩, rfl,
    hc.trans ?_⟩
  congr 1 <;> simp

/-- **Every root of a reductive group has a unique coroot**, for a split maximal torus over a field
of characteristic zero. In particular the reflection in the root is induced by a rational point,
even if the field is not algebraically closed. -/
theorem existsUnique_isCoroot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (hα : ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃! β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ, T.IsCoroot α β := by
  obtain ⟨hα₁, hα₂⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα₂
  obtain ⟨h, -, y, hy, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH
    (fun h ↦ hα₁ (ofAdd_eq_one.mpr h)) hx hx₀
  obtain ⟨β, hβ, -⟩ := T.exists_isCoroot_of_isSl2Triple t hx hy
  exact ⟨β, hβ, fun β' hβ' ↦ hβ'.unique hβ⟩

end TauCeti.SplitMaximalTorus
