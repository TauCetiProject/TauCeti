/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Semisimplification as a limit along a cocharacter of `GL_n`

Let `k` be a field and let `ρ : G → GL_n(k)` be a homomorphism from an abstract group. This file
proves that there is a cocharacter `λ` of `GL_n` over `k` such that the dynamic parabolic `P(λ)`
contains the image of `ρ`, and such that the limit `g ↦ lim_{t → 0} λ(t) * ρ g * λ(t)⁻¹` is a
semisimple representation. So the semisimplification of `ρ` is a projection of `ρ` to a Levi
subgroup of a parabolic subgroup that contains the image.

The proof chooses a basis of `k ^ n` that is adapted to a filtration by stable subspaces with
semisimple graded pieces, and an integral weight for each basis vector. The limit keeps the diagonal
blocks of the matrices of `ρ`, so it is the sum of the graded pieces.

The computation uses the limit along a conjugate cocharacter, for an arbitrary affine group: it is
the conjugate of the limit.

## Main results

* `TauCeti.Cocharacter.limit_conjCocharacter`: the limit along `pλp⁻¹` is the conjugate by `p` of
  the limit along `λ`.
* `TauCeti.GeneralLinear.exists_isSemisimpleRepresentation_limit`: each representation has a
  semisimple limit along a cocharacter.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv BialgHom TauCeti.Cocharacter

namespace TauCeti

namespace Cocharacter

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

/-- The limit along the conjugate cocharacter `pλp⁻¹` is the conjugate by `p` of the limit along
`λ`. -/
theorem limit_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R) (p : WithConv (H →ₐ[R] R))
    (g : WithConv (H →ₐ[R] A)) (hg : g ∈ parabolic A (l.conjCocharacter p)) :
    limit A (l.conjCocharacter p) ⟨g, hg⟩ =
      AlgHom.mapValue (H := H) (Algebra.ofId R A) p *
        limit A l ⟨(AlgHom.mapValue (H := H) (Algebra.ofId R A) p)⁻¹ * g *
          AlgHom.mapValue (H := H) (Algebra.ofId R A) p,
          (mem_parabolic_conjCocharacter_iff l p g).mp hg⟩ *
        (AlgHom.mapValue (H := H) (Algebra.ofId R A) p)⁻¹ := by
  set q := AlgHom.mapValue (H := H) (Algebra.ofId R A) p with hq
  have h : extend A (l.conjCocharacter p) ⟨g, hg⟩ = constPolyPoint A q *
      extend A l ⟨q⁻¹ * g * q, (mem_parabolic_conjCocharacter_iff l p g).mp hg⟩ *
        (constPolyPoint A q)⁻¹ := by
    refine extend_unique ?_
    rw [map_mul, map_mul, map_inv, ofPolyPoint_constPolyPoint, ofPolyPoint_extend, conjugate_apply,
      conjugate_apply, genericPoint_conjCocharacter, map_mul, map_mul, map_inv, hq,
      constPoint_mapValue_ofId]
    group
  rw [limit_apply, h, map_mul, map_mul, map_inv, evalZeroPoint_constPolyPoint, ← limit_apply]

end Cocharacter

namespace GeneralLinear

universe u

section Basis

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- `σ` is the graded representation of `ρ` for the basis `b` with the weights `w`, and it is
semisimple. -/
private def IsGraded (ρ σ : Representation k G V) {ι : Type*} (b : Module.Basis ι k V)
    (w : ι → ℤ) : Prop :=
  σ.IsSemisimpleRepresentation ∧ ∀ g i j,
    (w i < w j → b.repr (ρ g (b j)) i = 0) ∧
      (w i = w j → b.repr (σ g (b j)) i = b.repr (ρ g (b j)) i) ∧
        (w i ≠ w j → b.repr (σ g (b j)) i = 0)

/-- Graded representations of a stable subspace and of the quotient give a graded representation of
the space. -/
private theorem isGraded_sumQuot {ρ : Representation k G V} {U : Submodule k V}
    (hU : ∀ g, U ≤ U.comap (ρ g)) {ι κ : Type*} {σ : Representation k G U}
    {τ : Representation k G (V ⧸ U)} {b : Module.Basis ι k U} {c : Module.Basis κ k (V ⧸ U)}
    {v : ι → ℤ} {w : κ → ℤ} (h : IsGraded (ρ.subrepresentation U hU) σ b v)
    (h' : IsGraded (ρ.quotient U hU) τ c w) {N : ℤ} (hN : ∀ i j, w j < v i + N) :
    ∃ π : Representation k G V, IsGraded ρ π (b.sumQuot c) (Sum.elim (fun i ↦ v i + N) w) := by
  let e : V ≃ₗ[k] U × (V ⧸ U) := (b.sumQuot c).equiv (b.prod c) (Equiv.refl _)
  let π : Representation k G V := (LinearEquiv.conjRingEquiv e.symm).toMonoidHom.comp (σ.prod τ)
  have hπ (g : G) (x : V) : π g x = e.symm ((σ.prod τ) g (e x)) := rfl
  have he (x : U × (V ⧸ U)) : (b.sumQuot c).repr (e.symm x) = (b.prod c).repr x := by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.symm_apply_apply]
    ext i
    simp [e, Module.Basis.equiv]
  have heb (j : ι ⊕ κ) : e (b.sumQuot c j) = b.prod c j :=
    (b.sumQuot c).equiv_apply j (b.prod c) (Equiv.refl _)
  have := h.1
  have := h'.1
  refine ⟨π, (Representation.Equiv.mk (ρ := π) (σ := σ.prod τ) e fun g ↦
    LinearMap.ext fun x ↦ by simp [hπ]).isSemisimpleRepresentation_iff.mpr inferInstance, ?_⟩
  have hρ (g : G) (i : ι ⊕ κ) (j : ι) : (b.sumQuot c).repr (ρ g (b.sumQuot c (Sum.inl j))) i =
      Sum.elim (b.repr (ρ.subrepresentation U hU g (b j))) 0 i := by
    rw [Module.Basis.sumQuot_inl]
    rcases i with i | i
    · exact Module.Basis.sumQuot_repr_inl_of_mem b c _ (hU g (b j).property) i
    · exact Module.Basis.sumQuot_repr_inr_of_mem b c _ (hU g (b j).property) i
  have hρ' (g : G) (i j : κ) : (b.sumQuot c).repr (ρ g (b.sumQuot c (Sum.inr j))) (Sum.inr i) =
      c.repr (ρ.quotient U hU g (c j)) i := by
    rw [Module.Basis.sumQuot_repr_inr, ← Module.Basis.sumQuot_inr b c j]
    rfl
  have hσ (g : G) (i j : ι ⊕ κ) : (b.sumQuot c).repr (π g (b.sumQuot c j)) i =
      (b.prod c).repr ((σ.prod τ) g (b.prod c j)) i := by rw [hπ, heb, he]
  rintro g (i | i) (j | j)
  · rw [hσ, hρ]
    simpa using h.2 g i j
  · have h1 := hN i j
    rw [hσ]
    exact ⟨fun h2 ↦ absurd h2 h1.not_gt, fun h2 ↦ absurd h2 h1.ne', fun _ ↦ by simp⟩
  · have h1 := hN j i
    rw [hσ, hρ]
    exact ⟨fun _ ↦ rfl, fun h2 ↦ absurd h2 h1.ne, fun _ ↦ by simp⟩
  · rw [hσ, hρ']
    simpa using h'.2 g i j

/-- Each finite-dimensional representation has a semisimple graded representation. -/
private theorem exists_isGraded (n : ℕ) : ∀ (V : Type u) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V), Module.finrank k V = n →
      ∃ (b : Module.Basis (Fin n) k V) (w : Fin n → ℤ) (σ : Representation k G V),
        IsGraded ρ σ b w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro V _ _ _ ρ hn
  by_cases hρ : ρ.IsSemisimpleRepresentation
  · exact ⟨Module.finBasisOfFinrankEq k V hn, 0, ρ, hρ, by simp⟩
  · obtain ⟨U, hU⟩ : ∃ U : Subrepresentation ρ, ¬ ∃ U', IsCompl U U' := by
      by_contra h
      push Not at h
      exact hρ ⟨h⟩
    have hbot : U.toSubmodule ≠ ⊥ := fun h ↦ hU ⟨⊤, by
      rw [show U = ⊥ from Subrepresentation.toSubmodule_injective h]
      exact isCompl_bot_top⟩
    have htop : U.toSubmodule ≠ ⊤ := fun h ↦ hU ⟨⊥, by
      rw [show U = ⊤ from Subrepresentation.toSubmodule_injective h]
      exact isCompl_top_bot⟩
    have hadd := U.toSubmodule.finrank_quotient_add_finrank
    have h1 : 0 < Module.finrank k U.toSubmodule := Submodule.one_le_finrank_iff.mpr hbot
    have h2 := Submodule.finrank_lt htop
    have hst (g : G) : U.toSubmodule ≤ U.toSubmodule.comap (ρ g) :=
      fun _ hx ↦ U.apply_mem_toSubmodule g hx
    obtain ⟨b, v, σ, hb⟩ := ih _ (hn ▸ h2) U.toSubmodule (ρ.subrepresentation _ hst) rfl
    obtain ⟨c, w, τ, hc⟩ := ih (Module.finrank k (V ⧸ U.toSubmodule)) (by omega) _
      (ρ.quotient _ hst) rfl
    obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ i j, w j < v i + N := by
      obtain ⟨N, hN⟩ := (Set.finite_range fun x : _ × _ ↦ w x.2 - v x.1).bddAbove
      exact ⟨N + 1, fun i j ↦ by have := hN ⟨(i, j), rfl⟩; simp only at this; omega⟩
    obtain ⟨π, hπ, hπ'⟩ := isGraded_sumQuot hst hb hc hN
    let f : Fin (Module.finrank k U.toSubmodule) ⊕ Fin (Module.finrank k (V ⧸ U.toSubmodule)) ≃
      Fin n := finSumFinEquiv.trans (finCongr (by omega))
    exact ⟨(b.sumQuot c).reindex f, Sum.elim (fun i ↦ v i + N) w ∘ f.symm, π, hπ,
      fun g i j ↦ by simpa using hπ' g (f.symm i) (f.symm j)⟩

end Basis

variable {k : Type u} {G : Type*} [Field k] [Group G] {n : ℕ}

/-- The invertible matrix whose columns are the vectors of a basis. -/
private noncomputable def basisMatrix (b : Module.Basis (Fin n) k (Fin n → k)) : GL (Fin n) k :=
  ⟨(Pi.basisFun k (Fin n)).toMatrix b, b.toMatrix (Pi.basisFun k (Fin n)),
    (Pi.basisFun k (Fin n)).toMatrix_mul_toMatrix_flip b,
    b.toMatrix_mul_toMatrix_flip (Pi.basisFun k (Fin n))⟩

/-- Conjugation by the matrix of a basis gives the matrix for this basis. -/
private theorem conj_basisMatrix_apply (b : Module.Basis (Fin n) k (Fin n → k)) (A : GL (Fin n) k)
    (i j : Fin n) :
    ((basisMatrix b)⁻¹ * A * basisMatrix b).val i j = b.repr (A.val.mulVec (b j)) i := by
  let e := Pi.basisFun k (Fin n)
  have h1 : A.val = LinearMap.toMatrix e e (Matrix.mulVecLin A.val) := by
    rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
  change (b.toMatrix e * A.val * e.toMatrix b) i j = _
  conv_lhs => rw [h1]
  rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, LinearMap.toMatrix_apply]
  rfl

/-- **The semisimplification is a limit.** For each homomorphism `ρ : G → GL_n(k)` there is a
cocharacter `λ` of `GL_n` such that `P(λ)` contains the image of `ρ` and the limit of `ρ` along `λ`
is a semisimple representation `σ`. -/
theorem exists_isSemisimpleRepresentation_limit (ρ : G →* GL (Fin n) k) :
    ∃ (l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k)
      (hl : ∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l) (σ : G →* GL (Fin n) k),
      (∀ g, limit k l ⟨(pointsMulEquiv n).symm (ρ g), hl g⟩ = (pointsMulEquiv n).symm (σ g)) ∧
        Representation.IsSemisimpleRepresentation ((Units.coeHom _).comp
          (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp σ) :
            Representation k G (Fin n → k)) := by
  let ρ' : Representation k G (Fin n → k) :=
    (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ)
  obtain ⟨b, w, τ, hτ, h⟩ := exists_isGraded n (Fin n → k) ρ' (by simp)
  let P := basisMatrix b
  let σ : G →* GL (Fin n) k :=
    Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp τ.asGroupHom
  have hτσ : (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp σ) = τ := by
    ext1 g
    have h1 : Matrix.GeneralLinearGroup.toLin (σ g) = τ.asGroupHom g :=
      MulEquiv.apply_symm_apply _ _
    exact congrArg Units.val h1
  have hρ (g : G) (i j : Fin n) : (P⁻¹ * ρ g * P).val i j = b.repr (ρ' g (b j)) i :=
    conj_basisMatrix_apply b _ i j
  have hσ (g : G) (i j : Fin n) : (P⁻¹ * σ g * P).val i j = b.repr (τ g (b j)) i := by
    rw [conj_basisMatrix_apply, ← hτσ]
    rfl
  have hid (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
      AlgHom.mapValue (H := coordinateHopfAlgebra k n) (Algebra.ofId k k) x = x := by
    ext
    simp
  have hmem (g : G) : (pointsMulEquiv n).symm (P⁻¹ * ρ g * P) ∈
      parabolic k (weightCocharacter (R := k) w) := by
    rw [Dynamic.mem_parabolic_weightCocharacter_iff, MulEquiv.apply_symm_apply]
    intro i j hij
    rw [hρ]
    exact (h g i j).1 hij
  have hl (g : G) : (pointsMulEquiv n).symm (ρ g) ∈
      parabolic k ((weightCocharacter (R := k) w).conjCocharacter ((pointsMulEquiv n).symm P)) := by
    rw [mem_parabolic_conjCocharacter_iff, hid, ← map_inv, ← map_mul, ← map_mul]
    exact hmem g
  refine ⟨_, hl, σ, fun g ↦ ?_, ?_⟩
  · have hlim : limit k (weightCocharacter (R := k) w) ⟨_, hmem g⟩ =
        (pointsMulEquiv n).symm (P⁻¹ * σ g * P) := by
      refine (pointsMulEquiv (R := k) (A := k) n).injective (Units.ext (Matrix.ext fun i j ↦ ?_))
      rw [Dynamic.pointsMulEquiv_limit_weightCocharacter_apply, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply, hσ, hρ]
      split_ifs with hij
      · exact ((h g i j).2.1 hij).symm
      · exact ((h g i j).2.2 hij).symm
    rw [limit_conjCocharacter]
    simp only [hid, ← map_inv, ← map_mul]
    rw [hlim, ← map_mul, ← map_mul]
    congr 1
    group
  · rw [hτσ]
    exact hτ

end GeneralLinear

end TauCeti
