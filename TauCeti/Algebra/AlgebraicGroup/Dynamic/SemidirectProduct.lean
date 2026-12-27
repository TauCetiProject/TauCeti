/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import TauCeti.Algebra.Polynomial.Idempotent
import TauCeti.Algebra.Polynomial.Laurent.Idempotent

/-!
# Dynamic parabolic subgroups of a semidirect product with a finite group

Let a finite group `Q` act on an affine group `G = Spec H` over `R`, and let `J = G ⋊ Q_R`. A
cocharacter `λ` of `G` is also a cocharacter of `J`, and `J` has no other cocharacters. For a point
`(g, q)` of `J`,

`λ(t) (g, q) λ(t)⁻¹ = (λ(t) g (q • λ(t))⁻¹, q)`.

So `(g, q)` is in the dynamic parabolic subgroup `P(λ)` of `J` exactly when the twisted conjugates
`λ(t) g (q • λ(t))⁻¹` have a limit in `G` as `t → 0`. In that case the limit of `(g, q)` in `J` has
this limit as its first component, and `q` as its second. The dynamic unipotent subgroup of `J` is
the one of `G`.

If `Q` fixes `λ`, then `P(λ)` in `J` consists of the pairs `(g, q)` with `g` in the parabolic
subgroup `P(λ)` of `G`. In general, `P(λ)` in `J` may project to a proper subgroup of `Q`.

## Main results

* `TauCeti.ConstantGroup.cocharacter_comp_coordinateInl_bijective`: the cocharacters of `J`.
* `TauCeti.ConstantGroup.conjugate_semidirectPoint`: the formula for the conjugate.
* `TauCeti.ConstantGroup.semidirectPoint_mem_parabolic_iff`: membership in `P(λ)`.
* `TauCeti.ConstantGroup.limit_semidirectPoint`: the limit of a point.
* `TauCeti.ConstantGroup.semidirectPoint_mem_parabolic_iff_of_comp_eq` and
  `TauCeti.ConstantGroup.limit_semidirectPoint_of_comp_eq`: membership in `P(λ)` and the limit, for
  a point `(g, q)` such that `q` fixes `λ`.
* `TauCeti.ConstantGroup.unipotent_comp_coordinateInl`: the unipotent subgroup.

## References

* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §6.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory WithConv BialgHom TauCeti.Cocharacter TauCeti.CommHopfAlgCat

namespace TauCeti.ConstantGroup

universe u

variable {R : Type u} [CommRing R] {Q : Type u} [Finite Q] [Group Q]
variable {H : _root_.CommHopfAlgCat.{u} R} (ρ : Q →* Aut H)
variable {A : Type u} [CommRing A] [Algebra R A] (l : H →ₐc[R] LaurentPolynomial R)

/-- **The cocharacters of the semidirect product** with a finite constant group are the cocharacters
of the normal factor. -/
theorem cocharacter_comp_coordinateInl_bijective :
    Function.Bijective fun l : H →ₐc[R] LaurentPolynomial R ↦
      l.comp (action ρ).coordinateInl.hom :=
  comp_coordinateInl_bijective ρ fun e he h ↦
    LaurentPolynomial.eq_zero_of_isIdempotentElem_of_laurentEval_eq_zero he (u := 1) <| by
      rwa [← MultiplicativeGroup.counitAlgHom_eq_laurentEval_one, Bialgebra.counitAlgHom_apply]

/-- **Conjugation of a point `(g, q)` of the semidirect product by a cocharacter `λ` of the normal
factor.** The conjugate is `(λ(T) g (q • λ(T))⁻¹, q)`. -/
theorem conjugate_semidirectPoint (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q) :
    conjugate A (l.comp (action ρ).coordinateInl.hom) (semidirectPoint ρ A x) =
      semidirectPoint ρ (LaurentPolynomial A)
        ⟨genericPoint A l * constPoint A x.left *
          (pointsAction ρ (LaurentPolynomial A) x.right (genericPoint A l))⁻¹, x.right⟩ := by
  have h : constPoint A (semidirectPoint ρ A x) =
      semidirectPoint ρ (LaurentPolynomial A) ⟨constPoint A x.left, x.right⟩ := by
    simpa only [AlgHom.mapValue_apply, constPoint_apply] using
      mapValue_semidirectPoint ρ (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) x
  rw [conjugate_apply, ← mapDomain_genericPoint, ← semidirectPoint_inl, h, ← map_inv, ← map_mul,
    ← map_mul]
  congr 1
  ext1 <;> simp [-SemidirectProduct.mk_eq_inl_mul_inr, mul_assoc]

variable {ρ l}

/-- A point `(g, q)` of the semidirect product is in the dynamic parabolic subgroup of a cocharacter
`λ` of the normal factor exactly when `λ(t) g (q • λ(t))⁻¹` extends over `t = 0`. -/
theorem semidirectPoint_mem_parabolic_iff {x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q} :
    semidirectPoint ρ A x ∈ parabolic A (l.comp (action ρ).coordinateInl.hom) ↔
      ∃ F : WithConv (H →ₐ[R] Polynomial A), ofPolyPoint A F =
        genericPoint A l * constPoint A x.left *
          (pointsAction ρ (LaurentPolynomial A) x.right (genericPoint A l))⁻¹ := by
  rw [mem_parabolic_iff, conjugate_semidirectPoint]
  refine ⟨fun ⟨F', hF'⟩ ↦ ?_, fun ⟨F, hF⟩ ↦ ⟨semidirectPoint ρ _ ⟨F, x.right⟩, ?_⟩⟩
  · rw [ofPolyPoint_def] at hF'
    obtain ⟨F, -, hF⟩ := exists_eq_semidirectPoint_of_mapValue_eq ρ
      (Polynomial.toLaurent_injective (R := A)) hF'
    exact ⟨F, by rw [ofPolyPoint_def, hF]⟩
  · rw [← hF, ofPolyPoint_def, mapValue_semidirectPoint, ofPolyPoint_def]

/-- If `λ(t) g (q • λ(t))⁻¹` extends over `t = 0`, then its value there is the first component of
the limit of the point `(g, q)` of the semidirect product. The second component is `q`. -/
theorem limit_semidirectPoint {x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q}
    {F : WithConv (H →ₐ[R] Polynomial A)}
    (hF : ofPolyPoint A F = genericPoint A l * constPoint A x.left *
      (pointsAction ρ (LaurentPolynomial A) x.right (genericPoint A l))⁻¹) :
    limit A (l.comp (action ρ).coordinateInl.hom)
        ⟨semidirectPoint ρ A x, semidirectPoint_mem_parabolic_iff.mpr ⟨F, hF⟩⟩ =
      semidirectPoint ρ A ⟨evalZeroPoint A F, x.right⟩ := by
  have h : extend A (l.comp (action ρ).coordinateInl.hom)
      ⟨semidirectPoint ρ A x, semidirectPoint_mem_parabolic_iff.mpr ⟨F, hF⟩⟩ =
        semidirectPoint ρ (Polynomial A) ⟨F, x.right⟩ := by
    apply extend_unique
    rw [conjugate_semidirectPoint, ← hF, ofPolyPoint_def, mapValue_semidirectPoint,
      ofPolyPoint_def]
  rw [limit_apply, h, evalZeroPoint_def, mapValue_semidirectPoint, evalZeroPoint_def]

/-- If `q` fixes the cocharacter `λ` of the normal factor, then a point `(g, q)` of the semidirect
product is in the dynamic parabolic subgroup of `λ` exactly when `g` is in the dynamic parabolic
subgroup of `λ` in the normal factor. -/
theorem semidirectPoint_mem_parabolic_iff_of_comp_eq
    {x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q}
    (hl : l.comp ((ρ x.right)⁻¹).asIso.hom.hom = l) :
    semidirectPoint ρ A x ∈ parabolic A (l.comp (action ρ).coordinateInl.hom) ↔
      x.left ∈ parabolic A l := by
  rw [semidirectPoint_mem_parabolic_iff, pointsAction_apply, mapDomain_genericPoint, hl,
    ← conjugate_apply, mem_parabolic_iff]

/-- If `q` fixes the cocharacter `λ` of the normal factor, then the limit of a point `(g, q)` of the
semidirect product has the limit of `g` as its first component. The second component is `q`. -/
theorem limit_semidirectPoint_of_comp_eq {x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q}
    (hl : l.comp ((ρ x.right)⁻¹).asIso.hom.hom = l) (hx : x.left ∈ parabolic A l) :
    limit A (l.comp (action ρ).coordinateInl.hom)
        ⟨semidirectPoint ρ A x, (semidirectPoint_mem_parabolic_iff_of_comp_eq hl).mpr hx⟩ =
      semidirectPoint ρ A ⟨limit A l ⟨x.left, hx⟩, x.right⟩ := by
  rw [limit_apply (l := l)]
  apply limit_semidirectPoint
  rw [ofPolyPoint_extend, conjugate_apply, pointsAction_apply, mapDomain_genericPoint, hl]

/-- **The dynamic unipotent subgroup of the semidirect product** for a cocharacter of the normal
factor is the dynamic unipotent subgroup of the normal factor. -/
theorem unipotent_comp_coordinateInl :
    unipotent A (l.comp (action ρ).coordinateInl.hom) =
      (unipotent A l).map (BialgHom.mapDomain (action ρ).coordinateInl.hom) := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.map_le_iff_le_comap.mpr fun u hu ↦
    mapDomain_mem_unipotent _ l hu)
  obtain ⟨hgP, hg1⟩ := mem_unipotent_iff.mp hg
  let F := extend A (l.comp (action ρ).coordinateInl.hom) ⟨g, hgP⟩
  -- An idempotent that is zero on the normal factor is zero at the limit `1` of `g`, so its image
  -- under the extension `F` is an idempotent polynomial with constant term zero.
  have hF : ∀ e, IsIdempotentElem e → (action ρ).coordinateInl.hom e = 0 → F.ofConv e = 0 := by
    intro e he h0
    refine Polynomial.eq_zero_of_isIdempotentElem_of_eval_eq_zero (he.map F.ofConv) (r := 0) ?_
    have h1 : (evalZeroPoint A F).ofConv e = algebraMap R A (Coalgebra.counit e) := by
      rw [← limit_apply, hg1]
      exact AlgHom.convOne_apply e
    rw [← CoalgHomClass.counit_comp_apply (action ρ).coordinateInl.hom, h0, map_zero, map_zero,
      evalZeroPoint_apply] at h1
    simpa using h1
  obtain ⟨u, rfl⟩ := exists_mapDomain_coordinateInl_eq ρ (p := g) fun e he h0 ↦ by
    have h1 := congrArg (fun p ↦ p.ofConv e) (toConv_aeval_one_comp_extend ⟨g, hgP⟩)
    rw [← h1]
    simpa using congrArg (Polynomial.eval 1) (hF e he h0)
  exact Subgroup.mem_map_of_mem _
    ((mem_unipotent_iff_of_surjective _ (action ρ).coordinateInl_surjective l u).mpr hg)

end TauCeti.ConstantGroup
