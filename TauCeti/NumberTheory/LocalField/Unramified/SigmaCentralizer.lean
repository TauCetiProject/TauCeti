/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Decent
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# The algebraic `σ`-centralizer of a decent point over `Breve E`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius, `E_r ⊆ Breve E` the unramified extension of `E` of degree `r`, and `ϖ`
a unit of `E` whose valuation is not `1`, for instance a uniformizer. Let `G = Spec H` be an affine
group over `E` and let `b ∈ G(Breve E)` be decent of period `r` for `ϖ`. Then `b` is the image of a
decent point `b₀` of `G(E_r)`, and the functor

`J_b : A ↦ {g ∈ G(A ⊗[E] Breve E) | b σ(g) = g b}`

of `E`-algebras `A` is represented by an affine group over `E`, the `σ`-centralizer of `b₀`. It is
of finite type if `G` is.

## Main definitions and results

* `TauCeti.MaxUnramifiedCompletion.exists_isDecentPoint_mapValue_eq`: decent points of period `r`
  come from `E_r`, together with their cocharacter.
* `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizer`: the affine group `J_b`.
* `TauCeti.MaxUnramifiedCompletion.frobeniusCentralizerPointsMulEquiv`: it represents the functor
  above.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* M. Rapoport, Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Mathematics Studies 141
  (1996), 1.12–1.16.
-/

public section

open CategoryTheory IntermediateField ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u v w

/-- The unramified extension `E_r` of `E` of degree `r`. -/
local notation "unr[" E ", " r "]" => unramifiedExtension E (AlgebraicClosure E) r

/-- Let `ϖ` be a unit of `E` whose valuation is not `1`. A power of the Frobenius of `Breve E` has
no eigenvector whose eigenvalue is a nonzero power of `ϖ`. -/
theorem eq_zero_of_frobenius_pow_eq_zpow_mul {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {ϖ : Eˣ} (hϖ : valuation E ϖ ≠ 1) (r : ℕ)
    (n : ℤ) (hn : n ≠ 0) (c : Breve E) (hc : (frobenius E ^ r) c =
      ((Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ ^ n : (Breve E)ˣ) : Breve E) * c) :
    c = 0 := by
  refine Valuation.eq_zero_of_map_eq_zpow_mul (v := valuation (Breve E))
    (σ := ⇑(frobenius E ^ r)) (fun x ↦ ?_) ?_ hn hc
  · rw [AlgEquiv.coe_pow]
    exact Function.Semiconj.iterate_right (f := valuation (Breve E)) (ga := frobenius E)
      (gb := id) frobenius_valuation_eq r x |>.trans (congrFun (Function.iterate_id r) _)
  · rw [Units.coe_map, MonoidHom.coe_ofClass, ← ValuativeExtension.mapValueGroupWithZero_valuation,
      ← map_one (ValuativeExtension.mapValueGroupWithZero E (Breve E)),
      ValuativeExtension.mapValueGroupWithZero_strictMono.injective.ne_iff]
    exact hϖ

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] {r : ℕ} {ϖ : Eˣ}

variable [ValuativeRel unr[E, r]] [TopologicalSpace unr[E, r]]
  [IsNonarchimedeanLocalField unr[E, r]] [ValuativeExtension E unr[E, r]]

attribute [local instance] isUnramified_unramifiedExtension

/-- A decent point of `G(Breve E)` of period `r` is the image of a decent point of `G(E_r)` of
period `r`. -/
theorem exists_isDecentPoint_mapValue_eq {b : WithConv (H →ₐ[E] Breve E)}
    {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
    (h : IsDecentPoint (frobenius E) (Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ) b r l)
    (hϖ : valuation E ϖ ≠ 1) :
    ∃ (b₀ : WithConv (H →ₐ[E] unr[E, r]))
      (l₀ : unr[E, r] ⊗[E] H →ₐc[unr[E, r]] LaurentPolynomial unr[E, r]),
      AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀ = b ∧
        IsDecentPoint (frobeniusAlgEquiv (K := E))
          (Units.map (algebraMap E unr[E, r] : E →* unr[E, r]) ϖ) b₀ r l₀ :=
  h.exists_isDecentPoint_mapValue_eq (ι := unramifiedExtensionEmbedding E r) (by simp)
    (eq_zero_of_frobenius_pow_eq_zpow_mul hϖ r) (unramifiedExtensionEmbedding E r).injective
    (fixedPoints_frobenius_pow_eq_range E h.pos.ne') frobenius_unramifiedExtensionEmbedding
    (by ext; simp)

/-- The Frobenius of `Breve E` extends the Frobenius of `E_r`, as an equality of maps of
`E`-algebras. -/
private theorem unramifiedExtensionEmbedding_comp_frobeniusAlgEquiv :
    (unramifiedExtensionEmbedding E r).comp
        ((frobeniusAlgEquiv (K := E) (L := unr[E, r]) : _ ≃ₐ[E] _) : _ →ₐ[E] _) =
      (frobenius E : Breve E →ₐ[E] Breve E).comp (unramifiedExtensionEmbedding E r) :=
  AlgHom.ext fun x ↦ (frobenius_unramifiedExtensionEmbedding x).symm

/-- **The algebraic `σ`-centralizer.** The affine group over `E` attached to a point `b₀` of
`G(E_r)`, whose points over an `E`-algebra `A` are the `g ∈ G(A ⊗[E] E_r)` with `b₀ σ(g) = g b₀`,
for the Frobenius `σ` of `E_r`. If the image of `b₀` in `G(Breve E)` is decent of period `r`, then
this is the algebraic `σ`-centralizer of the image (`frobeniusCentralizerPointsMulEquiv`). -/
@[expose] noncomputable def frobeniusCentralizer (b₀ : WithConv (H →ₐ[E] unr[E, r])) :
    _root_.CommHopfAlgCat.{u} E :=
  CommHopfAlgCat.sigmaCentralizer
    ((frobeniusAlgEquiv (K := E) (L := unr[E, r]) : _ ≃ₐ[E] _) : _ →ₐ[E] _) b₀

variable {b₀ : WithConv (H →ₐ[E] unr[E, r])}

/-- The `σ`-centralizer is of finite type if `G` is. -/
instance finiteType_frobeniusCentralizer [Algebra.FiniteType E H] :
    Algebra.FiniteType E (frobeniusCentralizer b₀) :=
  CommHopfAlgCat.finiteType_sigmaCentralizer _ b₀

section Points

variable {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
  (h : IsDecentPoint (frobenius E) (Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ)
    (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) r l) (hϖ : valuation E ϖ ≠ 1)

/-- **The `σ`-centralizer of a decent point of `G(Breve E)` is representable.** Let the image `b` of
`b₀` in `G(Breve E)` be decent of period `r`. The affine group `frobeniusCentralizer b₀` over `E`
represents the functor that sends an `E`-algebra `A` to the group of all `g ∈ G(A ⊗[E] Breve E)`
with `b σ(g) = g b`. -/
noncomputable def frobeniusCentralizerPointsMulEquiv (A : Type w) [CommRing A] [Algebra E A] :
    WithConv (frobeniusCentralizer b₀ →ₐ[E] A) ≃*
      ↥(fixedSubgroup ((frobenius E : Breve E →ₐ[E] Breve E).innerTwist A
        (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀))) :=
  h.sigmaCentralizerPointsMulEquiv (eq_zero_of_frobenius_pow_eq_zpow_mul hϖ r)
    (unramifiedExtensionEmbedding E r).injective (fixedPoints_frobenius_pow_eq_range E h.pos.ne')
    unramifiedExtensionEmbedding_comp_frobeniusAlgEquiv A

/-- The point of `G(A ⊗[E] Breve E)` that corresponds to a point `x` of `frobeniusCentralizer b₀` is
the image of the point of `G(A ⊗[E] E_r)` that corresponds to `x`. -/
theorem coe_frobeniusCentralizerPointsMulEquiv {A : Type w} [CommRing A] [Algebra E A]
    (x : WithConv (frobeniusCentralizer b₀ →ₐ[E] A)) :
    (frobeniusCentralizerPointsMulEquiv h hϖ A x : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      AlgHom.mapValue (Algebra.TensorProduct.map (.id E A) (unramifiedExtensionEmbedding E r))
        (CommHopfAlgCat.sigmaCentralizerPointsMulEquiv _ b₀ A x) :=
  h.coe_sigmaCentralizerPointsMulEquiv _ _ _ _ x

/-- The identification `frobeniusCentralizerPointsMulEquiv` is natural in the `E`-algebra `A`. -/
theorem mapValue_frobeniusCentralizerPointsMulEquiv {A : Type v} {B : Type w} [CommRing A]
    [Algebra E A] [CommRing B] [Algebra E B] (φ : A →ₐ[E] B)
    (x : WithConv (frobeniusCentralizer b₀ →ₐ[E] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.map φ (.id E (Breve E)))
        (frobeniusCentralizerPointsMulEquiv h hϖ A x : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      frobeniusCentralizerPointsMulEquiv h hϖ B (AlgHom.mapValue φ x) :=
  h.mapValue_sigmaCentralizerPointsMulEquiv _ _ _ _ φ x

end Points

end TauCeti.MaxUnramifiedCompletion
