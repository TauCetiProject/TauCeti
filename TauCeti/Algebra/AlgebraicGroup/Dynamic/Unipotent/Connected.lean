/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Stability
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import TauCeti.RingTheory.Idempotents.Connected.Polynomial

/-!
# Geometric connectedness of cocharacter-stable subgroups of dynamic unipotent subgroups

Let `λ : 𝔾ₘ → G` be a cocharacter of an affine group `G = Spec H` over a ring. A closed subgroup
`K ⊆ G` is stable under conjugation by `λ` when its Hopf ideal is stable under the coefficients of
universal conjugation (`TauCeti.HopfIdeal.IsCocharacterStable`, from `Dynamic.Stability`).

Every closed subgroup of the dynamic unipotent subgroup `U(λ)` that is stable under conjugation by
`λ` has geometrically connected fibres, without finiteness, smoothness or reducedness assumptions.
This is the contraction argument: the conjugation family `t ↦ λ(t) g λ(t)⁻¹` of a point `g` of
such a subgroup `K` extends over the origin, where its value is the identity, and it stays inside
`K` there too (`TauCeti.Cocharacter.extend_mem_quotientPointsSubgroup`). It therefore gives a
polynomial path from the identity to `g` inside `K`. For the universal point `g` this is a
contraction `A → A[X]` of the coordinate ring of `K` to the base ring. It is preserved by every base
change, and an idempotent polynomial is constant as soon as one of its values is zero or one, so the
base change of `K` to a ring with connected spectrum is connected.

The dynamic unipotent subgroup itself is `λ`-stable, so it has geometrically connected fibres. More
generally, if `λ` factors through the dynamic parabolic `P(μ)` of a second cocharacter `μ`, for
instance when `λ` and `μ` are cocharacters of a common torus, then `U(μ)` is `λ`-stable, and over a
field the intersection `U(λ) ∩ U(μ)` is geometrically connected. Classically, for a regular
cocharacter `λ` of a maximal torus `T` of a connected reductive group, `U(λ)` is the unipotent
radical `U⁺` of a Borel subgroup containing `T`, and for `n` in the normalizer of `T` the subgroups
`U⁺ ∩ n U⁺ n⁻¹` and `U⁺ ∩ n U⁻ n⁻¹` are the intersections `U(λ) ∩ U(μ)` for the cocharacters
`μ = n λ^{±1} n⁻¹` of `T`; these identifications are not proved here.

## Main declarations

* `TauCeti.Cocharacter.exists_polynomial_path_of_isCocharacterStable`: every point of a stable
  closed subgroup of `U(λ)` is joined to the identity by a polynomial path inside it.
* `TauCeti.Cocharacter.exists_algHom_polynomial_of_isCocharacterStable`: the same contraction on
  coordinate rings, an algebra homomorphism `A → A[X]` which is the identity at `X = 1` and the
  counit at `X = 0`.
* `TauCeti.Cocharacter.connectedSpace_tensorProduct_quotient_of_isCocharacterStable`: the base
  change of a stable closed subgroup of `U(λ)` to a ring with connected spectrum is connected.
* `BialgHom.connectedSpace_tensorProduct_quotient_unipotentDefiningHopfIdeal`: the special case of
  `U(λ)` itself.
* `TauCeti.Cocharacter.geometricallyConnectedCommHopfAlgProperty_quotient_of_isCocharacterStable`:
  over a field, a stable closed subgroup of `U(λ)` is geometrically connected.
* `geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal`:
  over a field, `U(λ)` is geometrically connected.
* `geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal_sup`: so is
  `U(λ) ∩ U(μ)` when `λ` factors through `P(μ)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 2 and 13.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u v w

noncomputable section

namespace TauCeti

namespace Cocharacter

section Ring

variable {R : Type u} {H : Type v} {A : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
variable {l : H →ₐc[R] LaurentPolynomial R}

/-- **Contraction to the identity.** Every point of a closed subgroup of the dynamic unipotent
subgroup `U(l)` that is stable under conjugation by `l` is joined to the identity by a polynomial
path inside that subgroup: the extended conjugation family `t ↦ l(t) g l(t)⁻¹`, which is `g` at
one and the identity at zero. -/
theorem exists_polynomial_path_of_isCocharacterStable {I : HopfIdeal R H}
    (hU : l.unipotentDefiningHopfIdeal ≤ I) (hI : I.IsCocharacterStable l)
    (g : WithConv (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) I →ₐ[R] A)) :
    ∃ F : WithConv (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) I →ₐ[R]
        Polynomial A),
      AlgHom.mapValue ((Polynomial.aeval (1 : A)).restrictScalars R) F = g ∧
      AlgHom.mapValue ((Polynomial.aeval (0 : A)).restrictScalars R) F = 1 := by
  let B := _root_.CommHopfAlgCat.of R H
  let p := CommHopfAlgCat.quotientPointsHom B I (CommAlgCat.of R A) g
  have hpI : p ∈ CommHopfAlgCat.quotientPointsSubgroup B I (CommAlgCat.of R A) :=
    CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup B I (CommAlgCat.of R A) g
  have hp : p ∈ unipotent A l := by
    rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact CommHopfAlgCat.quotientPointsSubgroup_le_of_le B hU _ hpI
  let q : parabolic A l := ⟨p, unipotent_le_parabolic hp⟩
  have hE : ∀ h ∈ I, (extend A l q).ofConv h = 0 :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp
      (extend_mem_quotientPointsSubgroup hI q hpI)
  refine ⟨CommHopfAlgCat.liftQuotientPoint B I (CommAlgCat.of R (Polynomial A)) _ hE, ?_, ?_⟩
  · apply CommHopfAlgCat.quotientPointsHom_injective B I (CommAlgCat.of R A)
    rw [← CommHopfAlgCat.mapValue_quotientPointsHom,
      CommHopfAlgCat.quotientPointsHom_liftQuotientPoint]
    simpa only [AlgHom.mapValue_apply] using toConv_aeval_one_comp_extend q
  · apply CommHopfAlgCat.quotientPointsHom_injective B I (CommAlgCat.of R A)
    rw [← CommHopfAlgCat.mapValue_quotientPointsHom,
      CommHopfAlgCat.quotientPointsHom_liftQuotientPoint, map_one]
    obtain ⟨_, hz⟩ := mem_unipotent_iff.mp hp
    simpa only [limit_apply, evalZeroPoint_apply, AlgHom.mapValue_apply] using hz

/-- **Contraction to the identity, on coordinate rings.** Let `A` be the coordinate ring of a closed
subgroup of the dynamic unipotent subgroup `U(l)` that is stable under conjugation by `l`. There is
an algebra homomorphism `A → A[X]` which is the identity at `X = 1` and the counit at `X = 0`. -/
theorem exists_algHom_polynomial_of_isCocharacterStable {I : HopfIdeal R H}
    (hU : l.unipotentDefiningHopfIdeal ≤ I) (hI : I.IsCocharacterStable l) :
    ∃ γ : H ⧸ I.toIdeal →ₐ[R] Polynomial (H ⧸ I.toIdeal), (∀ a, (γ a).eval 1 = a) ∧
      ∀ a, (γ a).coeff 0 = algebraMap R _ (Coalgebra.counit a) := by
  obtain ⟨F, hF₁, hF₀⟩ := exists_polynomial_path_of_isCocharacterStable hU hI
    (toConv (AlgHom.id R (H ⧸ I.toIdeal)))
  refine ⟨F.ofConv, fun a ↦ ?_, fun a ↦ ?_⟩
  · have := congr(($hF₁).ofConv a)
    rw [AlgHom.mapValue_apply] at this
    simpa [← Polynomial.coe_aeval_eq_eval] using this
  · have := congr(($hF₀).ofConv a)
    rw [AlgHom.mapValue_apply] at this
    simpa [Polynomial.coeff_zero_eq_aeval_zero] using this

/-- **Connectedness of a cocharacter-stable closed subgroup of `U(l)`.** Let `V` be a closed
subgroup of the dynamic unipotent subgroup `U(l)` of an affine group over a ring `R`, stable under
conjugation by `l`. The base change of `V` to every `R`-algebra `A` with connected spectrum is
connected. -/
theorem connectedSpace_tensorProduct_quotient_of_isCocharacterStable
    [ConnectedSpace (PrimeSpectrum A)] {I : HopfIdeal R H}
    (hU : l.unipotentDefiningHopfIdeal ≤ I) (hI : I.IsCocharacterStable l) :
    ConnectedSpace (PrimeSpectrum (A ⊗[R] (H ⧸ I.toIdeal))) := by
  obtain ⟨γ, hγ₁, hγ₀⟩ := exists_algHom_polynomial_of_isCocharacterStable hU hI
  let B := A ⊗[R] (H ⧸ I.toIdeal)
  let i : H ⧸ I.toIdeal →ₐ[R] B := Algebra.TensorProduct.includeRight
  -- The base changes to `A` of the contraction `γ` and of the counit.
  let a : B →ₐ[A] Polynomial B := AlgHom.liftEquiv R A _ _ ((Polynomial.mapAlgHom i).comp γ)
  let π : B →ₐ[A] A :=
    AlgHom.liftEquiv R A _ _ ((Algebra.ofId R A).comp (Bialgebra.counitAlgHom R _))
  have h₁ : ((Polynomial.aeval (1 : B)).restrictScalars A).comp a = AlgHom.id A B := by
    ext x
    simp [a, i, B, hγ₁]
  have h₀ : ((Polynomial.aeval (0 : B)).restrictScalars A).comp a = (Algebra.ofId A B).comp π := by
    ext x
    simp [a, π, i, B, ← Polynomial.coeff_zero_eq_eval_zero, hγ₀,
      Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact a.toRingHom.connectedSpace_primeSpectrum_of_polynomial_contraction π.toRingHom
    (algebraMap A B) (fun x ↦ by simpa [Polynomial.aeval_def] using congr($h₁ x))
    (fun x ↦ by simpa [Polynomial.aeval_def] using congr($h₀ x))

/-- The base change of the dynamic unipotent subgroup `U(l)` of an affine group over a ring `R` to
an `R`-algebra with connected spectrum is connected. In particular the fibres of `U(l)` are
geometrically connected. -/
instance _root_.BialgHom.connectedSpace_tensorProduct_quotient_unipotentDefiningHopfIdeal
    [ConnectedSpace (PrimeSpectrum A)] (l : H →ₐc[R] LaurentPolynomial R) :
    ConnectedSpace (PrimeSpectrum (A ⊗[R] (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal))) :=
  connectedSpace_tensorProduct_quotient_of_isCocharacterStable le_rfl
    HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal

end Ring

section Field

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
variable {l : H →ₐc[k] LaurentPolynomial k}

/-- **A cocharacter-stable closed subgroup of `U(l)` is geometrically connected.** Over a field,
every closed subgroup of the dynamic unipotent subgroup that is stable under conjugation by `l` is
geometrically connected, without finiteness, smoothness or reducedness assumptions. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_of_isCocharacterStable
    {I : HopfIdeal k H} (hU : l.unipotentDefiningHopfIdeal ≤ I) (hI : I.IsCocharacterStable l) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) I) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro K _ _
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm k (H ⧸ I.toIdeal) K).toRingEquiv).connectedSpace_iff.mpr
      (connectedSpace_tensorProduct_quotient_of_isCocharacterStable hU hI)

/-- The dynamic unipotent subgroup of an affine group over a field is geometrically connected,
without finiteness, smoothness or reducedness assumptions. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal
    (l : H →ₐc[k] LaurentPolynomial k) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) l.unipotentDefiningHopfIdeal) :=
  geometricallyConnectedCommHopfAlgProperty_quotient_of_isCocharacterStable le_rfl
    HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal

/-- **`U(l) ∩ U(m)` is geometrically connected when `l` factors through `P(m)`**, for instance
when `l` and `m` are cocharacters of a common torus. The intersection is a closed subgroup of
`U(l)` stable under conjugation by `l`. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal_sup
    {m : H →ₐc[k] LaurentPolynomial k}
    (hlm : (parabolicDefiningHopfIdeal m).toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (l.unipotentDefiningHopfIdeal ⊔ m.unipotentDefiningHopfIdeal)) :=
  geometricallyConnectedCommHopfAlgProperty_quotient_of_isCocharacterStable le_sup_left
    (HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal.sup
      (HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal_of_le_ker hlm))

end Field

end Cocharacter

end TauCeti

end
