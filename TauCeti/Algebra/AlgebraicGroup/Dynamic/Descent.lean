/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.GaloisPoints
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Descent
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# Descent of dynamic subgroups to the base field

Let `G` be a smooth connected affine group of finite type over a field `k`, of any characteristic,
and let `P` be a closed subgroup of `G`. This file proves that `P` is the dynamic subgroup `P(λ)` of
a cocharacter `λ` over `k` as soon as it is one over an extension of `k`, provided that the
cocharacter over the extension factors through a group of multiplicative type over `k`. This is
the case if `P` contains a torus over `k` which is a maximal torus of `G` over an algebraic closure:
a cocharacter `μ` with `P(μ) = P` can be conjugated into this torus by a point of `P`, and this does
not change `P(μ)`.

The proof is an averaging argument. Let `T` be a group of multiplicative type over `k` with a
homomorphism `T → G`, and let `L` be a finite Galois extension of `k` over which `T` splits. All
cocharacters of `T` over larger fields are defined over `L`, so let `μ` be a cocharacter of `T_L`
with `P(μ) = P_L`. Since `P` is defined over `k`, every conjugate `σ μ`
also has the dynamic subgroup `P_L`. In terms of the weights of `T_L` on the Lie algebra of `G`, the
subgroup `P(μ)` is determined by the set of nontrivial weights `χ` with `⟨χ, μ⟩ ≥ 0`. So for each
nontrivial weight `χ` the integers `⟨χ, σ μ⟩` are either all nonnegative or all negative, and the
sum `λ` of the conjugates of `μ` has the same set of weights with `⟨χ, λ⟩ ≥ 0`, that is,
`P(λ) = P_L`. Now `λ` is fixed by the Galois group, hence it is defined over `k`. If the centralizer
`Z(μ)` is also defined over `k`, the same argument gives `Z(λ) = Z(μ)`. No root system is used, and
`G` need not be reductive.

## Main results

* `TauCeti.multiplicativeTypeCommHopfAlgProperty.exists_parabolicDefiningHopfIdeal_comp_eq`: the
  descent from any extension field for a cocharacter of a group of multiplicative type.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_parabolic_le_ker_conjCocharacter`: over an
  algebraically closed field, a cocharacter `λ` can be conjugated into every maximal torus of `G`
  contained in `P(λ)` by a point of `P(λ)`.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_parabolicDefiningHopfIdeal_eq`: the descent from the
  algebraic closure for a closed subgroup which contains a maximal torus.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1 and Proposition 2.2.9.
* B. Conrad, *Reductive group schemes*, §5.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 12, 13 and 17.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.MultiplicativeType TensorProduct

namespace BialgHom

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k} {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The descent from a finite Galois extension `L` over which the group `Spec A` splits. See
`TauCeti.multiplicativeTypeCommHopfAlgProperty.exists_parabolicDefiningHopfIdeal_comp_eq`. -/
private theorem exists_parabolicDefiningHopfIdeal_comp_eq_aux
    [FiniteDimensional k L] [IsGalois k L] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (hA : SplitsOver k L A) (π : H →ₐc[k] A) (l : L ⊗[k] A →ₐc[L] LaurentPolynomial L)
    {I : HopfIdeal k H}
    (hI : CommHopfAlgCat.baseChangeHopfIdeal (K := L) I =
      parabolicDefiningHopfIdeal (l.comp (_root_.Bialgebra.TensorProduct.map (.id L L) π))) :
    ∃ l₀ : A →ₐc[k] LaurentPolynomial k, parabolicDefiningHopfIdeal (l₀.comp π) = I ∧
      ∀ M : HopfIdeal k H, CommHopfAlgCat.baseChangeHopfIdeal (K := L) M =
          leviDefiningHopfIdeal (l.comp (_root_.Bialgebra.TensorProduct.map (.id L L) π)) →
        leviDefiningHopfIdeal (l₀.comp π) = M := by
  have : ConnectedSpace (PrimeSpectrum (L ⊗[k] H)) :=
    (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k H.obj).baseChange k L H.obj
      |>.connectedSpace
  let ε : L ⊗[k] A →ₐc[L] MonoidAlgebra L (CharacterGroup k L A) :=
    (GroupLike.evaluationBialgEquiv L (L ⊗[k] A) hA).symm.toBialgHom
  let πL := _root_.Bialgebra.TensorProduct.map (.id L L) π
  let ψ (l : L ⊗[k] A →ₐc[L] LaurentPolynomial L) : CharacterGroup k L A →* Multiplicative ℤ :=
    MonoidHom.intDualMulEquiv.symm (.ofAdd (cocharacterOfBialgHom L l))
  -- Every cocharacter `l` of `Spec A` over `L` is that of a homomorphism `ψ l : X → ℤ`.
  have hψ (l) : ε.cocharacter (ψ l) = l :=
    cocharacterOfBialgHom_injective hA (by simp [ε, ψ])
  -- The sum of the conjugates of `l` is fixed by the Galois group, so it descends to `k`.
  obtain ⟨l₀, hl₀⟩ := (forall_cocharacterAut_eq_self_iff_exists (algebraMap k L).injective hA
    (∑ σ : L ≃ₐ[k] L, cocharacterOfBialgHom L (l.scalarConjCocharacter σ))).mp fun τ ↦ by
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
      rw [← cocharacterOfBialgHom_scalarConjCocharacter, ← scalarConjCocharacter_mul,
        Equiv.coe_mulLeft]
  -- The images in `G_L` of the conjugates of `l` all have the dynamic parabolic subgroup `I`.
  have hc (σ : L ≃ₐ[k] L) : (ε.comp πL).cocharacter (ψ (l.scalarConjCocharacter σ)) =
      (l.comp πL).scalarConjCocharacter σ := by
    rw [← cocharacter_comp, hψ, scalarConjCocharacter_comp]
    exact congrArg _ (scalarConj_baseChange σ π).symm
  have hP (σ : L ≃ₐ[k] L) : parabolicDefiningHopfIdeal
      ((ε.comp πL).cocharacter (ψ (l.scalarConjCocharacter σ))) =
        CommHopfAlgCat.baseChangeHopfIdeal (K := L) I := by
    rw [hc, ← mapBaseChangeHopfIdeal_parabolicDefiningHopfIdeal, ← hI]
    exact CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal σ I
  have hl : (l₀.comp π).baseChangeCocharacter L = (ε.comp πL).cocharacter
      (∏ σ : L ≃ₐ[k] L, ψ (l.scalarConjCocharacter σ)) := by
    rw [baseChangeCocharacter_comp, ← cocharacter_comp]
    refine congrArg (BialgHom.comp · πL) (cocharacterOfBialgHom_injective hA ?_)
    simp only [hl₀, ε, cocharacterOfBialgHom_cocharacter, map_prod, toAdd_prod]
    simp [ψ]
  refine ⟨l₀, ?_, fun M hM ↦ ?_⟩
  · refine CommHopfAlgCat.baseChangeHopfIdeal_injective (K := L) ?_
    refine (baseChangeHopfIdeal_parabolicDefiningHopfIdeal (S := L) (l₀.comp π)).trans ?_
    rw [hl]
    exact parabolicDefiningHopfIdeal_cocharacter_prod_eq
      (H := FiniteTypeCommHopfAlgCat.baseChange (K := L) H) Finset.univ_nonempty fun σ _ ↦ hP σ
  · refine CommHopfAlgCat.baseChangeHopfIdeal_injective (K := L) ?_
    refine (baseChangeHopfIdeal_leviDefiningHopfIdeal (S := L) (l₀.comp π)).trans ?_
    rw [hl]
    refine leviDefiningHopfIdeal_cocharacter_prod_eq
      (H := FiniteTypeCommHopfAlgCat.baseChange (K := L) H) Finset.univ_nonempty
      (fun σ _ ↦ hP σ) fun σ _ ↦ ?_
    rw [hc, ← mapBaseChangeHopfIdeal_leviDefiningHopfIdeal, ← hM]
    exact CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal σ M

section Tower

variable {K : Type u} [Field K] [Algebra k K] [Algebra L K] [IsScalarTower k L K]

/-- The base change to `K` of a cocharacter over `L` of `Spec A`, composed with the base change of
`π`, in the two possible orders. -/
private theorem comp_map_comp_baseChangeTowerIso (π : H →ₐc[k] A)
    (l : L ⊗[k] A →ₐc[L] LaurentPolynomial L) :
    ((((l.baseChangeCocharacter K).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L A K).symm.toBialgHom).comp
        (_root_.Bialgebra.TensorProduct.map (.id K K) π)).comp
          (CommHopfAlgCat.baseChangeTowerIso (E := L) k K H.obj).hom.hom) =
      (l.comp (_root_.Bialgebra.TensorProduct.map (.id L L) π)).baseChangeCocharacter K := by
  rw [CommHopfAlgCat.hom_baseChangeTowerIso_hom]
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring
    (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_)))
  simp

/-- A closed subgroup of `G` over `k` becomes the dynamic parabolic subgroup of the image of `l`
over `L` if and only if it becomes that of the base change of `l` over `K`. -/
private theorem baseChangeHopfIdeal_eq_parabolicDefiningHopfIdeal_iff (π : H →ₐc[k] A)
    (l : L ⊗[k] A →ₐc[L] LaurentPolynomial L) (I : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) I =
        parabolicDefiningHopfIdeal (((l.baseChangeCocharacter K).comp
          (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L A K).symm.toBialgHom).comp
            (_root_.Bialgebra.TensorProduct.map (.id K K) π)) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := L) I =
        parabolicDefiningHopfIdeal (l.comp (_root_.Bialgebra.TensorProduct.map (.id L L) π)) := by
  have he := ConcreteCategory.bijective_of_isIso
    (CommHopfAlgCat.baseChangeTowerIso (E := L) k K H.obj).hom
  rw [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff _ he.2,
    ← CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal,
    comapOfSurjective_parabolicDefiningHopfIdeal_of_injective _ _ he.1,
    comp_map_comp_baseChangeTowerIso, ← baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
  exact CommHopfAlgCat.baseChangeHopfIdeal_injective.eq_iff

/-- A closed subgroup of `G` over `k` becomes the centralizer of the image of `l` over `L` if
and only if it becomes that of the base change of `l` over `K`. -/
private theorem baseChangeHopfIdeal_eq_leviDefiningHopfIdeal_iff (π : H →ₐc[k] A)
    (l : L ⊗[k] A →ₐc[L] LaurentPolynomial L) (I : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) I =
        leviDefiningHopfIdeal (((l.baseChangeCocharacter K).comp
          (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L A K).symm.toBialgHom).comp
            (_root_.Bialgebra.TensorProduct.map (.id K K) π)) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := L) I =
        leviDefiningHopfIdeal (l.comp (_root_.Bialgebra.TensorProduct.map (.id L L) π)) := by
  have he := ConcreteCategory.bijective_of_isIso
    (CommHopfAlgCat.baseChangeTowerIso (E := L) k K H.obj).hom
  rw [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff _ he.2,
    ← CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal,
    comapOfSurjective_leviDefiningHopfIdeal_of_injective _ _ he.1,
    comp_map_comp_baseChangeTowerIso, ← baseChangeHopfIdeal_leviDefiningHopfIdeal]
  exact CommHopfAlgCat.baseChangeHopfIdeal_injective.eq_iff

end Tower

end BialgHom

namespace TauCeti

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **Descent of dynamic subgroups.** Let `G = Spec H` be a smooth connected affine group of finite
type over a field `k`, and let `T → G` be a homomorphism, given by `π`, from a group `T` of
multiplicative type. Let `l` be a cocharacter of `T` over an extension `K` of `k`. If the dynamic
parabolic subgroup of its image in `G_K` is defined over `k`, by the Hopf ideal `I`, then it is the
dynamic parabolic subgroup of the image of a cocharacter `l₀` of `T` over `k`. If the centralizer of
the image of `l` is also defined over `k`, then it is the centralizer of the image of the same
`l₀`. -/
theorem multiplicativeTypeCommHopfAlgProperty.exists_parabolicDefiningHopfIdeal_comp_eq
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : multiplicativeTypeCommHopfAlgProperty k T)
    (π : H →ₐc[k] T) {K : Type u} [Field K] [Algebra k K]
    (l : K ⊗[k] T →ₐc[K] LaurentPolynomial K) {I : HopfIdeal k H}
    (hI : CommHopfAlgCat.baseChangeHopfIdeal (K := K) I =
      parabolicDefiningHopfIdeal (l.comp (_root_.Bialgebra.TensorProduct.map (.id K K) π))) :
    ∃ l₀ : T →ₐc[k] LaurentPolynomial k, parabolicDefiningHopfIdeal (l₀.comp π) = I ∧
      ∀ M : HopfIdeal k H, CommHopfAlgCat.baseChangeHopfIdeal (K := K) M =
          leviDefiningHopfIdeal (l.comp (_root_.Bialgebra.TensorProduct.map (.id K K) π)) →
        leviDefiningHopfIdeal (l₀.comp π) = M := by
  -- The group `T` splits over a finite Galois extension `L` of `k`, contained in an algebraic
  -- closure `Ω` of `K`. The base change of `l` to `Ω` is defined over `L`.
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_groupLikeSpanned_baseChange
  let Ω := AlgebraicClosure K
  let φ : L →ₐ[k] Ω := (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] Ω).comp L.val
  let : Algebra L Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower k L Ω := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have hA : SplitsOver k L T := splitsOver_iff_groupLikeSpannedProperty_baseChange.mpr hL
  let l' := (l.baseChangeCocharacter Ω).comp
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K T Ω).symm.toBialgHom
  obtain ⟨l₁, hl₁⟩ := BialgHom.exists_baseChangeCocharacter_eq hA
    (l'.comp (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L T Ω).toBialgHom)
  have hl : (l₁.baseChangeCocharacter Ω).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L T Ω).symm.toBialgHom = l' := by
    rw [hl₁]
    ext x
    simp
  -- So a subgroup defined over `k` is that of `l` if and only if it is that of `l₁`.
  have hP (I) :=
    BialgHom.baseChangeHopfIdeal_eq_parabolicDefiningHopfIdeal_iff (K := Ω) (H := H) π l₁ I
  have hZ (M) := BialgHom.baseChangeHopfIdeal_eq_leviDefiningHopfIdeal_iff (K := Ω) (H := H) π l₁ M
  simp only [hl] at hP hZ
  obtain ⟨l₀, h₀, hM₀⟩ := BialgHom.exists_parabolicDefiningHopfIdeal_comp_eq_aux hA π l₁ <|
    (hP I).mp ((BialgHom.baseChangeHopfIdeal_eq_parabolicDefiningHopfIdeal_iff π l I).mpr hI)
  exact ⟨l₀, h₀, fun M hM ↦ hM₀ M <|
    (hZ M).mp ((BialgHom.baseChangeHopfIdeal_eq_leviDefiningHopfIdeal_iff π l M).mpr hM)⟩

/-- **Conjugating a cocharacter into a maximal torus.** Over an algebraically closed field, let `λ`
be a cocharacter of an affine group of finite type, and let `J` cut out a maximal torus contained in
the dynamic parabolic subgroup `P(λ)`. Then a rational point `p` of `P(λ)` conjugates `λ` into this
torus. By `BialgHom.parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic` the conjugate has
the same dynamic parabolic subgroup as `λ`. -/
theorem HopfIdeal.IsMaximalTorus.exists_mem_parabolic_le_ker_conjCocharacter [IsAlgClosed k]
    {J : HopfIdeal k H} (hJ : IsMaximalTorus k H.obj J) (l : H →ₐc[k] LaurentPolynomial k)
    (hl : parabolicDefiningHopfIdeal l ≤ J) :
    ∃ p ∈ parabolic k l, J ≤ HopfIdeal.ker (l.conjCocharacter p) := by
  let P := FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l)
  let mk := Bialgebra.Quotient.mkBialgHom (R := k) (parabolicDefiningHopfIdeal l).toIdeal
  -- The image of `l` is a torus in `P(l)`, so it lies in a maximal torus of `P(l)`.
  obtain ⟨M, hMl, hM⟩ := HopfIdeal.exists_isMaximalTorus_le P
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker
      (H := P) (CommHopfAlgCat.ofHom l.parabolicCocharacter))
  -- The maximal tori of `P(l)` are conjugate.
  obtain ⟨g, hg⟩ := hM.exists_conjugate_eq (hJ.map_of_le hl)
  refine ⟨mk.mapDomain g, ?_, fun x hx ↦ ?_⟩
  · rw [l.mem_parabolic_iff_toIdeal_le_ker]
    intro x hx
    rw [RingHom.mem_ker]
    have h : mk x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    refine (BialgHom.mapDomain_apply_apply mk g x).trans ?_
    rw [h, map_zero]
  · have h : mk x ∈ M.conjugate g := hg ▸ HopfIdeal.mem_map_of_mem _ hx
    have hconj : (l.parabolicCocharacter.conjCocharacter g).comp mk =
        l.conjCocharacter (mk.mapDomain g) := by
      rw [BialgHom.conjCocharacter_comp, BialgHom.parabolicCocharacter_comp_mkBialgHom]
    rw [HopfIdeal.mem_ker, ← hconj, BialgHom.comp_apply, BialgHom.conjCocharacter_apply]
    exact (HopfIdeal.mem_ker _).mp (hMl (HopfIdeal.mem_conjugate.mp h))

/-- **A closed subgroup which is dynamic over the algebraic closure is dynamic**, if it contains a
maximal torus defined over the base field. Let `G = Spec H` be a smooth connected affine group of
finite type over a field `k`, and let `I` and `J` cut out closed subgroups `P` and `T` with `T ⊆ P`,
where `T` is a maximal torus of `G` over the algebraic closure of `k`. If `P` is the dynamic
parabolic subgroup of a cocharacter `l` over the algebraic closure, then `P` is the dynamic
parabolic subgroup of a cocharacter `l₀` of `T` over `k`. If the centralizer of `l` is a maximal
torus, then `T` is the centralizer of `l₀`. -/
theorem HopfIdeal.IsMaximalTorus.exists_parabolicDefiningHopfIdeal_eq [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] {I J : HopfIdeal k H}
    (hJ : IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal J)) (hIJ : I ≤ J)
    (l : AlgebraicClosure k ⊗[k] H →ₐc[AlgebraicClosure k] LaurentPolynomial (AlgebraicClosure k))
    (hI : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) I =
      parabolicDefiningHopfIdeal l) :
    ∃ l₀ : H →ₐc[k] LaurentPolynomial k, J ≤ HopfIdeal.ker l₀ ∧ parabolicDefiningHopfIdeal l₀ = I ∧
      (IsMaximalTorus (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
          (leviDefiningHopfIdeal l) → leviDefiningHopfIdeal l₀ = J) := by
  obtain ⟨p, hp, hJp⟩ := hJ.exists_mem_parabolic_le_ker_conjCocharacter l
    (hI.ge.trans (CommHopfAlgCat.baseChangeHopfIdeal_mono hIJ))
  -- The conjugate cocharacter factors through the torus `T`.
  let μ := CommHopfAlgCat.baseChangeLiftQuotient J (CommHopfAlgCat.ofHom (l.conjCocharacter p))
    fun x hx ↦ (HopfIdeal.mem_ker _).mp (hJp hx)
  let π := (CommHopfAlgCat.mkQuotient H.obj J).hom
  have hμ : μ.hom.comp (_root_.Bialgebra.TensorProduct.map (.id _ _) π) = l.conjCocharacter p :=
    congrArg CommHopfAlgCat.Hom.hom
      (CommHopfAlgCat.baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient J _ _)
  have hT := torusCommHopfAlgProperty.of_quotient_baseChangeHopfIdeal hJ.torus
  obtain ⟨l₀, h₀, hM₀⟩ := (hT.multiplicativeType k _).exists_parabolicDefiningHopfIdeal_comp_eq
    π μ.hom (I := I) (by
      rw [hμ, BialgHom.parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic l hp, hI])
  refine ⟨l₀.comp π, fun x hx ↦ ?_, h₀, fun hl ↦ hM₀ J ?_⟩
  · have h : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [HopfIdeal.mem_ker, BialgHom.comp_apply, h, map_zero]
  · rw [hμ]
    -- Both `Z(p l p⁻¹)` and `J` are maximal tori, and the first contains the second.
    have := hJ.torus.isCocomm
    have hZ := hl.conjugate p
    rw [← l.leviDefiningHopfIdeal_conjCocharacter p] at hZ
    have hle := BialgHom.leviDefiningHopfIdeal_le_of_le_ker
      fun x hx ↦ (HopfIdeal.mem_ker _).mp (hJp hx)
    exact le_antisymm (((isMaximalTorus_iff _ _ _).mp hJ).2 _ hZ.torus hle) hle

end TauCeti
