/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product

/-!
# Commuting cocharacters

Let `G = Spec H` be an affine group over a commutative ring `R`. A cocharacter `m` of `G` commutes
with a cocharacter `l` when it factors through the dynamic Levi `Z(l)`, which is the centralizer of
`l`. In terms of the coordinate rings, `m` kills the functions which vanish on `Z(l)`.

A finite family of pairwise commuting cocharacters comes from one homomorphism `D(X) → G` from a
diagonalizable group. So statements about the cocharacters `π.cocharacter ψ` of a fixed
diagonalizable group apply to commuting cocharacters of `G`, without a maximal torus that contains
them. The homomorphism need not be a closed immersion.

## Main results

* `BialgHom.exists_monoidAlgebra_prod_of_leviDefiningHopfIdeal_le_ker`: if `D(X) → G` factors
  through `Z(l)`, then `D(X) → G` and `l` are the restrictions of a homomorphism `D(X) × 𝔾ₘ → G`.
* `BialgHom.exists_cocharacter_eq_of_pairwise`: pairwise commuting cocharacters `l i` are of the
  form `π.cocharacter (ψ i)`, for one homomorphism `π`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.Bialgebra.TensorProduct WithConv
open scoped TensorProduct

namespace BialgHom

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **A homomorphism `D(X) → G` and a cocharacter which commute are the restrictions of a
homomorphism `D(X) × 𝔾ₘ → G`.** Here `l` commutes with `D(X)` when `D(X) → G` factors through the
dynamic Levi `Z(l)`. The homomorphism factors through every closed subgroup of `G` that contains
the images of `D(X)` and of `l`. -/
theorem exists_monoidAlgebra_prod_of_leviDefiningHopfIdeal_le_ker {X : Type w} [CommGroup X]
    {π : H →ₐc[R] MonoidAlgebra R X} {l : H →ₐc[R] LaurentPolynomial R}
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom) :
    ∃ π' : H →ₐc[R] MonoidAlgebra R (X × Multiplicative ℤ),
      (MonoidAlgebra.mapDomainBialgHom R (MonoidHom.fst X (Multiplicative ℤ))).comp π' = π ∧
      π'.cocharacter (MonoidHom.snd X (Multiplicative ℤ)) = l ∧
      ∀ I : HopfIdeal R H, I.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom →
        I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom →
          I.toIdeal ≤ RingHom.ker π'.toAlgHom.toRingHom := by
  let E := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  let ρ := E.toBialgHom.comp l
  -- Every point of `D(X)` lies in `Z(l)`, so it commutes with the values of `l`.
  have hcomm {A : Type (max u w)} [CommRing A] [Algebra R A]
      (y : WithConv (MonoidAlgebra R X →ₐ[R] A))
      (z : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
      Commute (mapDomain π y) (mapDomain ρ z) := by
    have hy : mapDomain π y ∈ levi A l := by
      rw [mem_levi_iff_toIdeal_le_ker]
      intro x hx
      have hx' : π x = 0 := h hx
      simp [mapDomain_apply, hx']
    have hz : mapDomain ρ z =
        pointsHom A l (MultiplicativeGroup.pointsMulEquiv (mapDomain E.toBialgHom z)) := by
      rw [pointsHom_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply,
        MulEquiv.symm_apply_apply, mapDomain_comp, MonoidHom.comp_apply]
    rw [hz]
    exact l.commute_pointsHom_of_mem_levi hy _
  obtain ⟨φ, ⟨hφ₁, hφ₂⟩, -⟩ :=
    AffineGroup.Product.existsUnique_projectLeft_comp_eq_and_projectRight_comp_eq
      (hcomm (toConv (includeLeft (R := R) (H₁ := MonoidAlgebra R X)
          (H₂ := MonoidAlgebra R (Multiplicative ℤ))).toAlgHom)
        (toConv (includeRight (R := R) (H₁ := MonoidAlgebra R X)
          (H₂ := MonoidAlgebra R (Multiplicative ℤ))).toAlgHom))
  let e := TauCeti.MonoidAlgebra.prodTensorBialgEquiv R (G := X) (H := Multiplicative ℤ)
  refine ⟨e.symm.toBialgHom.comp φ, ?_, ?_, fun I hπ hl x hx ↦ ?_⟩
  · rw [← BialgHom.comp_assoc, MonoidAlgebra.mapDomainBialgHom_fst_comp_prodTensorBialgEquiv_symm,
      hφ₁]
  · rw [cocharacter_eq_iff, ← BialgHom.comp_assoc,
      MonoidAlgebra.mapDomainBialgHom_snd_comp_prodTensorBialgEquiv_symm, hφ₂]
  · have hx' : φ x = 0 := AffineGroup.Product.toIdeal_le_ker_of_projectLeft_of_projectRight
      (by rwa [hφ₁]) (fun a ha ↦ by
        have ha' : l a = 0 := hl ha
        rw [hφ₂]
        simp [ρ, ha']) hx
    simp [hx']

/-- **Finitely many pairwise commuting cocharacters come from one diagonalizable group.** Let `l i`
be cocharacters of `G` such that `l j` factors through the dynamic Levi `Z(l i)` for `i ≠ j`. Then
there are a homomorphism `D(X) → G`, presented by `π`, and cocharacters `ψ i` of `D(X)` that induce
the `l i`. The homomorphism factors through every closed subgroup of `G` that contains the images of
all `l i`. -/
theorem exists_cocharacter_eq_of_pairwise {ι : Type*} [Finite ι]
    (l : ι → H →ₐc[R] LaurentPolynomial R)
    (h : Pairwise fun i j ↦
      (leviDefiningHopfIdeal (l i)).toIdeal ≤ RingHom.ker (l j).toAlgHom.toRingHom) :
    ∃ (X : Type w) (_ : CommGroup X) (π : H →ₐc[R] MonoidAlgebra R X)
      (ψ : ι → X →* Multiplicative ℤ), (∀ i, π.cocharacter (ψ i) = l i) ∧
      ∀ I : HopfIdeal R H, (∀ i, I.toIdeal ≤ RingHom.ker (l i).toAlgHom.toRingHom) →
        I.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨X, _, π, ψ, hψ, hπ⟩ := ih (l ∘ e) fun i j hij ↦ h (e.injective.ne hij)
    exact ⟨X, _, π, ψ ∘ e.symm, fun i ↦ by simp [hψ], fun I hI ↦ hπ I fun i ↦ hI (e i)⟩
  | h_empty =>
    refine ⟨PUnit, inferInstance, (Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R H),
      PEmpty.elim, fun i ↦ i.elim, fun I _ x hx ↦ ?_⟩
    have hx' : Coalgebra.counit (R := R) x = 0 := I.counit_eq_zero hx
    simp [hx']
  | h_option ih =>
    obtain ⟨X, _, π, ψ, hψ, hπ⟩ := ih (l ∘ some) fun i j hij ↦ h (by simpa using hij)
    obtain ⟨π', h₁, h₂, hπ'⟩ := exists_monoidAlgebra_prod_of_leviDefiningHopfIdeal_le_ker
      (hπ (leviDefiningHopfIdeal (l none)) fun i ↦ h (by simp))
    refine ⟨X × Multiplicative ℤ, inferInstance, π',
      fun i ↦ i.elim (MonoidHom.snd _ _) fun i ↦ (ψ i).comp (MonoidHom.fst _ _), ?_,
      fun I hI ↦ hπ' I (hπ I fun i ↦ hI _) (hI none)⟩
    rintro (_ | i)
    · exact h₂
    · simpa [hψ] using (π.cocharacter_comp_of_comp_eq (σ := BialgHom.id R H)
        (by rw [h₁, BialgHom.comp_id]) (ψ i)).symm

/-- **Cocharacters that commute with `Z(l)` come from one diagonalizable group.** Let `m i` be
finitely many cocharacters with `Z(l) ⊆ Z(m i)`. Then `l` and the `m i` commute with each other, so
there is a homomorphism `D(X) → G`, presented by `π`, such that `l` and the `m i` are induced by
cocharacters of `D(X)`. -/
theorem exists_cocharacter_eq_of_leviDefiningHopfIdeal_le {ι : Type*} [Finite ι]
    {l : H →ₐc[R] LaurentPolynomial R} {m : ι → H →ₐc[R] LaurentPolynomial R}
    (h : ∀ i, leviDefiningHopfIdeal (m i) ≤ leviDefiningHopfIdeal l) :
    ∃ (X : Type w) (_ : CommGroup X) (π : H →ₐc[R] MonoidAlgebra R X) (ψ : X →* Multiplicative ℤ)
      (φ : ι → X →* Multiplicative ℤ), π.cocharacter ψ = l ∧ ∀ i, π.cocharacter (φ i) = m i := by
  -- All these cocharacters factor through `Z(l)`, which lies in the Levi subgroup of each of them.
  have h₁ (i : Option ι) : leviDefiningHopfIdeal (i.elim l m) ≤ leviDefiningHopfIdeal l := by
    cases i with
    | none => exact le_rfl
    | some i => exact h i
  have h₂ (i : Option ι) : (leviDefiningHopfIdeal l).toIdeal ≤
      RingHom.ker (i.elim l m).toAlgHom.toRingHom :=
    leviDefiningHopfIdeal_le_ker_symm
      ((HopfIdeal.toIdeal_le_toIdeal.mpr (h₁ i)).trans l.leviDefiningHopfIdeal_le_ker)
  obtain ⟨X, _, π, ψ, hψ, -⟩ := exists_cocharacter_eq_of_pairwise (fun i : Option ι ↦ i.elim l m)
    fun i j _ ↦ (HopfIdeal.toIdeal_le_toIdeal.mpr (h₁ i)).trans (h₂ j)
  exact ⟨X, _, π, ψ none, fun i ↦ ψ (some i), hψ none, fun i ↦ hψ (some i)⟩

end BialgHom
