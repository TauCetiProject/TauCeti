/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.CoordinateIso
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# A root group and the diagonalizable monoid scheme that normalizes it

Let `G` be an affine group scheme over a commutative ring `R` with coordinate algebra `H`, let
`π : H → R[X]` be the coordinate map of a homomorphism `D(X) → G`, and let `x : H → R[s]` be that
of a homomorphism `𝔾ₐ → G` which `D(X)` normalizes through a character `α`
(`BialgHom.HasConjugationWeight`). Here `X` is any commutative monoid, and `D(X)` is the
diagonalizable monoid scheme with coordinate algebra `R[X]`; it is a diagonalizable group when `X`
is a group, and a split torus when `X` is moreover free of finite rank. For a root group and a split
maximal torus `α` is a root. The base ring need not be a field and `G` is not assumed flat, so the
results hold over `ℤ` and for points with values in rings with nilpotents.

## Main results

* `BialgHom.HasConjugationWeight.centralizerHopfIdeal_comp_le_ker`: if `q : X →* Y` satisfies
  `q α = 1`, then `x` centralizes the homomorphism `D(Y) → D(X) → G` given by `q`.
* `BialgHom.HasConjugationWeight.centralizerHopfIdeal_comp_le_ker_iff`: the converse also holds if
  the base ring is nonzero and `x` is a closed immersion.
* `BialgHom.hasConjugationWeight_weightCharacter_iff_forall`: for a split torus, normalization
  through a character can be checked on the coordinates of points with values in commutative rings.
* `BialgHom.HasConjugationWeight.comp_uliftCoordinateRingIso`: for a split torus with coordinates
  indexed by `Fin n`, lifting the indices to another universe lifts the character.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and §4.1.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §1 and §4.1.
-/

public section

open TauCeti TauCeti.AdditiveGroup WithConv

universe u w

namespace BialgHom

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommMonoid X]
  {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}

/-- **Triviality of the character implies centralization.** Let the diagonalizable monoid scheme
`D(X)` normalize `x : 𝔾ₐ → G` through `α`, and let `q : X →* Y` satisfy `q α = 1`. Then `x` factors
through the centralizer of `D(Y) → D(X) → G`. For instance, if `D(X)` is a split torus
and `D(Y)` is the diagonalizable subgroup given by a quotient `Y` of its character group, a root
group centralizes `D(Y)` when its root is trivial in `Y`. -/
theorem HasConjugationWeight.centralizerHopfIdeal_comp_le_ker (h : x.HasConjugationWeight π α)
    {Y : Type*} [CommMonoid Y] {q : X →* Y} (hq : q α = 1) :
    (centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R q).comp π)).toIdeal ≤
      RingHom.ker (x.toAlgHom : H →+* SymmetricAlgebra R R) :=
  (centralizerHopfIdeal_le_ker_iff _ (toConv x.toAlgHom)).mpr fun B _ _ φ t ↦ by
    rw [mapValue_toConv_toAlgHom_eq_mapDomain_gaPointsMulEquiv_symm, commute_iff_eq, mapDomain_comp,
      MonoidHom.comp_apply, h.mapDomain_mul_mapDomain]
    simp [hq, ← MonoidAlgebra.one_def]

/-- **Centralization is triviality of the character.** Let the base ring be nonzero, let the
diagonalizable monoid scheme `D(X)` normalize the closed immersion `x : 𝔾ₐ → G` through `α`, and let
`q : X →* Y`. Then `x` factors through the centralizer of `D(Y) → D(X) → G` exactly when `q α = 1`,
that is, when the pullback of `α` to `D(Y)` is trivial. For instance, this decides which of the
diagonalizable subgroups of a split torus `D(X)` given by quotients `Y` of `X` a root group
centralizes. -/
theorem HasConjugationWeight.centralizerHopfIdeal_comp_le_ker_iff [Nontrivial R]
    (h : x.HasConjugationWeight π α) (hx : Function.Surjective x)
    {Y : Type*} [CommMonoid Y] (q : X →* Y) :
    (centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R q).comp π)).toIdeal ≤
      RingHom.ker (x.toAlgHom : H →+* SymmetricAlgebra R R) ↔ q α = 1 := by
  refine ⟨fun hc ↦ ?_, h.centralizerHopfIdeal_comp_le_ker⟩
  -- The point `x(1)` commutes with the universal point `t` of `D(Y)`, over `R[Y]`.
  have hcomm := (commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker _
    (g := toConv x.toAlgHom) hc (gaPointsMulEquiv.symm (.ofAdd (1 : MonoidAlgebra R Y))).ofConv
    (toConv (.id R _))).eq
  -- As `t x(1) = x(α(t)) t`, this gives `x(α(t)) = x(1)`.
  have hpt : x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (MonoidAlgebra.single (q α) (1 : R)))) =
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd 1)) := by
    rw [mapValue_toConv_toAlgHom_eq_mapDomain_gaPointsMulEquiv_symm, mapDomain_comp,
      MonoidHom.comp_apply, h.mapDomain_mul_mapDomain] at hcomm
    simpa using (mul_right_cancel hcomm).symm
  have hone : MonoidAlgebra.single (q α) (1 : R) = 1 :=
    Multiplicative.ofAdd.injective (gaPointsMulEquiv.symm.injective
      (mapDomain_injective_of_surjective x hx hpt))
  exact MonoidAlgebra.of_injective (R := R) (by simpa [MonoidAlgebra.one_def] using hone)

/-- **Normalization by a split torus through a character, on points.** Let `R` be a commutative
ring. A split torus with coordinates indexed by `κ` normalizes `x : 𝔾ₐ → G` through the character
with exponents `μ` exactly when `t · x(a) = x(t ^ μ a) · t` for all `t ∈ (Aˣ)^κ` and `a ∈ A`, for
every commutative ring `A` over `R`. -/
theorem hasConjugationWeight_weightCharacter_iff_forall {R : Type u} {κ : Type w} [CommRing R]
    [Fintype κ] {H : Type*} [Semiring H] [Bialgebra R H] {x : H →ₐc[R] SymmetricAlgebra R R}
    {π : H →ₐc[R] MonoidAlgebra R (Multiplicative (κ →₀ ℤ))} {μ : κ → ℤ} :
    x.HasConjugationWeight π (SplitTorus.weightCharacter μ) ↔
      ∀ (A : Type (max u w)) [CommRing A] [Algebra R A] (s : κ → Aˣ) (a : A),
        π.mapDomain (SplitTorus.pointsMulEquiv.symm s) *
            x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) =
          x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑(torusCharacter s μ) * a))) *
            π.mapDomain (SplitTorus.pointsMulEquiv.symm s) := by
  have hμ {A : Type (max u w)} [CommRing A] [Algebra R A]
      (q : WithConv (MonoidAlgebra R (Multiplicative (κ →₀ ℤ)) →ₐ[R] A)) :
      q.ofConv (MonoidAlgebra.single (SplitTorus.weightCharacter μ) 1) =
        ↑(torusCharacter (SplitTorus.pointsMulEquiv q) μ) := by
    rw [← SplitTorus.charOfPoint_weightCharacter, DiagonalizableGroup.charOfPoint_apply_coe]
  refine ⟨fun h A _ _ s a ↦ ?_, fun h ↦ hasConjugationWeight_iff_forall.2 fun A _ _ q a ↦ ?_⟩
  · rw [h.mapDomain_mul_mapDomain, hμ, MulEquiv.apply_symm_apply]
  · -- The criterion takes commutative semirings `A` over `R`. As `R` is a ring, such an `A` is a
    -- ring with the same semiring structure.
    let : CommRing A := (algebraMap R A).commSemiringToCommRing
    rw [hμ]
    simpa only [MulEquiv.symm_apply_apply] using h A (SplitTorus.pointsMulEquiv q) a

open CategoryTheory in
/-- Let a split torus with coordinates indexed by `Fin n` normalize `x : 𝔾ₐ → G` through the
character with exponents `μ`. Then after lifting the coordinate indices to the universe of the base
ring, it normalizes `x` through the character with the lifted exponents. -/
theorem HasConjugationWeight.comp_uliftCoordinateRingIso {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{u} R} {n : ℕ} {x : H →ₐc[R] SymmetricAlgebra R R}
    {π : H ⟶ (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (Fin n))).obj}
    {μ : Fin n → ℤ} (h : x.HasConjugationWeight π.hom (SplitTorus.weightCharacter μ)) :
    x.HasConjugationWeight (π ≫ (SplitTorus.uliftCoordinateRingIso R n).hom).hom
      (SplitTorus.weightCharacter fun i ↦ μ i.down) := by
  let e := AddEquiv.toMultiplicative (Finsupp.domCongr (M := ℤ)
    (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)))
  have hπ : (π ≫ (SplitTorus.uliftCoordinateRingIso R n).hom).hom =
      (MonoidAlgebra.mapDomainBialgHom R e.toMonoidHom).comp π.hom := by
    rw [CommHopfAlgCat.hom_comp, ← MonoidAlgebra.domCongrBialgEquiv_toBialgHom]
    exact congrArg (BialgHom.comp · _) <| BialgHom.ext fun a ↦
      (SplitTorus.uliftCoordinateRingIso_hom_apply R n a).trans
        (AlgHom.congr_fun (MonoidAlgebra.domCongrBialgEquiv_toAlgHom e) a).symm
  have h' := h.mapDomainBialgHom_comp e.toMonoidHom
  rw [← hπ, MulEquiv.coe_toMonoidHom, SplitTorus.toMultiplicative_domCongr_weightCharacter] at h'
  simpa only [Equiv.symm_symm, Equiv.ulift_apply] using h'

end BialgHom
