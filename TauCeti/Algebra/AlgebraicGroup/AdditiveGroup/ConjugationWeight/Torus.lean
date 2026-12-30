/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.RingTheory.TensorProduct.Injective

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

* `BialgHom.hasConjugationWeight_mapDomainBialgHom_comp_iff`: conjugation weights can be computed
  after composition with a homomorphism `D(X) → D(Y)` given by an injective map `Y → X`.
* `BialgHom.HasConjugationWeight.centralizerHopfIdeal_comp_le_ker`: if `q : X →* Y` satisfies
  `q α = 1`, then `x` centralizes the homomorphism `D(Y) → D(X) → G` given by `q`.
* `BialgHom.HasConjugationWeight.centralizerHopfIdeal_comp_le_ker_iff`: the converse also holds if
  the base ring is nonzero and `x` is a closed immersion.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and §4.1.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §1 and §4.1.
-/

public section

open TauCeti TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

namespace BialgHom

/-- **Conjugation weights under a homomorphism of diagonalizable monoid schemes with injective
character map.** Let `D(X) → D(Y) → G` be given by an injective `p : Y →* X` and by `ρ`. Then `D(X)`
normalizes `x : 𝔾ₐ → G` through `p β` exactly when `D(Y)` normalizes it through `β`. Points of
`D(Y)` need not lift to `D(X)`, but the coordinate map `R[Y] → R[X]` is injective, so
`D(X) → D(Y)` is an epimorphism in the category of affine schemes over `R`. -/
theorem hasConjugationWeight_mapDomainBialgHom_comp_iff {R H X Y : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [CommMonoid X] [CommMonoid Y] {x : H →ₐc[R] SymmetricAlgebra R R}
    {ρ : H →ₐc[R] MonoidAlgebra R Y} {p : Y →* X} (hp : Function.Injective p) {β : Y} :
    x.HasConjugationWeight ((MonoidAlgebra.mapDomainBialgHom R p).comp ρ) (p β) ↔
      x.HasConjugationWeight ρ β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapDomainBialgHom_comp p⟩
  -- Compare the universal points after the injection `R[Y] ⊗ R[s] → R[X] ⊗ R[s]`.
  let j : MonoidAlgebra R Y ⊗[R] SymmetricAlgebra R R →ₐ[R]
      MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R :=
    Algebra.TensorProduct.map (MonoidAlgebra.mapDomainBialgHom R p).toAlgHom (.id R _)
  have hj : Function.Injective j := Algebra.TensorProduct.map_id_injective _
    (MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hp)
  have hl : AlgHom.mapValue j (toConv Algebra.TensorProduct.includeLeft) =
      (MonoidAlgebra.mapDomainBialgHom R p).mapDomain
        (toConv Algebra.TensorProduct.includeLeft) := by
    ext; simp [j]
  have hr : AlgHom.mapValue j (toConv Algebra.TensorProduct.includeRight) =
      toConv Algebra.TensorProduct.includeRight := by
    ext; simp [j]
  have hβ : j (MonoidAlgebra.single β 1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1) =
      MonoidAlgebra.single (p β) 1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1 := by simp [j]
  refine hasConjugationWeight_iff.mpr (AlgHom.mapValue_injective hj ?_)
  simp only [map_mul, ← mapDomain_mapValue_apply, hl, hr,
    mapValue_gaPointsMulEquiv_symm_apply, toAdd_ofAdd, hβ]
  simpa only [mapDomain_comp, MonoidHom.comp_apply] using hasConjugationWeight_iff.mp h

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
    rw [mapValue_toConv_toAlgHom, commute_iff_eq, mapDomain_comp, MonoidHom.comp_apply,
      h.mapDomain_mul_mapDomain]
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
    rw [mapValue_toConv_toAlgHom, mapDomain_comp, MonoidHom.comp_apply,
      h.mapDomain_mul_mapDomain] at hcomm
    simpa using (mul_right_cancel hcomm).symm
  have hone : MonoidAlgebra.single (q α) (1 : R) = 1 :=
    Multiplicative.ofAdd.injective (gaPointsMulEquiv.symm.injective
      (mapDomain_injective_of_surjective x hx hpt))
  exact MonoidAlgebra.of_injective (R := R) (by simpa [MonoidAlgebra.one_def] using hone)

end BialgHom
