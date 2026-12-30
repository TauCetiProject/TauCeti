/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# A root group and the diagonalizable group that normalizes it

Let `G` be an affine group scheme over a commutative ring `R` with coordinate algebra `H`, let
`π : H → R[X]` be the coordinate map of a homomorphism `D(X) → G`, and let `x : H → R[s]` be that
of a homomorphism `𝔾ₐ → G` which `D(X)` normalizes through a character `α`
(`BialgHom.HasConjugationWeight`). For a root group and a split maximal torus `α` is a root. The
base ring need not be a field and `G` is not assumed flat, so the results hold over `ℤ` and for
points with values in rings with nilpotents.

## Main results

* `BialgHom.hasConjugationWeight_mapDomainBialgHom_comp_iff`: conjugation weights can be computed
  after an epimorphism `D(X) → D(Y)`.
* `BialgHom.HasConjugationWeight.centralizerHopfIdeal_comp_le_ker`: if `q : X →* Y` satisfies
  `q α = 1`, then `x` centralizes the diagonalizable group `D(Y) → D(X) → G` given by `q`.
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

/-- **Conjugation weights under a homomorphism of diagonalizable groups with injective character
map.** Let `D(X) → D(Y) → G` be given by an injective `p : Y →* X` and by `ρ`. Then `D(X)`
normalizes `x : 𝔾ₐ → G` through `p β` exactly when `D(Y)` normalizes it through `β`. Points of
`D(Y)` need not lift to `D(X)`, but `D(X) → D(Y)` is an epimorphism. -/
theorem hasConjugationWeight_mapDomainBialgHom_comp_iff {R H X Y : Type*} [CommRing R] [Ring H]
    [Bialgebra R H] [CommMonoid X] [CommMonoid Y] {x : H →ₐc[R] SymmetricAlgebra R R}
    {ρ : H →ₐc[R] MonoidAlgebra R Y} {p : Y →* X} (hp : Function.Injective p) {β : Y} :
    x.HasConjugationWeight ((MonoidAlgebra.mapDomainBialgHom R p).comp ρ) (p β) ↔
      x.HasConjugationWeight ρ β := by
  refine ⟨fun h ↦ ?_, fun h ↦ hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ by
    simpa [mapDomain_comp] using h.mapDomain_mul_mapDomain
      ((MonoidAlgebra.mapDomainBialgHom R p).mapDomain t) a⟩
  -- Compare the universal points after the injection `R[Y] ⊗ R[s] → R[X] ⊗ R[s]`.
  let j : MonoidAlgebra R Y ⊗[R] SymmetricAlgebra R R →ₐ[R]
      MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R :=
    Algebra.TensorProduct.map (MonoidAlgebra.mapDomainBialgHom R p).toAlgHom (.id R _)
  have hj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap _
      (MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hp)
  have hinj : Function.Injective (AlgHom.mapValue (H := H) j) := fun f g hfg ↦ by
    ext z
    simpa [AlgHom.mapValue_apply, hj.eq_iff] using congrArg (fun f ↦ f.ofConv z) hfg
  have hl : AlgHom.mapValue j (toConv Algebra.TensorProduct.includeLeft) =
      (MonoidAlgebra.mapDomainBialgHom R p).mapDomain
        (toConv Algebra.TensorProduct.includeLeft) := by
    ext; simp [j]
  have hr : AlgHom.mapValue j (toConv Algebra.TensorProduct.includeRight) =
      toConv Algebra.TensorProduct.includeRight := by
    ext; simp [j]
  have key := hasConjugationWeight_iff.mp h
  rw [mapDomain_comp, MonoidHom.comp_apply, ← hl, ← hr, mapDomain_mapValue_apply,
    mapDomain_mapValue_apply, ← map_mul] at key
  refine hasConjugationWeight_iff.mpr (hinj (key.trans ?_))
  have hβ : j (MonoidAlgebra.single β 1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1) =
      MonoidAlgebra.single (p β) 1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1 := by simp [j]
  rw [map_mul, ← hβ, ← toAdd_ofAdd (_ ⊗ₜ[R] _), ← mapValue_gaPointsMulEquiv_symm_apply,
    mapDomain_mapValue_apply, toAdd_ofAdd]

/-- The point of `G` with coordinate map `φ ∘ x : H → R[s] → B` is `x(b)`, for `b` the value of `φ`
at the generator `s`. -/
theorem mapValue_toConv_toAlgHom {R H B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    [CommSemiring B] [Algebra R B] (x : H →ₐc[R] SymmetricAlgebra R R)
    (φ : SymmetricAlgebra R R →ₐ[R] B) :
    AlgHom.mapValue φ (toConv x.toAlgHom) =
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (φ (SymmetricAlgebra.ι R R 1)))) := by
  rw [← ofConv_toConv φ, ofAdd_ofConv_ι_one, MulEquiv.symm_apply_apply, mapDomain_apply,
    AlgHom.mapValue_apply]

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}

/-- **A root group centralizes the subgroups of the torus on which its root is trivial.** Let
`D(X)` normalize `x : 𝔾ₐ → G` through `α`, and let `q : X →* Y` satisfy `q α = 1`. Then `x` factors
through the centralizer of `D(Y) → D(X) → G`. -/
theorem HasConjugationWeight.centralizerHopfIdeal_comp_le_ker (h : x.HasConjugationWeight π α)
    {Y : Type*} [CommGroup Y] {q : X →* Y} (hq : q α = 1) :
    (centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R q).comp π)).toIdeal ≤
      RingHom.ker (x.toAlgHom : H →+* SymmetricAlgebra R R) :=
  (centralizerHopfIdeal_le_ker_iff _ (toConv x.toAlgHom)).mpr fun B _ _ φ t ↦ by
    rw [mapValue_toConv_toAlgHom, commute_iff_eq, mapDomain_comp, MonoidHom.comp_apply,
      h.mapDomain_mul_mapDomain]
    simp [hq, ← MonoidAlgebra.one_def]

/-- **When a root group centralizes a subgroup of the torus.** Let the base ring be nonzero, let
`D(X)` normalize the closed immersion `x : 𝔾ₐ → G` through `α`, and let `q : X →* Y`. Then `x`
factors through the centralizer of `D(Y) → D(X) → G` exactly when `α` is trivial on `D(Y)`. -/
theorem HasConjugationWeight.centralizerHopfIdeal_comp_le_ker_iff [Nontrivial R]
    (h : x.HasConjugationWeight π α) (hx : Function.Surjective x)
    {Y : Type*} [CommGroup Y] (q : X →* Y) :
    (centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R q).comp π)).toIdeal ≤
      RingHom.ker (x.toAlgHom : H →+* SymmetricAlgebra R R) ↔ q α = 1 := by
  refine ⟨fun hc ↦ ?_, h.centralizerHopfIdeal_comp_le_ker⟩
  -- The point `x(1)` commutes with the universal point of `D(Y)`, over `R[Y]`.
  have key := (commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker _
    (g := toConv x.toAlgHom) hc (gaPointsMulEquiv.symm (.ofAdd (1 : MonoidAlgebra R Y))).ofConv
    (toConv (.id R _))).eq
  rw [mapValue_toConv_toAlgHom, mapDomain_comp, MonoidHom.comp_apply, h.mapDomain_mul_mapDomain,
    mul_left_inj, (mapDomain_injective_of_surjective x hx).eq_iff,
    gaPointsMulEquiv.symm.injective.eq_iff, Multiplicative.ofAdd.injective.eq_iff] at key
  exact MonoidAlgebra.of_injective (R := R) (by simpa [MonoidAlgebra.one_def] using key.symm)

end BialgHom
