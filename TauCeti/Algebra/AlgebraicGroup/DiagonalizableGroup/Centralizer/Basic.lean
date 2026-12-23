/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# The centralizer of a diagonalizable subgroup

Let `G = Spec H` be an affine group scheme over a commutative ring `R` and let `D(X) → G` be a
closed diagonalizable subgroup, given by a surjective morphism `π : H →ₐc[R] R[X]` of
coordinate Hopf algebras for a commutative group `X` of characters. The centralizer `Z_G(D(X))` is
the closed subgroup scheme `BialgHom.centralizerHopfIdeal π` of `G`, which
`TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic` constructs for each homomorphism of affine groups
with a projective source algebra. This file gives generators of its ideal in the basis of `R[X]`
indexed by characters: the coefficients of the conjugation defects. It also compares the
centralizer with the normalizer of `D(X)`.

The rational points of the centralizer are the rational points of `G` whose conjugation fixes
the coordinate map `π`. Every such point normalizes `D(X)`, and, when the base has connected prime
spectrum, the rational points of the centralizer are exactly the normalizing points acting
trivially on the character group `X`, that is, the kernel of
`BialgHom.normalizerCharacterHom`.

Since `D(X)` is commutative, it lies in its own centralizer; and the centralizer is the whole
group exactly when `D(X)` is a central closed subgroup of `G`.

A homomorphism `D(Y) → D(X)` with coordinate map `ψ : R[X] → R[Y]` makes `ψ ∘ π` the coordinate
map of the composite `D(Y) → D(X) → G`. The centralizer of this composite contains that of `D(X)`,
and contains `D(X)` itself. The main instance is the common kernel `D(X ⧸ S) → D(X)` of a subgroup
`S` of characters, with `ψ` induced by the quotient map.

## Main declarations

* `BialgHom.centralizerCoefficient`: the coefficient of a conjugation defect at a character;
  `centralizerCoefficient_def` is the public formula for this definition.
* `BialgHom.centralizerHopfIdeal_toIdeal`: these coefficients generate the centralizer ideal.
* `BialgHom.normalizerCharacterHom_eq_one_iff_centralizerHopfIdeal_le_ker`: the rational points of
  the centralizer are the kernel of the normalizer action on characters.
* `BialgHom.ker_normalizerCharacterHom`: the same statement as an equality of subgroups of the
  rational normalizer.
* `BialgHom.centralizerHopfIdeal_le_kerOfSurjective`: the diagonalizable subgroup lies in its own
  centralizer.
* `BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral`: the centralizer is the whole group exactly
  when the diagonalizable subgroup is central.
* `BialgHom.centralizerHopfIdeal_comp_le`: the centralizer of a composite `D(Y) → D(X) → G`
  contains the centralizer of `D(X)`.
* `BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_leftInverse`: a split injection
  of character groups preserves the centralizer.
* `BialgHom.centralizerHopfIdeal_comp_le_kerOfSurjective`: the centralizer of a composite
  `D(Y) → D(X) → G` contains `D(X)`.
* `BialgHom.centralizerHopfIdeal_mapDomainBialgHom_mk'_comp_anti`: the centralizer of the common
  kernel `D(X ⧸ S)` of a subgroup `S` of characters grows with `S`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 1 (normalizers and centralizers), §12
  (diagonalizable groups) and §13 (tori acting on schemes).
* SGA 3, Exposé XI, Corollaire 5.3.
-/

public section

open TensorProduct WithConv

namespace BialgHom

open TauCeti

universe u v w x y

variable {R : Type u} {H : Type v} {X : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
variable (π : H →ₐc[R] MonoidAlgebra R X)

/-! ## The coefficients of the conjugation defect -/

/-- The coefficient of the conjugation defect of `x` at the character `χ`, in the canonical basis
of `R[X]`. These coefficients generate the centralizer ideal. -/
noncomputable def centralizerCoefficient (x : H) (χ : X) : H :=
  LinearMap.tensorComponent (Comodule.monoidCoeff R X χ) (centralizerDefect π x)

/-- The defining formula of a coefficient of the conjugation defect. This is the public interface
to the definition, whose body is not exposed outside this module. -/
theorem centralizerCoefficient_def (x : H) (χ : X) :
    centralizerCoefficient π x χ =
      LinearMap.tensorComponent (Comodule.monoidCoeff R X χ) (centralizerDefect π x) := by
  rfl

/-- A linear map out of `H` kills every coefficient of a conjugation defect exactly when it kills
the defect itself, after tensoring with the identity of `R[X]`. -/
theorem map_centralizerDefect_eq_zero_iff {A : Type x} [AddCommMonoid A] [Module R A]
    (f : H →ₗ[R] A) (x : H) :
    TensorProduct.map f LinearMap.id (centralizerDefect π x) = 0 ↔
      ∀ χ, f (centralizerCoefficient π x χ) = 0 := by
  constructor
  · intro h χ
    have hχ := congrArg (LinearMap.tensorComponent (Comodule.monoidCoeff R X χ)) h
    rwa [LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero] at hχ
  · intro h
    apply (Comodule.tensorCoeffEquiv R X A).injective
    ext χ
    rw [Comodule.tensorCoeffEquiv_apply, map_zero, zero_apply,
      LinearMap.tensorComponent_map, LinearMap.comp_id]
    exact h χ

/-- The centralizer ideal is generated by the coefficients of the conjugation defects. -/
theorem centralizerHopfIdeal_toIdeal :
    (centralizerHopfIdeal π).toIdeal =
      Ideal.span (Set.range fun p : H × X ↦ centralizerCoefficient π p.1 p.2) := by
  -- Both ideals have the same quotient maps.
  have key (I : Ideal H) : (centralizerHopfIdeal π).toIdeal ≤ I ↔
      Ideal.span (Set.range fun p : H × X ↦ centralizerCoefficient π p.1 p.2) ≤ I := by
    have h := centralizerHopfIdeal_le_ker_iff_map_centralizerDefect_eq_zero π
      (Ideal.Quotient.mkₐ R I)
    rw [Ideal.Quotient.mkₐ_ker] at h
    rw [h, Ideal.span_le, Set.range_subset_iff, Prod.forall]
    refine forall_congr' fun x ↦ ?_
    rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
      map_centralizerDefect_eq_zero_iff]
    simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, SetLike.mem_coe]
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

/-! ## Rational points -/

/-- Conjugation by the inverse of a rational point fixes the coordinate map as soon as
conjugation by the point does. -/
private theorem comp_pointConjugationAlgHom_inv_eq_of_comp_eq {g : WithConv (H →ₐ[R] R)}
    (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g) = π.toAlgHom) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) = π.toAlgHom := by
  calc
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
        (π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g)).comp
          (HopfAlgebra.pointConjugationAlgHom g⁻¹) := by rw [hg]
    _ = π.toAlgHom := by
      rw [AlgHom.comp_assoc, HopfAlgebra.pointConjugationAlgHom_comp_pointConjugationAlgHom_inv,
        AlgHom.comp_id]

/-- A rational point of the centralizer normalizes the diagonalizable subgroup. -/
theorem mem_normalizerPoints_of_centralizerHopfIdeal_le_ker (hπ : Function.Surjective π)
    {g : WithConv (H →ₐ[R] R)}
    (hg : (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g.ofConv : H →+* R)) :
    g ∈ normalizerPoints π hπ := by
  rw [mem_normalizerPoints]
  apply HopfIdeal.ext
  intro x
  rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_kerOfSurjective]
  have h := AlgHom.congr_fun
    ((centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq π g).mp hg) x
  simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom] at h
  rw [h]

/-- **The rational points of the centralizer are the normalizing points acting trivially on the
character group**: the kernel of `BialgHom.normalizerCharacterHom`. -/
theorem normalizerCharacterHom_eq_one_iff_centralizerHopfIdeal_le_ker
    [ConnectedSpace (PrimeSpectrum R)] (hπ : Function.Surjective π)
    (g : normalizerPoints π hπ) :
    normalizerCharacterHom π hπ g = 1 ↔
      (centralizerHopfIdeal π).toIdeal ≤
        RingHom.ker ((g : WithConv (H →ₐ[R] R)).ofConv : H →+* R) := by
  rw [normalizerCharacterHom_eq_one_iff,
    centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq]
  refine ⟨fun h ↦ ?_, comp_pointConjugationAlgHom_inv_eq_of_comp_eq π⟩
  simpa only [inv_inv] using comp_pointConjugationAlgHom_inv_eq_of_comp_eq π h

/-- **The kernel of the normalizer action on characters is the rational centralizer** of the
diagonalizable subgroup scheme. -/
theorem ker_normalizerCharacterHom [ConnectedSpace (PrimeSpectrum R)]
    (hπ : Function.Surjective π) :
    (normalizerCharacterHom π hπ).ker =
      (centralizerPointsSubgroup π (CommAlgCat.of R R)).subgroupOf (normalizerPoints π hπ) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
    normalizerCharacterHom_eq_one_iff_centralizerHopfIdeal_le_ker,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  exact ⟨fun h x hx ↦ h (HopfIdeal.mem_toIdeal.mpr hx),
    fun h x hx ↦ h x (HopfIdeal.mem_toIdeal.mp hx)⟩

/-- The rational centralizer is normal in the rational normalizer, being the kernel of its action
on characters. -/
instance normal_centralizerPointsSubgroup_subgroupOf_normalizerPoints
    [ConnectedSpace (PrimeSpectrum R)] (hπ : Function.Surjective π) :
    ((centralizerPointsSubgroup π (CommAlgCat.of R R)).subgroupOf (normalizerPoints π hπ)).Normal :=
  ker_normalizerCharacterHom π hπ ▸ (normalizerCharacterHom π hπ).normal_ker

/-! ## Comparison with the diagonalizable subgroup -/

/-- **A diagonalizable subgroup lies in its own centralizer**, being commutative. -/
theorem centralizerHopfIdeal_le_kerOfSurjective (hπ : Function.Surjective π) :
    centralizerHopfIdeal π ≤ HopfIdeal.kerOfSurjective π hπ := by
  intro x hx
  have hle : (centralizerHopfIdeal π).toIdeal ≤
      RingHom.ker ((toConv π.toAlgHom).ofConv : H →+* MonoidAlgebra R X) := by
    rw [centralizerHopfIdeal_le_ker_iff]
    intro B _ _ φ t
    have hφ : AlgHom.mapValue φ (toConv π.toAlgHom) = BialgHom.mapDomain π (toConv φ) := by
      rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv]
    rw [hφ]
    exact (Commute.all (toConv φ) t).map (BialgHom.mapDomain π)
  rw [HopfIdeal.mem_kerOfSurjective]
  exact RingHom.mem_ker.mp (hle (HopfIdeal.mem_toIdeal.mpr hx))

/-- **The centralizer is the whole group exactly when the diagonalizable subgroup is central.**
-/
theorem centralizerHopfIdeal_eq_bot_iff_isCentral (hπ : Function.Surjective π) :
    centralizerHopfIdeal π = ⊥ ↔ (HopfIdeal.kerOfSurjective π hπ).IsCentral := by
  constructor
  · intro h
    rw [CommHopfAlgCat.isCentral_iff_forall_isCentralPoint (CommHopfAlgCat.of R H)]
    intro A g hg
    obtain ⟨t, rfl⟩ : g ∈ (BialgHom.mapDomain (A := A) π).range :=
      HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ A ▸ hg
    rw [HopfAlgebra.isCentralPoint_def]
    intro B _ _ φ u
    have hu : (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (u.ofConv : H →+* B) := by
      rw [h, HopfIdeal.bot_toIdeal]
      exact bot_le
    have hcomm := commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π hu (AlgHom.id R B)
      (AlgHom.mapValue φ t)
    rw [AlgHom.mapValue_id, MonoidHom.id_apply, ← MonoidHom.comp_apply,
      BialgHom.mapValue_mapDomain, MonoidHom.comp_apply] at hcomm
    exact hcomm.symm
  · intro hI
    let A := CommAlgCat.of R (H ⊗[R] MonoidAlgebra R X)
    have hmem : BialgHom.mapDomain π (toConv ((AlgHom.id R _).comp
        (Algebra.TensorProduct.includeRight : MonoidAlgebra R X →ₐ[R] A))) ∈
        CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of R H)
          (HopfIdeal.kerOfSurjective π hπ) A := by
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      rw [HopfIdeal.mem_kerOfSurjective] at hx
      simp [BialgHom.mapDomain_apply, hx]
    have hid : (centralizerHopfIdeal π).toIdeal ≤
        RingHom.ker ((toConv (AlgHom.id R H)).ofConv : H →+* H) :=
      (centralizerHopfIdeal_le_ker_iff_commute_of_injective π (toConv (AlgHom.id R H))
        (AlgHom.id R _) Function.injective_id).mpr
        ((CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup (CommHopfAlgCat.of R H) _
          hI A hmem).commute _).symm
    rw [eq_bot_iff]
    intro x hx
    rw [HopfIdeal.mem_bot]
    exact RingHom.mem_ker.mp (hid (HopfIdeal.mem_toIdeal.mpr hx))

/-! ## Composites `D(Y) → D(X) → G` -/

section Smaller

variable {Y : Type*} [CommGroup Y]

/-- **A smaller diagonalizable subgroup has a larger centralizer.** If `D(Y) → G` factors through
`D(X) → G` along the homomorphism `D(Y) → D(X)` with coordinate map `ψ`, then every point of `G`
centralizing `D(X)` centralizes `D(Y)`. -/
theorem centralizerHopfIdeal_comp_le (ψ : MonoidAlgebra R X →ₐc[R] MonoidAlgebra R Y) :
    centralizerHopfIdeal (ψ.comp π) ≤ centralizerHopfIdeal π := by
  -- Test on the quotient point of `H` by the centralizer ideal of `D(X)`.
  let g : WithConv (H →ₐ[R] H ⧸ (centralizerHopfIdeal π).toIdeal) :=
    toConv (Ideal.Quotient.mkₐ R (centralizerHopfIdeal π).toIdeal)
  have hker : RingHom.ker (g.ofConv : H →+* H ⧸ (centralizerHopfIdeal π).toIdeal) =
      (centralizerHopfIdeal π).toIdeal :=
    Ideal.Quotient.mkₐ_ker R _
  have hg : (centralizerHopfIdeal π).toIdeal ≤
      RingHom.ker (g.ofConv : H →+* H ⧸ (centralizerHopfIdeal π).toIdeal) := hker.ge
  have hg' : (centralizerHopfIdeal (ψ.comp π)).toIdeal ≤
      RingHom.ker (g.ofConv : H →+* H ⧸ (centralizerHopfIdeal π).toIdeal) := by
    rw [centralizerHopfIdeal_le_ker_iff]
    intro B _ _ φ t
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
    exact commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π hg φ _
  rwa [hker, HopfIdeal.toIdeal_le_toIdeal] at hg'

/-- A split injective map of character groups does not change the centralizer of a
composite diagonalizable subgroup. -/
theorem centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_leftInverse
    (f : X →* Y) (g : Y →* X) (hgf : g.comp f = MonoidHom.id X) :
    centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R f).comp π) =
      centralizerHopfIdeal π := by
  refine le_antisymm (BialgHom.centralizerHopfIdeal_comp_le _ _) ?_
  have hπ : (MonoidAlgebra.mapDomainBialgHom R g).comp
      ((MonoidAlgebra.mapDomainBialgHom R f).comp π) = π := by
    rw [← BialgHom.comp_assoc, ← MonoidAlgebra.mapDomainBialgHom_comp, hgf,
      MonoidAlgebra.mapDomainBialgHom_id]
    exact BialgHom.id_comp _
  calc
    BialgHom.centralizerHopfIdeal π = BialgHom.centralizerHopfIdeal
        ((MonoidAlgebra.mapDomainBialgHom R g).comp
          ((MonoidAlgebra.mapDomainBialgHom R f).comp π)) :=
      congrArg BialgHom.centralizerHopfIdeal hπ.symm
    _ ≤ _ := BialgHom.centralizerHopfIdeal_comp_le _ _

/-- **The diagonalizable subgroup `D(X)` lies in the centralizer of any composite
`D(Y) → D(X) → G`**, being commutative. -/
theorem centralizerHopfIdeal_comp_le_kerOfSurjective (hπ : Function.Surjective π)
    (ψ : MonoidAlgebra R X →ₐc[R] MonoidAlgebra R Y) :
    centralizerHopfIdeal (ψ.comp π) ≤ HopfIdeal.kerOfSurjective π hπ :=
  (centralizerHopfIdeal_comp_le π ψ).trans (centralizerHopfIdeal_le_kerOfSurjective π hπ)

/-- The centralizer of the diagonalizable subgroup `D(X ⧸ S)` of `D(X)`, the common kernel of the
characters in `S`, grows with `S`. -/
theorem centralizerHopfIdeal_mapDomainBialgHom_mk'_comp_anti {S S' : Subgroup X} (h : S ≤ S') :
    centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' S')).comp π) ≤
      centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' S)).comp π) := by
  have hmk : QuotientGroup.mk' S' = (QuotientGroup.map S S' (MonoidHom.id X) h).comp
      (QuotientGroup.mk' S) := by
    ext x
    exact (QuotientGroup.map_mk' S S' (MonoidHom.id X) h x).symm
  rw [hmk, MonoidAlgebra.mapDomainBialgHom_comp, BialgHom.comp_assoc]
  exact centralizerHopfIdeal_comp_le _ _

end Smaller

end BialgHom
