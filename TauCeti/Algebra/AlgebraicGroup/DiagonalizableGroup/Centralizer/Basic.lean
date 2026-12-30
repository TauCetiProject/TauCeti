/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Shrink
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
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

Since `D(X)` is commutative, it lies in its own centralizer
(`BialgHom.centralizerHopfIdeal_le_kerOfSurjective`).

A homomorphism `D(Y) → D(X)` with coordinate map `ψ : R[X] → R[Y]` makes `ψ ∘ π` the coordinate
map of the composite `D(Y) → D(X) → G`. The centralizer of this composite contains that of `D(X)`,
and contains `D(X)` itself (`BialgHom.centralizerHopfIdeal_comp_le_kerOfSurjective`). The main
instance is the common kernel `D(X ⧸ S) → D(X)` of a subgroup
`S` of characters, with `ψ` induced by the quotient map.

## Main declarations

* `BialgHom.centralizerCoefficient`: the coefficient of a conjugation defect at a character;
  `centralizerCoefficient_def` is the public formula for this definition.
* `BialgHom.centralizerHopfIdeal_toIdeal_eq_span_centralizerCoefficient`: these coefficients
  generate the centralizer ideal.
* `BialgHom.centralizerHopfIdeal_le_ker_iff_forall_mem_centralizerCoefficient_eq_zero`: whether an
  algebra homomorphism kills the centralizer ideal is tested on algebra generators of `H`.
* `BialgHom.centralizerHopfIdeal_toIdeal_fg`: the centralizer ideal is finitely generated when `H`
  is of finite type, over any base ring.
* `BialgHom.conjugatesBy_id_iff_centralizerHopfIdeal_le_ker`,
  `BialgHom.conjugatesBy_id_iff_mem_centralizerPointsSubgroup`: the points of the centralizer are
  the points that act on `D(X)` through the identity of `X`, in the sense of
  `BialgHom.ConjugatesBy`.
* `BialgHom.mem_centralizerPointsSubgroup_iff_monoidAlgebraBaseChange_comp_eq`: a point over an
  `R`-algebra `K` lies in the centralizer exactly when conjugation by it fixes the base change of
  `π` to `K`.
* `BialgHom.normalizerCharacterHom_eq_one_iff_centralizerHopfIdeal_le_ker`: the rational points of
  the centralizer are the kernel of the normalizer action on characters.
* `BialgHom.ker_normalizerCharacterHom`: the same statement as an equality of subgroups of the
  rational normalizer.
* `BialgHom.toCentralizer`: the factorization `D(X) → Z_G(D(X))` of `D(X) → G`, for an arbitrary
  homomorphism, with central image (`BialgHom.isCentralPoint_toCentralizer`).
* `BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_injective`: an injective map of
  character groups preserves the centralizer.
* `BialgHom.centralizerHopfIdeal_mapDomainBialgHom_shrink_comp`: the case of a small model of the
  character group.
* `BialgHom.exists_finite_forall_centralizerHopfIdeal_mapDomainBialgHom_comp_eq`: if `H` is of
  finite type, a map of character groups preserves the centralizer as soon as its kernel avoids a
  certain finite set of nontrivial characters.
* `BialgHom.centralizerHopfIdeal_mapDomainBialgHom_mk'_comp_anti`: the centralizer of the common
  kernel `D(X ⧸ S)` of a subgroup `S` of characters grows with `S`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 1 (normalizers and centralizers), §12
  (diagonalizable groups) and §13 (tori acting on schemes).
* SGA 3, Exposé XI, Corollaire 5.3.
-/

public section

open TauCeti.DiagonalizableGroup TensorProduct WithConv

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
theorem centralizerHopfIdeal_toIdeal_eq_span_centralizerCoefficient :
    (centralizerHopfIdeal π).toIdeal =
      Ideal.span (Set.range fun p : H × X ↦ centralizerCoefficient π p.1 p.2) := by
  -- Both ideals have the same quotient maps.
  refine eq_of_forall_ge_iff fun I ↦ ?_
  have h := centralizerHopfIdeal_le_ker_iff_map_centralizerDefect_eq_zero π
    (Ideal.Quotient.mkₐ R I)
  rw [Ideal.Quotient.mkₐ_ker] at h
  rw [h, Ideal.span_le, Set.range_subset_iff, Prod.forall]
  refine forall_congr' fun x ↦ ?_
  rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
    map_centralizerDefect_eq_zero_iff]
  simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, SetLike.mem_coe]

/-- **The centralizer ideal is tested on algebra generators**: if `s` generates the algebra `H`, a
homomorphism `g` of algebras kills the centralizer ideal as soon as it kills the coefficients of the
conjugation defects of the elements of `s`. -/
theorem centralizerHopfIdeal_le_ker_iff_forall_mem_centralizerCoefficient_eq_zero {s : Set H}
    (hs : Algebra.adjoin R s = ⊤) {A : Type x} [CommRing A] [Algebra R A] (g : H →ₐ[R] A) :
    (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g : H →+* A) ↔
      ∀ x ∈ s, ∀ χ, g (centralizerCoefficient π x χ) = 0 := by
  let φ := Algebra.TensorProduct.map g (AlgHom.id R (MonoidAlgebra R X))
  have key (x : H) : φ (centralizerDefect π x) = 0 ↔ ∀ χ, g (centralizerCoefficient π x χ) = 0 := by
    rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
      map_centralizerDefect_eq_zero_iff]
    simp only [AlgHom.toLinearMap_apply]
  rw [centralizerHopfIdeal_le_ker_iff_map_centralizerDefect_eq_zero]
  simp only [← key]
  refine ⟨fun h x _ ↦ h x, fun h ↦ ?_⟩
  -- The defect is the difference of two algebra maps `F` and `G`. After composition with `φ` they
  -- agree on the generators `s`, hence everywhere.
  let F := (Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom).comp
    (HopfAlgebra.conjugationAlgHom (R := R) (H := H))
  let G := (Algebra.TensorProduct.includeRight (R := R) (A := H)).comp π.toAlgHom
  have hdef (x : H) : φ (centralizerDefect π x) = φ.comp F x - φ.comp G x := by
    simp only [centralizerDefect_def, map_sub, F, G, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply, BialgHom.coe_toAlgHom]
  have hFG : φ.comp F = φ.comp G := AlgHom.ext_of_adjoin_eq_top hs fun x hx ↦
    sub_eq_zero.mp <| (hdef x).symm.trans (h x hx)
  exact fun x ↦ by rw [hdef, hFG, sub_self]

/-- **The centralizer ideal is finitely generated when `H` is of finite type**, over any base
ring: the coefficients of the conjugation defects of finitely many algebra generators of `H`
already generate it. -/
theorem centralizerHopfIdeal_toIdeal_fg [Algebra.FiniteType R H] :
    (centralizerHopfIdeal π).toIdeal.FG := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  set T : Set H := ⋃ x ∈ s, Set.range (centralizerCoefficient π x)
  have hT : T.Finite := s.finite_toSet.biUnion fun x _ ↦ by
    have h : centralizerCoefficient π x = Comodule.tensorCoeffEquiv R X H (centralizerDefect π x) :=
      funext fun χ ↦ by rw [centralizerCoefficient_def, Comodule.tensorCoeffEquiv_apply]
    rw [h]
    exact Finsupp.finite_range _
  refine ⟨hT.toFinset, le_antisymm ?_ ?_⟩
  · rw [hT.coe_toFinset, Ideal.span_le,
      centralizerHopfIdeal_toIdeal_eq_span_centralizerCoefficient]
    exact Set.iUnion₂_subset fun x _ ↦ Set.range_subset_iff.mpr fun χ ↦
      Ideal.subset_span ⟨(x, χ), rfl⟩
  · have h := (centralizerHopfIdeal_le_ker_iff_forall_mem_centralizerCoefficient_eq_zero π hs
      (Ideal.Quotient.mkₐ R (Ideal.span T))).mpr fun x hx χ ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_biUnion hx ⟨χ, rfl⟩))
    rwa [Ideal.Quotient.mkₐ_ker, ← hT.coe_toFinset] at h

/-! ## The action on the characters -/

variable {π} in
/-- A point acts on `D(X)` through the identity of the character group if and only if it kills the
centralizer ideal. -/
theorem conjugatesBy_id_iff_centralizerHopfIdeal_le_ker {A : Type x} [CommRing A] [Algebra R A]
    {n : WithConv (H →ₐ[R] A)} :
    π.ConjugatesBy n (.id X) ↔
      (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (n.ofConv : H →+* A) := by
  refine ⟨fun h ↦ (π.centralizerHopfIdeal_le_ker_iff n).mpr fun B _ _ φ t ↦ ?_,
    fun h ↦ (conjugatesBy_iff _).mpr fun t ↦ ?_⟩
  · rw [commute_iff_eq, h.mapValue_mul_mapDomain, pointsMap_id, MonoidHom.id_apply]
  · rw [pointsMap_id, MonoidHom.id_apply]
    exact (commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π h _ t).eq

variable {π} in
/-- A point acts on `D(X)` through the identity of the character group if and only if it is a point
of the centralizer of `D(X)`. -/
theorem conjugatesBy_id_iff_mem_centralizerPointsSubgroup {A : CommAlgCat.{x} R}
    {n : WithConv (H →ₐ[R] A)} :
    π.ConjugatesBy n (.id X) ↔ n ∈ π.centralizerPointsSubgroup A := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
    conjugatesBy_id_iff_centralizerHopfIdeal_le_ker, AlgHom.toRingHom_eq_coe]

/-! ## Points over an algebra, by conjugation -/

/-- **A point `g` of `G` over an `R`-algebra `K` lies in the centralizer exactly when conjugation by
it fixes the base change of `π` to `K`**, that is, when `g` centralizes `D(X)_K → G_K`. -/
theorem mem_centralizerPointsSubgroup_iff_monoidAlgebraBaseChange_comp_eq {K : Type*} [CommRing K]
    [Algebra R K] (g : WithConv (H →ₐ[R] K)) :
    g ∈ centralizerPointsSubgroup π (.of R K) ↔
      (π.monoidAlgebraBaseChange K).comp (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := K) g)).toBialgHom = π.monoidAlgebraBaseChange K := by
  -- The points `g` and `π` of `G_K` with values in `K[X]`.
  let c : WithConv (K ⊗[R] H →ₐ[K] MonoidAlgebra K X) :=
    AlgHom.mapValue (Algebra.ofId K (MonoidAlgebra K X)) (AlgHom.baseChangePointsMulEquiv g)
  let ν : WithConv (K ⊗[R] H →ₐ[K] MonoidAlgebra K X) :=
    toConv (π.monoidAlgebraBaseChange K).toAlgHom
  have hconj : (π.monoidAlgebraBaseChange K).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := K) g)).toBialgHom = π.monoidAlgebraBaseChange K ↔
      Commute c ν := by
    have h : toConv ((π.monoidAlgebraBaseChange K).comp (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := K) g)).toBialgHom).toAlgHom = c * ν * c⁻¹ := by
      rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv, mapDomain_apply, comp_toAlgHom]
    rw [← (toConv_injective.comp coe_toAlgHom_injective).eq_iff, commute_iff_eq,
      ← mul_inv_eq_iff_eq_mul]
    exact Eq.congr_left h
  -- As points of `G` they are the images of `g` and `π` under `K ⊗[R] R[X] ≃ K[X]`.
  let e := MonoidAlgebra.scalarTensorBialgEquiv R K (G := X)
  let ψ : K ⊗[R] MonoidAlgebra R X →ₐ[R] MonoidAlgebra K X :=
    (e : K ⊗[R] MonoidAlgebra R X →ₐ[K] MonoidAlgebra K X).restrictScalars R
  let E := AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := H) (R := MonoidAlgebra K X)
  have hc : E (AlgHom.mapValue (ψ.comp Algebra.TensorProduct.includeLeft) g) = c := by
    refine ofConv_injective (Algebra.TensorProduct.ext' fun s x ↦ ?_)
    simp [E, c, ψ, e, Algebra.ofId_apply, MonoidAlgebra.one_def, MonoidAlgebra.coe_algebraMap]
  have hν : E (mapDomain π (toConv (ψ.comp Algebra.TensorProduct.includeRight))) = ν := by
    refine ofConv_injective (Algebra.TensorProduct.ext' fun s x ↦ ?_)
    simp [E, ν, ψ, e]
  rw [hconj, ← hc, ← hν, commute_map_iff E.injective,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker]
  exact centralizerHopfIdeal_le_ker_iff_commute_of_injective π g ψ (by simpa [ψ] using e.injective)

/-! ## Rational points -/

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
    ← centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq,
    ← conjugatesBy_id_iff_centralizerHopfIdeal_le_ker,
    conjugatesBy_id_iff_mem_centralizerPointsSubgroup (A := .of R R), inv_mem_iff,
    ← conjugatesBy_id_iff_mem_centralizerPointsSubgroup,
    conjugatesBy_id_iff_centralizerHopfIdeal_le_ker]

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

/-! ## The factorization through the centralizer -/

/-- The homomorphism `D(X) → Z_G(D(X))` through which the homomorphism `D(X) → G` with coordinate
map `π` factors, as the map induced by `π` on the coordinate ring of the centralizer. -/
noncomputable def toCentralizer :
    H ⧸ (centralizerHopfIdeal π).toIdeal →ₐc[R] MonoidAlgebra R X :=
  Bialgebra.Quotient.liftBialgHom _ π (centralizerHopfIdeal_toIdeal_le_ker π)

/-- `π.toCentralizer` sends the class of `h` to `π h`. -/
@[simp]
theorem toCentralizer_mk (h : H) :
    toCentralizer π (Ideal.Quotient.mk (centralizerHopfIdeal π).toIdeal h) = π h :=
  Bialgebra.Quotient.liftBialgHom_mk ..

/-- Composing `D(X) → Z_G(D(X))` with the inclusion of the centralizer gives `D(X) → G`. -/
@[simp]
theorem toCentralizer_comp_mkBialgHom :
    (toCentralizer π).comp (Bialgebra.Quotient.mkBialgHom (centralizerHopfIdeal π).toIdeal) = π :=
  Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..

/-- **`D(X)` is central in its centralizer.** -/
theorem isCentralPoint_toCentralizer :
    HopfAlgebra.IsCentralPoint (toConv (toCentralizer π).toAlgHom) := by
  let q := Bialgebra.Quotient.mkBialgHom (R := R) (centralizerHopfIdeal π).toIdeal
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  have hq : (centralizerHopfIdeal π).toIdeal ≤
      RingHom.ker ((mapDomain q h).ofConv : H →+* B) := fun x hx ↦ by
    simp [q, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 hx]
  have hc := commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π hq (.id R B) (toConv φ)
  have hφ : mapDomain π (toConv φ) =
      mapDomain q (AlgHom.mapValue φ (toConv (toCentralizer π).toAlgHom)) := by
    refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
    simp [q, AlgHom.mapValue_apply]
  rw [hφ, AlgHom.mapValue_id, MonoidHom.id_apply, commute_iff_eq, ← map_mul, ← map_mul] at hc
  exact (mapDomain_injective_of_surjective q (Bialgebra.Quotient.mkBialgHom_surjective _) hc).symm

/-! ## Composites `D(Y) → D(X) → G` -/

section Smaller

variable {Y : Type*} [CommGroup Y]

/-- An injective map of character groups does not change the centralizer of a composite
diagonalizable subgroup. -/
theorem centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_injective (f : X →* Y)
    (hf : Function.Injective f) :
    centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R f).comp π) =
      centralizerHopfIdeal π :=
  -- The restriction of coefficients along `f` is a linear left inverse.
  centralizerHopfIdeal_comp_eq_of_isPure π _ (LinearMap.isPure_of_comp_eq_id
    (TauCeti.MonoidAlgebra.comapDomainLinearMap_comp_mapDomainBialgHom f hf))

/-- Along a homomorphism `D(Y) → D(X)` given by `f : X →* Y`, the coefficients of a conjugation
defect are summed over the fibres of `f`. -/
private theorem tensorCoeffEquiv_centralizerDefect_mapDomainBialgHom_comp (f : X →* Y) (x : H) :
    Comodule.tensorCoeffEquiv R Y H
        (centralizerDefect ((MonoidAlgebra.mapDomainBialgHom R f).comp π) x) =
      Finsupp.mapDomain f (Comodule.tensorCoeffEquiv R X H (centralizerDefect π x)) := by
  let ψ := MonoidAlgebra.mapDomainBialgHom R f
  have hdef : centralizerDefect (ψ.comp π) x =
      Algebra.TensorProduct.map (AlgHom.id R H) ψ.toAlgHom (centralizerDefect π x) := by
    have hmap : Algebra.TensorProduct.map (AlgHom.id R H) (ψ.comp π).toAlgHom =
        (Algebra.TensorProduct.map (AlgHom.id R H) ψ.toAlgHom).comp
          (Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, BialgHom.comp_toAlgHom]
    rw [centralizerDefect_def, centralizerDefect_def, map_sub, hmap]
    simp
  rw [hdef]
  generalize centralizerDefect π x = z
  induction z with
  | add a b ha hb => simp only [map_add, ha, hb, Finsupp.mapDomain_add]
  | tmul h a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb, Finsupp.mapDomain_add]
    | single χ r => simp [ψ, Finsupp.mapDomain_single]

/-- **The centralizer of `D(X)` is the centralizer of a sufficiently general subgroup.** If `G` is
of finite type, there is a finite set `t` of nontrivial characters of `D(X)` with the following
property: a homomorphism `D(Y) → D(X)` along which no element of `t` becomes trivial does not change
the centralizer. -/
theorem exists_finite_forall_centralizerHopfIdeal_mapDomainBialgHom_comp_eq
    [Algebra.FiniteType R H] : ∃ t : Set X, t.Finite ∧ 1 ∉ t ∧
      ∀ {Y : Type y} [CommGroup Y] (f : X →* Y), (∀ χ ∈ t, f χ ≠ 1) →
        centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R f).comp π) =
          centralizerHopfIdeal π := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  -- The characters that occur in the conjugation defects of the generators form a finite set `F`. A
  -- homomorphism that is injective on `F` does not mix the coefficients.
  let c (x : H) : X →₀ H := Comodule.tensorCoeffEquiv R X H (centralizerDefect π x)
  let F : Set X := ⋃ x ∈ s, (c x).support
  have hF : F.Finite := s.finite_toSet.biUnion fun x _ ↦ (c x).support.finite_toSet
  refine ⟨Set.image2 (· / ·) F F \ {1}, (hF.image2 _ hF).sdiff, fun h ↦ h.2 rfl, fun {Y} _ f hf ↦
    le_antisymm (centralizerHopfIdeal_comp_le π _) ?_⟩
  have hinj : Set.InjOn f F := fun a ha b hb hab ↦ by
    by_contra hne
    exact hf (a / b) ⟨⟨a, ha, b, hb, rfl⟩, fun h ↦ hne (div_eq_one.mp h)⟩ (by simp [hab])
  let J := (centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R f).comp π)).toIdeal
  suffices h : (centralizerHopfIdeal π).toIdeal ≤ J from HopfIdeal.toIdeal_le_toIdeal.mp h
  have h := (centralizerHopfIdeal_le_ker_iff_forall_mem_centralizerCoefficient_eq_zero π hs
    (Ideal.Quotient.mkₐ R J)).mpr fun x hx χ ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ?_
  · rwa [Ideal.Quotient.mkₐ_ker] at h
  have hsub : ((c x).support : Set X) ⊆ F := Set.subset_biUnion_of_mem (u := fun x ↦
    ((c x).support : Set X)) hx
  have hc : centralizerCoefficient π x χ = c x χ := by
    rw [centralizerCoefficient_def, Comodule.tensorCoeffEquiv_apply]
  by_cases hχ : χ ∈ F
  · rw [hc, ← Finsupp.mapDomain_apply' F _ hsub hinj hχ,
      ← tensorCoeffEquiv_centralizerDefect_mapDomainBialgHom_comp, Comodule.tensorCoeffEquiv_apply,
      ← centralizerCoefficient_def]
    exact (centralizerHopfIdeal_toIdeal_eq_span_centralizerCoefficient _).ge
      (Ideal.subset_span ⟨(x, f χ), rfl⟩)
  · rw [hc, Finsupp.notMem_support_iff.mp fun h ↦ hχ (hsub h)]
    exact J.zero_mem

/-- Relabelling the characters by a small model of their group does not change the centralizer. -/
theorem centralizerHopfIdeal_mapDomainBialgHom_shrink_comp [Small.{y} X] :
    centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R
      (Shrink.mulEquiv.symm : X ≃* Shrink.{y} X).toMonoidHom).comp π) = centralizerHopfIdeal π :=
  centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_injective π _ Shrink.mulEquiv.symm.injective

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
