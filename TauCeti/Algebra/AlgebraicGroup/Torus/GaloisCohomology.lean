/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Inflation
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgClosedResidue
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue

/-!
# Continuous Galois cohomology of a torus over a field with surjective norms

Let `K` be the fraction field of a henselian discrete valuation ring with algebraically closed
residue field, for instance the maximal unramified extension of a nonarchimedean local field or its
completion. This file proves that `H¹(Gal(M/K), T(M))` is trivial for every torus `T` over `K` and
every Galois extension `M/K`, finite or infinite. For `M` a separable closure of `K` this says that
`H¹(K, T)` is trivial. It is the case of tori of a theorem of Steinberg, for perfect `K`, and of
Borel and Springer in general.

The statement for finite Galois extensions, in terms of cocycles, is
`TauCeti.torusCommHopfAlgProperty.exists_eq_inv_mul_mapValue_of_norm_surjective`. The general case
follows, because a continuous cocycle is inflated from a finite Galois extension.

As a consequence, let `L` be a normal extension of a field `K`, and suppose now that `L` is a
fraction field as above. Then the cohomology of a torus over `K` can be computed with `L`: inflation
from `Gal(L/K)` to the Galois group of a larger Galois extension is bijective.

## Main results

* `TauCeti.torusCommHopfAlgProperty.subsingleton_nonabelianH1_of_norm_surjective`: the cohomology
  of a torus is trivial if the norms of all finite Galois extensions are surjective.
* `TauCeti.torusCommHopfAlgProperty.subsingleton_nonabelianH1_of_isAlgClosed_residueField`: **the
  cohomology of a torus is trivial** over the fraction field of a henselian discrete valuation ring
  with algebraically closed residue field.
* `TauCeti.torusCommHopfAlgProperty.infl_bijective_of_isAlgClosed_residueField`: inflation from such
  a fraction field `L` is bijective.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, Theorem 1.9.
* A. Borel and T. A. Springer, *Rationality properties of linear algebraic groups II*, Tôhoku
  Math. J. 20 (1968), 443–497, §8.6.
* J.-P. Serre, *Galois Cohomology*, Chapter II, §3 and Chapter III, §2.
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.torusCommHopfAlgProperty

universe u

variable {K : Type u} [Field K] {T : FiniteTypeCommHopfAlgCat.{u, u} K}
  (hT : torusCommHopfAlgProperty K T)

include hT

/-- **The continuous Galois cohomology of a torus is trivial if norms are surjective.** Let `K` be a
field such that, for every finite Galois extension `F'/K`, the norm from `F'` to every intermediate
field is surjective. Then `H¹(Gal(M/K), T(M))` is trivial for every torus `T` over `K` and every
Galois extension `M/K`. -/
theorem subsingleton_nonabelianH1_of_norm_surjective
    (hN : ∀ (F' : Type u) [Field F'] [Algebra K F'] [FiniteDimensional K F'] [IsGalois K F']
      (F : IntermediateField K F'), Function.Surjective (Algebra.norm F : F' → F))
    (M : Type u) [Field M] [Algebra K M] [IsGalois K M] :
    Subsingleton (NonabelianH1 Gal(M/K) (GaloisPoints K T M)) := by
  refine GaloisPoints.subsingleton_nonabelianH1 fun F ↦ subsingleton_of_forall_eq 1 fun c ↦ ?_
  induction c using NonabelianH1.induction_on with | mk f =>
  obtain ⟨b, hb⟩ := hT.exists_eq_inv_mul_mapValue_of_norm_surjective hN
    (fun γ ↦ (GaloisPoints.equiv K T F).symm (f γ)) fun γ δ ↦ by
      rw [f.apply_mul, map_mul, GaloisPoints.equiv_symm_smul]
  refine NonabelianH1.mk_eq_one_iff.2 ⟨GaloisPoints.equiv K T F b, fun γ ↦ ?_⟩
  rw [GaloisPoints.smul_equiv, ← map_inv, ← map_mul, ← MulEquiv.symm_apply_eq]
  exact hb γ

/-- **The continuous Galois cohomology of a torus is trivial** over the fraction field `K` of a
henselian discrete valuation ring `R` with algebraically closed residue field: `H¹(Gal(M/K), T(M))`
is trivial for every Galois extension `M/K`. -/
theorem subsingleton_nonabelianH1_of_isAlgClosed_residueField
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (ResidueField R)] [Algebra R K] [IsFractionRing R K]
    (M : Type u) [Field M] [Algebra K M] [IsGalois K M] :
    Subsingleton (NonabelianH1 Gal(M/K) (GaloisPoints K T M)) :=
  hT.subsingleton_nonabelianH1_of_norm_surjective
    (fun F' _ _ _ _ F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower R K F F') M

/-- **Inflation from the fraction field `L` of a henselian discrete valuation ring with
algebraically closed residue field is bijective** for a torus `T` over a subfield `K` with `L/K`
normal: for every Galois extension `M/K` and every embedding `τ : L → M`, the inflation map
`H¹(Gal(L/K), T(L)) → H¹(Gal(M/K), T(M))` is bijective. -/
theorem infl_bijective_of_isAlgClosed_residueField {L M : Type u} [Field L] [Algebra K L]
    [Normal K L] [Field M] [Algebra K M] [IsGalois K M]
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (ResidueField R)] [Algebra R L] [IsFractionRing R L] (τ : L →ₐ[K] M) :
    Function.Bijective (GaloisPoints.infl T τ) := by
  let := τ.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun x ↦ (τ.commutes x).symm
  have : IsGalois L M := .tower_top_of_isGalois K L M
  have : Subsingleton (NonabelianH1 Gal(M/L) (GaloisPoints L (L ⊗[K] T) M)) :=
    (hT.baseChange L).subsingleton_nonabelianH1_of_isAlgClosed_residueField R M
  rw [GaloisPoints.infl_eq τ (IsScalarTower.toAlgHom K L M)]
  exact GaloisPoints.infl_bijective

end TauCeti.torusCommHopfAlgProperty
