/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.FieldTheory.GaloisCohomology.AlgClosedResidue
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue

/-!
# Vanishing of the first Galois cohomology of a torus over a field with surjective norms

Let `K` be the fraction field of a henselian discrete valuation ring with algebraically closed
residue field, for instance the maximal unramified extension of a nonarchimedean local field or its
completion. This file proves that `H¹(K, T) = 1` for every torus `T` over `K`, in the form of an
explicit statement about cocycles: for every finite Galois extension `L/K`, a map
`c : Gal(L/K) → T(L)` with `c (γ * δ) = c γ * γ(c δ)` has the form `c γ = b⁻¹ * γ(b)` for some
`b ∈ T(L)`. It is the case of tori of a theorem of Steinberg, for perfect `K`, and of Borel and
Springer in general, which treats every connected reductive group.

The only property of `K` that the argument uses is that the norm of every finite Galois extension
`M/K` to every intermediate field is surjective, and the theorems are first proved under this
hypothesis. If `T` splits over `L` with character group `X`, then `T(L) = Hom(X, Lˣ)`, and the
assertion is `TauCeti.exists_monoidHom_units_eq_inv_mul_smul_of_norm_surjective`. In general, let
`M` be a finite Galois extension of `K` that contains `L` and splits `T`. The inflation of a cocycle
to `Gal(M/K)` is the coboundary of some `b ∈ T(M)`, and `b` lies in `T(L)`.

## Main results

* `TauCeti.MultiplicativeType.exists_eq_inv_mul_mapValue_of_splitsOver_of_norm_surjective`,
  `TauCeti.MultiplicativeType.exists_eq_inv_mul_mapValue_of_splitsOver_of_isAlgClosed_residueField`:
  the theorem for an extension that splits the torus, not necessarily Galois. The first needs only
  that its automorphism group is finite, the second that its degree is finite.
* `TauCeti.torusCommHopfAlgProperty.exists_eq_inv_mul_mapValue_of_norm_surjective`: the theorem for
  every torus and every finite Galois extension, if the norms are surjective.
* `TauCeti.torusCommHopfAlgProperty.exists_eq_inv_mul_mapValue_of_isAlgClosed_residueField`: **the
  theorem for every torus and every finite Galois extension**, over the fraction field of a
  henselian discrete valuation ring with algebraically closed residue field.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, Theorem 1.9.
* A. Borel and T. A. Springer, *Rationality properties of linear algebraic groups II*, Tôhoku
  Math. J. 20 (1968), 443–497, §8.6.
* J.-P. Serre, *Galois Cohomology*, Chapter II, §3 and Chapter III, §2.
-/

public section

open IsLocalRing WithConv

namespace TauCeti

universe u

section SplitsOver

variable {K : Type*} {L H : Type u} [Field K] [Field L] [Algebra K L] [CommRing H]
  [HopfAlgebra K H]

/-- **Cocycles in the points of a split torus, for surjective norms.** Let `L/K` be an extension
with `Gal(L/K)` finite such that the norm from `L` to every intermediate field over which
`L` is Galois is surjective, and let `Spec H` be an affine group over `K` that splits over `L` and
whose group of characters over `L` is finitely generated and torsion-free. Then every `1`-cocycle of
`Gal(L/K)` in the `L`-points of `Spec H` is a coboundary. -/
theorem MultiplicativeType.exists_eq_inv_mul_mapValue_of_splitsOver_of_norm_surjective
    [Finite Gal(L/K)]
    (hN : ∀ F : IntermediateField K L, [IsGalois F L] →
      Function.Surjective (Algebra.norm F : L → F))
    (hsplit : SplitsOver K L H) [Group.FG (CharacterGroup K L H)]
    [IsMulTorsionFree (CharacterGroup K L H)] (c : Gal(L/K) → WithConv (H →ₐ[K] L))
    (hc : ∀ γ δ, c (γ * δ) = c γ * AlgHom.mapValue (γ : L →ₐ[K] L) (c δ)) :
    ∃ b : WithConv (H →ₐ[K] L), ∀ γ : Gal(L/K),
      c γ = b⁻¹ * AlgHom.mapValue (γ : L →ₐ[K] L) b := by
  let e := splitPointsMulEquiv L hsplit
  have he (γ : Gal(L/K)) (b : WithConv (H →ₐ[K] L)) (χ : CharacterGroup K L H) :
      e (AlgHom.mapValue (γ : L →ₐ[K] L) b) χ = γ • e b (γ⁻¹ • χ) := by
    rw [splitPointsMulEquiv_mapValue_algEquiv, MonoidHom.conjComp_apply_apply,
      MulDistribMulAction.toMulEquiv_symm_apply, ← AlgEquiv.smul_units_def]
  obtain ⟨b, hb⟩ := exists_monoidHom_units_eq_inv_mul_smul_of_norm_surjective hN
    (fun γ ↦ e (c γ)) fun γ δ χ ↦ by rw [hc, map_mul, mul_apply, he]
  refine ⟨e.symm b, fun γ ↦ e.injective (MonoidHom.ext fun χ ↦ ?_)⟩
  rw [map_mul, map_inv, mul_apply, inv_apply, he, e.apply_symm_apply, hb]

/-- **Cocycles in the points of a split torus.** Let `K` be the fraction field of a henselian
discrete valuation ring `R` with algebraically closed residue field, `L/K` a finite extension,
and `Spec H` an affine group over `K` that splits over `L` and whose group of characters over `L` is
finitely generated and torsion-free. Then every `1`-cocycle of `Gal(L/K)` in the `L`-points of
`Spec H` is a coboundary. -/
theorem MultiplicativeType.exists_eq_inv_mul_mapValue_of_splitsOver_of_isAlgClosed_residueField
    [FiniteDimensional K L] (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAlgClosed (ResidueField R)] [Algebra R K]
    [IsFractionRing R K] (hsplit : SplitsOver K L H)
    [Group.FG (CharacterGroup K L H)] [IsMulTorsionFree (CharacterGroup K L H)]
    (c : Gal(L/K) → WithConv (H →ₐ[K] L))
    (hc : ∀ γ δ, c (γ * δ) = c γ * AlgHom.mapValue (γ : L →ₐ[K] L) (c δ)) :
    ∃ b : WithConv (H →ₐ[K] L), ∀ γ : Gal(L/K),
      c γ = b⁻¹ * AlgHom.mapValue (γ : L →ₐ[K] L) b :=
  exists_eq_inv_mul_mapValue_of_splitsOver_of_norm_surjective
    (fun F _ ↦ norm_surjective_of_isAlgClosed_residueField_of_tower R K F L) hsplit c hc

end SplitsOver

variable {K : Type u} [Field K] {T : FiniteTypeCommHopfAlgCat.{u, u} K}
  (hT : torusCommHopfAlgProperty K T) {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]

include hT

/-- **The Galois cohomology of a torus vanishes in degree one if norms are surjective.** Let `K` be
a field such that, for every finite Galois extension `M/K`, the norm from `M` to every intermediate
field is surjective. For every finite Galois extension `L/K`, which need not split the torus `T`, a
map `c : Gal(L/K) → T(L)` with `c (γ * δ) = c γ * γ(c δ)` has the form `c γ = b⁻¹ * γ(b)`. -/
theorem torusCommHopfAlgProperty.exists_eq_inv_mul_mapValue_of_norm_surjective
    (hN : ∀ (M : Type u) [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
      (F : IntermediateField K M), Function.Surjective (Algebra.norm F : M → F))
    (c : Gal(L/K) → WithConv (T →ₐ[K] L))
    (hc : ∀ γ δ, c (γ * δ) = c γ * AlgHom.mapValue (γ : L →ₐ[K] L) (c δ)) :
    ∃ b : WithConv (T →ₐ[K] L), ∀ γ : Gal(L/K),
      c γ = b⁻¹ * AlgHom.mapValue (γ : L →ₐ[K] L) b := by
  -- `M` is a finite Galois extension of `K` that contains `L` and splits `T`.
  obtain ⟨E, hE⟩ := hT.exists_finiteGalois_split
  let i : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have : FiniteDimensional K i.fieldRange := i.toLinearMap.finiteDimensional_range
  have : IsGalois K i.fieldRange := .of_algEquiv (AlgEquiv.ofInjectiveField i)
  let M : IntermediateField K (AlgebraicClosure K) := i.fieldRange ⊔ E.toIntermediateField
  let : Algebra L M := ((IntermediateField.inclusion le_sup_left).comp i.rangeRestrict).toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun x ↦ Subtype.ext (i.commutes x).symm
  let : Algebra E M := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower K E M := .of_algebraMap_eq fun x ↦ rfl
  have : IsGalois L M := .tower_top_of_isGalois K L M
  have hTM := hT.baseChange M
  have : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := M) T) :=
    hTM.geometricallyReduced.isReduced
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.baseChange (K := M) T)) :=
    hTM.geometricallyConnected.connectedSpace
  have hsplitM : splitTorusCommHopfAlgProperty M (FiniteTypeCommHopfAlgCat.baseChange (K := M) T) :=
    (splitTorusCommHopfAlgProperty M).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := E) K M T) (hE.baseChange M)
  have hsplit : MultiplicativeType.SplitsOver K M T :=
    Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1
      ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).1 (hsplitM.groupLikeSpanned M _))
  have : Group.FG (MultiplicativeType.CharacterGroup K M T) :=
    GroupLike.instFGOfFiniteType (FiniteTypeCommHopfAlgCat.baseChange (K := M) T)
  have : IsMulTorsionFree (MultiplicativeType.CharacterGroup K M T) :=
    isMulTorsionFree_groupLike_of_isReduced_of_connectedSpace M
      (FiniteTypeCommHopfAlgCat.baseChange (K := M) T)
  refine GaloisPoints.exists_eq_inv_mul_mapValue_of_tower (M := M) c
    (MultiplicativeType.exists_eq_inv_mul_mapValue_of_splitsOver_of_norm_surjective
      (fun F _ ↦ hN M F) hsplit _ fun γ δ ↦ ?_)
  rw [map_mul, hc, map_mul, GaloisPoints.mapValue_toAlgHom_mapValue_restrictNormalHom]

/-- **The Galois cohomology of a torus vanishes in degree one**, over the fraction field `K` of a
henselian discrete valuation ring `R` with algebraically closed residue field. For every finite
Galois extension `L/K`, which need not split the torus `T`, a map `c : Gal(L/K) → T(L)` with
`c (γ * δ) = c γ * γ(c δ)` has the form `c γ = b⁻¹ * γ(b)`. -/
theorem torusCommHopfAlgProperty.exists_eq_inv_mul_mapValue_of_isAlgClosed_residueField
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAlgClosed (ResidueField R)] [Algebra R K]
    [IsFractionRing R K]
    (c : Gal(L/K) → WithConv (T →ₐ[K] L))
    (hc : ∀ γ δ, c (γ * δ) = c γ * AlgHom.mapValue (γ : L →ₐ[K] L) (c δ)) :
    ∃ b : WithConv (T →ₐ[K] L), ∀ γ : Gal(L/K),
      c γ = b⁻¹ * AlgHom.mapValue (γ : L →ₐ[K] L) b :=
  hT.exists_eq_inv_mul_mapValue_of_norm_surjective
    (fun M _ _ _ _ F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower R K F M) c hc

end TauCeti
