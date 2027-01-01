/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.RingTheory.Norm.Units
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.FieldTheory.Galois.Trace

/-!
# The norm on the points of a commutative affine monoid

Let `T = Spec H` be a commutative affine monoid over a commutative semiring `R`, for instance a
commutative affine group. Let `L / K` be an extension of commutative semirings over `R` such that
the group `Gal(L/K)` of automorphisms of `L` over `K` is finite and `K` is its ring of invariants,
for instance a finite Galois extension of fields, or the extension of rings of integers of such an
extension of local fields. The product of the conjugates of a point `t ∈ T(L)` under `Gal(L/K)` is
invariant under `Gal(L/K)`, so it comes from a unique point of `T(K)`, the norm of `t`. This file
defines the norm `T(L) → T(K)` as a homomorphism and proves its functoriality. For the
multiplicative group and an extension of fields it is the norm `Lˣ → Kˣ`.

## Main definitions

* `TauCeti.galoisNorm`: the norm `T(L) → T(K)`.

## Main results

* `TauCeti.mapValue_galoisNorm`: in `T(L)`, the norm of `t` is the product of the conjugates of `t`.
* `WithConv.galoisNorm_mapValue_toAlgHom`,
  `WithConv.galoisNorm_mapValue_toAlgHom_eq_pow_finrank`: the norm of a point `b` of `T(K)` is the
  power of `b` whose exponent is the order of `Gal(L/K)`, which is `[L : K]` if `L` is a domain.
* `WithConv.galoisNorm_self`: the norm of the extension `K / K` is the identity.
* `AlgEquiv.galoisNorm_mapValue_algEquiv`, `AlgEquiv.galoisNorm_mapValue_gal`: compatibility with
  isomorphisms of extensions, and invariance under `Gal(L/K)`.
* `WithConv.galoisNorm_galoisNorm`: transitivity in a tower of domains.
* `BialgHom.galoisNorm_mapDomain`: naturality in `T`.
* `GroupLike.characterValue_galoisNorm`: the value of a character defined over `R` at the norm of a
  point is the norm of its value.
-/

public section

open AlgHom WithConv

namespace TauCeti

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Coalgebra.IsCocomm R H] (K : Type*) {L : Type*} [CommSemiring K] [CommSemiring L] [Algebra R K]
  [Algebra R L] [Algebra K L] [IsScalarTower R K L] [FaithfulSMul K L] [Fintype Gal(L/K)]
  [Algebra.IsInvariant K L Gal(L/K)]

/-- The product of the Galois conjugates of a point comes from a point with values in `K`. -/
private theorem prod_mapValue_mem_range (t : WithConv (H →ₐ[R] L)) :
    (∏ γ : Gal(L/K), mapValue (H := H) ((γ : L →ₐ[K] L).restrictScalars R)) t ∈
      Set.range (mapValue (H := H) (IsScalarTower.toAlgHom R K L)) := by
  rw [← MonoidHom.coe_mrange, SetLike.mem_coe, mem_mrange_mapValue_toAlgHom_iff]
  intro δ
  rw [_root_.prod_apply, map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft δ) _ _ fun γ ↦ ?_
  rw [mapValue_mapValue]
  exact congrArg (mapValue · t) (AlgHom.ext fun x ↦ by simp)

/-- **The norm on the points of a commutative affine monoid.** For a commutative affine monoid
`T = Spec H`, for instance a commutative affine group, and an extension `L / K` such that `Gal(L/K)`
is finite with ring of invariants `K`, for instance a finite Galois extension of fields, the norm
`T(L) → T(K)` sends `t` to the product of its conjugates under `Gal(L/K)`; see
`TauCeti.mapValue_galoisNorm`. -/
noncomputable def galoisNorm : WithConv (H →ₐ[R] L) →* WithConv (H →ₐ[R] K) :=
  (∏ γ : Gal(L/K), mapValue (H := H) ((γ : L →ₐ[K] L).restrictScalars R)).codLift
    (mapValue (IsScalarTower.toAlgHom R K L))
    (mapValue_injective (FaithfulSMul.algebraMap_injective K L)) (prod_mapValue_mem_range K)

/-- In `T(L)`, the norm of `t` is the product of the conjugates of `t`. -/
theorem mapValue_galoisNorm (t : WithConv (H →ₐ[R] L)) :
    mapValue (IsScalarTower.toAlgHom R K L) (galoisNorm K t) =
      ∏ γ : Gal(L/K), mapValue ((γ : L →ₐ[K] L).restrictScalars R) t := by
  rw [galoisNorm, MonoidHom.comp_codLift_apply, _root_.prod_apply]

/-- The lemma `TauCeti.mapValue_galoisNorm` in the form for `simp`, which unfolds
`AlgHom.mapValue`. -/
@[simp]
theorem toConv_toAlgHom_comp_galoisNorm (t : WithConv (H →ₐ[R] L)) :
    toConv ((IsScalarTower.toAlgHom R K L).comp (galoisNorm K t).ofConv) =
      ∏ γ : Gal(L/K), toConv (((γ : L →ₐ[K] L).restrictScalars R).comp t.ofConv) := by
  simpa only [mapValue_apply] using mapValue_galoisNorm K t

variable {K}

/-- The norm of a point `b` with values in `K` is the power of `b` whose exponent is the order of
`Gal(L/K)`. -/
theorem _root_.WithConv.galoisNorm_mapValue_toAlgHom (b : WithConv (H →ₐ[R] K)) :
    galoisNorm K (mapValue (IsScalarTower.toAlgHom R K L) b) = b ^ Fintype.card Gal(L/K) := by
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K L)
    (FaithfulSMul.algebraMap_injective K L) ?_
  rw [mapValue_galoisNorm, map_pow, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun γ _ ↦ (mem_mrange_mapValue_toAlgHom_iff K).1 ⟨b, rfl⟩ γ

/-- The lemma `WithConv.galoisNorm_mapValue_toAlgHom` in the form for `simp`, which unfolds
`AlgHom.mapValue`. -/
@[simp]
theorem _root_.AlgHom.galoisNorm_toConv_toAlgHom_comp (f : H →ₐ[R] K) :
    galoisNorm K (toConv ((IsScalarTower.toAlgHom R K L).comp f)) =
      toConv f ^ Fintype.card Gal(L/K) := by
  rw [← WithConv.galoisNorm_mapValue_toAlgHom (L := L), mapValue_apply, ofConv_toConv]

/-- The norm of the extension `K / K` is the identity. -/
@[simp]
theorem _root_.WithConv.galoisNorm_self [Fintype Gal(K/K)] [Algebra.IsInvariant K K Gal(K/K)]
    (b : WithConv (H →ₐ[R] K)) : galoisNorm K b = b := by
  simpa only [TauCeti.IsScalarTower.toAlgHom_self, mapValue_id, MonoidHom.id_apply,
    Fintype.card_eq_one_iff_nonempty_unique.2 ⟨Unique.mk' Gal(K/K)⟩, pow_one]
    using WithConv.galoisNorm_mapValue_toAlgHom (L := K) b

/-- **The norm is compatible with isomorphisms of extensions.** Let `σ : K ≃ K'` and `φ : L ≃ L'` be
compatible isomorphisms of extensions `L / K` and `L' / K'` for which the norm is defined. The norm
of `φ(t)` is the image under `σ` of the norm of `t`. -/
theorem _root_.AlgEquiv.galoisNorm_mapValue_algEquiv {K' L' : Type*} [CommSemiring K']
    [CommSemiring L'] [Algebra R K'] [Algebra R L'] [Algebra K' L'] [IsScalarTower R K' L']
    [FaithfulSMul K' L'] [Fintype Gal(L'/K')] [Algebra.IsInvariant K' L' Gal(L'/K')]
    (σ : K ≃ₐ[R] K') (φ : L ≃ₐ[R] L')
    (h : ∀ x, φ (algebraMap K L x) = algebraMap K' L' (σ x)) (t : WithConv (H →ₐ[R] L)) :
    galoisNorm K' (mapValue (φ : L →ₐ[R] L') t) = mapValue (σ : K →ₐ[R] K') (galoisNorm K t) := by
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K' L')
    (FaithfulSMul.algebraMap_injective K' L') ?_
  have h' : (φ : L →ₐ[R] L').comp (IsScalarTower.toAlgHom R K L) =
    (IsScalarTower.toAlgHom R K' L').comp (σ : K →ₐ[R] K') :=
    AlgHom.ext fun x ↦ by simpa using h x
  rw [mapValue_galoisNorm, mapValue_mapValue, ← h', ← mapValue_mapValue, mapValue_galoisNorm,
    map_prod]
  refine (Fintype.prod_equiv (RingEquiv.algAutCongr σ.toRingEquiv φ.toRingEquiv h).toEquiv _ _
    fun γ ↦ ?_).symm
  rw [mapValue_mapValue, mapValue_mapValue]
  exact congrArg (mapValue · t) (AlgHom.ext fun x ↦ by simp)

/-- The norm is invariant under the Galois group. -/
theorem _root_.AlgEquiv.galoisNorm_mapValue_gal (γ : Gal(L/K)) (t : WithConv (H →ₐ[R] L)) :
    galoisNorm K (mapValue ((γ : L →ₐ[K] L).restrictScalars R) t) = galoisNorm K t := by
  rw [← AlgEquiv.toAlgHom_restrictScalars,
    AlgEquiv.galoisNorm_mapValue_algEquiv .refl (γ.restrictScalars R) fun x ↦ by simp,
    AlgEquiv.refl_toAlgHom, mapValue_id, MonoidHom.id_apply]

/-- The lemma `AlgEquiv.galoisNorm_mapValue_gal` in the form for `simp`, which unfolds
`AlgHom.mapValue`. -/
@[simp]
theorem _root_.AlgEquiv.galoisNorm_toConv_gal_comp (γ : Gal(L/K)) (f : H →ₐ[R] L) :
    galoisNorm K (toConv (((γ : L →ₐ[K] L).restrictScalars R).comp f)) =
      galoisNorm K (toConv f) := by
  rw [← AlgEquiv.galoisNorm_mapValue_gal γ (toConv f), mapValue_apply, ofConv_toConv]

/-- **Naturality in `T`.** For a morphism `φ : H →ₐc[R] H'` of coordinate rings, that is, a
homomorphism of monoids from `Spec H'` to `Spec H`, the norm of the image of a point is the image of
its norm. -/
theorem _root_.BialgHom.galoisNorm_mapDomain {H' : Type*} [Semiring H'] [Bialgebra R H']
    [Coalgebra.IsCocomm R H'] (φ : H →ₐc[R] H') (t : WithConv (H' →ₐ[R] L)) :
    galoisNorm K (BialgHom.mapDomain φ t) = BialgHom.mapDomain φ (galoisNorm K t) := by
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K L)
    (FaithfulSMul.algebraMap_injective K L) ?_
  rw [mapValue_galoisNorm, ← BialgHom.mapDomain_mapValue_apply, mapValue_galoisNorm, map_prod]
  exact Finset.prod_congr rfl fun γ _ ↦ (BialgHom.mapDomain_mapValue_apply ..).symm

/-- The lemma `BialgHom.galoisNorm_mapDomain` in the form for `simp`, which unfolds
`BialgHom.mapDomain`. -/
@[simp]
theorem _root_.BialgHom.galoisNorm_toConv_comp {H' : Type*} [Semiring H'] [Bialgebra R H']
    [Coalgebra.IsCocomm R H'] (φ : H →ₐc[R] H') (f : H' →ₐ[R] L) :
    galoisNorm K (toConv (f.comp (φ : H →ₐ[R] H'))) =
      toConv ((galoisNorm K (toConv f)).ofConv.comp (φ : H →ₐ[R] H')) := by
  simpa only [BialgHom.mapDomain_apply, ofConv_toConv] using
    BialgHom.galoisNorm_mapDomain (K := K) φ (toConv f)

section Domain

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra R K] [Algebra R L] [Algebra K L]
  [IsScalarTower R K L] [FaithfulSMul K L] [Fintype Gal(L/K)] [IsGaloisGroup Gal(L/K) K L]

/-- If `L` is a domain, for instance for a finite Galois extension of fields or for the extension of
rings of integers of such an extension of local fields, the norm of a point `b` with values in `K`
is the power `b ^ [L : K]`. -/
theorem _root_.WithConv.galoisNorm_mapValue_toAlgHom_eq_pow_finrank [IsDomain L]
    (b : WithConv (H →ₐ[R] K)) :
    galoisNorm K (mapValue (IsScalarTower.toAlgHom R K L) b) = b ^ Module.finrank K L := by
  rw [WithConv.galoisNorm_mapValue_toAlgHom, ← IsGaloisGroup.card_eq_finrank' Gal(L/K) K L,
    Nat.card_eq_fintype_card]

/-- **Transitivity of the norm** in a tower `M / L / K` of domains, for instance of finite Galois
extensions of fields. -/
@[simp]
theorem _root_.WithConv.galoisNorm_galoisNorm {M : Type*} [CommRing M] [IsDomain M] [Algebra R M]
    [Algebra K M] [Algebra L M] [IsScalarTower R K M] [IsScalarTower R L M] [IsScalarTower K L M]
    [FaithfulSMul K M] [FaithfulSMul L M] [Fintype Gal(M/K)] [Fintype Gal(M/L)]
    [IsGaloisGroup Gal(M/K) K M] [Algebra.IsInvariant L M Gal(M/L)] (t : WithConv (H →ₐ[R] M)) :
    galoisNorm K (galoisNorm L t) = galoisNorm K t := by
  classical
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K M)
    (FaithfulSMul.algebraMap_injective K M) ?_
  have h : IsScalarTower.toAlgHom R K M =
    (IsScalarTower.toAlgHom R L M).comp (IsScalarTower.toAlgHom R K L) :=
    AlgHom.ext fun x ↦ by simp [← IsScalarTower.algebraMap_apply K L M]
  -- the restriction `Gal(M/K) → Gal(L/K)`
  let f := IsGaloisGroup.restrictHom Gal(M/K) Gal(L/K) K L M
  have hf (g : Gal(M/K)) (x : L) : algebraMap L M (f g x) = g (algebraMap L M x) := by
    simpa only [AlgEquiv.smul_def] using
      IsGaloisGroup.algebraMap_restrictHom_smul Gal(M/K) Gal(L/K) K L M g x
  rw [mapValue_galoisNorm, h, ← mapValue_mapValue, mapValue_galoisNorm, map_prod,
    ← Finset.prod_fiberwise _ f]
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  obtain ⟨g, hg⟩ := IsGaloisGroup.restrictHom_surjective Gal(M/K) Gal(L/K) K L M γ
  have h' : (IsScalarTower.toAlgHom R L M).comp ((γ : L →ₐ[K] L).restrictScalars R) =
      ((g : M →ₐ[K] M).restrictScalars R).comp (IsScalarTower.toAlgHom R L M) :=
    AlgHom.ext fun x ↦ by simp [← hg, f, hf]
  rw [mapValue_mapValue, h', ← mapValue_mapValue, mapValue_galoisNorm, map_prod,
    MonoidHom.prod_fiber_eq_prod_mul_restrictScalars f hf hg]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [mapValue_mapValue]
  exact congrArg (mapValue · t) (AlgHom.ext fun x ↦ by simp)

/-- **Characters commute with norms.** For a free extension `L / K` of domains with finite Galois
group, for instance a finite Galois extension of fields, the value of a character `χ` defined over
`R` at the norm of a point `t` is the norm of its value at `t`. -/
@[simp]
theorem _root_.GroupLike.characterValue_galoisNorm {H : Type*} [Semiring H] [HopfAlgebra R H]
    [Coalgebra.IsCocomm R H] [IsDomain L] [Module.Free K L] (χ : GroupLike R H)
    (t : WithConv (H →ₐ[R] L)) :
    χ.characterValue K (galoisNorm K t) = Algebra.normUnits K (χ.characterValue L t) := by
  refine Units.ext (FaithfulSMul.algebraMap_injective K L ?_)
  have h := congrArg (fun s ↦ (χ.characterValue L s : L)) (mapValue_galoisNorm K t)
  simp only [map_prod, Units.coe_prod, GroupLike.characterValue_mapValue, Units.coe_map] at h
  rw [Algebra.coe_normUnits, IsGaloisGroup.algebraMap_norm_eq_prod Gal(L/K)]
  simpa using h

end Domain

end TauCeti
