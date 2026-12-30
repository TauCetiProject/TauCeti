/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointSeparation

/-!
# Morphisms from their effect on geometric points

Let `O` be a domain over a commutative ring `R`, and let `H` be an `R`-algebra. A morphism
`Spec O → Spec H` gives a map from the `k`-valued points of `O` to those of `H` for every
algebraically closed field `k`. Conversely, let `φ` be a family of maps on points over algebraically
closed fields. It need not be natural in the field. Suppose instead that `φ` is *locally liftable*: for every point `p` of
`Spec O` over a local ring `A` there is a point `q` of `Spec H` over `A` such that `φ` sends each
specialization of `p` to the same specialization of `q`. Then `φ` comes from a unique morphism.

The image of the generic point is a point `y` of `Spec H` over an algebraic closure of the fraction
field `K` of `O`. Local liftability at the localization `O_𝔪` shows that `y` has coordinates in
`O_𝔪 ⊆ K`, for every maximal ideal `𝔪`. A domain is the intersection of these localizations, so `y`
has coordinates in `O`. Local liftability at the localization at the kernel of a point `O → k` then
shows that the morphism `y` induces `φ` at that point.

If `O` and `H` are bialgebras, each map `φ` is multiplicative, and `O ⊗ O` is reduced, then the
morphism is a homomorphism: the two maps `H → O ⊗ O` to be compared agree at every geometric point
of `O ⊗ O`.

This is how a homomorphism of split groups over `ℤ` is obtained from homomorphisms of abstract
groups over fields, when the points over local rings have generators whose images are known.

## Main results

* `TauCeti.existsUnique_algHom_of_forall_isAlgClosed`: a locally liftable family of maps on
  geometric points is induced by a unique morphism.
* `TauCeti.existsUnique_bialgHom_of_forall_isAlgClosed`: a locally liftable family of homomorphisms
  is induced by a unique homomorphism.

## References

* H. Matsumura, *Commutative Ring Theory*, Theorem 4.7, for a domain as the intersection of its
  localizations at maximal ideals.
-/

public section

open WithConv TensorProduct

universe u v w

namespace TauCeti

/-- The value of a locally liftable family at the geometric generic point is regular at every prime
`P`, and specializes correctly along every homomorphism from the localization at `P`. -/
private theorem exists_algHom_localization_atPrime {R : Type v} {O : Type u} {H : Type w}
    [CommRing R] [CommRing O] [IsDomain O] [Algebra R O] [Semiring H] [Algebra R H]
    (φ : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k], (O →ₐ[R] k) → (H →ₐ[R] k))
    (hφ : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [Algebra R A] (p : O →ₐ[R] A),
      ∃ q : H →ₐ[R] A, ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (g : A →ₐ[R] k),
        φ k (g.comp p) = g.comp q) (P : Ideal O) [P.IsPrime] :
    ∃ q : H →ₐ[R] Localization.AtPrime P,
      (∀ x, φ (AlgebraicClosure (FractionRing O)) (IsScalarTower.toAlgHom R O _) x =
        algebraMap (FractionRing O) _ (algebraMap (Localization.AtPrime P) _ (q x))) ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (g : Localization.AtPrime P →ₐ[R] k),
        φ k (g.comp (IsScalarTower.toAlgHom R O _)) = g.comp q := by
  let K := FractionRing O
  let L := AlgebraicClosure K
  obtain ⟨q, hq⟩ := hφ _ (IsScalarTower.toAlgHom R O (Localization.AtPrime P))
  have : IsScalarTower R (Localization.AtPrime P) K := .to₁₃₄ R O _ _
  let g : Localization.AtPrime P →ₐ[R] L :=
    (IsScalarTower.toAlgHom R K L).comp (IsScalarTower.toAlgHom R _ K)
  have hg : g.comp (IsScalarTower.toAlgHom R O (Localization.AtPrime P)) =
      IsScalarTower.toAlgHom R O L := AlgHom.ext fun a ↦ by
    simp [g, ← IsScalarTower.algebraMap_apply O]
  exact ⟨q, fun x ↦ DFunLike.congr_fun (hg ▸ hq L g) x, hq⟩

/-- **A locally liftable family of maps on geometric points is a morphism.** Let `O` be a domain
over `R`. For every algebraically closed field `k` let `φ k` be a map from the `k`-valued points of
`O` to those of `H`. Suppose that for every point `p` of `O` over a local ring `A` there is a point
`q` of `H` over `A` such that `φ` sends every specialization of `p` to the specialization of `q`.
Then `φ` is composition with a unique `R`-algebra homomorphism `H → O`. -/
theorem existsUnique_algHom_of_forall_isAlgClosed {R : Type v} {O : Type u} {H : Type w}
    [CommRing R] [CommRing O] [IsDomain O] [Algebra R O] [Semiring H] [Algebra R H]
    (φ : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k], (O →ₐ[R] k) → (H →ₐ[R] k))
    (hφ : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [Algebra R A] (p : O →ₐ[R] A),
      ∃ q : H →ₐ[R] A, ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (g : A →ₐ[R] k),
        φ k (g.comp p) = g.comp q) :
    ∃! f : H →ₐ[R] O, ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (p : O →ₐ[R] k),
      φ k p = p.comp f := by
  let K := FractionRing O
  let L := AlgebraicClosure K
  have hKL : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have key (P : Ideal O) [P.IsPrime] := exists_algHom_localization_atPrime φ hφ P
  obtain ⟨y, hyL⟩ : ∃ y : H →ₐ[R] K, ∀ x,
      φ L (IsScalarTower.toAlgHom R O L) x = algebraMap K L (y x) := by
    obtain ⟨q, hq, -⟩ := key ⊥
    have : IsScalarTower R (Localization.AtPrime (⊥ : Ideal O)) K := .to₁₃₄ R O _ _
    exact ⟨(IsScalarTower.toAlgHom R _ K).comp q, hq⟩
  have hy (x : H) : y x ∈ (IsScalarTower.toAlgHom R O K).range := by
    suffices y x ∈ (⊥ : Subalgebra O K) from Algebra.mem_bot.mp this
    rw [← MaximalSpectrum.iInf_localization_eq_bot O K, Algebra.mem_iInf]
    intro m
    obtain ⟨q, hq, -⟩ := key m.asIdeal
    obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj m.asIdeal.primeCompl (q x)
    refine ⟨n, d, d.property, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (m.asIdeal.primeCompl_le_nonZeroDivisors d.property)), hKL ((hyL x).symm.trans (hq x)),
      IsScalarTower.algebraMap_apply O (Localization.AtPrime m.asIdeal) K, ← map_mul, hd,
      ← IsScalarTower.algebraMap_apply]
  have hinj : Function.Injective (IsScalarTower.toAlgHom R O K) := IsFractionRing.injective O K
  let f : H →ₐ[R] O := (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp (y.codRestrict _ hy)
  have hf (x : H) : algebraMap O K (f x) = y x :=
    congrArg Subtype.val ((AlgEquiv.ofInjective _ hinj).apply_symm_apply ⟨y x, hy x⟩)
  refine ⟨f, fun k _ _ _ p ↦ ?_, fun g hg ↦ AlgHom.ext fun x ↦ hinj ?_⟩
  · let P : Ideal O := RingHom.ker (p : O →+* k)
    have hP : P.IsPrime := RingHom.ker_isPrime _
    obtain ⟨q, hq, hq'⟩ := key P
    have hu (s : P.primeCompl) : IsUnit (p s) := IsUnit.mk0 _ s.property
    let g : Localization.AtPrime P →ₐ[R] k := IsLocalization.liftAlgHom (f := p) hu
    have hg : g.comp (IsScalarTower.toAlgHom R O _) = p :=
      AlgHom.ext fun a ↦ IsLocalization.lift_eq _ a
    have hfq (x : H) : algebraMap O (Localization.AtPrime P) (f x) = q x := by
      apply IsFractionRing.injective (Localization.AtPrime P) K
      rw [← hKL ((hyL x).symm.trans (hq x)), ← hf, ← IsScalarTower.algebraMap_apply]
    calc φ k p = g.comp q := by rw [← hq', hg]
      _ = (g.comp (IsScalarTower.toAlgHom R O _)).comp f :=
        AlgHom.ext fun x ↦ congrArg g (hfq x).symm
      _ = p.comp f := by rw [hg]
  · apply hKL
    exact (DFunLike.congr_fun (hg L (IsScalarTower.toAlgHom R O L)) x).symm.trans <|
      (hyL x).trans (congrArg _ (hf x).symm)

/-- **A locally liftable family of homomorphisms on geometric points is a homomorphism.** Let `O` be
a domain and a bialgebra over `R` with `O ⊗ O` reduced. For every algebraically closed field `k` let
`φ k` be a homomorphism from the monoid of `k`-valued points of `O` to that of `H`. Suppose that for
every point `p` of `O` over a local ring `A` there is a point `q` of `H` over `A` such that `φ`
sends every specialization of `p` to the specialization of `q`. Then `φ` is induced by a unique
bialgebra homomorphism `H → O`. -/
theorem existsUnique_bialgHom_of_forall_isAlgClosed {R : Type v} {O : Type u} {H : Type w}
    [CommRing R] [CommRing O] [IsDomain O] [Bialgebra R O] [IsReduced (O ⊗[R] O)] [Semiring H]
    [Bialgebra R H]
    (φ : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k],
      WithConv (O →ₐ[R] k) →* WithConv (H →ₐ[R] k))
    (hφ : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [Algebra R A] (p : WithConv (O →ₐ[R] A)),
      ∃ q : WithConv (H →ₐ[R] A), ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k]
        (g : A →ₐ[R] k), φ k (AlgHom.mapValue g p) = AlgHom.mapValue g q) :
    ∃! f : H →ₐc[R] O, ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k]
      (p : WithConv (O →ₐ[R] k)), φ k p = f.mapDomain p := by
  obtain ⟨f, hf, hf'⟩ := existsUnique_algHom_of_forall_isAlgClosed (R := R) (O := O) (H := H)
    (fun k _ _ _ p ↦ (φ k (toConv p)).ofConv) fun A _ _ _ p ↦ by
      obtain ⟨q, hq⟩ := hφ A (toConv p)
      refine ⟨q.ofConv, fun k _ _ _ g ↦ ?_⟩
      simpa only [AlgHom.mapValue_apply] using congrArg ofConv (hq k g)
  let L := AlgebraicClosure (FractionRing O)
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R O, IsScalarTower.algebraMap_eq O (FractionRing O)]
    exact ((algebraMap (FractionRing O) L).injective.comp (IsFractionRing.injective O _)).comp
      (Bialgebra.algebraMap_injective O)
  have h1 : (Bialgebra.counitAlgHom R O).comp f = Bialgebra.counitAlgHom R H := by
    refine AlgHom.ext fun x ↦ hinj ?_
    have h := hf L (ofConv 1)
    rw [toConv_ofConv, map_one] at h
    exact (DFunLike.congr_fun h x).symm
  have h2 : (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom R H) =
      (Bialgebra.comulAlgHom R O).comp f := by
    -- The target is reduced, so it is enough to compare the two sides at every geometric point `g`.
    refine AlgHom.ext_of_forall_isAlgClosed fun k _ _ _ g ↦ ?_
    let p : WithConv (O →ₐ[R] k) := toConv (g.comp Algebra.TensorProduct.includeLeft)
    let q : WithConv (O →ₐ[R] k) := toConv (g.comp Algebra.TensorProduct.includeRight)
    have hpq : (Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map p.ofConv q.ofConv) = g :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [p, q, ← map_mul]
    have hpq' : (Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map (p.ofConv.comp f) (q.ofConv.comp f)) =
          g.comp (Algebra.TensorProduct.map f f) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [p, q, ← map_mul]
    have h := congrArg ofConv (map_mul (φ _) p q)
    rw [← toConv_ofConv (p * q), hf, AlgHom.convMul_def, AlgHom.convMul_def, ← toConv_ofConv p,
      hf, ← toConv_ofConv q, hf] at h
    simpa only [← AlgHom.comp_assoc, hpq, hpq'] using h.symm
  exact ⟨.ofAlgHom f h1 h2, fun k _ _ _ p ↦ ofConv_injective <| (hf k p.ofConv).trans <| by
    rw [BialgHom.mapDomain_apply]; rfl, fun g hg ↦ BialgHom.ext fun x ↦
      DFunLike.congr_fun (hf' g fun k _ _ _ p ↦ by rw [hg k, BialgHom.mapDomain_apply]) x⟩

end TauCeti
