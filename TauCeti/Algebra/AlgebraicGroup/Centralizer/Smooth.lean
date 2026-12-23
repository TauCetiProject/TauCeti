/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Adjoint
import TauCeti.RingTheory.Smooth.QuotientLift

/-!
# Smooth centralizers and equivariant retractions of the differential

Let `G = Spec H` be a smooth affine group over a field `k`, and let `ρ : G → GL_n` be a
representation whose differential has a `G`-equivariant retraction `p : Lie(GL_n) → Lie(G)`. This
file proves that the scheme-theoretic centralizer in `G` of each closed subgroup is smooth. For
`G = GL_n` the retraction is the identity, so all centralizers in `GL_n` are smooth.

This hypothesis generalizes the *reductive pairs* `(GL_n, G)` of Richardson. There `G` is a
reductive closed subgroup of `GL_n`, and `Lie(G)` is a `G`-equivariant direct summand of
`Lie(GL_n)`. Here `ρ` need not be a closed immersion, `G` need not be reductive or connected, and
the field need not be algebraically closed.

The centralizers are those of homomorphisms `L → G` with coordinate map `π : H →ₐc[k] C`. The
centralizer of a closed subgroup with Hopf ideal `J` is the case of the quotient map
`Bialgebra.Quotient.mkBialgHom J.toIdeal`.

The passage from `GL_n` to `G` holds for each homomorphism `G → G'` of affine groups over a
commutative ring, and the retraction only has to be equivariant for `L`.

## Main results

* `TauCeti.GeneralLinear.formallySmooth_quotient_centralizerHopfIdeal`: over a field, the
  centralizer of each homomorphism `L → GL_n` is formally smooth.
* `BialgHom.formallySmooth_quotient_centralizerHopfIdeal_of_retraction`: let `G → G'` be a
  homomorphism whose differential has an `L`-equivariant retraction. If `G` and the centralizer of
  `L` in `G'` are formally smooth, then the centralizer of `L` in `G` is formally smooth.
* `BialgHom.smooth_quotient_centralizerHopfIdeal_of_retraction`: over a field, all
  centralizers in a smooth group `G` are smooth if the differential of a representation `G → GL_n`
  has a `G`-equivariant retraction.

## References

* R. W. Richardson, *Conjugacy classes in Lie algebras and algebraic groups*, Ann. of Math. 86
  (1967).
* M. Bate, B. Martin, G. Röhrle, R. Tange, *Complete reducibility and separability*, Trans. Amer.
  Math. Soc. 362 (2010), §3.
* G. Böckle, M. Harris, C. Khare, J. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, Acta Math. 223 (2019), §3.1.
-/

public section

open TensorProduct WithConv

universe u v w x

/-! ## The general linear group -/

namespace TauCeti.GeneralLinear

open BialgHom

variable {k : Type u} [Field k] {n : ℕ} {C : Type w} [CommRing C] [Bialgebra k C]

/-- The linear equations of the centralizer in `GL_n`: a point with matrix `M` centralizes `L`
exactly when `M` commutes with the matrix of `π`, in matrices over `A ⊗[k] C`. -/
private theorem centralizerHopfIdeal_le_ker_iff_sum_tmul (π : coordinateHopfAlgebra k n →ₐc[k] C)
    {A : Type*} [CommRing A] [Algebra k A] (a : WithConv (coordinateHopfAlgebra k n →ₐ[k] A)) :
    (centralizerHopfIdeal π).toIdeal ≤
        RingHom.ker (a.ofConv : coordinateHopfAlgebra k n →+* A) ↔
      ∀ i j,
        ∑ l, (pointsMulEquiv n a).val i l ⊗ₜ[k] (pointsMulEquiv n (toConv π.toAlgHom)).val l j =
        ∑ l, (pointsMulEquiv n a).val l j ⊗ₜ[k] (pointsMulEquiv n (toConv π.toAlgHom)).val i l := by
  have hπ (f : C →ₐ[k] A ⊗[k] C) :
      mapDomain π (toConv f) = AlgHom.mapValue f (toConv π.toAlgHom) := by
    rw [mapDomain_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv]
  rw [centralizerHopfIdeal_le_ker_iff_commute_of_injective π a (AlgHom.id k _)
    Function.injective_id, commute_iff_eq, ← (pointsMulEquiv n).injective.eq_iff, map_mul,
    map_mul, hπ, pointsMulEquiv_mapValue, pointsMulEquiv_mapValue, Units.ext_iff,
    ← Matrix.ext_iff]
  simp [Matrix.mul_apply]

/-- **Centralizers in `GL_n` are formally smooth.** Over a field, the scheme-theoretic centralizer
of each homomorphism from an affine group to `GL_n`, for example of each closed subgroup, is
formally smooth. -/
theorem formallySmooth_quotient_centralizerHopfIdeal (π : coordinateHopfAlgebra k n →ₐc[k] C) :
    Algebra.FormallySmooth k
      (coordinateHopfAlgebra k n ⧸ (centralizerHopfIdeal π).toIdeal) := by
  refine .quotient_of_forall_exists_le_ker_comp_eq fun B _ _ I hI g₀ hg₀ ↦ ?_
  -- A `k`-linear section of `B → B ⧸ I` lifts the matrix of the point entry by entry.
  obtain ⟨σ, hσ⟩ := (Ideal.Quotient.mkₐ k I).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective k I))
  set M₀ : Matrix (Fin n) (Fin n) (B ⧸ I) := (pointsMulEquiv n (toConv g₀)).val with hM₀
  have hM : (Ideal.Quotient.mk I).mapMatrix (M₀.map σ) = M₀ := by
    ext i j
    exact LinearMap.congr_fun hσ (M₀ i j)
  have hunit : IsUnit (M₀.map σ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩,
      RingHom.map_det, hM]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (pointsMulEquiv n (toConv g₀)).isUnit
  obtain ⟨m, hm⟩ := hunit
  refine ⟨((pointsMulEquiv n).symm m).ofConv, ?_, ?_⟩
  · -- The section keeps the linear equations of the centralizer.
    refine (centralizerHopfIdeal_le_ker_iff_sum_tmul π ((pointsMulEquiv n).symm m)).mpr
      fun i j ↦ ?_
    have h := congrArg (σ.rTensor C)
      ((centralizerHopfIdeal_le_ker_iff_sum_tmul π (toConv g₀)).mp hg₀ i j)
    simp only [map_sum, LinearMap.rTensor_tmul] at h
    rw [MulEquiv.apply_symm_apply, hm]
    exact h
  · refine toConv_injective ((pointsMulEquiv n).injective ?_)
    rw [← AlgHom.mapValue_apply, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
    refine Units.ext ?_
    rw [← hM₀, ← hM, ← hm]
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, Ideal.Quotient.mkₐ_eq_mk,
      RingHom.mapMatrix_apply, Matrix.map_apply]

end TauCeti.GeneralLinear

/-! ## The passage to a subgroup with an equivariant splitting -/

namespace TauCeti.HopfAlgebra

open TauCeti.Bialgebra Derivation

section Correction

variable {R : Type u} {H' : Type v} {H : Type w} {A : Type x} [CommRing R]
  [CommRing H'] [_root_.HopfAlgebra R H'] [CommRing H] [_root_.HopfAlgebra R H]
  [CommRing A] [Algebra R A] {I : Ideal A} (hI : I * I ≤ ⊥)
  (s : CotangentSpace R H →ₗ[R] CotangentSpace R H')
  [Module.Finite R (CotangentSpace R H')] [Module.Projective R (CotangentSpace R H')]
  [Module.Finite R (CotangentSpace R H)] [Module.Projective R (CotangentSpace R H)]

attribute [local instance] adjointComodule

/-- **Correction of a lift.** Let `g` and `h` be points of `G` and `G'` over `A` with the same image
in `G'(A ⧸ I)`. Let `γ` be a point of `G` over an extension `B` of `A` such that the image of `h`
commutes with the image of `γ` in `G'(B)`, and `g` commutes with `γ` modulo `J`. If the transpose of
`s` is a retraction that intertwines the adjoint actions of `γ`, then a point `x` over the identity
of `G(A ⧸ I)` exists such that `x * g` commutes with `γ`. -/
private theorem exists_mem_congruenceSubgroup_commute_mul {B : Type*} [CommRing B] [Algebra R B]
    {J : Ideal B} (hI : I * I ≤ ⊥) (hJ : J * J ≤ ⊥) (f : A →ₐ[R] B) (hf : I ≤ J.comap f)
    (φ : H' →ₐc[R] H) (hs : cotangentSpaceMap φ ∘ₗ s = LinearMap.id) (γ : WithConv (H →ₐ[R] B))
    (hγ : ∀ z, s.dualMap.baseChange B (Comodule.endOfPoint (Module.Dual R (CotangentSpace R H'))
      (BialgHom.mapDomain φ γ).ofConv z) =
        Comodule.endOfPoint (Module.Dual R (CotangentSpace R H)) γ.ofConv
          (s.dualMap.baseChange B z))
    (g : WithConv (H →ₐ[R] A)) (h : WithConv (H' →ₐ[R] A))
    (hgh : AlgHom.mapValue (Ideal.Quotient.mkₐ R I) h =
      AlgHom.mapValue (Ideal.Quotient.mkₐ R I) (BialgHom.mapDomain φ g))
    (hh : Commute (AlgHom.mapValue f h) (BialgHom.mapDomain φ γ))
    (hg : Commute (AlgHom.mapValue (Ideal.Quotient.mkₐ R J) (AlgHom.mapValue f g))
      (AlgHom.mapValue (Ideal.Quotient.mkₐ R J) γ)) :
    ∃ x ∈ congruenceSubgroup R H I, Commute (AlgHom.mapValue f (x * g)) γ := by
  -- The difference of `h` and `g` in `G'`, and the commutator of `g` and `γ` in `G`.
  let y : congruenceSubgroup R H' I := ⟨h * (BialgHom.mapDomain φ g)⁻¹, by
    rw [mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_inv, hgh, mul_inv_cancel]⟩
  let δ : congruenceSubgroup R H J :=
    ⟨AlgHom.mapValue f g * γ * (AlgHom.mapValue f g)⁻¹ * γ⁻¹, by
      rw [mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact mul_inv_eq_one.mpr (mul_inv_eq_of_eq_mul hg.eq)⟩
  let y' : congruenceSubgroup R H' J :=
    ⟨AlgHom.mapValue f y.val, congruenceSubgroup_le_comap_mapValue f hf y.property⟩
  let δ' : congruenceSubgroup R H' J :=
    ⟨BialgHom.mapDomain φ δ.val, congruenceSubgroup_le_comap_mapDomain φ J δ.property⟩
  have hy' : y' * δ' = MulAut.conjNormal (BialgHom.mapDomain φ γ) y' := by
    refine Subtype.ext ?_
    simp only [y', δ', δ, y, Subgroup.coe_mul, MulAut.conjNormal_apply, map_mul, map_inv,
      BialgHom.mapDomain_mapValue_apply, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc, hh.eq, mul_assoc]
  -- Apply the retraction. This gives the same relation in `G`.
  have hconj := congruenceSubgroupMapOfCotangent_conjNormal hJ s (BialgHom.mapDomain φ γ) γ hγ y'
  rw [← hy', map_mul, congruenceSubgroupMapOfCotangent_mapDomain hJ s φ hs δ δ' rfl] at hconj
  have hrel := congrArg Subtype.val hconj
  rw [Subgroup.coe_mul, MulAut.conjNormal_apply,
    congruenceSubgroupMapOfCotangent_mapValue hI s hJ f y y' rfl] at hrel
  refine ⟨(congruenceSubgroupMapOfCotangent hI s y).val,
    (congruenceSubgroupMapOfCotangent hI s y).property, ?_⟩
  rw [commute_iff_eq, map_mul]
  apply mul_right_cancel (b := (AlgHom.mapValue f g)⁻¹ * γ⁻¹)
  simp only [δ] at hrel
  simpa only [mul_assoc, mul_inv_cancel_left] using hrel

end Correction

end TauCeti.HopfAlgebra

namespace BialgHom

open TauCeti TauCeti.HopfAlgebra TauCeti.Bialgebra Derivation

attribute [local instance] adjointComodule

section Retraction

variable {R : Type u} {H' : Type v} {H : Type w} {C : Type x} [CommRing R]
  [CommRing H'] [HopfAlgebra R H'] [CommRing H] [HopfAlgebra R H] [CommRing C] [Bialgebra R C]
  [Module.Projective R C]
  [Module.Finite R (CotangentSpace R H')] [Module.Projective R (CotangentSpace R H')]
  [Module.Finite R (CotangentSpace R H)]

omit [Module.Finite R (CotangentSpace R H)] in
/-- A retraction of the differential of `φ` is the transpose of a section of its cotangent map. -/
private theorem exists_dualMap_eq_of_comp_dualCotangentMap_eq_id
    [Module.Projective R (CotangentSpace R H)] (φ : H' →ₐc[R] H)
    (p : Module.Dual R (CotangentSpace R H') →ₗ[R] Module.Dual R (CotangentSpace R H))
    (hp : p ∘ₗ dualCotangentMap φ = LinearMap.id) :
    ∃ s : CotangentSpace R H →ₗ[R] CotangentSpace R H',
      s.dualMap = p ∧ cotangentSpaceMap φ ∘ₗ s = LinearMap.id := by
  obtain ⟨s, rfl⟩ : ∃ s : CotangentSpace R H →ₗ[R] CotangentSpace R H', s.dualMap = p :=
    ⟨(Module.evalEquiv R _).symm.toLinearMap ∘ₗ p.dualMap ∘ₗ Module.Dual.eval R _, by ext; simp⟩
  refine ⟨s, rfl, LinearMap.ext fun c ↦ sub_eq_zero.mp
    ((Module.forall_dual_apply_eq_zero_iff R _).mp fun f ↦ ?_)⟩
  obtain ⟨a, ha⟩ := cotangentMap_surjective R H' (s c)
  have h := LinearMap.congr_fun (LinearMap.congr_fun hp f) c
  rw [LinearMap.comp_apply, LinearMap.dualMap_apply, ← ha,
    dualCotangentMap_apply_cotangentMap] at h
  rw [map_sub, sub_eq_zero, LinearMap.comp_apply, ← ha, cotangentSpaceMap_cotangentMap]
  exact h

/-- **Smoothness of centralizers passes to subgroups with an equivariant splitting.** Let
`φ : H' →ₐc[R] H` and `π : H →ₐc[R] C` be the coordinate maps of homomorphisms `G → G'` and `L → G`
of affine groups. Let `p : Lie(G') → Lie(G)` be a retraction of the differential of `G → G'` that is
equivariant for the adjoint actions of `L`. If `G` and the centralizer of `L` in `G'` are formally
smooth, then the centralizer of `L` in `G` is formally smooth. -/
theorem formallySmooth_quotient_centralizerHopfIdeal_of_retraction [Algebra.FormallySmooth R H]
    (φ : H' →ₐc[R] H) (π : H →ₐc[R] C)
    [Algebra.FormallySmooth R (H' ⧸ (centralizerHopfIdeal (π.comp φ)).toIdeal)]
    (p : Module.Dual R (CotangentSpace R H') →ₗ[R] Module.Dual R (CotangentSpace R H))
    (hp : p ∘ₗ dualCotangentMap φ = LinearMap.id)
    (hpπ : ∀ ξ, TensorProduct.map p (π.comp φ).toAlgHom.toLinearMap (Comodule.coact ξ) =
      π.toAlgHom.toLinearMap.lTensor _ (Comodule.coact (p ξ))) :
    Algebra.FormallySmooth R (H ⧸ (centralizerHopfIdeal π).toIdeal) := by
  obtain ⟨s, rfl, hs⟩ := exists_dualMap_eq_of_comp_dualCotangentMap_eq_id φ p hp
  refine .quotient_of_forall_exists_le_ker_comp_eq fun B _ _ I hI g₀ hg₀ ↦ ?_
  have hI' : I * I ≤ ⊥ := by rw [← pow_two, hI]
  -- Lift the point `g₀` of the centralizer to a point `g` of `G` and to a point `h` of the
  -- centralizer in `G'`.
  obtain ⟨g, rfl⟩ := Algebra.FormallySmooth.comp_surjective R H I hI g₀
  obtain ⟨h, hhZ, hh⟩ := Algebra.FormallySmooth.exists_le_ker_comp_eq
    (Z := (centralizerHopfIdeal (π.comp φ)).toIdeal) hI
    (mapDomain φ (toConv ((Ideal.Quotient.mkₐ R I).comp g))).ofConv (by
      have h := ((centralizerHopfIdeal_le_ker_iff_commute_of_injective π
        (toConv ((Ideal.Quotient.mkₐ R I).comp g)) (AlgHom.id R _)
        Function.injective_id).mp hg₀).map (mapDomain φ)
      rw [mapDomain_mapValue_apply] at h
      rwa [centralizerHopfIdeal_le_ker_iff_commute_of_injective (π.comp φ) _ (AlgHom.id R _)
        Function.injective_id, mapDomain_comp, MonoidHom.comp_apply])
  -- The universal point of `L` has values in `B ⊗[R] C`.
  let i : B →ₐ[R] B ⊗[R] C := Algebra.TensorProduct.includeLeft
  let t : WithConv (C →ₐ[R] B ⊗[R] C) := toConv Algebra.TensorProduct.includeRight
  let J : Ideal (B ⊗[R] C) := I.map i
  have hJ : J * J ≤ ⊥ := by
    rw [← Ideal.map_mul]
    exact (Ideal.map_mono hI').trans_eq Ideal.map_bot
  obtain ⟨x, hx, hxg⟩ := exists_mem_congruenceSubgroup_commute_mul s hI' hJ i Ideal.le_comap_map φ
    hs (mapDomain π t) (fun z ↦ by
      -- `s.dualMap` is equivariant for `L`, so it intertwines the actions of the points of `L`.
      simpa only [mapDomain_apply, ofConv_toConv, AlgHom.comp_assoc, comp_toAlgHom,
        LinearMap.comp_apply] using LinearMap.congr_fun
          (Comodule.baseChange_comp_endOfPoint_comp_of_coact s.dualMap (π.comp φ).toAlgHom
            π.toAlgHom hpπ t.ofConv) z) (toConv g) (toConv h)
    (by rw [← mapDomain_mapValue_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply,
          ofConv_toConv, ofConv_toConv, hh, toConv_ofConv])
    (by simpa only [mapDomain_comp, MonoidHom.comp_apply] using
          commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker (π.comp φ)
            (g := toConv h) hhZ i t)
    (by
      have hc := commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π
        (g := toConv ((Ideal.Quotient.mkₐ R I).comp g)) hg₀
        (Ideal.quotientMapₐ J i Ideal.le_comap_map) (AlgHom.mapValue (Ideal.Quotient.mkₐ R J) t)
      rw [mapDomain_mapValue_apply] at hc
      convert hc using 1
      simp only [AlgHom.mapValue_apply]
      exact congrArg toConv (AlgHom.ext fun a ↦ by simp))
  refine ⟨(x * toConv g).ofConv, ?_, toConv_injective ?_⟩
  · exact (centralizerHopfIdeal_le_ker_iff_commute_of_injective π (x * toConv g) (AlgHom.id R _)
      Function.injective_id).mpr hxg
  · rw [← AlgHom.mapValue_apply, map_mul, mem_congruenceSubgroup_iff_mapValue_eq_one.mp hx,
      one_mul, AlgHom.mapValue_apply, ofConv_toConv]

end Retraction

/-- **Centralizers are smooth if the differential of a representation has an equivariant
retraction.** Let `G` be a smooth affine group over a field with a representation `G → GL_n`, and
let `p : Lie(GL_n) → Lie(G)` be a `G`-equivariant retraction of its differential. Then the
scheme-theoretic centralizer in `G` of each homomorphism `L → G`, for example of each closed
subgroup, is smooth. -/
theorem smooth_quotient_centralizerHopfIdeal_of_retraction {k : Type u} [Field k] {H : Type v}
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {n : ℕ}
    (φ : GeneralLinear.coordinateHopfAlgebra k n →ₐc[k] H)
    (p : Module.Dual k (CotangentSpace k (GeneralLinear.coordinateHopfAlgebra k n)) →ₗ[k]
      Module.Dual k (CotangentSpace k H))
    (hp : p ∘ₗ dualCotangentMap φ = LinearMap.id)
    (hpφ : ∀ ξ, TensorProduct.map p φ.toAlgHom.toLinearMap (Comodule.coact ξ) =
      Comodule.coact (p ξ))
    {C : Type w} [CommRing C] [Bialgebra k C] (π : H →ₐc[k] C) :
    Algebra.Smooth k (H ⧸ (centralizerHopfIdeal π).toIdeal) := by
  have := GeneralLinear.formallySmooth_quotient_centralizerHopfIdeal (π.comp φ)
  refine ⟨formallySmooth_quotient_centralizerHopfIdeal_of_retraction φ π p hp fun ξ ↦ ?_,
    Algebra.FinitePresentation.quotient (centralizerHopfIdeal_toIdeal_fg π)⟩
  rw [← hpφ, LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp, comp_toAlgHom,
    AlgHom.comp_toLinearMap]

end BialgHom
