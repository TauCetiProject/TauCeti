/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Adjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Centralizer
import TauCeti.LinearAlgebra.Dual.Transpose
import TauCeti.RingTheory.Smooth.QuotientLift

/-!
# Smooth centralizers and equivariant retractions of the differential

Let `G = Spec H` be a smooth affine group over a semisimple commutative ring `k`, for example a
field, and let `ρ : G → GL_n` be a representation whose differential has a `G`-equivariant
retraction `p : Lie(GL_n) → Lie(G)`. This file proves that the scheme-theoretic centralizer in `G`
of each closed subgroup is smooth. For `G = GL_n` the retraction is the identity, so all
centralizers in `GL_n` are smooth.

This hypothesis generalizes the *reductive pairs* `(GL_n, G)` of Richardson. There `G` is a
reductive closed subgroup of `GL_n`, and `Lie(G)` is a `G`-equivariant direct summand of
`Lie(GL_n)`. Here `ρ` need not be a closed immersion, `G` need not be reductive or connected, and
`k` need not be an algebraically closed field.

The centralizers are those of homomorphisms `L → G` with coordinate map `π : H →ₐc[k] C`. The
centralizer of a closed subgroup with Hopf ideal `J` is the case of the quotient map
`Bialgebra.Quotient.mkBialgHom J.toIdeal`.

The passage from `GL_n` to `G` holds for each homomorphism `G → G'` of affine groups over a
commutative ring `R`, if the coordinate algebra of `L` is projective over `R`, the cotangent space
of `G'` at the identity is finite projective, and that of `G` is finite. The retraction only has to
be equivariant for `L`. The case of `GL_n` itself is
`BialgHom.formallySmooth_quotient_centralizerHopfIdeal_generalLinear`.

## Main results

* `BialgHom.formallySmooth_quotient_centralizerHopfIdeal_of_retraction`: let `G → G'` be a
  homomorphism over a commutative ring whose differential has an `L`-equivariant retraction. Let
  the coordinate algebra of `L` be projective, the cotangent space of `G'` finite projective and
  that of `G` finite. If `G` and the centralizer of `L` in `G'` are formally smooth, then the
  centralizer of `L` in `G` is formally smooth.
* `BialgHom.smooth_quotient_centralizerHopfIdeal_of_retraction`: over a semisimple commutative ring,
  all centralizers in a smooth group `G` are smooth if the differential of a representation
  `G → GL_n` has a `G`-equivariant retraction.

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

/-- If a point `g` of `G` over `B` centralizes `L` modulo `I`, then the image of `g` over `D`
commutes with each point of `L` over `D`, modulo an ideal `J` that contains the image of `I`. -/
private theorem commute_mapValue_mk_mapDomain {R B D : Type*} {H : Type w} {C : Type x}
    [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing C] [Bialgebra R C] [Module.Projective R C]
    [CommRing B] [Algebra R B] [CommRing D] [Algebra R D] (π : H →ₐc[R] C) {I : Ideal B}
    {J : Ideal D} (i : B →ₐ[R] D) (hIJ : I ≤ J.comap i) (g : H →ₐ[R] B)
    (hg : (centralizerHopfIdeal π).toIdeal ≤
      RingHom.ker ((Ideal.Quotient.mkₐ R I).comp g : H →+* B ⧸ I)) (t : WithConv (C →ₐ[R] D)) :
    Commute (AlgHom.mapValue (Ideal.Quotient.mkₐ R J) (AlgHom.mapValue i (toConv g)))
      (AlgHom.mapValue (Ideal.Quotient.mkₐ R J) (mapDomain π t)) := by
  have hc := commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π
    (g := toConv ((Ideal.Quotient.mkₐ R I).comp g)) hg
    (Ideal.quotientMapₐ J i hIJ) (AlgHom.mapValue (Ideal.Quotient.mkₐ R J) t)
  have hi : (Ideal.quotientMapₐ J i hIJ).comp (Ideal.Quotient.mkₐ R I) =
      (Ideal.Quotient.mkₐ R J).comp i :=
    Ideal.quotient_map_comp_mkₐ J i hIJ
  rw [mapDomain_mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, ← AlgHom.comp_assoc, hi,
    AlgHom.comp_assoc] at hc
  simpa only [AlgHom.mapValue_apply, ofConv_toConv] using hc

/-- If `p : Lie(G') → Lie(G)` is equivariant for the coactions of `L`, then its scalar extension
intertwines the adjoint actions of each point of `L`. -/
private theorem baseChange_endOfPoint_mapDomain {R B : Type*} {H' : Type v} {H : Type w}
    {C : Type x} [CommRing R] [CommRing H'] [HopfAlgebra R H'] [CommRing H] [HopfAlgebra R H]
    [CommRing C] [Bialgebra R C] [CommRing B] [Algebra R B]
    [Module.Finite R (CotangentSpace R H')] [Module.Projective R (CotangentSpace R H')]
    [Module.Finite R (CotangentSpace R H)] [Module.Projective R (CotangentSpace R H)]
    (φ : H' →ₐc[R] H) (π : H →ₐc[R] C)
    (p : Module.Dual R (CotangentSpace R H') →ₗ[R] Module.Dual R (CotangentSpace R H))
    (hpπ : ∀ ξ, TensorProduct.map p (π.comp φ).toAlgHom.toLinearMap (Comodule.coact ξ) =
      π.toAlgHom.toLinearMap.lTensor _ (Comodule.coact (p ξ))) (t : WithConv (C →ₐ[R] B))
    (z : B ⊗[R] Module.Dual R (CotangentSpace R H')) :
    p.baseChange B (Comodule.endOfPoint (Module.Dual R (CotangentSpace R H'))
      (mapDomain φ (mapDomain π t)).ofConv z) =
        Comodule.endOfPoint (Module.Dual R (CotangentSpace R H)) (mapDomain π t).ofConv
          (p.baseChange B z) := by
  have h := LinearMap.congr_fun
    (p.baseChange_comp_endOfPoint_comp_of_coact (π.comp φ).toAlgHom π.toAlgHom hpπ t.ofConv) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, comp_toAlgHom, ← AlgHom.comp_assoc] at h
  rw [mapDomain_apply, mapDomain_apply, ofConv_toConv, ofConv_toConv]
  exact h

section Retraction

variable {R : Type u} {H' : Type v} {H : Type w} {C : Type x} [CommRing R]
  [CommRing H'] [HopfAlgebra R H'] [CommRing H] [HopfAlgebra R H] [CommRing C] [Bialgebra R C]
  [Module.Projective R C]
  [Module.Finite R (CotangentSpace R H')] [Module.Projective R (CotangentSpace R H')]
  [Module.Finite R (CotangentSpace R H)]

/-- **Smoothness of centralizers passes to subgroups with an equivariant splitting.** Let
`φ : H' →ₐc[R] H` and `π : H →ₐc[R] C` be the coordinate maps of homomorphisms `G → G'` and `L → G`
of affine groups over a commutative ring `R`. Let `C` be projective over `R`, let the cotangent
space of `H'` at the identity be finite projective, and let that of `H` be finite. Let
`p : Lie(G') → Lie(G)` be a retraction of the differential of `G → G'` that is equivariant for the
adjoint actions of `L`. If `G` and the centralizer of `L` in `G'` are formally smooth, then the
centralizer of `L` in `G` is formally smooth. -/
theorem formallySmooth_quotient_centralizerHopfIdeal_of_retraction [Algebra.FormallySmooth R H]
    (φ : H' →ₐc[R] H) (π : H →ₐc[R] C)
    [Algebra.FormallySmooth R (H' ⧸ (centralizerHopfIdeal (π.comp φ)).toIdeal)]
    (p : Module.Dual R (CotangentSpace R H') →ₗ[R] Module.Dual R (CotangentSpace R H))
    (hp : p ∘ₗ dualCotangentMap φ = LinearMap.id)
    (hpπ : ∀ ξ, TensorProduct.map p (π.comp φ).toAlgHom.toLinearMap (Comodule.coact ξ) =
      π.toAlgHom.toLinearMap.lTensor _ (Comodule.coact (p ξ))) :
    Algebra.FormallySmooth R (H ⧸ (centralizerHopfIdeal π).toIdeal) := by
  obtain ⟨s, rfl, hs⟩ := LinearMap.exists_dualMap_eq_of_comp_dualMap_eq_id
    (Module.eval_apply_injective R) (cotangentSpaceMap φ) p (dualCotangentMap_eq_dualMap φ ▸ hp)
  refine .quotient_of_forall_exists_le_ker_comp_eq fun B _ _ I hI g₀ hg₀ ↦ ?_
  have hI' : I * I ≤ ⊥ := by rw [← pow_two, hI]
  -- Lift the point `g₀` of the centralizer to a point `g` of `G` and to a point `h` of the
  -- centralizer in `G'`.
  obtain ⟨g, rfl⟩ := Algebra.FormallySmooth.comp_surjective R H I hI g₀
  obtain ⟨h, hhZ, hh⟩ := Algebra.FormallySmooth.exists_le_ker_comp_eq
    (Z := (centralizerHopfIdeal (π.comp φ)).toIdeal) ⟨2, hI⟩
    (mapDomain φ (toConv ((Ideal.Quotient.mkₐ R I).comp g))).ofConv
    (centralizerHopfIdeal_comp_le_ker π φ
      (g := toConv ((Ideal.Quotient.mkₐ R I).comp g)) hg₀)
  -- The universal point of `L` has values in `B ⊗[R] C`.
  let i : B →ₐ[R] B ⊗[R] C := Algebra.TensorProduct.includeLeft
  let t : WithConv (C →ₐ[R] B ⊗[R] C) := toConv Algebra.TensorProduct.includeRight
  let J : Ideal (B ⊗[R] C) := I.map i
  have hJ : J * J ≤ ⊥ := by
    rw [← Ideal.map_mul]
    exact (Ideal.map_mono hI').trans_eq Ideal.map_bot
  obtain ⟨x, hx, hxg⟩ := exists_mem_congruenceSubgroup_commute_mul s hI' hJ i Ideal.le_comap_map φ
    hs (mapDomain π t) (baseChange_endOfPoint_mapDomain φ π s.dualMap hpπ t) (toConv g) (toConv h)
    (by rw [← mapDomain_mapValue_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply,
          ofConv_toConv, ofConv_toConv, hh, toConv_ofConv])
    (by simpa only [mapDomain_comp, MonoidHom.comp_apply] using
          commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker (π.comp φ)
            (g := toConv h) hhZ i t)
    (commute_mapValue_mk_mapDomain π i Ideal.le_comap_map g hg₀ t)
  refine ⟨(x * toConv g).ofConv, ?_, toConv_injective ?_⟩
  · exact (centralizerHopfIdeal_le_ker_iff_commute_of_injective π (x * toConv g) (AlgHom.id R _)
      Function.injective_id).mpr hxg
  · rw [← AlgHom.mapValue_apply, map_mul, mem_congruenceSubgroup_iff_mapValue_eq_one.mp hx,
      one_mul, AlgHom.mapValue_apply, ofConv_toConv]

end Retraction

-- Each module over a semisimple ring is projective, so the centralizer of each `L → G` is defined.
attribute [local instance] Module.projective_of_isSemisimpleRing

/-- **Centralizers are smooth if the differential of a representation has an equivariant
retraction.** Let `G` be a smooth affine group over a semisimple commutative ring, for example a
field, with a representation `G → GL_n`, and let `p : Lie(GL_n) → Lie(G)` be a `G`-equivariant
retraction of its differential. Then the scheme-theoretic centralizer in `G` of each homomorphism
`L → G`, for example of each closed subgroup, is smooth. -/
theorem smooth_quotient_centralizerHopfIdeal_of_retraction {k : Type u} [CommRing k]
    [IsSemisimpleRing k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {n : ℕ}
    (φ : GeneralLinear.coordinateHopfAlgebra k n →ₐc[k] H)
    (p : Module.Dual k (CotangentSpace k (GeneralLinear.coordinateHopfAlgebra k n)) →ₗ[k]
      Module.Dual k (CotangentSpace k H))
    (hp : p ∘ₗ dualCotangentMap φ = LinearMap.id)
    (hpφ : ∀ ξ, TensorProduct.map p φ.toAlgHom.toLinearMap (Comodule.coact ξ) =
      Comodule.coact (p ξ))
    {C : Type w} [CommRing C] [Bialgebra k C] (π : H →ₐc[k] C) :
    Algebra.Smooth k (H ⧸ (centralizerHopfIdeal π).toIdeal) := by
  have := formallySmooth_quotient_centralizerHopfIdeal_generalLinear (π.comp φ)
  have := Algebra.FiniteType.isNoetherianRing k H
  refine ⟨formallySmooth_quotient_centralizerHopfIdeal_of_retraction φ π p hp fun ξ ↦ ?_,
    Algebra.FinitePresentation.quotient (IsNoetherian.noetherian _)⟩
  rw [← hpφ, LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp, comp_toAlgHom,
    AlgHom.comp_toLinearMap]

end BialgHom
