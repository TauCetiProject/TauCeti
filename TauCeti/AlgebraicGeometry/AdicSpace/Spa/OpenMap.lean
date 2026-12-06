/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Torsor
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Etale.Torsor.Splitting
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra

/-!
# Finite étale morphisms of Huber pairs are open on adic spectra

Let `(A, A⁺)` be a Huber pair with `A` a Tate ring and `φ : (A, A⁺) → (B, B⁺)` a finite étale
morphism of Huber pairs (`TauCeti.Huber.Pair.Hom.IsFiniteEtale`: `B` is a finite étale `A`-algebra
with its natural topology and `B⁺` is the integral closure of the image of `A⁺`). This file shows
that `Spa(B, B⁺) → Spa(A, A⁺)` is an open map
(`TauCeti.Huber.Pair.Hom.IsFiniteEtale.isOpenMap_spaComap`). No completeness, sheafiness or
noetherian hypothesis is needed. Openness of finite étale maps is what makes étale morphisms of
analytic adic spaces, which are locally open immersions followed by finite étale maps, open on
underlying spaces.

The proof reduces to two cases that are already known. Choose a finite étale `G`-torsor `P` over
`A` such that `P ⊗[A] B` is totally split over `P`
(`TauCeti.Algebra.exists_isFiniteEtaleTorsor_isTotallySplit`), that is
`P ⊗[A] B ≃ ∏_{j < m} P ⧸ (1 - e_j)` for idempotents `e_j` of `P`, and give `P` its natural
topology. Then:

* `Spa(P, P⁺) → Spa(A, A⁺)` is open, because `P` is a torsor
  (`TauCeti.Huber.Pair.Hom.isOpenMap_spaComap_of_isFiniteEtaleTorsor`);
* for an idempotent `e`, the closed embedding of adic spectra induced by `P → P ⧸ (1 - e)` has
  clopen image, the points where `e` does not vanish, so it is an open embedding
  (`TauCeti.ValuationSpectrum.isOpenEmbedding_spaComap_quotientMk_of_isIdempotentElem`).

Each factor `P ⧸ (1 - e_j)` receives an `A`-algebra map `σ_j` from `B`, and the composite of
`Spa(σ_j)` with `Spa(B, B⁺) → Spa(A, A⁺)` is the composite of the two open maps above. Every point
of `Spa(B, B⁺)` is of the form `Spa(σ_j)(w)`: its support lies under a prime of the faithfully flat
`B`-algebra `P ⊗[A] B`, hence under a prime of some factor, and points of valuation spectra lift
along primes lying over their supports
(`TauCeti.ValuationSpectrum.exists_comap_evalRingHom_comp_eq_of_faithfullyFlat`). Since a map
`f` is open as soon as `f ∘ g` is open for a continuous surjection `g`, here from the disjoint
union of the spectra of the factors, `Spa(B, B⁺) → Spa(A, A⁺)` is open.

## Main results

* `TauCeti.ValuationSpectrum.exists_comap_evalRingHom_comp_eq_of_faithfullyFlat`: points of `Spv B`
  lift to a factor of a faithfully flat base change `P ⊗[A] B` that splits as a finite product.
* `TauCeti.ValuationSpectrum.isOpenEmbedding_spaComap_quotientMk_of_isIdempotentElem`: the
  quotient by `1 - e`, for an idempotent `e`, induces an open embedding of sub-unit loci.
* `TauCeti.Huber.Pair.Hom.IsFiniteEtale.isOpenMap_spaComap`: over a Tate ring, a finite étale
  morphism of Huber pairs is open on adic spectra.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Definition 8.2.16, for finite étale morphisms of Huber pairs.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of Mathematics
  E30 (1996), Proposition 1.7.8, for openness of étale morphisms of locally noetherian adic spaces.
-/

public section

open Topology _root_.Algebra.TensorProduct
open scoped TensorProduct

namespace TauCeti

namespace ValuationSpectrum

/-- **Points lift to a factor of a split faithfully flat base change.** Let `P` be a faithfully flat
`A`-algebra and `ψ : P ⊗[A] B ≃+* ∏ j, R j` a ring isomorphism onto a finite product. Then every
point of `Spv B` is the pullback of a point of some `Spv (R j)` along
`B → P ⊗[A] B → ∏ j, R j → R j`. -/
theorem exists_comap_evalRingHom_comp_eq_of_faithfullyFlat {A B P : Type*} [CommRing A]
    [CommRing B] [CommRing P] [Algebra A B] [Algebra A P] [Module.FaithfullyFlat A P]
    {ι : Type*} [Finite ι] {R : ι → Type*} [∀ j, CommRing (R j)] (ψ : P ⊗[A] B ≃+* ∀ j, R j)
    (y : Spv B) :
    ∃ j, ∃ w : Spv (R j), comap ((Pi.evalRingHom R j).comp
      ((ψ : P ⊗[A] B →+* ∀ j, R j).comp (includeRight : B →ₐ[A] P ⊗[A] B).toRingHom)) w = y := by
  -- `Spec (P ⊗[A] B) → Spec B` is surjective, as the base change of `Spec P → Spec A`
  have hincl : Function.Surjective
      (PrimeSpectrum.comap (includeRight : B →ₐ[A] P ⊗[A] B).toRingHom) := by
    let c := _root_.Algebra.TensorProduct.comm A B P
    have hcomm : (includeRight : B →ₐ[A] P ⊗[A] B).toRingHom =
        (c : B ⊗[A] P →+* P ⊗[A] B).comp (algebraMap B (B ⊗[A] P)) := by
      ext b
      simp [c]
    rw [hcomm, PrimeSpectrum.comap_comp]
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat.comp
      (PrimeSpectrum.comapEquiv c.toRingEquiv).symm.surjective
  have hf : Function.Surjective (PrimeSpectrum.comap
      ((ψ : P ⊗[A] B →+* ∀ j, R j).comp (includeRight : B →ₐ[A] P ⊗[A] B).toRingHom)) := by
    rw [PrimeSpectrum.comap_comp]
    exact hincl.comp (PrimeSpectrum.comapEquiv ψ).symm.surjective
  -- the support of `y` lies under a prime of some factor, and `y` lifts along that prime
  have hp : suppFun y ∈ ⋃ j, Set.range (PrimeSpectrum.comap ((Pi.evalRingHom R j).comp
      ((ψ : P ⊗[A] B →+* ∀ j, R j).comp (includeRight : B →ₐ[A] P ⊗[A] B).toRingHom))) := by
    rw [PrimeSpectrum.iUnion_range_comap_comp_evalRingHom, hf.range_eq]
    trivial
  obtain ⟨j, q, hq⟩ := Set.mem_iUnion.mp hp
  obtain ⟨w, -, hw⟩ := exists_supp_eq_comap_eq _ y q.asIdeal
    (by rw [← suppFun_asIdeal, ← hq]; rfl)
  exact ⟨j, w, hw⟩

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- **The quotient by an idempotent is an open embedding of sub-unit loci.** For an idempotent `e`
of `A` and a subring `A⁺`, the map induced by `A → A ⧸ (1 - e)` with the image plus ring is an open
embedding. Its image is the clopen set of points at which `e` does not vanish. -/
theorem isOpenEmbedding_spaComap_quotientMk_of_isIdempotentElem {e : A} (he : IsIdempotentElem e)
    (Aplus : Subring A) :
    IsOpenEmbedding (spaComap (Ideal.Quotient.mk (Ideal.span {1 - e})) continuous_quotient_mk'
      Aplus (Aplus.map (Ideal.Quotient.mk (Ideal.span {1 - e})))
      (fun a ha ↦ (Subring.mem_map (f := Ideal.Quotient.mk _)).mpr ⟨a, ha, rfl⟩)) := by
  refine ⟨isEmbedding_spaComap_quotientMk _ Aplus, ?_⟩
  rw [range_spaComap_quotientMk]
  -- the locus where `1 - e` vanishes is the complement of the closed locus where `e` vanishes
  convert (isClosed_support_locus Aplus (Ideal.span {e})).isOpen_compl using 1
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff,
    Ideal.span_singleton_le_iff_mem]
  have hprod : e * (1 - e) ∈ v.val.supp := by
    rw [mul_sub, mul_one, he.eq, sub_self]
    exact zero_mem _
  refine ⟨fun h he' ↦ v.val.supp.ne_top_iff_one.mp Ideal.IsPrime.ne_top' ?_,
    fun h ↦ (Ideal.IsPrime.mem_or_mem inferInstance hprod).resolve_left h⟩
  simpa using add_mem he' h

end ValuationSpectrum

namespace Huber.Pair.Hom

open ValuationSpectrum

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {S : Pair A} {T : Pair B}

/-- The openness criterion behind `IsFiniteEtale.isOpenMap_spaComap`. Let `B` be a finite
`A`-algebra with its natural topology and `B⁺` the integral closure of `A⁺`, and let `P` be a finite
`A`-algebra with its natural topology such that `Spa(P, P⁺) → Spa(A, A⁺)` is open. If, for
idempotents `e j` of `P`, the points of `Spv B` are the pullbacks of points of the
`Spv (P ⧸ (1 - e j))` along `A`-algebra maps `σ j : B → P ⧸ (1 - e j)`, then
`Spa(B, B⁺) → Spa(A, A⁺)` is open. -/
private theorem isOpenMap_spaComap_of_forall_exists_comap_eq [Algebra A B] [Module.Finite A B]
    [IsModuleTopology A B] {φ : Hom S T} (hφA : algebraMap A B = φ.toRingHom)
    (hT : T.plus = (integralClosure (S.plus.map (algebraMap A B)) B).toSubring)
    {P : Type*} [CommRing P] [TopologicalSpace P] [IsTopologicalRing P] [IsHuberRing P]
    [Algebra A P] [Module.Finite A P] [IsModuleTopology A P]
    (hP : IsOpenMap (Pair.finiteAlgebra.algebraHom S P).spaComap) {m : ℕ} {e : Fin m → P}
    (he : ∀ j, IsIdempotentElem (e j)) (σ : ∀ j, B →ₐ[A] P ⧸ Ideal.span {1 - e j})
    (hσ : ∀ y : Spv B, ∃ j, ∃ w : Spv (P ⧸ Ideal.span {1 - e j}), comap (σ j : B →+* _) w = y) :
    IsOpenMap φ.spaComap := by
  let J (j : Fin m) : Ideal P := Ideal.span {1 - e j}
  have hσφ (j : Fin m) :
      (σ j : B →+* P ⧸ J j).comp φ.toRingHom = (Ideal.Quotient.mk (J j)).comp (algebraMap A P) := by
    rw [← hφA, (σ j).comp_algebraMap, IsScalarTower.algebraMap_eq A P,
      Ideal.Quotient.algebraMap_eq]
  -- the open embeddings `ι j` of the spectra of the factors into `Spa(P, P⁺)`
  let ι (j : Fin m) : spa ((S.finiteAlgebra P).plus.map (Ideal.Quotient.mk (J j))) →
      spa (S.finiteAlgebra P).plus :=
    ValuationSpectrum.spaComap (Ideal.Quotient.mk (J j)) continuous_quotient_mk' _ _
      (fun a ha ↦ (Subring.mem_map (f := Ideal.Quotient.mk _)).mpr ⟨a, ha, rfl⟩)
  have hιv (j : Fin m) (w) : (ι j w).val = comap (Ideal.Quotient.mk (J j)) w.val :=
    ValuationSpectrum.spaComap_val _ _ _ _ _ w
  -- a point `w` of `Spv (P ⧸ J j)` pulls back into `Spa(B, B⁺)` iff it pulls back into `Spa(P, P⁺)`
  have hmem (j : Fin m) (w : Spv (P ⧸ J j)) : comap (σ j : B →+* P ⧸ J j) w ∈ spa T.plus ↔
      comap (Ideal.Quotient.mk (J j)) w ∈ spa (S.finiteAlgebra P).plus := by
    rw [hT, mem_spa_integralClosure_iff, Pair.finiteAlgebra_plus, mem_spa_integralClosure_iff,
      comap_comap, comap_comap, hφA, hσφ]
  let g (x : Σ j, spa ((S.finiteAlgebra P).plus.map (Ideal.Quotient.mk (J j)))) : spa T.plus :=
    ⟨comap (σ x.1 : B →+* P ⧸ J x.1) x.2.val, (hmem _ _).mpr (hιv _ x.2 ▸ (ι _ x.2).property)⟩
  have hg : Continuous g := continuous_sigma fun j ↦
    ((continuous_comap (σ j : B →+* P ⧸ J j)).comp continuous_subtypeVal).subtype_mk _
  -- every point `y` of `Spa(B, B⁺)` is `g w` for some `w`, chosen in the image of `ι j`
  have hgsurj : Function.Surjective g := by
    intro y
    obtain ⟨j, w, hw⟩ := hσ y.val
    have hr : (⟨_, (hmem j w).mp (hw ▸ y.property)⟩ : spa (S.finiteAlgebra P).plus) ∈
        Set.range (ι j) := by
      rw [range_spaComap_quotientMk]
      exact self_le_supp_comap (J j) w
    obtain ⟨w', hw'⟩ := hr
    have hww' : w'.val = w := comap_injective Ideal.Quotient.mk_surjective
      ((hιv j w').symm.trans (congrArg Subtype.val hw'))
    exact ⟨⟨j, w'⟩, Subtype.ext <| by simp only [g, hww', hw]⟩
  refine IsOpenMap.of_comp hg hgsurj (isOpenMap_sigma.mpr fun j ↦ ?_)
  -- on the factor `j`, the composite is `Spa(P ⧸ J j) → Spa(P, P⁺) → Spa(A, A⁺)`
  have hι : IsOpenMap (ι j) :=
    (isOpenEmbedding_spaComap_quotientMk_of_isIdempotentElem (he j) _).isOpenMap
  convert hP.comp hι using 1
  funext w
  refine Subtype.ext ?_
  simp only [Function.comp_apply, spaComap_val, hιv, Pair.finiteAlgebra.algebraHom_toRingHom, g,
    comap_comap, hσφ]

/-- **Finite étale morphisms of Huber pairs are open on adic spectra.** If `A` is a Tate ring and
`φ : (A, A⁺) → (B, B⁺)` is finite étale, so that `B` is a finite étale `A`-algebra with its natural
topology and `B⁺` is the integral closure of the image of `A⁺`, then
`Spa(B, B⁺) → Spa(A, A⁺)` is an open map. -/
theorem IsFiniteEtale.isOpenMap_spaComap {φ : Hom S T} (hφ : φ.IsFiniteEtale) :
    IsOpenMap φ.spaComap := by
  let := φ.toRingHom.toAlgebra
  have hφA : algebraMap A B = φ.toRingHom := RingHom.algebraMap_toAlgebra _
  have : Module.Finite A B := hφ.finite
  have : Algebra.Etale A B := hφ.etale
  have : IsModuleTopology A B := hφ.isModuleTopology
  -- split `B` by a finite étale torsor `P`, with factors `P ⧸ (1 - e j)`
  obtain ⟨G, _, _, P, _, _, _, _, hP, hsplit⟩ :=
    Algebra.exists_isFiniteEtaleTorsor_isTotallySplit A B
  obtain ⟨m, e, he, ⟨ψ⟩⟩ := Algebra.isTotallySplit_iff.mp hsplit
  have : Module.Finite A P := hP.finite
  have : Module.FaithfullyFlat A P := hP.faithfullyFlat
  let : TopologicalSpace P := moduleTopology A P
  have : IsModuleTopology A P := ⟨rfl⟩
  have : IsTopologicalRing P := IsModuleTopology.isTopologicalRing A P
  have : IsTateRing P := IsTateRing.of_isModuleTopology (A := A)
  refine isOpenMap_spaComap_of_forall_exists_comap_eq hφA (hφA ▸ hφ.plus_eq)
    (isOpenMap_spaComap_of_isFiniteEtaleTorsor (G := G)
      (Pair.finiteAlgebra.algebraHom_toRingHom S P) (Pair.finiteAlgebra_plus S P)) he
    (fun j ↦ (Pi.evalAlgHom A _ j).comp ((ψ.restrictScalars A).toAlgHom.comp includeRight))
    fun y ↦ exists_comap_evalRingHom_comp_eq_of_faithfullyFlat ψ.toRingEquiv y

end Huber.Pair.Hom

end TauCeti
