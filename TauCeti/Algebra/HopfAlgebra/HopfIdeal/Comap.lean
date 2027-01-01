/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Minimal
public import TauCeti.Algebra.Bialgebra.Hom.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel

/-!
# Inverse images of Hopf ideals

This file records inverse images of Hopf ideals. Over a general commutative base, a surjective
bialgebra morphism supplies the tensor exactness needed for the construction. Alternatively,
flatness of `K/I` and `H/f⁻¹(I)` lets us take the kernel of the composite `H → K → K/I`.
Over a field these flatness conditions hold for every bialgebra morphism.

For a surjective morphism `f : H →ₐc[R] K` and a Hopf ideal `I` of `K`, the preimage
`f ⁻¹ I` is a Hopf ideal of `H`. The construction is made by applying the existing
kernel-of-a-surjective-Hopf-map theorem to the composite `H → K → K/I`.

The surjectivity hypothesis is intentional: over a general commutative base, the tensor
exactness needed for the coideal condition is not automatic without an exactness hypothesis.

## Main declarations

* `TauCeti.HopfIdeal.comap`: the inverse image when the quotient and preimage quotient are flat.
* `TauCeti.HopfIdeal.comapOfSurjective`: the inverse image under a surjective morphism over a
  general base.
* `TauCeti.HopfIdeal.comap_toIdeal` and `TauCeti.HopfIdeal.mem_comap`: characteristic API for
  the flat construction.
* `TauCeti.HopfIdeal.comapOfSurjective_toIdeal` and
  `TauCeti.HopfIdeal.mem_comapOfSurjective`: characteristic API over a general base.
* `TauCeti.HopfIdeal.comapOfSurjective_eq_comap`: comparison of the two constructions when
  both apply.
* `TauCeti.HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff`: surjective inverse image reflects
  containment.
* `TauCeti.HopfIdeal.comapOfSurjective_bot`: the kernel of a surjective morphism is the inverse
  image of the zero Hopf ideal.
* `TauCeti.HopfIdeal.comapOfSurjective_sup`: surjective inverse image preserves binary joins.
* `TauCeti.HopfIdeal.comapOfSurjective_iSup` and
  `TauCeti.HopfIdeal.comapOfSurjective_sSup`: surjective inverse image preserves nonempty
  suprema.
* `TauCeti.HopfIdeal.comapOfSurjective_id` and
  `TauCeti.HopfIdeal.comapOfSurjective_comapOfSurjective`: identity and composition laws.
* `TauCeti.HopfIdeal.comapOfSurjective_bialgEquiv_symm_apply`: inverse-image cancellation for a
  bialgebra equivalence.

## References

The constructions are the standard inverse images of Hopf ideals, reduced here to the
quotient-kernel constructions already in `TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel`.
Over a general base the morphism can be surjective or have the required flat quotient
algebras; over a field it is arbitrary.
-/

public section

namespace TauCeti

universe u v w x

namespace HopfIdeal

variable {R : Type u} [CommRing R]
variable {H : Type v} {K : Type w} {L : Type x}
variable [Ring H] [Ring K] [Ring L]
variable [HopfAlgebra R H] [HopfAlgebra R K] [HopfAlgebra R L]

/-- The inverse image of a Hopf ideal along a surjective bialgebra morphism.

It is defined as the kernel of the composite `H → K → K/I`; its underlying ideal is the
ordinary ideal comap of `I.toIdeal`. -/
noncomputable def comapOfSurjective (I : HopfIdeal R K) (f : H →ₐc[R] K)
    (hf : Function.Surjective f) : HopfIdeal R H :=
  kerOfSurjective ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp f)
    (by
      rw [BialgHom.coe_comp]
      exact (Ideal.Quotient.mkₐ_surjective R I.toIdeal).comp hf)

/-- The ordinary kernel calculation shared by both inverse-image constructions. -/
private theorem ker_quotient_comp {H : Type*} [Semiring H] [Algebra R H]
    [CoalgebraStruct R H] (I : HopfIdeal R K) (f : H →ₐc[R] K) :
    RingHom.ker (((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp f : H →ₐ[R] K ⧸ I.toIdeal) :
      H →+* K ⧸ I.toIdeal) =
      Ideal.comap (f : H →+* K) I.toIdeal := by
  ext h
  simp only [RingHom.mem_ker, Ideal.mem_comap, BialgHom.comp_apply,
    Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem,
    BialgHom.coe_toAlgHom, RingHom.coe_coe]

/-- The underlying ideal of `I.comapOfSurjective f hf` is the ordinary ideal-theoretic inverse
image. -/
@[simp]
theorem comapOfSurjective_toIdeal (I : HopfIdeal R K) (f : H →ₐc[R] K)
    (hf : Function.Surjective f) :
    (I.comapOfSurjective f hf).toIdeal = Ideal.comap (f : H →+* K) I.toIdeal := by
  rw [comapOfSurjective, kerOfSurjective_toIdeal, ker_quotient_comp]

/-- Membership in the inverse-image Hopf ideal is membership after applying the morphism. -/
@[simp]
theorem mem_comapOfSurjective {I : HopfIdeal R K} {f : H →ₐc[R] K} {hf : Function.Surjective f}
    {h : H} : h ∈ I.comapOfSurjective f hf ↔ f h ∈ I := by
  rw [← mem_toIdeal, comapOfSurjective_toIdeal, Ideal.mem_comap]
  exact mem_toIdeal

/-- The inverse image is the kernel of the composite with the quotient morphism. -/
theorem comapOfSurjective_eq_kerOfSurjective (I : HopfIdeal R K) (f : H →ₐc[R] K)
    (hf : Function.Surjective f) :
    I.comapOfSurjective f hf =
      kerOfSurjective ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp f)
        (by
          rw [BialgHom.coe_comp]
          exact (Ideal.Quotient.mkₐ_surjective R I.toIdeal).comp hf) :=
  (rfl)

/-- Inverse image of Hopf ideals is monotone. -/
theorem comapOfSurjective_mono (f : H →ₐc[R] K) (hf : Function.Surjective f)
    {I J : HopfIdeal R K} (hIJ : I ≤ J) :
    I.comapOfSurjective f hf ≤ J.comapOfSurjective f hf := by
  intro h hh
  exact mem_comapOfSurjective.mpr (hIJ (mem_comapOfSurjective.mp hh))

/-- For a surjective morphism, containment after inverse image is equivalent to containment
before inverse image. -/
@[simp]
theorem comapOfSurjective_le_comapOfSurjective_iff (f : H →ₐc[R] K)
    (hf : Function.Surjective f) {I J : HopfIdeal R K} :
    I.comapOfSurjective f hf ≤ J.comapOfSurjective f hf ↔ I ≤ J := by
  refine ⟨fun hIJ k hk ↦ ?_, comapOfSurjective_mono f hf⟩
  obtain ⟨h, rfl⟩ := hf k
  exact mem_comapOfSurjective.mp (hIJ (mem_comapOfSurjective.mpr hk))

/-- For a surjective morphism, inverse image of Hopf ideals reflects equality. -/
@[simp]
theorem comapOfSurjective_eq_comapOfSurjective_iff (f : H →ₐc[R] K)
    (hf : Function.Surjective f) {I J : HopfIdeal R K} :
    I.comapOfSurjective f hf = J.comapOfSurjective f hf ↔ I = J := by
  simp only [le_antisymm_iff, comapOfSurjective_le_comapOfSurjective_iff f hf]

/-- The inverse image of the zero Hopf ideal is the kernel Hopf ideal. -/
@[simp]
theorem comapOfSurjective_bot (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (⊥ : HopfIdeal R K).comapOfSurjective f hf = kerOfSurjective f hf := by
  ext h
  rw [mem_comapOfSurjective, mem_kerOfSurjective, mem_bot]

/-- Surjective inverse image of Hopf ideals preserves nonempty suprema of families. -/
@[simp]
theorem comapOfSurjective_iSup {ι : Sort*} [Nonempty ι] (I : ι → HopfIdeal R K)
    (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (⨆ i, I i).comapOfSurjective f hf = ⨆ i, (I i).comapOfSurjective f hf := by
  ext x
  simp only [← mem_toIdeal, comapOfSurjective_toIdeal, iSup_toIdeal]
  rw [← Ideal.map_iSup_comap_of_surjective (f : H →+* K) hf,
    Ideal.comap_map_of_surjective (f : H →+* K) hf,
    sup_of_le_left ((Ideal.comap_mono bot_le).trans
      (le_iSup (fun i => Ideal.comap (f : H →+* K) (I i).toIdeal)
        (Classical.choice ‹Nonempty ι›)))]

/-- Surjective inverse image of Hopf ideals preserves joins. -/
@[simp]
theorem comapOfSurjective_sup (I J : HopfIdeal R K) (f : H →ₐc[R] K)
    (hf : Function.Surjective f) :
    (I ⊔ J).comapOfSurjective f hf =
      I.comapOfSurjective f hf ⊔ J.comapOfSurjective f hf := by
  ext x
  simp only [← mem_toIdeal, comapOfSurjective_toIdeal, sup_toIdeal]
  rw [← Ideal.map_sup_comap_of_surjective (f : H →+* K) hf,
    Ideal.comap_map_of_surjective (f : H →+* K) hf,
    sup_of_le_left ((Ideal.comap_mono bot_le).trans le_sup_left)]

/-- Surjective inverse image of Hopf ideals preserves nonempty suprema of sets. -/
@[simp]
theorem comapOfSurjective_sSup (S : Set (HopfIdeal R K)) (hS : S.Nonempty)
    (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (sSup S).comapOfSurjective f hf =
      sSup ((fun I => I.comapOfSurjective f hf) '' S) := by
  classical
  have : Nonempty S := hS.to_subtype
  rw [sSup_eq_iSup', comapOfSurjective_iSup, sSup_image']

/-- Pulling a Hopf ideal back along the identity morphism leaves it unchanged. -/
@[simp]
theorem comapOfSurjective_id (I : HopfIdeal R H) :
    I.comapOfSurjective (BialgHom.id R H)
      (by rw [BialgHom.coe_id]; exact Function.surjective_id) = I := by
  ext h
  rw [mem_comapOfSurjective, BialgHom.coe_id]
  rfl

/-- Inverse image of Hopf ideals is compatible with composition of surjective morphisms. -/
@[simp]
theorem comapOfSurjective_comapOfSurjective (I : HopfIdeal R L) (g : K →ₐc[R] L)
    (hg : Function.Surjective g)
    (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (I.comapOfSurjective g hg).comapOfSurjective f hf =
      I.comapOfSurjective (g.comp f) (by rw [BialgHom.coe_comp]; exact hg.comp hf) := by
  ext h
  rw [mem_comapOfSurjective, mem_comapOfSurjective, mem_comapOfSurjective, BialgHom.coe_comp]
  rfl

/-- Pulling a Hopf ideal back along a bialgebra equivalence and then along its inverse recovers the
original ideal. -/
theorem comapOfSurjective_bialgEquiv_symm_apply (I : HopfIdeal R H) (e : H ≃ₐc[R] K) :
    comapOfSurjective (I.comapOfSurjective e.symm.toBialgHom e.symm.surjective) e.toBialgHom
      e.surjective = I := by
  ext h
  refine mem_comapOfSurjective.trans (mem_comapOfSurjective.trans ?_)
  simp only [BialgEquiv.coe_toBialgHom, e.symm_apply_apply]

/-- A bijective map of Hopf algebras transports minimal Hopf ideals for any
pair of predicates that correspond under inverse image. -/
theorem _root_.BialgHom.minimal_comapOfSurjective_iff (f : H →ₐc[R] K)
    (hf : Function.Bijective f) {P : HopfIdeal R H → Prop} {Q : HopfIdeal R K → Prop}
    {I : HopfIdeal R K} (h : ∀ J, P (J.comapOfSurjective f hf.2) ↔ Q J) :
    Minimal P (I.comapOfSurjective f hf.2) ↔ Minimal Q I := by
  let c := OrderEmbedding.ofMapLEIff (fun J : HopfIdeal R K ↦ J.comapOfSurjective f hf.2)
    (fun _ _ ↦ comapOfSurjective_le_comapOfSurjective_iff f hf.2)
  have he : (BialgEquiv.ofBijective f hf).toBialgHom = f := by
    ext x
    simp
  have hs : {J | P J} ⊆ Set.range c := by
    intro J _
    let e := BialgEquiv.ofBijective f hf
    refine ⟨J.comapOfSurjective e.symm.toBialgHom e.symm.surjective, ?_⟩
    simpa only [c, OrderEmbedding.coe_ofMapLEIff, e, he] using
      comapOfSurjective_bialgEquiv_symm_apply J e
  simpa only [c, OrderEmbedding.coe_ofMapLEIff, Set.mem_ofPred_eq, h] using
    c.minimal_apply_mem_iff hs (x := I)

section Flat

variable {k : Type u} [CommRing k]
variable [HopfAlgebra k H] [HopfAlgebra k K]

/-- The inverse image of a Hopf ideal along a bialgebra morphism with flat quotient algebras
`K/I` and `H/f⁻¹(I)`.

In particular, this construction needs no surjectivity hypothesis over a field. -/
noncomputable def comap (I : HopfIdeal k K) (f : H →ₐc[k] K)
    [Module.Flat k (K ⧸ I.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (f : H →+* K) I.toIdeal)] : HopfIdeal k H := by
  have : Module.Flat k
      (H ⧸ RingHom.ker (((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp f).toAlgHom :
        H →+* K ⧸ I.toIdeal)) := by
    rwa [ker_quotient_comp]
  exact ker ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp f)

/-- The underlying ideal of `comap` is the ordinary ideal-theoretic inverse image. -/
@[simp]
theorem comap_toIdeal (I : HopfIdeal k K) (f : H →ₐc[k] K)
    [Module.Flat k (K ⧸ I.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (f : H →+* K) I.toIdeal)] :
    (I.comap f).toIdeal = Ideal.comap (f : H →+* K) I.toIdeal := by
  rw [comap, ker_toIdeal, ker_quotient_comp]

/-- Membership in the inverse image is membership after applying the morphism. -/
@[simp]
theorem mem_comap {I : HopfIdeal k K} {f : H →ₐc[k] K}
    [Module.Flat k (K ⧸ I.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (f : H →+* K) I.toIdeal)] {h : H} :
    h ∈ I.comap f ↔ f h ∈ I := by
  rw [← mem_toIdeal, comap_toIdeal, Ideal.mem_comap]
  exact mem_toIdeal

/-- The surjective and flat inverse-image constructions agree whenever both apply. -/
theorem comapOfSurjective_eq_comap (I : HopfIdeal k K) (f : H →ₐc[k] K)
    [Module.Flat k (K ⧸ I.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (f : H →+* K) I.toIdeal)]
    (hf : Function.Surjective f) :
    I.comapOfSurjective f hf = I.comap f := by
  ext h
  rw [mem_comapOfSurjective, mem_comap]

/-- Inverse image of Hopf ideals is monotone whenever the required quotients are flat. -/
theorem comap_mono (f : H →ₐc[k] K) {I J : HopfIdeal k K} (hIJ : I ≤ J)
    [Module.Flat k (K ⧸ I.toIdeal)] [Module.Flat k (K ⧸ J.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (f : H →+* K) I.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (f : H →+* K) J.toIdeal)] :
    I.comap f ≤ J.comap f := by
  intro h hh
  exact mem_comap.mpr (hIJ (mem_comap.mp hh))

variable [HopfAlgebra k L]

/-- The kernel of a composite is the inverse image of the second morphism's kernel. -/
theorem ker_comp (f : H →ₐc[k] K) (g : K →ₐc[k] L)
    [Module.Flat k L] [Module.Flat k (K ⧸ RingHom.ker (g.toAlgHom : K →+* L))]
    [Module.Flat k (H ⧸ RingHom.ker ((g.comp f).toAlgHom : H →+* L))] :
    haveI : Module.Flat k (K ⧸ (ker g).toIdeal) := by rwa [ker_toIdeal]
    haveI : Module.Flat k (H ⧸ Ideal.comap (f : H →+* K) (ker g).toIdeal) := by
      rw [ker_toIdeal, RingHom.comap_ker]
      exact ‹Module.Flat k (H ⧸ RingHom.ker ((g.comp f).toAlgHom : H →+* L))›
    ker (g.comp f) = (ker g).comap f := by
  ext x
  simp only [mem_ker, mem_comap, BialgHom.comp_apply]

/-- The inverse image of the zero Hopf ideal is the Hopf-ideal kernel when the required
quotients are flat. -/
@[simp]
theorem comap_bot (f : H →ₐc[k] K)
    [Module.Flat k K] [Module.Flat k (H ⧸ RingHom.ker (f.toAlgHom : H →+* K))] :
    haveI : Module.Flat k (K ⧸ (⊥ : HopfIdeal k K).toIdeal) := by
      rw [bot_toIdeal]
      exact Module.Flat.of_linearEquiv (AlgEquiv.quotientBot k K).toLinearEquiv
    haveI : Module.Flat k
        (H ⧸ Ideal.comap (f : H →+* K) (⊥ : HopfIdeal k K).toIdeal) := by
      rw [bot_toIdeal, ← RingHom.ker_eq_comap_bot]
      exact ‹Module.Flat k (H ⧸ RingHom.ker (f.toAlgHom : H →+* K))›
    (⊥ : HopfIdeal k K).comap f = ker f := by
  ext h
  simp only [mem_comap, mem_ker, mem_bot]

/-- Pulling a Hopf ideal back along the identity leaves it unchanged when its quotient is flat. -/
@[simp]
theorem comap_id (I : HopfIdeal k H)
    [Module.Flat k (H ⧸ I.toIdeal)] :
    haveI : Module.Flat k
        (H ⧸ Ideal.comap (BialgHom.id k H : H →+* H) I.toIdeal) := by
      rwa [BialgHom.id_toRingHom, Ideal.comap_id]
    I.comap (BialgHom.id k H) = I := by
  ext h
  simp only [mem_comap, BialgHom.coe_id, id_eq]

/-- Inverse image of Hopf ideals is compatible with composition when all quotient
presentations are flat. -/
@[simp]
theorem comap_comap (I : HopfIdeal k L) (g : K →ₐc[k] L)
    (f : H →ₐc[k] K)
    [Module.Flat k (L ⧸ I.toIdeal)]
    [Module.Flat k (K ⧸ Ideal.comap (g : K →+* L) I.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (g.comp f : H →+* L) I.toIdeal)] :
    haveI : Module.Flat k (K ⧸ (I.comap g).toIdeal) := by rwa [comap_toIdeal]
    haveI : Module.Flat k (H ⧸ Ideal.comap (f : H →+* K) (I.comap g).toIdeal) := by
      rw [comap_toIdeal, Ideal.comap_comap]
      exact ‹Module.Flat k (H ⧸ Ideal.comap (g.comp f : H →+* L) I.toIdeal)›
    (I.comap g).comap f = I.comap (g.comp f) := by
  ext h
  simp only [mem_comap, BialgHom.comp_apply]

end Flat

end HopfIdeal

end TauCeti
