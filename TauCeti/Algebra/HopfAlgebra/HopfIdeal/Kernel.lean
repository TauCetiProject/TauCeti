/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.HopfAlgebra.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic

import Mathlib.RingTheory.Nilpotent.Defs
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# Kernels of Hopf algebra morphisms

A morphism of Hopf algebras over a commutative semiring has a Hopf-ideal kernel whenever
comultiplication carries its kernel into `ker f ⊗ H + H ⊗ ker f`; the counit and antipode
conditions are automatic. Over a commutative ring, this file gives two sufficient conditions
for that comultiplication property. Surjectivity provides the exactness needed to
identify the kernel of the tensor-square map with `ker f ⊗ H + H ⊗ ker f`. Alternatively,
flatness of the codomain and `H / ker f` makes the tensor square of the injective factor through
`H / ker f` injective. This second construction needs no surjectivity hypothesis and applies
in particular over fields, where every module is flat.

## Main declarations

* `BialgHom.kerOfComul`: the kernel Hopf ideal from the comultiplication condition,
  over a commutative semiring.
* `TauCeti.HopfIdeal.kerOfSurjective`: the Hopf ideal given by the kernel of a surjective bialgebra
  morphism.
* `TauCeti.HopfIdeal.ker`: the kernel Hopf ideal of a bialgebra morphism with flat codomain and
  flat kernel quotient.
* `TauCeti.HopfIdeal.ker_le_ker_comp`: a Hopf kernel grows under postcomposition.
* `TauCeti.HopfIdeal.kerOfSurjective_eq_ker`: comparison of the two constructions when both apply.
* `TauCeti.HopfIdeal.kerOfSurjective_toIdeal` and
  `TauCeti.HopfIdeal.mem_kerOfSurjective`: its characteristic API.
* `TauCeti.HopfIdeal.kerLiftBialgHom`: the induced bialgebra morphism from the quotient by
  the kernel of a surjective morphism.
* `TauCeti.HopfIdeal.kerLiftBialgEquiv`: the resulting bialgebra equivalence from the quotient
  by the kernel to the codomain.
* `TauCeti.HopfIdeal.kerLiftBialgEquivOfEq`: the same equivalence for a Hopf ideal equal to the
  kernel.
* `TauCeti.HopfIdeal.isReduced_quotient_kerOfSurjective`: the kernel quotient is reduced when
  the codomain is.
* `TauCeti.HopfIdeal.moduleFinite_quotient_kerOfSurjective` and
  `TauCeti.HopfIdeal.moduleFree_quotient_kerOfSurjective`: the kernel quotient is a finite, or a
  free, module when the codomain is.
* `TauCeti.HopfIdeal.kerOfSurjective_mkBialgHom`: the kernel of the quotient morphism by `I`
  is `I`.
* `TauCeti.HopfIdeal.ofIsHopfIdeal`: a two-sided ideal satisfying Mathlib's `Ideal.IsHopfIdeal`,
  as a `HopfIdeal`.

## References

The construction is the standard kernel Hopf ideal. The tensor-kernel exactness steps use
Mathlib's `Algebra.TensorProduct.map_ker` and flatness API.

-/

public section

open scoped TensorProduct

universe u v w x

namespace BialgHom

open TauCeti HopfIdeal

section SemiringHopf

variable {R : Type u} {H : Type v} {K : Type w}
variable [CommSemiring R] [Semiring H] [Semiring K]
variable [HopfAlgebra R H] [HopfAlgebra R K]

/-- The kernel of a bialgebra morphism as a Hopf ideal, assuming comultiplication carries
its kernel into `ker f ⊗ H + H ⊗ ker f`. The counit and antipode conditions follow from
preservation of the Hopf structure. This construction works over commutative semirings. -/
def kerOfComul (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker ((f : H →ₐ[R] K) : H →+* K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker ((f : H →ₐ[R] K) : H →+* K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker ((f : H →ₐ[R] K) : H →+* K))) :
    HopfIdeal R H :=
  ofIdeal (RingHom.ker ((f : H →ₐ[R] K) : H →+* K)) hcomul
    (fun _ hx ↦ counit_eq_zero_of_mem_ker f hx)
    (fun x hx ↦ by
      rw [RingHom.mem_ker]
      have hfx : f x = 0 := RingHom.mem_ker.mp hx
      simp [hfx])

/-- The underlying ideal of `kerOfComul` is the ordinary morphism kernel. -/
@[simp]
theorem kerOfComul_toIdeal (f : H →ₐc[R] K) (hcomul) :
    (kerOfComul f hcomul).toIdeal = RingHom.ker ((f : H →ₐ[R] K) : H →+* K) :=
  (rfl)

/-- Membership in `kerOfComul` is vanishing under the morphism. -/
@[simp]
theorem mem_kerOfComul (f : H →ₐc[R] K) (hcomul) {x : H} :
    x ∈ kerOfComul f hcomul ↔ f x = 0 := by
  rw [← mem_toIdeal, kerOfComul_toIdeal, RingHom.mem_ker]
  simp only [RingHom.coe_coe, BialgHom.coe_toAlgHom]

end SemiringHopf

section RingHopf

variable {R : Type u} {H : Type v} {K : Type w}
variable [CommSemiring R] [Ring H] [Semiring K]
variable [HopfAlgebra R H] [HopfAlgebra R K]

/-- When the domain is a ring, the kernel Hopf ideal is bottom exactly when the morphism
is injective. -/
@[simp]
theorem kerOfComul_eq_bot_iff (f : H →ₐc[R] K) (hcomul) :
    f.kerOfComul hcomul = ⊥ ↔ Function.Injective f := by
  simpa only [SetLike.ext_iff, mem_kerOfComul, mem_bot] using
    (injective_iff_map_eq_zero' f).symm

end RingHopf

end BialgHom

namespace TauCeti.HopfIdeal

section Hopf

variable {R : Type u} {H : Type v} {K : Type w}
variable [CommRing R] [Ring H] [Ring K]
variable [HopfAlgebra R H] [HopfAlgebra R K]

/-- The kernel of a surjective bialgebra morphism, as a Hopf ideal. -/
def kerOfSurjective (f : H →ₐc[R] K) (hf : Function.Surjective f) : HopfIdeal R H :=
  f.kerOfComul fun _ hx ↦ f.comul_mem_leftTensorIdeal_sup_rightTensorIdeal_of_surjective hf hx

/-- The underlying ideal of the kernel Hopf ideal is the ring-hom kernel. -/
@[simp]
theorem kerOfSurjective_toIdeal (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (kerOfSurjective f hf).toIdeal = RingHom.ker ((f : H →ₐ[R] K) : H →+* K) :=
  f.kerOfComul_toIdeal _

/-- Membership in the kernel Hopf ideal is vanishing under the bialgebra morphism. -/
@[simp]
theorem mem_kerOfSurjective (f : H →ₐc[R] K) (hf : Function.Surjective f) {x : H} :
    x ∈ kerOfSurjective f hf ↔ f x = 0 :=
  f.mem_kerOfComul _

/-- The kernel Hopf ideal is bottom exactly when the morphism is injective. -/
@[simp]
theorem kerOfSurjective_eq_bot_iff (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    kerOfSurjective f hf = ⊥ ↔ Function.Injective f :=
  f.kerOfComul_eq_bot_iff _

section Flat

variable [Module.Flat R K]

/-- The ordinary kernel of a morphism of Hopf algebras with flat codomain and flat kernel
quotient, as a Hopf ideal. In particular, these hypotheses hold over a field. -/
def ker (f : H →ₐc[R] K) [Module.Flat R (H ⧸ RingHom.ker (f.toAlgHom : H →+* K))] : HopfIdeal R H :=
  f.kerOfComul (by
    intro x hx
    simpa only [Algebra.TensorProduct.map_ker_of_flat_flat, Ideal.leftTensorIdeal_def,
      Ideal.rightTensorIdeal_def, AlgHom.toRingHom_eq_coe] using
      f.comul_mem_ker_tensorProduct_map hx)

/-- The underlying ideal of the kernel Hopf ideal is the ordinary ring-hom kernel. -/
@[simp]
theorem ker_toIdeal (f : H →ₐc[R] K) [Module.Flat R (H ⧸ RingHom.ker (f.toAlgHom : H →+* K))] :
    (ker f).toIdeal = RingHom.ker ((f : H →ₐ[R] K) : H →+* K) :=
  f.kerOfComul_toIdeal _

/-- Membership in the kernel Hopf ideal is vanishing under the morphism. -/
@[simp]
theorem mem_ker (f : H →ₐc[R] K) [Module.Flat R (H ⧸ RingHom.ker (f.toAlgHom : H →+* K))] {x : H} :
    x ∈ ker f ↔ f x = 0 :=
  f.mem_kerOfComul _

/-- The kernel Hopf ideal of a morphism is contained in the kernel after postcomposition. -/
theorem ker_le_ker_comp {L : Type x} [Ring L] [HopfAlgebra R L]
    (f : H →ₐc[R] K) (g : K →ₐc[R] L)
    [Module.Flat R L] [Module.Flat R (H ⧸ RingHom.ker (f.toAlgHom : H →+* K))]
    [Module.Flat R (H ⧸ RingHom.ker ((g.comp f).toAlgHom : H →+* L))] : ker f ≤ ker (g.comp f) := by
  intro h hh
  rw [mem_ker] at hh ⊢
  rw [BialgHom.comp_apply, hh, map_zero]

/-- The surjective and flat kernel constructions agree whenever both apply. -/
@[simp]
theorem kerOfSurjective_eq_ker (f : H →ₐc[R] K)
    [Module.Flat R (H ⧸ RingHom.ker (f.toAlgHom : H →+* K))] (hf : Function.Surjective f) :
    kerOfSurjective f hf = ker f := by
  ext x
  rw [mem_kerOfSurjective, mem_ker]

/-- The kernel Hopf ideal is bottom exactly when the morphism is injective. -/
@[simp]
theorem ker_eq_bot_iff (f : H →ₐc[R] K) [Module.Flat R (H ⧸ RingHom.ker (f.toAlgHom : H →+* K))] :
    ker f = ⊥ ↔ Function.Injective f :=
  f.kerOfComul_eq_bot_iff _

/-- The kernel of the quotient bialgebra morphism by `I` is `I`. -/
@[simp]
theorem ker_mkBialgHom (I : HopfIdeal R H)
    [Module.Flat R (H ⧸ I.toIdeal)] :
    haveI : Module.Flat R
        (H ⧸ RingHom.ker
          ((Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).toAlgHom : H →+* H ⧸ I.toIdeal)) := by
      rwa [Bialgebra.Quotient.mkBialgHom_toAlgHom, Ideal.Quotient.mkₐ_ker]
    ker (Bialgebra.Quotient.mkBialgHom I.toIdeal) = I := by
  ext x
  rw [mem_ker, Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem,
    mem_toIdeal]

end Flat

/-- The bialgebra morphism induced from a surjective morphism on the quotient by its
Hopf-ideal kernel. -/
noncomputable def kerLiftBialgHom (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    H ⧸ (kerOfSurjective f hf).toIdeal →ₐc[R] K :=
  Bialgebra.Quotient.liftBialgHom (kerOfSurjective f hf).toIdeal f
    (kerOfSurjective_toIdeal f hf).le

/-- The kernel quotient lift evaluates on quotient classes as the original morphism. -/
@[simp]
theorem kerLiftBialgHom_mk (f : H →ₐc[R] K) (hf : Function.Surjective f) (h : H) :
    kerLiftBialgHom f hf (Ideal.Quotient.mk (kerOfSurjective f hf).toIdeal h) = f h :=
  Bialgebra.Quotient.liftBialgHom_mk (kerOfSurjective f hf).toIdeal f
    (kerOfSurjective_toIdeal f hf).le h

/-- The kernel quotient lift composed with the quotient map is the original morphism. -/
@[simp]
theorem kerLiftBialgHom_comp_mkBialgHom (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (kerLiftBialgHom f hf).comp
        (Bialgebra.Quotient.mkBialgHom (kerOfSurjective f hf).toIdeal) = f :=
  Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom (kerOfSurjective f hf).toIdeal f
    (kerOfSurjective_toIdeal f hf).le

/-- The quotient by the Hopf-ideal kernel of a surjective morphism maps bijectively to the
codomain. -/
theorem kerLiftBialgHom_bijective (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    Function.Bijective (kerLiftBialgHom f hf) := by
  refine ⟨(injective_iff_map_eq_zero (kerLiftBialgHom f hf)).2 ?_, ?_⟩
  · intro q
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [kerLiftBialgHom_mk, Ideal.Quotient.eq_zero_iff_mem, mem_toIdeal,
      mem_kerOfSurjective, imp_self]
  · intro k
    obtain ⟨h, rfl⟩ := hf k
    exact ⟨Ideal.Quotient.mk _ h, kerLiftBialgHom_mk f hf h⟩

/-- The quotient by the Hopf-ideal kernel of a surjective morphism is bialgebra-equivalent to
the codomain. -/
noncomputable def kerLiftBialgEquiv (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (H ⧸ (kerOfSurjective f hf).toIdeal) ≃ₐc[R] K :=
  BialgEquiv.ofBijective (kerLiftBialgHom f hf) (kerLiftBialgHom_bijective f hf)

/-- The kernel quotient equivalence applies as the kernel quotient lift. -/
@[simp]
theorem kerLiftBialgEquiv_apply (f : H →ₐc[R] K) (hf : Function.Surjective f)
    (q : H ⧸ (kerOfSurjective f hf).toIdeal) :
    kerLiftBialgEquiv f hf q = kerLiftBialgHom f hf q := by
  rw [kerLiftBialgEquiv, BialgEquiv.ofBijective_apply]

/-- The inverse of the kernel quotient equivalence sends `f x` to the quotient class of `x`. -/
@[simp]
theorem kerLiftBialgEquiv_symm_apply (f : H →ₐc[R] K) (hf : Function.Surjective f) (x : H) :
    (kerLiftBialgEquiv f hf).symm (f x) = Ideal.Quotient.mk (kerOfSurjective f hf).toIdeal x :=
  EquivLike.injective (kerLiftBialgEquiv f hf) <| by
    rw [(kerLiftBialgEquiv f hf).apply_symm_apply, kerLiftBialgEquiv_apply, kerLiftBialgHom_mk]

/-- The bialgebra morphism underlying the kernel quotient equivalence is the kernel quotient
lift. -/
@[simp]
theorem kerLiftBialgEquiv_toBialgHom (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (kerLiftBialgEquiv f hf).toBialgHom =
      kerLiftBialgHom f hf := by
  ext q
  exact kerLiftBialgEquiv_apply f hf q

/-- The first isomorphism theorem for a Hopf ideal `J` equal to the kernel of a surjective morphism
`f`: the quotient by `J` is bialgebra-equivalent to the codomain. This is `kerLiftBialgEquiv`,
transported along the equality of the two ideals. -/
noncomputable def kerLiftBialgEquivOfEq (f : H →ₐc[R] K) (hf : Function.Surjective f)
    {J : HopfIdeal R H} (hJ : kerOfSurjective f hf = J) : (H ⧸ J.toIdeal) ≃ₐc[R] K := by
  subst hJ
  exact kerLiftBialgEquiv f hf

/-- The equivalence from the quotient by an ideal equal to the kernel sends the class of `x` to
`f x`. -/
@[simp]
theorem kerLiftBialgEquivOfEq_mk (f : H →ₐc[R] K) (hf : Function.Surjective f)
    {J : HopfIdeal R H} (hJ : kerOfSurjective f hf = J) (x : H) :
    kerLiftBialgEquivOfEq f hf hJ (Ideal.Quotient.mk J.toIdeal x) = f x := by
  subst hJ
  exact (kerLiftBialgEquiv_apply f hf _).trans (kerLiftBialgHom_mk f hf x)

/-- The inverse of the equivalence from the quotient by an ideal equal to the kernel sends `f x` to
the class of `x`. -/
@[simp]
theorem kerLiftBialgEquivOfEq_symm_apply (f : H →ₐc[R] K) (hf : Function.Surjective f)
    {J : HopfIdeal R H} (hJ : kerOfSurjective f hf = J) (x : H) :
    (kerLiftBialgEquivOfEq f hf hJ).symm (f x) = Ideal.Quotient.mk J.toIdeal x := by
  subst hJ
  exact kerLiftBialgEquiv_symm_apply f hf x

/-- The quotient by the Hopf-ideal kernel of a surjective morphism is reduced when the codomain
is. -/
theorem isReduced_quotient_kerOfSurjective [IsReduced K] (f : H →ₐc[R] K)
    (hf : Function.Surjective f) : IsReduced (H ⧸ (kerOfSurjective f hf).toIdeal) :=
  isReduced_of_injective (kerLiftBialgHom f hf) (kerLiftBialgHom_bijective f hf).injective

/-- The quotient by the Hopf-ideal kernel of a surjective morphism is a finite module when the
codomain is. -/
instance moduleFinite_quotient_kerOfSurjective [Module.Finite R K] (f : H →ₐc[R] K)
    (hf : Function.Surjective f) : Module.Finite R (H ⧸ (kerOfSurjective f hf).toIdeal) :=
  .equiv (kerLiftBialgEquiv f hf).toAlgEquiv.toLinearEquiv.symm

/-- The quotient by the Hopf-ideal kernel of a surjective morphism is a free module when the
codomain is. -/
instance moduleFree_quotient_kerOfSurjective [Module.Free R K] (f : H →ₐc[R] K)
    (hf : Function.Surjective f) : Module.Free R (H ⧸ (kerOfSurjective f hf).toIdeal) :=
  .of_equiv (kerLiftBialgEquiv f hf).toAlgEquiv.toLinearEquiv.symm

/-- The Hopf-ideal kernel of the quotient morphism by `I` is `I`. -/
@[simp]
theorem kerOfSurjective_mkBialgHom (I : HopfIdeal R H) :
    kerOfSurjective (Bialgebra.Quotient.mkBialgHom I.toIdeal)
      (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal) = I := by
  ext x
  refine (mem_kerOfSurjective _ _).trans ?_
  rw [Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem, mem_toIdeal]

variable (R) in
/-- A two-sided ideal which is a Hopf ideal in Mathlib's sense (`Ideal.IsHopfIdeal`), as a
`HopfIdeal`. This is the converse of the bridge instance `HopfIdeal.instIsHopfIdeal`. -/
def ofIsHopfIdeal (I : Ideal H) [I.IsTwoSided] [I.IsHopfIdeal R] : HopfIdeal R H :=
  ofIdeal I
    (fun x hx ↦ by
      have h := (kerOfSurjective (Bialgebra.Quotient.mkBialgHom (R := R) I)
        (Bialgebra.Quotient.mkBialgHom_surjective I)).comul_mem (x := x)
          (by simpa using (Ideal.Quotient.eq_zero_iff_mem).2 hx)
      have hker : (kerOfSurjective (Bialgebra.Quotient.mkBialgHom (R := R) I)
          (Bialgebra.Quotient.mkBialgHom_surjective I)).toIdeal = I := by
        ext y
        simp
      rwa [hker] at h)
    (fun _ hx ↦ Submodule.IsCoideal.counit_eq_zero (I := I.restrictScalars R) hx)
    (fun _ hx ↦ Ideal.IsHopfIdeal.antipode_mem hx)

/-- The underlying ideal of `HopfIdeal.ofIsHopfIdeal R I` is `I`. -/
@[simp]
theorem ofIsHopfIdeal_toIdeal (I : Ideal H) [I.IsTwoSided] [I.IsHopfIdeal R] :
    (ofIsHopfIdeal R I).toIdeal = I :=
  (rfl)

/-- The elements of `HopfIdeal.ofIsHopfIdeal R I` are those of `I`. -/
@[simp]
theorem mem_ofIsHopfIdeal {I : Ideal H} [I.IsTwoSided] [I.IsHopfIdeal R] {x : H} :
    x ∈ ofIsHopfIdeal R I ↔ x ∈ I :=
  Iff.rfl

/-- A Hopf ideal is recovered from its underlying ideal by `HopfIdeal.ofIsHopfIdeal`. -/
@[simp]
theorem ofIsHopfIdeal_toIdeal_eq (I : HopfIdeal R H) : ofIsHopfIdeal R I.toIdeal = I :=
  ext fun _ ↦ Iff.rfl

end Hopf

end TauCeti.HopfIdeal
