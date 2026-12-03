/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Image
public import TauCeti.Algebra.AlgebraicGroup.Derived.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Map
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Dimension
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Image
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Derived
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Derived subgroups through central quotients

Let `f : G → Q` be a surjective homomorphism of connected reductive groups over a field of
characteristic zero whose kernel is central. This file shows that `f` restricts to a
homomorphism of derived subgroups `G_der → Q_der` with finite kernel, so both derived subgroups
have the same dimension, and that containment of the derived subgroup lifts along `f`: a closed
subgroup `J ⊆ G` whose image `f(J)` contains `Q_der` itself contains `G_der`. Applied to the
identity component `J°`, which is again a closed subgroup, this says that `f(J°) ⊇ Q_der`
implies `J° ⊇ G_der`.

The kernel of `G_der → Q_der` is `ker f ∩ G_der`, which is central in the semisimple group
`G_der` and so lies in its finite centre. For the lifting statement, let `D(J)` be the derived
subgroup of `J`. Its image is the derived subgroup of the image, `f(D(J)) = D(f(J))`, which
contains `D(Q_der) = Q_der` because semisimple groups are perfect in characteristic zero. Hence
`D(J)` is a closed subgroup of `G_der` of dimension at least `dim Q_der = dim G_der`, and it
is all of `G_der` because a proper closed subgroup of a connected smooth group has smaller
dimension.

The centrality of the kernel is needed: for `det : GL₂ → 𝔾ₘ` and the diagonal torus `J`, the
image of `J` contains the trivial derived subgroup of `𝔾ₘ`, but `J` does not contain `SL₂`.

Everything is stated in coordinate Hopf algebras, where arrows reverse: the coordinate morphism
`f : Q ⟶ G` of `Spec G → Spec Q` is injective exactly when the homomorphism is schematically
dominant, a closed subgroup is a Hopf ideal, larger Hopf ideals cut out smaller subgroups, and
the image of the closed subgroup cut out by `J` is cut out by `J.comap f`.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.ringKrullDim_derived_eq_of_isCentral`: a central
  quotient of reductive groups preserves the dimension of the derived subgroup.
* `TauCeti.reductiveCommHopfAlgProperty.comap_mkQuotient_derivedDefiningIdeal_of_le`: a closed
  subgroup of a reductive group containing its derived subgroup has the same derived subgroup.
* `TauCeti.reductiveCommHopfAlgProperty.le_derivedDefiningIdeal_of_comap_le`: a closed
  subgroup whose image under a central quotient contains the derived subgroup of the target
  contains the derived subgroup of the source.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 8.20, Corollaries 8.21 and 8.23
  (derived subgroups of connected groups).
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195, Proposition 6.7, whose crystalline step uses this lifting.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [CharZero k] {Q G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **A central quotient preserves the dimension of the derived subgroup.** Let the injective
coordinate morphism `f : Q ⟶ G` represent a surjective homomorphism `Spec G → Spec Q` from a
reductive group, in characteristic zero, with central kernel. Then the derived subgroups of
`Spec G` and `Spec Q` have the same dimension: the restriction to the derived subgroups has
kernel inside the finite centre of the semisimple derived subgroup of `Spec G`. -/
theorem ringKrullDim_derived_eq_of_isCentral (hG : reductiveCommHopfAlgProperty k G)
    (f : Q.obj ⟶ G.obj) (hf : Function.Injective f.hom)
    (hcent : (kernelHopfIdeal f).IsCentral) :
    ringKrullDim (Q ⧸ (derivedDefiningIdeal (R := k) Q.obj).toIdeal) =
      ringKrullDim (G ⧸ (derivedDefiningIdeal (R := k) G.obj).toIdeal) := by
  let D := derivedDefiningIdeal (R := k) G.obj
  let φ := derivedMap f
  have : Algebra.Smooth k (Q ⧸ (derivedDefiningIdeal (R := k) Q.obj).toIdeal) :=
    (of_injective hG f hf).derived.smooth
  have hdim := ringKrullDim_kernel_add_eq_of_injective φ (derivedMap_injective f hf)
  -- The kernel of `φ` is central in the semisimple derived subgroup, hence lies in its finite
  -- centre, so its coordinate algebra is finite-dimensional.
  have hker : (kernelHopfIdeal φ).IsCentral := by
    rw [kernelHopfIdeal_derivedMap]
    exact hcent.map_of_surjective _ (mkQuotient_surjective G.obj D)
  have hle : centerDefiningIdeal (quotient G.obj D) ≤ kernelHopfIdeal φ :=
    (centerDefiningIdeal_le_iff _ _).mpr hker
  have : Module.Finite k (centerCoordinateHopfAlgebra (quotient G.obj D)) :=
    (semisimple_derived hG).moduleFinite_centerCoordinate
  have : Module.Finite k (quotient (quotient G.obj D) (kernelHopfIdeal φ)) :=
    Module.Finite.of_surjective (quotientMapOfLe _ hle).hom.toLinearMap
      (quotientMapOfLe_surjective _ hle)
  have : IsArtinianRing (quotient (quotient G.obj D) (kernelHopfIdeal φ)) :=
    IsArtinianRing.of_finite k _
  have : Nontrivial (quotient (quotient G.obj D) (kernelHopfIdeal φ)) :=
    Bialgebra.nontrivial k
  rw [ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance, zero_add] at hdim
  exact hdim

/-- **A closed subgroup containing the derived subgroup has the same derived subgroup.** In
characteristic zero, if `I` cuts out a closed subgroup `S` of a reductive group `Spec G` that
contains the derived subgroup `G_der`, then the derived subgroup of `S`, pulled back to a Hopf
ideal of `G`, is the derived defining ideal of `G`: `D(S) = G_der`. This uses that the
semisimple group `G_der` is perfect. -/
theorem comap_mkQuotient_derivedDefiningIdeal_of_le (hG : reductiveCommHopfAlgProperty k G)
    {I : HopfIdeal k G} (hI : I ≤ derivedDefiningIdeal (R := k) G.obj) :
    (derivedDefiningIdeal (R := k) (quotient G.obj I)).comap (mkQuotient G.obj I).hom =
      derivedDefiningIdeal (R := k) G.obj := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ HopfIdeal.mem_comap.mpr
    (HopfIdeal.map_le_iff.mp (derivedDefiningIdeal_map_le _) hx)
  -- `D(S)` maps into `D(G_der)`, which is trivial.
  have h := HopfIdeal.map_le_iff.mp
    (derivedDefiningIdeal_map_le (quotientMapOfLe G.obj hI).hom) (HopfIdeal.mem_comap.mp hx)
  rw [mkQuotient_apply, quotientMapOfLe_mk, (semisimple_derived hG).derivedDefiningIdeal_eq_bot,
    ← HopfIdeal.mem_toIdeal, HopfIdeal.bot_toIdeal, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem] at h
  exact HopfIdeal.mem_toIdeal.mp h

/-- **Containment of the derived subgroup lifts through central quotients.** Let the injective
coordinate morphism `f : Q ⟶ G` represent a surjective homomorphism `Spec G → Spec Q` from a
reductive group, in characteristic zero, with central kernel, and let `J` cut out a closed
subgroup of `Spec G`. If the image of that subgroup, cut out by `J.comap f`, contains the
derived subgroup of `Spec Q`, then the subgroup contains the derived subgroup of `Spec G`.

The subgroup need not be connected. Applied to `J.identityComponent` it gives the statement for
identity components. -/
theorem le_derivedDefiningIdeal_of_comap_le (hG : reductiveCommHopfAlgProperty k G)
    (f : Q.obj ⟶ G.obj) (hf : Function.Injective f.hom)
    (hcent : (kernelHopfIdeal f).IsCentral) (J : HopfIdeal k G)
    (hJ : J.comap f.hom ≤ derivedDefiningIdeal (R := k) Q.obj) :
    J ≤ derivedDefiningIdeal (R := k) G.obj := by
  let D := derivedDefiningIdeal (R := k) G.obj
  let DQ := derivedDefiningIdeal (R := k) Q.obj
  have hQ : reductiveCommHopfAlgProperty k Q := of_injective hG f hf
  -- `E` cuts out the derived subgroup `D(J)` of the closed subgroup `J`, inside `Spec G`.
  let E : HopfIdeal k G :=
    (derivedDefiningIdeal (R := k) (quotient G.obj J)).comap (mkQuotient G.obj J).hom
  have hJE : J ≤ E := fun x hx ↦ by
    rw [HopfIdeal.mem_comap, (mkQuotient_eq_zero_iff G.obj J x).mpr hx]
    exact zero_mem _
  have hDE : D ≤ E := fun x hx ↦ HopfIdeal.mem_comap.mpr
    (HopfIdeal.map_le_iff.mp (derivedDefiningIdeal_map_le _) hx)
  -- `f(D(J)) = D(f(J)) = Q_der`.
  have hEQ : E.comap f.hom = DQ := by
    rw [comap_comap_mkQuotient_derivedDefiningIdeal,
      comap_mkQuotient_derivedDefiningIdeal_of_le hQ hJ]
  refine hJE.trans fun x hxE ↦ by_contra fun hxD ↦ ?_
  -- Dimension count: `D(J) ⊆ G_der` maps onto `Q_der` and `dim Q_der = dim G_der`, but `x`
  -- shows that `D(J)` is a proper closed subgroup of the connected smooth group `G_der`.
  let g := quotientMap DQ E f
    (HopfIdeal.map_le_iff.mpr fun _ hy ↦ HopfIdeal.mem_comap.mp (hEQ.ge hy))
  have hg : Function.Injective g.hom := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, HopfIdeal.mem_toIdeal] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr
      (hEQ.le (HopfIdeal.mem_comap.mpr hy)))
  have : Algebra.Smooth k (Q ⧸ DQ.toIdeal) := hQ.derived.smooth
  have hdim := ringKrullDim_kernel_add_eq_of_injective g hg
  rw [ringKrullDim_derived_eq_of_isCentral hG f hf hcent] at hdim
  have : Nontrivial (quotient (quotient G.obj E) (kernelHopfIdeal g)) := Bialgebra.nontrivial k
  have hle : ringKrullDim (G ⧸ D.toIdeal) ≤ ringKrullDim (G ⧸ E.toIdeal) :=
    hdim ▸ le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial
  let E' : HopfIdeal k (quotient G.obj D) := E.map (mkQuotient G.obj D).hom
  have hE' : E' ≠ ⊥ := fun h ↦ hxD <| (mkQuotient_eq_zero_iff G.obj D x).mp <| by
    have hx : (mkQuotient G.obj D).hom x ∈ E' := HopfIdeal.mem_map_of_mem _ hxE
    rwa [h, ← HopfIdeal.mem_toIdeal, HopfIdeal.bot_toIdeal, Ideal.mem_bot] at hx
  have : Algebra.Smooth k (G ⧸ D.toIdeal) := hG.derived.smooth
  have : IsReduced (G ⧸ D.toIdeal) := isReduced_of_smooth k _
  have hsucc := E'.ringKrullDim_quotient_add_one_le hG.derived.geometricallyConnected hE'
  -- The quotient of `G_der` by `D(J)` is the coordinate ring of `D(J)`.
  have heq : ringKrullDim (quotient G.obj D ⧸ E'.toIdeal) = ringKrullDim (G ⧸ E.toIdeal) := by
    rw [HopfIdeal.map_toIdeal]
    exact ringKrullDim_eq_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotOfLE (HopfIdeal.toIdeal_le_toIdeal.mpr hDE))
  rw [heq] at hsucc
  rw [HopfIdeal.ringKrullDim_quotient_eq_finrank_lieSubalgebra D,
    HopfIdeal.ringKrullDim_quotient_eq_finrank_lieSubalgebra E] at hle hsucc
  exact Nat.not_succ_le_self _ (by exact_mod_cast hsucc.trans hle)

end TauCeti.reductiveCommHopfAlgProperty
