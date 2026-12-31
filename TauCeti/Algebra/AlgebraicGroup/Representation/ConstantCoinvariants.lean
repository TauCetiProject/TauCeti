/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Degree
import TauCeti.Algebra.AlgebraicGroup.Representation.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.Representation.Fixed
import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.SubgroupWeights
import TauCeti.Algebra.Coalgebra.Comodule.LinearHom.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Representations and subgroups with only constant invariant functions

Let `N` be a closed subgroup, cut out by the Hopf ideal `I`, of an affine group `G`. Suppose that
the constants are the only functions on `G` invariant under right translation by `N`, that is,
`I.coinvariants = ⊥`. Then `N` and `G` have the same fixed vectors in every representation of `G` on
a projective module, because the matrix coefficients of a vector fixed by `N` are `N`-invariant.
Applied to representations on spaces of linear maps over a field, this says that a linear map
between representations of `G` that commutes with `N` commutes with `G`.

If `G` is of finite type over a field of characteristic zero and `N` is geometrically connected,
this can be read on Lie algebras: a linear map that commutes with `Lie N` commutes with `Lie G`.

The main examples are the parabolic subgroups of a smooth geometrically connected affine group
(`TauCeti.HopfIdeal.IsParabolic.coinvariants_eq_bot`). A normal subgroup with this property is the
whole group (`TauCeti.HopfIdeal.IsNormal.eq_bot_of_coinvariants_eq_bot`).

## Main declarations

* `TauCeti.HopfIdeal.coact_eq_tmul_one_iff_of_coinvariants_eq_bot`: `N` and `G` have the same fixed
  vectors.
* `TauCeti.HopfIdeal.map_coact_of_coinvariants_eq_bot`: a linear map that commutes with `N` commutes
  with `G`.
* `TauCeti.HopfIdeal.map_differential_of_coinvariants_eq_bot`: the infinitesimal version, in
  characteristic zero.

## References

* F. Bien, A. Borel, *Sous-groupes épimorphiques de groupes linéaires algébriques I*, C. R. Acad.
  Sci. Paris Sér. I 315 (1992), 649–653.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w x

/-- **A subgroup with only constant invariant functions has the same fixed vectors as the whole
group.** Let `I` cut out a closed subgroup `N` of an affine group `G` over a commutative ring, and
let the constants be the only functions on `G` invariant under right translation by `N`. Then a
vector `m` of a representation of `G` on a projective module is fixed by `G` if and only if it is
fixed by `N`. -/
theorem coact_eq_tmul_one_iff_of_coinvariants_eq_bot {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{v} R} {I : HopfIdeal R H} (hI : I.coinvariants = ⊥) {M : Type w}
    [AddCommMonoid M] [Module R M] [Module.Projective R M] [Comodule R H M] {m : M} :
    Comodule.coact (R := R) (C := H) m = m ⊗ₜ[R] (1 : H) ↔
      TensorProduct.map LinearMap.id (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap
        (Comodule.coact (R := R) (C := H) m) = m ⊗ₜ[R] (1 : H ⧸ I.toIdeal) := by
  refine ⟨fun h ↦ by rw [h, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
    map_one], fun h ↦ (TensorProduct.comm R M H).injective <|
      TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_⟩
  -- The matrix coefficient of `m` and `φ` is a constant function, with value `φ m` at the identity.
  have hc := I.matrixCoefficient_mem_coinvariants_of_quotient_coact_eq_tmul_one M φ m h
  rw [hI] at hc
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hc
  have hcm := congrArg (Coalgebra.counit (R := R)) hc
  rw [Bialgebra.counit_algebraMap, Comodule.counit_matrixCoefficient] at hcm
  have hcoeff (z : M ⊗[R] H) : LinearMap.tensorComponent φ (TensorProduct.comm R M H z) =
      TensorProduct.lid R H (TensorProduct.map φ LinearMap.id z) := by
    induction z with
    | tmul m a => simp
    | add z t hz ht => simp only [map_add, hz, ht]
  rw [hcoeff, ← Comodule.matrixCoefficient_def, ← hc, hcm, TensorProduct.comm_tmul,
    LinearMap.tensorComponent_tmul, Algebra.algebraMap_eq_smul_one]

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{v} k} {I : HopfIdeal k H}
  {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]
  {M' : Type x} [AddCommGroup M'] [Module k M'] [Comodule k H M']

attribute [local instance] Comodule.linearHom in
/-- The case of a finite-dimensional source of `map_coact_of_coinvariants_eq_bot`. -/
private theorem map_coact_of_coinvariants_eq_bot_of_finite [Module.Finite k M]
    (hI : I.coinvariants = ⊥) {f : M →ₗ[k] M'}
    (hf : letI q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
      letI : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict q.toCoalgHom
      letI : Comodule k (H ⧸ I.toIdeal) M' := Comodule.Corestrict q.toCoalgHom
      TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H ⧸ I.toIdeal) =
        Comodule.coact (R := k) (C := H ⧸ I.toIdeal) ∘ₗ f) :
    TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H) =
        Comodule.coact (R := k) (C := H) ∘ₗ f := by
  -- The map `f` is a vector of the representation `Hom(M, N)` that the subgroup fixes.
  rw [← Comodule.mem_fixedSubcomodule_linearHom_iff, Comodule.mem_fixedSubcomodule,
    coact_eq_tmul_one_iff_of_coinvariants_eq_bot hI, ← GroupLike.val_one (R := k),
    ← mem_weightSpace, mem_weightSpace_iff_endOfPoint, GroupLike.val_one]
  refine (Comodule.endOfPoint_linearHom_one_tmul_eq_iff
    (toConv (Ideal.Quotient.mkₐ k I.toIdeal)) f).mpr ?_
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict q.toCoalgHom
  let : Comodule k (H ⧸ I.toIdeal) M' := Comodule.Corestrict q.toCoalgHom
  have := Comodule.baseChange_comp_endOfPoint (⟨f, hf⟩ : Comodule.Hom k (H ⧸ I.toIdeal) M M')
    (AlgHom.id k _)
  rwa [Comodule.endOfPoint_corestrict, Comodule.endOfPoint_corestrict] at this

/-- **A linear map that commutes with a subgroup with only constant invariant functions commutes
with the whole group.** Let `I` cut out a closed subgroup `N` of an affine group `G` over a field,
and let the constants be the only functions on `G` invariant under right translation by `N`. Let `M`
and `M'` be representations of `G` of any dimension. If a linear map `f : M → M'` is a morphism of
the representations restricted to `N`, then it is a morphism of representations of `G`. -/
theorem map_coact_of_coinvariants_eq_bot (hI : I.coinvariants = ⊥) {f : M →ₗ[k] M'}
    (hf : letI q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
      letI : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict q.toCoalgHom
      letI : Comodule k (H ⧸ I.toIdeal) M' := Comodule.Corestrict q.toCoalgHom
      TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H ⧸ I.toIdeal) =
        Comodule.coact (R := k) (C := H ⧸ I.toIdeal) ∘ₗ f) :
    TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H) =
        Comodule.coact (R := k) (C := H) ∘ₗ f := by
  ext m
  obtain ⟨W, hW, hm⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) m
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict q.toCoalgHom
  let : Comodule k (H ⧸ I.toIdeal) M' := Comodule.Corestrict q.toCoalgHom
  let : Comodule k (H ⧸ I.toIdeal) W := Comodule.Corestrict q.toCoalgHom
  let g : Comodule.Hom k (H ⧸ I.toIdeal) W M' :=
    Comodule.Hom.comp ⟨f, hf⟩ (Comodule.corestrictHom q.toCoalgHom (Subcomodule.subtype W))
  have : Module.Finite k W := hW
  have h := LinearMap.congr_fun (map_coact_of_coinvariants_eq_bot_of_finite hI g.map_coact) ⟨m, hm⟩
  have hm' := LinearMap.congr_fun W.subtype.map_coact ⟨m, hm⟩
  have hg : g.toLinearMap = f ∘ₗ W.subtype.toLinearMap := by
    rw [Comodule.Hom.comp_toLinearMap, Comodule.corestrictHom_toLinearMap]
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h hm' ⊢
  rw [hg, ← LinearMap.comp_id (LinearMap.id (R := k) (M := H)), TensorProduct.map_comp,
    LinearMap.comp_apply, hm', LinearMap.comp_apply] at h
  have hs : W.subtype.toLinearMap ⟨m, hm⟩ = m := Subcomodule.subtype_apply ..
  rwa [hs] at h

end Field

open FiniteTypeCommHopfAlgCat
  (coinvariants_identityComponentHopfIdeal_eq_bot_iff_geometricallyConnected) in
/-- **A linear map that commutes with the Lie algebra of a subgroup with only constant invariant
functions commutes with the Lie algebra of the whole group.** Let `I` cut out a geometrically
connected closed subgroup `N` of an affine group `G` of finite type over a field of characteristic
zero, and let the constants be the only functions on `G` invariant under right translation by `N`.
Then a linear map between representations of `G` of any dimension that commutes with `Lie N` also
commutes with `Lie G`. -/
theorem map_differential_of_coinvariants_eq_bot {k : Type u} [Field k] [CharZero k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H} (hI : I.coinvariants = ⊥)
    (hc : geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I).obj)
    {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]
    {M' : Type x} [AddCommGroup M'] [Module k M'] [Comodule k H M'] {f : M →ₗ[k] M'}
    (hf : ∀ d ∈ I.lieSubalgebra (B := k), ∀ m, f (Comodule.differential (R := k) (H := H) d m) =
      Comodule.differential (R := k) (H := H) d (f m))
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) (m : M) :
    f (Comodule.differential (R := k) (H := H) d m) =
      Comodule.differential (R := k) (H := H) d (f m) := by
  -- The group `G` is geometrically connected, because its identity component contains `N`.
  have hle : HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) ≤ I := by
    have := hc.connectedSpace
    exact fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj I x).mp
      (HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker (CommHopfAlgCat.mkQuotient H.obj I).hom
        (mem_toIdeal.mpr hx))
  have hH := (coinvariants_identityComponentHopfIdeal_eq_bot_iff_geometricallyConnected H).mp
    (eq_bot_iff.mpr ((coinvariants_mono hle).trans_eq hI))
  refine (f.map_coact_iff_map_differential_of_geometricallyConnected hH).mp
    (map_coact_of_coinvariants_eq_bot hI ?_) d m
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict q.toCoalgHom
  let : Comodule k (H ⧸ I.toIdeal) M' := Comodule.Corestrict q.toCoalgHom
  refine (f.map_coact_iff_map_differential_of_geometricallyConnected
    (H := CommHopfAlgCat.quotient H.obj I) hc).mpr fun e m ↦ ?_
  have h := hf _ (I.quotientLieEquiv (B := k) e).property m
  rw [quotientLieEquiv_apply_coe, quotientLieHom_apply] at h
  exact (congrArg f (Comodule.differential_corestrict M q e m)).trans
    (h.trans (Comodule.differential_corestrict M' q e (f m)).symm)

end TauCeti.HopfIdeal
